import OMAStatements.S_opg_weak_saturation_of_the_cube_in_the_clique
namespace OMA.S_opg_weak_saturation_of_the_cube_in_the_clique
noncomputable section
open Finset renaming univ→ jd
open Module renaming Dual→ je
open LinearMap renaming proj→ jf,pi→ jg
open SimpleGraph renaming edge→ jh,fromRel→ ji
open Prod renaming ext→ jj,fst→ jl,snd→ jo
open Set renaming range→ jp
open MvPolynomial renaming eval→ jr,X→ ju
open Submodule renaming span→ jw
open Pi renaming single→ jx
open Fin renaming last→ jy
open Nat renaming choose→ jz
open Subtype renaming ext→ jA
open scoped Classical
open Function renaming Bijective→ Es,Injective→ Et,Surjective→ Eu,comp_apply→ Ev,comp_def→ Ew,update_of_ne→ Ex
open List renaming all_eq_true→ Ey,filter_cons→ Ez,filter_filter→ EA,finRange→ EB,length_cons→ EC,mem_append→ ED,mem_append_left→ EE,mem_append_right→ EF,mem_cons→ EG,mem_cons_of_mem→ EH,mem_cons_self→ EI,mem_filter→ EJ,mem_map→ EK,mem_map_of_mem→ EL,mem_singleton→ EM,mem_toFinset→ EO,nodup_cons→ EP,nodup_nil→ EQ,nodup_ofFn→ ER,not_mem_nil→ ES,ofFn_succ→ ET,ofFn_zero→ EU,toFinset_card_of_nodup→ EV
open Finset renaming card→ EW,card_filter→ EX,induction_on→ EY,sum_apply→ EZ,sum_subset→ Fa,sup_le→ Fb
open Module renaming finrank_pi→ Fc,finrank_pi_fintype→ Fd,finrank_prod→ Fe,finrank_self→ Ff
open SimpleGraph renaming adj_comm→ Fg,card_edgeFinset_top_eq_card_choose_two→ Fh,card_neighborFinset_eq_degree→ Fi,coe_edgeFinset→ Fj,comap_adj→ Fk,edgeSet_map→ Fl,edgeSet_mono→ Fm,edgeSet_sup→ Fn,edge_adj→ Fo,map_adj→ Fp,map_adj_apply→ Fq,mem_edgeFinset→ Fr,mem_edgeSet→ Fs,sup_adj→ Ft
open LinearMap renaming finrank_le_finrank_of_injective→ Fu,finrank_range_of_inj→ Fv,ker_eq_bot→ Fw,mem_ker→ Fx
open Prod renaming fst_add→ Fy,snd_add→ Fz,swap→ FA,swap_injective→ FB
open Subspace renaming dualAnnihilator_inf_eq→ FC,dualCoannihilator_dualAnnihilator_eq→ FD,finrank_add_finrank_dualAnnihilator_eq→ FE
open Set renaming finrank→ FF,mem_singleton→ FG,ncard_coe_finset→ FH,ncard_eq_toFinset_card'→ FI,ncard_image_of_injective→ FJ,ncard_le_ncard→ FK,toFinset_card→ FL
open Fintype renaming card→ FM,card_coe→ FN,card_fin→ FO,card_subtype_compl→ FP,ofFinite→ FQ,sum_bool→ FR
open Pi renaming add_apply→ FS,single_apply→ FT,smul_apply→ FU,sub_apply→ FV
open Fin renaming castSucc_lt_castSucc_iff→ FW,elim0→ FX,induction_succ→ FY,succ_last→ FZ,sum_univ_succ→ Ga,val_succ→ Gb
open Sym2 renaming eq_iff→ Gc,eq_swap→ Gd
open Submodule renaming sub_mem→ Ge,zero_mem→ Gf
open Nat renaming add_assoc→ Gg,add_comm→ Gh,add_le_add→ Gi,add_le_add_right→ Gj,add_right_cancel→ Gk,cast_id→ Gl,cast_sum→ Gm,lt_succ_of_le→ Gn,mul_comm→ Go,mul_le_mul_left→ Gp,pos_of_ne_zero→ Gq,sub_add_cancel→ Gr,sub_eq_zero_of_le→ Gs,zero_le→ Gt
open Classical renaming choose_spec→ Gu
open Equiv renaming ofBijective→ Gv,symm_apply_apply→ Gw
open Bool renaming and_eq_true→ Gx
open Matrix renaming cons_val_succ→ Gy,cons_val_zero→ Gz
open LinearEquiv renaming ofBijective→ GA
open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique renaming IsWeaklyCubeSaturated→ GB,IsCubeCompletingStep→ GC
open Module renaming finrank→ Ak
open Finset renaming card_biUnion→ Al,card_bij→ Am,card_empty→ An,card_eq_one→ Ao,card_eq_sum_card_fiberwise→ Ap,card_eq_three→ Aq,card_eq_two→ Ar,card_eq_zero→ At,card_erase_add_one→ Au,card_erase_of_mem→ Av,card_filter_add_card_filter_not→ Aw,card_image_le→ Ax,card_image_of_injective→ Ay,card_insert_le→ Az,card_insert_of_notMem→ AA,card_le_card→ AB,card_le_one→ AC,card_le_univ→ AD,card_pair→ AE,card_pos→ AF,card_product→ AG,card_sdiff_add_card_eq_card→ AH,card_sdiff_add_card_inter→ AI,card_sdiff_of_subset→ AJ,card_singleton→ AK,card_union_add_card_inter→ AL,card_union_le→ AM,card_union_of_disjoint→ AN,card_univ→ AO,disjoint_iff_inter_eq_empty→ AP,disjoint_left→ AQ,eq_empty_iff_forall_notMem→ AR,eq_of_subset_of_card_le→ AS,equivFinOfCardEq→ AT,erase_subset→ AU,filter_mem_eq_inter→ AV,filter_subset→ AW,filter_subset_filter→ AX,insert_erase→ AY,insert_subset→ AZ,insert_subset_iff→ Ba,inter_comm→ Bb,inter_eq_left→ Bc,inter_eq_right→ Bd,inter_self→ Be,inter_subset_inter→ Bf,inter_subset_left→ Bg,inter_subset_right→ Bh,le_sup→ Bi,mem_biUnion→ Bj,mem_erase→ Bk,mem_filter→ Bl,mem_image→ Bm,mem_image_of_mem→ Bn,mem_insert→ Bo,mem_insert_of_mem→ Bp,mem_insert_self→ Bq,mem_inter→ Br,mem_map→ Bs,mem_offDiag→ Bt,mem_powerset→ Bu,mem_product→ Bv,mem_sdiff→ Bw,mem_sigma→ Bx,mem_singleton→ By,mem_union→ Bz,mem_union_left→ BA,mem_union_right→ BB,mem_univ→ BC,mul_sum→ BD,notMem_empty→ BF,not_nonempty_iff_eq_empty→ BG,offDiag_card→ BH,one_lt_card→ BI,prod_ne_zero_iff→ BJ,single_le_sum→ BK,singleton_subset_iff→ BL,subset_biUnion_of_mem→ BM,subset_insert→ BN,subset_inter→ BO,subset_union_left→ BP,subset_union_right→ BQ,subset_univ→ BR,sum_add_distrib→ BS,sum_bij'→ BT,sum_comm→ BU,sum_congr→ BV,sum_const→ BW,sum_empty→ BX,sum_eq_sum_iff_of_le→ BY,sum_eq_zero→ BZ,sum_eq_zero_iff→ Ca,sum_erase_add→ Cb,sum_filter→ Cc,sum_image→ Cd,sum_insert→ Ce,sum_le_sum→ Cf,sum_le_sum_of_subset→ Cg,sum_lt_sum→ Ch,sum_pair→ Ci,sum_product→ Cj,sup_empty→ Ck,sup_insert→ Cl,sup_mono→ Cm,two_lt_card→ Cn,union_idempotent→ Co,union_subset→ Cp,union_subset_iff→ Cq,univ_inter→ Cr
open Submodule renaming coe_dualCoannihilator_span→ Cs,comapSubtypeEquivOfLe→ Ct,disjoint_def→ Cu,dualCoannihilator_sup_eq→ Cv,eq_of_le_of_finrank_eq→ Cw,finrank_eq_zero→ Cx,finrank_le→ Cy,finrank_mono→ Cz,finrank_sup_add_finrank_inf_eq→ CA,mem_bot→ CB,mem_dualAnnihilator→ CC,mem_dualCoannihilator→ CD,mem_inf→ CE,mem_span_singleton→ CF,mem_span_singleton_self→ CG,mem_sup→ CH,span_le→ CI,span_singleton_le_iff_mem→ CJ,subset_span→ CK
abbrev CL (V:Type*):=SimpleGraph V
abbrev CM (V:Type*):=Finset V
namespace Dv
abbrev Slot:=Fin 8
def qo (a b c d e f g h:Bool):Fin 256 :=
 Fin.ofNat 256 ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0) +
  (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0) +
  (if g then 64 else 0)+(if h then 128 else 0))
def Ee (s:Slot→ Bool):ℕ:=((EB 8).filter s).length
def qm:Slot→ ℤ×ℤ:= ![(0,0),(0,0),(133,-7),(204,-12),
 (196,-28),(155,-23),(0,0),(0,0)]
end Dv
namespace Ac
structure CV (K:Type*) where
 DL:K
 DJ:K
 DM:K
 DK:K
variable {K:Type*} [Field K]
def CV.eval (A:CV K) (t:K):K×K :=
 (A.DL+t*A.DJ,A.DM+t*A.DK)
def CV.Zn (A:CV K) (Ec:K):CV K :=
 ⟨Ec*A.DL,Ec*A.DM,Ec*A.DJ,Ec*A.DK⟩
def Zo (t:K) (v:K×K):K:=v.1+t*v.2
lemma Zp {A B:CV K} {s t:K} (ne:s≠t)
  (hs:A.eval s=B.eval s) (ht:A.eval t=B.eval t):A=B:=by
 have hs₀:A.DL+s*A.DJ=B.DL+s*B.DJ:=congrArg jl hs
 have ht₀:A.DL+t*A.DJ=B.DL+t*B.DJ:=congrArg jl ht
 have hs₁:A.DM+s*A.DK=B.DM+s*B.DK:=congrArg jo hs
 have ht₁:A.DM+t*A.DK=B.DM+t*B.DK:=congrArg jo ht
 have e₀:(s-t)*(A.DJ-B.DJ)=0:=by
  linear_combination hs₀-ht₀
 have e₁:(s-t)*(A.DK-B.DK)=0:=by
  linear_combination hs₁-ht₁
 have z₀:=sub_eq_zero.mp ((mul_eq_zero.mp e₀).resolve_left (sub_ne_zero.mpr ne))
 have z₁:=sub_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_left (sub_ne_zero.mpr ne))
 have a₀:A.DL=B.DL:=by
  simpa only[CV.eval,z₀,add_right_cancel_iff] using congrArg jl hs
 have a₁:A.DM=B.DM:=by
  simpa only[CV.eval,z₁,add_right_cancel_iff] using congrArg jo hs
 cases A;cases B;congr
lemma Zq {s t:K} (ne:s≠t) (a b:K×K) :
  ∃M:CV K,M.eval s=a∧M.eval t=b:=by
 let x:=(b.1-a.1)/(t-s)
 let y:=(b.2-a.2)/(t-s)
 have hx:(t-s)*x=b.1-a.1:=mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm)
 have hy:(t-s)*y=b.2-a.2:=mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm)
 refine⟨⟨a.1-s*x,x,a.2-s*y,y⟩,?_,?_⟩
 ·exact jj (by dsimp[CV.eval];ring) (by dsimp[CV.eval];ring)
 ·exact jj (by dsimp[CV.eval];linear_combination hx)
   (by dsimp[CV.eval];linear_combination hy)
lemma Zr (M:CV K) (s t:K) :
  Zo t (M.eval s)+Zo s ((M.Zn (-1)).eval t)=0:=by
 simp[Zo,CV.eval,CV.Zn]
 ring
lemma Zs (A:CV K) (Ec s t u:K) (v:K×K) (ne:s≠t)
  (hs:Zo s v=Ec*Zo u (A.eval s))
  (ht:Zo t v=Ec*Zo u (A.eval t)) :
  v=(A.Zn Ec).eval u:=by
 have w:(s-t)*(v.2-Ec*(A.DJ+u*A.DK))=0:=by
  dsimp[Zo,CV.eval] at hs ht
  linear_combination hs-ht
 have slope:=sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr ne))
 apply jj
 ·dsimp[CV.eval,CV.Zn]
  dsimp[Zo,CV.eval] at hs
  linear_combination hs-s*slope
 ·dsimp[CV.eval,CV.Zn]
  linear_combination slope
end Ac
namespace Dw
open Dv
open scoped Matrix
variable {R S:Type*} [CommRing R] [CommRing S]
def residual (t:Slot→ R) (w:Slot→ R×R) (i j:Slot):R :=
 (w i).1+t j*(w i).2+((w j).1+t i*(w j).2)
end Dw
namespace Ab
def CW (j:Fin 4):Fin 3→ Fin 4 :=
 ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] j
lemma Zt: ∀j,Et (CW j) ∧
  ∀v,(∃k,CW j k=v)↔v≠j:=by decide
lemma Zu: ∀i j:Fin 4,i≠j →
  ∃u v:Fin 4,u≠v∧u≠i∧u≠j∧v≠i∧v≠j:=by decide
def Zv {α:Type} (t:α→ ℚ) (a b c:α):(α→ ℚ) →ₗ[ℚ] ℚ where
 toFun f:=(t b-t c)*f a+(t c-t a)*f b+(t a-t b)*f c
 map_add' f g:=by simp only[FS];ring
 map_smul' s f:=by simp only[FU,smul_eq_mul,RingHom.id_apply];ring
lemma Zw {α:Type} {t f:α→ ℚ} {a b c:α}
  (hab:t a≠t b):Zv t a b c f=0 ↔
   ∃p q:ℚ,f a=p+q*t a∧f b=p+q*t b∧f c=p+q*t c:=by
 constructor
 ·intro h
  let q:=(f b-f a) / (t b-t a)
  let p:=f a-q*t a
  have hb:t b-t a≠0:=sub_ne_zero.mpr hab.symm
  have hq:q*(t b-t a)=f b-f a:=div_mul_cancel₀ _ hb
  refine⟨p,q,by dsimp[p];ring,?_,?_⟩
  ·dsimp only[p]
   linear_combination -hq
  ·change (t b-t c)*f a+(t c-t a)*f b+(t a-t b)*f c=0 at h
   have hc:(t b-t a)*(f c-(p+q*t c))=0:=by
    dsimp only[p]
    linear_combination -h-(t c-t a)*hq
   exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hb)
 ·rintro⟨p,q,ha,hb,hc⟩
  change (t b-t c)*f a+(t c-t a)*f b+(t a-t b)*f c=0
  rw[ha,hb,hc]
  ring
def row (t:Fin 4→ ℚ) (j:Fin 4):(Fin 4→ ℚ) →ₗ[ℚ] ℚ :=
 Zv t (CW j 0) (CW j 1) (CW j 2)
lemma Zx {t f:Fin 4→ ℚ} (ht:Et t) (j:Fin 4) :
  row t j f=0↔ ∃p q:ℚ,∀v,v≠j→ f v=p+q*t v:=by
 rw[row,Zw (ht.ne ((Zt j).1.ne (by decide)))]
 constructor
 ·rintro⟨p,q,h0,h1,h2⟩
  refine⟨p,q,?_⟩
  intro v hv
  obtain⟨k,rfl⟩:=((Zt j).2 v).mpr hv
  fin_cases k
  ·exact h0
  ·exact h1
  ·exact h2
 ·rintro⟨p,q,h⟩
  exact⟨p,q,h _ (((Zt j).2 _).mp ⟨0,rfl⟩),
   h _ (((Zt j).2 _).mp ⟨1,rfl⟩),
   h _ (((Zt j).2 _).mp ⟨2,rfl⟩)⟩
lemma Zy {t f:Fin 4→ ℚ} (ht:Et t) {i j:Fin 4}
  (hij:i≠j) (hi:row t i f=0) (hj:row t j f=0): ∀k,row t k f=0:=by
 obtain⟨p,q,h⟩:=(Zx ht i).mp hi
 obtain⟨p',q',h'⟩:=(Zx ht j).mp hj
 obtain⟨u,v,huv,hui,huj,hvi,hvj⟩:=Zu i j hij
 have eu:=(h u hui).symm.trans (h' u huj)
 have ev:=(h v hvi).symm.trans (h' v hvj)
 have product:(q-q')*(t u-t v)=0:=by linear_combination eu-ev
 have hq:q=q':=sub_eq_zero.mp
  ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr (ht.ne huv)))
 have hp:p=p':=by rw[hq] at eu;linarith
 intro k
 refine (Zx ht k).mpr ⟨p,q,?_⟩
 intro v _
 by_cases hv:v=i
 ·subst v
  simpa only[hp,hq] using h' i hij
 ·exact h v hv
end Ab
namespace Dt
lemma two_zero {K E:Type*} [Ring K] [AddCommGroup E] [Module K E]
  {A B:Submodule K E} {a b:E} (hAB:Disjoint A B) (ha:a∈A) (hb:b∈B)
  (h:a+b=0):a=0∧b=0:=by
 have hm:a∈B:=by rw[eq_neg_of_add_eq_zero_left h];exact B.neg_mem hb
 have h0:=Cu.mp hAB a ha hm
 exact⟨h0,by simpa only[h0,zero_add] using h⟩
lemma Zz {K E:Type*} [Ring K] [AddCommGroup E] [Module K E]
  {A B C:Submodule K E} {a b c:E}
  (hAB:Disjoint A B) (hAC:Disjoint A C) (hBC:Disjoint B C)
  (ha:a∈A) (hb:b∈B) (hc:c∈C) (h:a+b+c=0) :
  (a=0∧b=0∧c=0)∨(a≠0∧b≠0∧c≠0):=by
 by_cases ha':a=0
 ·have hbc:=two_zero hBC hb hc (by simpa only[ha',zero_add] using h)
  exact Or.inl ⟨ha',hbc⟩
 by_cases hb':b=0
 ·exact (ha' (two_zero hAC ha hc (by simpa only[hb',add_zero] using h)).1).elim
 by_cases hc':c=0
 ·exact (ha' (two_zero hAB ha hb (by simpa only[hc',add_zero] using h)).1).elim
 exact Or.inr ⟨ha',hb',hc'⟩
def ZA {V:Type*} (G:CL V):Prop :=
 ∀ ⦃a b x y z:V⦄,a≠b→ G.Adj a x→ G.Adj b x→ G.Adj a y→ G.Adj b y →
  G.Adj a z→ G.Adj b z→ x=y∨x=z∨y=z
end Dt
namespace Dq
def qp (u:Fin 8):CubeVertex:=fun i↦u.val.testBit i.val
lemma ZB:Es qp:=by decide
def ZC:Fin 8 ≃ CubeVertex :=
 Gv qp ZB
local instance (a b:CubeVertex):Decidable (cube.Adj a b):=by
 unfold cube ji ExistsUnique
 infer_instance
def qy:CL (Fin 8):=cube.comap qp
local instance:DecidableRel qy.Adj :=
 fun a b↦inferInstanceAs (Decidable (cube.Adj (qp a) (qp b)))
lemma ZD:qy.edgeFinset.card=12:=by decide
def ZE:Fin 16→ Fin 8×Fin 8:= ![(1,2),(0,3),(1,4),(2,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(5,6),(0,7),(1,7),(2,7),(4,7)]
lemma ZF: ∀a b:Fin 8,a< b→ ¬qy.Adj a b →
  ∃i:Fin 16,ZE i=(a,b):=by decide
def ZG:List Nat:=[222297723,267082743,231665139,257616255,262032639,225180531,225402739,226188155,229374707,229596915,230382331,254540407,254762615,255548031,224315639,228224375,252602875,264948859,218786295,218787195,219040247,219072763,219826679,219860087,220096631,220096755,220096883,223266939,224054387,227175547,228248691,231361655,231393399,232409207,252341371,252627067,256526587,256559347,256788723,260721019,260722035,260729203]
def qB (m:Nat) (a b:Fin 8):Bool :=
 m.testBit ((max a.val b.val)*(max a.val b.val-1) / 2+min a.val b.val)
def ZH (m:Nat):CL (Fin 8) where
 Adj a b:=a≠b∧qB m a b=true
 symm:=⟨by
  intro a b h
  exact⟨h.1.symm,by simpa only[qB,max_comm b.val a.val,min_comm b.val a.val] using h.2⟩⟩
 loopless:=⟨fun a h↦h.1 rfl⟩
local instance (m:Nat):DecidableRel (ZH m).Adj :=
 fun a b↦inferInstanceAs (Decidable (a≠b∧qB m a b=true))
lemma ZI :
  ZG.all (fun m↦decide (∀a b:Fin 8,qy.Adj a b→(ZH m).Adj a b))=true:=by
 decide
lemma ZJ :
  ZG.all (fun m↦decide (∃a b:Fin 8,a< b∧ ¬(ZH m).Adj a b))=true:=by
 decide
def ZK (m:Nat) (i:Fin 16):Bool :=
 qB m (ZE i).1 (ZE i).2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma ZL: ∀i j k:Fin 16,
  ZG.any (fun m↦ZK m i && ZK m j && ZK m k)=true:=by
 intro i
 fin_cases i<;>decide
def qC:Fin 8→ Bool:= ![false,true,true,false,true,false,false,true]
def ZM:Fin 8→ Fin 8:= ![7,6,5,4,3,2,1,0]
lemma ZN:(jd.filter (fun i↦qC i=false)).card=4:=by decide
lemma crown8: ∀x y:Fin 8,
  qy.Adj x y↔qC x≠qC y∧y≠ZM x:=by decide
lemma ZO: ∀x:Fin 8,qC x≠qC (ZM x):=by decide
lemma ZP: ∀x,ZM (ZM x)=x:=by decide
def ZQ (m:Nat) (c:Fin 8→ Bool) (a b u:Fin 8):CM (Fin 8) :=
 jd.filter (fun v↦c u≠c v ∧
  ¬((ZH m).Adj u v∨(u=a∧v=b)∨(u=b∧v=a)))
def ZR (m:Nat) (c:Fin 8→ Bool) (a b:Fin 8):Prop :=
 c a≠c b∧ ¬(ZH m).Adj a b ∧
  (∀u,(ZQ m c a b u).card≤1) ∧
  ∃w,w≠b∧c a≠c w∧ZQ m c a b w⊆{a}
def ZS (m:Nat):Prop :=
 ∀c:Fin 8→ Bool,(jd.filter (fun v↦c v=false)).card=4 →
  ∀a b:Fin 8,¬ZR m c a b
def ZT:(n:Nat)→ List (Fin n→ Bool)
 | 0 =>[FX]
 | n+1 =>(ZT n).flatMap fun c↦[Fin.cons false c,Fin.cons true c]
lemma ZU (n:Nat) (c:Fin n→ Bool):c∈ZT n:=by
 induction n with
 | zero =>
  have:c=FX:=funext fun i↦FX i
  simp[ZT,this]
 | succ n ih =>
  rw[ZT,List.mem_flatMap]
  refine⟨Fin.tail c,ih _,?_⟩
  rw[←Fin.cons_self_tail c]
  cases c 0<;>simp[Fin.tail_cons]
lemma ZV (f:Fin 8→ Bool) :
  ((EB 8).filter f).length=(jd.filter fun i↦f i=true).card:=by
 rw[←EV ((List.nodup_finRange 8).filter _)]
 congr 1
 ext x
 simp
def qq (m:Nat) (c:Fin 8→ Bool) (u:Fin 8):CM (Fin 8) :=
 jd.filter (fun v↦c u≠c v∧ ¬(ZH m).Adj u v)
def ZW (m:Nat) (c:Fin 8→ Bool) (u:Fin 8):Nat :=
 ((EB 8).filter (fun v↦c u !=c v && !qB m u v)).length
lemma ZX (m:Nat) (c:Fin 8→ Bool) (u:Fin 8) :
  ZW m c u=(qq m c u).card:=by
 rw[ZW,ZV]
 congr 1
 ext v
 by_cases h:c u=c v
 ·simp[qq,h]
 ·have ne:u≠v:=fun e↦h (congrArg c e)
  simp[qq,ZH,h,ne]
lemma ZY {m:Nat} {c:Fin 8→ Bool} {a b u v:Fin 8}
  (e:v∈qq m c u):v∈ZQ m c a b u∨(u=a∧v=b)∨(u=b∧v=a):=by
 simp only[qq,ZQ,Bl,BC,true_and] at e ⊢
 tauto
def ZZ (m:Nat) (c:Fin 8→ Bool):Bool :=
 let us:=EB 8
 let d:=ZW m c
 let high:=us.filter (fun v↦decide (1< d v))
 us.all (fun v↦d v ==0) || us.all (fun v↦d v ==1) ||
  us.any (fun v↦decide (2< d v)) ||
  high.any (fun u↦high.any (fun v↦u !=v && (c u ==c v || qB m u v)))
lemma Ya {m:Nat} {c:Fin 8→ Bool} (Dd:ZZ m c=true)
  {a b:Fin 8} (h:ZR m c a b):False:=by
 obtain⟨ab,miss,DX,w,wb,aw,wsub⟩:=h
 have ne:a≠b:=fun e↦ab (congrArg c e)
 have hab:b∈qq m c a:=by simp[qq,ab,miss]
 have Dl (u:Fin 8):(qq m c u).card≤2:=by
  have subset:qq m c u⊆insert (if u=a then b else a) (ZQ m c a b u):=by
   intro v hv
   rcases ZY (a:=a) (b:=b) hv with hh|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact Bp hh
   ·simp
   ·simp[ne.symm]
  exact (AB subset).trans ((Az _ _).trans (by have:=DX u;omega))
 have endpoint (u:Fin 8) (large:1<(qq m c u).card):u=a∨u=b:=by
  by_contra! h
  have subset:qq m c u⊆ZQ m c a b u:=fun v hv ↦
   (ZY (a:=a) (b:=b) hv).resolve_right (by tauto)
  exact (not_le_of_gt large) ((AB subset).trans (DX u))
 simp only[ZZ,Bool.or_eq_true,Gx,Ey,List.any_eq_true,
  List.mem_finRange,true_and,true_implies,beq_iff_eq,bne_iff_ne,EJ,
  decide_eq_true_eq,ZX] at Dd
 rcases Dd with ((empty|one)|big)|hpair
 ·exact (AF.mpr ⟨b,hab⟩).ne' (empty a)
 ·obtain⟨v,hv⟩:=AF.mp (by rw[one w];decide:0<(qq m c w).card)
  have wa:w≠a:=fun e↦aw (congrArg c e.symm)
  have vm:=(ZY (a:=a) (b:=b) hv).resolve_right (by tauto)
  have va:v=a:=By.mp (wsub vm)
  rw[va] at hv
  have e:w∈qq m c a:=by
   simp only[qq,Bl,BC,true_and] at hv ⊢
   exact⟨hv.1.symm,fun e↦hv.2 e.symm⟩
  exact wb (Finset.card_le_one_iff.mp (by rw[one a]) e hab)
 ·obtain⟨u,hu⟩:=big
  exact (not_le_of_gt hu) (Dl u)
 ·obtain⟨u,hu,v,hv,uv,bad⟩:=hpair
  rcases endpoint u hu with rfl|rfl<;>rcases endpoint v hv with rfl|rfl
  ·exact uv rfl
  ·exact bad.elim ab (fun bit↦miss ⟨ne,bit⟩)
  ·exact bad.elim (Ne.symm ab) (fun bit↦miss (show (ZH m).Adj _ _ from⟨ne.symm,bit⟩).symm)
  ·exact uv rfl
def Yb (m:Nat):Bool :=
 (ZT 8).all fun c↦(((EB 8).filter fun v↦ !c v).length !=4) || ZZ m c
def Yc:List Nat:=[222297723,231665139,224315639,218786295]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma Yd:Yb 222297723=true:=by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma Ye:Yb 231665139=true:=by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma Yf:Yb 224315639=true:=by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma Yg:Yb 218786295=true:=by decide
lemma Yh:Yc.all Yb=true:=by
 simp only[Yc,List.all_cons,List.all_nil,Bool.true_and,
  Yd,Ye,Yf,Yg]
def Yi:List (Nat×Nat×(Fin 8→ Fin 8)):=[
 (222297723,222297723,![0,1,2,3,4,5,6,7]),
 (267082743,222297723,![1,0,3,2,5,4,7,6]),
 (231665139,231665139,![0,1,2,3,4,5,6,7]),
 (257616255,231665139,![0,1,4,5,2,3,6,7]),
 (262032639,231665139,![0,4,1,5,2,6,3,7]),
 (225180531,231665139,![0,1,2,3,6,7,4,5]),
 (225402739,231665139,![0,1,2,3,6,4,7,5]),
 (226188155,231665139,![0,1,2,4,6,3,7,5]),
 (229374707,231665139,![0,1,2,3,5,7,4,6]),
 (229596915,231665139,![0,1,2,3,5,4,7,6]),
 (230382331,231665139,![0,1,2,4,5,3,7,6]),
 (254540407,231665139,![0,1,5,3,2,7,4,6]),
 (254762615,231665139,![0,1,5,3,2,4,7,6]),
 (255548031,231665139,![0,1,5,4,2,3,7,6]),
 (224315639,224315639,![0,1,2,3,4,5,6,7]),
 (228224375,224315639,![0,2,1,3,4,6,5,7]),
 (252602875,224315639,![0,2,4,1,6,3,5,7]),
 (264948859,224315639,![1,0,3,2,5,4,7,6]),
 (218786295,218786295,![0,1,2,3,4,5,6,7]),
 (218787195,218786295,![1,0,3,2,5,4,7,6]),
 (219040247,218786295,![0,2,1,3,4,6,5,7]),
 (219072763,218786295,![1,3,0,2,5,7,4,6]),
 (219826679,218786295,![0,2,4,6,1,3,5,7]),
 (219860087,218786295,![1,3,5,7,0,2,4,6]),
 (220096631,218786295,![7,3,5,1,6,2,4,0]),
 (220096755,218786295,![7,3,6,2,5,1,4,0]),
 (220096883,218786295,![7,6,3,2,5,4,1,0]),
 (223266939,218786295,![2,3,0,1,6,7,4,5]),
 (224054387,218786295,![2,3,6,7,0,1,4,5]),
 (227175547,218786295,![2,0,3,1,6,4,7,5]),
 (228248691,218786295,![2,6,3,7,0,4,1,5]),
 (231361655,218786295,![3,1,2,0,7,5,6,4]),
 (231393399,218786295,![3,2,1,0,7,6,5,4]),
 (232409207,218786295,![6,2,4,0,7,3,5,1]),
 (252341371,218786295,![2,0,6,4,3,1,7,5]),
 (252627067,218786295,![2,6,0,4,3,7,1,5]),
 (256526587,218786295,![3,1,7,5,2,0,6,4]),
 (256559347,218786295,![3,2,7,6,1,0,5,4]),
 (256788723,218786295,![6,2,7,3,4,0,5,1]),
 (260721019,218786295,![3,7,1,5,2,6,0,4]),
 (260722035,218786295,![3,7,2,6,1,5,0,4]),
 (260729203,218786295,![6,7,2,3,4,5,0,1])]
lemma Yj:Yi.map jl=ZG:=by decide
def Yk (d:Nat×Nat×(Fin 8→ Fin 8)):Prop :=
 d.2.1∈Yc∧Es d.2.2 ∧
  ∀a b,(ZH d.1).Adj a b↔(ZH d.2.1).Adj (d.2.2 a) (d.2.2 b)
private instance (d:Nat×Nat×(Fin 8→ Fin 8)):Decidable (Yk d):=by
 unfold Yk
 infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma Yl:Yi.all (fun d↦decide (Yk d))=true:=by
 decide
lemma Ym {m:Nat} (hm:m∈Yc):ZS m:=by
 intro c hc a b h
 have hcolorCount:((EB 8).filter fun v↦ !c v).length=4:=by
  rw[ZV]
  simpa only[Bool.not_eq_true'] using hc
 have hrow:=Ey.mp (Ey.mp Yh m hm) c (ZU 8 c)
 simp only[hcolorCount,bne_self_eq_false,Bool.false_or] at hrow
 exact Ya hrow h
lemma Yn {m:Nat} (hm:m∈Yc)
  {G H:CL (Fin 8)} (hle:G≤ ZH m) (hstep:GC G H) :
  H≤ ZH m:=by
 obtain⟨a,b,_,_,hchange,f,hcube,x,y,hxy,hxa,hyb⟩:=hstep
 let emb:=ZC.toEmbedding.trans f
 let p:=Gv emb emb.injective.bijective_of_finite
 have hp (i:Fin 8):p i=f (qp i):=rfl
 let c:Fin 8→ Bool:=qC∘p.symm
 have hc:(jd.filter (fun v↦c v=false)).card=4:=by
  have heq:(jd.filter (fun i↦qC i=false)).map p.toEmbedding =
    jd.filter (fun v↦c v=false):=by
   ext v
   simp only[Bs,Bl,BC,true_and]
   constructor
   ·rintro⟨i,hi,rfl⟩
    simpa only[c,Ev,Equiv.toEmbedding_apply,Gw] using hi
   ·intro hv
    exact⟨p.symm v,hv,p.apply_symm_apply v⟩
  rw[←heq,Finset.card_map,ZN]
 have hcrown:qy.Adj (p.symm a) (p.symm b):=by
  have hx:qp (p.symm a)=x:=f.injective (by rw[←hp,p.apply_symm_apply,hxa])
  have hy:qp (p.symm b)=y:=f.injective (by rw[←hp,p.apply_symm_apply,hyb])
  change cube.Adj (qp (p.symm a)) (qp (p.symm b))
  simpa only[hx,hy] using hxy
 have onlyMissing (u v:Fin 8) (h:v∈ZQ m c a b u) :
   v=p (ZM (p.symm u)):=by
  simp only[ZQ,Bl,BC,true_and] at h
  by_contra hne
  have hv:p.symm v≠ZM (p.symm u):=fun hv↦hne (by rw[←hv,p.apply_symm_apply])
  have hadj:=(crown8 (p.symm u) (p.symm v)).2 ⟨h.1,hv⟩
  have hH:H.Adj u v:=by
   simpa only[←hp,Equiv.apply_symm_apply] using hcube _ _ hadj
  rcases (hchange u v).mp hH with hG|he|he
  ·exact h.2 (Or.inl (hle hG))
  ·exact h.2 (Or.inr (Or.inl he))
  ·exact h.2 (Or.inr (Or.inr he))
 have hnew:(ZH m).Adj a b:=by
  by_contra hn
  have hcheck:ZS m:=Ym hm
  have hadj:=(crown8 _ _).1 hcrown
  refine hcheck c hc a b ⟨hadj.1,hn,?_,?_⟩
  ·intro u
   exact Finset.card_le_one_iff.2 fun hv hw↦(onlyMissing _ _ hv).trans (onlyMissing _ _ hw).symm
  ·let w:=p (ZM (p.symm a))
   have hw:p.symm w=ZM (p.symm a):=p.symm_apply_apply _
   refine⟨w,fun he↦hadj.2 (he▸hw),?_,?_⟩
   ·change qC (p.symm a)≠qC (p.symm w)
    rw[hw]
    exact ZO _
   ·intro v hv
    rw[By,onlyMissing _ _ hv,hw,ZP,p.apply_symm_apply]
 intro u v huv
 rcases (hchange u v).mp huv with huv|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact hle huv
 ·exact hnew
 ·exact hnew.symm
def Yo (i:Fin 16):Sym2 (Fin 8):=s((ZE i).1,(ZE i).2)
lemma Yp: ∀i:Fin 16,(ZE i).1<(ZE i).2:=by decide
lemma Yq (S:CM (Sym2 (Fin 8))) (hs:S.card≤3)
  (he: ∀e∈S,∃i,Yo i=e) :
  ∃i j k:Fin 16,S⊆{Yo i,Yo j,Yo k}:=by
 interval_cases hs':S.card
 ·rw[At.mp hs']
  exact⟨0,0,0,Finset.empty_subset _⟩
 ·obtain⟨e,rfl⟩:=Ao.mp hs'
  obtain⟨i,rfl⟩:=he e (by simp)
  exact⟨i,i,i,by simp⟩
 ·obtain⟨e,d,_,rfl⟩:=Ar.mp hs'
  obtain⟨i,rfl⟩:=he e (by simp)
  obtain⟨j,rfl⟩:=he d (by simp)
  exact⟨i,j,j,by simp⟩
 ·obtain⟨e,d,g,_,_,_,rfl⟩:=Aq.mp hs'
  obtain⟨i,rfl⟩:=he e (by simp)
  obtain⟨j,rfl⟩:=he d (by simp)
  obtain⟨k,rfl⟩:=he g (by simp)
  exact⟨i,j,k,le_rfl⟩
lemma Yr (G:CL (Fin 8)) [DecidableRel G.Adj]
  (hQ:qy≤ G) (hsmall:G.edgeFinset.card≤15) :
  ∃m∈ZG,G≤ ZH m:=by
 let S:=G.edgeFinset \ qy.edgeFinset
 have hsub:qy.edgeFinset⊆G.edgeFinset:=by
  intro e
  refine Sym2.inductionOn e fun u v↦ ?_
  simpa only[Fr,Fs] using @hQ u v
 have hcount:S.card≤3:=by
  dsimp only[S]
  rw[AJ hsub,ZD]
  omega
 have hcanon (a b:Fin 8) (hab:a< b) (h:s(a,b)∈S) :
   ∃i,Yo i=s(a,b):=by
  have hn: ¬qy.Adj a b:=by
   simpa only[Fr,Fs] using (Bw.mp h).2
  obtain⟨i,hi⟩:=ZF a b hab hn
  exact⟨i,by simp[Yo,hi]⟩
 have hE (e:Sym2 (Fin 8)) (he:e∈S): ∃i,Yo i=e:=by
  induction e using Sym2.inductionOn with
  | _ a b =>
   have ha:G.Adj a b:=by
    simpa only[Fr,Fs] using (Bw.mp he).1
   rcases lt_or_gt_of_ne (G.ne_of_adj ha) with hab|hba
   ·exact hcanon a b hab he
   ·rw[Gd] at he ⊢
    exact hcanon b a hba he
 obtain⟨i,j,k,hijk⟩:=Yq S hcount hE
 obtain⟨m,hm,hbit⟩:=List.any_eq_true.mp (ZL i j k)
 simp only[Gx] at hbit
 have hbase:qy≤ ZH m :=
  show ∀a b,qy.Adj a b→(ZH m).Adj a b from
   of_decide_eq_true (Ey.mp ZI m hm)
 have hextra (l:Fin 16) (hl:ZK m l=true) :
   Yo l∈(ZH m).edgeFinset:=by
  rw[Yo,Fr,Fs]
  exact⟨ne_of_lt (Yp l),hl⟩
 refine⟨m,hm,?_⟩
 intro a b hab
 by_cases ha:qy.Adj a b
 ·exact hbase ha
 have hs:s(a,b)∈S:=by
  simpa only[S,Bw,Fr,Fs] using And.intro hab ha
 have hlist:=hijk hs
 simp only[Bo,By] at hlist
 have hcov:s(a,b)∈(ZH m).edgeFinset:=by
  rcases hlist with h|h|h
  ·rw[h];exact hextra i hbit.1.1
  ·rw[h];exact hextra j hbit.1.2
  ·rw[h];exact hextra k hbit.2
 simpa only[Fr,Fs] using hcov
lemma Ys {n:Nat} (p:Fin n ≃ Fin n) {G H:CL (Fin n)}
  (h:GC G H):GC (G.comap p) (H.comap p):=by
 obtain⟨a,b,hab,hn,hchange,f,hf,x,y,hxy,hxa,hyb⟩:=h
 refine⟨p.symm a,p.symm b,fun h↦hab (p.symm.injective h),?_,?_,
  f.trans p.symm.toEmbedding,?_,⟨x,y,hxy,?_,?_⟩⟩
 ·simpa only[Fk,p.apply_symm_apply] using hn
 ·intro u v
  simpa only[Fk,←Equiv.eq_symm_apply] using hchange (p u) (p v)
 ·intro z w hzw
  simpa only[Fk,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
   p.apply_symm_apply] using hf z w hzw
 ·simp[hxa]
 ·simp[hyb]
lemma Yt {m:Nat} (hm:m∈ZG)
  {G H:CL (Fin 8)} (hle:G≤ ZH m) (hstep:GC G H) :
  H≤ ZH m:=by
 rw[←Yj,EK] at hm
 obtain⟨⟨m',base,f⟩,hm,rfl⟩:=hm
 have hrel:=of_decide_eq_true (Ey.mp Yl (m',base,f) hm)
 obtain⟨hbase,hbij,hrel⟩:=hrel
 let p:=Gv f hbij
 have hle':G.comap p.symm≤ ZH base:=by
  intro u v h
  simpa only[←show ∀x,p x=f x from fun _↦rfl,Equiv.apply_symm_apply] using
   (hrel (p.symm u) (p.symm v)).mp (hle h)
 have hstep':=Yn hbase hle' (Ys p.symm hstep)
 intro u v h
 apply (hrel u v).mpr
 change (ZH base).Adj (p u) (p v)
 apply hstep'
 change H.Adj (p.symm (p u)) (p.symm (p v))
 simpa only[Gw] using h
lemma Yu {n:Nat} {G H:CL (Fin n)}
  (h:GC G H):H.edgeSet.ncard=G.edgeSet.ncard+1:=by
 obtain⟨a,b,hab,hn,hchange,_⟩:=h
 have heq:H=G⊔jh a b:=by
  ext u v
  rw[Ft,Fo,hchange]
  grind
 rw[heq,←Fj,FH,
  SimpleGraph.card_edgeFinset_sup_edge G hn hab,←Fj,FH]
lemma Yv (G:CL (Fin 8)) (h:GB G) :
  15≤ G.edgeSet.ncard:=by
 by_contra hlt
 obtain⟨s,Zh,hG,htop,hstep⟩:=h
 cases s with
 | zero =>
  have heq:G= ⊤ :=hG.symm.trans htop
  have htopCard:(⊤ :CL (Fin 8)).edgeSet.ncard=28:=by
   rw[←Fj,FH,
    Fh,FO]
   decide
  rw[heq,htopCard] at hlt
  omega
 | succ s =>
  have hfirst:GC (Zh 0) (Zh (1:Fin (s+2))):=hstep 0
  have hplus:=Yu hfirst
  rw[hG] at hplus
  obtain⟨a,b,_,_,_,f,hf,_⟩:=hfirst
  let emb:=ZC.toEmbedding.trans f
  let p:=Gv emb emb.injective.bijective_of_finite
  have hp (i:Fin 8):p i=f (qp i):=rfl
  let J:=(Zh (1:Fin (s+2))).comap p
  have hQ:qy≤ J:=by
   intro a b hab
   simpa only[J,Fk,hp] using hf _ _ hab
  have hjcard:J.edgeFinset.card≤15:=by
   rw[(SimpleGraph.Iso.comap p _).card_edgeFinset_eq,←FH,
    Fj,hplus]
   omega
  obtain⟨m,hm,hJ⟩:=Yr J hQ hjcard
  have hadd (i:Fin s):GC
    ((Zh i.succ.castSucc).comap p) ((Zh i.succ.succ).comap p) :=
   Ys p (hstep i.succ)
  have hstages (i:Fin (s+1)):(Zh i.succ).comap p≤ ZH m:=by
   induction i using Fin.induction with
   | zero => exact hJ
   | succ i hi =>
    exact Yt hm hi (by simpa only[Fin.succ_castSucc] using hadd i)
  have hfinal:=hstages (jy s)
  rw[FZ,htop,SimpleGraph.comap_top p.injective] at hfinal
  have hproper: ∃a b:Fin 8,a< b∧ ¬(ZH m).Adj a b :=
   of_decide_eq_true (Ey.mp ZJ m hm)
  obtain⟨a,b,hab,hn⟩:=hproper
  exact hn (hfinal (by simpa using hab.ne:(⊤ :CL (Fin 8)).Adj a b))
end Dq
namespace Dr
lemma Yw (n:ℕ) (hn:n≤7) :
  HasWeakSaturationNumber n (proposedValue n):=by
 have topCard:(⊤ :CL (Fin n)).edgeSet.ncard=n.choose 2:=by
  rw[←Fj,FH,
   Fh,FO]
 have onlyTop (G:CL (Fin n)) (h:GB G):G= ⊤ :=by
  obtain⟨s,stages,hG,htop,hstep⟩:=h
  cases s with
  | zero => exact hG.symm.trans htop
  | succ s =>
   obtain⟨_,_,_,_,_,f,_,_⟩:=hstep 0
   have hcard:=Fintype.card_le_of_injective f f.injective
   simp[CubeVertex] at hcard
   omega
 rw[proposedValue,if_pos hn]
 refine⟨⟨⊤,⟨0,fun _↦ ⊤,rfl,rfl,?_⟩,topCard⟩,?_⟩
 ·exact fun i↦FX i
 ·intro G h
  rw[onlyTop G h,topCard]
private inductive Do {n:ℕ}:CL (Fin n)→ CL (Fin n)→ Prop
 | refl (G):Do G G
 | cons {G H I}:GC G H→ Do H I→ Do G I
lemma Do.qH {n:ℕ} {G H:CL (Fin n)}
  (h:Do G H) :
  ∃(Zg:ℕ) (Zh:Fin (Zg+1)→ CL (Fin n)),
   Zh 0=G∧Zh (jy Zg)=H ∧
    ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ):=by
 induction h with
 | refl G =>
  exact⟨0,fun _↦G,rfl,rfl,fun i↦FX i⟩
 | @cons G I H hstep _ ih =>
  obtain⟨s,stages,hI,hH,hstages⟩:=ih
  refine⟨s+1,Fin.cons G stages,Fin.cons_zero _ _,?_,?_⟩
  ·rw[←FZ,Fin.cons_succ,hH]
  ·intro i
   refine Fin.cases ?_ (fun j↦ ?_) i
   ·simpa[hI] using hstep
   ·simpa[Fin.castSucc_succ] using hstages j
abbrev qD (n:ℕ):=Fin n×Fin n
def qE {n:ℕ} (E:List (qD n)):CL (Fin n) :=
 ji (fun x y↦(x,y)∈E)
local instance {n:ℕ} (E:List (qD n)):DecidableRel (qE E).Adj :=
 inferInstanceAs (DecidableRel (ji (fun x y↦(x,y)∈E)).Adj)
def qo (u:Fin 8):CubeVertex:=fun i↦u.val.testBit i.val
lemma Yx:Es qo:=by decide
def qF:Fin 8 ≃ CubeVertex:=Gv qo Yx
local instance (x y:CubeVertex):Decidable (cube.Adj x y):=by
 unfold cube ji ExistsUnique
 infer_instance
lemma Yy {n:ℕ} (E:List (qD n)) (u v:Fin n)
  (p:Fin 8→ Fin n) (i j:Fin 8)
  (hDiff:u≠v) (hMissing: ¬(qE E).Adj u v)
  (hInjective:Et p)
  (hEdges: ∀x y:Fin 8,cube.Adj (qo x) (qo y) →
   (qE ((u,v)::E)).Adj (p x) (p y))
  (hNew:cube.Adj (qo i) (qo j)) (hi:p i=u) (hj:p j=v) :
  GC (qE E) (qE ((u,v)::E)):=by
 let f:=qF.symm.toEmbedding.trans ⟨p,hInjective⟩
 have hf (x:Fin 8):f (qo x)=p x:=by
  change p (qF.symm (qF x))=p x
  rw[Gw]
 refine⟨u,v,hDiff,hMissing,?_,f,?_,⟨qo i,qo j,hNew,?_,?_⟩⟩
 ·intro x y
  change (x≠y∧((x,y)∈(u,v)::E∨(y,x)∈(u,v)::E)) ↔
   (x≠y∧((x,y)∈E∨(y,x)∈E)) ∨
    (x=u∧y=v)∨(x=v∧y=u)
  simp only[EG,Prod.mk.injEq]
  grind
 ·intro x y hxy
  obtain⟨a,rfl⟩:=Yx.surjective x
  obtain⟨b,rfl⟩:=Yx.surjective y
  simpa only[hf] using hEdges a b hxy
 ·simpa only[hf] using hi
 ·simpa only[hf] using hj
lemma Yz {n:ℕ} (E:List (qD n))
  (h: ∀u v,u≠v→(qE E).Adj u v):qE E= ⊤ :=by
 ext u v
 exact⟨fun huv↦(qE E).ne_of_adj huv,h u v⟩
lemma YA {n:ℕ} (E:List (qD n)) :
  (qE E).edgeSet.ncard=(qE E).edgeFinset.card:=by
 rw[←Fj,FH]
lemma Do.trans {n:ℕ} {G H I:CL (Fin n)}
  (h:Do G H) (h':Do H I):Do G I:=by
 induction h with
 | refl => exact h'
 | cons hstep _ ih => exact .cons hstep (ih h')
lemma Do.mono {n:ℕ} {G H:CL (Fin n)}
  (h:Do G H):G≤ H:=by
 induction h with
 | refl => exact le_rfl
 | cons hstep _ ih =>
  obtain⟨_,_,_,_,he,_,_,_⟩:=hstep
  exact le_trans (fun _ _ hAdj↦(he _ _).2 (Or.inl hAdj)) ih
lemma YB {n:ℕ} {G H:CL (Fin n)}
  (J:CL (Fin n)) (h:GC G H) :
  Do (G⊔J) (H⊔J):=by
 obtain⟨a,b,hab,hmiss,hadd,f,hf,x,y,hxy,hx,hy⟩:=h
 by_cases hJ:J.Adj a b
 ·have heq:H⊔J=G⊔J:=by
   ext u v
   simp only[Ft,hadd]
   have hs:J.Adj b a:=hJ.symm
   grind
  rw[heq]
  exact .refl _
 ·refine .cons ⟨a,b,hab,?_,?_,f,?_,x,y,hxy,hx,hy⟩ (.refl _)
  ·exact fun h↦h.elim hmiss hJ
  ·intro u v
   simp only[Ft,hadd]
   tauto
  ·exact fun u v huv↦Or.inl (hf u v huv)
lemma Do.sup {n:ℕ} {G H:CL (Fin n)}
  (h:Do G H) (J:CL (Fin n)) :
  Do (G⊔J) (H⊔J):=by
 induction h with
 | refl => exact .refl _
 | cons hstep _ ih => exact (YB J hstep).trans ih
lemma mapStep {m n:ℕ} {G H:CL (Fin m)} (e:Fin m↪Fin n)
  (h:GC G H):GC (G.map e) (H.map e):=by
 obtain⟨a,b,hab,hmiss,hadd,f,hf,x,y,hxy,hx,hy⟩:=h
 refine⟨e a,e b,e.injective.ne hab,
  fun he↦hmiss (Fq.mp he),?_,f.trans e,?_,
  x,y,hxy,congrArg e hx,congrArg e hy⟩
 ·intro u v
  constructor
  ·intro huv
   obtain⟨i,j,hij,hi,hj⟩:=(Fp e H u v).1 huv
   rcases (hadd i j).1 hij with hij|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact Or.inl ((Fp e G u v).2 ⟨i,j,hij,hi,hj⟩)
   ·exact Or.inr (Or.inl ⟨hi.symm,hj.symm⟩)
   ·exact Or.inr (Or.inr ⟨hi.symm,hj.symm⟩)
  ·rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
   ·obtain⟨i,j,hij,hi,hj⟩:=(Fp e G u v).1 h
    exact (Fp e H u v).2 ⟨i,j,(hadd _ _).2 (Or.inl hij),hi,hj⟩
   ·exact Fq.mpr ((hadd a b).2 (Or.inr (Or.inl ⟨rfl,rfl⟩)))
   ·exact Fq.mpr ((hadd b a).2 (Or.inr (Or.inr ⟨rfl,rfl⟩)))
 ·exact fun u v huv↦Fq.mpr (hf u v huv)
lemma Do.map {m n:ℕ} {G H:CL (Fin m)} (h:Do G H)
  (e:Fin m↪Fin n):Do (G.map e) (H.map e):=by
 induction h with
 | refl => exact .refl _
 | cons hstep _ ih => exact .cons (mapStep e hstep) ih
def YC:List (qD 8) :=
 [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]
lemma YD: ∀x y:Fin 8,
  cube.Adj (qo x) (qo y)↔(x,y)∈YC∨(y,x)∈YC:=by decide
lemma YE: ∀e∈YC,e.1≠e.2:=by decide
lemma YF {n:ℕ} (G:CL (Fin n))
  (p:Fin 8→ Fin n) (hinj:Et p)
  (he: ∀e∈YC,(G⊔jh (p 0) (p 1)).Adj (p e.1) (p e.2)) :
  Do G (G⊔jh (p 0) (p 1)):=by
 let f:=qF.symm.toEmbedding.trans ⟨p,hinj⟩
 have hf (x:Fin 8):f (qo x)=p x:=by
  change p (qF.symm (qF x))=p x
  rw[Gw]
 have hne:p 0≠p 1:=hinj.ne (by decide)
 by_cases h:G.Adj (p 0) (p 1)
 ·have hed:jh (p 0) (p 1)≤ G:=by
   intro u v huv
   rcases ((Fo _ _ _ _).1 huv).1 with⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact h
   ·exact h.symm
  rw[sup_eq_left.mpr hed]
  exact .refl _
 ·refine .cons ⟨p 0,p 1,hne,h,?_,f,?_,qo 0,qo 1,by decide,hf 0,hf 1⟩
   (.refl _)
  ·intro u v
   simp only[Ft,Fo]
   grind
  ·intro x y hxy
   obtain⟨a,rfl⟩:=Yx.surjective x
   obtain⟨b,rfl⟩:=Yx.surjective y
   rw[hf,hf]
   rcases (YD a b).1 hxy with hh|hh
   ·exact he (a,b) hh
   ·exact (he (b,a) hh).symm
lemma YG {n:ℕ} (G:CL (Fin n)) (K:CM (Fin n))
  (hK:G.IsClique (K:Set (Fin n))) (hcard:7≤ K.card)
  {z a b c:Fin n} (hz:z∉K) (ha:a∈K) (hb:b∈K) (hc:c∈K)
  (hab:a≠b) (hca:c≠a) (hcb:c≠b)
  (hza:G.Adj z a) (hzb:G.Adj z b) :
  Do G (G⊔jh z c):=by
 let T:=K \ ({a,b,c}:CM (Fin n))
 have hT:4≤ T.card:=by
  have hsmall:({a,b,c}:CM (Fin n)).card≤3:=by
   grw [Az,Az,AK]
  have hd:=Finset.le_card_sdiff ({a,b,c}:CM (Fin n)) K
  change 4≤(K \ {a,b,c}).card
  omega
 have hcard':FM (Fin 4)≤ FM T:=by simpa using hT
 obtain⟨q⟩:=Function.Embedding.nonempty_of_card_le hcard'
 let g (i:Fin 4):=(q i).val
 have hg:Et g:=Subtype.val_injective.comp q.injective
 have hMem (i:Fin 4):g i∈K :=
  (Bw.mp (q i).property).1
 have hAbs (i:Fin 4):g i≠a∧g i≠b∧g i≠c:=by
  simpa[g] using (Bw.mp (q i).property).2
 have hNe (i:Fin 4):z≠g i:=fun he↦hz (he▸hMem i)
 have hza':z≠a:=fun he↦hz (he▸ha)
 have hzb':z≠b:=fun he↦hz (he▸hb)
 have hzc':z≠c:=fun he↦hz (he▸hc)
 let p:Fin 8→ Fin n:= ![z,c,a,g 0,b,g 1,g 2,g 3]
 have hp:Et p:=by
  rw[←ER]
  have hgg {i j:Fin 4} (h:i≠j):=hg.ne h
  have h0:=hAbs 0
  have h1:=hAbs 1
  have h2:=hAbs 2
  have h3:=hAbs 3
  have hn0:=hNe 0
  have hn1:=hNe 1
  have hn2:=hNe 2
  have hn3:=hNe 3
  have hg01:=hgg (i:=0) (j:=1) (by decide)
  have hg02:=hgg (i:=0) (j:=2) (by decide)
  have hg03:=hgg (i:=0) (j:=3) (by decide)
  have hg12:=hgg (i:=1) (j:=2) (by decide)
  have hg13:=hgg (i:=1) (j:=3) (by decide)
  have hg23:=hgg (i:=2) (j:=3) (by decide)
  simp only[p,ET,EU,Gz,Gy,
   EP,EG,ES,EQ,or_false,and_true]
  grind
 have hpk (i:Fin 8) (hi:i≠0):p i∈K:=by
  fin_cases i<;>simp_all[p]
 change Do G (G⊔jh (p 0) (p 1))
 refine YF G p hp ?_
 intro e he
 by_cases h:e.1=0
 ·have he':e.2=1∨e.2=2∨e.2=4:=by
   rcases e with⟨e1,e2⟩
   simp only at h
   subst e1
   simpa[YC] using he
  rcases he' with h'|h'|h'
  ·simpa only[h,h',p,Gz,Matrix.cons_val_one]
    using (show (G⊔jh z c).Adj z c from Or.inr
     ((Fo _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,hzc'⟩))
  ·exact Or.inl (by simpa[h,h',p] using hza)
  ·exact Or.inl (by simpa[h,h',p] using hzb)
 ·have h':e.2≠0:=by
   rcases e with⟨e1,e2⟩
   intro hh
   simp only at hh
   subst e2
   simp[YC] at he
  exact Or.inl (hK (hpk e.1 h) (hpk e.2 h') (hp.ne (YE e he)))
lemma qG {n:ℕ} (G:CL (Fin n)) (K:CM (Fin n))
  (hK:G.IsClique (K:Set (Fin n))) (hcard:7≤ K.card)
  {z a b:Fin n} (hz:z∉K) (ha:a∈K) (hb:b∈K)
  (hab:a≠b) (hza:G.Adj z a) (hzb:G.Adj z b) :
  ∃H,Do G H∧H.IsClique (↑(insert z K):Set (Fin n)):=by
 have go (T:CM (Fin n)) (hs:T⊆K) :
   ∃H,Do G H∧ ∀v∈T,H.Adj z v:=by
  induction T using EY with
  | empty => exact⟨G,.refl _,by simp⟩
  | @insert c T hci ih =>
   have hc:c∈K:=hs (Bq _ _)
   obtain⟨H,hGH,hT⟩:=ih (fun v hv↦hs (Bp hv))
   have hA:=hGH.mono hza
   have hB:=hGH.mono hzb
   by_cases hcz:H.Adj z c
   ·exact⟨H,hGH,fun v hv↦(Bo.mp hv).elim (·▸hcz) (hT v)⟩
   ·have hca:c≠a:=fun h↦hcz (h▸hA)
    have hcb:c≠b:=fun h↦hcz (h▸hB)
    have he:=YG H K (hK.mono hGH.mono) hcard hz ha hb hc hab hca hcb hA hB
    have hnew:(H⊔jh z c).Adj z c:=Or.inr
     ((Fo _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,fun he↦hz (he▸hc)⟩)
    exact⟨_,hGH.trans he,fun v hv↦(Bo.mp hv).elim (·▸hnew)
     (fun ht↦Or.inl (hT v ht))⟩
 obtain⟨H,hGH,hAll⟩:=go K (fun _ h↦h)
 refine⟨H,hGH,?_⟩
 intro u hu v hv hne
 change u∈insert z K at hu
 change v∈insert z K at hv
 rcases Bo.mp hu with rfl|hu'
 ·rcases Bo.mp hv with rfl|hv'
  ·exact False.elim (hne rfl)
  ·exact hAll v hv'
 ·rcases Bo.mp hv with rfl|hv'
  ·exact (hAll u hu').symm
  ·exact hGH.mono (hK hu' hv' hne)
lemma YH {n:ℕ} (G:CL (Fin n)) (p:Fin 8→ Fin n)
  (h01:G.Adj (p 0) (p 1)) (h02:G.Adj (p 0) (p 2)) (h04:G.Adj (p 0) (p 4))
  (h13:G.Adj (p 1) (p 3)) (h15:G.Adj (p 1) (p 5)) (h23:G.Adj (p 2) (p 3))
  (h26:G.Adj (p 2) (p 6)) (h37:G.Adj (p 3) (p 7)) (h45:G.Adj (p 4) (p 5))
  (h46:G.Adj (p 4) (p 6)) (h57:G.Adj (p 5) (p 7)) (h67:G.Adj (p 6) (p 7)) :
  ∀e∈YC,G.Adj (p e.1) (p e.2):=by
 rintro⟨u,v⟩ he
 simp[YC] at he
 rcases he with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
  ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
  ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption
lemma YI {n:ℕ} {a b:Fin n} (hne:a≠b) :
  (jh a b).Adj a b :=
 (Fo _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,hne⟩
lemma YJ {n:ℕ} (G:CL (Fin n)) (K:CM (Fin n))
  (hK:G.IsClique (K:Set (Fin n))) (hcard:7≤ K.card)
  (v:Fin 4↪Fin n) (k:Fin 5↪Fin n)
  (hv: ∀i,v i∉K) (hk: ∀i,k i∈K)
  (hcover: ∀x,x∈K∨ ∃i,v i=x)
  (h01:G.Adj (v 0) (v 1)) (h12:G.Adj (v 1) (v 2)) (h23:G.Adj (v 2) (v 3))
  (hvK: ∀i:Fin 4,G.Adj (v i) (k (i.castSucc))) :
  Do G ⊤ :=by
 have hvk (i:Fin 4) (j:Fin 5):v i≠k j:=fun h↦hv i (h▸hk j)
 have hKK {i j:Fin 5} (h:i≠j):G.Adj (k i) (k j) :=
  hK (hk i) (hk j) (k.injective.ne h)
 let p:Fin 8→ Fin n:= ![v 0,v 3,v 1,v 2,k 0,k 3,k 1,k 2]
 let q:Fin 8→ Fin n:= ![v 0,k 4,v 3,k 3,v 1,k 1,v 2,k 2]
 have hp:Et p:=by
  rw[←ER]
  simp only[p,ET,EU,Gz,Gy,
   EP,EG,ES,EQ,or_false,and_true,
   v.injective.eq_iff,k.injective.eq_iff]
  simp[hvk]
 have hq:Et q:=by
  rw[←ER]
  simp only[q,ET,EU,Gz,Gy,
   EP,EG,ES,EQ,or_false,and_true,
   v.injective.eq_iff,k.injective.eq_iff]
  simp[hvk,Ne.symm (hvk _ _)]
 let G₁:=G⊔jh (v 0) (v 3)
 let G₂:=G₁⊔jh (v 0) (k 4)
 have r₁:Do G G₁:=by
  change Do G (G⊔jh (p 0) (p 1))
  apply YF G p hp
  apply YH
  ·exact Or.inr (YI (v.injective.ne (by decide)))
  ·exact Or.inl h01
  ·exact Or.inl (hvK 0)
  ·exact Or.inl h23.symm
  ·exact Or.inl (hvK 3)
  ·exact Or.inl h12
  ·exact Or.inl (hvK 1)
  ·exact Or.inl (hvK 2)
  ·exact Or.inl (hKK (by decide))
  ·exact Or.inl (hKK (by decide))
  ·exact Or.inl (hKK (by decide))
  ·exact Or.inl (hKK (by decide))
 have r₂:Do G₁ G₂:=by
  change Do G₁ (G₁⊔jh (q 0) (q 1))
  apply YF G₁ q hq
  apply YH
  ·exact Or.inr (YI (hvk 0 4))
  ·exact Or.inl (Or.inr (YI (v.injective.ne (by decide))))
  ·exact Or.inl (Or.inl h01)
  ·exact Or.inl (Or.inl (hKK (by decide)))
  ·exact Or.inl (Or.inl (hKK (by decide)))
  ·exact Or.inl (Or.inl (hvK 3))
  ·exact Or.inl (Or.inl h23.symm)
  ·exact Or.inl (Or.inl (hKK (by decide)))
  ·exact Or.inl (Or.inl (hvK 1))
  ·exact Or.inl (Or.inl h12)
  ·exact Or.inl (Or.inl (hKK (by decide)))
  ·exact Or.inl (Or.inl (hvK 2))
 have r:Do G G₂:=r₁.trans r₂
 let K₀:=insert (v 0) K
 let K₁:=insert (v 1) K₀
 let K₃:=insert (v 3) K₁
 let K₂:=insert (v 2) K₃
 have hcard₀:7≤ K₀.card:=hcard.trans (AB (BN _ _))
 have hcard₁:7≤ K₁.card:=hcard₀.trans (AB (BN _ _))
 have hcard₃:7≤ K₃.card:=hcard₁.trans (AB (BN _ _))
 have v01:v 0≠v 1:=v.injective.ne (by decide)
 have v03:v 0≠v 3:=v.injective.ne (by decide)
 have v02:v 0≠v 2:=v.injective.ne (by decide)
 have v13:v 1≠v 3:=v.injective.ne (by decide)
 have v12:v 1≠v 2:=v.injective.ne (by decide)
 have v23:v 2≠v 3:=v.injective.ne (by decide)
 have hn₁:v 1∉K₀:=by simp[K₀,v01.symm,hv]
 have hn₃:v 3∉K₁:=by simp[K₁,K₀,v03.symm,v13.symm,hv]
 have hn₂:v 2∉K₃:=by simp[K₃,K₁,K₀,v23,v02.symm,v12.symm,hv]
 obtain⟨H₀,R₀,C₀⟩:=qG G₂ K (hK.mono r.mono) hcard (hv 0) (hk 0) (hk 4)
  (k.injective.ne (by decide)) (r.mono (hvK 0)) (Or.inr (YI (hvk 0 4)))
 obtain⟨H₁,R₁,C₁⟩:=qG H₀ K₀ C₀ hcard₀ hn₁ (Bq _ _)
  (Bp (hk 1)) (hvk 0 1)
  ((r.trans R₀).mono h01.symm) ((r.trans R₀).mono (hvK 1))
 obtain⟨H₃,R₃,C₃⟩:=qG H₁ K₁ C₁ hcard₁ hn₃
  (Bp (Bq _ _))
  (Bp (Bp (hk 3))) (hvk 0 3)
  ((r₂.trans (R₀.trans R₁)).mono (Or.inr (YI v03))).symm
  ((r.trans (R₀.trans R₁)).mono (hvK 3))
 obtain⟨H₂,R₂,C₂⟩:=qG H₃ K₃ C₃ hcard₃ hn₂
  (Bp (Bq _ _))
  (Bq _ _) v13
  ((r.trans (R₀.trans (R₁.trans R₃))).mono h12.symm)
  ((r.trans (R₀.trans (R₁.trans R₃))).mono h23)
 have hkAll (x:Fin n):x∈K₂:=by
  rcases hcover x with hx|⟨i,hi⟩
  ·simp[K₂,K₃,K₁,K₀,hx]
  ·subst x
   fin_cases i<;>simp[K₂,K₃,K₁,K₀]
 have ht:H₂= ⊤ :=by
  ext a b
  exact⟨H₂.ne_of_adj,C₂ (hkAll a) (hkAll b)⟩
 rw[←ht]
 exact r.trans (R₀.trans (R₁.trans (R₃.trans R₂)))
lemma YK {n s:ℕ} (F:Fin (s+1)→ CL (Fin n))
  (h: ∀i:Fin s,GC (F i.castSucc) (F i.succ)) :
  Do (F 0) (F (jy s)):=by
 induction s with
 | zero => exact .refl _
 | succ s ih =>
  let DB:Fin (s+1)→ CL (Fin n):=fun i↦F i.succ
  have hRest (i:Fin s):GC (DB i.castSucc) (DB i.succ):=by
   simpa[DB,Fin.castSucc_succ] using h i.succ
  have hFirst:GC (F 0) (DB 0):=h 0
  simpa[DB,FZ] using Do.cons hFirst (ih DB hRest)
lemma YL {n:ℕ} {G:CL (Fin n)} (h:GB G) :
  Do G ⊤ :=by
 obtain⟨s,F,h0,hl,hstages⟩:=h
 simpa[h0,hl] using YK F hstages
def YM:List (qD 8):=[(0,1),(1,2),(2,3),(0,4),(1,5),(2,6),(3,7)]
lemma YN:(qE YM).edgeSet.ncard=7:=by
 rw[YA]
 decide
lemma YO :
  ∀a b:Fin 8,(qE YM).Adj a b→ a.val<4∨b.val<4:=by decide
lemma YP (i:Fin 4) :
  (qE YM).Adj (Fin.castAdd 4 i) (Fin.natAdd 4 i):=by
 fin_cases i<;>decide
lemma YQ {n m:ℕ} (hn:7≤ n) {G:CL (Fin n)}
  (hG:GB G) (hm:G.edgeSet.ncard=m) :
  ∃H:CL (Fin (n+4)),GB H∧H.edgeSet.ncard=m+7:=by
 let e:Fin n↪Fin (n+4):=Fin.castAddEmb 4
 let K:CM (Fin (n+4)):=jd.map e
 let v:Fin 4↪Fin (n+4):=Fin.natAddEmb n
 let k:Fin 5↪Fin (n+4):=(Fin.castLEEmb (by omega:5≤ n)).trans e
 have hCore (x:Fin (n+4)):x∈K↔x.val< n:=by
  change x∈jd.map e↔_
  rw[Bs]
  constructor
  ·rintro⟨i,_,rfl⟩
   exact i.isLt
  ·intro hx
   exact⟨⟨x.val,hx⟩,BC _,Fin.ext rfl⟩
 have hv (i:Fin 4):v i∉K:=by
  rw[hCore]
  change ¬n+i.val< n
  omega
 have hk (i:Fin 5):k i∈K:=by
  rw[hCore]
  change i.val< n
  have:=i.isLt
  omega
 have hvk (i:Fin 4) (j:Fin 5):v i≠k j:=fun he↦hv i (he▸hk j)
 have hCover (x:Fin (n+4)):x∈K∨ ∃i,v i=x:=by
  by_cases hx:x.val< n
  ·exact Or.inl ((hCore x).2 hx)
  ·have hb:x.val-n<4:=by have:=x.isLt;omega
   exact Or.inr ⟨⟨x.val-n,hb⟩,Fin.ext (by change n+(x.val-n)=x.val;omega)⟩
 let p:Fin 8→ Fin (n+4):= ![v 0,v 1,v 2,v 3,k 0,k 1,k 2,k 3]
 have hp:Et p:=by
  rw[←ER]
  simp only[p,ET,EU,Gz,Gy,
   EP,EG,ES,EQ,or_false,and_true,
   v.injective.eq_iff,k.injective.eq_iff]
  simp[hvk]
 let f:Fin 8↪Fin (n+4):=⟨p,hp⟩
 let J:=(qE YM).map f
 let H:=G.map e⊔J
 let P:=(⊤ :CL (Fin n)).map e⊔J
 have hSub:Do H P:=((YL hG).map e).sup J
 have hK:P.IsClique (K:Set (Fin (n+4))):=by
  intro a ha b hb hab
  obtain⟨i,_,hi⟩:=Bs.mp ha
  obtain⟨j,_,hj⟩:=Bs.mp hb
  subst a b
  exact Or.inl (Fq.mpr (fun h↦hab (congrArg e h)))
 have hPath₁:P.Adj (v 0) (v 1):=Or.inr (Fq.mpr
  (show (qE YM).Adj 0 1 by decide))
 have hPath₂:P.Adj (v 1) (v 2):=Or.inr (Fq.mpr
  (show (qE YM).Adj 1 2 by decide))
 have hPath₃:P.Adj (v 2) (v 3):=Or.inr (Fq.mpr
  (show (qE YM).Adj 2 3 by decide))
 have hSpokes (i:Fin 4):P.Adj (v i) (k i.castSucc):=by
  have hV:f (Fin.castAdd 4 i)=v i:=by fin_cases i<;>rfl
  have hK':f (Fin.natAdd 4 i)=k i.castSucc:=by fin_cases i<;>rfl
  rw[←hV,←hK']
  exact Or.inr (Fq.mpr (YP i))
 have hcard:7≤ K.card:=by simpa[K] using hn
 have hfull:=YJ P K hK hcard v k hv hk hCover hPath₁ hPath₂ hPath₃ hSpokes
 have hD:Disjoint (G.map e).edgeSet J.edgeSet:=by
  simp only[Set.disjoint_left,Sym2.forall,Fs]
  intro a b ho hn'
  obtain⟨a',b',_,ha,hb⟩:=(Fp e G a b).mp ho
  obtain⟨i,j,hij,hi,hj⟩:=(Fp f (qE YM) a b).mp hn'
  have hNew (l:Fin 8) (hl:l.val<4):n≤(f l).val:=by
   fin_cases l<;>simp_all[f,p,v]
  have oa:a.val< n:=by rw[←ha];exact a'.isLt
  have ob:b.val< n:=by rw[←hb];exact b'.isLt
  rcases YO i j hij with hl|hl
  ·have hh:=hNew i hl
   rw[hi] at hh
   omega
  ·have hh:=hNew j hl
   rw[hj] at hh
   omega
 refine⟨H,(hSub.trans hfull).qH,?_⟩
 change (G.map e⊔J).edgeSet.ncard=_
 rw[Fn,Set.ncard_union_eq hD,Fl,
  FJ _ e.sym2Map.injective,hm]
 change m+((qE YM).map f).edgeSet.ncard=m+7
 rw[Fl,FJ _ f.sym2Map.injective,YN]
lemma YR {n m:ℕ} (hn:7≤ n) {G:CL (Fin n)}
  (hG:GB G) (hm:G.edgeSet.ncard=m) :
  ∃H:CL (Fin (n+1)),GB H∧H.edgeSet.ncard=m+2:=by
 let e:=Fin.castAddEmb (n:=n) 1
 let K:CM (Fin (n+1)):=jd.map e
 let z:=jy n
 let a:=e ⟨0,by omega⟩
 let b:=e ⟨1,by omega⟩
 have core (v:Fin (n+1)):v∈K↔v.val< n:=by
  change v∈jd.map e↔v.val< n
  rw[Bs]
  constructor
  ·rintro⟨i,_,rfl⟩
   exact i.isLt
  ·intro h
   exact⟨⟨v.val,h⟩,BC _,Fin.ext rfl⟩
 have hz:z∉K:=by rw[core];exact Nat.lt_irrefl n
 have ha:a∈K:=(core a).mpr (by change 0< n;omega)
 have hb:b∈K:=(core b).mpr (by change 1< n;omega)
 have hab:a≠b:=e.injective.ne (by intro eq;have:=congrArg Fin.val eq;simp at this)
 have hza:z≠a:=fun eq↦hz (eq▸ha)
 have hzb:z≠b:=fun eq↦hz (eq▸hb)
 let J:=jh z a⊔jh z b
 let H:=G.map e⊔J
 let F:=(⊤ :CL (Fin n)).map e⊔J
 have reach:Do H F:=((YL hG).map e).sup J
 have clique:F.IsClique (K:Set (Fin (n+1))):=by
  intro u hu v hv uv
  obtain⟨i,_,rfl⟩:=Bs.mp hu
  obtain⟨j,_,rfl⟩:=Bs.mp hv
  exact Or.inl (Fq.mpr (fun eq↦uv (congrArg e eq)))
 obtain⟨I,hI,all⟩:=qG F K clique (by simpa[K] using hn) hz ha hb hab
  (Or.inr (Or.inl (YI hza))) (Or.inr (Or.inr (YI hzb)))
 have Eh (v:Fin (n+1)):v∈insert z K:=by
  by_cases h:v.val< n
  ·exact Bp ((core v).mpr h)
  ·have eq:v=z:=Fin.ext (by have hv:=v.isLt;change v.val=n;omega)
   simp[eq]
 have top:I= ⊤ :=by
  ext u v
  exact⟨I.ne_of_adj,all (Eh u) (Eh v)⟩
 have out (v:Fin (n+1)): ¬(G.map e).Adj z v:=by
  rintro he
  obtain⟨i,j,_,hi,_⟩:=(Fp e G z v).mp he
  exact hz (Bs.mpr ⟨i,BC _,hi⟩)
 have dis:Disjoint (G.map e).edgeSet J.edgeSet:=by
  simp only[Set.disjoint_left,Sym2.forall,Fs]
  intro u v h hh
  rcases hh with hA|hB
  ·rcases ((Fo _ _ _ _).mp hA).1 with⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact out _ h
   ·exact out _ h.symm
  ·rcases ((Fo _ _ _ _).mp hB).1 with⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact out _ h
   ·exact out _ h.symm
 have cardJ:J.edgeSet.ncard=2:=by
  rw[Fn,SimpleGraph.edgeSet_edge_of_ne hza,SimpleGraph.edgeSet_edge_of_ne hzb]
  apply Set.ncard_pair
  intro eq
  rcases (Sym2.mk_eq_mk_iff (p:=(z,a)) (q:=(z,b))).mp eq with h|h
  ·exact hab (congrArg jo h)
  ·exact hzb (congrArg jl h)
 refine⟨H,(reach.trans (top▸hI)).qH,?_⟩
 change (G.map e⊔J).edgeSet.ncard=m+2
 rw[Fn,Set.ncard_union_eq dis,Fl,
  FJ _ e.sym2Map.injective,hm,cardJ]
abbrev YS (n:ℕ):=Fin 8→ Fin n
def YT {n:ℕ} (E:List (qD n)) (ws:List (YS n)):List (qD n) :=
 ws.foldl (fun A p↦(p 0,p 1)::A) E
def YU {n:ℕ} (E:List (qD n)):List (YS n)→ Bool
 | [] => true
 | p::ws =>
  let F:=(p 0,p 1)::E
  decide (¬(qE E).Adj (p 0) (p 1)) &&
   decide (Et p) &&
   YC.all (fun (a,b)↦decide ((qE F).Adj (p a) (p b))) &&
   YU F ws
lemma YV {n:ℕ} (E:List (qD n)) (ws:List (YS n))
  (ok:YU E ws=true):Do (qE E) (qE (YT E ws)):=by
 induction ws generalizing E with
 | nil => exact .refl _
 | cons p ws ih =>
  let F:=(p 0,p 1)::E
  simp only[YU,Gx,decide_eq_true_eq,Ey] at ok
  rcases ok with⟨⟨⟨missing,inj⟩,edges⟩,DB⟩
  refine .cons (Yy E (p 0) (p 1) p 0 1 (inj.ne (by decide)) missing inj ?_
   (by decide) rfl rfl) (ih F DB)
  intro a b adj
  rcases (YD a b).mp adj with e|e
  ·exact edges _ e
  ·exact (edges _ e).symm
lemma YW {n m:ℕ} (E F:List (qD n))
  (reach:Do (qE E) (qE F))
  (top: ∀u v,u≠v→(qE F).Adj u v)
  (card:(qE E).edgeFinset.card=m) :
  ∃G:CL (Fin n),GB G∧G.edgeSet.ncard=m:=by
 rw[Yz F top] at reach
 exact⟨qE E,reach.qH,(YA E).trans card⟩
def e8a:List (qD 8):=[(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(1,5),(4,5),(2,6),(4,6),(3,7),(5,7),(6,7)]
def w8a:List (YS 8):=[
 ![0,1,2,3,4,5,6,7],
 ![0,5,1,4,3,7,2,6],
 ![0,6,4,2,5,7,1,3],
 ![1,6,4,2,5,7,0,3],
 ![0,7,2,3,4,5,6,1],
 ![1,7,2,3,4,5,6,0],
 ![2,7,0,3,4,5,6,1],
 ![4,7,0,5,2,3,6,1]]
def e8b:=YT e8a w8a
set_option maxRecDepth 2048 in
lemma r8a:YU e8a w8a=true:=by decide
def w8b:List (YS 8):=[
 ![3,4,0,2,1,5,6,7],
 ![2,5,3,0,4,1,7,6],
 ![3,5,0,2,1,4,6,7],
 ![3,6,2,0,4,1,7,5],
 ![5,6,0,2,1,3,4,7]]
def e8c:=YT e8b w8b
set_option maxRecDepth 2048 in
lemma r8b:YU e8b w8b=true:=by decide
set_option maxRecDepth 2048 in
lemma YX :
  ∃G:CL (Fin 8),GB G∧G.edgeSet.ncard=15 :=
 YW e8a e8c ((YV _ _ r8a) |>.trans (YV _ _ r8b)) (by decide) (by decide)
def e9a:List (qD 9):=[(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(2,4),(1,5),(4,5),(2,6),(4,6),(3,7),(5,7),(6,7),(0,8),(1,8)]
def w9a:List (YS 9):=[
 ![0,1,2,3,4,5,6,7],
 ![0,6,2,4,3,7,1,5],
 ![4,8,6,0,5,1,7,3],
 ![7,8,3,0,5,4,1,2],
 ![1,4,0,8,2,6,3,7],
 ![3,4,0,6,1,5,8,7],
 ![0,5,3,1,6,4,7,8],
 ![2,5,6,0,3,1,4,8]]
def e9b:=YT e9a w9a
set_option maxRecDepth 2048 in
lemma r9a:YU e9a w9a=true:=by decide
def w9b:List (YS 9):=[
 ![1,6,8,0,3,2,4,5],
 ![0,7,1,3,2,5,6,4],
 ![1,7,0,3,2,5,6,4],
 ![2,7,0,3,1,5,6,4],
 ![4,7,0,3,1,5,6,2],
 ![2,8,3,0,4,1,7,5],
 ![3,8,0,2,1,4,5,7],
 ![5,8,0,2,1,3,4,7]]
def e9c:=YT e9b w9b
set_option maxRecDepth 2048 in
lemma r9b:YU e9b w9b=true:=by decide
def w9c:List (YS 9):=[
 ![6,8,0,2,1,3,4,7],
 ![3,5,0,2,1,4,6,7],
 ![3,6,2,0,4,1,7,5],
 ![5,6,0,2,1,3,4,7]]
def e9d:=YT e9c w9c
set_option maxRecDepth 2048 in
lemma r9c:YU e9c w9c=true:=by decide
set_option maxRecDepth 2048 in
lemma YY :
  ∃G:CL (Fin 9),GB G∧G.edgeSet.ncard=16 :=
 YW e9a e9d ((YV _ _ r9a) |>.trans (YV _ _ r9b) |>.trans (YV _ _ r9c)) (by decide) (by decide)
def e11a:List (qD 11):=[(0,2),(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(4,5),(2,6),(4,6),(3,7),(5,7),(6,7),(4,8),(7,8),(2,9),(3,9),(0,10),(1,10)]
def w11a:List (YS 11):=[
 ![0,1,2,3,4,5,6,7],
 ![1,8,0,4,3,7,2,6],
 ![2,8,3,1,6,4,7,5],
 ![3,4,1,5,2,6,8,7],
 ![2,5,3,1,6,4,7,8],
 ![1,6,3,2,5,4,7,8],
 ![0,7,1,3,2,5,6,4],
 ![9,10,2,0,3,1,4,5]]
def e11b:=YT e11a w11a
set_option maxRecDepth 2048 in
lemma r11a:YU e11a w11a=true:=by decide
def w11b:List (YS 11):=[
 ![0,6,10,1,2,4,9,3],
 ![2,7,4,3,0,5,6,1],
 ![4,7,0,5,2,3,6,1],
 ![0,8,5,1,4,2,7,3],
 ![3,8,1,0,2,4,5,7],
 ![5,8,0,2,1,3,6,4],
 ![6,8,0,2,1,3,5,4],
 ![0,9,4,2,1,3,5,7]]
def e11c:=YT e11b w11b
set_option maxRecDepth 2048 in
lemma r11b:YU e11b w11b=true:=by decide
def w11c:List (YS 11):=[
 ![1,9,5,0,3,2,7,4],
 ![4,9,2,0,3,1,7,5],
 ![5,9,0,2,1,3,6,4],
 ![6,9,0,2,1,3,5,4],
 ![7,9,0,1,2,3,4,8],
 ![8,9,0,2,1,3,5,4],
 ![2,10,4,0,3,1,7,5],
 ![3,10,2,0,8,1,4,5]]
def e11d:=YT e11c w11c
set_option maxRecDepth 2048 in
lemma r11c:YU e11c w11c=true:=by decide
def w11d:List (YS 11):=[
 ![4,10,2,0,3,1,7,5],
 ![5,10,2,0,8,1,4,6],
 ![6,10,0,2,1,3,5,4],
 ![7,10,0,1,2,3,4,8],
 ![8,10,0,2,1,3,5,4],
 ![1,2,0,4,3,7,8,5],
 ![0,3,5,1,4,2,7,6],
 ![1,4,0,3,2,5,6,7]]
def e11e:=YT e11d w11d
set_option maxRecDepth 2048 in
lemma r11d:YU e11d w11d=true:=by decide
def w11e:List (YS 11):=[
 ![3,5,0,2,1,4,6,7],
 ![3,6,2,0,4,1,7,5],
 ![5,6,0,2,1,3,4,7],
 ![1,7,0,3,2,4,5,6]]
def e11f:=YT e11e w11e
set_option maxRecDepth 2048 in
lemma r11e:YU e11e w11e=true:=by decide
set_option maxRecDepth 2048 in
lemma YZ :
  ∃G:CL (Fin 11),GB G∧G.edgeSet.ncard=19 :=
 YW e11a e11f ((YV _ _ r11a) |>.trans (YV _ _ r11b) |>.trans (YV _ _ r11c) |>.trans (YV _ _ r11d) |>.trans (YV _ _ r11e)) (by decide) (by decide)
end Dr
namespace LI
abbrev Xa (n:ℕ):=Fin n→ Fin 7→ ℚ
abbrev qk:=(Fin 3→ ℚ)×(Fin 3→ ℚ)
class Ze (n:ℕ) where
 value:Fin n→ ℚ
 injective_value:Et value
def Ad {n:ℕ} [L:Ze n] (v:Fin n):ℚ:=L.value v
lemma Xb (n:ℕ) [L:Ze n] :
  Et (@Ad n L):=L.injective_value
def Xc {n:ℕ} [Ze n] (w:Xa n) (a b:Fin n):Prop :=
 w a 0+Ad b*w a 1=w b 3+Ad a*w b 4 ∧
 w a 1+Ad b*w a 2=w b 5+Ad a*w b 6
def qJ {n:ℕ} (w:Xa n) (i:Fin n):Prop :=
 w i 0=0∧w i 1=0∧w i 2=0
def qK {n:ℕ} (w:Xa n) (i:Fin n):Prop :=
 w i 3=0∧w i 4=0∧w i 5=0∧w i 6=0
def qL {n:ℕ} (w:Xa n) (i:Fin n) (t:ℚ):Prop :=
 w i 0+t*w i 1=0∧w i 1+t*w i 2=0
def qm {n:ℕ} [Ze n] (p:qk):Xa n :=
 fun i ↦
  let t:=Ad i
  ![p.1 0+t*p.2 0,p.1 1+t*p.2 1,p.1 2+t*p.2 2,
   p.1 0+t*p.1 1,p.2 0+t*p.2 1,
   p.1 1+t*p.1 2,p.2 1+t*p.2 2]
lemma Xd {n:ℕ} [Ze n] (p:qk) (a b:Fin n) :
  Xc (qm p) a b:=by
 constructor<;>simp[qm]<;>ring
lemma Xe {n:ℕ} [Ze n] {w:Xa n} {p:qk} {a b:Fin n}
  (h:Xc w a b):Xc (w-qm p) a b:=by
 obtain⟨h₁,h₂⟩:=h
 obtain⟨k₁,k₂⟩:=Xd p a b
 constructor
 ·simp only[FV]
  linear_combination h₁-k₁
 ·simp only[FV]
  linear_combination h₂-k₂
lemma Xf {n:ℕ} [Ze n] {w:Xa n} {p:qk} {a b:Fin n}
  (h:Xc (w-qm p) a b):Xc w a b:=by
 obtain⟨h₁,h₂⟩:=h
 obtain⟨k₁,k₂⟩:=Xd p a b
 simp only[FV] at h₁ h₂
 constructor
 ·linear_combination h₁+k₁
 ·linear_combination h₂+k₂
def Xg {n:ℕ} [Ze n] (w:Xa n) (a b:Fin n):qk :=
 let slope (k:Fin 3) :=
  (w b (k.castLE (by decide:3≤7))-w a (k.castLE (by decide:3≤7))) /
   (Ad b-Ad a)
 (fun k↦w a (k.castLE (by decide:3≤7))-Ad a*slope k,slope)
lemma Xh (p q a b:ℚ) (h:b-a≠0) :
  p-a*((q-p)/(b-a))+b*((q-p)/(b-a))=q:=by
 field_simp
 ring
lemma Xi {n:ℕ} [Ze n] (w:Xa n) (a b:Fin n) :
  qJ (w-qm (Xg w a b)) a:=by
 simp[qJ,qm,Xg]
lemma Xj {n:ℕ} [Ze n] (w:Xa n) {a b:Fin n} (hne:a≠b) :
  qJ (w-qm (Xg w a b)) b:=by
 have h:Ad b-Ad a≠0:=sub_ne_zero.mpr ((Xb n).ne hne).symm
 simp[qJ,qm,Xg,Xh,h]
lemma Xk {n:ℕ} [Ze n] {w:Xa n} {a b j:Fin n} (hne:a≠b)
  (za:qJ w a) (zb:qJ w b) (ea:Xc w a j)
  (eb:Xc w b j):qK w j:=by
 obtain⟨za₀,za₁,za₂⟩:=za
 obtain⟨zb₀,zb₁,zb₂⟩:=zb
 obtain⟨ha₀,ha₁⟩:=ea
 obtain⟨hb₀,hb₁⟩:=eb
 simp[za₀,za₁,za₂] at ha₀ ha₁
 simp[zb₀,zb₁,zb₂] at hb₀ hb₁
 have hdiff:Ad a-Ad b≠0:=sub_ne_zero.mpr ((Xb n).ne hne)
 have h4:(Ad a-Ad b)*w j 4=0:=by linear_combination hb₀-ha₀
 have h6:(Ad a-Ad b)*w j 6=0:=by linear_combination hb₁-ha₁
 have z4:=(mul_eq_zero.mp h4).resolve_left hdiff
 have z6:=(mul_eq_zero.mp h6).resolve_left hdiff
 exact⟨by simpa[z4] using ha₀.symm,z4,by simpa[z6] using ha₁.symm,z6⟩
lemma Xl {n:ℕ} [Ze n] {w:Xa n} {a b:Fin n}
  (h:Xc w a b) (z:qK w b):qL w a (Ad b):=by
 obtain⟨z₀,z₁,z₂,z₃⟩:=z
 simpa[Xc,qL,z₀,z₁,z₂,z₃] using h
lemma Xm {n:ℕ} {w:Xa n} {a:Fin n} {s t:ℚ}
  (hne:s≠t) (hs:qL w a s) (ht:qL w a t):qJ w a:=by
 obtain⟨hs₀,hs₁⟩:=hs
 obtain⟨ht₀,ht₁⟩:=ht
 have h₂:(s-t)*w a 2=0:=by linear_combination hs₁-ht₁
 have z₂:=(mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hne)
 have z₁:w a 1=0:=by simpa[z₂] using hs₁
 exact⟨by simpa[z₁] using hs₀,z₁,z₂⟩
lemma Xn {n:ℕ} [Ze n] {w:Xa n} {a pivot b:Fin n}
  {t:ℚ} (hne:a≠pivot) (z:qJ w pivot) (he:Xc w pivot b)
  (ha:Xc w a b) (hk:qL w a t) :
  w b 4+t*w b 6=0:=by
 obtain⟨z₀,z₁,z₂⟩:=z
 obtain⟨he₀,he₁⟩:=he
 obtain⟨ha₀,ha₁⟩:=ha
 obtain⟨hk₀,hk₁⟩:=hk
 simp[z₀,z₁,z₂] at he₀ he₁
 have hprod:(Ad a-Ad pivot)*(w b 4+t*w b 6)=0:=by
  linear_combination hk₀+Ad b*hk₁-ha₀-t*ha₁+he₀+t*he₁
 exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ((Xb n).ne hne))
lemma Xo {n:ℕ} [Ze n] (w:Xa n) (l r:Fin 4→ Fin n)
  (hl:Et l) (hr:Et r)
  (old: ∀i j:Fin 4,i≠j→(i≠0∨j≠1)→ Xc w (l i) (r j)) :
  ∀i j,Xc w (l i) (r j):=by
 let p:=Xg w (l 0) (l 1)
 let w':=w-qm p
 have wz₀:qJ w' (l 0):=Xi w _ _
 have wz₁:qJ w' (l 1):=Xj w (hl.ne (by decide))
 have old' (i j:Fin 4) (h:i≠j) (e:i≠0∨j≠1) :
   Xc w' (l i) (r j):=Xe (old i j h e)
 have h₂:=Xk (hl.ne (by decide:(0:Fin 4)≠1)) wz₀ wz₁
  (old' 0 2 (by decide) (by decide)) (old' 1 2 (by decide) (by decide))
 have h₃:=Xk (hl.ne (by decide:(0:Fin 4)≠1)) wz₀ wz₁
  (old' 0 3 (by decide) (by decide)) (old' 1 3 (by decide) (by decide))
 have k₂:=Xl (old' 2 3 (by decide) (by decide)) h₃
 have k₃:=Xl (old' 3 2 (by decide) (by decide)) h₂
 have e₁₀:=old' 1 0 (by decide) (by decide)
 have e₂₀:=old' 2 0 (by decide) (by decide)
 have e₃₀:=old' 3 0 (by decide) (by decide)
 have b₃:=Xn (hl.ne (by decide:(2:Fin 4)≠1)) wz₁ e₁₀ e₂₀ k₂
 have b₂:=Xn (hl.ne (by decide:(3:Fin 4)≠1)) wz₁ e₁₀ e₃₀ k₃
 have prod₆:(Ad (r 3)-Ad (r 2))*w' (r 0) 6=0:=by
  linear_combination b₃-b₂
 have z₆:=(mul_eq_zero.mp prod₆).resolve_left
  (sub_ne_zero.mpr ((Xb n).ne (hr.ne (by decide:(3:Fin 4)≠2))))
 have z₄:w' (r 0) 4=0:=by simpa[z₆] using b₃
 obtain⟨j₀,j₁,j₂⟩:=wz₁
 obtain⟨e₁₀₀,e₁₀₁⟩:=e₁₀
 have h₀:qK w' (r 0) :=
  ⟨by simpa[j₀,j₁,z₄] using e₁₀₀.symm,z₄,
   by simpa[j₁,j₂,z₆] using e₁₀₁.symm,z₆⟩
 have wz₂:=Xm ((Xb n).ne (hr.ne (by decide:(0:Fin 4)≠3)))
  (Xl e₂₀ h₀) k₂
 have wz₃:=Xm ((Xb n).ne (hr.ne (by decide:(0:Fin 4)≠2)))
  (Xl e₃₀ h₀) k₃
 have h₁:=Xk (hl.ne (by decide:(2:Fin 4)≠3)) wz₂ wz₃
  (old' 2 1 (by decide) (by decide)) (old' 3 1 (by decide) (by decide))
 have zl (i:Fin 4):qJ w' (l i):=by
  fin_cases i
  ·exact wz₀
  ·exact⟨j₀,j₁,j₂⟩
  ·exact wz₂
  ·exact wz₃
 have zr (j:Fin 4):qK w' (r j):=by
  fin_cases j
  ·exact h₀
  ·exact h₁
  ·exact h₂
  ·exact h₃
 intro i j
 obtain⟨c₀,c₁,c₂⟩:=zl i
 obtain⟨m₀,m₁,m₂,m₃⟩:=zr j
 have hs:Xc w' (l i) (r j):=by
  simp[Xc,c₀,c₁,c₂,m₀,m₁,m₂,m₃]
 exact Xf hs
def qM (i:Fin 8):CubeVertex:=fun j↦i.val.testBit j.val
lemma Xp:Eu qM:=by decide
local instance (x y:CubeVertex):Decidable (cube.Adj x y):=by
 unfold cube ji ExistsUnique
 infer_instance
def swap01:Fin 8→ Fin 8:= ![0,2,1,3,4,6,5,7]
def swap02:Fin 8→ Fin 8:= ![0,4,2,6,1,5,3,7]
def Xq (x y z:Fin 8):Fin 8 :=
 let delta:=x.val ^^^ y.val
 let z':=if delta=2 then swap01 z else if delta=4 then swap02 z else z
 ⟨(x.val ^^^ z'.val) % 8,Nat.mod_lt _ (by decide)⟩
def Xr (x y:Fin 8) (i:Fin 4):CubeVertex :=
 qM (Xq x y (![0,6,3,5] i))
def Xs (x y:Fin 8) (i:Fin 4):CubeVertex :=
 qM (Xq x y (![7,1,4,2] i))
set_option maxRecDepth 4096 in
lemma Xt: ∀x y:Fin 8,cube.Adj (qM x) (qM y) →
  Xr x y 0=qM x∧Xs x y 1=qM y ∧
  Et (Xr x y)∧Et (Xs x y) ∧
  (∀i j,Xr x y i≠Xs x y j) ∧
  ∀i j,i≠j→ cube.Adj (Xr x y i) (Xs x y j):=by
 decide
def ql {n:ℕ} [Ze n] (G:CL (Fin n)) (w:Xa n):Prop :=
 ∀ ⦃a b⦄,G.Adj a b→ Xc w a b
lemma Xu {n:ℕ} [Ze n] {w:Xa n} {x y:CubeVertex}
  (f:CubeVertex↪Fin n) (adj:cube.Adj x y)
  (old: ∀u v,cube.Adj u v→ ¬(u=x∧v=y)→ ¬(u=y∧v=x) →
   Xc w (f u) (f v)) :
  Xc w (f x) (f y):=by
 obtain⟨x,rfl⟩:=Xp x
 obtain⟨y,rfl⟩:=Xp y
 obtain⟨hx,hy,hl,hr,hdisjoint,hab⟩:=Xt x y adj
 let l:=f∘Xr x y
 let r:=f∘Xs x y
 have hc:=Xo w l r (f.injective.comp hl) (f.injective.comp hr)
  (fun i j hij hnew↦old _ _ (hab i j hij)
   (fun⟨h₁,h₂⟩↦hnew.elim
    (fun hi↦hi (hl (h₁.trans hx.symm)))
    (fun hj↦hj (hr (h₂.trans hy.symm))))
   (fun⟨h₁,_⟩↦hdisjoint i 1 (h₁.trans hy.symm)))
 simpa only[l,r,Ev,hx,hy] using hc 0 1
lemma Xv {n:ℕ} [Ze n] {G H:CL (Fin n)} {w:Xa n}
  (step:GC G H) (fits:ql G w):ql H w:=by
 obtain⟨a,b,_,_,hadj,f,hf,x,y,hxy,hx,hy⟩:=step
 subst a
 subst b
 have old (u v:CubeVertex) (e:cube.Adj u v)
   (fwd: ¬(u=x∧v=y)) (bwd: ¬(u=y∧v=x)) :
   Xc w (f u) (f v):=by
  rcases (hadj _ _).mp (hf _ _ e) with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  ·exact fits h
  ·exact (fwd ⟨f.injective h₁,f.injective h₂⟩).elim
  ·exact (bwd ⟨f.injective h₁,f.injective h₂⟩).elim
 intro u v e
 rcases (hadj _ _).mp e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact fits e
 ·exact Xu f hxy old
 ·exact Xu f hxy.symm (fun u v h e₁ e₂↦old u v h e₂ e₁)
lemma Xw {n:ℕ} [Ze n] {G:CL (Fin n)} {w:Xa n}
  (sat:GB G) (fits:ql G w):ql ⊤ w:=by
 obtain⟨Zg,Zh,hG,htop,hstep⟩:=sat
 have every (i:Fin (Zg+1)):ql (Zh i) w:=by
  induction i using Fin.induction with
  | zero => simpa only[hG] using fits
  | succ i hi => exact Xv (hstep i) hi
 simpa only[htop] using every (jy Zg)
lemma Xx {n:ℕ} (hn:5≤ n) (a b c:Fin n) :
  ∃u v:Fin n,u≠v∧u≠a∧u≠b∧u≠c∧v≠a∧v≠b∧v≠c:=by
 let rim:CM (Fin n):={a,b,c}
 have hrim:rim.card≤3:=by
  apply (Az _ _).trans
  have h₀:=Az b ({c}:CM (Fin n))
  rw[AK] at h₀
  omega
 let Dj:=jd \ rim
 have hsize:1< Dj.card:=by
  have hs:Dj.card=n-rim.card:=by
   rw[AJ (BR rim)]
   simp
  omega
 obtain⟨u,hu,v,hv,hh⟩:=BI.mp hsize
 simp only[Dj,Bw,BC,true_and,rim,
  Bo,By,not_or] at hu hv
 exact⟨u,v,hh,hu.1,hu.2.1,hu.2.2,hv.1,hv.2.1,hv.2.2⟩
lemma top_zero {n:ℕ} [Ze n] (hn:5≤ n) {w:Xa n}
  (fits:ql ⊤ w) {a b:Fin n} (hab:a≠b) (c₀:qJ w a)
  (c₁:qJ w b):w=0:=by
 have e (u v:Fin n) (ne:u≠v):Xc w u v :=
  fits ((SimpleGraph.top_adj u v).mpr ne)
 have m0 (i:Fin n) (ha:i≠a) (hb:i≠b):qK w i :=
  Xk hab c₀ c₁ (e a i ha.symm) (e b i hb.symm)
 have cz (i:Fin n):qJ w i:=by
  obtain⟨u,v,huv,hui,hua,hub,hvi,hva,hvb⟩:=Xx hn i a b
  exact Xm ((Xb n).ne huv)
   (Xl (e i u hui.symm) (m0 u hua hub))
   (Xl (e i v hvi.symm) (m0 v hva hvb))
 have mz (i:Fin n):qK w i:=by
  obtain⟨u,v,huv,hui,_,_,hvi,_,_⟩:=Xx hn i a b
  exact Xk huv (cz u) (cz v) (e u i hui) (e v i hvi)
 funext i k
 obtain⟨h₀,h₁,h₂⟩:=cz i
 obtain⟨h₃,h₄,h₅,h₆⟩:=mz i
 fin_cases k<;>assumption
lemma Xy {n:ℕ} [Ze n] (hn:5≤ n) {w:Xa n}
  (fits:ql ⊤ w): ∃p:qk,qm p=w:=by
 let a:Fin n:=⟨0,by omega⟩
 let b:Fin n:=⟨1,by omega⟩
 have hab:a≠b:=by
  intro h
  have eq:=congrArg Fin.val h
  simp[a,b] at eq
 let p:=Xg w a b
 have normalized:ql ⊤ (w-qm p):=by
  intro u v h
  exact Xe (fits h)
 have zw:w-qm p=0 :=
  top_zero hn normalized hab (Xi w a b) (Xj w hab)
 exact⟨p,(sub_eq_zero.mp zw).symm⟩
def Xz (n:ℕ) [Ze n]:qk →ₗ[ℚ] Xa n where
 toFun:=qm
 map_add' p q:=by
  funext i k
  fin_cases k<;>simp[qm]<;>ring
 map_smul' c p:=by
  funext i k
  fin_cases k<;>simp[qm]<;>ring
def XA {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Xa n →ₗ[ℚ] (G.Dart→ Fin 2→ ℚ) where
 toFun w d :=
  ![w d.fst 0+Ad d.snd*w d.fst 1-(w d.snd 3+Ad d.fst*w d.snd 4),
   w d.fst 1+Ad d.snd*w d.fst 2-(w d.snd 5+Ad d.fst*w d.snd 6)]
 map_add' p q:=by
  funext d k
  fin_cases k<;>simp<;>ring
 map_smul' c p:=by
  funext d k
  fin_cases k<;>simp<;>ring
lemma XB {n:ℕ} [Ze n] {G:CL (Fin n)} {w:Xa n}
  (h:w∈LinearMap.ker (XA G)):ql G w:=by
 have h:=Fx.mp h
 intro u v he
 let d:G.Dart:=⟨(u,v),he⟩
 have e₀:=congrFun (congrFun h d) (0:Fin 2)
 have e₁:=congrFun (congrFun h d) (1:Fin 2)
 exact⟨sub_eq_zero.mp e₀,sub_eq_zero.mp e₁⟩
lemma XC {n:ℕ} (G:CL (Fin n)) [DecidableRel G.Adj] :
  FM G.Dart=2*G.edgeSet.ncard:=by
 rw[G.dart_card_eq_twice_card_edges,←G.coe_edgeFinset,FH]
lemma XD {n:ℕ} [Ze n] {G:CL (Fin n)}
  {w:Xa n} (hw:ql G w):w∈(XA G).ker:=by
 apply Fx.mpr
 funext d i
 have⟨h₀,h₁⟩:=hw d.adj
 fin_cases i
 ·exact sub_eq_zero.mpr h₀
 ·exact sub_eq_zero.mpr h₁
def XE {n:ℕ} [Ze n] {ι:Type*} (u:ι→ Fin n)
  (s:Fin n→ ℚ):Prop:= ∃p q:ℚ,∀i,s (u i)=p+Ad (u i)*q
def XF {n:ℕ} [Ze n] (a b c:Fin n) (s:Fin n→ ℚ):ℚ :=
 (Ad b-Ad c)*s a+(Ad c-Ad a)*s b+(Ad a-Ad b)*s c
def XG {n:ℕ} [Ze n] (a b c:Fin n) :
  je ℚ (Fin n→ ℚ) where
 toFun:=XF a b c
 map_add' u v:=by simp[XF];ring
 map_smul' p u:=by simp[XF,smul_eq_mul];ring
abbrev qi {n:ℕ} (G:CL (Fin n)) (v:Fin n):={u:Fin n // G.Adj u v}
lemma XH {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G) (v:Fin n) :
  ∃a b:qi G v,a≠b:=by
 by_contra h
 obtain⟨t,ht⟩: ∃t:Fin n,∀u,G.Adj u v→ u=t:=by
  by_cases he: ∃u,G.Adj u v
  ·obtain⟨t,he⟩:=he
   refine⟨t,fun u hu↦ ?_⟩
   by_contra hne
   exact h ⟨⟨u,hu⟩,⟨t,he⟩,fun eq↦hne (congrArg Subtype.val eq)⟩
  ·exact⟨v,fun u hu↦(he ⟨u,hu⟩).elim⟩
 let w:Xa n:=fun u i ↦
  if u=v then if i=3 then -Ad t else if i=4 then 1 else 0 else 0
 have hf:ql G w:=by
  intro a b adj
  by_cases hb:b=v
  ·subst b
   have ha:=ht a adj
   subst a
   by_cases ht':t=v<;>simp[Xc,w,ht']
  ·by_cases ha:a=v<;>simp[Xc,w,ha,hb]
 let x:Fin n:=⟨0,by omega⟩
 let y:Fin n:=⟨1,by omega⟩
 have hxy:x≠y:=by simp[x,y,Fin.ext_iff]
 have hz (i:Fin n):qJ w i:=by by_cases hi:i=v<;>simp[qJ,w,hi]
 have zero:=top_zero hn (Xw sat hf) hxy (hz x) (hz y)
 have ev:=congrFun (congrFun zero v) (4:Fin 7)
 simp[w,show (4:Fin 7)≠3 by decide] at ev
def XI {n:ℕ} (G:CL (Fin n)) (C:Submodule ℚ (Fin n→ ℚ))
  (v:Fin n):C →ₗ[ℚ] (qi G v→ ℚ) where
 toFun f u:=f.val u.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def XJ {n:ℕ} [Ze n] {G:CL (Fin n)} {v:Fin n}
  (a b:qi G v) (g:qi G v→ ℚ):ℚ :=
 (g b-g a) / (Ad b.val-Ad a.val)
def XK {n:ℕ} [Ze n] {G:CL (Fin n)} {v:Fin n}
  (a b:qi G v):(qi G v→ ℚ) →ₗ[ℚ] (qi G v→ ℚ) where
 toFun g u:=g u-(g a-Ad a.val*XJ a b g+Ad u.val*XJ a b g)
 map_add' g h:=by funext u;simp[XJ,add_div,sub_div];ring
 map_smul' s g:=by funext u;simp[XJ,smul_eq_mul,sub_div];ring
lemma XL {n:ℕ} [Ze n]
  (G:CL (Fin n)) (C:Submodule ℚ (Fin n→ ℚ))
  (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C)
  (v:Fin n) (a b:qi G v) (hab:a≠b) :
  Ak ℚ (((XK a b).comp (XI G C v).range.subtype).range)+2 ≤
   Ak ℚ (XI G C v).range:=by
 let L:=(XK a b).comp (XI G C v).range.subtype
 let F:ℚ×ℚ →ₗ[ℚ] C:={
  toFun:=fun p↦⟨fun u↦p.1+Ad u*p.2,aff p.1 p.2⟩
  map_add':=by intro p q;ext u;simp<;>ring
  map_smul':=by intro s p;ext u;simp[smul_eq_mul]<;>ring }
 let R:=(XI G C v).rangeRestrict.comp F
 have hlabel:Ad a.val≠Ad b.val:=(Xb n).ne (Subtype.val_injective.ne hab)
 have hL (p:ℚ×ℚ):R p∈L.ker:=by
  apply Fx.mpr
  funext u
  change (p.1+Ad u.val*p.2) -
   ((p.1+Ad a.val*p.2)-Ad a.val *
    ((p.1+Ad b.val*p.2-(p.1+Ad a.val*p.2)) / (Ad b.val-Ad a.val)) +
    Ad u.val*((p.1+Ad b.val*p.2-(p.1+Ad a.val*p.2)) /
     (Ad b.val-Ad a.val)))=0
  field_simp[sub_ne_zero.mpr hlabel.symm]
  <;> ring
 let lift:=R.codRestrict L.ker hL
 have hinj:Et lift:=by
  apply (injective_iff_map_eq_zero lift).mpr
  intro p he
  have eq (u:qi G v):p.1+Ad u.val*p.2=0 :=
   congrFun (congrArg (fun z:L.ker↦z.val.val) he) u
  have hmul:(Ad a.val-Ad b.val)*p.2=0:=by
   linear_combination eq a-eq b
  have hq:=(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlabel)
  apply jj
  ·change p.1=0
   simpa only[hq,mul_zero,add_zero] using eq a
  ·exact hq
 have hdim:=Fu hinj
 have hsum:=L.finrank_range_add_finrank_ker
 norm_num[Fe] at hdim
 change Ak ℚ L.range+2≤_
 omega
lemma XM {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (C:Submodule ℚ (Fin n→ ℚ)) (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C)
  (a b: ∀v,qi G v) (hab: ∀v,a v≠b v) :
  3*(Ak ℚ C-2)≤ ∑ v:Fin n,
   2*(Ak ℚ (XI G C v).range-2):=by
 let x:Fin n:=⟨0,by omega⟩
 let y:Fin n:=⟨1,by omega⟩
 have hxy:x≠y:=by simp[x,y,Fin.ext_iff]
 let pins:C →ₗ[ℚ] ℚ×ℚ:={
  toFun:=fun f↦(f.val x,f.val y)
  map_add':=fun _ _↦rfl
  map_smul':=fun _ _↦rfl }
 let K:=pins.ker
 letI:AddCommGroup (K:Type):=(show AddCommGroup (pins.ker:Type) from inferInstance)
 letI:Module.Free ℚ (K:Type):=(show Module.Free ℚ (pins.ker:Type) from inferInstance)
 let residual (v:Fin n) :=
  (XK (a v) (b v)).comp (XI G C v).range.subtype
 let readout (v:Fin n):=(residual v).rangeRestrict.comp (XI G C v).rangeRestrict
 let readField (v:Fin n) (i j:Fin 3):(Fin 3→ K) →ₗ[ℚ] C:={
  toFun:=fun f↦(f i).val+Ad v•(f j).val
  map_add':=by intro f g;simp<;>abel
  map_smul':=by intro s f;simp[smul_add,smul_comm s (Ad v)] }
 let tests:(Fin 3→ K) →ₗ[ℚ] (∀v:Fin n,(residual v).range×(residual v).range) :=
  jg (fun v↦((readout v).comp (readField v 0 1)).prod
   ((readout v).comp (readField v 1 2)))
 have hzero (f:Fin 3→ K) (hf:tests f=0):f=0:=by
  let g (v:Fin n) (i j:Fin 3):qi G v→ ℚ:=fun u ↦
   (f i).val.val u.val+Ad v*(f j).val.val u.val
  let q (v:Fin n) (i j:Fin 3):=XJ (a v) (b v) (g v i j)
  let p (v:Fin n) (i j:Fin 3):=g v i j (a v)-Ad (a v).val*q v i j
  let w:Xa n:=fun v↦ ![(f 0).val.val v,(f 1).val.val v,(f 2).val.val v,
   p v 0 1,q v 0 1,p v 1 2,q v 1 2]
  have hfits:ql G w:=by
   intro u v adj
   let s:qi G v:=⟨u,adj⟩
   have hv:=congrFun hf v
   have first:=congrFun (congrArg (fun t:(residual v).range×(residual v).range ↦
    t.1.val) hv) s
   have qP:=congrFun (congrArg (fun t:(residual v).range×(residual v).range ↦
    t.2.val) hv) s
   change g v 0 1 s-(p v 0 1+Ad u*q v 0 1)=0 at first
   change g v 1 2 s-(p v 1 2+Ad u*q v 1 2)=0 at qP
   exact⟨sub_eq_zero.mp first,sub_eq_zero.mp qP⟩
  have zx (i:Fin 3):(f i).val.val x=0:=congrArg jl (Fx.mp (f i).property)
  have zy (i:Fin 3):(f i).val.val y=0:=congrArg jo (Fx.mp (f i).property)
  have hw:=top_zero hn (Xw sat hfits) hxy
   (show qJ w x from⟨zx 0,zx 1,zx 2⟩) (show qJ w y from⟨zy 0,zy 1,zy 2⟩)
  funext i
  apply jA
  apply jA
  funext v
  have hv:=congrFun hw v
  fin_cases i
  ·exact congrFun hv (0:Fin 7)
  ·exact congrFun hv (1:Fin 7)
  ·exact congrFun hv (2:Fin 7)
 have hi:Et tests:=by
  intro f g hfg
  have h:tests (f-g)=0:=by rw[map_sub,hfg,sub_self]
  exact sub_eq_zero.mp (hzero _ h)
 have hp:=pins.finrank_range_add_finrank_ker
 have hb:=Cy pins.range
 norm_num[Fe] at hb
 have hl:Ak ℚ C-2≤ Ak ℚ K:=by
  change Ak ℚ C-2≤ Ak ℚ pins.ker
  omega
 have hd:=Fu hi
 have hLeft:Ak ℚ (Fin 3→ K)=3*Ak ℚ K:=by
  let e:(Fin 3→ K) ≃ₗ[ℚ] K×K×K:={
   toFun:=fun f↦(f 0,f 1,f 2)
   invFun:=fun p↦ ![p.1,p.2.1,p.2.2]
   left_inv:=by intro f;funext i;fin_cases i<;>rfl
   right_inv:=by rintro⟨u,v,w⟩;rfl
   map_add':=fun _ _↦rfl
   map_smul':=fun _ _↦rfl }
  rw[e.finrank_eq,Fe,Fe]
  omega
 have hRight:Ak ℚ (∀v:Fin n,(residual v).range×(residual v).range) =
   ∑ v:Fin n,2*Ak ℚ (residual v).range:=by
  rw[Fd]
  simp[Fe,two_mul]
 rw[hLeft,hRight] at hd
 refine (Gp 3 hl).trans (hd.trans ?_)
 apply Cf
 intro v _
 have hr:=XL G C aff v (a v) (b v) (hab v)
 change Ak ℚ (residual v).range+2≤_ at hr
 omega
lemma XN {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (C:Submodule ℚ (Fin n→ ℚ)) (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C) :
  3*(Ak ℚ C-2)≤ ∑ v:Fin n,
   2*(Ak ℚ (XI G C v).range-2):=by
 choose a b hab using fun v↦XH hn G sat v
 exact XM hn G sat C aff a b hab
lemma XO {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (C:Submodule ℚ (Fin n→ ℚ)) (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C)
  (v:Fin n):2≤ Ak ℚ (XI G C v).range:=by
 obtain⟨a,b,hab⟩:=XH hn G sat v
 have h:=XL G C aff v a b hab
 omega
lemma XP {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (C:Submodule ℚ (Fin n→ ℚ)) (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C)
  (S: ∀v,Submodule ℚ (je ℚ (qi G v→ ℚ)))
  (le_ann: ∀v,S v≤(XI G C v).range.dualAnnihilator) :
  3*(Ak ℚ C-2)+ ∑ v,(2*Ak ℚ (S v)+4) ≤
   ∑ v,2*Ak ℚ (qi G v→ ℚ):=by
 calc
  _≤(∑ v,2*(Ak ℚ (XI G C v).range-2)) +
    ∑ v,(2*Ak ℚ (S v)+4) :=
   Gj (XN hn G sat C aff) _
  _≤_:=by
   rw[←BS]
   apply Cf
   intro v _
   have hs:=Cz (le_ann v)
   have hr:=FE (XI G C v).range
   have hp:=XO hn G sat C aff v
   omega
lemma XQ {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (C:Submodule ℚ (Fin n→ ℚ)) (aff: ∀p q:ℚ,(fun u↦p+Ad u*q)∈C)
  (S: ∀v,Submodule ℚ (je ℚ (qi G v→ ℚ)))
  (le_ann: ∀v,S v≤(XI G C v).range.dualAnnihilator)
  (zero:3*(Ak ℚ C-2)+ ∑ v,(2*Ak ℚ (S v)+4) =
   ∑ v,2*Ak ℚ (qi G v→ ℚ)) :
  ∀v,S v=(XI G C v).range.dualAnnihilator:=by
 intro v
 by_contra neq
 let L (u:Fin n):=(XI G C u).range.dualAnnihilator
 have hs: ∑ u:Fin n,(2*Ak ℚ (S u)+4) <
   ∑ u:Fin n,(2*Ak ℚ (L u)+4):=by
  apply Ch
  ·intro u _
   have h:=Cz (le_ann u)
   change Ak ℚ (S u)≤ Ak ℚ (L u) at h
   omega
  ·refine⟨v,BC v,?_⟩
   have h:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_ann v) neq)
   change Ak ℚ (S v)< Ak ℚ (L v) at h
   omega
 have bigger:=XP hn G sat C aff L (fun _↦le_rfl)
 omega
end LI
namespace LI
open scoped BigOperators
abbrev CU (n:ℕ):=Fin n→ ℚ
abbrev Row (n:ℕ):=je ℚ (CU n)
abbrev qn (n:ℕ):=Submodule ℚ (Row n)
def Zm {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (j:Fin 4):Row n :=
 XG (p (Ab.CW j 0))
  (p (Ab.CW j 1)) (p (Ab.CW j 2))
def CZ {n:ℕ} [Ze n] (p:Fin 4↪Fin n):qn n :=
 jw ℚ (jp (Zm p))
def qb {n:ℕ} (r:Row n):qn n:=jw ℚ {r}
lemma XR {n:ℕ} [Ze n] (p:Fin 4↪Fin n)
  (i:Fin 4):qb (Zm p i)≤ CZ p:=by
 apply CI.mpr
 intro r hr
 obtain rfl:r=Zm p i:=hr
 exact CK ⟨i,rfl⟩
lemma XS {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (j:Fin 4)
  (f:CU n):Zm p j f=Ab.row (Ad∘p) j (f∘p):=rfl
def XT {n:ℕ} (x:Fin n):CU n:=fun v↦if v=x then 1 else 0
lemma XU {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (j:Fin 4)
  (x:Fin n):Zm p j (XT x)=0↔ ¬ ∃i,i≠j∧p i=x:=by
 have ht:=(Ab.Zt j).1
 have hab:=(Xb n).ne (p.injective.ne (ht.ne (by decide:(0:Fin 3)≠1)))
 have hac:=(Xb n).ne (p.injective.ne (ht.ne (by decide:(0:Fin 3)≠2)))
 have hbc:=(Xb n).ne (p.injective.ne (ht.ne (by decide:(1:Fin 3)≠2)))
 by_cases h: ∃i,i≠j∧p i=x
 ·obtain⟨i,hi,rfl⟩:=h
  obtain⟨k,rfl⟩:=((Ab.Zt j).2 i).mpr hi
  have rhs:(¬ ∃i,i≠j∧p i=p (Ab.CW j k))=False:=by
   simp only[eq_iff_iff,iff_false,not_not]
   exact⟨_,((Ab.Zt j).2 _).mp ⟨k,rfl⟩,rfl⟩
  rw[rhs]
  fin_cases k <;>
   simp[Zm,XG,XF,XT,p.injective.eq_iff,
    ht.eq_iff,sub_ne_zero,hab,hab.symm,hac,hac.symm,hbc,hbc.symm]
 ·have hn (k:Fin 3):p (Ab.CW j k)≠x:=by
   intro eq
   exact h ⟨_,((Ab.Zt j).2 _).mp ⟨k,rfl⟩,eq⟩
  simp[h,Zm,XG,XF,XT,hn]
lemma XV {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (j:Fin 4) :
  Zm p j≠0:=by
 intro hz
 have h:=congrArg (fun r:Row n↦r (XT (p (Ab.CW j 0)))) hz
 exact (XU _ _ _).mp h
  ⟨_,((Ab.Zt j).2 _).mp ⟨0,rfl⟩,rfl⟩
lemma XW {n:ℕ} [Ze n] (p:Fin 4↪Fin n)
  {i j:Fin 4} (hij:i≠j) :
  Disjoint (qb (Zm p i)) (qb (Zm p j)):=by
 rw[Cu]
 intro r hri hrj
 obtain⟨a,ha⟩:=CF.mp hri
 obtain⟨b,hb⟩:=CF.mp hrj
 have hi:Zm p i (XT (p i))=0:=(XU _ _ _).mpr
  (by rintro⟨k,hk,eq⟩;exact hk (p.injective eq))
 have hj:Zm p j (XT (p i))≠0:=fun h ↦
  (XU _ _ _).mp h ⟨i,hij,rfl⟩
 have he:=congrArg (fun r:Row n↦r (XT (p i))) (hb.trans ha.symm)
 have h0:b=0:=(mul_eq_zero.mp (by simpa[hi] using he)).resolve_right hj
 simpa[h0] using hb.symm
lemma XX {n:ℕ} [Ze n] (p:Fin 4↪Fin n)
  {i j:Fin 4} (hij:i≠j) :
  CZ p=qb (Zm p i)⊔qb (Zm p j):=by
 let S:=qb (Zm p i)⊔qb (Zm p j)
 refine le_antisymm ?_ (sup_le (XR _ _) (XR _ _))
 change CZ p≤ S
 rw[←(FD (W:=S))]
 apply Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mpr
 intro f hf
 have hi:=(CD f).mp hf (Zm p i)
  ((show qb (Zm p i)≤ S from le_sup_left) (CK (FG _)))
 have hj:=(CD f).mp hf (Zm p j)
  ((show qb (Zm p j)≤ S from le_sup_right) (CK (FG _)))
 have h:=Ab.Zy ((Xb n).comp p.injective) hij
  ((XS p i f).symm.trans hi) ((XS p j f).symm.trans hj)
 change f∈((jw ℚ (jp (Zm p))).dualCoannihilator:Set (CU n))
 rw[Cs]
 rintro r ⟨k,rfl⟩
 exact (XS _ _ _).trans (h k)
lemma XY {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  Ak ℚ (CZ p)=2:=by
 let h:(0:Fin 4)≠1:=by decide
 rw[XX p h]
 have hd:=CA
  (qb (Zm p 0)) (qb (Zm p 1))
 rw[(XW p h).eq_bot,finrank_bot,add_zero] at hd
 rw[hd]
 change Ak ℚ (ℚ ∙ Zm p 0)+Ak ℚ (ℚ ∙ Zm p 1)=2
 rw[finrank_span_singleton (K:=ℚ) (XV p 0),
  finrank_span_singleton (K:=ℚ) (XV p 1)]
lemma XZ {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (f:CU n) :
  f∈(CZ p).dualCoannihilator↔XE p f:=by
 have ht:=(Xb n).comp p.injective
 have hf:f∈(CZ p).dualCoannihilator↔ ∀k,Ab.row (Ad∘p) k (f∘p)=0:=by
  change f∈((CZ p).dualCoannihilator:Set (CU n))↔_
  simp[CZ,Cs,←XS]
 rw[hf]
 constructor
 ·intro all
  obtain⟨a,b,h⟩:=(Ab.Zx ht 0).mp (all 0)
  obtain⟨c,d,g⟩:=(Ab.Zx ht 1).mp (all 1)
  have he₁:=(h 2 (by decide)).symm.trans (g 2 (by decide))
  have he₂:=(h 3 (by decide)).symm.trans (g 3 (by decide))
  have hprod:(b-d)*(Ad (p 2)-Ad (p 3))=0:=by
   change a+b*Ad (p 2)=c+d*Ad (p 2) at he₁
   change a+b*Ad (p 3)=c+d*Ad (p 3) at he₂
   linear_combination he₁-he₂
  have hb:b=d:=sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
   (sub_ne_zero.mpr (ht.ne (by decide:(2:Fin 4)≠3))))
  have ha:a=c:=by
   change a+b*Ad (p 2)=c+d*Ad (p 2) at he₁
   rw[hb] at he₁
   linarith
  refine⟨a,b,fun k↦ ?_⟩
  by_cases hk:k=0
  ·subst k
   simpa[ha,hb,mul_comm] using g 0 (by decide)
  ·simpa[mul_comm] using h k hk
 ·rintro⟨a,b,h⟩ j
  exact (Ab.Zx ht j).mpr ⟨a,b,fun v _↦by simpa[mul_comm] using h v⟩
private structure Za (n:ℕ) where
 Zi:Fin 4↪Fin n
 Zj:Fin 4↪Fin n
def Za.CO {n:ℕ} (P:Za n):Za n :=
 ⟨P.Zj,P.Zi⟩
lemma Za.Wa {n:ℕ} (P:Za n):P.CO.CO=P:=by
 cases P
 rfl
def Za.CN {n:ℕ} [Ze n] (P:Za n):qn n :=
 CZ P.Zi
def Za.Dn {n:ℕ} [Ze n] (P:Za n)
  (v:Fin n):qn n :=
 if h: ∃i,P.Zj i=v then qb (Zm P.Zi (Classical.choose h)) else ⊥
lemma Za.Wb {n:ℕ} [Ze n] (P:Za n) (i:Fin 4) :
  P.Dn (P.Zj i)=qb (Zm P.Zi i):=by
 unfold Za.Dn
 split
 ·rename_i h
  rw[P.Zj.injective (Gu h)]
 ·rename_i h
  exact (h ⟨i,rfl⟩).elim
lemma Za.Wc {n:ℕ} [Ze n] (P:Za n)
  (v:Fin n):P.Dn v≤ P.CN:=by
 unfold Za.Dn
 split
 ·exact XR _ _
 ·exact bot_le
lemma Za.Wd {n:ℕ} [Ze n] (P:Za n)
  {u v:Fin n} (hne:u≠v):Disjoint (P.Dn u) (P.Dn v):=by
 by_cases hu:u∈jp P.Zj
 ·by_cases hv:v∈jp P.Zj
  ·obtain⟨i,rfl⟩:=hu
   obtain⟨j,rfl⟩:=hv
   rw[P.Wb,P.Wb]
   exact XW P.Zi (fun h↦hne (congrArg P.Zj h))
  ·change ¬(∃i,P.Zj i=v) at hv
   simp[Za.Dn,hv]
 ·change ¬(∃i,P.Zj i=u) at hu
  simp[Za.Dn,hu]
def We {n:ℕ} [Ze n]:List (Za n)→ qn n
 | [] => ⊥
 | P::DB => P.CN⊔We DB
def Wf {n:ℕ} [Ze n] :
  List (Za n)→ Fin n→ qn n
 | [],_ => ⊥
 | P::DB,v => P.Dn v⊔Wf DB v
lemma Wg {n:ℕ} [Ze n]
  (S:List (Za n)) (v:Fin n):Wf S v≤ We S:=by
 induction S with
 | nil => exact le_rfl
 | cons P DB ih => exact sup_le_sup (P.Wc v) ih
def Wh {n:ℕ} (T:Set (Fin n)):qn n where
 carrier:={r | ∀f:CU n,(∀u∈T,f u=0)→ r f=0}
 zero_mem':=by simp
 add_mem':=by intro r s hr hs f hf;change r f+s f=0;rw[hr f hf,hs f hf,add_zero]
 smul_mem':=by intro a r hr f hf;change a*r f=0;rw[hr f hf,mul_zero]
lemma Wi {n:ℕ} {s t:Set (Fin n)} (h:s⊆t) :
  Wh s≤ Wh t:=fun _ hr f hf↦hr f (fun a ha↦hf a (h ha))
lemma Wj {n:ℕ} [Ze n] (p:Fin 4↪Fin n)
  (j:Fin 4):Zm p j∈Wh (p '' {i|i≠j}):=by
 intro f hf
 have h (k:Fin 3):f (p (Ab.CW j k))=0 :=
  hf _ ⟨_,((Ab.Zt j).2 _).mp ⟨k,rfl⟩,rfl⟩
 simp[Zm,XG,XF,h]
lemma Wk {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  CZ p≤ Wh (jp p):=by
 apply CI.mpr
 rintro _ ⟨j,rfl⟩
 exact Wi (by rintro _ ⟨i,_,rfl⟩;exact⟨i,rfl⟩) (Wj p j)
def Za.Ag {n:ℕ} (P:Za n) (G:CL (Fin n)):Prop :=
 ∀i j,i≠j→ G.Adj (P.Zi i) (P.Zj j)
lemma Za.Wl {n:ℕ} [Ze n]
  {P:Za n} {G:CL (Fin n)} (h:P.Ag G) (v:Fin n) :
  P.Dn v≤ Wh {u|G.Adj u v}:=by
 by_cases hv: ∃i,P.Zj i=v
 ·obtain⟨j,rfl⟩:=hv
  rw[P.Wb]
  refine CI.mpr ?_
  rintro _ rfl
  exact Wi (by rintro _ ⟨i,hi,rfl⟩;exact h i j hi)
   (Wj P.Zi j)
 ·simp[Za.Dn,hv]
lemma Wm {n:ℕ} [Ze n] {G:CL (Fin n)}
  {S:List (Za n)} (h: ∀P∈S,P.Ag G) (v:Fin n) :
  Wf S v≤ Wh {u|G.Adj u v}:=by
 induction S with
 | nil => exact bot_le
 | cons P DB ih =>
   exact sup_le (P.Wl (h P EI) v)
    (ih (fun Q hq↦h Q (EH _ hq)))
def Wn {n:ℕ} (G:CL (Fin n)) (v:Fin n) :
  CU n →ₗ[ℚ] (qi G v→ ℚ) where
 toFun f u:=f u
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def Wo {n:ℕ} (G:CL (Fin n)) (v:Fin n) :
  (qi G v→ ℚ) →ₗ[ℚ] CU n:=by
 refine {
  toFun:=fun f u↦if h:G.Adj u v then f ⟨u,h⟩ else 0
  map_add':=fun f g↦ ?_
  map_smul':=fun s f↦ ?_ }
 ·funext u
  by_cases h:G.Adj u v<;>simp[h]
 ·funext u
  by_cases h:G.Adj u v<;>simp[h]
lemma Wp {n:ℕ} (G:CL (Fin n)) (v:Fin n)
  {r:Row n} (hr:r∈Wh {u|G.Adj u v}) (f:CU n) :
  r (Wo G v (Wn G v f))=r f:=by
 have he:=hr (f-Wo G v (Wn G v f)) (by
  intro x hx
  change G.Adj x v at hx
  simp[Wo,Wn,hx])
 exact (sub_eq_zero.mp (by simpa only[map_sub] using he)).symm
lemma Wq {n:ℕ} (G:CL (Fin n)) (v:Fin n) {D:qn n}
  (hD:D≤ Wh {u|G.Adj u v}) :
  Ak ℚ (D.map (Wo G v).dualMap)=Ak ℚ D:=by
 let L:=(Wo G v).dualMap.domRestrict D
 have hinj:Et L:=by
  intro r s hrs
  apply jA
  apply LinearMap.ext
  intro f
  have h:=congrArg (fun g:je ℚ (qi G v→ ℚ)↦g (Wn G v f)) hrs
  change (r:Row n) (Wo G v (Wn G v f)) =
   (s:Row n) (Wo G v (Wn G v f)) at h
  simpa only[Wp _ _ (hD r.property),Wp _ _ (hD s.property)] using h
 have h:=L.finrank_range_add_finrank_ker
 rw[Fw.mpr hinj,finrank_bot,add_zero] at h
 change Ak ℚ ((Wo G v).dualMap.domRestrict D).range=_ at h
 rw[LinearMap.range_domRestrict] at h
 exact h
lemma Wr {n:ℕ} (G:CL (Fin n)) (v:Fin n) {D:qn n}
  {C:Submodule ℚ (CU n)} (hd:D≤ Wh {u|G.Adj u v})
  (hC:D≤ C.dualAnnihilator) :
  D.map (Wo G v).dualMap≤(XI G C v).range.dualAnnihilator:=by
 rintro r ⟨s,hs,rfl⟩
 rw[CC]
 rintro _ ⟨f,rfl⟩
 change s (Wo G v (Wn G v (f:CU n)))=0
 rw[Wp _ _ (hd hs)]
 exact (CC _).mp (hC hs) _ f.property
lemma Ws {n:ℕ} (G:CL (Fin n)) (v:Fin n) {D:qn n}
  {C:Submodule ℚ (CU n)} {r:Row n}
  (hd:D≤ Wh {u|G.Adj u v}) (hr:r∈Wh {u|G.Adj u v})
  (he:D.map (Wo G v).dualMap=(XI G C v).range.dualAnnihilator)
  (ann: ∀f∈C,r f=0):r∈D:=by
 have hr':(Wo G v).dualMap r∈D.map (Wo G v).dualMap:=by
  rw[he]
  rw[CC]
  rintro _ ⟨f,rfl⟩
  change r (Wo G v (Wn G v (f:CU n)))=0
  rw[Wp _ _ hr]
  exact ann _ f.property
 obtain⟨s,hs,es⟩:=hr'
 have eq:s=r:=by
  apply LinearMap.ext
  intro f
  have h:=congrArg (fun g:je ℚ (qi G v→ ℚ)↦g (Wn G v f)) es
  change s (Wo G v (Wn G v f)) =
   r (Wo G v (Wn G v f)) at h
  simpa only[Wp _ _ (hd hs),Wp _ _ hr] using h
 simpa[eq] using hs
private structure Ae {n:ℕ} (G H:CL (Fin n)) where
 emb:CubeVertex↪Fin n
 x:Fin 8
 y:Fin 8
 adjacent:cube.Adj (qM x) (qM y)
 missing: ¬G.Adj (emb (qM x)) (emb (qM y))
 change (u v:Fin n):H.Adj u v↔G.Adj u v ∨
  (u=emb (qM x)∧v=emb (qM y)) ∨
  (u=emb (qM y)∧v=emb (qM x))
 present (u v:CubeVertex):cube.Adj u v→ H.Adj (emb u) (emb v)
lemma Wt {n:ℕ} {G H:CL (Fin n)}
  (h:GC G H):Nonempty (Ae G H):=by
 obtain⟨a,b,_,hn,he,e,hg,x,y,hx,rfl,rfl⟩:=h
 obtain⟨i,rfl⟩:=Xp x
 obtain⟨j,rfl⟩:=Xp y
 exact⟨⟨e,i,j,hx,hn,he,hg⟩⟩
def Ae.CP {n:ℕ} {G H:CL (Fin n)} (W:Ae G H):Za n :=
 let shape:=Xt W.x W.y W.adjacent
 ⟨⟨W.emb∘Xr W.x W.y,W.emb.injective.comp shape.2.2.1⟩,
  ⟨W.emb∘Xs W.x W.y,W.emb.injective.comp shape.2.2.2.1⟩⟩
lemma Ae.Wu {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  W.CP.Zi 0=W.emb (qM W.x) :=
 congrArg W.emb (Xt W.x W.y W.adjacent).1
lemma Ae.DA {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  W.CP.Zj 1=W.emb (qM W.y) :=
 congrArg W.emb (Xt W.x W.y W.adjacent).2.1
lemma Ae.Wv {n:ℕ} {G H:CL (Fin n)} (W:Ae G H)
  (i j:Fin 4):W.CP.Zi i≠W.CP.Zj j :=
 W.emb.injective.ne ((Xt W.x W.y W.adjacent).2.2.2.2.1 i j)
lemma Ae.DH {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  G≤ H:=fun u v e↦(W.change u v).mpr (Or.inl e)
lemma Ae.Ww {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  W.CP.Ag H:=fun i j h↦W.present _ _
   ((Xt W.x W.y W.adjacent).2.2.2.2.2 i j h)
lemma Ae.Wx {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  W.CP.CO.Ag H:=fun i j h↦(W.Ww j i h.symm).symm
lemma Ae.Wy {n:ℕ} {G H:CL (Fin n)} (W:Ae G H)
  {i j:Fin 4} (hij:i≠j) (hold:i≠0∨j≠1) :
  G.Adj (W.CP.Zi i) (W.CP.Zj j):=by
 rcases (W.change _ _).mp (W.Ww i j hij) with h|⟨hx,hy⟩|⟨hy,_⟩
 ·exact h
 ·exact (hold.elim (fun hn↦hn (W.CP.Zi.injective (hx.trans W.Wu.symm)))
   (fun hn↦hn (W.CP.Zj.injective (hy.trans W.DA.symm)))).elim
 ·exact (W.Wv i 1 (hy.trans W.DA.symm)).elim
lemma Ae.Wz {n:ℕ} {G H:CL (Fin n)} (W:Ae G H) :
  H.edgeSet.ncard=G.edgeSet.ncard+1:=by
 have hset:H.edgeSet=insert s(W.emb (qM W.x),W.emb (qM W.y)) G.edgeSet:=by
  ext v
  induction v using Sym2.inductionOn with
  | _ a b =>
   simpa only[Fs,Set.mem_insert_iff,Gc,or_comm] using W.change a b
 rw[hset,Set.ncard_insert_of_notMem]
 simpa only[Fs] using W.missing
lemma WA {n Zg:ℕ} (Zh:Fin (Zg+1)→ CL (Fin n))
  (ending:Zh (jy Zg)= ⊤) (step: ∀j:Fin Zg,
   GC (Zh j.castSucc) (Zh j.succ)) (i:Fin (Zg+1)) :
  GB (Zh i):=by
 let k:=Zg-i.val
 let t:Fin (k+1)→ Fin (Zg+1):=fun j↦⟨i.val+j.val,by
  have h:=j.isLt
  have hi:=i.isLt
  dsimp[k] at h
  omega⟩
 refine⟨k,Zh∘t,?_,?_,?_⟩
 ·rfl
 ·rw[Ev,←ending]
  congr 1
  apply Fin.ext
  have hi:=i.isLt
  simp[t,k]
  omega
 ·intro j
  let l:Fin Zg:=⟨i.val+j.val,by
   have h:=j.isLt
   dsimp[k] at h
   omega⟩
  exact step l
lemma WB {n:ℕ} (D:qn n) :
  Ak ℚ D.dualCoannihilator+Ak ℚ D=n:=by
 have h:=FE D.dualCoannihilator
 rw[FD] at h
 simpa[CU,Fc] using h
lemma WC {n:ℕ} [Ze n] (S:List (Za n))
  (a b:ℚ):(fun v↦a+Ad v*b)∈(We S).dualCoannihilator:=by
 induction S with
 | nil => simp[We,Submodule.dualCoannihilator_bot]
 | cons P DB ih =>
   rw[We,Cv,CE]
   exact⟨(XZ P.Zi _).mpr ⟨a,b,fun _↦rfl⟩,ih⟩
lemma WD {n:ℕ} (G:CL (Fin n)) :
  (∑ v:Fin n,2*Ak ℚ (qi G v→ ℚ))=4*G.edgeSet.ncard:=by
 letI:DecidableRel G.Adj:=Classical.decRel _
 have h (v:Fin n):FM (qi G v)=G.degree v:=by
  let e:qi G v ≃ G.neighborSet v :=
   ⟨fun u↦⟨u.val,u.property.symm⟩,fun u↦⟨u.val,u.property.symm⟩,
    fun _↦rfl,fun _↦rfl⟩
  rw[Fintype.card_congr e]
  exact G.card_neighborSet_eq_degree v
 simp only[Fc,h,←BD,←G.dart_card_eq_sum_degrees,XC]
 omega
def score {n:ℕ} [Ze n] (G:CL (Fin n))
  (S:List (Za n)):ℤ :=
 4*(G.edgeSet.ncard:ℤ)+6+3*(Ak ℚ (We S):ℤ) -
  7*n-2*((∑ v,Ak ℚ (Wf S v):ℕ):ℤ)
lemma WE {n:ℕ} [Ze n] (G:CL (Fin n)) :
  score G []=4*(G.edgeSet.ncard:ℤ)+6-7*n:=by
 change 4*(G.edgeSet.ncard:ℤ)+6+3*(Ak ℚ (⊥ :qn n):ℤ) -
  7*n-2*((∑ _:Fin n,Ak ℚ (⊥ :qn n):ℕ):ℤ)=_
 simp only[finrank_bot,Finset.sum_const_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
lemma WF {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G)
  (S:List (Za n)) (CY: ∀P∈S,P.Ag G) :
  0≤ score G S∧(score G S=0→ ∀v:Fin n,
   (Wf S v).map (Wo G v).dualMap =
    (XI G (We S).dualCoannihilator v).range.dualAnnihilator):=by
 let C:=(We S).dualCoannihilator
 let L (v:Fin n):=(Wf S v).map (Wo G v).dualMap
 have hL (v:Fin n):L v≤(XI G C v).range.dualAnnihilator :=
  Wr G v (Wm CY v)
   ((Wg S v).trans (le_of_eq
    (FD (W:=We S)).symm))
 have hdim (v:Fin n):Ak ℚ (L v)=Ak ℚ (Wf S v) :=
  Wq G v (Wm CY v)
 have h:=XP hn G sat C (WC S) L hL
 rw[WD] at h
 have hsum:(∑ v:Fin n,(2*Ak ℚ (L v)+4)) =
   2*(∑ v,Ak ℚ (Wf S v))+4*n:=by
  simp[hdim,BS,BD,mul_comm 4]
 rw[hsum] at h
 have hc:Ak ℚ C+Ak ℚ (We S)=n:=WB _
 change 3*(Ak ℚ C-2) +
  (2*(∑ v,Ak ℚ (Wf S v))+4*n)≤4*G.edgeSet.ncard at h
 have Ep (c x a m:ℕ) (hd:c+x=n)
   (hs:3*(c-2)+(2*a+4*n)≤4*m) :
   0≤4*(m:ℤ)+6+3*x-7*n-2*a ∧
   (4*(m:ℤ)+6+3*x-7*n-2*a=0 →
    3*(c-2)+(2*a+4*n)=4*m):=by omega
 have conclusions:=Ep _ _ _ _ hc h
 unfold score
 refine⟨conclusions.1,fun hz↦ ?_⟩
 have eq:3*(Ak ℚ C-2)+ ∑ v,(2*Ak ℚ (L v)+4) =
   ∑ v,2*Ak ℚ (qi G v→ ℚ):=by
  rw[hsum,WD]
  exact conclusions.2 hz
 exact XQ hn G sat C (WC S) L hL eq
def Ah {n:ℕ} (D E:qn n):ℕ :=
 Ak ℚ (D⊔E:qn n)-Ak ℚ D
lemma WG {n:ℕ} (D E:qn n) :
  Ak ℚ (D⊔E:qn n)=Ak ℚ D+Ah D E:=by
 have h:=Cz (show D≤ D⊔E from le_sup_left)
 unfold Ah
 omega
lemma WH {n:ℕ} (D E:qn n):Ah D E≤ Ak ℚ E:=by
 have h:=CA D E
 unfold Ah
 omega
lemma WI {n:ℕ} (D E F:qn n) :
  Ah D (E⊔F)≤ Ah D E+Ah D F:=by
 have eq:=CA (D⊔E) (D⊔F)
 have hi:=Cz (show D≤(D⊔E)⊓(D⊔F) from
  le_inf le_sup_left le_sup_left)
 have eh:(D⊔E)⊔(D⊔F)=D⊔(E⊔F):=by
  apply le_antisymm
  ·exact sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
    (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  ·exact sup_le (le_sup_left.trans le_sup_left)
    (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
 rw[eh,WG D (E⊔F),WG D E,WG D F] at eq
 omega
def WJ {n:ℕ} [Ze n]
  (D:qn n) (p:Fin 4↪Fin n) (port:Fin 4):CM (Fin 4):=by
 exact (jd.erase port).filter (fun j↦Zm p j∉D)
lemma WK {n:ℕ} [Ze n] (D:qn n) (p:Fin 4↪Fin n)
  (port:Fin 4) :
  3*Ah D (CZ p)+(if Ah D (CZ p)=1 then 1 else 0) ≤
   2*(WJ D p port).card:=by
 let h:=Ah D (CZ p)
 let base:=(jd:CM (Fin 4)).erase port
 let gone:=base.filter (fun j↦Zm p j∈D)
 have hsum:gone.card+(WJ D p port).card=3:=by
  simpa[gone,WJ,base] using
   (Aw (s:=base) (p:=fun j↦Zm p j∈D))
 have htwo:=WH D (CZ p)
 rw[XY] at htwo
 change 3*h+(if h=1 then 1 else 0)≤_
 by_cases e0:h=0
 ·simp[e0]
 ·by_cases e1:h=1
  ·have hg:gone.card≤1:=AC.mpr (by
    intro i hi j hj
    by_contra hn
    have hb:CZ p≤ D:=by
     rw[XX p hn]
     exact sup_le ((CJ _ _).mpr (Bl.mp hi).2)
      ((CJ _ _).mpr (Bl.mp hj).2)
    apply e0
    change Ah D (CZ p)=0
    unfold Ah
    rw[sup_eq_left.mpr hb,Nat.sub_self])
   simp[e1]
   omega
  ·have hg:gone.card=0:=At.mpr (by
    apply AR.mpr
    intro j hj
    have hm:qb (Zm p j)≤ D⊓CZ p :=
     le_inf ((CJ _ _).mpr (Bl.mp hj).2)
      (XR p j)
    have hl:=Cz hm
    rw[qb,finrank_span_singleton (XV p j)] at hl
    have hr:=CA D (CZ p)
    rw[XY,WG] at hr
    change Ah D (CZ p)≤2 at htwo
    change Ah D (CZ p)≠0 at e0
    change Ah D (CZ p)≠1 at e1
    omega)
   simp[e1]
   change h≤2 at htwo
   omega
def Aj {n:ℕ} [Ze n]
  (S:List (Za n)) (P:Za n):CM (Fin 4):=by
 exact jd.filter (fun i↦Zm P.Zi i∉Wf S (P.Zj i))
lemma WL {n:ℕ} [Ze n]
  (S:List (Za n)) (P:Za n) (port:Fin 4) :
  (WJ (We S) P.Zi port).card≤((Aj S P).erase port).card:=by
 apply AB
 intro i hi
 obtain⟨he,hm⟩:=Bl.mp hi
 exact Bk.mpr ⟨(Bk.mp he).1,Bl.mpr
  ⟨BC _,fun h↦hm (Wg S _ h)⟩⟩
lemma WM {n:ℕ} (D:qn n) (r:Row n) :
  haveI:=Classical.propDecidable (r∈D)
  Ak ℚ (qb r⊔D:qn n) =
   Ak ℚ D+(if r∈D then 0 else 1):=by
 by_cases h:r∈D
 ·have hs:qb r≤ D:=(CJ _ _).mpr h
  rw[sup_eq_right.mpr hs,if_pos h,add_zero]
 ·rw[sup_comm,if_neg h]
  exact Submodule.finrank_sup_span_singleton h
lemma Za.WN {n:ℕ} [Ze n] (P:Za n) (v:Fin n)
  (h: ¬ ∃i,P.Zj i=v):P.Dn v= ⊥ :=by
 simp[Za.Dn,h]
lemma WO {n:ℕ} [Ze n] (P Q:Za n)
  (disjoint: ∀i j,P.Zj i≠Q.Zj j) (S:List (Za n)) :
  (∑ v,Ak ℚ (Wf (P::Q::S) v)) =
   (∑ v,Ak ℚ (Wf S v))+(Aj S P).card+(Aj S Q).card:=by
 let f (v:Fin n):=Ak ℚ (Wf (P::Q::S) v)-Ak ℚ (Wf S v)
 have ht (v:Fin n):Ak ℚ (Wf (P::Q::S) v) =
   Ak ℚ (Wf S v)+f v:=by
  have h:=Cz (show Wf S v ≤
   P.Dn v⊔(Q.Dn v⊔Wf S v) from le_sup_right.trans le_sup_right)
  change Ak ℚ (Wf S v)≤ Ak ℚ (Wf (P::Q::S) v) at h
  dsimp[f]
  omega
 have hp (i:Fin 4):f (P.Zj i) =
   if Zm P.Zi i∈Wf S (P.Zj i) then 0 else 1:=by
  have ho:=Q.WN (P.Zj i) (by rintro⟨j,hj⟩;exact disjoint i j hj.symm)
  change Ak ℚ (P.Dn (P.Zj i)⊔(Q.Dn (P.Zj i)⊔_):qn n)-_=_
  rw[P.Wb,ho,bot_sup_eq,WM,Nat.add_sub_cancel_left]
 have hq (j:Fin 4):f (Q.Zj j) =
   if Zm Q.Zi j∈Wf S (Q.Zj j) then 0 else 1:=by
  have ho:=P.WN (Q.Zj j) (by rintro⟨i,hi⟩;exact disjoint i j hi)
  change Ak ℚ (P.Dn (Q.Zj j)⊔(Q.Dn (Q.Zj j)⊔_):qn n)-_=_
  rw[Q.Wb,ho,bot_sup_eq,WM,Nat.add_sub_cancel_left]
 let A:=(jd:CM (Fin 4)).image P.Zj
 let B:=(jd:CM (Fin 4)).image Q.Zj
 have hd:Disjoint A B:=AQ.mpr (by
  intro v ha hb
  obtain⟨i,_,hi⟩:=Bm.mp ha
  obtain⟨j,_,hj⟩:=Bm.mp hb
  exact disjoint i j (hi.trans hj.symm))
 have hs: ∑ v∈A∪B,f v= ∑ v,f v:=Fa (BR _) (by
  intro v _ hv
  have ho:=Finset.notMem_union.mp hv
  have ha: ¬ ∃i,P.Zj i=v:=by
   rintro⟨i,hi⟩
   exact ho.1 (Bm.mpr ⟨i,BC _,hi⟩)
  have hb: ¬ ∃j,Q.Zj j=v:=by
   rintro⟨j,hj⟩
   exact ho.2 (Bm.mpr ⟨j,BC _,hj⟩)
  change Ak ℚ (P.Dn v⊔(Q.Dn v⊔_):qn n)-_=_
  rw[P.WN v ha,Q.WN v hb,bot_sup_eq,bot_sup_eq,Nat.sub_self])
 have ha: ∑ v∈A,f v=(Aj S P).card:=by
  rw[Cd (fun _ _ _ _ eq↦P.Zj.injective eq)]
  simp only[hp,Aj,EX]
  apply BV rfl
  intro i _
  by_cases h:Zm P.Zi i∈Wf S (P.Zj i)<;>simp[h]
 have hb: ∑ v∈B,f v=(Aj S Q).card:=by
  rw[Cd (fun _ _ _ _ eq↦Q.Zj.injective eq)]
  simp only[hq,Aj,EX]
  apply BV rfl
  intro i _
  by_cases h:Zm Q.Zi i∈Wf S (Q.Zj i)<;>simp[h]
 simp[ht,BS,←hs,Finset.sum_union hd,ha,hb,add_assoc]
lemma WP {n:ℕ} [Ze n] {G:CL (Fin n)}
  (S:List (Za n)) (CY: ∀P∈S,P.Ag G)
  (P:Za n) {i j:Fin 4} (hne:i≠j) (missing: ¬G.Adj (P.Zi i) (P.Zj j)) :
  j∈Aj S P:=by
 apply Bl.mpr
 refine⟨BC _,fun h↦ ?_⟩
 have hs:=Wm CY (P.Zj j) h
 have hzero:Zm P.Zi j (XT (P.Zi i))=0:=hs _ (by
  intro v hv
  unfold XT
  have hne':v≠P.Zi i:=by
   rintro rfl
   exact missing hv
  simp[hne'])
 exact (XU _ _ _).mp hzero ⟨i,hne,rfl⟩
lemma WQ {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G) :
  let D:=We S
  let P:=W.CP
  let Q:=P.CO
  let hP:=Ah D P.CN
  let hQ:=Ah D Q.CN
  let h:=Ah D (P.CN⊔Q.CN)
  let rP:=((Aj S P).erase 1).card
  let rQ:=((Aj S Q).erase 0).card
  score G S-score H (P::Q::S)=2*(rP+rQ:ℕ)-3*(h:ℤ) ∧
  3*hP+(if hP=1 then 1 else 0)+3*hQ+(if hQ=1 then 1 else 0)≤2*(rP+rQ) ∧
  h≤ hP+hQ:=by
 dsimp only
 let D:=We S
 let P:=W.CP
 let Q:=P.CO
 have hp:1∈Aj S P:=WP S CY P (by decide:(0:Fin 4)≠1)
  (by simpa only[P,W.Wu,W.DA] using W.missing)
 have hq:0∈Aj S Q:=WP S CY Q (by decide:(1:Fin 4)≠0)
  (by simpa only[Q,P,Za.CO,W.Wu,W.DA,Fg]
   using W.missing)
 have hd:=WO P Q (fun i j he↦W.Wv j i he.symm) S
 have hg:We (P::Q::S)=D⊔(P.CN⊔Q.CN):=by
  change P.CN⊔(Q.CN⊔D)=D⊔(P.CN⊔Q.CN)
  ac_rfl
 have hrp:=Au hp
 have hrq:=Au hq
 have boundP:=(WK D P.Zi 1).trans (Gp 2 (WL S P 1))
 have boundQ:=(WK D Q.Zi 0).trans (Gp 2 (WL S Q 0))
 change score G S-score H (P::Q::S) =
   2*(((Aj S P).erase 1).card+((Aj S Q).erase 0).card:ℕ) -
    3*(Ah D (P.CN⊔Q.CN):ℤ)∧_
 refine⟨?_,?_,WI D P.CN Q.CN⟩
 ·unfold score
  rw[W.Wz,hd,hg,WG]
  dsimp only[D] at *
  push_cast
  omega
 ·change 3*Ah D P.CN+(if Ah D P.CN=1 then 1 else 0) +
   3*Ah D Q.CN+(if Ah D Q.CN=1 then 1 else 0) ≤
    2*(((Aj S P).erase 1).card+((Aj S Q).erase 0).card)
  change 3*Ah D P.CN+(if Ah D P.CN=1 then 1 else 0) ≤
   2*((Aj S P).erase 1).card at boundP
  change 3*Ah D Q.CN+(if Ah D Q.CN=1 then 1 else 0) ≤
   2*((Aj S Q).erase 0).card at boundQ
  exact by omega
private inductive Af {n:ℕ} [Ze n]:List (Za n)→ Prop
 | nil:Af []
 | cons {P:Za n} {S:List (Za n)} :
   Disjoint P.CN (We S)→ Af S→ Af (P::S)
lemma WR {n:ℕ} [Ze n] {P:Za n}
  {S:List (Za n)} (h:P∈S):P.CN≤ We S:=by
 induction S with
 | nil => contradiction
 | cons Q DB ih =>
   rcases EG.mp h with rfl|hs
   ·exact le_sup_left
   ·exact (ih hs).trans le_sup_right
lemma WS {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) {P Q:Za n} (hp:P∈S) (hq:Q∈S)
  (hne:P≠Q):Disjoint P.CN Q.CN:=by
 induction ind with
 | nil => contradiction
 | @cons R DB dis ind ih =>
   rcases EG.mp hp with ep|hpRest
   ·rcases EG.mp hq with eq|hqRest
    ·exact (hne (ep.trans eq.symm)).elim
    ·subst P
     exact dis.mono_right (WR hqRest)
   ·rcases EG.mp hq with eq|hqRest
    ·subst Q
     exact dis.symm.mono_left (WR hpRest)
    ·exact ih hpRest hqRest
lemma WT {n:ℕ} {D E:qn n} (dis:Disjoint D E)
  {a b c d:Row n} (ha:a∈D) (hb:b∈E) (hc:c∈D) (hd:d∈E)
  (eq:a+b=c+d):a=c∧b=d:=by
 have he:a-c=d-b:=by
  calc
   a-c=(a+b)-c-b:=by abel
   _=d-b:=by rw[eq];abel
 have hzero:=Cu.mp dis (a-c) (D.sub_mem ha hc)
  (he.symm▸E.sub_mem hd hb)
 have h:=sub_eq_zero.mp hzero
 exact⟨h,add_left_cancel (h▸eq)⟩
lemma WU {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) {u v:Fin n} (hne:u≠v) :
  Disjoint (Wf S u) (Wf S v):=by
 induction ind with
 | nil => exact disjoint_bot_left
 | @cons P DB hd ihind ih =>
   apply Cu.mpr
   intro r hu hv
   obtain⟨a,ha,b,hb,hab⟩:=CH.mp hu
   obtain⟨c,hc,d,hdd,hcd⟩:=CH.mp hv
   obtain⟨eq₁,eq₂⟩:=WT hd (P.Wc _ ha) (Wg _ _ hb)
    (P.Wc _ hc) (Wg _ _ hdd) (hab.trans hcd.symm)
   have az:=Cu.mp (P.Wd hne) a ha (eq₁.symm▸hc)
   have bz:=Cu.mp ih b hb (eq₂.symm▸hdd)
   simpa[az,bz] using hab.symm
lemma WV {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) {P:Za n} (hp:P∈S) {v:Fin n} {r:Row n}
  (hr:r∈Wf S v) (hg:r∈P.CN):r∈P.Dn v:=by
 induction ind with
 | nil => contradiction
 | @cons Q DB hd hi ih =>
   obtain⟨a,ha,b,hb,hab⟩:=CH.mp hr
   rcases EG.mp hp with hP|hp
   ·subst P
    obtain⟨eq,_⟩:=WT hd (Q.Wc _ ha) (Wg _ _ hb)
     hg (Gf _) (hab.trans (add_zero r).symm)
    exact eq▸ha
   ·obtain⟨_,eq⟩:=WT hd (Q.Wc _ ha) (Wg _ _ hb)
     (Gf _) (WR hp hg) (hab.trans (zero_add r).symm)
    exact ih hp (eq▸hb)
def WW {n:ℕ} [Ze n]
  (u v w:Fin n):List (Za n)→ qn n
 | [] => ⊥
 | P::DB =>
  haveI:=Classical.propDecidable (u∈jp P.Zj∧v∈jp P.Zj∧w∈jp P.Zj)
  (if u∈jp P.Zj∧v∈jp P.Zj∧w∈jp P.Zj then P.CN else ⊥) ⊔
   WW u v w DB
lemma WX {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) {u v w:Fin n} (huv:u≠v) (huw:u≠w) (hvw:v≠w)
  {a b c:Row n} (ha:a∈Wf S u) (hb:b∈Wf S v) (hc:c∈Wf S w)
  (eq:a+b+c=0):a∈WW u v w S∧b∈WW u v w S ∧
   c∈WW u v w S:=by
 induction ind generalizing a b c with
 | nil => exact⟨ha,hb,hc⟩
 | @cons P DB hd hi ih =>
   obtain⟨a₁,ha₁,a₂,ha₂,ea⟩:=CH.mp ha
   obtain⟨b₁,hb₁,b₂,hb₂,eb⟩:=CH.mp hb
   obtain⟨c₁,hc₁,c₂,hc₂,ec⟩:=CH.mp hc
   have hsum:(a₁+b₁+c₁)+(a₂+b₂+c₂)=0+0:=by
    calc
     _=(a₁+a₂)+(b₁+b₂)+(c₁+c₂):=by abel
     _=_:=by rw[ea,eb,ec,eq,zero_add]
   obtain⟨eq₁,eq₂⟩:=WT hd
    (P.CN.add_mem (P.CN.add_mem (P.Wc _ ha₁) (P.Wc _ hb₁)) (P.Wc _ hc₁))
    ((We DB).add_mem ((We DB).add_mem
     (Wg _ _ ha₂) (Wg _ _ hb₂)) (Wg _ _ hc₂))
    (Gf _) (Gf _) hsum
   obtain⟨hA,hB,hC⟩:=ih ha₂ hb₂ hc₂ eq₂
   have lifting {v:Fin n} {r:Row n} (hr:r∈P.Dn v) (hn:r≠0) :
     v∈jp P.Zj:=by
    by_contra h
    change ¬ ∃i,P.Zj i=v at h
    rw[P.WN v h,CB] at hr
    exact hn hr
   rcases Dt.Zz (P.Wd huv) (P.Wd huw)
    (P.Wd hvw) ha₁ hb₁ hc₁ eq₁ with⟨ah,bh,ch⟩|⟨ah,bh,ch⟩
   ·simp only[WW]
    exact⟨CH.mpr ⟨_,by simp[ah],_,hA,ea⟩,
     CH.mpr ⟨_,by simp[bh],_,hB,eb⟩,
     CH.mpr ⟨_,by simp[ch],_,hC,ec⟩⟩
   ·have h:u∈jp P.Zj∧v∈jp P.Zj∧w∈jp P.Zj :=
     ⟨lifting ha₁ ah,lifting hb₁ bh,lifting hc₁ ch⟩
    simp only[WW,if_pos h]
    exact⟨CH.mpr ⟨_,P.Wc _ ha₁,_,hA,ea⟩,
     CH.mpr ⟨_,P.Wc _ hb₁,_,hB,eb⟩,
     CH.mpr ⟨_,P.Wc _ hc₁,_,hC,ec⟩⟩
lemma WY {n:ℕ} [Ze n] {S:List (Za n)} {u v w:Fin n}
  {D:qn n} (h: ∀P∈S,u∈jp P.Zj→ v∈jp P.Zj →
   w∈jp P.Zj→ P.CN≤ D):WW u v w S≤ D:=by
 induction S with
 | nil => exact bot_le
 | cons P DB ih =>
   unfold WW
   apply sup_le _ (ih (fun Q hQ↦h Q (EH _ hQ)))
   split
   ·rename_i hp
    exact h P EI hp.1 hp.2.1 hp.2.2
   ·exact bot_le
lemma WZ {n:ℕ} [Ze n] {a b c:Fin n}
  (hab:a≠b) (hac:a≠c) (hbc:b≠c):XG a b c≠0:=by
 intro hz
 have e:=congrArg (fun r:Row n↦r (XT a)) hz
 apply (Xb n).ne hbc
 apply sub_eq_zero.mp
 simpa[XT,XG,XF,hab.symm,hac.symm] using e
lemma Va {n:ℕ} [Ze n] (p:Fin 4↪Fin n) {a b c:Fin n}
  (ha:a∈jp p) (hb:b∈jp p) (hc:c∈jp p) :
  XG a b c∈CZ p:=by
 rw[←FD (W:=CZ p),CC]
 intro f hf
 obtain⟨u,v,hav⟩:=(XZ p f).mp hf
 obtain⟨i,rfl⟩:=ha
 obtain⟨j,rfl⟩:=hb
 obtain⟨k,rfl⟩:=hc
 change XF (p i) (p j) (p k) f=0
 simp only[XF,hav]
 ring
lemma Vb {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) (Dh: ∀P∈S,P.CO∈S)
  {P Q:Za n} (hp:P∈S) (hq:Q∈S)
  {u v w:Fin n} (huv:u≠v) (huw:u≠w) (hvw:v≠w)
  (p₁:u∈jp P.Zj) (p₂:v∈jp P.Zj) (p₃:w∈jp P.Zj)
  (q₁:u∈jp Q.Zj) (q₂:v∈jp Q.Zj) (q₃:w∈jp Q.Zj) :
  P=Q:=by
 by_contra hne
 have hd:=WS ind (Dh P hp) (Dh Q hq)
  (fun h↦hne (by simpa only[Za.Wa] using congrArg Za.CO h))
 exact WZ huv huw hvw (Cu.mp hd _
  (Va P.Zj p₁ p₂ p₃) (Va Q.Zj q₁ q₂ q₃))
lemma Vc: ∀port:Fin 4,∃i j k:Fin 4,
  i≠j∧i≠k∧j≠k∧i≠port∧j≠port∧k≠port ∧
   ∀v,v≠port→ v=i∨v=j∨v=k:=by decide
lemma Vd {n:ℕ} [Ze n] {S:List (Za n)}
  (ind:Af S) (Dh: ∀P∈S,P.CO∈S)
  (P:Za n) (port:Fin 4)
  (old: ∀i,i≠port→ Zm P.Zi i∈Wf S (P.Zj i)) :
  ∃Q∈S,P.CN≤ Q.CN ∧
   ∀j,j≠port→ Zm P.Zi j∈Q.Dn (P.Zj j):=by
 obtain⟨i,j,k,hij,hik,hjk,hi,hj,hk,Eh⟩:=Vc port
 let r:=Zm P.Zi
 have hkr:r k∈qb (r i)⊔qb (r j):=by
  rw[←XX P.Zi hij]
  exact CK ⟨k,rfl⟩
 obtain⟨a,ha,b,hb,eq⟩:=CH.mp hkr
 obtain⟨x,rfl⟩:=CF.mp ha
 obtain⟨y,rfl⟩:=CF.mp hb
 have hnx:x≠0:=by
  intro h
  have hr:r k∈qb (r j):=by simpa[h,←eq] using hb
  exact XV P.Zi k (Cu.mp (XW P.Zi hjk)
   _ hr (CK (FG _)))
 have hny:y≠0:=by
  intro h
  have hr:r k∈qb (r i):=by simpa[h,←eq] using ha
  exact XV P.Zi k (Cu.mp (XW P.Zi hik)
   _ hr (CK (FG _)))
 have hrel:=WX ind (P.Zj.injective.ne hij) (P.Zj.injective.ne hik)
  (P.Zj.injective.ne hjk) ((Wf S _).smul_mem x (old i hi))
  ((Wf S _).smul_mem y (old j hj)) ((Wf S _).neg_mem (old k hk))
  (show x•r i+y•r j+ -r k=0 by rw[eq,add_neg_cancel])
 let C:=WW (P.Zj i) (P.Zj j) (P.Zj k) S
 have hrs:r i∈C∧r j∈C∧r k∈C :=
  ⟨(C.smul_mem_iff hnx).mp hrel.1,(C.smul_mem_iff hny).mp hrel.2.1,
   (C.neg_mem_iff).mp hrel.2.2⟩
 have exists_common: ∃Q∈S,P.Zj i∈jp Q.Zj∧P.Zj j∈jp Q.Zj ∧
   P.Zj k∈jp Q.Zj:=by
  by_contra e
  have hd:C≤ ⊥ :=WY (fun T ht a b c↦(e ⟨T,ht,a,b,c⟩).elim)
  exact XV P.Zi i (by simpa using hd hrs.1)
 obtain⟨Q,hQ,iq,jq,kq⟩:=exists_common
 have hCQ:C≤ Q.CN:=WY (fun T ht a b c↦by
  have hs:=Vb ind Dh ht hQ
   (P.Zj.injective.ne hij) (P.Zj.injective.ne hik) (P.Zj.injective.ne hjk)
   a b c iq jq kq
  exact hs.symm▸le_rfl)
 have hg:P.CN≤ Q.CN:=by
  change CZ P.Zi≤ Q.CN
  rw[XX P.Zi hij]
  exact sup_le ((CJ _ _).mpr (hCQ hrs.1))
   ((CJ _ _).mpr (hCQ hrs.2.1))
 exact⟨Q,hQ,hg,fun v hv↦WV ind hQ (old v hv)
  (hg (CK ⟨v,rfl⟩))⟩
lemma Ve {n:ℕ} [Ze n] {P Q:Za n}
  (le:P.CN≤ Q.CN) :
  ∃m:Fin 4↪Fin 4,(∀j,Q.Zi (m j)=P.Zi j) ∧
   ∀j,Zm P.Zi j∈Q.Dn (P.Zj j) →
    P.Zj j=Q.Zj (m j):=by
 have tail_sub (i:Fin 4): ∃j,Q.Zi j=P.Zi i:=by
  by_contra nh
  let j:Fin 4:=if i=0 then 1 else 0
  have hij:i≠j:=by dsimp[j];split<;>simp_all
  have hr:Zm P.Zi j∈P.CN:=CK ⟨j,rfl⟩
  have hs:=Wk Q.Zi (le hr)
  have hz:Zm P.Zi j (XT (P.Zi i))=0:=hs _ (by
   rintro v ⟨k,rfl⟩
   exact if_neg (fun eq↦nh ⟨k,eq⟩))
  exact (XU _ _ _).mp hz ⟨i,hij,rfl⟩
 choose m hm using tail_sub
 let e:Fin 4↪Fin 4:=⟨m,fun i j e↦P.Zi.injective ((hm i).symm.trans
  ((congrArg Q.Zi e).trans (hm j)))⟩
 refine⟨e,hm,fun i hi↦ ?_⟩
 by_cases h: ∃j,Q.Zj j=P.Zj i
 ·obtain⟨j,hj⟩:=h
  rw[←hj,Q.Wb] at hi
  obtain⟨a,ha⟩:=CF.mp hi
  have hz:Zm P.Zi i (XT (P.Zi i))=0 :=
   (XU _ _ _).mpr (by rintro⟨k,hn,eq⟩;exact hn (P.Zi.injective eq))
  have ha':a≠0:=by
   intro e
   exact XV P.Zi i (by simpa[e] using ha.symm)
  have ev:=congrArg (fun r:Row n↦r (XT (P.Zi i))) ha
  have hp:Zm Q.Zi j (XT (P.Zi i))=0 :=
   (mul_eq_zero.mp (by simpa[hz] using ev)).resolve_left ha'
  have eq:m i=j:=by
   by_contra hn
   exact (XU _ _ _).mp hp ⟨m i,hn,hm i⟩
  change P.Zj i=Q.Zj (m i)
  rw[eq]
  exact hj.symm
 ·rw[Q.WN _ h,CB] at hi
  exact (XV _ _ hi).elim
lemma Vf {n:ℕ} [Ze n] {G:CL (Fin n)}
  (free:Dt.ZA G) {S:List (Za n)}
  (ind:Af S) (Dh: ∀P∈S,P.CO∈S)
  (CY: ∀P∈S,P.Ag G)
  (P:Za n) {i₀ j₀:Fin 4} (hne:i₀≠j₀)
  (missing: ¬G.Adj (P.Zi i₀) (P.Zj j₀))
  (old: ∀i j,i≠j→(i≠i₀∨j≠j₀)→ G.Adj (P.Zi i) (P.Zj j))
  (locRows: ∀j,j≠j₀→ Zm P.Zi j∈Wf S (P.Zj j)):False:=by
 obtain⟨Q,hQ,le,hmatches⟩:=Vd ind Dh P j₀ locRows
 obtain⟨m,hm,hhead⟩:=Ve le
 have hi:=hhead i₀ (hmatches i₀ hne)
 obtain⟨a,b,hab,hai,haj,hbi,hbj⟩:=Ab.Zu i₀ j₀ hne
 have left (k:Fin 4) (hka:a≠k) (hkb:b≠k) :
   G.Adj (P.Zi a) (Q.Zj (m k))∧G.Adj (P.Zi b) (Q.Zj (m k)):=by
  rw[←hm a,←hm b]
  exact⟨CY Q hQ _ _ (m.injective.ne hka),CY Q hQ _ _ (m.injective.ne hkb)⟩
 obtain⟨ia,ib⟩:=left i₀ hai hbi
 obtain⟨ja,jb⟩:=left j₀ haj hbj
 have aold:=old a j₀ haj (Or.inl hai)
 have bold:=old b j₀ hbj (Or.inl hbi)
 rcases free (P.Zi.injective.ne hab) ia ib ja jb aold bold with e|e|e
 ·exact hne (m.injective (Q.Zj.injective e))
 ·exact hne (P.Zj.injective (hi.trans e))
 ·apply missing
  rw[←hm i₀,←e]
  exact CY Q hQ _ _ (m.injective.ne hne)
lemma Vg {n:ℕ} (D E:qn n)
  (h:Ah D E=Ak ℚ E):Disjoint E D:=by
 have hh:=CA D E
 rw[WG D E,h] at hh
 have hz:Ak ℚ (D⊓E:qn n)=0:=by omega
 exact (disjoint_iff.mpr (Cx.mp hz)).symm
lemma Vh {n:ℕ} [Ze n] (S:List (Za n))
  (P:Za n) (port:Fin 4) (h:((Aj S P).erase port).card=0) :
  ∀j,j≠port→ Zm P.Zi j∈Wf S (P.Zj j):=by
 intro j hj
 by_contra hh
 have hm:j∈(Aj S P).erase port:=Bk.mpr
  ⟨hj,Bl.mpr ⟨BC _,hh⟩⟩
 rw[At.mp h] at hm
 exact BF _ hm
def Vi {n Zg:ℕ} {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀j:Fin Zg,Ae (Zh j.castSucc) (Zh j.succ)) :
  Fin (Zg+1)→ List (Za n) :=
 Fin.induction [] (fun j S↦(W j).CP::(W j).CP.CO::S)
lemma Vj {n Zg:ℕ} {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀j:Fin Zg,Ae (Zh j.castSucc) (Zh j.succ)) (i:Fin (Zg+1)) :
  ∀P∈Vi W i,P.Ag (Zh i):=by
 induction i using Fin.induction with
 | zero => simp[Vi]
 | succ j ih =>
   intro P hp
   change P∈(W j).CP::(W j).CP.CO::Vi W j.castSucc at hp
   rcases EG.mp hp with rfl|hp
   ·exact (W j).Ww
   rcases EG.mp hp with rfl|hp
   ·exact (W j).Wx
   ·exact fun a b h↦(W j).DH (ih P hp a b h)
lemma Vk {n Zg:ℕ} {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀j:Fin Zg,Ae (Zh j.castSucc) (Zh j.succ)) (i:Fin (Zg+1)) :
  ∀P∈Vi W i,P.CO∈Vi W i:=by
 induction i using Fin.induction with
 | zero => simp[Vi]
 | succ j ih =>
   simp only[Vi,FY,EG]
   intro P h
   rcases h with rfl|rfl|h
   ·exact Or.inr (Or.inl rfl)
   ·exact Or.inl (Za.Wa _)
   ·exact Or.inr (Or.inr (ih P h))
lemma Vl {n:ℕ} [Ze n] {G:CL (Fin n)}
  {a b c u:Fin n} (ha:G.Adj a u) (hb:G.Adj b u) (hc:G.Adj c u) :
  XG a b c∈Wh {v|G.Adj v u}:=by
 intro f h
 simp[XG,XF,h a ha,h b hb,h c hc]
end LI
namespace LI
open scoped BigOperators Matrix
def Vm {R:Type*} [Ring R] (t:Fin 4→ R):Fin 4→ R×R :=
 ![(t 3-t 1,t 1-t 2),(t 3-t 0,t 0-t 2),
  (0,t 0-t 1),(t 0-t 1,0)]
def Vn {R:Type*} [Ring R] (t u:Fin 4→ R):Matrix (Fin 4) (Fin 4) R :=
 fun j↦let (a,b):=Vm t j
  ![a,b,u j*a,u j*b]
lemma Vo {R S:Type*} [Ring R] [Ring S] (f:R →+*S)
  (t u:Fin 4→ R) :
  (Vn t u).map f=Vn (f∘t) (f∘u):=by
 ext i j
 fin_cases i<;>fin_cases j<;>simp[Vn,Vm]
lemma Vp :
  (Vn (![0,1,2,3]:Fin 4→ ℚ) ![0,0,1,1]).det≠0:=by
 let A:=Vn (![0,1,2,3]:Fin 4→ ℚ) ![0,0,1,1]
 let B:Matrix (Fin 4) (Fin 4) ℚ:= !![2,-1,0,0;3,-2,0,0;-2,1,0,-1;-3,2,-1,0]
 have he:A*B=1:=by
  ext i j
  fin_cases i<;>fin_cases j <;>
   norm_num[A,B,Vn,Vm,Matrix.mul_apply,Ga,Matrix.one_apply,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
 have hh:A.det*B.det=1:=by rw[←Matrix.det_mul,he,Matrix.det_one]
 intro hz
 change A.det=0 at hz
 rw[hz,zero_mul] at hh
 exact zero_ne_one hh
def Vq {n:ℕ} (p q:Fin 4↪Fin n):MvPolynomial (Fin n) ℚ :=
 (Vn (ju∘p) (ju∘q)).det
lemma Vr {n:ℕ} (p q:Fin 4↪Fin n) (f:CU n) :
  jr f (Vq p q)=(Vn (f∘p) (f∘q)).det:=by
 rw[Vq,RingHom.map_det]
 change ((Vn _ _).map (jr f)).det=_
 rw[Vo]
 simp[Ew]
lemma Vs {n:ℕ} (p q:Fin 4↪Fin n)
  (dis: ∀i j,p i≠q j):Vq p q≠0:=by
 let f (v:Fin n):ℚ :=
  if h: ∃i,p i=v then (![0,1,2,3]:Fin 4→ ℚ) (Classical.choose h)
  else if v=q 0∨v=q 1 then 0 else 1
 have hp:f∘p= ![0,1,2,3]:=by
  funext i
  have h: ∃j,p j=p i:=⟨i,rfl⟩
  simp only[Ev,f,dif_pos h,p.injective (Gu h)]
 have hq:f∘q= ![0,0,1,1]:=by
  funext j
  have h: ¬∃i,p i=q j:=fun⟨i,ei⟩↦dis i j ei
  simp only[Ev,f,dif_neg h,q.injective.eq_iff]
  fin_cases j<;>decide
 intro e
 have he:=Vr p q f
 rw[e,map_zero,hp,hq] at he
 exact Vp he.symm
def Vt {n:ℕ} (t:CU n):Prop :=
 ∀p q:Fin 4↪Fin n,(∀i j,p i≠q j) →
  (Vn (t∘p) (t∘q)).det≠0
lemma Vu (t u f g:Fin 4→ ℚ)
  (hf₀:f 0=0) (hf₁:f 1=0) (hg₀:g 0=0) (hg₁:g 1=0)
  (j:Fin 4) :
  (Vn t u).mulVec ![f 2,f 3,g 2,g 3] j =
   Ab.row t j f+u j*Ab.row t j g:=by
 fin_cases j<;>simp[Matrix.mulVec,dotProduct,Ga,Vn,Vm,
  Ab.row,Ab.Zv,Ab.CW,hf₀,hf₁,hg₀,hg₁]<;>ring
def Vv (t f:Fin 4→ ℚ) (j:Fin 4):ℚ :=
 f 0+(t j-t 0)*((f 1-f 0) / (t 1-t 0))
lemma Vw (t f:Fin 4→ ℚ) (j:Fin 4) :
  Ab.row t j (Vv t f)=0:=by
 simp only[Ab.row,Ab.Zv,LinearMap.coe_mk,AddHom.coe_mk,Vv]
 ring
lemma Vx {t u f g:Fin 4→ ℚ} (ht:Et t)
  (det:(Vn t u).det≠0)
  (old: ∀j,Ab.row t j f+u j*Ab.row t j g=0) :
  f=Vv t f∧g=Vv t g:=by
 let fr:=f-Vv t f
 let gr:=g-Vv t g
 have h₀ (x:Fin 4→ ℚ):(x-Vv t x) 0=0:=by simp[Vv]
 have h₁ (x:Fin 4→ ℚ):(x-Vv t x) 1=0:=by
  have hn:=sub_ne_zero.mpr (ht.ne (by decide:(1:Fin 4)≠0))
  change x 1-(x 0+(t 1-t 0)*((x 1-x 0) / (t 1-t 0)))=0
  rw[mul_comm,div_mul_cancel₀ _ hn]
  ring
 have he:(Vn t u).mulVec ![fr 2,fr 3,gr 2,gr 3] =
   (Vn t u).mulVec 0:=by
  funext j
  rw[Matrix.mulVec_zero,Vu _ _ _ _ (h₀ f) (h₁ f) (h₀ g) (h₁ g)]
  simp only[fr,gr,map_sub,Vw,sub_zero]
  exact old j
 have hz:=Matrix.mulVec_injective_of_isUnit
  ((Vn t u).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det)) he
 have ef:fr=0:=by
  funext j
  fin_cases j
  ·exact h₀ f
  ·exact h₁ f
  ·exact congrFun hz (0:Fin 4)
  ·exact congrFun hz (1:Fin 4)
 have eg:gr=0:=by
  funext j
  fin_cases j
  ·exact h₀ g
  ·exact h₁ g
  ·exact congrFun hz (2:Fin 4)
  ·exact congrFun hz (3:Fin 4)
 exact⟨sub_eq_zero.mp ef,sub_eq_zero.mp eg⟩
abbrev Vy (n:ℕ):=CU n×CU n
abbrev Vz (n:ℕ):=Vy n×Vy n
def VA {n:ℕ} [Ze n] (i j:Fin n):Vy n →ₗ[ℚ] ℚ :=
 (jf i).comp (LinearMap.fst ℚ _ _) +
  Ad j•(jf i).comp (LinearMap.snd ℚ _ _)
lemma VB {n:ℕ} [Ze n] (i j:Fin n) (z:Vy n) :
  VA i j z=z.1 i+Ad j*z.2 i:=rfl
def VC {n:ℕ} [Ze n] (i j:Fin n):Vz n →ₗ[ℚ] ℚ :=
 (VA i j).comp (LinearMap.fst ℚ _ _)-(VA j i).comp (LinearMap.snd ℚ _ _)
def VD {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Vz n →ₗ[ℚ] (G.Dart→ ℚ) :=
 jg (fun d↦VC d.fst d.snd)
abbrev VE {n:ℕ} [Ze n] (G:CL (Fin n)) :=
 (VD G).ker
lemma VF {n:ℕ} [Ze n] {G:CL (Fin n)}
  (p:Vz n):p∈VE G ↔
   ∀i j,G.Adj i j→ VA i j p.1=VA j i p.2:=by
 rw[Fx]
 constructor
 ·intro h i j e
  exact sub_eq_zero.mp (congrFun h (⟨(i,j),e⟩:G.Dart))
 ·intro h
  funext d
  exact sub_eq_zero.mpr (h d.fst d.snd d.adj)
lemma VG {n:ℕ} [Ze n] {G:CL (Fin n)} {p:Vz n}
  (h:p∈VE G):(p.2,p.1)∈VE G :=
 (VF _).mpr (fun i j e↦((VF _).mp h j i e.symm).symm)
def VH {n:ℕ} [Ze n] (Ec:ℚ) (i j:Fin n) :
  Vy n →ₗ[ℚ] ℚ:=VA i j-Ec•VA j i
def VI {n:ℕ} [Ze n] (Ec:ℚ) (G:CL (Fin n)) :
  Submodule ℚ (Vy n) :=
 (jg (fun d:G.Dart↦VH Ec d.fst d.snd)).ker
lemma VJ {n:ℕ} [Ze n] {G:CL (Fin n)}
  (Ec:ℚ) (z:Vy n):z∈VI Ec G ↔
   ∀i j,G.Adj i j→ VA i j z=Ec*VA j i z:=by
 unfold VI
 rw[Fx]
 constructor
 ·intro h i j e
  exact sub_eq_zero.mp (congrFun h (⟨(i,j),e⟩:G.Dart))
 ·intro h
  funext d
  exact sub_eq_zero.mpr (h d.fst d.snd d.adj)
lemma VK {n:ℕ} {G:CL (Fin n)} (e:G.edgeSet) :
  ∃d:G.Dart,d.edge=e.val:=by
 obtain⟨e,he⟩:=e
 revert he
 induction e using Sym2.inductionOn with
 | _ a b =>
   intro he
   exact⟨⟨(a,b),he⟩,rfl⟩
def edgeRep {n:ℕ} {G:CL (Fin n)} (e:G.edgeSet):G.Dart :=
 Classical.choose (VK e)
lemma VL {n:ℕ} [Ze n] {G:CL (Fin n)}
  {Ec:ℚ} (hs:Ec*Ec=1) (z:Vy n)
  (h: ∀e:G.edgeSet,VH Ec (edgeRep e).fst (edgeRep e).snd z=0) :
  z∈VI Ec G:=by
 apply (VJ _ _).mpr
 intro i j e
 let E:G.edgeSet:=⟨s(i,j),e⟩
 have he:s((edgeRep E).fst,(edgeRep E).snd)=s(i,j):=Gu (VK E)
 have hh:=h E
 change VA (edgeRep E).fst (edgeRep E).snd z -
  Ec*VA (edgeRep E).snd (edgeRep E).fst z=0 at hh
 rcases Gc.mp he with⟨h₁,h₂⟩|⟨h₁,h₂⟩
 ·rw[h₁,h₂] at hh
  exact sub_eq_zero.mp hh
 ·rw[h₁,h₂] at hh
  rw[sub_eq_zero.mp hh,←mul_assoc,hs,one_mul]
lemma VM {n:ℕ} [Ze n] {Ec:ℚ} (hs:Ec*Ec=1)
  (G:CL (Fin n)):2*n≤ G.edgeSet.ncard+Ak ℚ (VI Ec G):=by
 letI:Fintype G.edgeSet:=FQ G.edgeSet
 let L:=jg (fun e:G.edgeSet↦VH Ec (edgeRep e).fst (edgeRep e).snd)
 have hd:L.ker≤ VI Ec G:=by
  intro z hz
  exact VL hs z (fun e↦congrFun (Fx.mp hz) e)
 have hdim:=L.finrank_range_add_finrank_ker
 have hr:Ak ℚ L.range≤ Ak ℚ (G.edgeSet→ ℚ):=Cy L.range
 have hk:=Cz hd
 have he:FM G.edgeSet=G.edgeSet.ncard:=by
  rw[FI,FL]
 rw[Fc,he] at hr
 norm_num[Vy,CU,Fe,Fc] at hdim
 omega
lemma VN {n:ℕ} [Ze n] {G H:CL (Fin n)}
  {Ec:ℚ} (hs:Ec*Ec=1) (W:Ae G H) :
  VI Ec H=VI Ec G ⊓
   (VH Ec (W.CP.Zi 0) (W.CP.Zj 1)).ker:=by
 ext z
 rw[CE,Fx]
 simp only[VJ,W.Wu,W.DA]
 constructor
 ·intro h
  exact⟨fun i j e↦h i j (W.DH e),sub_eq_zero.mpr
   (h _ _ ((W.change _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))))⟩
 ·rintro⟨h,e⟩ i j he
  change VA _ _ z-Ec*VA _ _ z=0 at e
  have en:=sub_eq_zero.mp e
  rcases (W.change i j).mp he with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact h _ _ he
  ·exact en
  ·rw[en,←mul_assoc,hs,one_mul]
lemma VO {n:ℕ} [Ze n] {G H:CL (Fin n)}
  {Ec:ℚ} (hs:Ec*Ec=1) (W:Ae G H) :
  Ak ℚ (VI Ec H)≤ Ak ℚ (VI Ec G) ∧
   Ak ℚ (VI Ec G)≤ Ak ℚ (VI Ec H)+1:=by
 let D:=VI Ec G
 let E:=VI Ec H
 let L:=(VH Ec (W.CP.Zi 0) (W.CP.Zj 1)).domRestrict D
 have hle:E≤ D:=by
  change VI Ec H≤ VI Ec G
  rw[VN hs W]
  exact inf_le_left
 have eq:L.ker=E.comap D.subtype:=by
  ext z
  change z∈L.ker↔z.val∈VI Ec H
  rw[VN hs W,CE]
  exact⟨fun h↦⟨z.property,h⟩,fun h↦h.2⟩
 have hk:=(Ct hle).finrank_eq
 have h:=L.finrank_range_add_finrank_ker
 have hr:=Cy L.range
 rw[eq,hk] at h
 rw[Ff] at hr
 change Ak ℚ E≤ Ak ℚ D∧Ak ℚ D≤ Ak ℚ E+1
 exact⟨Cz hle,by omega⟩
lemma VP {n:ℕ} [Ze n] (w:Vz n)
  {a b c v:Fin n}
  (e₁:VA a v w.1=VA v a w.2)
  (e₂:VA b v w.1=VA v b w.2)
  (e₃:VA c v w.1=VA v c w.2) :
  XF a b c w.1.1+Ad v*XF a b c w.1.2=0:=by
 simp only[VB] at e₁ e₂ e₃
 simp only[XF]
 linear_combination (Ad b-Ad c)*e₁+(Ad c-Ad a)*e₂+(Ad a-Ad b)*e₃
lemma VQ {n:ℕ} [Ze n] {G:CL (Fin n)}
  (P:Za n) (w:VE G) (j:Fin 4)
  (h: ∀i,i≠j→ G.Adj (P.Zi i) (P.Zj j)) :
  Zm P.Zi j w.val.1.1+Ad (P.Zj j)*Zm P.Zi j w.val.1.2=0:=by
 have v (k:Fin 3):=(VF _).mp w.property _ _
  (h (Ab.CW j k) (((Ab.Zt j).2 _).mp ⟨k,rfl⟩))
 exact VP w.val
  (a:=P.Zi (Ab.CW j 0)) (b:=P.Zi (Ab.CW j 1))
  (c:=P.Zi (Ab.CW j 2)) (v:=P.Zj j) (v 0) (v 1) (v 2)
lemma VR {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (P:Za n)
  (dis: ∀i j,P.Zi i≠P.Zj j) (CY:P.Ag G) (w:VE G) :
  XE P.Zi w.val.1.1∧XE P.Zi w.val.1.2:=by
 obtain⟨h₀,h₁⟩:=Vx
  (t:=Ad∘P.Zi) (u:=Ad∘P.Zj)
  (f:=w.val.1.1∘P.Zi) (g:=w.val.1.2∘P.Zi)
  ((Xb n).comp P.Zi.injective) (gen P.Zi P.Zj dis)
  (fun j↦VQ P w j (fun i hi↦CY i j hi))
 let t:=Ad∘P.Zi
 have isaff (f:CU n) (he:f∘P.Zi=Vv t (f∘P.Zi)) :
   XE P.Zi f:=by
  let b:=(f (P.Zi 1)-f (P.Zi 0)) / (t 1-t 0)
  refine⟨f (P.Zi 0)-t 0*b,b,fun j↦ ?_⟩
  change f (P.Zi j)=_
  rw[show f (P.Zi j)=Vv t (f∘P.Zi) j from congrFun he j]
  dsimp[Vv,t,b]
  ring
 exact⟨isaff _ h₀,isaff _ h₁⟩
lemma VS {n Zg:ℕ} {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀j:Fin Zg,Ae (Zh j.castSucc) (Zh j.succ)) (i:Fin (Zg+1)) :
  ∀P∈Vi W i,∀a b,P.Zi a≠P.Zj b:=by
 induction i using Fin.induction with
 | zero => simp[Vi]
 | succ j ih =>
   simp only[Vi,FY,EG]
   intro P h a b
   rcases h with rfl|rfl|h
   ·exact (W j).Wv a b
   ·exact ((W j).Wv b a).symm
   ·exact ih P h a b
lemma VT {n:ℕ} [Ze n] (S:List (Za n))
  (f:CU n) (h: ∀P∈S,XE P.Zi f) :
  f∈(We S).dualCoannihilator:=by
 induction S with
 | nil => simp[We,Submodule.dualCoannihilator_bot]
 | cons P DB ih =>
   rw[We,Cv,CE]
   exact⟨(XZ _ _).mpr (h P EI),
    ih (fun Q hQ↦h Q (EH _ hQ))⟩
lemma VU {n Zg:ℕ} [Ze n]
  (gen:Vt (Ad (n:=n))) {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀j:Fin Zg,Ae (Zh j.castSucc) (Zh j.succ)) (i:Fin (Zg+1))
  (w:VE (Zh i)) :
  w.val.1.1∈(We (Vi W i)).dualCoannihilator ∧
   w.val.1.2∈(We (Vi W i)).dualCoannihilator:=by
 constructor<;>apply VT<;>intro P hp
 ·exact (VR gen P (VS W i P hp)
   (Vj W i P hp) w).1
 ·exact (VR gen P (VS W i P hp)
   (Vj W i P hp) w).2
def VV {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  CU n →ₗ[ℚ] (Fin 4→ ℚ):=jg (Zm p)
lemma VW {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  (VV p).ker=(CZ p).dualCoannihilator:=by
 ext f
 rw[Fx]
 change VV p f=0↔f∈((CZ p).dualCoannihilator:Set (CU n))
 simp only[CZ,Cs,Set.mem_setOf_eq,Set.forall_mem_range]
 exact⟨fun h j↦congrFun h j,fun h↦funext h⟩
lemma VX {n:ℕ} [Ze n] (D:qn n) (p:Fin 4↪Fin n) :
  Ak ℚ ((VV p).domRestrict D.dualCoannihilator).range =
   Ah D (CZ p):=by
 let C:=D.dualCoannihilator
 let E:=(D⊔CZ p:qn n).dualCoannihilator
 let L:=(VV p).domRestrict C
 have he:E≤ C:=Submodule.dualCoannihilator_anti le_sup_left
 have hk:L.ker=E.comap C.subtype:=by
  rw[LinearMap.ker_domRestrict,VW]
  ext z
  change z.val∈(CZ p).dualCoannihilator↔z.val∈(D⊔CZ p:qn n).dualCoannihilator
  rw[Cv,CE]
  exact⟨fun h↦⟨z.property,h⟩,fun h↦h.2⟩
 have hd:=L.finrank_range_add_finrank_ker
 rw[hk,(Ct he).finrank_eq] at hd
 have hC:Ak ℚ C+Ak ℚ D=n:=WB D
 have hE:Ak ℚ E+Ak ℚ (D⊔CZ p:qn n)=n :=
  WB _
 rw[WG D (CZ p)] at hE
 change Ak ℚ L.range=_
 omega
lemma VY {n:ℕ} [Ze n]
  (p:Fin 4↪Fin n) (f:CU n) (port:Fin 4) (hn:VV p f≠0) :
  ∃i j:Fin 4,i≠j∧i≠port∧j≠port∧Zm p i f≠0∧Zm p j f≠0:=by
 obtain⟨i,j,k,hij,hik,hjk,hi,hj,hk,_⟩:=Vc port
 have nz {a b:Fin 4} (h:a≠b) (ha:Zm p a f=0) (hb:Zm p b f=0):False:=by
  apply hn
  have hh:=Ab.Zy ((Xb n).comp p.injective) h
   ((XS p a f).symm.trans ha) ((XS p b f).symm.trans hb)
  exact funext (fun j↦(XS p j f).trans (hh j))
 by_cases ha:Zm p i f=0
 ·exact⟨j,k,hjk,hj,hk,nz hij ha,nz hik ha⟩
 ·by_cases hb:Zm p j f=0
  ·exact⟨i,k,hik,hi,hk,ha,nz hjk hb⟩
  ·exact⟨i,j,hij,hi,hj,ha,hb⟩
lemma VZ {n:ℕ} [Ze n] (D:qn n)
  (P:Za n) (port:Fin 4) (Dl:Ah D P.CN≤1)
  {f g:CU n} (hf:f∈D.dualCoannihilator) (hg:g∈D.dualCoannihilator)
  (old: ∀j,j≠port→ Zm P.Zi j f+Ad (P.Zj j)*Zm P.Zi j g=0) :
  XE P.Zi f∧XE P.Zi g:=by
 let L:=(VV P.Zi).domRestrict D.dualCoannihilator
 have hd:Ak ℚ L.range≤1:=by rw[VX];exact Dl
 have hfm:VV P.Zi f∈L.range:=⟨⟨f,hf⟩,rfl⟩
 have hgm:VV P.Zi g∈L.range:=⟨⟨g,hg⟩,rfl⟩
 have gz:VV P.Zi g=0:=by
  by_contra ng
  have hl:Ak ℚ L.range=1:=by
   by_contra hn
   have z:Ak ℚ L.range=0:=by omega
   rw[Cx.mp z,CB] at hgm
   exact ng hgm
  have hr:=eq_span_singleton_of_mem_of_finrank_eq_one hl hgm ng
  rw[hr] at hfm
  obtain⟨a,ha⟩:=CF.mp hfm
  obtain⟨i,j,hij,hi,hj,ni,nj⟩:=VY P.Zi g port ng
  have root (k:Fin 4) (hk:k≠port) (ne:Zm P.Zi k g≠0):a+Ad (P.Zj k)=0:=by
   have he:=congrFun ha k
   change a*Zm P.Zi k g=Zm P.Zi k f at he
   have hh:(a+Ad (P.Zj k))*Zm P.Zi k g=0:=by
    linear_combination old k hk+he
   exact (mul_eq_zero.mp hh).resolve_right ne
  apply (Xb n).ne (P.Zj.injective.ne hij)
  have ei:=root i hi ni
  have ej:=root j hj nj
  linarith
 have fz:VV P.Zi f=0:=by
  by_contra nf
  obtain⟨i,_,_,hi,_,ne,_⟩:=VY P.Zi f port nf
  have he:=congrFun gz i
  change Zm P.Zi i g=0 at he
  exact ne (by simpa[he] using old i hi)
 refine⟨(XZ _ _).mp ?_,(XZ _ _).mp ?_⟩
 ·rw[←VW,Fx];exact fz
 ·rw[←VW,Fx];exact gz
lemma Ua {n:ℕ} [Ze n] {G:CL (Fin n)}
  (D:qn n) (P:Za n) {tail head:Fin 4} (hne:tail≠head)
  (old: ∀i j,i≠j→(i≠tail∨j≠head)→ G.Adj (P.Zi i) (P.Zj j))
  (z:VI (-1) G) (hz₀:z.val.1∈D.dualCoannihilator) (hz₁:z.val.2∈D.dualCoannihilator)
  (Dl:Ah D P.CN≤1) :
  VH (-1) (P.Zi tail) (P.Zj head) z.val=0:=by
 let w:VE G:=⟨(z.val,-z.val),(VF _).mpr (fun i j e↦by
  simpa only[map_neg,neg_one_mul] using (VJ _ _).mp z.property i j e)⟩
 have hw (j:Fin 4) (hn:j≠head):=VQ P w j (fun i hi↦old i j hi (Or.inr hn))
 obtain⟨⟨a,b,e₁⟩,⟨c,d,e₂⟩⟩:=VZ D P head Dl hz₀ hz₁ hw
 obtain⟨i,j,hij,hi₁,hi₂,hj₁,hj₂⟩:=Ab.Zu tail head hne
 have old_result (k:Fin 4) (ht:k≠tail) (hh:k≠head) :
   (a+Ad (P.Zi k)*b)+Ad (P.Zj head)*(c+Ad (P.Zi k)*d) =
    -(z.val.1 (P.Zj head)+Ad (P.Zi k)*z.val.2 (P.Zj head)):=by
  have e:=(VJ _ _).mp z.property _ _ (old k head hh (Or.inl ht))
  rw[VB,VB,e₁,e₂,neg_one_mul] at e
  exact e
 have ei:=old_result i hi₁ hi₂
 have ej:=old_result j hj₁ hj₂
 have hprod:(Ad (P.Zi i)-Ad (P.Zi j)) *
   (b+Ad (P.Zj head)*d+z.val.2 (P.Zj head))=0 :=
  by linear_combination ei-ej
 have hrow:=(mul_eq_zero.mp hprod).resolve_left
  (sub_ne_zero.mpr ((Xb n).ne (P.Zi.injective.ne hij)))
 change VA (P.Zi tail) (P.Zj head) z.val -
  (-1)*VA (P.Zj head) (P.Zi tail) z.val=0
 rw[VB,VB,e₁,e₂]
 linear_combination ei+(Ad (P.Zi tail)-Ad (P.Zi i))*hrow
lemma Ub {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (D:qn n)
  (aff: ∀z:VI (-1) G,z.val.1∈D.dualCoannihilator∧z.val.2∈D.dualCoannihilator)
  (Dl:Ah D W.CP.CN≤1∨Ah D W.CP.CO.CN≤1) :
  VI (-1) H=VI (-1) G:=by
 rw[VN (by norm_num:(-1:ℚ)* -1=1) W,inf_eq_left]
 intro z hz
 obtain⟨hf,hg⟩:=aff ⟨z,hz⟩
 apply Fx.mpr
 rcases Dl with h|h
 ·exact Ua D W.CP (by decide:(0:Fin 4)≠1)
   (fun _ _ a b↦W.Wy a b) ⟨z,hz⟩ hf hg h
 ·have e:=Ua D W.CP.CO (by decide:(1:Fin 4)≠0)
   (fun _ _ a b↦(W.Wy a.symm (b.elim Or.inr Or.inl)).symm) ⟨z,hz⟩ hf hg h
  change VA (W.CP.Zj 1) (W.CP.Zi 0) z -
   (-1)*VA (W.CP.Zi 0) (W.CP.Zj 1) z=0 at e
  change VA (W.CP.Zi 0) (W.CP.Zj 1) z -
   (-1)*VA (W.CP.Zj 1) (W.CP.Zi 0) z=0
  linear_combination e
lemma Uc {n:ℕ} [Ze n] (hn:5≤ n)
  (z:VI (-1) (⊤ :CL (Fin n))) :
  ∃b:ℚ,∀i,z.val.1 i= -b*Ad i∧z.val.2 i=b:=by
 let v:Fin 5↪Fin n:=Fin.castLEEmb hn
 let a:=v 0
 let b:=v 1
 have hab:a≠b:=v.injective.ne (by decide)
 let t:=Ad (n:=n)
 let f:=z.val.1
 let g:=z.val.2
 let q:=(f b-f a) / (t b-t a)
 let s:=(g b-g a) / (t b-t a)
 let p:=f a-q*t a
 let r:=g a-s*t a
 have anchor_a:f a=p+q*t a∧g a=r+s*t a:=by dsimp[p,r];constructor<;>ring
 have anchor_b:f b=p+q*t b∧g b=r+s*t b:=by
  have ne:=sub_ne_zero.mpr ((Xb n).ne hab.symm)
  have hq:q*(t b-t a)=f b-f a:=div_mul_cancel₀ _ ne
  have hs:s*(t b-t a)=g b-g a:=div_mul_cancel₀ _ ne
  dsimp only[p,r]
  exact⟨by linear_combination -hq,by linear_combination -hs⟩
 have Dk (i j:Fin n) (h:i≠j) :
   f i+t j*g i+f j+t i*g j=0:=by
  have e:=(VJ _ _).mp z.property i j h
  simp only[VB,neg_one_mul] at e
  dsimp only[f,g,t]
  linear_combination e
 have Db (i:Fin n) (hia:i≠a) (hib:i≠b) :
   f i= -p-r*t i∧g i= -q-s*t i:=by
  have ea:=Dk i a hia
  have eb:=Dk i b hib
  rw[anchor_a.1,anchor_a.2] at ea
  rw[anchor_b.1,anchor_b.2] at eb
  have ep:(t a-t b)*(g i+q+s*t i)=0:=by linear_combination ea-eb
  have hg:=(mul_eq_zero.mp ep).resolve_left (sub_ne_zero.mpr ((Xb n).ne hab))
  have gg:g i= -q-s*t i:=by linear_combination hg
  rw[gg] at ea
  exact⟨by linear_combination ea,gg⟩
 have each (i j:Fin 5) (hi₀:i≠0) (hi₁:i≠1) (hj₀:j≠0) (hj₁:j≠1) (hij:i≠j) :
   2*p+(q+r)*(t (v i)+t (v j))+2*s*t (v i)*t (v j)=0:=by
  have ei:=Db (v i) (v.injective.ne hi₀) (v.injective.ne hi₁)
  have ej:=Db (v j) (v.injective.ne hj₀) (v.injective.ne hj₁)
  have he:=Dk (v i) (v j) (v.injective.ne hij)
  rw[ei.1,ei.2,ej.1,ej.2] at he
  linear_combination -he
 have e₂₃:=each 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
 have e₂₄:=each 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
 have e₃₄:=each 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
 have hne (i j:Fin 5) (e:i≠j):t (v i)-t (v j)≠0 :=
  sub_ne_zero.mpr ((Xb n).ne (v.injective.ne e))
 have e₂:q+r+2*s*t (v 2)=0:=by
  have h:(t (v 3)-t (v 4))*(q+r+2*s*t (v 2))=0 :=
   by linear_combination e₂₃-e₂₄
  exact (mul_eq_zero.mp h).resolve_left (hne 3 4 (by decide))
 have e₃:q+r+2*s*t (v 3)=0:=by
  have h:(t (v 2)-t (v 4))*(q+r+2*s*t (v 3))=0 :=
   by linear_combination e₂₃-e₃₄
  exact (mul_eq_zero.mp h).resolve_left (hne 2 4 (by decide))
 have sp:(2*s)*(t (v 2)-t (v 3))=0:=by linear_combination e₂-e₃
 have sz:s=0:=by
  have e:=(mul_eq_zero.mp sp).resolve_right (hne 2 3 (by decide))
  linarith
 have rq:r= -q:=by rw[sz] at e₂;linarith
 have pz:p=0:=by rw[sz,rq] at e₂₃;linarith
 refine⟨-q,fun i↦ ?_⟩
 change f i= -(-q)*t i∧g i= -q
 by_cases hai:i=a
 ·subst i
  simpa[pz,rq,sz] using anchor_a
 ·by_cases hbi:i=b
  ·subst i
   simpa[pz,rq,sz] using anchor_b
  ·obtain⟨e,e'⟩:=Db i hai hbi
   rw[pz,rq] at e
   rw[sz] at e'
   exact⟨by linear_combination e,by linear_combination e'⟩
lemma Ud {n:ℕ} [Ze n] (hn:5≤ n) :
  Ak ℚ (VI (-1) (⊤ :CL (Fin n)))≤1:=by
 let a:Fin n:=⟨0,by omega⟩
 let L:=((jf a).comp (LinearMap.snd ℚ (CU n) (CU n))).domRestrict
  (VI (-1) (⊤ :CL (Fin n)))
 have hi:Et L:=by
  intro p q h
  obtain⟨a₁,ha⟩:=Uc hn p
  obtain⟨a₂,hb⟩:=Uc hn q
  change p.val.2 a=q.val.2 a at h
  have eq:=(ha a).2.symm.trans (h.trans (hb a).2)
  apply jA
  apply jj<;>funext i
  ·rw[(ha i).1,(hb i).1,eq]
  ·rw[(ha i).2,(hb i).2,eq]
 simpa only[Ff] using Fu hi
lemma Ue {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G) :
  score H (W.CP::W.CP.CO::S)≤ score G S:=by
 obtain⟨eq,Dg,inc⟩:=WQ W S CY
 omega
def Uf {n:ℕ} [Ze n] (G:CL (Fin n))
  (D:qn n):ℤ :=
 (n:ℤ)+6-Ak ℚ D-4*Ak ℚ (VI (-1) G)
def Ug {n:ℕ} [Ze n] (G:CL (Fin n))
  (S:List (Za n)):ℤ:=3*Uf G (We S)+score G S
lemma Uh {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We S).dualCoannihilator ∧
   z.val.2∈(We S).dualCoannihilator) :
  Ug H (W.CP::W.CP.CO::S)≤ Ug G S:=by
 let D:=We S
 let P:=W.CP
 let Q:=P.CO
 have eqr:We (P::Q::S)=D⊔(P.CN⊔Q.CN):=by
  change P.CN⊔(Q.CN⊔D)=_
  ac_rfl
 by_cases Dl:Ah D P.CN≤1∨Ah D Q.CN≤1
 ·have eq:=Ub W D aff Dl
  have hd:score H (P::Q::S)≤ score G S:=Ue W S CY
  change 3*Uf H (We (P::Q::S))+score H (P::Q::S) ≤
   3*Uf G D+score G S
  unfold Uf
  rw[eqr,WG,eq]
  omega
 ·have step:=(VO (by norm_num:(-1:ℚ)* -1=1) W).2
  obtain⟨eq,Dg,_⟩:=WQ W S CY
  let h:=Ah D (P.CN⊔Q.CN)
  let r:=((Aj S P).erase 1).card+((Aj S Q).erase 0).card
  let p:=Ah D P.CN
  let q:=Ah D Q.CN
  change score G S-score H (P::Q::S)=2*(r:ℤ)-3*(h:ℤ) at eq
  change 3*p+(if p=1 then 1 else 0)+3*q+(if q=1 then 1 else 0)≤2*r at Dg
  change ¬(p≤1∨q≤1) at Dl
  change 3*Uf H (We (P::Q::S))+score H (P::Q::S) ≤
   3*Uf G D+score G S
  unfold Uf
  rw[eqr,WG]
  change 3*((n:ℤ)+6-(Ak ℚ D+(h:ℤ)) -
   4*Ak ℚ (VI (-1) H))+score H (P::Q::S)≤_
  omega
end LI
namespace LI
open scoped BigOperators Matrix
def Ui {n:ℕ} [Ze n] (G:CL (Fin n)) (r:Row n):Prop :=
 ∀z:VI (-1) G,r z.val.1=0∧r z.val.2=0
lemma Uj {n:ℕ} [Ze n] {G:CL (Fin n)}
  {D:qn n} (aff: ∀z:VI (-1) G,
   z.val.1∈D.dualCoannihilator∧z.val.2∈D.dualCoannihilator)
  {r:Row n} (hr:r∈D):Ui G r:=fun z ↦
 ⟨(CD _).mp (aff z).1 r hr,
  (CD _).mp (aff z).2 r hr⟩
lemma Uk {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (h:G≤ H) {r:Row n} (hr:Ui G r):Ui H r:=by
 intro z
 exact hr ⟨z.val,(VJ _ _).mpr (fun i j e↦(VJ _ _).mp z.property i j (h e))⟩
lemma Ul {n:ℕ} [Ze n] {G:CL (Fin n)}
  (z:VI (-1) G):(z.val,-z.val)∈VE G :=
 (VF _).mpr fun i j e↦by
  simpa only[map_neg,neg_one_mul] using (VJ _ _).mp z.property i j e
lemma Um {n:ℕ} [Ze n] {G:CL (Fin n)}
  {a b c u v:Fin n} (uv:u≠v)
  (au:G.Adj a u) (bu:G.Adj b u) (cu:G.Adj c u)
  (av:G.Adj a v) (bv:G.Adj b v) (cv:G.Adj c v) :
  Ui G (XG a b c):=by
 intro z
 let w:VE G:=⟨(z.val,-z.val),Ul z⟩
 have eq {i j:Fin n} (e:G.Adj i j):=(VF _).mp w.property i j e
 have hu:=VP w.val (eq au) (eq bu) (eq cu)
 have hv:=VP w.val (eq av) (eq bv) (eq cv)
 change XF a b c z.val.1+Ad u*XF a b c z.val.2=0 at hu
 change XF a b c z.val.1+Ad v*XF a b c z.val.2=0 at hv
 have prod:(Ad u-Ad v)*XF a b c z.val.2=0 :=
  by linear_combination hu-hv
 have zero:=(mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ((Xb n).ne uv))
 change XF a b c z.val.1=0∧XF a b c z.val.2=0
 exact⟨by simpa[zero] using hu,zero⟩
lemma Un {n:ℕ} [Ze n] {G:CL (Fin n)}
  (P:Za n) {tail head j:Fin 4} (hne:tail≠head)
  (old: ∀i j,i≠j→(i≠tail∨j≠head)→ G.Adj (P.Zi i) (P.Zj j))
  (z:VI (-1) G) (hf:Zm P.Zi j z.val.1=0)
  (hg:Zm P.Zi j z.val.2=0) :
  VH (-1) (P.Zi tail) (P.Zj head) z.val=0:=by
 let D:=qb (Zm P.Zi j)
 have hd:D≤ P.CN:=XR P.Zi j
 have hr:Ak ℚ D=1:=finrank_span_singleton (XV P.Zi j)
 have Dl:Ah D P.CN≤1:=by
  rw[Ah,sup_eq_right.mpr hd,hr,Za.CN,XY]
 have mem (f:CU n) (h:Zm P.Zi j f=0):f∈D.dualCoannihilator:=by
  change f∈((jw ℚ {Zm P.Zi j}).dualCoannihilator:Set (CU n))
  simpa[Cs] using h
 exact Ua D P hne old z (mem _ hf) (mem _ hg) Dl
lemma Uo {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H)
  (h:Ak ℚ (VI (-1) H)< Ak ℚ (VI (-1) G)) :
  ∃z:VI (-1) G,VH (-1) (W.CP.Zi 0) (W.CP.Zj 1) z.val≠0:=by
 by_contra no
 push Not at no
 have he:VI (-1) H=VI (-1) G:=by
  rw[VN (by norm_num:(-1:ℚ)* -1=1) W,inf_eq_left]
  exact fun z hz↦Fx.mpr (no ⟨z,hz⟩)
 rw[he] at h
 exact (lt_irrefl _ h)
lemma Up {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G) :
  Ug G S-Ug H (W.CP::W.CP.CO::S) =
   2*((((Aj S W.CP).erase 1).card+((Aj S W.CP.CO).erase 0).card:ℕ):ℤ) -
    12*((Ak ℚ (VI (-1) G):ℤ) -
     Ak ℚ (VI (-1) H)):=by
 let D:=We S
 let P:=W.CP
 let Q:=P.CO
 have hg:We (P::Q::S)=D⊔(P.CN⊔Q.CN):=by
  change P.CN⊔(Q.CN⊔D)=D⊔(P.CN⊔Q.CN)
  ac_rfl
 obtain⟨eq,_,_⟩:=WQ W S CY
 change score G S-score H (P::Q::S) =
  2*((((Aj S P).erase 1).card+((Aj S Q).erase 0).card:ℕ):ℤ) -
   3*(Ah D (P.CN⊔Q.CN):ℤ) at eq
 change (3*Uf G D+score G S) -
  (3*Uf H (We (P::Q::S))+score H (P::Q::S)) =
   2*((((Aj S P).erase 1).card+((Aj S Q).erase 0).card:ℕ):ℤ) -
    12*((Ak ℚ (VI (-1) G):ℤ) -
     Ak ℚ (VI (-1) H))
 rw[Uf,Uf,hg,WG]
 push_cast
 omega
lemma Uq {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G)
  (he:Ug G S=Ug H (W.CP::W.CP.CO::S))
  (same:Ak ℚ (VI (-1) H)=Ak ℚ (VI (-1) G)) :
  ((Aj S W.CP).erase 1).card=0∧((Aj S W.CP.CO).erase 0).card=0:=by
 have eq:=Up W S CY
 push_cast at eq
 omega
def Ur {n:ℕ} [Ze n] (S:List (Za n))
  (P:Za n):CM (Fin n) :=
 ((Aj S P).erase 1).image P.Zj∪((Aj S P.CO).erase 0).image P.CO.Zj
lemma Us {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G)
  (aff: ∀z:VI (-1) G,
   z.val.1∈(We S).dualCoannihilator∧z.val.2∈(We S).dualCoannihilator)
  (v:Fin n) (r:Row n) (CS:r∈Wh {u|G.Adj u v})
  (old:Ui G r) (new:r∈Wf (W.CP::W.CP.CO::S) v)
  (allowed:Ak ℚ (VI (-1) H)=Ak ℚ (VI (-1) G) →
   v∉Ur S W.CP):r∈Wf S v:=by
 let P:=W.CP
 let Q:=P.CO
 let D:=Wf S v
 have hD:=Wm CY v
 have reduce (R:Za n) (i tail head:Fin 4) (hv:R.Zj i=v)
   (hth:tail≠head) (miss: ¬G.Adj (R.Zi tail) (R.Zj head))
   (Wy: ∀a b,a≠b→(a≠tail∨b≠head)→ G.Adj (R.Zi a) (R.Zj b))
   (noP:Ak ℚ (VI (-1) H)=Ak ℚ (VI (-1) G) →
    i∉(Aj S R).erase head)
   (violator:Ak ℚ (VI (-1) H)< Ak ℚ (VI (-1) G) →
    ∃z:VI (-1) G,VH (-1) (R.Zi tail) (R.Zj head) z.val≠0)
   (hm:r∈qb (Zm R.Zi i)⊔D):r∈D:=by
  obtain⟨a,ha,b,hb,hab⟩:=CH.mp hm
  obtain⟨s,hs⟩:=CF.mp ha
  have eq:s•Zm R.Zi i+b=r:=congrArg (fun x↦x+b) hs |>.trans hab
  by_cases zero:s=0
  ·simpa[zero,←eq] using hb
  have r_eq:Zm R.Zi i=s⁻¹•(r-b):=by
   have eq':s•Zm R.Zi i=r-b:=eq_sub_of_add_eq eq
   rw[←eq',smul_smul,inv_mul_cancel₀ zero,one_smul]
  have hsupp:Zm R.Zi i∈Wh {u|G.Adj u v} :=
   r_eq▸Submodule.smul_mem _ _ (Ge _ CS (hD hb))
  have nothead:i≠head:=by
   rintro rfl
   have hz:=hsupp (XT (R.Zi tail)) (by
    intro u hu
    change G.Adj u v at hu
    have ne:u≠R.Zi tail:=fun e↦miss (by simpa only[e,hv] using hu)
    simp[XT,ne])
   exact (XU _ _ _).mp hz ⟨tail,hth,rfl⟩
  have Eo:=(VO (by norm_num:(-1:ℚ)* -1=1) W).1
  rcases lt_or_eq_of_le Eo with Eb|stable
  ·obtain⟨z,hz⟩:=violator Eb
   have hb':=Uj aff (Wg S v hb) z
   have hr:=old z
   have hf:Zm R.Zi i z.val.1=0:=by rw[r_eq];simp[hr.1,hb'.1]
   have hg:Zm R.Zi i z.val.2=0:=by rw[r_eq];simp[hr.2,hb'.2]
   exact (hz (Un R hth Wy z hf hg)).elim
  ·have hi:i∉Aj S R:=fun hp↦noP stable (Bk.mpr ⟨nothead,hp⟩)
   have member:Zm R.Zi i∈D:=by
    by_contra h
    exact hi (Bl.mpr ⟨BC _,by simpa only[hv] using h⟩)
   exact eq▸Submodule.add_mem D (Submodule.smul_mem D s member) hb
 by_cases hp: ∃i,P.Zj i=v
 ·obtain⟨i,rfl⟩:=hp
  have off:Q.Dn (P.Zj i)= ⊥ :=Q.WN _
   (by rintro⟨j,eq⟩;exact W.Wv j i eq)
  change r∈P.Dn (P.Zj i)⊔(Q.Dn (P.Zj i)⊔_) at new
  rw[P.Wb,off,bot_sup_eq] at new
  exact reduce P i 0 1 rfl (by decide)
   (by simpa only[P,W.Wu,W.DA] using W.missing)
   (fun _ _ a b↦W.Wy a b)
   (fun h m↦allowed h (BA _ (Bn _ m))) (Uo W) new
 ·have off:=P.WN v hp
  by_cases hq: ∃j,Q.Zj j=v
  ·obtain⟨j,rfl⟩:=hq
   change r∈P.Dn (Q.Zj j)⊔(Q.Dn (Q.Zj j)⊔_) at new
   rw[off,bot_sup_eq,Q.Wb] at new
   refine reduce Q j 1 0 rfl (by decide) ?_ ?_ (fun h m↦allowed h (BB _ (Bn _ m))) ?_ new
   ·simpa only[Q,P,Za.CO,W.Wu,W.DA,Fg] using W.missing
   ·exact fun _ _ a b↦(W.Wy a.symm (b.elim Or.inr Or.inl)).symm
   ·intro Eb
    obtain⟨z,hz⟩:=Uo W Eb
    refine⟨z,fun eq↦hz ?_⟩
    change VA (P.Zj 1) (P.Zi 0) z.val-(-1)*VA (P.Zi 0) (P.Zj 1) z.val=0 at eq
    change VA (P.Zi 0) (P.Zj 1) z.val-(-1)*VA (P.Zj 1) (P.Zi 0) z.val=0
    linear_combination eq
  ·change r∈P.Dn v⊔(Q.Dn v⊔_) at new
   rwa [off,Q.WN v hq,bot_sup_eq,bot_sup_eq] at new
end LI
namespace LI
open scoped BigOperators
lemma Ut {n:ℕ} [Ze n] (hn:2≤ n)
  (S:List (Za n)) (dim:Ak ℚ (We S).dualCoannihilator=2)
  {f:CU n} (hf:f∈(We S).dualCoannihilator) :
  ∃a b:ℚ,f=fun v↦a+Ad v*b:=by
 let F:(ℚ×ℚ) →ₗ[ℚ] CU n:={
  toFun:=fun z v↦z.1+Ad v*z.2
  map_add':=fun _ _↦funext fun _↦by simp;ring
  map_smul':=fun _ _↦funext fun _↦by simp;ring }
 let C:=(We S).dualCoannihilator
 let L:=F.codRestrict C (fun z↦WC S z.1 z.2)
 let i:Fin n:=⟨0,by omega⟩
 let j:Fin n:=⟨1,by omega⟩
 have distinct:Ad i≠Ad j:=(Xb n).ne (by
  intro e
  have h:=congrArg Fin.val e
  change 0=1 at h
  omega)
 have inj:Et L:=by
  intro z w he
  have e (v:Fin n):z.1+Ad v*z.2=w.1+Ad v*w.2 :=
   congrFun (congrArg Subtype.val he) v
  have prod:(Ad i-Ad j)*(z.2-w.2)=0 :=
   by linear_combination e i-e j
  have b:=sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr distinct))
  have a:z.1=w.1:=by simpa only[b,add_right_cancel_iff] using e i
  exact jj a b
 have qg:Ak ℚ L.range=Ak ℚ C:=by
  rw[Fv inj,Fe,Ff,dim]
 obtain⟨z,hz⟩:=(LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq qg)) ⟨f,hf⟩
 exact⟨z.1,z.2,(congrArg Subtype.val hz).symm⟩
lemma Uu {n:ℕ} [Ze n] (G:CL (Fin n)) :
  ((fun i↦ -Ad i),(fun _↦1))∈VI (-1) G:=by
 apply (VJ _ _).mpr
 intro i j e
 simp[VB]
end LI
namespace LI
open scoped BigOperators Matrix
end LI
namespace Dr
lemma Uv :
  ∃G:CL (Fin 10),GB G∧G.edgeSet.ncard=18:=by
 obtain⟨G,s,card⟩:=YY
 exact YR (by decide) s card
lemma Uw :
  ∃G:CL (Fin 12),GB G∧G.edgeSet.ncard=21:=by
 obtain⟨G,s,card⟩:=YZ
 exact YR (by decide) s card
lemma Ux (n:ℕ) :
  ∃G:CL (Fin n),GB G∧G.edgeSet.ncard=proposedValue n:=by
 by_cases hs:n≤7
 ·exact (Yw n hs).1
 by_cases h8:n=8
 ·subst n
  exact YX
 have upperLarge (l:ℕ) (hl:9≤ l) :
   ∃G:CL (Fin l),GB G∧G.edgeSet.ncard=(7*l+2)/4:=by
  induction l using Nat.strong_induction_on with
  | h l ih =>
   by_cases ht:l≤12
   ·interval_cases l
    ·exact YY
    ·exact Uv
    ·exact YZ
    ·exact Uw
   ·let s:=l-4
    have hl':s+4=l:=by dsimp[s];omega
    have hs':s< l:=by dsimp[s];omega
    have hs9:9≤ s:=by dsimp[s];omega
    have he:(7*(s+4)+2)/4=(7*s+2)/4+7:=by omega
    obtain⟨F,hF,hc⟩:=ih s hs' hs9
    rw[←hl',he]
    exact YQ (by omega) hF hc
 simpa[proposedValue,hs,h8] using upperLarge n (by omega)
end Dr
lemma padOrder {n m:ℕ} (hn:7≤ n) {G:CL (Fin n)}
  (sat:GB G) (card:G.edgeSet.ncard=m) (k:ℕ) :
  ∃H:CL (Fin (n+k)),GB H∧H.edgeSet.ncard=m+2*k:=by
 induction k with
 | zero => exact⟨G,sat,by simpa using card⟩
 | succ k ih =>
  obtain⟨H,hs,hm⟩:=ih
  obtain⟨J,js,jm⟩:=Dr.YR (by omega:7≤ n+k) hs hm
  exact⟨J,js,by omega⟩
lemma Uy
  (sharp: ∀n≥18,n % 4=2→ ∀G:CL (Fin n),GB G →
   7*n≤4*G.edgeSet.ncard+1) :
  ∀n:ℕ,HasWeakSaturationNumber n (proposedValue n):=by
 intro n
 by_cases h7:n≤7
 ·exact Dr.Yw n h7
 by_cases h8:n=8
 ·subst n
  exact⟨Dr.YX,Dq.Yv⟩
 refine⟨Dr.Ux n,fun G sat↦ ?_⟩
 simp only[proposedValue,if_neg h7,if_neg h8]
 let k:=(6-n % 4) % 4
 have kres:(n+k) % 4=2:=by dsimp[k];omega
 have hrem:(7*n+2) % 4=k:=by dsimp[k];omega
 obtain⟨J,js,jm⟩:=padOrder (by omega:7≤ n) sat rfl k
 obtain⟨K,ks,km⟩:=Dr.YQ (by omega:7≤ n+k) js jm
 obtain⟨H,hs,hm⟩:=Dr.YQ (by omega:7≤ n+k+4) ks km
 have final:=sharp (n+k+4+4) (by omega) (by omega) H hs
 omega
namespace Ds
open scoped BigOperators
structure Event where
 Eb:ℕ
 drop:ℕ
 Aj:ℕ
 gain_le:Eb≤1
 drop_le:drop≤4
 enough_pivots:3*drop≤2*Aj
 gain_pivots:Eb=1→ Aj=6
def Event.DP (e:Event):ℕ:=2*e.Aj-3*e.drop
def Event.DR (e:Event):ℕ:=if e.Eb=1 then 4-e.drop else 0
def Event.Uz (e:Event):ℕ:=if e.Eb=0 then e.drop else 0
lemma UA (e:Event):3*e.DR≤ e.DP:=by
 unfold Event.DR Event.DP
 split
 ·rename_i h
  have:=e.gain_pivots h
  omega
 ·omega
lemma UB (e:Event):e.drop+e.DR=4*e.Eb+e.Uz:=by
 unfold Event.DR Event.Uz
 have h₀:=e.gain_le
 have h₁:=e.drop_le
 split<;>split<;>omega
lemma UC {N:ℕ} (f:Fin N→ ℕ) (i:Fin N):f i≤ ∑ j,f j :=
 BK (f:=f) (fun _ _↦Gt _) (BC i)
lemma sum_one {N:ℕ} (f:Fin N→ ℕ) (h: ∑ i,f i=1) :
  ∃i,f i=1∧ ∀j,j≠i→ f j=0:=by
 have ex: ∃i,f i≠0:=by
  by_contra no
  have zero (i:Fin N):f i=0:=by
   by_contra hi
   exact no ⟨i,hi⟩
  simp[zero] at h
 obtain⟨i,hn⟩:=ex
 have hfi:f i=1:=by have:=UC f i;omega
 refine⟨i,hfi,fun j hji↦ ?_⟩
 have erase:=Cb (s:=jd) f (BC i)
 have hj:=BK (f:=f) (s:=jd.erase i) (fun _ _↦Gt _)
   (Bk.mpr ⟨hji,BC j⟩)
 omega
lemma UD {N K:ℕ} (e:Fin N→ Event) (drop_sum: ∑ i,(e i).drop=4*K)
  (potential: ∑ i,(e i).drop≤4* ∑ i,(e i).Eb)
  (budget: ∑ i,(e i).DP≤4) :
  (∀i,(e i).drop=4*(e i).Eb) ∨
  ∃i j,(e i).Eb=1∧(e i).drop=3 ∧
   (e j).Eb=0∧(e j).drop=1∧(e j).Aj=2 ∧
   (∑ k,(e k).DP)=4 ∧
   ∀k,k≠i→ k≠j→(e k).drop=4*(e k).Eb∧(e k).DP=0:=by
 have ho:=Cf (s:=(jd:CM (Fin N)))
  (fun i _↦UA (e i))
 rw[←BD] at ho
 have he:(∑ i,((e i).drop+(e i).DR)) =
   ∑ i,(4*(e i).Eb+(e i).Uz) :=
  BV rfl (fun i _↦UB (e i))
 simp only[BS,←BD] at he
 have sums:(∑ i,(e i).DR)≤1 ∧
   (∑ i,(e i).DR)= ∑ i,(e i).Uz:=by omega
 by_cases zero:(∑ i,(e i).DR)=0
 ·left
  intro i
  have a:=UC (fun i↦(e i).DR) i
  have b:=UC (fun i↦(e i).Uz) i
  have c:=UB (e i)
  omega
 ·obtain⟨i,hi,hiOther⟩:=sum_one (fun i↦(e i).DR) (by omega)
  obtain⟨j,hj,hjOther⟩:=sum_one (fun i↦(e i).Uz) (by omega)
  have hi':(e i).Eb=1∧(e i).drop=3:=by
   unfold Event.DR at hi
   split at hi<;>omega
  have hj':(e j).Eb=0∧(e j).drop=1:=by
   unfold Event.Uz at hj
   split at hj<;>omega
  have ij:i≠j:=by intro eq;rw[eq,hj'.1] at hi'; omega
  have hi'':(e i).DP=3:=by
   have r:=(e i).gain_pivots hi'.1
   simp[Event.DP,hi'.2,r]
  have sum_i:=Cb (s:=jd) (fun k↦(e k).DP)
   (BC i)
  have hmemj:j∈(jd:CM (Fin N)).erase i :=
   Bk.mpr ⟨ij.symm,BC j⟩
  have j_le:=BK (f:=fun k↦(e k).DP)
   (fun _ _↦Gt _) hmemj
  have ch_j:(e j).DP=1∧(e j).Aj=2:=by
   have Dg:=(e j).enough_pivots
   have ch:(e j).DP=2*(e j).Aj-3*(e j).drop:=rfl
   omega
  have sum_ij:=Cb (s:=(jd:CM (Fin N)).erase i)
   (fun k↦(e k).DP) hmemj
  refine Or.inr ⟨i,j,hi'.1,hi'.2,hj'.1,hj'.2,ch_j.2,by omega,fun k ni nj↦ ?_⟩
  have hmemk:k∈((jd:CM (Fin N)).erase i).erase j :=
   Bk.mpr ⟨nj,Bk.mpr ⟨ni,BC k⟩⟩
  have k_le:=BK (f:=fun k↦(e k).DP)
   (fun _ _↦Gt _) hmemk
  have d:=UB (e k)
  have h₁:=hiOther k ni
  have h₂:=hjOther k nj
  omega
end Ds
namespace LI
open scoped BigOperators
lemma UE {n:ℕ} [Ze n]
  (S:List (Za n)) {i j k v:Fin n}
  (ij:i≠j) (iv:i≠v) (jv:j≠v) (kv:k≠v)
  (f:(We S).dualCoannihilator) (fi:f.val i=0) (fj:f.val j=0)
  (fk:f.val k≠0) :
  3≤ Ak ℚ (XI (⊤ :CL (Fin n))
   (We S).dualCoannihilator v).range:=by
 let G:CL (Fin n):= ⊤
 let C:=(We S).dualCoannihilator
 let R:=(XI G C v).range
 let a:qi G v:=⟨i,iv⟩
 let b:qi G v:=⟨j,jv⟩
 let c:qi G v:=⟨k,kv⟩
 let L:=(((jf a).prod (jf b)).prod (jf c)).domRestrict R
 have surj:Eu L:=by
  rintro⟨⟨p,q⟩,r⟩
  let x:=(q-p) / (Ad j-Ad i)
  let y:=p-Ad i*x
  let z:=(r-(y+Ad k*x)) / f.val k
  let F:C:=⟨(fun w↦y+Ad w*x),WC S y x⟩
  let w:C:=F+z•f
  refine⟨⟨XI G C v w,⟨w,rfl⟩⟩,?_⟩
  change ((y+Ad i*x+z*f.val i,y+Ad j*x+z*f.val j),
   y+Ad k*x+z*f.val k)=((p,q),r)
  have dx:x*(Ad j-Ad i)=q-p :=
   div_mul_cancel₀ _ (sub_ne_zero.mpr ((Xb n).ne ij.symm))
  have dz:z*f.val k=r-(y+Ad k*x):=div_mul_cancel₀ _ fk
  simp only[fi,fj,mul_zero,add_zero]
  apply jj
  ·apply jj
   ·dsimp[y];ring
   ·dsimp[y];linear_combination dx
  ·linear_combination dz
 have dim:=LinearMap.finrank_le_finrank_of_surjective surj
 simpa[Fe,Ff,G,R] using dim
lemma UF {n:ℕ} [Ze n] (hn:5≤ n)
  (S:List (Za n)) (sat:GB (⊤ :CL (Fin n)))
  (CY: ∀P∈S,P.Ag (⊤ :CL (Fin n)))
  (dim:Ak ℚ (We S).dualCoannihilator=3) :
  (2*n:ℤ)-9≤ score (⊤ :CL (Fin n)) S:=by
 let G:CL (Fin n):= ⊤
 let C:=(We S).dualCoannihilator
 let i:Fin n:=⟨0,by omega⟩
 let j:Fin n:=⟨1,by omega⟩
 have ij:i≠j:=by intro h;have h':=congrArg Fin.val h;change 0=1 at h'; omega
 let L:=((jf i).prod (jf j)).domRestrict C
 have no: ¬Et L:=by
  intro h
  have bad:=Fu h
  norm_num[Fe,Ff,C,dim] at bad
 simp only[Et] at no
 push Not at no
 obtain⟨a,b,hab,ne⟩:=no
 let f:C:=a-b
 have fi:f.val i=0:=sub_eq_zero.mpr (congrArg jl hab)
 have fj:f.val j=0:=sub_eq_zero.mpr (congrArg jo hab)
 have ekz: ∃k,f.val k≠0:=by
  by_contra no
  push Not at no
  exact ne (jA (funext (fun k↦sub_eq_zero.mp (no k))))
 obtain⟨k,fk⟩:=ekz
 have ki:k≠i:=fun e↦fk (e▸fi)
 have kj:k≠j:=fun e↦fk (e▸fj)
 let good:=((jd.erase i).erase j).erase k
 have card:good.card=n-3:=by
  dsimp[good]
  rw[Av (Bk.mpr ⟨kj,Bk.mpr ⟨ki,BC k⟩⟩),
   Av (Bk.mpr ⟨ij.symm,BC j⟩),
   Av (BC i),AO,FO]
  omega
 let p (v:Fin n):=Ak ℚ (XI G C v).range
 let a (v:Fin n):=Ak ℚ (Wf S v)
 have hats (v:Fin n):2+(if v∈good then 1 else 0)≤ p v:=by
  by_cases hv:v∈good
  ·have g:=(Bk.mp hv)
   have hj:=Bk.mp g.2
   have hi:=Bk.mp hj.2
   simpa[hv,p,G,C] using UE S ij hi.1.symm hj.1.symm g.1.symm f fi fj fk
  ·simpa[hv,p,C] using XO hn G sat C (WC S) v
 have ps:=Cf (s:=(jd:CM (Fin n))) (fun v _↦hats v)
 simp[BS,card] at ps
 have local_bound (v:Fin n):2*a v+2*p v≤2*Ak ℚ (qi G v→ ℚ):=by
  have supp:=Wm CY v
  have hd:=Wq G v supp
  have hle:=Wr G v supp
   ((Wg S v).trans (le_of_eq
    (FD (W:=We S)).symm))
  have hdim:=Cz hle
  rw[hd] at hdim
  have ht:=FE (XI G C v).range
  change p v+_=_ at ht
  change a v≤ Ak ℚ (XI G C v).range.dualAnnihilator at hdim
  omega
 have ss:=Cf (s:=(jd:CM (Fin n))) (fun v _↦local_bound v)
 rw[BS,←BD,←BD,WD] at ss
 have dr:=WB (We S)
 unfold score
 change (2*n:ℤ)-9≤4*(G.edgeSet.ncard:ℤ)+6+_-7*n-2*(∑ v,a v:ℕ)
 omega
lemma UG {n:ℕ} [Ze n] (hn:6≤ n)
  (S:List (Za n)) (sat:GB (⊤ :CL (Fin n)))
  (CY: ∀P∈S,P.Ag (⊤ :CL (Fin n)))
  (Dg:Ug (⊤ :CL (Fin n)) S≤16) :
  Ak ℚ (We S).dualCoannihilator=2 ∧
   Ak ℚ (VI (-1) (⊤ :CL (Fin n)))=1:=by
 let G:CL (Fin n):= ⊤
 let C:=(We S).dualCoannihilator
 let v:Fin n:=⟨0,by omega⟩
 have cmin:2≤ Ak ℚ C:=(XO (by omega) G sat C
  (WC S) v).trans (LinearMap.finrank_range_le (XI G C v))
 have smin:=(WF (by omega) G sat S CY).1
 have dim:=WB (We S)
 have bmax:=Ud (n:=n) (by omega)
 change Ug G S≤16 at Dg
 unfold Ug Uf at Dg
 change Ak ℚ C+Ak ℚ (We S)=n at dim
 have beq:Ak ℚ (VI (-1) G)=1:=by
  change Ak ℚ (VI (-1) G)≤1 at bmax
  change 3*((n:ℤ)+6-_-4*Ak ℚ (VI (-1) G))+score G S≤16 at Dg
  omega
 have cmax:Ak ℚ C≤3:=by
  change Ak ℚ (VI (-1) G)=1 at beq
  omega
 refine⟨?_,beq⟩
 change Ak ℚ C=2
 by_contra ne
 have three:Ak ℚ (We S).dualCoannihilator=3:=by
  change Ak ℚ C=3
  omega
 have low:=UF (by omega) S sat CY three
 change (2*n:ℤ)-9≤ score G S at low
 omega
def UH {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (S:List (Za n)) (CY: ∀P∈S,P.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We S).dualCoannihilator ∧
   z.val.2∈(We S).dualCoannihilator):Ds.Event:=by
 let D:=We S
 let P:=W.CP
 let Q:=P.CO
 let b:=Ak ℚ (VI (-1) G)
 let b':=Ak ℚ (VI (-1) H)
 let h:=Ah D (P.CN⊔Q.CN)
 let p:=Ah D P.CN
 let q:=Ah D Q.CN
 let r:=((Aj S P).erase 1).card+((Aj S Q).erase 0).card
 have dims:b'≤ b∧b≤ b'+1:=VO (by norm_num:(-1:ℚ)* -1=1) W
 have a:p≤2:=(WH D P.CN).trans (XY P.Zi).le
 have c:q≤2:=(WH D Q.CN).trans (XY Q.Zi).le
 have bounds:=WQ W S CY
 have Dg:=bounds.2.1
 have subadd:=bounds.2.2
 change 3*p+(if p=1 then 1 else 0)+3*q+(if q=1 then 1 else 0)≤2*r at Dg
 change h≤ p+q at subadd
 refine⟨b-b',h,r,by omega,by omega,by omega,?_⟩
 intro g
 have notSmall: ¬(p≤1∨q≤1):=by
  intro hsmall
  have e:=congrArg (fun U:Submodule ℚ (Vy n)↦Ak ℚ U)
   (Ub W D aff hsmall)
  change b'=b at e
  omega
 have DX (A:CM (Fin 4)) (i:Fin 4):(A.erase i).card≤3:=by
  refine (AB (t:=jd.erase i) ?_).trans ?_
  ·intro a ha
   exact Bk.mpr ⟨(Bk.mp ha).1,BC _⟩
  ·rw[Av (BC _),AO,FO]
 have top:r≤6:=Gi (DX _ _) (DX _ _)
 omega
lemma UI {Zg:ℕ} (f:Fin (Zg+1)→ ℤ) :
  (∑ i:Fin Zg,(f i.castSucc-f i.succ))=f 0-f (jy Zg):=by
 rw[Finset.sum_sub_distrib]
 have h:=(Fin.sum_univ_castSucc f).symm.trans (Ga f)
 omega
lemma UJ {n Zg:ℕ} [Ze n] (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) (Zh:Fin (Zg+1)→ CL (Fin n))
  (ending:Zh (jy Zg)= ⊤)
  (hstep: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4) :
  (∀i,Ug (Zh i) (Vi W i)≤16) ∧
   Ak ℚ (We (Vi W (jy Zg))).dualCoannihilator=2 ∧
   Ak ℚ (VI (-1) (Zh (jy Zg)))=1:=by
 have bounds (i:Fin (Zg+1)):Ug (Zh i) (Vi W i)≤16:=by
  induction i using Fin.induction with
  | zero =>
   have b:=VM (by norm_num:(-1:ℚ)* -1=1) (Zh 0)
   change Ug (Zh 0) []≤16
   rw[Ug,WE]
   change 3*Uf (Zh 0) (⊥ :qn n) +
    (4*((Zh 0).edgeSet.ncard:ℤ)+6-7*n)≤16
   rw[Uf,finrank_bot]
   omega
  | succ i prev =>
   have h:=Uh (W i) _ (Vj W i.castSucc)
    (fun z↦VU gen W i.castSucc ⟨(z.val,-z.val),Ul z⟩)
   exact h.trans prev
 let j:=jy Zg
 let S:=Vi W j
 have sat:=WA Zh ending hstep j
 have CY:=Vj W j
 have term:=bounds j
 change Zh j= ⊤ at ending
 change Ug (Zh j) S≤16 at term
 rw[ending] at sat CY term ⊢
 exact⟨bounds,UG hn S sat CY term⟩
lemma UK {n Zg:ℕ} [Ze n] (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) (Zh:Fin (Zg+1)→ CL (Fin n))
  (ending:Zh (jy Zg)= ⊤)
  (hstep: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4) (residue:n % 4=2) :
  let S (i:Fin (Zg+1)):=Vi W i
  let e (i:Fin Zg):=UH (W i) (S i.castSucc) (Vj W i.castSucc)
   (fun z↦VU gen W i.castSucc ⟨(z.val,-z.val),Ul z⟩)
  (∀i,(e i).drop=4*(e i).Eb) ∨
   ∃i j,(e i).Eb=1∧(e i).drop=3 ∧
    (e j).Eb=0∧(e j).drop=1∧(e j).Aj=2 ∧
    (∑ k,(e k).DP)=4 ∧
    ∀k,k≠i→ k≠j→(e k).drop=4*(e k).Eb∧(e k).DP=0:=by
 intro S e
 obtain⟨_,c,b⟩:=UJ hn gen Zh ending hstep W defect
 let j:=jy Zg
 let a (i:Fin (Zg+1)):ℤ:=Ak ℚ (We (S i))
 let d (i:Fin (Zg+1)):ℤ:=Ak ℚ (VI (-1) (Zh i))
 let q (i:Fin (Zg+1)):=score (Zh i) (S i)
 have sc (i:Fin Zg):S i.succ=(W i).CP::(W i).CP.CO::S i.castSucc:=by
  simp[S,Vi]
 have hg (i:Fin Zg):((e i).Eb:ℤ)=d i.castSucc-d i.succ:=by
  have le:=(VO (by norm_num:(-1:ℚ)* -1=1) (W i)).1
  change ((_-_:ℕ):ℤ)=_
  rw[Nat.cast_sub le]
 have hd (i:Fin Zg):((e i).drop:ℤ)=a i.succ-a i.castSucc:=by
  let D:=We (S i.castSucc)
  let P:=(W i).CP
  let Q:=P.CO
  have eq:We (S i.succ)=D⊔(P.CN⊔Q.CN):=by
   rw[sc]
   change P.CN⊔(Q.CN⊔D)=_
   ac_rfl
  change (Ah D (P.CN⊔Q.CN):ℤ) =
   (Ak ℚ (We (S i.succ)):ℤ)-Ak ℚ D
  rw[eq,WG]
  push_cast
  omega
 have hq (i:Fin Zg):((e i).DP:ℤ)=q i.castSucc-q i.succ:=by
  obtain⟨eq,_,_⟩:=WQ (W i) _ (Vj W i.castSucc)
  rw[show ((e i).DP:ℤ)=(2*(e i).Aj-3*(e i).drop:ℕ) from rfl,
   Nat.cast_sub (e i).enough_pivots]
  change _=score (Zh i.castSucc) (S i.castSucc)-score (Zh i.succ) (S i.succ)
  rw[sc]
  push_cast
  exact eq.symm
 have a0:a 0=0:=by change (Ak ℚ (⊥ :qn n):ℤ)=0;simp
 have aj:a j=n-2:=by
  have t:=WB (We (S j))
  change Ak ℚ (We (S j)).dualCoannihilator=2 at c
  change (Ak ℚ (We (S j)):ℤ)=n-2
  omega
 have bj:d j=1:=by
  change (Ak ℚ (VI (-1) (Zh (jy Zg))):ℤ)=1
  rw[b]
  rfl
 have q0:q 0=4:=by change score (Zh 0) []=4;rw[WE];omega
 have qj:0≤ q j:=(WF (by omega) (Zh j)
  (WA Zh ending hstep j) _ (Vj W j)).1
 have sum_g:((∑ i,(e i).Eb:ℕ):ℤ)=d 0-1:=by
  simp only[Gm,hg,UI,bj,j]
 have sum_d:((∑ i,(e i).drop:ℕ):ℤ)=n-2:=by
  have h:=UI (fun i↦ -a i)
  simp only[neg_sub_neg] at h
  rw[Gm]
  simp only[hd,h]
  change a j-a 0=n-2
  omega
 have sum_q:((∑ i,(e i).DP:ℕ):ℤ)=4-q j:=by
  simp only[Gm,hq,UI,q0,j]
 have start:=VM (by norm_num:(-1:ℚ)* -1=1) (Zh 0)
 change 2*n≤(Zh 0).edgeSet.ncard+Ak ℚ (VI (-1) (Zh 0)) at start
 have dd:(Ak ℚ (VI (-1) (Zh 0)):ℤ)=d 0:=rfl
 refine Ds.UD (K:=n / 4) e ?_ ?_ ?_<;>omega
lemma UL {n Zg:ℕ} [Ze n] (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) (Zh:Fin (Zg+1)→ CL (Fin n))
  (ending:Zh (jy Zg)= ⊤)
  (hstep: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4)
  (j:Fin Zg)
  (DV:Ak ℚ (VI (-1) (Zh j.succ)) =
   Ak ℚ (VI (-1) (Zh j.castSucc)))
  (piv:((Aj (Vi W j.castSucc) (W j).CP).erase 1).card +
   ((Aj (Vi W j.castSucc) (W j).CP.CO).erase 0).card=2) :
  ∃E:CM (Fin n),E.card≤2∧ ∀(i:Fin (Zg+1)) (v:Fin n),
   (j.succ≤ i∨v∉E)→ ∀r:Row n,
   r∈Wh {u | (Zh i).Adj u v}→ Ui (Zh i) r →
   r∈Wf (Vi W i) v:=by
 let S (i:Fin (Zg+1)):=Vi W i
 let μ (i:Fin (Zg+1)):=Ug (Zh i) (S i)
 have sc (i:Fin Zg):S i.succ=(W i).CP::(W i).CP.CO::S i.castSucc:=by
  simp[S,Vi]
 have mu_mono:Antitone μ:=Fin.antitone_iff_succ_le.mpr fun i↦by
  change Ug (Zh i.succ) (S i.succ)≤ Ug (Zh i.castSucc) (S i.castSucc)
  rw[sc]
  apply Uh (W i) _ (Vj W i.castSucc)
  intro z
  exact VU gen W i.castSucc ⟨(z.val,-z.val),Ul z⟩
 obtain⟨up,c,b⟩:=UJ hn gen Zh ending hstep W defect
 have score_nonneg:=(WF (by omega) (Zh (jy Zg))
  (WA Zh ending hstep _) _ (Vj W (jy Zg))).1
 have last:μ (jy Zg)=12+score (Zh (jy Zg)) (S (jy Zg)):=by
  have dim:=WB (We (S (jy Zg)))
  change Ug (Zh (jy Zg)) (S (jy Zg))=_
  unfold Ug Uf
  change Ak ℚ (We (S (jy Zg))).dualCoannihilator=2 at c
  omega
 have changeR:=Up (W j) _ (Vj W j.castSucc)
 rw[DV,piv,←sc j] at changeR
 have loss:μ j.castSucc-μ j.succ=4:=by
  change μ j.castSucc-μ j.succ=_ at changeR
  norm_num at changeR
  exact changeR
 have mu_j:=up j.castSucc
 have mu_bound:=mu_mono (Fin.le_last j.succ)
 have eq_j:μ j.succ=12:=by
  change μ j.castSucc≤16 at mu_j
  change 0≤ score (Zh (jy Zg)) (S (jy Zg)) at score_nonneg
  omega
 have score_end:score (Zh (jy Zg)) (S (jy Zg))=0:=by
  change 0≤ score (Zh (jy Zg)) (S (jy Zg)) at score_nonneg
  omega
 have flat (i:Fin (Zg+1)) (hi:j.succ≤ i):μ i=12:=by
  have above:=mu_mono hi
  have below:=mu_mono (Fin.le_last i)
  omega
 have prior (i:Fin (Zg+1)) (hi:i≤ j.castSucc):μ i=16:=by
  have Dg:μ i≤16:=up i
  have low:=mu_mono hi
  omega
 let E:=Ur (S j.castSucc) (W j).CP
 refine⟨E,?_,?_⟩
 ·exact (AM _ _).trans ((Gi Ax Ax).trans piv.le)
 intro i
 induction i using Fin.reverseInduction with
 | last =>
  intro v _ r supp qa
  let i:=jy Zg
  have CY:=Vj W i
  have eq:=(WF (by omega) (Zh i) (WA Zh ending hstep i) _ CY).2 score_end v
  apply Ws (Zh i) v (Wm CY v) supp eq
  intro f hf
  obtain⟨a,b,e⟩:=Ut (by omega) (S i) c hf
  have z:=qa ⟨_,Uu (Zh i)⟩
  have h:(fun v:Fin n↦a+Ad v*b) =
    a•(fun _↦(1:ℚ))+(-b)•(fun v↦ -Ad v):=by funext v;simp;ring
  change r (fun v↦ -Ad v)=0∧r (fun _↦1)=0 at z
  rw[e,h,map_add,map_smul,map_smul,z.1,z.2,smul_zero,smul_zero,add_zero]
 | cast k next =>
  intro v hk r supp qa
  have later:=hk.imp_left (fun h↦h.trans k.castSucc_le_succ)
  apply Us (W k) _ (Vj W k.castSucc)
   (fun z↦VU gen W k.castSucc ⟨(z.val,-z.val),Ul z⟩) v r supp qa
  ·rw[←sc]
   exact next v later r (Wi (fun _ h↦(W k).DH h) supp)
    (Uk (W k).DH qa)
  intro same
  by_cases e:k=j
  ·subst k
   exact hk.resolve_left (not_le.mpr j.castSucc_lt_succ)
  have equality:μ k.castSucc=μ k.succ:=by
   rcases lt_or_gt_of_ne e with lt|gt
   ·have a:k.succ≤ j.castSucc:=lt
    rw[prior _ (k.castSucc_le_succ.trans a),prior _ a]
   ·have a:j.succ≤ k.castSucc:=gt
    rw[flat _ a,flat _ (a.trans k.castSucc_le_succ)]
  change Ug (Zh k.castSucc) (S k.castSucc) =
   Ug (Zh k.succ) (S k.succ) at equality
  rw[sc] at equality
  obtain⟨a,b⟩:=Uq (W k) _ (Vj W k.castSucc) equality same
  simp[Ur,At.mp a,At.mp b]
end LI
namespace LI
def UM {n:ℕ} [Ze n] (G:CL (Fin n)) :
  (VI 1 G×VI (-1) G) →ₗ[ℚ] VE G where
 toFun p:=⟨(p.1.val+p.2.val,p.1.val-p.2.val),(VF _).mpr (by
  intro i j e
  have a:=(VJ _ _).mp p.1.property i j e
  have b:=(VJ _ _).mp p.2.property i j e
  rw[map_add,map_sub]
  linear_combination a+b)⟩
 map_add' p q:=by
  apply jA
  apply jj<;>change _=_<;>simp only[Fy,Fz,Submodule.coe_add]<;>abel
 map_smul' a p:=by
  apply jA
  apply jj<;>change _=_<;>simp[smul_add,smul_sub]
lemma UN {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Es (UM G):=by
 constructor
 ·intro p q he
  have ep:=congrArg (fun z:VE G↦z.val.1) he
  have en:=congrArg (fun z:VE G↦z.val.2) he
  change p.1.val+p.2.val=q.1.val+q.2.val at ep
  change p.1.val-p.2.val=q.1.val-q.2.val at en
  apply jj<;>apply jA
  ·have eq:(2:ℚ)•p.1.val=(2:ℚ)•q.1.val:=by
    rw[two_smul,two_smul]
    calc
     p.1.val+p.1.val=(p.1.val+p.2.val)+(p.1.val-p.2.val):=by abel
     _=_:=by rw[ep,en];abel
   exact (smul_right_inj (by norm_num:(2:ℚ)≠0)).mp eq
  ·have eq:(2:ℚ)•p.2.val=(2:ℚ)•q.2.val:=by
    rw[two_smul,two_smul]
    calc
     p.2.val+p.2.val=(p.1.val+p.2.val)-(p.1.val-p.2.val):=by abel
     _=_:=by rw[ep,en];abel
   exact (smul_right_inj (by norm_num:(2:ℚ)≠0)).mp eq
 ·intro w
  let a:=w.val.1
  let b:=w.val.2
  have p:(1/2:ℚ)•(a+b)∈VI 1 G:=by
   apply (VJ _ _).mpr
   intro i j e
   have x:=(VF _).mp w.property i j e
   have y:=(VF _).mp w.property j i e.symm
   rw[map_smul,map_smul,map_add,map_add]
   change (1/2:ℚ)*_=1*((1/2:ℚ)*_)
   change VA i j a=VA j i b at x
   change VA j i a=VA i j b at y
   linear_combination x / 2-y / 2
  have m:(1/2:ℚ)•(a-b)∈VI (-1) G:=by
   apply (VJ _ _).mpr
   intro i j e
   have x:=(VF _).mp w.property i j e
   have y:=(VF _).mp w.property j i e.symm
   rw[map_smul,map_smul,map_sub,map_sub]
   change (1/2:ℚ)*_= -1*((1/2:ℚ)*_)
   change VA i j a=VA j i b at x
   change VA j i a=VA i j b at y
   linear_combination x / 2+y / 2
  refine⟨(⟨_,p⟩,⟨_,m⟩),?_⟩
  apply jA
  change ((1/2:ℚ)•(a+b)+(1/2:ℚ)•(a-b),
   (1/2:ℚ)•(a+b)-(1/2:ℚ)•(a-b))=(a,b)
  apply jj<;>apply jj<;>funext v<;>change (_:ℚ)=_<;>simp<;>ring
lemma UO {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Ak ℚ (VE G) =
   Ak ℚ (VI 1 G)+Ak ℚ (VI (-1) G):=by
 rw[←(GA (UM G) (UN G)).finrank_eq,
  Fe]
def skewRead {n:ℕ} [Ze n] (G:CL (Fin n)) :
  (VE G×VE G) →ₗ[ℚ] CU n where
 toFun w:=w.1.val.1.2-w.2.val.1.1
 map_add' p q:=by simp[Fz,Fy];abel
 map_smul' a p:=by simp[smul_sub]
def rawOfSym {n:ℕ} [Ze n] (G:CL (Fin n)) :
  (XA G).ker →ₗ[ℚ] (skewRead G).ker where
 toFun w:=by
  let u:Vz n :=
   ((fun v↦w.val v 0,fun v↦w.val v 1),(fun v↦w.val v 3,fun v↦w.val v 4))
  let v:Vz n :=
   ((fun v↦w.val v 1,fun v↦w.val v 2),(fun v↦w.val v 5,fun v↦w.val v 6))
  have hu:u∈VE G:=(VF _).mpr fun _ _ e↦(XB w.property e).1
  have hv:v∈VE G:=(VF _).mpr fun _ _ e↦(XB w.property e).2
  exact⟨(⟨u,hu⟩,⟨v,hv⟩),by rw[Fx];exact sub_self _⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma UP {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Es (rawOfSym G):=by
 constructor
 ·intro f g h
  apply jA
  funext v i
  have he:=congrArg (fun w:(skewRead G).ker↦(w.val.1.val,w.val.2.val)) h
  have h₀:=congrFun (congrArg (fun w:Vz n×Vz n↦w.1.1.1) he) v
  have h₁:=congrFun (congrArg (fun w:Vz n×Vz n↦w.1.1.2) he) v
  have h₂:=congrFun (congrArg (fun w:Vz n×Vz n↦w.2.1.2) he) v
  have h₃:=congrFun (congrArg (fun w:Vz n×Vz n↦w.1.2.1) he) v
  have h₄:=congrFun (congrArg (fun w:Vz n×Vz n↦w.1.2.2) he) v
  have h₅:=congrFun (congrArg (fun w:Vz n×Vz n↦w.2.2.1) he) v
  have h₆:=congrFun (congrArg (fun w:Vz n×Vz n↦w.2.2.2) he) v
  fin_cases i<;>assumption
 ·intro w
  let u:=w.val.1
  let v:=w.val.2
  have eq:u.val.1.2=v.val.1.1:=sub_eq_zero.mp (Fx.mp w.property)
  let f:Xa n:=fun i↦ ![u.val.1.1 i,u.val.1.2 i,v.val.1.2 i,
   u.val.2.1 i,u.val.2.2 i,v.val.2.1 i,v.val.2.2 i]
  have fit:f∈(XA G).ker:=XD (by
   intro a b e
   constructor
   ·exact (VF _).mp u.property a b e
   ·have h:=(VF _).mp v.property a b e
    rw[VB,VB,←eq] at h
    exact h)
  refine⟨⟨f,fit⟩,?_⟩
  apply jA
  apply jj<;>apply jA<;>apply jj<;>apply jj<;>first|rfl|exact eq
lemma UQ {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Ak ℚ (skewRead G).range+Ak ℚ (XA G).ker =
   2*(Ak ℚ (VI 1 G)+Ak ℚ (VI (-1) G)):=by
 have h:=(skewRead G).finrank_range_add_finrank_ker
 rw[←(GA (rawOfSym G) (UP G)).finrank_eq,
  Fe,UO] at h
 omega
lemma UR {n:ℕ} [Ze n] (hn:5≤ n)
  (G:CL (Fin n)) (sat:GB G) :
  Ak ℚ (XA G).ker=6:=by
 have hker:(XA G).ker=(Xz n).range:=by
  ext f
  constructor
  ·intro hf
   exact Xy hn (Xw sat (XB hf))
  ·rintro⟨p,rfl⟩
   exact XD (fun _ _ _↦Xd p _ _)
 let a:Fin n:=⟨0,by omega⟩
 let b:Fin n:=⟨1,by omega⟩
 have ne:a≠b:=by intro e;have v:=congrArg Fin.val e;change 0=1 at v;omega
 have inj:Et (Xz n):=by
  intro p q eq
  have hs (i:Fin n) (j:Fin 3):p.1 j+Ad i*p.2 j=q.1 j+Ad i*q.2 j:=by
   have he:=congrFun (congrFun eq i) (j.castLE (by decide:3≤7))
   fin_cases j<;>exact he
  have slopes (j:Fin 3):p.2 j=q.2 j:=by
   have r:(Ad a-Ad b)*(p.2 j-q.2 j)=0:=by
    linear_combination hs a j-hs b j
   exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left
    (sub_ne_zero.mpr ((Xb n).ne ne)))
  exact jj (funext (fun j↦by simpa only[slopes j,add_right_cancel_iff] using hs a j))
   (funext slopes)
 rw[hker,Fv inj]
 norm_num[qk,Fe,Fc]
lemma US {n Zg:ℕ} [Ze n] (gen:Vt (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1)) :
  (skewRead (Zh i)).range≤(We (Vi W i)).dualCoannihilator:=by
 rintro f ⟨w,rfl⟩
 exact Ge _ (VU gen W i w.1).2 (VU gen W i w.2).1
end LI
namespace Zd
variable {V:Type*} [Fintype V] [DecidableEq V]
def UT {U:Type*} (t:U→ ℚ):(ℚ×ℚ) →ₗ[ℚ] (U→ ℚ) where
 toFun a v:=a.1+t v*a.2
 map_add' _ _:=funext fun _↦by simp;ring
 map_smul' _ _:=funext fun _↦by simp;ring
def restrict (S:CM V):(V→ ℚ) →ₗ[ℚ] (S→ ℚ) where
 toFun f v:=f v
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def extend (S:CM V) (f:S→ ℚ) (v:V):ℚ :=
 if h:v∈S then f ⟨v,h⟩ else 0
lemma UU (S:CM V):Eu (restrict S):=by
 intro f
 exact⟨extend S f,funext fun v↦by simp[restrict,extend,v.property]⟩
def UV (t:V→ ℚ) (S:CM V):Submodule ℚ (S→ ℚ) :=
 (UT (fun v:S↦t v)).range
def DQ (t:V→ ℚ) (S:CM V):Submodule ℚ (V→ ℚ) :=
 (UV t S).comap (restrict S)
def CN (t:V→ ℚ) (S:CM V):Submodule ℚ (je ℚ (V→ ℚ)) :=
 (DQ t S).dualAnnihilator
lemma UW {t:V→ ℚ} {S:CM V} {f:V→ ℚ} :
  f∈DQ t S↔ ∃a b:ℚ,∀v∈S,f v=a+t v*b:=by
 change (∃u:ℚ×ℚ,UT (fun v:S↦t v) u=restrict S f)↔_
 constructor
 ·rintro⟨⟨a,b⟩,e⟩
  exact⟨a,b,fun v hv↦(congrFun e ⟨v,hv⟩).symm⟩
 ·rintro⟨a,b,e⟩
  exact⟨(a,b),funext fun v↦(e v v.property).symm⟩
lemma UX (t:V→ ℚ) {S T:CM V} (h:S⊆T):CN t S≤ CN t T:=by
 intro r hr
 rw[CN,CC] at hr ⊢
 intro f hf
 obtain⟨a,b,he⟩:=UW.mp hf
 exact hr f (UW.mpr ⟨a,b,fun v hv↦he v (h hv)⟩)
lemma UY {t:V→ ℚ} {S:CM V} {r:je ℚ (V→ ℚ)}
  (hr:r∈CN t S) {f:V→ ℚ} (hf: ∀v∈S,f v=0):r f=0:=by
 rw[CN,CC] at hr
 exact hr f (UW.mpr ⟨0,0,fun v hv↦by simp[hf v hv]⟩)
lemma UZ {u v a b c d:ℚ} (ne:u≠v)
  (h₁:a+u*b=c+u*d) (h₂:a+v*b=c+v*d):a=c∧b=d:=by
 have e:(u-v)*(b-d)=0:=by linear_combination h₁-h₂
 have h:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
 exact⟨by simpa only[h,add_right_cancel_iff] using h₁,h⟩
lemma Ta {t:V→ ℚ} (injective:Et t) {S T:CM V} {u v:V}
  (ne:u≠v) (hu:u∈S∩T) (hv:v∈S∩T) :
  CN t (S∪T)=CN t S⊔CN t T:=by
 have eq:DQ t (S∪T)=DQ t S⊓DQ t T:=by
  ext f
  rw[CE,UW,UW,UW]
  constructor
  ·rintro⟨a,b,h⟩
   exact⟨⟨a,b,fun x hx↦h x (BA T hx)⟩,
    ⟨a,b,fun x hx↦h x (BB S hx)⟩⟩
  ·rintro⟨⟨a,b,hs⟩,⟨c,d,ht⟩⟩
   have h₁:=(hs u (Br.mp hu).1).symm.trans (ht u (Br.mp hu).2)
   have h₂:=(hs v (Br.mp hv).1).symm.trans (ht v (Br.mp hv).2)
   obtain⟨rfl,rfl⟩:=UZ (injective.ne ne) h₁ h₂
   exact⟨a,b,fun x hx↦(Bz.mp hx).elim (hs x) (ht x)⟩
 simp only[CN,eq,FC]
lemma map_rows (t:V→ ℚ) (S:CM V) :
  CN t S=(UV t S).dualAnnihilator.map (restrict S).dualMap:=by
 apply le_antisymm
 ·intro r hr
  let lift:(S→ ℚ) →ₗ[ℚ] (V→ ℚ):={
   toFun:=extend S
   map_add':=fun f g↦funext fun v↦by by_cases h:v∈S<;>simp[extend,h]
   map_smul':=fun a f↦funext fun v↦by by_cases h:v∈S<;>simp[extend,h] }
  let s:je ℚ (S→ ℚ):=r.comp lift
  have sh:s∈(UV t S).dualAnnihilator:=by
   rw[CC]
   rintro _ ⟨u,rfl⟩
   rw[CN,CC] at hr
   apply hr
   exact UW.mpr ⟨u.1,u.2,fun v hv↦by simp[lift,extend,hv,UT]⟩
  refine⟨s,sh,?_⟩
  apply LinearMap.ext
  intro f
  change r (extend S (restrict S f))=r f
  have h:=UY hr (f:=extend S (restrict S f)-f)
   (fun v hv↦by simp[extend,restrict,hv])
  exact sub_eq_zero.mp (by simpa only[map_sub] using h)
 ·rintro r ⟨s,sh,rfl⟩
  rw[CN,CC]
  intro f hf
  exact (CC _).mp sh _ hf
lemma Tb {t:V→ ℚ} {S:CM V} {u v:V}
  (ne:t u≠t v) (hu:u∈S) (hv:v∈S):Ak ℚ (CN t S)=S.card-2:=by
 let A:=UV t S
 have inj:Et (UT (fun w:S↦t w)):=by
  intro a b eq
  have h₁:a.1+t u*a.2=b.1+t u*b.2:=congrFun eq ⟨u,hu⟩
  have h₂:a.1+t v*a.2=b.1+t v*b.2:=congrFun eq ⟨v,hv⟩
  exact Prod.ext_iff.mpr (UZ ne h₁ h₂)
 have hA:Ak ℚ A=2:=by
  change Ak ℚ (UT (fun w:S↦t w)).range=2
  rw[Fv inj,Fe,Ff]
 have hdim:=FE A
 rw[hA,Fc,FN] at hdim
 rw[map_rows]
 have h:=(Submodule.equivMapOfInjective (restrict S).dualMap
  (LinearMap.dualMap_injective_of_surjective (UU S)) A.dualAnnihilator).finrank_eq
 change Ak ℚ (A.dualAnnihilator.map (restrict S).dualMap)=S.card-2
 rw[←h]
 omega
def Tc (t:V→ ℚ) (a b c:V):je ℚ (V→ ℚ) :=
 (t b-t c)•jf a+(t c-t a)•jf b+(t a-t b)•jf c
lemma Td (t:V→ ℚ) (a b c:V):Tc t a b c∈CN t {a,b,c}:=by
 rw[CN,CC]
 intro f hf
 obtain⟨u,v,fit⟩:=UW.mp hf
 have ha:=fit a (by simp)
 have hb:=fit b (by simp)
 have hc:=fit c (by simp)
 simp[Tc,ha,hb,hc]
 ring
lemma Te {t:V→ ℚ} {a b c:V} (ac:a≠c) (bc:b≠c)
  (ne:t a≠t b):Tc t a b c≠0:=by
 intro h
 have e:=congrArg (fun r:je ℚ (V→ ℚ)↦r (jx c 1)) h
 exact ne (sub_eq_zero.mp (by simpa[Tc,FT,ac,bc] using e))
lemma Tf {t:V→ ℚ} {a b c:V} (ab:a≠b) (ac:a≠c) (bc:b≠c)
  (ne:t a≠t b) :
  jw ℚ {Tc t a b c}=CN t {a,b,c}:=by
 apply Cw
  ((CJ _ _).mpr (Td t a b c))
 rw[finrank_span_singleton (Te ac bc ne),Tb ne (by simp) (by simp)]
 simp[ab,ac,bc]
lemma Tg {t u:V→ ℚ} {S:CM V} (same: ∀v∈S,t v=u v) :
  CN t S=CN u S:=by
 have eq:DQ t S=DQ u S:=by
  ext f
  constructor<;>intro hf<;>obtain⟨a,b,fit⟩:=UW.mp hf <;>
   refine UW.mpr ⟨a,b,fun v hv↦ ?_⟩
  ·simpa only[same v hv] using fit v hv
  ·simpa only[←same v hv] using fit v hv
 simp only[CN,eq]
lemma Th {t:V→ ℚ} (inj:Et t) {B:CM V}
  {a b w:V} (ha:a∈B) (hb:b∈B) (ab:a≠b) (Dj:w∉B)
  {D:Submodule ℚ (je ℚ (V→ ℚ))} (qg:CN t B≤ D)
  (CW:Tc t a b w∈D):CN t (insert w B)≤ D:=by
 have aw:a≠w:=fun h↦Dj (h▸ha)
 have bw:b≠w:=fun h↦Dj (h▸hb)
 have eq:insert w B=({a,b,w}:CM V)∪B:=by
  ext v
  simp only[Bo,By,Bz]
  constructor
  ·rintro (rfl|h)
   ·exact Or.inl (Or.inr (Or.inr rfl))
   ·exact Or.inr h
  ·rintro ((rfl|rfl|rfl)|h)
   ·exact Or.inr ha
   ·exact Or.inr hb
   ·exact Or.inl rfl
   ·exact Or.inr h
 rw[eq,Ta inj ab (Br.mpr ⟨by simp,ha⟩)
  (Br.mpr ⟨by simp,hb⟩),←Tf ab aw bw (inj.ne ab)]
 exact sup_le ((CJ _ _).mpr CW) qg
def Ti (z x:V):Submodule ℚ (V→ ℚ) :=
 ((jf z:(V→ ℚ) →ₗ[ℚ] ℚ)-jf x).ker
lemma Tj {z x:V} {f:V→ ℚ}:f∈Ti z x↔f z=f x:=by
 rw[Ti,Fx]
 exact sub_eq_zero
lemma Tk (t:V→ ℚ) {z x y c d:V}
  (xz:x≠z) (yz:y≠z) (cz:c≠z) (dz:d≠z) (ne:t y≠t x) :
  let t':=Function.update t z (t x)
  CN t' {z,x,y}⊔CN t' {z,c,d}=(Ti z x).dualAnnihilator⊔CN t {x,c,d}:=by
 intro t'
 have tx:t' x=t x:=Ex xz ..
 have ty:t' y=t y:=Ex yz ..
 have tc:t' c=t c:=Ex cz ..
 have td:t' d=t d:=Ex dz ..
 have tz:t' z=t x:=Function.update_self ..
 have first:DQ t' {z,x,y}=Ti z x:=by
  ext f
  rw[UW,Tj]
  constructor
  ·rintro⟨a,b,fit⟩
   rw[fit z (by simp),fit x (by simp),tz,tx]
  ·intro eq
   let b:=(f y-f x) / (t y-t x)
   let a:=f x-t x*b
   have hy:f y=a+t y*b:=by
    have h:b*(t y-t x)=f y-f x:=div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
    dsimp only[a]
    linear_combination -h
   exact⟨a,b,fun w hw↦by
    rcases (by simpa only[Bo,By] using hw :
      w=z∨w=x∨w=y) with rfl|rfl|rfl
    ·rw[tz,eq];dsimp[a];ring
    ·rw[tx];dsimp[a];ring
    ·simpa only[ty] using hy⟩
 have both:DQ t' {z,x,y}⊓DQ t' {z,c,d}=Ti z x⊓DQ t {x,c,d}:=by
  rw[first]
  ext f
  rw[CE,CE,Tj,UW,UW]
  constructor
  ·rintro⟨eq,a,b,fit⟩
   exact⟨eq,a,b,fun w hw↦by
    rcases (by simpa only[Bo,By] using hw :
      w=x∨w=c∨w=d) with e|e|e
    ·subst w;simpa only[eq,tz] using fit z (by simp)
    ·subst w;simpa only[tc] using fit c (by simp)
    ·subst w;simpa only[td] using fit d (by simp)⟩
  ·rintro⟨eq,a,b,fit⟩
   exact⟨eq,a,b,fun w hw↦by
    rcases (by simpa only[Bo,By] using hw :
      w=z∨w=c∨w=d) with e|e|e
    ·subst w;simpa only[eq,tz] using fit x (by simp)
    ·subst w;simpa only[tc] using fit c (by simp)
    ·subst w;simpa only[td] using fit d (by simp)⟩
 rw[CN,CN,CN,←FC,both,FC]
end Zd
namespace Zc
variable {V:Type*} [DecidableEq V]
open scoped BigOperators
def CS (A:CM (CM V)):CM V:=A.biUnion id
def CT (A:CM (CM V)):Prop :=
 ∀B⊆A,B.Nonempty→ B.card+2≤(CS B).card
def Tight (A:CM (CM V)):Prop:=A.card+2=(CS A).card
lemma Tl {A B:CM (CM V)} (h:A⊆B):CS A⊆CS B:=by
 intro v hv
 obtain⟨T,ht,hv⟩:=Bj.mp hv
 exact Bj.mpr ⟨T,h ht,hv⟩
lemma Tm {A:CM (CM V)} {T:CM V} (h:T∈A) :
  T⊆CS A:=fun _ hv↦Bj.mpr ⟨T,h,hv⟩
@[simp] lemma Tn (T:CM V):CS {T}=T:=by
 ext v
 simp[CS]
@[simp] lemma To (A B:CM (CM V)) :
  CS (A∪B)=CS A∪CS B:=by
 ext v
 simp only[CS,Bj,Bz]
 constructor
 ·rintro⟨T,h|h,hv⟩
  ·exact Or.inl ⟨T,h,hv⟩
  ·exact Or.inr ⟨T,h,hv⟩
 ·rintro (⟨T,h,hv⟩|⟨T,h,hv⟩)
  ·exact⟨T,Or.inl h,hv⟩
  ·exact⟨T,Or.inr h,hv⟩
lemma CT.mono {A B:CM (CM V)} (hs:CT B) (h:A⊆B):CT A :=
 fun C hc hn↦hs C (hc.trans h) hn
lemma Tp {A:CM (CM V)} (h:Tight A):A.Nonempty:=by
 by_contra hn
 have eq:A= ∅ :=BG.mp hn
 simp[eq,Tight,CS] at h
lemma Tq {A B C:CM (CM V)} (CX:CT A) (hB:B⊆A) (hC:C⊆A)
  (b:Tight B) (c:Tight C) (ports:2≤(CS B∩CS C).card):Tight (B∪C):=by
 have intersection:(B∩C).card+2≤(CS B∩CS C).card:=by
  by_cases ni:(B∩C).Nonempty
  ·refine (CX (B∩C) (Bg.trans hB) ni).trans ?_
   exact AB (BO
    (Tl Bg) (Tl Bh))
  ·simpa[BG.mp ni] using ports
 have high:=CX (B∪C) (Cp hB hC)
  ((Tp b).mono (BP))
 have e₁:=AL B C
 have e₂:=AL (CS B) (CS C)
 unfold Tight at b c ⊢
 rw[To] at high ⊢
 omega
lemma Tr {A:CM (CM V)} {T:CM V}
  (CX:CT A) (Di:T.card=3) (blocked: ¬CT (insert T A)) :
  ∃B⊆A,Tight B∧T⊆CS B:=by
 have ex: ∃I⊆insert T A,I.Nonempty∧(CS I).card< I.card+2:=by
  by_contra no
  apply blocked
  intro I hi hn
  exact Nat.le_of_not_gt (fun h↦no ⟨I,hi,hn,h⟩)
 obtain⟨I,hi,hn,Dl⟩:=ex
 have tI:T∈I:=by
  by_contra ht
  have sub:I⊆A:=fun U hU↦(Bo.mp (hi hU)).resolve_left (fun eq↦ht (eq▸hU))
  exact (not_lt_of_ge (CX I sub hn)) Dl
 let B:=I.erase T
 have ih:insert T B=I:=AY tI
 have sub:B⊆A:=by
  intro U hU
  obtain⟨une,mem⟩:=Bk.mp hU
  exact (Bo.mp (hi mem)).resolve_left une
 have nb:B.Nonempty:=by
  by_contra ne
  have eq:B= ∅ :=BG.mp ne
  rw[eq] at ih
  rw[←ih] at Dl
  simpa[Di] using Dl
 have hcard:=Au tI
 change B.card+1=I.card at hcard
 have dim:=CX B sub nb
 have bs:CS B⊆CS I:=Tl (AU T I)
 have bs':=AB bs
 have same:CS B=CS I:=AS bs (by omega)
 exact⟨B,sub,by unfold Tight;omega,same▸Tm tI⟩
def Ts (A:CM (CM V)) (T:CM V):Prop:=T∉A∧CT (insert T A)
lemma Tt {A:CM (CM V)} {T:CM V}
  (CX:CT A) (Di:T.card=3) (blocked: ¬Ts A T) :
  ∃B⊆A,Tight B∧T⊆CS B:=by
 by_cases h:T∈A
 ·exact⟨{T},BL.mpr h,by simp[Tight,Di],by simp⟩
 ·exact Tr CX Di (fun hs↦blocked ⟨h,hs⟩)
lemma Tu {A F:CM (CM V)} {P Q:CM V} {z:V}
  (CX:CT A) (hp:P∈A) (hq:Q∈A) (diff:P≠Q)
  (fd:F⊆(A.erase P).erase Q) (ft:Tight F)
  (allP:P.erase z⊆CS F) (allQ:Q.erase z⊆CS F):False:=by
 have ds:(A.erase P).erase Q⊆A:=(AU Q (A.erase P)).trans (AU P A)
 have fp:P∉F:=fun h↦(Bk.mp (Bk.mp (fd h)).2).1 rfl
 have fq:Q∉F:=fun h↦(Bk.mp (fd h)).1 rfl
 let J:=insert P (insert Q F)
 have ja:J⊆A:=AZ hp (AZ hq (fd.trans ds))
 have jn:J.Nonempty:=⟨P,Bq _ _⟩
 have jcard:J.card=F.card+2:=by
  dsimp[J]
  rw[AA (fun h↦(Bo.mp h).elim diff fp),
   AA fq]
 have js:CS J⊆insert z (CS F):=by
  rw[show J={P}∪({Q}∪F) by ext R;simp[J,or_left_comm],To,To,
   Tn,Tn]
  refine Cp ?_ (Cp ?_ (BN z _))
  ·intro v hv
   by_cases hz:v=z
   ·subst v;exact Bq _ _
   ·exact Bp (allP (Bk.mpr ⟨hz,hv⟩))
  ·intro v hv
   by_cases hz:v=z
   ·subst v;exact Bq _ _
   ·exact Bp (allQ (Bk.mpr ⟨hz,hv⟩))
 have jc:=(AB js).trans (Az _ _)
 have violation:=CX J ja jn
 unfold Tight at ft
 omega
lemma Tv {A:CM (CM V)} {P Q:CM V} {z x y:V}
  (CX:CT A) (hp:P∈A) (hq:Q∈A) (diff:P≠Q)
  (qz:z∈Q) (sizeQ:Q.card=3)
  (xq:x∉Q.erase z) (yq:y∉Q.erase z)
  (Eh:P.erase z⊆insert x (insert y (Q.erase z))) :
  Ts ((A.erase P).erase Q) (insert x (Q.erase z)) ∨
   Ts ((A.erase P).erase Q) (insert y (Q.erase z)):=by
 let D:=(A.erase P).erase Q
 let U:=insert x (Q.erase z)
 let W:=insert y (Q.erase z)
 have hd:=CX.mono ((AU Q (A.erase P)).trans (AU P A))
 by_contra no
 have nu: ¬Ts D U:=fun h↦no (Or.inl h)
 have nw: ¬Ts D W:=fun h↦no (Or.inr h)
 have cQ:=Au qz
 have u3:U.card=3:=by dsimp[U];rw[AA xq];omega
 have w3:W.card=3:=by dsimp[W];rw[AA yq];omega
 obtain⟨B,bd,bt,bu⟩:=Tt hd u3 nu
 obtain⟨C,cd,ct,cw⟩:=Tt hd w3 nw
 have ports:2≤(CS B∩CS C).card:=by
  have h:=AB (BO
   ((BN x _).trans bu) ((BN y _).trans cw))
  omega
 let F:=B∪C
 have fd:F⊆D:=Cp bd cd
 have ft:Tight F:=Tq hd bd cd bt ct ports
 have allQ:Q.erase z⊆CS F:=(BN x _).trans (bu.trans
  (Tl BP))
 have allP:P.erase z⊆CS F:=by
  intro v hv
  rcases Bo.mp (Eh hv) with rfl|h
  ·exact Tl BP (bu (Bq _ _))
  rcases Bo.mp h with rfl|h
  ·exact Tl BQ (cw (Bq _ _))
  ·exact allQ h
 exact Tu CX hp hq diff fd ft allP allQ
lemma Tw {A:CM (CM V)} {P Q:CM V} {z:V}
  (CX:CT A) (hp:P∈A) (hq:Q∈A) (diff:P≠Q) (pz:z∈P)
  (qz:z∈Q) (sizeP:P.card=3) (sizeQ:Q.card=3) :
  ∃x∈P.erase z,x∉Q.erase z∧Ts ((A.erase P).erase Q) (insert x (Q.erase z)):=by
 have pc:=Au pz
 have qc:=Au qz
 obtain⟨x,y,ne,eq⟩:=Ar.mp (show (P.erase z).card=2 by omega)
 have xp:x∈P.erase z:=by simp[eq]
 have yp:y∈P.erase z:=by simp[eq]
 have one (v:V) (vn:v∉Q.erase z) (cv:P.erase z⊆insert v (Q.erase z)) :
   Ts ((A.erase P).erase Q) (insert v (Q.erase z)):=by
  by_contra no
  have Di:(insert v (Q.erase z)).card=3:=by rw[AA vn];omega
  have s:=CX.mono ((AU Q (A.erase P)).trans (AU P A))
  obtain⟨F,sub,DS,covers⟩:=Tt s Di no
  exact Tu CX hp hq diff sub DS (cv.trans covers)
   ((BN v _).trans covers)
 by_cases xq:x∈Q.erase z
 ·have yq:y∉Q.erase z:=by
   intro yy
   have sub:P.erase z⊆Q.erase z:=by rw[eq];exact AZ xq (BL.mpr yy)
   have e:=AS sub (by omega)
   exact diff ((AY pz).symm.trans (congrArg (insert z) e) |>.trans (AY qz))
  have sub:P.erase z⊆insert y (Q.erase z):=by
   rw[eq]
   exact AZ (Bp xq)
    (BL.mpr (Bq ..))
  exact⟨y,yp,yq,one y yq sub⟩
 by_cases yq:y∈Q.erase z
 ·have sub:P.erase z⊆insert x (Q.erase z):=by
   rw[eq]
   exact AZ (Bq ..)
    (BL.mpr (Bp yq))
  exact⟨x,xp,xq,one x xq sub⟩
 have sub:P.erase z⊆insert x (insert y (Q.erase z)):=by
  rw[eq]
  exact AZ (Bq ..)
   (BL.mpr (Bp (Bq ..)))
 exact (Tv CX hp hq diff qz sizeQ xq yq sub).elim
  (fun h↦⟨x,xp,xq,h⟩) (fun h↦⟨y,yp,yq,h⟩)
def Tx (A:CM (CM V)) (S:CM V):Prop :=
 ∃B⊆A,Tight B∧CS B=S
def CR (A:CM (CM V)) (S:CM V):Prop :=
 Tx A S∧ ∀T,Tx A T→ S⊆T→ S=T
lemma Ty {A:CM (CM V)} {S:CM V} (h:Tx A S) :
  ∃T,CR A T∧S⊆T:=by
 let choices:=A.powerset.filter (fun B↦Tight B∧S⊆CS B)
 have ne:choices.Nonempty:=by
  obtain⟨B,sub,DS,sup⟩:=h
  exact⟨B,Bl.mpr ⟨Bu.mpr sub,DS,sup.symm.subset⟩⟩
 obtain⟨B,b,maximal⟩:=Finset.exists_max_image choices (fun U↦(CS U).card) ne
 obtain⟨sub,DS,contains⟩:=Bl.mp b
 refine⟨CS B,⟨⟨B,Bu.mp sub,DS,rfl⟩,?_⟩,contains⟩
 rintro T ⟨C,sc,tc,rfl⟩ sup
 have mc:C∈choices:=Bl.mpr ⟨Bu.mpr sc,tc,contains.trans sup⟩
 exact AS sup (maximal C mc)
lemma Tz {A:CM (CM V)} (CX:CT A) {S T:CM V}
  (s:CR A S) (t:CR A T) (ne:S≠T):(S∩T).card≤1:=by
 by_contra bad
 obtain⟨B,subB,tightB,rfl⟩:=s.1
 obtain⟨C,subC,tightC,rfl⟩:=t.1
 have DS:=Tq CX subB subC tightB tightC (by omega)
 have tightSupport:Tx A (CS B∪CS C) :=
  ⟨B∪C,Cp subB subC,DS,To _ _⟩
 exact ne ((s.2 _ tightSupport BP).trans
  (t.2 _ tightSupport BQ).symm)
lemma TA {A B:CM (CM V)}
  (CX:CT A) (b:B⊆A) (DS:Tight B) :
  A.filter (fun T↦T⊆CS B)=B:=by
 apply Finset.Subset.antisymm _ (fun R hr↦Bl.mpr ⟨b hr,Tm hr⟩)
 intro R hr
 obtain⟨hR,Eh⟩:=Bl.mp hr
 by_contra nr
 have sub:=CX (insert R B) (AZ hR b) (Finset.insert_nonempty _ _)
 rw[AA nr,←Finset.singleton_union,To,Tn,
  Finset.union_eq_right.mpr Eh] at sub
 unfold Tight at DS
 omega
def degree (A:CM (CM V)) (v:V):ℕ:=(A.filter (v∈ ·)).card
lemma TB (A:CM (CM V)) (triples: ∀T∈A,T.card=3) :
  (∑ v∈CS A,degree A v)=3*A.card:=by
 have id (v:V):degree A v= ∑ T∈A,if v∈T then 1 else 0:=by
  rw[Finset.sum_boole]
  rfl
 simp only[id]
 rw[BU]
 have sum (T:CM V) (hT:T∈A):(∑ v∈CS A,if v∈T then 1 else 0)=3:=by
  rw[Finset.sum_boole,AV,Bd.mpr (Tm hT)]
  exact triples T hT
 rw[BV rfl sum]
 simp[Go]
lemma TC {A:CM (CM V)} (CX:CT A) (ne:A.Nonempty)
  (triples: ∀T∈A,T.card=3): ∃v∈CS A,1≤ degree A v∧degree A v≤2:=by
 by_contra no
 have g (v:V) (hv:v∈CS A):3≤ degree A v:=by
  obtain⟨T,ht,hx⟩:=Bj.mp hv
  have pos:0< degree A v:=AF.mpr ⟨T,Bl.mpr ⟨ht,hx⟩⟩
  have f: ¬degree A v≤2:=fun h↦no ⟨v,hv,pos,h⟩
  omega
 have m:=Cf g
 rw[TB A triples,BW,nsmul_eq_mul] at m
 change (CS A).card*3≤3*A.card at m
 have:=CX A (by rfl) ne
 omega
end Zc
namespace Du
open scoped BigOperators
variable {V A:Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
def TD (f:A→ V→ MvPolynomial V ℚ) (t:V→ ℚ):A→ V→ ℚ :=
 fun a v↦jr t (f a v)
lemma TE (f:V→ ℚ):(∑ v,f v•jx v 1)=f:=by
 funext v
 simp[EZ,FU,FT,smul_eq_mul]
lemma TF (L:(V→ ℚ) →ₗ[ℚ] (A→ ℚ)) (f:V→ MvPolynomial V ℚ)
  (t:V→ ℚ) (j:A) :
  jr t (∑ v,MvPolynomial.C (L (jx v 1) j)*f v) =
   L (fun v↦jr t (f v)) j:=by
 rw[←TE (fun v↦jr t (f v)),map_sum]
 simp[map_sum,map_mul,map_smul,EZ,mul_comm]
lemma TG {f:A→ V→ MvPolynomial V ℚ} {t₀:V→ ℚ}
  (h:LinearIndependent ℚ (TD f t₀)) :
  ∃P:MvPolynomial V ℚ,P≠0∧ ∀t,jr t P≠0 →
   LinearIndependent ℚ (TD f t):=by
 let F:=Fintype.linearCombination ℚ (TD f t₀)
 have inj:Et F:=(linearIndependent_iff_injective_fintypeLinearCombination).mp h
 obtain⟨L,inv⟩:=F.exists_leftInverse_of_injective (Fw.mpr inj)
 have basisEval (a:A):L (TD f t₀ a)=jx a 1:=by
  have h:=congrArg (fun w:(A→ ℚ) →ₗ[ℚ] (A→ ℚ)↦w (jx a 1)) inv
  simpa[F,Fintype.linearCombination_apply_single] using h
 let M:Matrix A A (MvPolynomial V ℚ):=fun a b ↦
  ∑ v,MvPolynomial.C (L (jx v 1) b)*f a v
 let P:=M.det
 have mat (t:V→ ℚ):M.map (jr t) =
   (fun a b↦L (TD f t a) b:Matrix A A ℚ):=by
  ext a b
  exact TF L (f a) t b
 have atWitness:M.map (jr t₀)=(1:Matrix A A ℚ):=by
  rw[mat]
  ext a b
  simp[basisEval,FT,Matrix.one_apply,eq_comm]
 refine⟨P,?_,?_⟩
 ·intro hz
  have val₀:=(jr t₀).map_zero
  rw[←hz,RingHom.map_det] at val₀
  change (M.map (jr t₀)).det=0 at val₀
  rw[atWitness,Matrix.det_one] at val₀
  exact one_ne_zero val₀
 ·intro t ht
  have he:(M.map (jr t)).det≠0:=by
   change ((jr t).mapMatrix M).det≠0
   rw[←RingHom.map_det]
   exact ht
  rw[mat] at he
  exact (Matrix.linearIndependent_rows_of_det_ne_zero he).of_comp L
lemma TH (P:CM (MvPolynomial V ℚ)) (hP: ∀p∈P,p≠0) :
  ∃t:V→ ℚ,Et t∧ ∀p∈P,jr t p≠0:=by
 let D:={ab:V×V // ab.1≠ab.2}
 let d (ab:D):=ju ab.val.1-(ju ab.val.2:MvPolynomial V ℚ)
 let Q:=(∏ ab:D,d ab)* ∏ p∈P,p
 have nz:Q≠0:=mul_ne_zero
  (BJ.mpr (fun ab _↦sub_ne_zero.mpr
   (fun e↦ab.property (MvPolynomial.X_injective e)))) (BJ.mpr hP)
 obtain⟨t,ht⟩: ∃t:V→ ℚ,jr t Q≠0:=by
  by_contra no
  apply nz
  apply MvPolynomial.funext
  intro t
  simpa only[map_zero] using (not_ne_iff.mp (fun bad↦no ⟨t,bad⟩))
 simp only[Q,map_mul,map_prod,mul_ne_zero_iff,BJ,BC,
  forall_const] at ht
 refine⟨t,?_,ht.2⟩
 intro a b e
 by_contra ne
 have hv:=ht.1 (⟨(a,b),ne⟩:D)
 simpa[d,e] using hv
end Du
namespace Aa
open scoped BigOperators
open Zd
variable {V:Type*} [Fintype V] [DecidableEq V]
def getPort (T:CM V) (Di:T.card=3) (i:Fin 3):V :=
 ((AT Di).symm i).val
lemma TI {T:CM V} (Di:T.card=3) :
  Et (getPort T Di):=by
 intro i j eq
 exact (AT Di).symm.injective (jA eq)
lemma TJ (T:CM V) (Di:T.card=3) :
  {getPort T Di 0,getPort T Di 1,getPort T Di 2}=T:=by
 ext v
 constructor
 ·intro h
  rcases (by simpa only[Bo,By] using h :
   v=getPort T Di 0∨v=getPort T Di 1∨v=getPort T Di 2) with rfl|rfl|rfl <;>
   exact ((AT Di).symm _).property
 ·intro h
  obtain⟨i,hi⟩:=(AT Di).symm.surjective ⟨v,h⟩
  have e:=congrArg Subtype.val hi
  change getPort T Di i=v at e
  fin_cases i<;>simp[←e]
def TK (t:V→ ℚ) (A:CM (CM V)) :
  Submodule ℚ (je ℚ (V→ ℚ)):=A.sup (CN t)
def TL (t:V→ ℚ) {A:CM (CM V)}
  (De: ∀T∈A,T.card=3) (T:A):je ℚ (V→ ℚ) :=
 let p:=getPort T.val (De T.val T.property)
 Tc t (p 0) (p 1) (p 2)
def TM (t:V→ ℚ) (T:CM V):Prop:= ∃i∈T,∃j∈T,t i≠t j
lemma TN {t:V→ ℚ} {a b c:V} (ab:a≠b) (ac:a≠c)
  (bc:b≠c) (two:TM t {a,b,c}) :
  jw ℚ {Tc t a b c}=CN t {a,b,c}:=by
 have nz:Tc t a b c≠0:=by
  intro zero
  have h₁:=congrArg (fun r:je ℚ (V→ ℚ)↦r (jx a 1)) zero
  have h₂:=congrArg (fun r:je ℚ (V→ ℚ)↦r (jx c 1)) zero
  have e₁:t b=t c:=sub_eq_zero.mp (by simpa[Tc,FT,ab.symm,ac.symm] using h₁)
  have e₂:t a=t b:=sub_eq_zero.mp (by simpa[Tc,FT,ac,bc] using h₂)
  obtain⟨i,hi,j,hj,ne⟩:=two
  have eq (v:V) (hv:v∈({a,b,c}:CM V)):t v=t c:=by
   rcases (by simpa only[Bo,By] using hv :
    v=a∨v=b∨v=c) with rfl|rfl|rfl
   ·exact e₂.trans e₁
   ·exact e₁
   ·rfl
  exact ne ((eq i hi).trans (eq j hj).symm)
 apply Cw ((CJ _ _).mpr
  (Td t a b c))
 obtain⟨i,hi,j,hj,ne⟩:=two
 rw[finrank_span_singleton nz,Tb ne hi hj]
 simp[ab,ac,bc]
lemma TO {t:V→ ℚ} {A:CM (CM V)} (De: ∀T∈A,T.card=3)
  (two: ∀T∈A,TM t T) :
  TK t A=jw ℚ (jp (TL t De)):=by
 have each (T:A):jw ℚ {TL t De T}=CN t T.val:=by
  let p:=getPort T.val (De T.val T.property)
  have e:({p 0,p 1,p 2}:CM V)=T.val:=TJ _ _
  have inj:=TI (De T.val T.property)
  change jw ℚ {Tc t (p 0) (p 1) (p 2)}=CN t T.val
  exact (TN (inj.ne (by decide:(0:Fin 3)≠1)) (inj.ne (by decide:(0:Fin 3)≠2))
   (inj.ne (by decide:(1:Fin 3)≠2)) (e.symm▸two T.val T.property)).trans (congrArg (CN t) e)
 apply le_antisymm
 ·apply Fb
  intro T ht
  rw[←each ⟨T,ht⟩]
  exact (CJ _ _).mpr (CK ⟨⟨T,ht⟩,rfl⟩)
 ·apply CI.mpr
  rintro _ ⟨T,rfl⟩
  apply (show CN t T.val≤ TK t A from Bi T.property)
  rw[←each T]
  exact CK (FG _)
def TP:je ℚ (V→ ℚ) →ₗ[ℚ] (V→ ℚ) where
 toFun r i:=r (jx i 1)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma TQ:Et (TP (V:=V)):=by
 intro r s e
 apply LinearMap.ext
 intro f
 have eq:(∑ i,f i•jx i 1)=f:=by
  funext i
  simp[EZ,FU,FT,smul_eq_mul]
 rw[←eq,map_sum,map_sum]
 simp only[map_smul]
 exact BV rfl (fun i _↦congrArg (fun z:ℚ↦f i•z) (congrFun e i))
def TR {A:CM (CM V)} (De: ∀T∈A,T.card=3) (T:A)
  (i:V):MvPolynomial V ℚ :=
 let p:=getPort T.val (De T.val T.property)
 (if i=p 0 then ju (p 1)-ju (p 2) else 0) +
  (if i=p 1 then ju (p 2)-ju (p 0) else 0) +
  (if i=p 2 then ju (p 0)-ju (p 1) else 0)
lemma TS (t:V→ ℚ) {A:CM (CM V)}
  (De: ∀T∈A,T.card=3) :
  Du.TD (TR De) t=TP∘TL t De:=by
 funext T i
 let p:=getPort T.val (De T.val T.property)
 change jr t ((if i=p 0 then _ else 0)+(if i=p 1 then _ else 0) +
  (if i=p 2 then _ else 0))=Tc t (p 0) (p 1) (p 2) (jx i 1)
 have term (j a b:V):jr t
   (if i=j then ju a-ju b else 0)=(t a-t b)*(jx i (1:ℚ):V→ ℚ) j:=by
  by_cases h:i=j
  ·subst j;simp
  ·have ne:j≠i:=fun e↦h e.symm
   simp[h,ne,FT]
 rw[map_add,map_add,term,term,term]
 simp[Tc,smul_eq_mul]<;>rfl
lemma TT {A:CM (CM V)} (De: ∀T∈A,T.card=3) {t₀:V→ ℚ}
  (atLeastTwo: ∀T∈A,TM t₀ T) (qg:Ak ℚ (TK t₀ A)=A.card) :
  ∃t:V→ ℚ,Et t∧Ak ℚ (TK t A)=A.card:=by
 have li:LinearIndependent ℚ (TL t₀ De):=by
  rw[linearIndependent_iff_card_eq_finrank_span,FF,←TO De atLeastTwo,
   FN,qg]
 have coords:=li.map' TP (Fw.mpr TQ)
 rw[←TS] at coords
 obtain⟨P,pn,hp⟩:=Du.TG coords
 obtain⟨t,inj,keep⟩:=Du.TH {P} (by
  intro q h;simpa using (fun eq:q=P↦eq.symm▸pn) (By.mp h))
 have kept:=hp t (keep P (Finset.mem_singleton_self _))
 rw[TS] at kept
 have newInd:LinearIndependent ℚ (TL t De):=kept.of_comp TP
 have two (T:CM V) (h:T∈A):TM t T:=by
  obtain⟨a,b,c,ne,_,_,rfl⟩:=Aq.mp (De T h)
  exact⟨a,by simp,b,by simp,inj.ne ne⟩
 refine⟨t,inj,?_⟩
 have card:=linearIndependent_iff_card_eq_finrank_span.mp newInd
 rw[FF,FN] at card
 rw[TO De two,←card]
lemma TU (t:V→ ℚ) (A:CM (CM V)) (T:CM V) :
  TK t (insert T A)=CN t T⊔TK t A:=Cl
def evalAt (f:V→ ℚ):je ℚ (V→ ℚ) →ₗ[ℚ] ℚ where
 toFun r:=r f
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma TV {t:V→ ℚ} {A:CM (CM V)} {f:V→ ℚ}
  (h: ∀T∈A,∀v∈T,f v=0):TK t A≤(evalAt f).ker:=by
 apply Fb
 intro T hT r hr
 exact Fx.mpr (UY hr (h T hT))
lemma TW {D:Submodule ℚ (je ℚ (V→ ℚ))} {f:V→ ℚ}
  {r:je ℚ (V→ ℚ)} (ann:D≤(evalAt f).ker) (ne:r f≠0) :
  Ak ℚ (D⊔jw ℚ {r}:Submodule ℚ (je ℚ (V→ ℚ)))=Ak ℚ D+1:=by
 apply Submodule.finrank_sup_span_singleton
 intro hr
 exact ne (Fx.mp (ann hr))
lemma TX (z x:V) (ne:z≠x) :
  (Ti z x).dualAnnihilator=jw ℚ
   {(jf z:(V→ ℚ) →ₗ[ℚ] ℚ)-jf x}:=by
 let r:je ℚ (V→ ℚ):=(jf z:(V→ ℚ) →ₗ[ℚ] ℚ)-jf x
 have eval:r (jx z (1:ℚ))=1:=by simp[r,FT,ne,ne.symm]
 apply le_antisymm
 ·intro d hd
  apply CF.mpr
  refine⟨d (jx z 1),?_⟩
  apply LinearMap.ext
  intro f
  let g:V→ ℚ:=f-(r f)•(jx z (1:ℚ):V→ ℚ)
  have kill:r g=0:=by simp[g,eval]
  have same:g∈Ti z x:=Fx.mpr kill
  have annih:=(CC _).mp hd _ same
  change d (f-(r f)•jx z 1)=0 at annih
  simp only[map_sub,map_smul,smul_eq_mul] at annih
  change d (jx z 1)*r f=d f
  linear_combination -annih
 ·apply (CJ _ _).mpr
  exact (CC _).mpr (fun _ h↦Fx.mp h)
lemma TY {t:V→ ℚ} (inj:Et t) {A:CM (CM V)}
  {z a b:V} (ab:a≠b) (az:a≠z) (bz:b≠z)
  (away: ∀T∈A,z∉T) :
  Ak ℚ (TK t (insert {a,b,z} A))=Ak ℚ (TK t A)+1:=by
 rw[TU,←Tf ab az bz (inj.ne ab),sup_comm]
 apply TW (f:=jx z 1) (TV (fun T hT v hv↦by
  have ne:v≠z:=fun e↦away T hT (e▸hv)
  simp[FT,ne]))
 simpa[Tc,FT,az,bz,az.symm,bz.symm] using sub_ne_zero.mpr (inj.ne ab)
lemma TZ (t:V→ ℚ) {A:CM (CM V)} {z x y c d:V}
  (xz:x≠z) (yz:y≠z) (cz:c≠z) (dz:d≠z) (ne:t y≠t x)
  (away: ∀T∈A,z∉T) :
  let t':=Function.update t z (t x)
  Ak ℚ (TK t' (insert {z,x,y} (insert {z,c,d} A))) =
   Ak ℚ (TK t (insert {x,c,d} A))+1:=by
 intro t'
 have same:TK t' A=TK t A:=Finset.sup_congr rfl fun T hT ↦
  Tg (fun v hv↦Ex (fun (e:v=z)↦away T hT (e▸hv)) ..)
 rw[TU,TU,←sup_assoc,Tk t xz yz cz dz ne,
  same,sup_assoc,←TU,TX z x xz.symm,sup_comm]
 apply TW (f:=jx z 1)
 ·apply TV
  intro T hT v hv
  have off:z∉T:=by
   rcases Bo.mp hT with rfl|h
   ·simp[xz.symm,cz.symm,dz.symm]
   ·exact away T h
  have ne:v≠z:=fun e↦off (e▸hv)
  simp[FT,ne]
 ·simp[FT,xz,xz.symm]
lemma Sa {t:V→ ℚ} (inj:Et t) (z x:V)
  {T:CM V} (Di:T.card=3):TM (Function.update t z (t x)) T:=by
 have card:1<(T.erase z).card:=by
  by_cases mem:z∈T
  ·have:=Au mem;omega
  ·simpa[Finset.erase_eq_of_notMem mem,Di]
 obtain⟨i,hi,j,hj,ne⟩:=BI.mp card
 refine⟨i,(Bk.mp hi).2,j,(Bk.mp hj).2,?_⟩
 rw[Ex (Bk.mp hi).1,Ex (Bk.mp hj).1]
 exact inj.ne ne
lemma Sb {A:CM (CM V)} (De: ∀T∈A,T.card=3)
  (CX:Zc.CT A) :
  ∃t:V→ ℚ,Et t∧Ak ℚ (TK t A)=A.card:=by
 by_cases empty:A= ∅
 ·obtain⟨t,inj,_⟩:=Du.TH (∅ :CM (MvPolynomial V ℚ)) (by simp)
  exact⟨t,inj,by rw[empty,TK,Ck,An,finrank_bot]⟩
 have nonempty:A.Nonempty:=Finset.nonempty_iff_ne_empty.mpr empty
 obtain⟨z,_,pos,Dl⟩:=Zc.TC CX nonempty De
 let I:=A.filter (z∈ ·)
 have low:1≤ I.card:=pos
 have high:I.card≤2:=Dl
 by_cases one:I.card=1
 ·obtain⟨P,hP⟩:=Ao.mp one
  have hPmem:P∈I:=by rw[hP];simp
  obtain⟨pA,pz⟩:=Bl.mp hPmem
  have psize:=De P pA
  have er:=Au pz
  obtain⟨a,b,ab,Dk⟩:=Ar.mp (show (P.erase z).card=2 by omega)
  have az:a≠z:=(Bk.mp (by rw[Dk];simp)).1
  have bz:b≠z:=(Bk.mp (by rw[Dk];simp)).1
  let D:=A.erase P
  have sub:D⊆A:=AU P A
  have away (T:CM V) (hT:T∈D):z∉T:=by
   intro hz
   have mem:T∈I:=Bl.mpr ⟨sub hT,hz⟩
   rw[hP,By] at mem
   exact (Bk.mp hT).1 mem
  obtain⟨t,inj,qg⟩:=Sb (A:=D) (fun T h↦De T (sub h)) (CX.mono sub)
  have eP:P={a,b,z}:=by rw[←AY pz,Dk];ext v;simp[or_comm,or_left_comm]
  have eA:A=insert ({a,b,z}:CM V) D:=by rw[←eP];exact (AY pA).symm
  refine⟨t,inj,?_⟩
  rw[eA,TY inj ab az bz away,qg,←eP,
   AA (by simp[D])]
 ·have c:I.card=2:=by omega
  obtain⟨P,Q,neq,Dk⟩:=Ar.mp c
  have pI:P∈I:=by rw[Dk];simp
  have qI:Q∈I:=by rw[Dk];simp
  obtain⟨pA,pz⟩:=Bl.mp pI
  obtain⟨qA,qz⟩:=Bl.mp qI
  let D:=(A.erase P).erase Q
  have sub:D⊆A:=(AU Q (A.erase P)).trans (AU P A)
  have away (T:CM V) (hT:T∈D):z∉T:=by
   intro hz
   have mem:T∈I:=Bl.mpr ⟨sub hT,hz⟩
   rw[Dk] at mem
   have nQ:=(Bk.mp hT).1
   have nP:=(Bk.mp (Bk.mp hT).2).1
   simpa[nQ,nP] using mem
  obtain⟨x,xp,uq,allow⟩:=Zc.Tw CX pA qA neq pz qz
   (De P pA) (De Q qA)
  let U:=insert x (Q.erase z)
  let A':=insert U D
  have ph:=Au pz
  have qh:=Au qz
  have px:=Au xp
  obtain⟨y,ey⟩:=Ao.mp (show ((P.erase z).erase x).card=1 by
   rw[De P pA] at ph
   omega)
  obtain⟨c,d,_,eqcd⟩:=Ar.mp (show (Q.erase z).card=2 by
   rw[De Q qA] at qh
   omega)
  have yp:y∈(P.erase z).erase x:=by rw[ey];simp
  have cz:c≠z:=(Bk.mp (by rw[eqcd];simp)).1
  have dz:d≠z:=(Bk.mp (by rw[eqcd];simp)).1
  have xz:=(Bk.mp xp).1
  have yz:=(Bk.mp (Bk.mp yp).2).1
  have yx:=(Bk.mp yp).1
  have eP:P={z,x,y}:=by rw[←AY pz,←AY xp,ey]
  have eQ:Q={z,c,d}:=by rw[←AY qz,eqcd]
  have eU:U={x,c,d}:=by dsimp[U];rw[eqcd]
  have sU:U.card=3:=by
   change (insert x (Q.erase z)).card=3
   rw[AA uq]
   rw[De Q qA] at qh
   omega
  have cD:D.card+2=A.card:=by
   have h₁:=Au pA
   have h₂:=Au (Bk.mpr ⟨neq.symm,qA⟩)
   change D.card+1=(A.erase P).card at h₂
   omega
  have cNew:A'.card=D.card+1:=AA allow.1
  have sa' (T:CM V) (h:T∈A'):T.card=3 :=
   (Bo.mp h).elim (fun e↦by rw[e];exact sU) (fun e↦De T (sub e))
  obtain⟨t,inj,qg⟩:=Sb (A:=A') sa' allow.2
  have Ed:A=insert P (insert Q D):=by
   rw[show insert Q D=A.erase P from AY (Bk.mpr ⟨neq.symm,qA⟩)]
   exact (AY pA).symm
  let t':=Function.update t z (t x)
  have rA:Ak ℚ (TK t' A)=A.card:=by
   rw[Ed,eP,eQ,TZ t xz yz cz dz (inj.ne yx) away]
   rw[←eU]
   change Ak ℚ (TK t A')+1=_
   rw[qg]
   have hc:(insert P (insert Q D)).card=A.card:=congrArg EW Ed.symm
   rw[←eP,←eQ,hc]
   omega
  exact TT De (fun _ h↦Sa inj z x (De _ h)) rA
termination_by A.card
decreasing_by
 ·exact Finset.card_erase_lt_of_mem pA
 ·change A'.card< A.card
  omega
lemma Sc {t:V→ ℚ} (inj:Et t)
  {T:CM V} (Di:T.card=3):TM t T:=by
 obtain⟨a,b,c,ne,_,_,rfl⟩:=Aq.mp Di
 exact⟨a,by simp,b,by simp,inj.ne ne⟩
lemma Sd {A:CM (CM V)} (De: ∀T∈A,T.card=3)
  (CX:Zc.CT A) :
  ∃P:MvPolynomial V ℚ,P≠0∧ ∀t:V→ ℚ,Et t→ jr t P≠0 →
   Ak ℚ (TK t A)=A.card:=by
 obtain⟨t₀,lab,qg⟩:=Sb De CX
 have li:LinearIndependent ℚ (TL t₀ De):=by
  rw[linearIndependent_iff_card_eq_finrank_span,FF,
   ←TO De (fun _ ht↦Sc lab (De _ ht)),FN,qg]
 have coords:=li.map' TP (Fw.mpr TQ)
 rw[←TS] at coords
 obtain⟨P,pn,hp⟩:=Du.TG coords
 refine⟨P,pn,fun t inj ht↦ ?_⟩
 have ind:=hp t ht
 rw[TS] at ind
 have card:=linearIndependent_iff_card_eq_finrank_span.mp (ind.of_comp TP)
 rw[FF,FN] at card
 rw[TO De (fun _ h↦Sc inj (De _ h)),←card]
lemma Se (extras:CM (MvPolynomial V ℚ)) (nonzero: ∀p∈extras,p≠0) :
  ∃t:V→ ℚ,Et t∧(∀p∈extras,jr t p≠0) ∧
   ∀A:CM (CM V),(∀T∈A,T.card=3)→ Zc.CT A →
    Ak ℚ (TK t A)=A.card:=by
 let D:={A:CM (CM V) // (∀T∈A,T.card=3)∧Zc.CT A}
 let P (A:D):MvPolynomial V ℚ:=(Sd A.property.1 A.property.2).choose
 have cert (A:D):=(Sd A.property.1 A.property.2).choose_spec
 let all:=extras∪jd.image P
 have all_nz: ∀p∈all,p≠0:=by
  intro p h
  rcases Bz.mp h with a|b
  ·exact nonzero p a
  ·obtain⟨A,_,rfl⟩:=Bm.mp b
   exact (cert A).1
 obtain⟨t,inj,ht⟩:=Du.TH all all_nz
 refine⟨t,inj,fun p h↦ht p (BA _ h),fun A De CX↦ ?_⟩
 let a:D:=⟨A,De,CX⟩
 exact (cert a).2 t inj (ht (P a) (BB _ (Bn _ (BC _))))
lemma Sf {t:V→ ℚ} (inj:Et t) {A:CM (CM V)}
  (De: ∀T∈A,T.card=3) (qg:Ak ℚ (TK t A)=A.card) :
  Zc.CT A:=by
 have li:LinearIndependent ℚ (TL t De):=by
  rw[linearIndependent_iff_card_eq_finrank_span,FF,
   ←TO De (fun _ ht↦Sc inj (De _ ht)),FN,qg]
 intro B sub nb
 let emb:B↪A:=⟨fun T↦⟨T.val,sub T.property⟩,
  fun _ _ eq↦jA (congrArg (fun T:A↦T.val) eq)⟩
 have liB:LinearIndependent ℚ (TL t (fun T h↦De T (sub h))):=li.comp emb emb.injective
 have dimB:=(linearIndependent_iff_card_eq_finrank_span.mp liB).symm
 rw[FF,FN,←TO _ (fun _ h↦Sc inj (De _ (sub h)))] at dimB
 have supportBound:TK t B≤ CN t (Zc.CS B) :=
  Fb (fun _ h↦UX t (Zc.Tm h))
 obtain⟨T,hT⟩:=nb
 obtain⟨a,b,c,ab,_,_,eq⟩:=Aq.mp (De T (sub hT))
 have portA:a∈Zc.CS B:=Zc.Tm hT (by simp[eq])
 have portB:b∈Zc.CS B:=Zc.Tm hT (by simp[eq])
 have le:=Cz supportBound
 rw[dimB,Tb (inj.ne ab) portA portB] at le
 have Di:=AB (Zc.Tm hT)
 rw[De T (sub hT)] at Di
 omega
def CQ (t:V→ ℚ):Prop :=
 ∀A:CM (CM V),(∀T∈A,T.card=3)→ Zc.CT A →
  Ak ℚ (TK t A)=A.card
lemma Sg {t:V→ ℚ} (inj:Et t) (A:CM (CM V))
  (De: ∀T∈A,T.card=3) :
  ∃B,B⊆A∧Zc.CT B∧TK t B=TK t A:=by
 have base :
   ∃B,B⊆A∧Ak ℚ (TK t B)=B.card∧TK t B=TK t A:=by
  induction A using EY with
  | empty =>
   refine⟨∅,le_rfl,?_,rfl⟩
   rw[TK,Ck,An,finrank_bot]
  | @insert P A notMem ih =>
   have asize (T:CM V) (mem:T∈A):T.card=3:=De T (Bp mem)
   obtain⟨B,sub,qg,eq⟩:=ih asize
   rw[TU,←eq]
   by_cases le:CN t P≤ TK t B
   ·exact⟨B,sub.trans (BN _ _),qg,(sup_eq_right.mpr le).symm⟩
   have psize:=De P (Bq _ _)
   obtain⟨a,ha,b,hb,ne⟩:=BI.mp (show 1< P.card by omega)
   have one:Ak ℚ (CN t P)=1:=by rw[Tb (inj.ne ne) ha hb,psize]
   have infZero:Ak ℚ (CN t P⊓TK t B:Submodule ℚ _)=0:=by
    have limit:=Cz (inf_le_left:CN t P⊓TK t B≤ CN t P)
    by_contra nz
    have dim:Ak ℚ (CN t P⊓TK t B:Submodule ℚ _) =
      Ak ℚ (CN t P):=by omega
    have same:=Cw inf_le_left dim
    exact le (inf_eq_left.mp same)
   have sum:=CA (CN t P) (TK t B)
   rw[infZero,add_zero,one,qg] at sum
   refine⟨insert P B,AZ (Bq _ _)
    (sub.trans (BN _ _)),?_,TU ..⟩
   rw[TU,AA (fun h↦notMem (sub h)),sum,Gh]
 obtain⟨B,sub,qg,eq⟩:=base
 exact⟨B,sub,Sf inj (fun T h↦De T (sub h)) qg,eq⟩
lemma Sh {t:V→ ℚ} (inj:Et t) (gen:CQ t)
  {B:CM (CM V)} (De: ∀T∈B,T.card=3) (CX:Zc.CT B)
  (DS:Zc.Tight B):TK t B=CN t (Zc.CS B):=by
 apply Cw
  (Fb (fun _ h↦UX t (Zc.Tm h)))
 have ge:1<(Zc.CS B).card:=by unfold Zc.Tight at DS;omega
 obtain⟨a,ha,b,hb,ne⟩:=BI.mp ge
 change Ak ℚ (TK t B)=Ak ℚ (CN t (Zc.CS B))
 rw[gen B De CX,Tb (inj.ne ne) ha hb]
 unfold Zc.Tight at DS
 omega
lemma Si {t:V→ ℚ} (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  {T:CM V} (Di:T.card=3) (dep:CN t T≤ TK t A) :
  ∃S,Zc.CR A S∧T⊆S:=by
 have no: ¬Zc.Ts A T:=by
  intro adm
  obtain⟨hmem,hs⟩:=adm
  have ht (R:CM V) (h:R∈insert T A):R.card=3 :=
   (Bo.mp h).elim (fun e↦by rw[e];exact Di) (De R)
  have qg:=gen (insert T A) ht hs
  rw[TU,sup_eq_right.mpr dep,gen A De CX,
   AA hmem] at qg
  omega
 obtain⟨B,sub,DS,Eh⟩:=Zc.Tt CX Di no
 obtain⟨S,maximal,hs⟩:=Zc.Ty (S:=Zc.CS B)
  ⟨B,sub,DS,rfl⟩
 exact⟨S,maximal,Eh.trans hs⟩
lemma Sj {t:V→ ℚ} (gen:CQ t) {A:CM (CM V)}
  (De: ∀T∈A,T.card=3) (CX:Zc.CT A) {S:CM V}
  (Di:3≤ S.card) (dep:CN t S≤ TK t A) :
  ∃B,Zc.CR A B∧S⊆B:=by
 obtain⟨a,ha,b,hb,ab⟩:=BI.mp (show 1< S.card by omega)
 have eraseA:=Au ha
 have bErase:b∈S.erase a:=Bk.mpr ⟨ab.symm,hb⟩
 have eraseB:=Au bErase
 obtain⟨c,hc⟩:=AF.mp (show 0<((S.erase a).erase b).card by omega)
 have ac:a≠c:=(Bk.mp (Bk.mp hc).2).1.symm
 have bc:b≠c:=(Bk.mp hc).1.symm
 have hcS:=(Bk.mp (Bk.mp hc).2).2
 have one (v:V) (hv:v∈S) (av:a≠v) (bv:b≠v) :
   ∃B,Zc.CR A B∧({a,b,v}:CM V)⊆B:=by
  have hsub:({a,b,v}:CM V)⊆S :=
   AZ ha (AZ hb (BL.mpr hv))
  exact Si gen De CX (by simp[ab,av,bv]) ((UX t hsub).trans dep)
 obtain⟨B,hb',hB⟩:=one c hcS ac bc
 have aB:a∈B:=hB (by simp)
 have bB:b∈B:=hB (by simp)
 refine⟨B,hb',fun v hv↦ ?_⟩
 by_cases va:v=a
 ·simpa only[va] using aB
 by_cases vb:v=b
 ·simpa only[vb] using bB
 obtain⟨C,hC,come⟩:=one v hv (Ne.symm va) (Ne.symm vb)
 have inter:({a,b}:CM V)⊆B∩C:=AZ
  (Br.mpr ⟨aB,come (by simp)⟩)
  (BL.mpr (Br.mpr ⟨bB,come (by simp)⟩))
 have card:=AB inter
 have two:({a,b}:CM V).card=2:=by simp[ab]
 have e:B=C:=by
  by_contra no
  have DX:=Zc.Tz CX hb' hC no
  omega
 rw[e]
 exact come (by simp)
lemma Sk {t:V→ ℚ} (inj:Et t) (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  {B:CM V} (Dd:Zc.CR A B) :
  TK t (A.filter (fun T↦T⊆B))=CN t B:=by
 obtain⟨F,sub,ht,rfl⟩:=Dd.1
 rw[Zc.TA CX sub ht]
 exact Sh inj gen (fun _ h↦De _ (sub h)) (CX.mono sub) ht
lemma Sl {t:V→ ℚ} (gen:CQ t) {A B C:CM (CM V)}
  (De: ∀T∈A,T.card=3) (CX:Zc.CT A) (hb:B⊆A) (hc:C⊆A)
  (dis:Disjoint B C):Disjoint (TK t B) (TK t C):=by
 have rb:=gen B (fun _ h↦De _ (hb h)) (CX.mono hb)
 have rc:=gen C (fun _ h↦De _ (hc h)) (CX.mono hc)
 have sub:=Cp hb hc
 have ru:=gen (B∪C) (fun _ h↦De _ (sub h)) (CX.mono sub)
 change Ak ℚ ((B∪C).sup (CN t):Submodule ℚ (je ℚ (V→ ℚ)))=_ at ru
 rw[Finset.sup_union,AN dis] at ru
 change Ak ℚ (TK t B⊔TK t C:Submodule ℚ _)=_ at ru
 have dim:=CA (TK t B) (TK t C)
 have zero:Ak ℚ (TK t B⊓TK t C:Submodule ℚ _)=0:=by omega
 exact disjoint_iff_inf_le.mpr (Cx.mp zero).le
lemma Sm {t:V→ ℚ} (inj:Et t) (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  {B:CM V} (Dd:Zc.CR A B) :
  Disjoint (CN t B) (TK t (A.filter (fun T↦ ¬T⊆B))):=by
 rw[←Sk inj gen De CX Dd]
 apply Sl gen De CX (AW _ _) (AW _ _)
 exact AQ.mpr fun T h g↦(Bl.mp g).2 (Bl.mp h).2
lemma Sn {t:V→ ℚ} (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  {B T:CM V} (Dd:Zc.CR A B) (sub:B⊆T) (dep:CN t T≤ TK t A) :
  B=T:=by
 obtain⟨F,hf,DS,Eh⟩:=Dd.1
 have fn:F.Nonempty:=by
  by_contra h
  rw[BG.mp h] at DS
  simp[Zc.Tight,Zc.CS] at DS
 obtain⟨P,hp⟩:=fn
 have pB:P⊆B:=Eh▸Zc.Tm hp
 have pcard:=De P (hf hp)
 have three:3≤ B.card:=pcard▸AB pB
 obtain⟨U,hU,u⟩:=Sj gen De CX (three.trans (AB sub)) dep
 have eq:B=U:=by
  by_contra no
  have DX:=Zc.Tz CX Dd hU no
  have lo:=AB (BO (Finset.Subset.refl B) (sub.trans u))
  omega
 exact AS sub (AB (eq.symm▸u))
lemma So {t:V→ ℚ} (inj:Et t) (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  {B:CM V} (Dd:Zc.CR A B) {a b w:V}
  (ha:a∈B) (hb:b∈B) (ab:a≠b) (row:Tc t a b w∈TK t A):w∈B:=by
 by_contra Dj
 have sub:CN t B≤ TK t A:=by
  rw[←Sk inj gen De CX Dd]
  exact Cm (AW _ _)
 have dep:=Th inj ha hb ab Dj sub row
 have eq:=Sn gen De CX Dd (BN w B) dep
 exact Dj (eq.symm▸Bq w B)
lemma Sp {t:V→ ℚ} (inj:Et t) (gen:CQ t)
  {A:CM (CM V)} (De: ∀T∈A,T.card=3) (CX:Zc.CT A)
  (B:CM (CM V)) (blocks: ∀C∈B,Zc.CR A C) :
  Ak ℚ (B.sup (CN t):Submodule ℚ (je ℚ (V→ ℚ))) =
   ∑ C∈B,(C.card-2):=by
 induction B using EY with
 | empty => rw[Ck,BX,finrank_bot]
 | @insert C B Ef ih =>
  have bC:=blocks C (Bq _ _)
  have bs (U:CM V) (mem:U∈B):=blocks U (Bp mem)
  let Dj:=A.filter (fun T↦ ¬T⊆C)
  have ext:B.sup (CN t)≤ TK t Dj:=by
   apply Fb
   intro U mem
   rw[←Sk inj gen De CX (bs U mem)]
   apply Cm
   intro T h
   obtain⟨hA,cov⟩:=Bl.mp h
   refine Bl.mpr ⟨hA,fun bad↦ ?_⟩
   have DX:=Zc.Tz CX (bs U mem) bC
    (fun eq↦Ef (eq▸mem))
   have low:=AB (BO cov bad)
   have ts:=De T hA
   omega
  have dis:=(Sm inj gen De CX bC).mono_right ext
  have qg:=CA (CN t C) (B.sup (CN t))
  rw[dis.eq_bot,finrank_bot,add_zero,ih bs] at qg
  have c2:1< C.card:=by
   obtain⟨F,_,DS,eq⟩:=bC.1
   rw[←eq]
   unfold Zc.Tight at DS
   omega
  obtain⟨a,ha,b,hb,ab⟩:=BI.mp c2
  rw[Cl,Ce Ef,qg,Tb (inj.ne ab) ha hb]
end Aa
namespace LI
def Zb {n:ℕ} (p:Fin 4↪Fin n):CM (Fin n) :=
 jd.image p
lemma Sq {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  CZ p=Zd.CN Ad (Zb p):=by
 have eq:(CZ p).dualCoannihilator=Zd.DQ Ad (Zb p):=by
  ext f
  rw[XZ,Zd.UW]
  constructor
  ·rintro⟨a,b,e⟩
   refine⟨a,b,fun v hv↦ ?_⟩
   obtain⟨i,_,rfl⟩:=Bm.mp hv
   exact e i
  ·rintro⟨a,b,e⟩
   exact⟨a,b,fun i↦e _ (Bn _ (BC _))⟩
 rw[←FD (W:=CZ p)]
 exact congrArg Submodule.dualAnnihilator eq
def Sr {n:ℕ} (p:Fin 4↪Fin n):CM (CM (Fin n)) :=
 {{p 0,p 1,p 2},{p 0,p 1,p 3}}
lemma Ss {n:ℕ} (p:Fin 4↪Fin n) {T:CM (Fin n)}
  (mem:T∈Sr p):T.card=3:=by
 rcases Bo.mp mem with rfl|mem
 ·exact Aq.mpr ⟨p 0,p 1,p 2,p.injective.ne (by decide),
   p.injective.ne (by decide),p.injective.ne (by decide),rfl⟩
 ·obtain rfl:=By.mp mem
  exact Aq.mpr ⟨p 0,p 1,p 3,p.injective.ne (by decide),
   p.injective.ne (by decide),p.injective.ne (by decide),rfl⟩
lemma St {n:ℕ} [Ze n] (p:Fin 4↪Fin n) :
  CZ p=Aa.TK Ad (Sr p):=by
 have e:Zb p={p 0,p 1,p 2}∪{p 0,p 1,p 3}:=by
  ext v
  rw[Zb,Bm]
  constructor
  ·rintro⟨i,_,rfl⟩
   fin_cases i<;>simp
  ·simp only[Bz,Bo,By]
   rintro ((rfl|rfl|rfl) | (rfl|rfl|rfl))
   all_goals exact⟨_,BC _,rfl⟩
 rw[Sq,e,Zd.Ta (Xb n)
  (u:=p 0) (v:=p 1) (p.injective.ne (by decide)) (by simp) (by simp)]
 simp[Aa.TK,Sr]
def Su {n:ℕ}:List (Za n)→ CM (CM (Fin n))
 | [] => ∅
 | P::DB => Sr P.Zi∪Su DB
lemma Sv {n:ℕ} (L:List (Za n)) :
  ∀T∈Su L,T.card=3:=by
 induction L with
 | nil => simp[Su]
 | cons P L ih =>
  intro T mem
  exact (Bz.mp mem).elim (Ss P.Zi) (ih T)
lemma Sw {n:ℕ} [Ze n] (L:List (Za n)) :
  We L=Aa.TK Ad (Su L):=by
 induction L with
 | nil => simp[We,Aa.TK,Su]
 | cons P L ih =>
  simp only[We,Za.CN,St,ih,
   Su,Aa.TK,Finset.sup_union]
lemma Sx {n:ℕ} {L:List (Za n)} {T:CM (Fin n)} :
  T∈Su L↔ ∃P∈L,T∈Sr P.Zi:=by
 induction L with
 | nil => simp[Su]
 | cons P L ih => simp[Su,ih]
lemma Sy {n:ℕ} {p:Fin 4↪Fin n} {T:CM (Fin n)}
  (mem:T∈Sr p):T⊆Zb p:=by
 rcases Bo.mp mem with rfl|mem
 ·apply AZ (Bn _ (BC _))
  apply AZ (Bn _ (BC _))
  exact BL.mpr (Bn _ (BC _))
 ·obtain rfl:=By.mp mem
  apply AZ (Bn _ (BC _))
  apply AZ (Bn _ (BC _))
  exact BL.mpr (Bn _ (BC _))
lemma Sz {n:ℕ} (p:Fin 4↪Fin n):(Sr p).card=2:=by
 have e:({p 0,p 1,p 2}:CM (Fin n))∉({ {p 0,p 1,p 3} }:CM (CM (Fin n))):=by
  intro mem
  have test:p 2∈({p 0,p 1,p 3}:CM (Fin n)):=By.mp mem▸(by simp)
  have ne: ¬((2:Fin 4)=0∨(2:Fin 4)=1∨(2:Fin 4)=3):=by decide
  exact ne (by simpa only[Bo,By,p.injective.eq_iff] using test)
 rw[Sr,AA e,AK]
lemma SA {n:ℕ} (p:Fin 4↪Fin n):(Zb p).card=4:=by
 rw[Zb,Ay _ p.injective,AO,FO]
lemma SB {n:ℕ} (L:List (Za n)) :
  (Su L).card≤2*L.length:=by
 induction L with
 | nil => simp[Su]
 | cons P L ih =>
  have DX:=AM (Sr P.Zi) (Su L)
  rw[Sz] at DX
  rw[Su,EC]
  omega
lemma SC {n:ℕ} [Ze n]
  (gen:Aa.CQ (Ad (n:=n))) (L:List (Za n))
  (CY:Ak ℚ (We L)=2*L.length) :
  Zc.CT (Su L)∧(Su L).card=2*L.length:=by
 let A:=Su L
 obtain⟨B,sub,CX,eq⟩ :=
  Aa.Sg (Xb n) A (Sv L)
 have qg:=gen B (fun T h↦Sv L T (sub h)) CX
 rw[Sw,←eq,qg] at CY
 have DX:=SB L
 change A.card≤2*L.length at DX
 have identity:B=A:=AS sub (by change A.card≤ B.card;omega)
 change Zc.CT A∧A.card=2*L.length
 rw[←identity]
 exact⟨CX,CY⟩
lemma SD {n:ℕ} (L:List (Za n))
  (p:Za n→ Bool) (CY:(Su L).card=2*L.length) :
  (Su (L.filter p)).card=2*(L.filter p).length:=by
 induction L with
 | nil => simp[Su]
 | cons P L ih =>
  have split:=AL (Sr P.Zi) (Su L)
  have DX:=SB L
  change (Su (P::L)).card+_=_ at split
  rw[CY,EC,Sz] at split
  have DB:(Su L).card=2*L.length:=by omega
  have emp:((Sr P.Zi)∩Su L).card=0:=by omega
  have dis:Disjoint (Sr P.Zi) (Su L) :=
   AP.mpr (At.mp emp)
  have sub:Su (L.filter p)⊆Su L:=by
   intro T h
   obtain⟨Q,hQ,hr⟩:=Sx.mp h
   exact Sx.mpr ⟨Q,(EJ.mp hQ).1,hr⟩
  by_cases hp:p P=true
  ·simp only[Ez,hp,if_true,Su,EC]
   rw[AN (dis.mono_right sub),Sz,ih DB]
   omega
  ·simpa[Ez,hp] using ih DB
lemma SE {n:ℕ} [Ze n]
  (gen:Aa.CQ (Ad (n:=n))) {L:List (Za n)}
  (CX:Zc.CT (Su L)) {B:CM (Fin n)}
  (Dd:Zc.CR (Su L) B) {P:Za n} (mem:P∈L)
  {T:CM (Fin n)} (tr:T∈Sr P.Zi) (Df:T⊆B) :
  Zb P.Zi⊆B:=by
 have sidesub:Sr P.Zi⊆Su L :=
  fun _ h↦Sx.mpr ⟨P,mem,h⟩
 have dep:Zd.CN Ad (Zb P.Zi) ≤
   Aa.TK Ad (Su L):=by
  rw[←Sq,St]
  exact Cm sidesub
 obtain⟨B',block',ports⟩:=Aa.Sj gen
  (Sv L) CX (by rw[SA];decide) dep
 have DR:=AB (BO Df ((Sy tr).trans ports))
 have tc:=Ss _ tr
 have same:B=B':=by
  by_contra ne
  have Dg:=Zc.Tz CX Dd block' ne
  omega
 exact same.symm▸ports
lemma SF {n:ℕ} [Ze n]
  (gen:Aa.CQ (Ad (n:=n))) (L:List (Za n))
  (CY:Ak ℚ (We L)=2*L.length)
  {B:CM (Fin n)} (Dd:Zc.CR (Su L) B) :
  B.card=2*(L.filter (fun P↦decide (Zb P.Zi⊆B))).length+2:=by
 obtain⟨CX,card⟩:=SC gen L CY
 let p (P:Za n):=decide (Zb P.Zi⊆B)
 have f_eq:(Su L).filter (fun T↦T⊆B)=Su (L.filter p):=by
  ext T
  simp only[Bl,Sx,EJ,p,decide_eq_true_eq]
  constructor
  ·rintro⟨⟨P,mem,tr⟩,Df⟩
   exact⟨P,⟨mem,SE gen CX Dd mem tr Df⟩,tr⟩
  ·rintro⟨P,⟨mem,Df⟩,tr⟩
   exact⟨⟨P,mem,tr⟩,(Sy tr).trans Df⟩
 obtain⟨F,sub,DS,eq⟩:=Dd.1
 have exactSub:=Zc.TA CX sub DS
 have Di:=SD L p card
 rw[←f_eq,←eq,exactSub] at Di
 unfold Zc.Tight at DS
 calc
  B.card=(Zc.CS F).card:=congrArg EW eq.symm
  _=F.card+2:=DS.symm
  _=2*(L.filter p).length+2:=by rw[Di]
lemma SG (n:ℕ) :
  ∃t:CU n,Et t∧Vt t∧ 
   Aa.CQ t:=by
 let C:={v:(Fin 4↪Fin n)×(Fin 4↪Fin n) // ∀i j,v.1 i≠v.2 j}
 letI:Fintype C:=FQ C
 let c (v:C):=Vq v.val.1 v.val.2
 have nonzero: ∀p∈jd.image c,p≠0:=by
  intro p h
  obtain⟨v,_,rfl⟩:=Bm.mp h
  exact Vs v.val.1 v.val.2 v.property
 obtain⟨t,inj,nev,gen⟩:=Aa.Se _ nonzero
 refine⟨t,inj,?_,gen⟩
 intro p q dis
 have mem:=Bn c (BC (⟨(p,q),dis⟩:C))
 simpa[c,Vr] using nev _ mem
end LI
namespace LI
def SH {n:ℕ} [Ze n] (G:CL (Fin n)) :
  Submodule ℚ (CU n) :=
 jw ℚ {f | ∃w:VE G,f=w.val.1.1∨f=w.val.1.2}
lemma SI {n Zg:ℕ} [Ze n]
  (gen:Vt (Ad (n:=n))) {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1)) :
  SH (Zh i)≤(We (Vi W i)).dualCoannihilator:=by
 apply CI.mpr
 rintro f ⟨w,h|h⟩<;>subst f
 ·exact (VU gen W i w).1
 ·exact (VU gen W i w).2
lemma SJ {n:ℕ} [Ze n] (G:CL (Fin n)) :
  (skewRead G).range≤ SH G:=by
 rintro f ⟨w,rfl⟩
 change w.1.val.1.2-w.2.val.1.1∈SH G
 exact Ge _ (CK ⟨w.1,Or.inr rfl⟩)
  (CK ⟨w.2,Or.inl rfl⟩)
lemma SK {n Zg:ℕ} [Ze n] (hn:5≤ n)
  (gen:Vt (Ad (n:=n))) {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1))
  (sat:GB (Zh i))
  (dim:Ak ℚ (We (Vi W i)).dualCoannihilator+6 =
   2*(Ak ℚ (VI 1 (Zh i))+Ak ℚ (VI (-1) (Zh i)))) :
  SH (Zh i)=(We (Vi W i)).dualCoannihilator:=by
 have sub:=SI gen W i
 have le₁:=Cz sub
 have le₂:=Cz (SJ (Zh i))
 have qg:=UQ (Zh i)
 rw[UR hn _ sat] at qg
 exact Cw sub (by omega)
def SL {n:ℕ} (G:CL (Fin n)) (B:CM (Fin n)) :
  CM (Fin n):=by
 exact jd.filter (fun v↦ ∃a∈B,∃b∈B,a≠b∧G.Adj a v∧G.Adj b v)
lemma SM {n:ℕ} {G:CL (Fin n)} {B:CM (Fin n)} {v:Fin n} :
  v∈SL G B↔ ∃a∈B,∃b∈B,a≠b∧G.Adj a v∧G.Adj b v:=by
 simp[SL]
lemma SN {n:ℕ} {G:CL (Fin n)} {B:CM (Fin n)}
  (P:Za n) (Ag:P.Ag G) (old:Zb P.Zi⊆B) :
  Zb P.Zj⊆SL G B:=by
 intro v hv
 obtain⟨i,_,rfl⟩:=Bm.mp hv
 have avail: ∀i:Fin 4,∃a b:Fin 4,a≠b∧a≠i∧b≠i:=by decide
 obtain⟨a,b,ab,ai,bi⟩:=avail i
 exact SM.mpr ⟨P.Zi a,old (Bn _ (BC _)),
  P.Zi b,old (Bn _ (BC _)),P.Zi.injective.ne ab,
  Ag a i ai,Ag b i bi⟩
lemma SO {n:ℕ} [Ze n] (D:qn n) (B:CM (Fin n)) :
  Zd.CN Ad B≤ D↔D.dualCoannihilator≤ Zd.DQ Ad B:=by
 unfold Zd.CN
 constructor
 ·intro h
  have inc:=Submodule.dualCoannihilator_anti h
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at inc
 ·intro h
  have inc:=Submodule.dualAnnihilator_anti h
  rwa [FD] at inc
lemma SP {n:ℕ} [Ze n] {G:CL (Fin n)}
  {B:CM (Fin n)} (w:VE G)
  (h₀:w.val.1.1∈Zd.DQ Ad B) (h₁:w.val.1.2∈Zd.DQ Ad B) :
  w.val.2.1∈Zd.DQ Ad (SL G B) ∧
   w.val.2.2∈Zd.DQ Ad (SL G B):=by
 obtain⟨a,b,f₀⟩:=Zd.UW.mp h₀
 obtain⟨c,d,f₁⟩:=Zd.UW.mp h₁
 let M:Ac.CV ℚ:=⟨a,b,c,d⟩
 have fit (u:Fin n) (hu:u∈B):(w.val.1.1 u,w.val.1.2 u)=M.eval (Ad u) :=
  jj (f₀ u hu) (f₁ u hu)
 have head (v:Fin n) (hv:v∈SL G B) :
   (w.val.2.1 v,w.val.2.2 v)=(M.Zn 1).eval (Ad v):=by
  obtain⟨u,hu,x,hx,ne,vu,vx⟩:=SM.mp hv
  apply Ac.Zs M 1 (Ad u) (Ad x) (Ad v) _
   ((Xb n).ne ne)
  ·rw[←fit u hu]
   simpa[Ac.Zo,VB] using ((VF _).mp w.property u v vu).symm
  ·rw[←fit x hx]
   simpa[Ac.Zo,VB] using ((VF _).mp w.property x v vx).symm
 refine⟨Zd.UW.mpr ⟨a,c,?_⟩,Zd.UW.mpr ⟨b,d,?_⟩⟩
 ·intro v hv
  simpa[M,Ac.CV.eval,Ac.CV.Zn] using (congrArg jl (head v hv))
 ·intro v hv
  simpa[M,Ac.CV.eval,Ac.CV.Zn] using (congrArg jo (head v hv))
lemma SQ {n:ℕ} [Ze n] {G:CL (Fin n)}
  {D:qn n} (TP:SH G=D.dualCoannihilator)
  {B:CM (Fin n)} (base:Zd.CN Ad B≤ D) :
  Zd.CN Ad (SL G B)≤ D:=by
 have h:=(SO D B).mp base
 rw[←TP] at h
 apply (SO D _).mpr
 rw[←TP]
 apply CI.mpr
 rintro f ⟨w,e|e⟩
 all_goals
  subst f
  let r:VE G:=⟨(w.val.2,w.val.1),VG w.property⟩
  have p₀:r.val.1.1∈Zd.DQ Ad B:=h (CK ⟨r,Or.inl rfl⟩)
  have p₁:r.val.1.2∈Zd.DQ Ad B:=h (CK ⟨r,Or.inr rfl⟩)
  have both:=SP r p₀ p₁
 ·exact both.1
 ·exact both.2
lemma SR {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (gen:Aa.CQ (Ad (n:=n)))
  (CX:Zc.CT (Su L))
  (TP:SH G=(We L).dualCoannihilator)
  (Ag: ∀P∈L,P.Ag G)
  {B:CM (Fin n)} (Dd:Zc.CR (Su L) B) :
  ∃C,Zc.CR (Su L) C∧SL G B⊆C∧SL G C⊆B:=by
 have blockSide: ∃P∈L,Zb P.Zi⊆B:=by
  obtain⟨F,sub,ht,eq⟩:=Dd.1
  have fn:F.Nonempty:=by
   by_contra h
   rw[BG.mp h] at ht
   simp[Zc.Tight,Zc.CS] at ht
  obtain⟨T,hT⟩:=fn
  obtain⟨P,hP,tr⟩:=Sx.mp (sub hT)
  exact⟨P,hP,SE gen CX Dd hP tr
   (eq▸Zc.Tm hT)⟩
 obtain⟨P,mem,pB⟩:=blockSide
 have closure {A:CM (Fin n)} (bA:Zc.CR (Su L) A)
   (Di:3≤(SL G A).card) :
   ∃C,Zc.CR (Su L) C∧SL G A⊆C:=by
  have dep:Zd.CN Ad A≤ We L:=by
   rw[Sw,←Aa.Sk (Xb n)
    gen (Sv L) CX bA]
   exact Cm (AW _ _)
  exact Aa.Sj gen (Sv L) CX Di
   (Sw L▸SQ TP dep)
 have head:=SN P (Ag P mem) pB
 have hs:=AB head
 rw[SA] at hs
 obtain⟨C,blockC,hC⟩:=closure Dd (by omega)
 have CO:P.CO.Ag G:=fun i j e↦(Ag P mem j i e.symm).symm
 have tail:=SN P.CO CO (head.trans hC)
 have ts:=AB tail
 rw[SA] at ts
 obtain⟨A,blockA,hA⟩:=closure blockC (by omega)
 have lo:=AB (BO pB (tail.trans hA))
 rw[SA] at lo
 have same:B=A:=by
  by_contra ne
  have upper:=Zc.Tz CX Dd blockA ne
  omega
 exact⟨C,blockC,hC,same.symm▸hA⟩
end LI
namespace LI
open Dv
end LI
namespace LI
lemma SS
  (noFour: ∀n≥18,n % 4=2→ ∀G:CL (Fin n),GB G →
   4*G.edgeSet.ncard+6≠7*n+4) :
  ∀n≥18,n % 4=2→ ∀G:CL (Fin n),GB G →
   7*n≤4*G.edgeSet.ncard+1:=by
 intro n hn residue G sat
 by_contra smaller
 obtain⟨Zg,Zh,initial,ending,step⟩:=sat
 have counts (i:Fin (Zg+1)):(Zh i).edgeSet.ncard=G.edgeSet.ncard+i.val:=by
  induction i using Fin.induction with
  | zero => simpa using congrArg (fun H:CL (Fin n)↦H.edgeSet.ncard) initial
  | succ i ih =>
   obtain⟨W⟩:=Wt (step i)
   rw[W.Wz,ih,Gb,Fin.val_castSucc,Gg]
 let m:=(7*n-2)/4
 have seed:G.edgeSet.ncard≤ m:=by dsimp[m];omega
 have target:4*m+6=7*n+4:=by dsimp[m];omega
 have capacity:2*n≤ n.choose 2:=by
  have h:n*4≤ n*(n-1):=Gp n (by omega)
  rw[Nat.choose_two_right]
  omega
 have last:=counts (jy Zg)
 rw[ending,←Fj,FH,
  Fh,FO,Fin.val_last] at last
 let i:Fin (Zg+1):=⟨m-G.edgeSet.ncard,by omega⟩
 have ci:=counts i
 change (Zh i).edgeSet.ncard=G.edgeSet.ncard+(m-G.edgeSet.ncard) at ci
 exact noFour n hn residue (Zh i) (WA Zh ending step i) (by omega)
end LI
lemma fullFormulaOfNoDefectFour
  (noFour: ∀n≥18,n % 4=2→ ∀G:CL (Fin n),GB G →
   4*G.edgeSet.ncard+6≠7*n+4) :
  ∀n:ℕ,HasWeakSaturationNumber n (proposedValue n) :=
 Uy (LI.SS noFour)
namespace Dp
abbrev Coeffs:=(ℚ×ℚ)×(ℚ×ℚ)
def sT (t:ℚ):Coeffs →ₗ[ℚ] ℚ×ℚ where
 toFun m:=(2*m.1.1+t*(m.1.2+m.2.1),m.1.2+m.2.1+2*t*m.2.2)
 map_add' _ _:=by apply jj<;>simp<;>ring
 map_smul' _ _:=by apply jj<;>simp<;>ring
def SU {V:Type*} (t:V→ ℚ) (S:CM V):Submodule ℚ Coeffs :=
 (jg fun v:S↦sT (t v)).ker
lemma SV {V:Type*} {t:V→ ℚ} {S:CM V} {m:Coeffs} :
  m∈SU t S↔ ∀v∈S,
   2*m.1.1+t v*(m.1.2+m.2.1)=0∧m.1.2+m.2.1+2*t v*m.2.2=0:=by
 rw[SU,Fx]
 constructor
 ·intro h v hv
  have e:=congrFun h ⟨v,hv⟩
  exact⟨congrArg jl e,congrArg jo e⟩
 ·intro h
  funext v
  exact jj (h v v.property).1 (h v v.property).2
def SW (r:ℕ):ℕ:=if r=0 then 4 else if r=1 then 2 else 1
def atOne (t:ℚ):ℚ×ℚ →ₗ[ℚ] Coeffs where
 toFun q:=((q.2*t^2,q.1),(-q.1-2*t*q.2,q.2))
 map_add' _ _:=by apply jj<;>apply jj<;>simp<;>ring
 map_smul' _ _:=by apply jj<;>apply jj<;>simp<;>ring
def SX:ℚ →ₗ[ℚ] Coeffs where
 toFun b:=((0,b),(-b,0))
 map_add' _ _:=by apply jj<;>apply jj<;>simp<;>ring
 map_smul' _ _:=by apply jj<;>apply jj<;>simp
lemma SY {V:Type*} (t:V→ ℚ) (inj:Et t) (S:CM V) :
  Ak ℚ (SU t S)=SW S.card:=by
 by_cases empty:S.card=0
 ·rw[At.mp empty]
  have h:SU t ∅ = ⊤ :=eq_top_iff.mpr fun m _↦SV.mpr (by simp)
  rw[h]
  norm_num[SW,Coeffs,Fe]
 by_cases one:S.card=1
 ·obtain⟨u,rfl⟩:=Ao.mp one
  have sub:SU t {u}=(atOne (t u)).range:=by
   ext m
   rcases m with⟨⟨a,b⟩,⟨c,d⟩⟩
   constructor
   ·intro h
    obtain⟨e₁,e₂⟩:=SV.mp h u (by simp)
    refine⟨(b,d),?_⟩
    apply jj<;>apply jj
    ·change d*(t u)^2=a
     linear_combination (t u / 2)*e₂-(1 / 2:ℚ)*e₁
    ·rfl
    ·change -b-2*t u*d=c
     linear_combination -e₂
    ·rfl
   ·rintro⟨⟨p,q⟩,eq⟩
    rw[←eq]
    apply SV.mpr
    intro v hv
    obtain rfl:=By.mp hv
    constructor<;>simp[atOne]<;>ring
  have embed:Et (atOne (t u)):=fun p q e ↦
   jj (congrArg (fun x:Coeffs↦x.1.2) e) (congrArg (fun x:Coeffs↦x.2.2) e)
  rw[sub,Fv embed]
  norm_num[SW,Fe]
 have c2:1< S.card:=by omega
 obtain⟨u,hu,v,hv,uv⟩:=BI.mp c2
 have sub:SU t S=SX.range:=by
  ext m
  rcases m with⟨⟨a,b⟩,⟨c,d⟩⟩
  constructor
  ·intro h
   obtain⟨e₁,e₂⟩:=SV.mp h u hu
   have e₃:=(SV.mp h v hv).2
   have e:(t u-t v)*d=0:=by linear_combination (1/2:ℚ)*(e₂-e₃)
   have dz:d=0:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (inj.ne uv))
   refine⟨b,?_⟩
   apply jj<;>apply jj
   ·change 0=a
    linear_combination (t u / 2)*e₂-(1 / 2:ℚ)*e₁-(t u)^2*dz
   ·rfl
   ·change -b=c
    linear_combination -e₂+2*t u*dz
   ·exact dz.symm
  ·rintro⟨p,eq⟩
   rw[←eq]
   exact SV.mpr (by intro v hv;simp[SX])
 have embed:Et SX:=fun _ _ e↦congrArg (fun x:Coeffs↦x.1.2) e
 rw[sub,Fv embed,Ff,SW,if_neg empty,if_neg one]
lemma SZ {r doubled surplus:ℕ}
  (identity:surplus+2*r+SW r=4+doubled)
  (DX:doubled≤ r.choose 2) (Dl:r≤3):surplus=0:=by
 have cases:r=0∨r=1∨r=2∨r=3:=by omega
 rcases cases with rfl|rfl|rfl|rfl <;>
  norm_num[SW,jz] at identity DX<;>omega
end Dp
namespace Dp
def coeffFit (m:Coeffs):Ac.CV ℚ :=
 ⟨m.1.1,m.1.2,m.2.1,m.2.2⟩
lemma Ra {V:Type*} {t:V→ ℚ} {B:CM V} {m:Coeffs} :
  m∈SU t B ↔
   ∀v∈B,(coeffFit m).eval (t v)=((coeffFit m).Zn (-1)).eval (t v):=by
 rw[SV]
 constructor
 ·intro each v hv
  obtain⟨a,b⟩:=each v hv
  apply jj
  ·simp[coeffFit,Ac.CV.eval,Ac.CV.Zn]
   linear_combination a
  ·simp[coeffFit,Ac.CV.eval,Ac.CV.Zn]
   linear_combination b
 ·intro each v hv
  have a:=congrArg jl (each v hv)
  have b:=congrArg jo (each v hv)
  simp[coeffFit,Ac.CV.eval,Ac.CV.Zn] at a b
  exact⟨by linear_combination a,by linear_combination b⟩
def Rb {V:Type*} (t:V→ ℚ) (a b:V):(V→ ℚ×ℚ) →ₗ[ℚ] ℚ where
 toFun w:=Ac.Zo (t b) (w a)+Ac.Zo (t a) (w b)
 map_add' _ _:=by simp[Ac.Zo];ring
 map_smul' _ _:=by simp[Ac.Zo];ring
def Rc {V:Type*} (t:V→ ℚ) (E:V→ V→ Prop):Submodule ℚ (V→ ℚ×ℚ) :=
 (jg fun e:{p:V×V // E p.1 p.2}↦Rb t e.val.1 e.val.2).ker
lemma Rd {V:Type*} {t:V→ ℚ} {E:V→ V→ Prop}
  {w:V→ ℚ×ℚ} :
  w∈Rc t E↔ ∀a b,E a b →
   Ac.Zo (t b) (w a)+Ac.Zo (t a) (w b)=0:=by
 rw[Rc,Fx]
 constructor
 ·intro h a b e
  exact congrFun h ⟨(a,b),e⟩
 ·intro h
  funext e
  exact h e.val.1 e.val.2 e.property
def Rf {V:Type*} [DecidableEq V] (t:V→ ℚ)
  (R:CM V):Coeffs →ₗ[ℚ] (V→ ℚ×ℚ) where
 toFun m v:=if v∈R then (coeffFit m).eval (t v) else ((coeffFit m).Zn (-1)).eval (t v)
 map_add' a b:=by
  funext v
  apply jj<;>by_cases h:v∈R <;>
   simp[h,coeffFit,Ac.CV.eval,Ac.CV.Zn]<;>ring
 map_smul' a b:=by
  funext v
  apply jj<;>by_cases h:v∈R <;>
   simp[h,coeffFit,Ac.CV.eval,Ac.CV.Zn]<;>ring
end Dp
namespace Dp
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma Rg (t:V→ ℚ) (inj:Et t) (E:V→ V→ Prop)
  (R T:CM V) (large:1< R.card) (cross: ∀a b,E a b→ a∈R∧b∈T)
  (ports: ∀b∈T,∃a a',a≠a'∧E a b∧E a' b)
  (DQ: ∀w∈Rc t E,∃M:Ac.CV ℚ,∀v∈R,w v=M.eval (t v)) :
  Ak ℚ (Rc t E)=SW (R∩T).card+2*(FM V-(R∪T).card):=by
 let I:=R∩T
 let U:=R∪T
 let O:={v:V // v∉U}
 let K:=SU t I
 let X:=K×(O→ ℚ×ℚ)
 let L:X →ₗ[ℚ] (V→ ℚ×ℚ):={
  toFun:=fun p v↦if h:v∈U then Rf t R p.1 v else p.2 ⟨v,h⟩
  map_add':=fun p q↦funext fun v↦by
   by_cases h:v∈U
   ·simp only[FS,dif_pos h]
    change Rf t R ((p.1:Coeffs)+(q.1:Coeffs)) v=_
    simp only[map_add,FS]
   ·simp only[FS,dif_neg h];rfl
  map_smul':=fun a p↦funext fun v↦by
   by_cases h:v∈U
   ·simp only[FU,RingHom.id_apply,dif_pos h]
    change Rf t R (a•(p.1:Coeffs)) v=_
    simp only[map_smul,FU]
   ·simp only[FU,RingHom.id_apply,dif_neg h];rfl }
 have fit_left (p:X) {a:V} (ha:a∈R):L p a=(coeffFit p.1).eval (t a):=by
  have hu:a∈U:=BA _ ha
  simp[L,hu,Rf,ha]
 have fit_right (p:X) {b:V} (hb:b∈T) :
   L p b=((coeffFit p.1).Zn (-1)).eval (t b):=by
  have hu:b∈U:=BB _ hb
  by_cases hr:b∈R
  ·rw[fit_left p hr]
   exact Ra.mp p.1.property b (Br.mpr ⟨hr,hb⟩)
  ·simp[L,hu,Rf,hr]
 let F:=L.codRestrict (Rc t E) fun p↦Rd.mpr fun a b e↦by
  obtain⟨ha,hb⟩:=cross a b e
  rw[fit_left p ha,fit_right p hb,Ac.Zr]
 have one:Et F:=by
  intro p q he
  have eq (v:V):L p v=L q v:=congrFun (congrArg Subtype.val he) v
  obtain⟨a,ha,b,hb,ab⟩:=BI.mp large
  have ea:=eq a
  have eb:=eq b
  rw[fit_left p ha,fit_left q ha] at ea
  rw[fit_left p hb,fit_left q hb] at eb
  have fits:=Ac.Zp (inj.ne ab) ea eb
  apply jj
  ·apply jA
   exact jj
    (jj (congrArg Ac.CV.DL fits) (congrArg Ac.CV.DJ fits))
    (jj (congrArg Ac.CV.DM fits) (congrArg Ac.CV.DK fits))
  ·funext v
   simpa[L,v.property] using eq v.val
 have onto:Eu F:=by
  intro w
  obtain⟨M,left⟩:=DQ w.val w.property
  let m:Coeffs:=((M.DL,M.DJ),(M.DM,M.DK))
  have repr:coeffFit m=M:=by cases M;rfl
  have right (b:V) (hb:b∈T):w.val b=(M.Zn (-1)).eval (t b):=by
   obtain⟨a,a',ne,e,e'⟩:=ports b hb
   have eq (v:V) (h:E v b) :
     Ac.Zo (t v) (w.val b)=(-1:ℚ)*Ac.Zo (t b) (M.eval (t v)):=by
    have edge:=Rd.mp w.property v b h
    rw[left v (cross v b h).1] at edge
    linear_combination edge
   exact Ac.Zs M (-1) (t a) (t a') (t b) (w.val b)
    (inj.ne ne) (eq a e) (eq a' e')
  have comp:m∈K:=Ra.mpr (by
   rw[repr]
   intro v hv
   obtain⟨l,r⟩:=Br.mp hv
   exact (left v l).symm.trans (right v r))
  let p:X:=(⟨m,comp⟩,fun v↦w.val v.val)
  refine⟨p,jA (funext fun v↦ ?_)⟩
  change L p v=w.val v
  by_cases h:v∈U
  ·rcases Bz.mp h with hr|ht
   ·rw[fit_left p hr]
    exact repr▸(left v hr).symm
   ·rw[fit_right p ht]
    exact repr▸(right v ht).symm
  ·simp[L,h,p]
 rw[←(GA F ⟨one,onto⟩).finrank_eq,Fe]
 change Ak ℚ K+Ak ℚ (O→ ℚ×ℚ)=_
 rw[SY t inj I,Fd,Fe,Ff]
 change SW I.card+(∑ _:{v:V // ¬v∈U},(1+1:ℕ))=_
 rw[BW,AO,FP,FN]
 simp[I,U,nsmul_eq_mul,Go]
end Dp
namespace Zf
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
def Dm (G:CL V) (R T:CM V):CM (V×V):=by
 exact (R×ˢT).filter (fun p↦G.Adj p.1 p.2)
def edges (G:CL V) (R T:CM V):CM (Sym2 V) :=
 (Dm G R T).image Sym2.mk.uncurry
def internal (G:CL V) (S:CM V):CM (Sym2 V):=by
 exact G.edgeFinset.filter (fun e↦ ∀x∈e,x∈S)
lemma Rh {G:CL V} {R T:CM V} {a b:V} :
  (a,b)∈Dm G R T↔a∈R∧b∈T∧G.Adj a b:=by
 simp[Dm,and_assoc]
lemma Ri {G:CL V} {S:CM V} {a b:V} :
  s(a,b)∈internal G S↔G.Adj a b∧a∈S∧b∈S:=by
 rw[internal,Bl,Fr,Fs]
 constructor
 ·exact fun⟨adj,hs⟩↦⟨adj,hs a (by simp),hs b (by simp)⟩
 ·rintro⟨adj,ha,hb⟩
  exact⟨adj,fun _ h↦(Sym2.mem_iff.mp h).elim (fun e↦e.symm▸ha) (fun e↦e.symm▸hb)⟩
lemma Rj (G:CL V) (R T:CM V) :
  (Dm G R T).card=(edges G R T).card+(internal G (R∩T)).card:=by
 let E:=edges G R T
 let D:=internal G (R∩T)
 let F:V×V→ Sym2 V:=Sym2.mk.uncurry
 have subset:D⊆E:=by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
   intro he
   obtain⟨adj,ha,hb⟩:=Ri.mp he
   exact Bn F (Rh.mpr ⟨
    (Br.mp ha).1,(Br.mp hb).2,adj⟩)
 have fib (e:Sym2 V) (he:e∈E) :
   ((Dm G R T).filter (fun p↦F p=e)).card=1+if e∈D then 1 else 0:=by
  obtain⟨⟨a,b⟩,mem,rfl⟩:=Bm.mp he
  obtain⟨ar,bt,ab⟩:=Rh.mp mem
  have self:(a,b)≠(b,a):=fun eq↦ab.ne (congrArg jl eq)
  have reverse:(b,a)∈Dm G R T↔F (a,b)∈D:=by
   change (b,a)∈Dm G R T↔s(a,b)∈internal G (R∩T)
   simp[Rh,Ri,ar,bt,ab,ab.symm,and_comm]
  have belongs (p:V×V) :
    p∈(Dm G R T).filter (fun p↦F p=F (a,b)) ↔
     p=(a,b)∨p=(b,a)∧F (a,b)∈D:=by
   rcases p with⟨u,v⟩
   constructor
   ·intro hp
    obtain⟨hD,hF⟩:=Bl.mp hp
    rcases Gc.mp hF with⟨rfl,rfl⟩|⟨rfl,rfl⟩
    ·exact Or.inl rfl
    ·exact Or.inr ⟨rfl,reverse.mp hD⟩
   ·rintro (eq|⟨eq,out⟩)
    ·rw[eq]
     exact Bl.mpr ⟨mem,rfl⟩
    ·rw[eq]
     exact Bl.mpr ⟨reverse.mpr out,Gd⟩
  change ((Dm G R T).filter (fun p↦F p=F (a,b))).card=1+if F (a,b)∈D then 1 else 0
  by_cases twice:F (a,b)∈D
  ·have eq:(Dm G R T).filter (fun p↦F p=F (a,b))={(a,b),(b,a)}:=by
    ext p
    simp[belongs,twice]
   rw[eq,if_pos twice]
   simp[self]
  ·have eq:(Dm G R T).filter (fun p↦F p=F (a,b))={(a,b)}:=by
    ext p
    simp[belongs,twice]
   rw[eq,if_neg twice]
   simp
 calc
  (Dm G R T).card= ∑ e∈E,((Dm G R T).filter (fun p↦F p=e)).card :=
   Ap (fun _ hp↦Bn F hp)
  _= ∑ e∈E,(1+if e∈D then 1 else 0):=BV rfl fib
  _=E.card+D.card:=by
   rw[BS,←Cc]
   have h:E.filter (fun e↦e∈D)=D:=Finset.ext fun e↦by
    simp[and_iff_right_of_imp (fun h↦subset h)]
   rw[h]
   simp
end Zf
namespace Zf
variable {V:Type*} [Fintype V] [DecidableEq V]
def between (G:CL V) (R T:CM V) (a b:V):Prop:=a∈R∧b∈T∧G.Adj a b
def qf (G:CL V) (R T:CM V):CL V where
 Adj a b:=between G R T a b∨between G R T b a
 symm:=⟨fun _ _ h↦h.symm⟩
 loopless:=⟨fun a h↦(h.elim And.right And.right).2.ne rfl⟩
lemma graph_le (G:CL V) (R T:CM V):qf G R T≤ G :=
 fun _ _ h↦h.elim (fun e↦e.2.2) (fun e↦e.2.2.symm)
lemma Rk (G:CL V) (R T:CM V) :
  (qf G R T).edgeSet.ncard=(edges G R T).card:=by
 rw[←Fj,FH]
 congr 1
 ext e
 induction e using Sym2.inductionOn with
 | _ a b =>
  rw[Fr,Fs]
  change (between G R T a b∨between G R T b a)↔_
  rw[edges,Bm]
  constructor
  ·rintro (h|h)
   ·exact⟨(a,b),Rh.mpr h,rfl⟩
   ·exact⟨(b,a),Rh.mpr h,Gd⟩
  ·rintro⟨⟨u,v⟩,h,e⟩
   rcases Gc.mp e with⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact Or.inl (Rh.mp h)
   ·exact Or.inr (Rh.mp h)
def Rl (G:CL V) (R:CM V) (b:V):CM V:=by
 exact R.filter (fun a↦G.Adj a b)
lemma Rm {G:CL V} {R:CM V} {a b:V} :
  a∈Rl G R b↔a∈R∧G.Adj a b:=by
 simp[Rl]
lemma Rn (G:CL V) (R T:CM V) :
  (Dm G R T).card= ∑ b∈T,(Rl G R b).card:=by
 rw[Ap (f:=jo) (t:=T)
  (fun p hp↦(Rh.mp hp).2.1)]
 refine BV rfl fun b hb↦ ?_
 have him:((Dm G R T).filter (fun p↦p.2=b))=(Rl G R b).image (·,b):=by
  ext ⟨a,c⟩
  simp only[Bl,Rh,Bm,Rm,Prod.mk.injEq]
  constructor
  ·rintro⟨⟨ha,_,e⟩,rfl⟩
   exact⟨a,⟨ha,e⟩,rfl,rfl⟩
  ·rintro⟨u,⟨hu,e⟩,rfl,rfl⟩
   exact⟨⟨hu,hb,e⟩,rfl⟩
 rw[him,Ay _ (fun _ _ eq↦congrArg jl eq)]
lemma Ro (G:CL V) (S:CM V):(internal G S).card≤ S.card.choose 2:=by
 rw[←Sym2.card_image_offDiag]
 apply AB
 intro e
 induction e using Sym2.inductionOn with
 | _ a b =>
  intro h
  obtain⟨adj,ha,hb⟩:=Ri.mp h
  exact Bn _ (Bt.mpr ⟨ha,hb,adj.ne⟩)
end Zf
namespace LI
lemma Rp {n:ℕ} [Ze n] (G:CL (Fin n))
  (p:G.edgeSet→ Fin n×Fin n) (rep: ∀e,s((p e).1,(p e).2)=e.val) :
  (jw ℚ (jp (fun e↦VH (-1) (p e).1 (p e).2))).dualCoannihilator =
   VI (-1) G:=by
 ext z
 change z∈((jw ℚ (jp (fun e↦VH (-1) (p e).1 (p e).2))).dualCoannihilator :
  Set (Vy n))↔_
 simp only[Cs,Set.mem_setOf_eq,Set.forall_mem_range]
 constructor
 ·intro h
  apply (VJ _ _).mpr
  intro a b adj
  let E:G.edgeSet:=⟨s(a,b),adj⟩
  have eq:=h E
  change VA (p E).1 (p E).2 z-(-1:ℚ)*VA (p E).2 (p E).1 z=0 at eq
  rcases Gc.mp (rep E) with⟨l,r⟩|⟨l,r⟩
  ·rw[l,r] at eq
   linear_combination eq
  ·rw[l,r] at eq
   linear_combination eq
 ·intro h e
  change VA (p e).1 (p e).2 z-(-1:ℚ)*VA (p e).2 (p e).1 z=0
  have adj:G.Adj (p e).1 (p e).2:=by
   change s((p e).1,(p e).2)∈G.edgeSet
   rw[rep e]
   exact e.property
  exact sub_eq_zero.mpr ((VJ _ _).mp h _ _ adj)
lemma Rq {n:ℕ} [Ze n] (G:CL (Fin n))
  (p:G.edgeSet→ Fin n×Fin n) (rep: ∀e,s((p e).1,(p e).2)=e.val) :
  Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n ↔
   LinearIndependent ℚ (fun e↦VH (-1) (p e).1 (p e).2):=by
 letI:Fintype G.edgeSet:=FQ G.edgeSet
 let L:=jw ℚ (jp (fun e↦VH (-1) (p e).1 (p e).2))
 have dim:=Subspace.finrank_add_finrank_dualCoannihilator_eq L
 have ann:L.dualCoannihilator=VI (-1) G:=Rp G p rep
 rw[ann] at dim
 norm_num[Vy,CU,Fe,Fc] at dim
 have card:FM G.edgeSet=G.edgeSet.ncard:=by
  rw[FI,FL]
 have CY:Ak ℚ (VI (-1) G)+Ak ℚ L=2*n:=calc
  _=Ak ℚ L+Ak ℚ (VI (-1) G):=Gh ..
  _=n+n:=dim
  _=2*n:=(two_mul n).symm
 rw[linearIndependent_iff_card_eq_finrank_span,FF,card]
 change Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n ↔
  G.edgeSet.ncard=Ak ℚ L
 constructor
 ·exact fun h↦Nat.add_left_cancel (h.trans CY.symm)
 ·intro h
  rw[h]
  exact CY
lemma Rr {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (sub:H≤ G) (CY:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n) :
  Ak ℚ (VI (-1) H)+H.edgeSet.ncard=2*n:=by
 let p (e:G.edgeSet):=((edgeRep e).fst,(edgeRep e).snd)
 have rep (e:G.edgeSet):s((p e).1,(p e).2)=e.val:=Gu (VK e)
 let inc:H.edgeSet↪G.edgeSet :=
  ⟨fun e↦⟨e.val,Fm sub e.property⟩,
   fun e f eq↦jA (congrArg (fun x:G.edgeSet↦x.val) eq)⟩
 have h:=(Rq G p rep).mp CY
 exact (Rq H (p∘inc) (fun e↦rep (inc e))).mpr (h.comp inc inc.injective)
lemma Rs {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) (CY:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (Eb:Ak ℚ (VI (-1) H)< Ak ℚ (VI (-1) G)) :
  Ak ℚ (VI (-1) H)+H.edgeSet.ncard=2*n:=by
 have dim:=(VO (by norm_num:(-1:ℚ)* -1=1) W).2
 rw[W.Wz]
 omega
lemma Rt {n Zg:ℕ} [Ze n] (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) {Zh:Fin (Zg+1)→ CL (Fin n)}
  (ending:Zh (jy Zg)= ⊤)
  (hstep: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4) (residue:n % 4=2) :
  Ak ℚ (VI (-1) (Zh 0))+(Zh 0).edgeSet.ncard=2*n:=by
 let S (i:Fin (Zg+1)):=Vi W i
 let μ (i:Fin (Zg+1)):=Ug (Zh i) (S i)
 obtain⟨_,c,b⟩:=UJ hn gen Zh ending hstep W defect
 have mono:Antitone μ:=Fin.antitone_iff_succ_le.mpr fun i↦by
  change Ug (Zh i.succ) (S i.succ)≤ Ug (Zh i.castSucc) (S i.castSucc)
  have sc:S i.succ=(W i).CP::(W i).CP.CO::S i.castSucc:=by simp[S,Vi]
  rw[sc]
  exact Uh (W i) _ (Vj W i.castSucc)
   (fun z↦VU gen W i.castSucc ⟨(z.val,-z.val),Ul z⟩)
 let j:=jy Zg
 have term:12≤ μ j:=by
  have dim:=WB (We (S j))
  have score_low:=(WF (by omega) (Zh j)
   (WA Zh ending hstep j) _ (Vj W j)).1
  change 0≤ score (Zh j) (S j) at score_low
  change Ak ℚ (VI (-1) (Zh j))=1 at b
  change Ak ℚ (We (S j)).dualCoannihilator=2 at c
  change 12≤ Ug (Zh j) (S j)
  unfold Ug Uf
  rw[b]
  omega
 have start:=term.trans (mono (show (0:Fin (Zg+1))≤ j from Fin.zero_le _))
 change 12≤ Ug (Zh 0) [] at start
 rw[Ug,WE,Uf,We,finrank_bot] at start
 have qg:=VM (by norm_num:(-1:ℚ)* -1=1) (Zh 0)
 omega
end LI
namespace LI
open scoped BigOperators
def Ru {n:ℕ} (L:List (Za n)) (R:CM (Fin n)) :=
 L.filter (fun P↦decide (Zb P.Zi⊆R))
lemma Rv {n:ℕ} {L:List (Za n)} {R:CM (Fin n)}
  {P:Za n}:P∈Ru L R↔P∈L∧Zb P.Zi⊆R:=by
 simp[Ru]
lemma Rw {n:ℕ} [Ze n] (gen:Aa.CQ (Ad (n:=n)))
  {L:List (Za n)} (CX:Zc.CT (Su L))
  {R:CM (Fin n)} (Dd:Zc.CR (Su L) R) :
  Zd.CN Ad R≤ We (Ru L R):=by
 rw[←Aa.Sk (Xb n) gen (Sv L) CX Dd,
  Sw]
 apply Cm
 intro A ha
 obtain⟨mem,Df⟩:=Bl.mp ha
 obtain⟨P,old,CP⟩:=Sx.mp mem
 exact Sx.mpr ⟨P,Rv.mpr
  ⟨old,SE gen CX Dd old CP Df⟩,CP⟩
def Rx (n:ℕ):Vy n ≃ₗ[ℚ] (Fin n→ ℚ×ℚ) where
 toFun z v:=(z.1 v,z.2 v)
 invFun w:=(fun v↦(w v).1,fun v↦(w v).2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def Ry {n:ℕ} [Ze n] (G:CL (Fin n))
  (R T:CM (Fin n)) :
  VI (-1) (Zf.qf G R T) ≃ₗ[ℚ]
   Dp.Rc Ad (Zf.between G R T):=by
 apply (Rx n).ofSubmodules
 ext w
 rw[Submodule.mem_map,Dp.Rd]
 constructor
 ·rintro⟨z,hz,rfl⟩ a b e
  have h:=(VJ (-1) z).mp hz a b (Or.inl e)
  change VA a b z+VA b a z=0
  linear_combination h
 ·intro hw
  refine⟨(Rx n).symm w,(VJ _ _).mpr ?_,(Rx n).apply_symm_apply w⟩
  intro a b adj
  rcases adj with e|e
  ·have h:VA a b ((Rx n).symm w)+VA b a ((Rx n).symm w)=0:=hw a b e
   linear_combination h
  ·have h:VA b a ((Rx n).symm w)+VA a b ((Rx n).symm w)=0:=hw b a e
   linear_combination h
lemma Rz {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {L:List (Za n)} {R:CM (Fin n)} (CX:Zc.CT (Su L))
  (Ag: ∀P∈Ru L R,P.Ag G) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (Dd:Zc.CR (Su L) R) (Di:1< R.card) :
  let T:=SL G R
  (Zf.edges G R T).card+Dp.SW (R∩T).card=2*(R∪T).card:=by
 let T:=SL G R
 let C:=Zf.qf G R T
 let E:=Zf.between G R T
 let eqv:=Ry G R T
 let S:=Ru L R
 have ports (b:Fin n) (hb:b∈T): ∃a a',a≠a'∧E a b∧E a' b:=by
  obtain⟨a,ha,a',ha',ne,e,e'⟩:=SM.mp hb
  exact⟨a,a',ne,⟨ha,hb,e⟩,⟨ha',hb,e'⟩⟩
 have whole (P:Za n) (mem:P∈S):P.Ag C:=by
  have tail:=(Rv.mp mem).2
  have head:=SN P (Ag P mem) tail
  exact fun i j ne↦Or.inl ⟨tail (Bn _ (BC i)),
   head (Bn _ (BC j)),Ag P mem i j ne⟩
 have fit (w:Fin n→ ℚ×ℚ) (hw:w∈Dp.Rc Ad E) :
   ∃M:Ac.CV ℚ,∀v∈R,w v=M.eval (Ad v):=by
  let z:=eqv.symm ⟨w,hw⟩
  let raw:VE C:=⟨(z.val,-z.val),Ul z⟩
  have fitEach (P:Za n) (p:P∈S) :=
   VR gen P (sep P (Rv.mp p).1) (whole P p) raw
  have first:=VT S raw.val.1.1 (fun P p↦(fitEach P p).1)
  have qP:=VT S raw.val.1.2 (fun P p↦(fitEach P p).2)
  have sub:=(SO (We S) R).mp (Rw genT CX Dd)
  obtain⟨a,b,ha⟩:=Zd.UW.mp (sub first)
  obtain⟨c,d,hc⟩:=Zd.UW.mp (sub qP)
  have equal (v:Fin n):(z.val.1 v,z.val.2 v)=w v :=
   congrFun (congrArg Subtype.val (eqv.apply_symm_apply ⟨w,hw⟩)) v
  exact⟨⟨a,b,c,d⟩,fun v hv↦(equal v).symm.trans (jj (ha v hv) (hc v hv))⟩
 have dim:=eqv.finrank_eq.trans
  (Dp.Rg Ad (Xb n) E R T Di (fun _ _ e↦⟨e.1,e.2.1⟩) ports fit)
 have Ee:=Rr (Zf.graph_le G R T) qa
 change Ak ℚ (VI (-1) C)+C.edgeSet.ncard=2*n at Ee
 rw[dim,Zf.Rk] at Ee
 have Dg:(R∪T).card≤ n:=by simpa using AD (R∪T)
 simp only[FO] at Ee
 change (Zf.edges G R T).card+Dp.SW (R∩T).card=2*(R∪T).card
 omega
lemma RA {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {L:List (Za n)} (CX:Zc.CT (Su L))
  (Ag: ∀P∈L,P.Ag G) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su L) R) (Di:1< R.card) :
  let T:=SL G R
  (Zf.edges G R T).card+Dp.SW (R∩T).card=2*(R∪T).card :=
 Rz gen genT CX (fun P p↦Ag P (Rv.mp p).1) sep qa Dd Di
lemma RB {n:ℕ} [Ze n] (p:Za n→ Bool)
  (L:List (Za n)):We (L.filter p)≤ We L ∧
   ∀v,Wf (L.filter p) v≤ Wf L v:=by
 induction L with
 | nil => exact⟨le_rfl,fun _↦le_rfl⟩
 | cons P L ih =>
  by_cases h:p P=true
  ·simp only[Ez,h,if_true,We,Wf]
   exact⟨sup_le_sup le_rfl ih.1,fun v↦sup_le_sup le_rfl (ih.2 v)⟩
  ·simp only[Ez,h,We,Wf]
   exact⟨ih.1.trans le_sup_right,fun v↦(ih.2 v).trans le_sup_right⟩
lemma Af.filter {n:ℕ} [Ze n] {L:List (Za n)}
  (ind:Af L) (p:Za n→ Bool):Af (L.filter p):=by
 induction ind with
 | nil => exact .nil
 | @cons P L dis ind ih =>
  by_cases h:p P=true
  ·simpa only[Ez,h,if_true] using
    Af.cons (dis.mono_right (RB p L).1) ih
  ·simpa[Ez,h] using ih
lemma Af.qg {n:ℕ} [Ze n] {L:List (Za n)}
  (ind:Af L):Ak ℚ (We L)=2*L.length:=by
 induction ind with
 | nil =>
  change Ak ℚ (⊥ :qn n)=0
  rw[finrank_bot]
 | @cons P L dis ind ih =>
  have h:=CA P.CN (We L)
  rw[dis.eq_bot,finrank_bot,add_zero,ih,Za.CN,XY] at h
  change Ak ℚ (CZ P.Zi⊔We L:qn n)=2*(L.length+1)
  omega
lemma Af.RC {n:ℕ} [Ze n] {L:List (Za n)}
  (ind:Af L):(∑ v,Ak ℚ (Wf L v))=4*L.length:=by
 induction ind with
 | nil =>
  change (∑ _:Fin n,Ak ℚ (⊥ :qn n))=0
  simp[finrank_bot]
 | @cons P L dis ind ih =>
  have each (v:Fin n):Ak ℚ (P.Dn v)=if v∈Zb P.Zj then 1 else 0:=by
   by_cases h:v∈Zb P.Zj
   ·obtain⟨i,_,rfl⟩:=Bm.mp h
    rw[if_pos h,P.Wb,qb,finrank_span_singleton (XV _ _)]
   ·rw[if_neg h,P.WN v,finrank_bot]
    exact fun⟨i,e⟩↦h (Bm.mpr ⟨i,BC _,e⟩)
  have ranks (v:Fin n):Ak ℚ (Wf (P::L) v) =
    Ak ℚ (P.Dn v)+Ak ℚ (Wf L v):=by
   have hd:=dis.mono (P.Wc v) (Wg L v)
   have hf:=CA (P.Dn v) (Wf L v)
   rw[hd.eq_bot,finrank_bot,add_zero] at hf
   exact hf
  simp only[ranks,BS,ih,each,←Cc,AV,
   Cr,BW,nsmul_eq_mul,Nat.mul_one,SA,EC]
  omega
lemma RD {n:ℕ} [Ze n] {G:CL (Fin n)}
  (R:CM (Fin n)) (P:Za n) (tail:Zb P.Zi⊆R)
  (j:Fin 4) (adj: ∀i,i≠j→ G.Adj (P.Zi i) (P.Zj j)) :
  Zm P.Zi j∈Zd.CN Ad (Zf.Rl G R (P.Zj j)):=by
 let q:=Ab.CW j
 have mem (k:Fin 3):P.Zi (q k)∈Zf.Rl G R (P.Zj j):=by
  refine Zf.Rm.mpr ⟨tail (Bn _ (BC _)),adj _ ?_⟩
  exact ((Ab.Zt j).2 _).mp ⟨k,rfl⟩
 have sub:{P.Zi (q 0),P.Zi (q 1),P.Zi (q 2)} ⊆
   Zf.Rl G R (P.Zj j):=by
  simp[Ba,mem]
 have e:Zm P.Zi j=Zd.Tc Ad (P.Zi (q 0)) (P.Zi (q 1)) (P.Zi (q 2)):=by
  ext f
  rfl
 rw[e]
 exact Zd.UX _ sub (Zd.Td _ _ _ _)
lemma RE {n:ℕ} [Ze n] {G:CL (Fin n)}
  (S:List (Za n)) (R:CM (Fin n)) (v:Fin n)
  (Ag: ∀P∈S,P.Ag G) (Df: ∀P∈S,Zb P.Zi⊆R) :
  Wf S v≤ Zd.CN Ad (Zf.Rl G R v):=by
 induction S with
 | nil => exact bot_le
 | cons P S ih =>
  apply sup_le _ (ih (fun Q h↦Ag Q (EH _ h))
   (fun Q h↦Df Q (EH _ h)))
  by_cases h: ∃j,P.Zj j=v
  ·obtain⟨j,rfl⟩:=h
   rw[P.Wb,qb,CJ]
   exact RD R P (Df P EI) j (fun i h↦Ag P EI i j h)
  ·rw[P.WN v h]
   exact bot_le
lemma RF {n:ℕ} [Ze n] (S:List (Za n)) (v:Fin n)
  (Dj: ∀P∈S,v∉Zb P.Zj):Wf S v= ⊥ :=by
 induction S with
 | nil => rfl
 | cons P S ih =>
  have h:=P.WN v (fun⟨j,e⟩↦Dj P EI (Bm.mpr ⟨j,BC _,e⟩))
  simp[Wf,h,ih (fun Q q↦Dj Q (EH _ q))]
def RG {n:ℕ} [Ze n] (G:CL (Fin n))
  (L:List (Za n)) (R:CM (Fin n)) (v:Fin n):ℕ :=
 (Zf.Rl G R v).card-2-Ak ℚ (Wf (Ru L R) v)
lemma RH {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {L:List (Za n)} (ind:Af L)
  (Ag: ∀P∈L,P.Ag G) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su L) R) :
  let T:=SL G R
  (∑ v∈T,RG G L R v)+2*(R∩T).card+Dp.SW (R∩T).card =
   4+(Zf.internal G (R∩T)).card:=by
 let T:=SL G R
 let S:=Ru L R
 have Di:R.card=2*S.length+2:=SF genT L ind.qg Dd
 have CX:=(SC genT L ind.qg).1
 have m:=RA gen genT CX Ag sep qa Dd (by omega:1< R.card)
 have d:=Zf.Rj G R T
 have deg:=Zf.Rn G R T
 let q (v:Fin n):=Ak ℚ (Wf S v)
 have hq: ∑ v∈T,q v=4*S.length:=by
  rw[Fa (BR T) (fun v _ hv↦ ?_)]
  ·exact (ind.filter _).RC
  ·have off: ∀P∈S,v∉Zb P.Zj:=fun P mem h ↦
    hv (SN P (Ag P (Rv.mp mem).1) (Rv.mp mem).2 h)
   simp[q,RF S v off]
 have Ee (v:Fin n) (hv:v∈T) :
   (Zf.Rl G R v).card=RG G L R v+2+q v:=by
  obtain⟨a,ha,b,hb,ne,ea,eb⟩:=SM.mp hv
  let N:=Zf.Rl G R v
  have hav:a∈N:=Zf.Rm.mpr ⟨ha,ea⟩
  have hbv:b∈N:=Zf.Rm.mpr ⟨hb,eb⟩
  have two:1< N.card:=BI.mpr ⟨a,hav,b,hbv,ne⟩
  have qg:=Zd.Tb ((Xb n).ne ne) hav hbv
  have le:=Cz (RE S R v
   (fun P mem↦Ag P (Rv.mp mem).1) (fun P mem↦(Rv.mp mem).2))
  rw[qg] at le
  change q v≤ N.card-2 at le
  change N.card=N.card-2-q v+2+q v
  omega
 have sums:=BV (s₁:=T) rfl Ee
 rw[BS,BS,BW,hq,nsmul_eq_mul,←deg,d] at sums
 simp only[Gl] at sums
 have union:=AL R T
 change _+Dp.SW (R∩T).card=2*(R∪T).card at m
 change (∑ v∈T,RG G L R v)+2*(R∩T).card+Dp.SW (R∩T).card =
  4+(Zf.internal G (R∩T)).card
 dsimp only[T] at *
 omega
lemma RI {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (Ag: ∀P∈L,P.Ag G)
  {R:CM (Fin n)} {v:Fin n} (hv:v∈SL G R) (zero:RG G L R v=0) :
  Wf (Ru L R) v=Zd.CN Ad (Zf.Rl G R v):=by
 have le:=RE (Ru L R) R v
  (fun P p↦Ag P (Rv.mp p).1) (fun P p↦(Rv.mp p).2)
 obtain⟨a,ha,b,hb,ne,ea,eb⟩:=SM.mp hv
 let N:=Zf.Rl G R v
 have hav:a∈N:=Zf.Rm.mpr ⟨ha,ea⟩
 have hbv:b∈N:=Zf.Rm.mpr ⟨hb,eb⟩
 have qg:=Zd.Tb ((Xb n).ne ne) hav hbv
 apply Cw le
 have h:=Cz le
 change _≤ Ak ℚ (Zd.CN Ad N) at h
 change _=Ak ℚ (Zd.CN Ad N)
 rw[qg] at h ⊢
 change N.card-2-Ak ℚ (Wf (Ru L R) v)=0 at zero
 omega
lemma RJ {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {L:List (Za n)} (ind:Af L)
  (Ag: ∀P∈L,P.Ag G) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su L) R)
  (Dl:(R∩SL G R).card≤3) (P:Za n)
  (tail:Zb P.Zi⊆R) (j:Fin 4)
  (adj: ∀i,i≠j→ G.Adj (P.Zi i) (P.Zj j)) :
  Zm P.Zi j∈Wf L (P.Zj j):=by
 let T:=SL G R
 have identity:=RH gen genT ind Ag sep qa Dd
 have zero:=Dp.SZ identity (Zf.Ro G _) Dl
 have chooseTwo: ∀j:Fin 4,∃a b:Fin 4,a≠b∧a≠j∧b≠j:=by decide
 obtain⟨a,b,ab,aj,bj⟩:=chooseTwo j
 have hv:P.Zj j∈T:=SM.mpr ⟨_,tail (Bn _ (BC a)),
  _,tail (Bn _ (BC b)),P.Zi.injective.ne ab,adj a aj,adj b bj⟩
 have Dg:RG G L R (P.Zj j)≤ ∑ v∈T,RG G L R v :=
  BK (fun _ _↦Gt _) hv
 have eq:=RI Ag hv (le_antisymm (Dg.trans (le_of_eq zero)) (Gt _))
 apply (RB (fun P↦decide (Zb P.Zi⊆R)) L).2 (P.Zj j)
 rw[←show Ru L R=L.filter (fun P↦decide (Zb P.Zi⊆R)) from rfl,eq]
 exact RD R P tail j adj
end LI
namespace LI
open scoped BigOperators
lemma RK {n:ℕ} [Ze n] {F G:CL (Fin n)}
  {s:ℚ} (ss:s*s=1) (sub:F≤ G) :
  F.edgeSet.ncard+Ak ℚ (VI s F) ≤
   G.edgeSet.ncard+Ak ℚ (VI s G):=by
 let D:=VI s F
 let E:=VI s G
 let Z:= ↥(G.edgeSet \ F.edgeSet)
 letI:Fintype Z:=FQ Z
 let e (x:Z):G.edgeSet:=⟨x.val,x.property.1⟩
 let r (x:Z):D →ₗ[ℚ] ℚ:=(VH s (edgeRep (e x)).fst (edgeRep (e x)).snd).comp D.subtype
 let L:D →ₗ[ℚ] (Z→ ℚ):=jg r
 have le:E≤ D:=fun z hz↦(VJ _ _).mpr fun _ _ h↦(VJ _ _).mp hz _ _ (sub h)
 have ker:L.ker=E.comap D.subtype:=by
  ext z
  change L z=0↔z.val∈VI s G
  constructor
  ·intro h
   apply VL ss
   intro x
   by_cases hf:x.val∈F.edgeSet
   ·have adj:F.Adj (edgeRep x).fst (edgeRep x).snd:=by
     change (edgeRep x).edge∈F.edgeSet
     rwa [show (edgeRep x).edge=x.val from Gu (VK x)]
    exact sub_eq_zero.mpr ((VJ _ _).mp z.property _ _ adj)
   ·exact congrFun h (⟨x.val,x.property,hf⟩:Z)
  ·intro h
   funext x
   exact sub_eq_zero.mpr ((VJ _ _).mp h _ _ (edgeRep (e x)).adj)
 have dim:=L.finrank_range_add_finrank_ker
 rw[ker,(Ct le).finrank_eq] at dim
 have Dg:=Cy L.range
 rw[Fc,←FL,←FI] at Dg
 have Ee:=Set.ncard_sdiff_add_ncard_of_subset (Fm sub)
 change Ak ℚ L.range≤(G.edgeSet \ F.edgeSet).ncard at Dg
 change Ak ℚ L.range+Ak ℚ (VI s G) =
  Ak ℚ (VI s F) at dim
 omega
def RL (t:ℚ):(ℚ×ℚ×ℚ) →ₗ[ℚ] ℚ×ℚ :=
 let a:=LinearMap.fst ℚ ℚ (ℚ×ℚ)
 let b:=(LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ×ℚ))
 let c:=(LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ×ℚ))
 (a+t•b).prod (b+t•c)
lemma RM {n:ℕ} [Ze n] (G:CL (Fin n))
  (S:CM (Fin n)) (Di:1< S.card) (supp: ∀a b,G.Adj a b→ a∈S∧b∈S) :
  3+2*(n-S.card)≤ Ak ℚ (VI 1 G):=by
 let O:={v:Fin n // v∉S}
 let X:=(ℚ×ℚ×ℚ)×(O→ ℚ×ℚ)
 let L:X →ₗ[ℚ] (Fin n→ ℚ×ℚ):=jg (fun v↦if h:v∈S then
   (RL (Ad v)).comp (LinearMap.fst ℚ _ _) else
   (jf (⟨v,h⟩:O)).comp (LinearMap.snd ℚ _ _))
 let z (p:X):=(Rx n).symm (L p)
 let fit (p:X):Ac.CV ℚ:=⟨p.1.1,p.1.2.1,p.1.2.1,p.1.2.2⟩
 have Df (p:X) (v:Fin n) (h:v∈S):L p v=(fit p).eval (Ad v):=by
  simp only[L,LinearMap.pi_apply,dif_pos h]
  rfl
 have Dj (p:X) (v:O):L p v.val=p.2 v:=by
  simp[L,v.property]
  rfl
 have hz (p:X):z p∈VI 1 G:=(VJ _ _).mpr (by
  intro a b he
  obtain⟨ha,hb⟩:=supp a b he
  change Ac.Zo (Ad b) (L p a)=1*Ac.Zo (Ad a) (L p b)
  rw[Df p a ha,Df p b hb]
  simp[fit,Ac.CV.eval,Ac.Zo]
  ring)
 let F:=((Rx n).symm.toLinearMap.comp L).codRestrict (VI 1 G) hz
 have inj:Et F:=by
  intro p q h
  have eq (v:Fin n):L p v=L q v:=by
   have h':=congrArg (fun w:VI 1 G↦Rx n w.val v) h
   change Rx n ((Rx n).symm (L p)) v=Rx n ((Rx n).symm (L q)) v at h'
   simpa only[LinearEquiv.apply_symm_apply] using h'
  obtain⟨a,ha,b,hb,ne⟩:=BI.mp Di
  have aa:=eq a
  have bb:=eq b
  rw[Df p a ha,Df q a ha] at aa
  rw[Df p b hb,Df q b hb] at bb
  have f:=Ac.Zp ((Xb n).ne ne) aa bb
  exact jj (jj (congrArg Ac.CV.DL f)
   (jj (congrArg Ac.CV.DJ f) (congrArg Ac.CV.DK f)))
   (funext fun v↦(Dj p v).symm.trans ((eq v).trans (Dj q v)))
 have Dg:=Fu inj
 change Ak ℚ ((ℚ×ℚ×ℚ)×({v:Fin n // ¬v∈S}→ ℚ×ℚ))≤_ at Dg
 rw[Fe,Fd] at Dg
 simp only[Fe,Ff,BW,AO,
  FP,FN,FO,nsmul_eq_mul,Gl] at Dg
 omega
lemma RN {n:ℕ} [Ze n] {G:CL (Fin n)}
  (R T:CM (Fin n)) (large:4≤(R∩T).card)
  (edges:(Zf.edges G R T).card+Dp.SW (R∩T).card=2*(R∪T).card) :
  2*n+2≤ G.edgeSet.ncard+Ak ℚ (VI 1 G):=by
 let C:=Zf.qf G R T
 let U:=R∪T
 have l:=RK (by norm_num:(1:ℚ)*1=1) (Zf.graph_le G R T)
 have lu:1< U.card:=by
  have h:=AB (Bg.trans (BP (s₂:=T)):R∩T⊆U)
  omega
 have supp (a b:Fin n) (h:C.Adj a b):a∈U∧b∈U:=by
  rcases h with h|h
  ·exact⟨BA _ h.1,BB _ h.2.1⟩
  ·exact⟨BB _ h.2.1,BA _ h.1⟩
 have dim:=RM C U lu supp
 change C.edgeSet.ncard+Ak ℚ (VI 1 C)≤_ at l
 rw[Zf.Rk] at l
 have hb:U.card≤ n:=by simpa using AD U
 have one:Dp.SW (R∩T).card=1:=by
  simp[Dp.SW,show (R∩T).card≠0 by omega,show (R∩T).card≠1 by omega]
 rw[one] at edges
 change _=2*U.card at edges
 omega
lemma RO {n Zg:ℕ} [Ze n]
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4)
  (ind:Af (Vi W i))
  (qa:Ak ℚ (VI (-1) (Zh i))+(Zh i).edgeSet.ncard=2*n) :
  Ak ℚ (We (Vi W i)).dualCoannihilator+6 =
   4*Ak ℚ (VI (-1) (Zh i))+4:=by
 have counts (j:Fin (Zg+1)) :
   (Zh j).edgeSet.ncard=(Zh 0).edgeSet.ncard+j.val∧(Vi W j).length=2*j.val:=by
  induction j using Fin.induction with
  | zero => simp[Vi]
  | succ k ih =>
   constructor
   ·rw[(W k).Wz,ih.1,Gb,Fin.val_castSucc,Gg]
   ·simp only[Vi,FY,EC,Gb]
    have e:(Vi W k.castSucc).length=2*k.val:=ih.2
    change (Vi W k.castSucc).length+1+1=_
    omega
 have qg:=ind.qg
 rw[(counts i).2] at qg
 have dim:=WB (We (Vi W i))
 have m:=(counts i).1
 omega
lemma RP {n Zg:ℕ} [Ze n] (hn:5≤ n)
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1))
  (sat:GB (Zh i))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4)
  (ind:Af (Vi W i))
  (qa:Ak ℚ (VI (-1) (Zh i))+(Zh i).edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su (Vi W i)) R)
  (P:Za n) (tail:Zb P.Zi⊆R) (j:Fin 4)
  (adj: ∀k,k≠j→(Zh i).Adj (P.Zi k) (P.Zj j))
  (pivot:Zm P.Zi j∉Wf (Vi W i) (P.Zj j)) :
  (skewRead (Zh i)).range=(We (Vi W i)).dualCoannihilator ∧
   SH (Zh i)=(We (Vi W i)).dualCoannihilator:=by
 let G:=Zh i
 let S:=Vi W i
 let T:=SL G R
 have Ag:=Vj W i
 have sep:=VS W i
 have shared:4≤(R∩T).card:=by
  by_contra! Dl
  change (R∩SL (Zh i) R).card<4 at Dl
  exact pivot (RJ gen genT ind Ag sep qa Dd (by omega) P tail j adj)
 obtain⟨CX,_⟩:=SC genT S ind.qg
 have Di:1< R.card:=by have:=SF genT S ind.qg Dd;omega
 have plus:=RN R T shared (RA gen genT CX Ag sep qa Dd Di)
 have balance:=RO W i defect ind qa
 have le:=US gen W i
 have sub:=Cz le
 have sk:=UQ G
 rw[UR hn G sat] at sk
 change Ak ℚ (skewRead G).range≤ Ak ℚ (We S).dualCoannihilator at sub
 change Ak ℚ (We S).dualCoannihilator+6=4*Ak ℚ (VI (-1) G)+4 at balance
 change Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n at qa
 dsimp only[G,S,T] at plus sk balance sub qa
 exact⟨Cw le (by omega),SK hn gen W i sat (by omega)⟩
lemma RQ {n:ℕ} [Ze n]
  (gen:Aa.CQ (Ad (n:=n))) {S:List (Za n)}
  (CX:Zc.CT (Su S)) {B:CM (Fin n)}
  (Dd:Zc.CR (Su S) B) {v:Fin n} (hv:v∈B) :
  ∃P∈S,Zb P.Zi⊆B∧v∈Zb P.Zi:=by
 obtain⟨A,sub,_,eq⟩:=Dd.1
 have vA:v∈Zc.CS A:=by rwa [eq]
 obtain⟨U,hu,hmem⟩:=Bj.mp vA
 obtain⟨P,p,CW⟩:=Sx.mp (sub hu)
 exact⟨P,p,SE gen CX Dd p CW
  (eq▸Zc.Tm hu),Sy CW hmem⟩
lemma RR {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Aa.CQ (Ad (n:=n))) {S:List (Za n)}
  (CX:Zc.CT (Su S)) (Ag: ∀P∈S,P.Ag G)
  (Dh: ∀P∈S,P.CO∈S) {R T:CM (Fin n)}
  (r:Zc.CR (Su S) R) (t:Zc.CR (Su S) T)
  (rt:SL G R⊆T) (tr:SL G T⊆R):SL G R=T∧SL G T=R:=by
 have reverse {B C:CM (Fin n)} (b:Zc.CR (Su S) B)
   (bc:SL G B⊆C):B⊆SL G C:=by
  intro v hv
  obtain⟨P,p,sub,mem⟩:=RQ gen CX b hv
  have Zj:=SN P (Ag P p) sub
  exact SN P.CO (Ag _ (Dh P p)) (Zj.trans bc) mem
 exact⟨Finset.Subset.antisymm rt (reverse t tr),Finset.Subset.antisymm tr (reverse r rt)⟩
lemma RS {n Zg:ℕ} [Ze n] (hn:5≤ n)
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin (Zg+1))
  (sat:GB (Zh i)) (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4)
  (ind:Af (Vi W i))
  (qa:Ak ℚ (VI (-1) (Zh i))+(Zh i).edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su (Vi W i)) R)
  (P:Za n) (tail:Zb P.Zi⊆R) (j:Fin 4)
  (adj: ∀k,k≠j→(Zh i).Adj (P.Zi k) (P.Zj j))
  (pivot:Zm P.Zi j∉Wf (Vi W i) (P.Zj j)):SL (Zh i) R=R:=by
 have CY:=(RP hn gen genT W i sat defect ind qa Dd P tail j adj pivot).2
 have CX:=(SC genT _ ind.qg).1
 have Ag:=Vj W i
 obtain⟨T,t,rt,tr⟩:=SR genT CX CY Ag Dd
 have eq:=(RR genT CX Ag (Vk W i) Dd t rt tr).1
 by_contra ne
 have Dl:=Zc.Tz CX Dd t (by intro e;exact ne (eq.trans e.symm))
 apply pivot
 refine RJ gen genT ind Ag (VS W i) qa Dd ?_ P tail j adj
 rw[eq]
 omega
end LI
namespace LI
def RT {n:ℕ} (p:Fin 4↪Fin n) (j:Fin 4):CM (Fin n) :=
 (Zb p).erase (p j)
lemma RU {n:ℕ} (p:Fin 4↪Fin n) (i j:Fin 4) :
  p i∈RT p j↔i≠j:=by simp[RT,Zb,p.injective.eq_iff]
lemma RV {n:ℕ} [Ze n] (p:Fin 4↪Fin n) (j:Fin 4) :
  qb (Zm p j)=Zd.CN Ad (RT p j):=by
 let q:=Ab.CW j
 have neq₁:q 0≠q 1:=(Ab.Zt j).1.ne (by decide)
 have neq₂:q 0≠q 2:=(Ab.Zt j).1.ne (by decide)
 have neq₃:q 1≠q 2:=(Ab.Zt j).1.ne (by decide)
 have key: ∀v,v∈RT p j↔ ∃k:Fin 3,p (q k)=v:=by
  intro v
  constructor
  ·intro hv
   obtain⟨ne,hs⟩:=Bk.mp hv
   obtain⟨i,_,rfl⟩:=Bm.mp hs
   obtain⟨k,e⟩:=((Ab.Zt j).2 i).mpr (fun e↦ne (congrArg p e))
   exact⟨k,congrArg p e⟩
  ·rintro⟨k,rfl⟩
   exact (RU p _ j).mpr (((Ab.Zt j).2 _).mp ⟨k,rfl⟩)
 have set:RT p j={p (q 0),p (q 1),p (q 2)}:=by
  ext v
  rw[key]
  simp only[Bo,By]
  constructor
  ·rintro⟨k,rfl⟩
   fin_cases k<;>simp
  ·rintro (rfl|rfl|rfl)
   ·exact⟨0,rfl⟩
   ·exact⟨1,rfl⟩
   ·exact⟨2,rfl⟩
 have row:Zm p j=Zd.Tc Ad (p (q 0)) (p (q 1)) (p (q 2)):=by ext f;rfl
 rw[set,row,qb]
 exact Zd.Tf (p.injective.ne neq₁) (p.injective.ne neq₂) (p.injective.ne neq₃)
  ((Xb n).ne (p.injective.ne neq₁))
lemma RW {n:ℕ} [Ze n] {S:List (Za n)}
  {P:Za n} (mem:P∈S) (v:Fin n):P.Dn v≤ Wf S v:=by
 induction S with
 | nil => contradiction
 | cons Q S ih =>
  rcases EG.mp mem with rfl|mem
  ·exact le_sup_left
  ·exact (ih mem).trans le_sup_right
lemma RX {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) {S:List (Za n)} (ind:Af S)
  (Dh: ∀P∈S,P.CO∈S) (CY: ∀P∈S,P.Ag G)
  (old: ∀j,j≠1→ Zm W.CP.Zi j∈Wf S (W.CP.Zj j)) :
  ∃j,j≠0∧Zm W.CP.Zj j∉Wf S (W.CP.Zi j):=by
 let P:=W.CP
 obtain⟨Q,hQ,le,CN⟩:=Vd ind Dh P 1 old
 obtain⟨m,matchTail,matchHead⟩:=Ve le
 have same (j:Fin 4) (hj:j≠1):=matchHead j (CN j hj)
 let u:=P.Zj 1
 let w:=Q.Zj (m 1)
 let z:=P.Zj 0
 have uw:u≠w:=by
  intro e
  have a:=CY Q hQ (m 0) (m 1) (m.injective.ne (by decide))
  rw[matchTail 0] at a
  change G.Adj (P.Zi 0) w at a
  rw[←e] at a
  exact W.missing (by simpa only[P,u,W.Wu,W.DA] using a)
 have uz:u≠z:=P.Zj.injective.ne (by decide)
 have wz:w≠z:=by
  dsimp[w,z]
  rw[same 0 (by decide)]
  exact Q.Zj.injective.ne (m.injective.ne (by decide))
 let r:=Zd.Tc Ad u w z
 have nonzero:r≠0:=Zd.Te uz wz ((Xb n).ne uw)
 have sharedRow (k x:Fin 4) (k₀:k≠0) (k₁:k≠1) (xk:x≠k) (x₀:x≠0) (x₁:x≠1)
   (hk:Zm P.Zj k∈Wf S (P.Zi k)):r∈Wf S (P.Zi k):=by
  let A:=RT P.Zj k
  let B:=RT Q.Zj (m k)
  have Ep (j:Fin 4) (jk:j≠k) (j₁:j≠1):P.Zj j∈A∩B:=by
   refine Br.mpr ⟨(RU _ _ _).mpr jk,?_⟩
   rw[same j j₁]
   exact (RU _ _ _).mpr (m.injective.ne jk)
  have pz:z∈A∩B:=Ep 0 k₀.symm (by decide)
  have px:P.Zj x∈A∩B:=Ep x xk x₁
  have hu:u∈A:=(RU _ _ _).mpr k₁.symm
  have hw:w∈B:=(RU _ _ _).mpr (m.injective.ne k₁.symm)
  have zr:({u,w,z}:CM (Fin n))⊆A∪B:=by
   simp[Ba,Bz,hu,hw,(Br.mp pz).1]
  have hr:=Zd.UX Ad zr (Zd.Td Ad u w z)
  rw[Zd.Ta (Xb n) (P.Zj.injective.ne x₀.symm) pz px] at hr
  have al:Zd.CN Ad A≤ Wf S (P.Zi k):=by
   change Zd.CN Ad (RT P.Zj k)≤_
   rw[←RV,qb,CJ]
   exact hk
  have bl:Zd.CN Ad B≤ Wf S (P.Zi k):=by
   change Zd.CN Ad (RT Q.Zj (m k))≤_
   rw[←RV,←matchTail k]
   change qb (Zm Q.CO.Zi (m k))≤ Wf S (Q.CO.Zj (m k))
   rw[←Q.CO.Wb]
   exact RW (Dh Q hQ) _
  exact sup_le al bl hr
 by_contra! no
 have a:=sharedRow 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (no 2 (by decide))
 have b:=sharedRow 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (no 3 (by decide))
 exact nonzero ((Cu.mp (WU ind (P.Zi.injective.ne (by decide)))) _ a b)
end LI
namespace LI
lemma RY {n:ℕ} {G:CL (Fin n)} (P:Za n)
  (R:CM (Fin n)) (tail:Zb P.Zi⊆R) (a b:Fin 4)
  (adj: ∀i j,i≠j→(i≠a∨j≠b)→ G.Adj (P.Zi i) (P.Zj j)) :
  Zb P.Zj⊆SL G R:=by
 intro v hv
 obtain⟨j,_,rfl⟩:=Bm.mp hv
 have two: ∀(a j:Fin 4),∃i k:Fin 4,i≠k∧i≠a∧i≠j∧k≠a∧k≠j:=by decide
 obtain⟨i,k,ne,ia,ij,ka,kj⟩:=two a j
 exact SM.mpr ⟨P.Zi i,tail (Bn _ (BC _)),
  P.Zi k,tail (Bn _ (BC _)),P.Zi.injective.ne ne,
  adj i j ij (Or.inl ia),adj k j kj (Or.inl ka)⟩
lemma RZ {n Zg:ℕ} [Ze n] (hn:5≤ n)
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (k:Fin Zg)
  (sat:GB (Zh k.castSucc)) (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4)
  (ind:Af (Vi W k.castSucc))
  (qa:Ak ℚ (VI (-1) (Zh k.castSucc))+(Zh k.castSucc).edgeSet.ncard=2*n)
  (DV:Ah (We (Vi W k.castSucc)) ((W k).CP.CN⊔(W k).CP.CO.CN)=0) :
  ∃R,Zc.CR (Su (Vi W k.castSucc)) R ∧
   SL (Zh k.castSucc) R=R ∧
   Zb (W k).CP.Zi∪Zb (W k).CP.Zj⊆R:=by
 let S:=Vi W k.castSucc
 let D:=We S
 let G:=Zh k.castSucc
 let P:=(W k).CP
 have all:P.CN⊔P.CO.CN≤ D:=by
  have sum:=WG D (P.CN⊔P.CO.CN)
  change Ah D (P.CN⊔P.CO.CN)=0 at DV
  rw[DV,add_zero] at sum
  exact le_sup_right.trans (le_of_eq (Cw le_sup_left sum.symm).symm)
 have CX:=(SC genT S ind.qg).1
 have pick (Q:Za n) (sub:Q.CN≤ D) (a b j:Fin 4) (jb:j≠b)
   (edges: ∀i j,i≠j→(i≠a∨j≠b)→ G.Adj (Q.Zi i) (Q.Zj j))
   (pivot:Zm Q.Zi j∉Wf S (Q.Zj j)) :
   ∃R,Zc.CR (Su S) R∧SL G R=R ∧
    Zb Q.Zi⊆R∧Zb Q.Zj⊆R:=by
  obtain⟨R,Dd,tail⟩:=Aa.Sj genT (Sv S) CX
   (by rw[SA];decide:3≤(Zb Q.Zi).card) (by
    rw[←Sq,←Sw]
    exact sub)
  have self:=RS hn gen genT W k.castSucc sat defect ind qa Dd Q tail j
   (fun i ne↦edges i j ne (Or.inr jb)) pivot
  exact⟨R,Dd,self,tail,fun _ hv↦self▸RY Q R tail a b edges hv⟩
 by_cases first: ∀j,j≠1→ Zm P.Zi j∈Wf S (P.Zj j)
 ·obtain⟨j,hp,row⟩:=RX (W k) ind (Vk W k.castSucc)
   (Vj W k.castSucc) first
  have adj (i j:Fin 4) (ne:i≠j) (hold:i≠1∨j≠0):G.Adj (P.CO.Zi i) (P.CO.Zj j) :=
   ((W k).Wy ne.symm (hold.elim Or.inr Or.inl)).symm
  obtain⟨R,Dd,self,head,tail⟩:=pick P.CO (le_sup_right.trans all) 1 0 j hp adj row
  exact⟨R,Dd,self,Cp tail head⟩
 ·push Not at first
  obtain⟨j,hp,row⟩:=first
  obtain⟨R,Dd,self,tail,head⟩:=pick P (le_sup_left.trans all) 0 1 j hp
   (fun _ _ ne hold↦(W k).Wy ne hold) row
  exact⟨R,Dd,self,Cp tail head⟩
lemma Qa {n Zg:ℕ} [Ze n]
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (j:Fin (Zg+1))
  (start:Ak ℚ (VI (-1) (Zh 0))+(Zh 0).edgeSet.ncard=2*n)
  (DU: ∀k,k.castSucc< j →
   Ak ℚ (VI (-1) (Zh k.succ))< Ak ℚ (VI (-1) (Zh k.castSucc)) ∧
   Ah (We (Vi W k.castSucc)) ((W k).CP.CN⊔(W k).CP.CO.CN)=4) :
  Af (Vi W j) ∧
   Ak ℚ (VI (-1) (Zh j))+(Zh j).edgeSet.ncard=2*n:=by
 induction j using Fin.induction with
 | zero => exact⟨.nil,start⟩
 | succ k ih =>
  obtain⟨ind,prev⟩:=ih (fun i hi↦DU i (hi.trans k.castSucc_lt_succ))
  obtain⟨Eb,drop⟩:=DU k k.castSucc_lt_succ
  let S:=Vi W k.castSucc
  let D:=We S
  let P:=(W k).CP
  let Q:=P.CO
  have actual:D⊔(P.CN⊔Q.CN)=(Q.CN⊔D)⊔P.CN:=by ac_rfl
  have drop₁:=WH (Q.CN⊔D) P.CN
  have drop₂:=WH D Q.CN
  have rankP:Ak ℚ P.CN=2:=XY P.Zi
  have rankQ:Ak ℚ Q.CN=2:=XY Q.Zi
  rw[rankP] at drop₁
  rw[rankQ] at drop₂
  have h:=WG D (P.CN⊔Q.CN)
  have h₁:=WG (Q.CN⊔D) P.CN
  have h₂:=WG D Q.CN
  change Ah D (P.CN⊔Q.CN)=4 at drop
  rw[drop,actual] at h
  rw[sup_comm D Q.CN] at h₂
  have first:=Vg D Q.CN (by rw[rankQ];omega)
  have qP:=Vg (Q.CN⊔D) P.CN (by rw[rankP];omega)
  exact⟨.cons qP (.cons first ind),Rs (W k) prev Eb⟩
end LI
namespace LI
lemma Qb {n:ℕ} [Ze n] {A B:CM (Fin n)}
  (contacts:2≤(A∩B).card) (dis:Disjoint (Zd.CN Ad A) (Zd.CN Ad B)) :
  (A∩B).card=2∧Zd.CN Ad (A∪B) =
   Zd.CN Ad A⊔Zd.CN Ad B:=by
 obtain⟨a,ha,b,hb,ab⟩:=BI.mp (by omega:1<(A∩B).card)
 obtain⟨aA,aB⟩:=Br.mp ha
 obtain⟨bA,bB⟩:=Br.mp hb
 have union:=Zd.Ta (Xb n) ab ha hb
 have eq:=CA (Zd.CN Ad A) (Zd.CN Ad B)
 rw[dis.eq_bot,finrank_bot,add_zero,←union] at eq
 have lab:=(Xb n).ne ab
 rw[Zd.Tb lab aA bA,Zd.Tb lab aB bB,
  Zd.Tb lab (BA _ aA) (BA _ bA)] at eq
 have ac:=AB (Bg:A∩B⊆A)
 have bc:=AB (Bh:A∩B⊆B)
 have DX:=AL A B
 exact⟨by omega,union⟩
end LI
namespace LI
def Qc {n:ℕ} (S:List (Za n)) (R:CM (Fin n)):CL (Fin n) :=
 ji (fun a b↦ ∃P∈Ru S R,∃i j,i≠j∧P.Zi i=a∧P.Zj j=b)
lemma Qd {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {S:List (Za n)} (ind:Af S)
  (Ag: ∀P∈S,P.Ag G) (sep: ∀P∈S,∀i j,P.Zi i≠P.Zj j)
  (Dh: ∀P∈S,P.CO∈S) (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {R:CM (Fin n)} (Dd:Zc.CR (Su S) R) (self:SL G R=R) :
  Qc S R=Zf.qf G R R∧(Qc S R).edgeSet.ncard+1=2*R.card:=by
 let K:=Qc S R
 let C:=Zf.qf G R R
 have CX:=(SC genT S ind.qg).1
 have Di:1< R.card:=by have:=SF genT S ind.qg Dd;omega
 have bs (P:Za n) (mem:P∈Ru S R):Zb P.Zj⊆R:=by
  have e:=Rv.mp mem
  exact self▸SN P (Ag P e.1) e.2
 have cross (a b:Fin n) (adj:K.Adj a b):(a∈R∧b∈R)∧G.Adj a b:=by
  change a≠b∧((∃P∈Ru S R,∃i j,i≠j∧P.Zi i=a∧P.Zj j=b) ∨
   (∃P∈Ru S R,∃i j,i≠j∧P.Zi i=b∧P.Zj j=a)) at adj
  rcases adj.2 with⟨P,mem,i,j,ne,rfl,rfl⟩|⟨P,mem,i,j,ne,rfl,rfl⟩
  ·exact⟨⟨(Rv.mp mem).2 (Bn _ (BC i)),
    bs P mem (Bn _ (BC j))⟩,Ag P (Rv.mp mem).1 i j ne⟩
  ·exact⟨⟨bs P mem (Bn _ (BC j)),
    (Rv.mp mem).2 (Bn _ (BC i))⟩,
    (Ag P (Rv.mp mem).1 i j ne).symm⟩
 have Df:K≤ C:=fun a b e↦Or.inl ⟨(cross a b e).1.1,(cross a b e).1.2,(cross a b e).2⟩
 have minusK:=Rr (fun a b e↦(cross a b e).2) qa
 have cube (P:Za n) (p:P∈Ru S R):P.Ag K :=
  fun i j e↦⟨sep P (Rv.mp p).1 i j,Or.inl ⟨P,p,i,j,e,rfl,rfl⟩⟩
 have selfK:SL K R=R:=by
  apply Finset.Subset.antisymm
  ·intro v h
   obtain⟨a,_,_,_,_,av,_⟩:=SM.mp h
   exact (cross a v av).1.2
  ·intro v h
   obtain⟨P,p,tail,hv⟩:=RQ genT CX Dd h
   have Zj:=bs P (Rv.mpr ⟨p,tail⟩)
   exact SN P.CO (cube P.CO (Rv.mpr ⟨Dh P p,Zj⟩)) Zj hv
 have nG:=RA gen genT CX Ag sep qa Dd Di
 have nK:=Rz gen genT CX cube sep minusK Dd Di
 change (Zf.edges G R (SL G R)).card+_=_ at nG
 change (Zf.edges K R (SL K R)).card+_=_ at nK
 rw[self,Be,Finset.union_self,←Zf.Rk] at nG
 rw[selfK,Be,Finset.union_self,←Zf.Rk] at nK
 have Kgraph:Zf.qf K R R=K:=le_antisymm (Zf.graph_le K R R)
  (fun a b e↦Or.inl ⟨(cross a b e).1.1,(cross a b e).1.2,e⟩)
 rw[Kgraph] at nK
 have one:Dp.SW R.card=1:=by
  simp[Dp.SW,show R.card≠0 by omega,show R.card≠1 by omega]
 rw[one] at nK nG
 change C.edgeSet.ncard+1=2*R.card at nG
 have eq:C.edgeSet.ncard=K.edgeSet.ncard:=Gk (nG.trans nK.symm)
 exact⟨SimpleGraph.edgeSet_injective (Set.eq_of_subset_of_ncard_le (Fm Df) (le_of_eq eq)),nK⟩
end LI
namespace LI
lemma Qe {n:ℕ} [Ze n] {N:CM (Fin n)} {a b c:Fin n}
  (ha:a∈N) (hb:b∈N) (hc:c∈N):XG a b c∈Zd.CN Ad N:=by
 rw[Zd.CN,CC]
 intro f hf
 obtain⟨p,q,e⟩:=Zd.UW.mp hf
 change XF a b c f=0
 rw[XF,e a ha,e b hb,e c hc]
 ring
lemma Qf {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (ind:Af L) (Ag: ∀P∈L,P.Ag G)
  {R:CM (Fin n)} {u v a b c:Fin n} (uv:u≠v) (ab:a≠b) (ac:a≠c) (bc:b≠c)
  (aR:a∈R) (bR:b∈R) (cR:c∈R) (au:G.Adj a u) (bu:G.Adj b u) (cu:G.Adj c u)
  (av:G.Adj a v) (bv:G.Adj b v) (cv:G.Adj c v) :
  0< RG G L R u∨0< RG G L R v:=by
 by_contra h
 have mem {w:Fin n} (z:RG G L R w=0) (aw:G.Adj a w) (bw:G.Adj b w) (cw:G.Adj c w) :
   XG a b c∈Wf L w:=by
  have inc:=(RB (fun Q↦decide (Zb Q.Zi⊆R)) L).2 w
  change Wf (Ru L R) w≤ Wf L w at inc
  apply inc
  rw[RI Ag (SM.mpr ⟨a,aR,b,bR,ab,aw,bw⟩) z]
  exact Qe (Zf.Rm.mpr ⟨aR,aw⟩)
   (Zf.Rm.mpr ⟨bR,bw⟩) (Zf.Rm.mpr ⟨cR,cw⟩)
 exact WZ ab ac bc (Cu.mp (WU ind uv) _
  (mem (by omega) au bu cu) (mem (by omega) av bv cv))
end LI
namespace LI
lemma Qg {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) {S:List (Za n)} (ind:Af S)
  (Dh: ∀P∈S,P.CO∈S) (CY: ∀P∈S,P.Ag G)
  (left: ∀j,j≠1→ Zm W.CP.Zi j∈Wf S (W.CP.Zj j))
  (right: ∀j,j≠0→ Zm W.CP.Zj j∈Wf S (W.CP.Zi j)):False:=by
 obtain⟨j,h,bad⟩:=RX W ind Dh CY left
 exact bad (right j h)
end LI
namespace LI
open Zf
def Dc {n:ℕ} (P:Za n) (x y:Fin n) :=
 ∃i j,i≠j∧P.Zi i=x∧P.Zj j=y
def Ai {n:ℕ} (S:List (Za n)) (x y:Fin n) :=
 ∃P∈S,Dc P x y
def Qh {n:ℕ} (S:List (Za n)):=ji (Ai S)
lemma Qi {n:ℕ} [Ze n] (S:List (Za n)) (v:Fin n) :
  Wf S v≤ Wh {x|Ai S x v}:=by
 induction S with
 | nil => exact bot_le
 | cons P S ih =>
  refine sup_le ?_ (ih.trans (Wi ?_))
  ·by_cases h: ∃j,P.Zj j=v
   ·obtain⟨j,rfl⟩:=h
    rw[P.Wb]
    refine CI.mpr ?_
    rintro _ rfl
    exact Wi (by rintro _ ⟨i,ne,rfl⟩;exact⟨P,EI,i,j,ne,rfl,rfl⟩)
     (Wj P.Zi j)
   ·rw[P.WN v h];exact bot_le
  ·rintro _ ⟨Q,h,e⟩;exact⟨Q,EH _ h,e⟩
lemma Qj {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (Ag: ∀P∈L,P.Ag G)
  {R T:CM (Fin n)} (Zj: ∀P∈Ru L R,Zb P.Zj⊆T)
  (ports:T⊆SL G R)
  {r:ℕ} (qg:(∑ v,Ak ℚ (Wf (Ru L R) v))=r) :
  (∑ v∈T,RG G L R v)+2*T.card+r =
   (edges G R T).card+(internal G (R∩T)).card:=by
 let S:=Ru L R
 let q (v:Fin n):=Ak ℚ (Wf S v)
 have hq: ∑ v∈T,q v=r:=by
  rw[Fa (BR T) (fun v _ hv↦ ?_)]
  ·exact qg
  ·have off: ∀P∈S,v∉Zb P.Zj:=fun P h e↦hv (Zj P h e)
   simp[q,RF S v off]
 have lower (v:Fin n) (hv:v∈T) :
   (Rl G R v).card=RG G L R v+2+q v:=by
  obtain⟨a,ha,b,hb,ab,ea,eb⟩:=SM.mp (ports hv)
  let N:=Rl G R v
  have x:a∈N:=Rm.mpr ⟨ha,ea⟩
  have y:b∈N:=Rm.mpr ⟨hb,eb⟩
  have two:1< N.card:=BI.mpr ⟨a,x,b,y,ab⟩
  have le:=Cz (RE S R v
   (fun P h↦Ag P (Rv.mp h).1) (fun P h↦(Rv.mp h).2))
  rw[Zd.Tb ((Xb n).ne ab) x y] at le
  change q v≤ N.card-2 at le
  change N.card=N.card-2-q v+2+q v
  omega
 have sums:=BV (s₁:=T) rfl lower
 rw[BS,BS,BW,hq,nsmul_eq_mul,
  ←Rn,Rj] at sums
 simp only[Gl] at sums
 rw[Go T.card 2] at sums
 exact sums.symm
lemma Qk {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (ind:Af L) (Ag: ∀P∈L,P.Ag G)
  {R T:CM (Fin n)} (Zj: ∀P∈Ru L R,Zb P.Zj⊆T)
  (ports:T⊆SL G R) :
  (∑ v∈T,RG G L R v)+2*T.card+4*(Ru L R).length ≤
   G.edgeSet.ncard+(internal G (R∩T)).card:=by
 have h:=Qj Ag Zj ports (ind.filter _).RC
 rw[←Rk] at h
 exact h.le.trans (Gj (FK (Fm (graph_le G R T))) _)
lemma Ql {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (ind:Af L) (Ag: ∀P∈L,P.Ag G)
  {R T:CM (Fin n)} (Zj: ∀P∈Ru L R,Zb P.Zj⊆T)
  (ports:T⊆SL G R) (split:(R∩T).card=2)
  (Di:R.card=2*(Ru L R).length+2)
  (Ee:G.edgeSet.ncard+1=2*(R∪T).card) :
  (∀v∈T,RG G L R v=0)∧(internal G (R∩T)).card=1:=by
 have sums:=Qk ind Ag Zj ports
 have upper:=Ro G (R∩T)
 rw[split,show jz 2 2=1 by decide] at upper
 have:=AL R T
 exact⟨Ca.mp (by omega),by omega⟩
lemma Qm {n:ℕ} [Ze n] {G:CL (Fin n)}
  {L:List (Za n)} (Ag: ∀P∈L,P.Ag G) {R T:CM (Fin n)}
  (zero: ∀v∈T,RG G L R v=0)
  (Eh: ∀v∈T,∃P∈Ru L R,v∈Zb P.Zj)
  {x v:Fin n} (hx:x∈R) (hv:v∈T) (e:G.Adj x v) :
  Ai (Ru L R) x v:=by
 obtain⟨P,hP,h⟩:=Eh v hv
 obtain⟨j,_,rfl⟩:=Bm.mp h
 obtain⟨a,b,c,ab,ac,bc,aj,bj,cj,_⟩:=Vc j
 let N:=Rl G R (P.Zj j)
 have old (i:Fin 4) (ij:i≠j):P.Zi i∈N :=
  Rm.mpr ⟨(Rv.mp hP).2 (Bn _ (BC i)),
   Ag P (Rv.mp hP).1 i j ij⟩
 have ports:=SN P (Ag P (Rv.mp hP).1) (Rv.mp hP).2
  (Bn _ (BC j))
 by_contra no
 have ne (i:Fin 4) (ij:i≠j):P.Zi i≠x:=fun eq↦no ⟨P,hP,i,j,ij,eq,rfl⟩
 have sub:{P.Zi a,P.Zi b,x}⊆N:=by
  simp[Ba,old a aj,old b bj,show x∈N from Rm.mpr ⟨hx,e⟩]
 have row:=Zd.UX Ad sub (Zd.Td Ad _ _ _)
 change _∈Zd.CN Ad (Rl G R (P.Zj j)) at row
 rw[←RI Ag ports (zero _ hv)] at row
 have hzero:=Qi _ _ row (XT x)
  (fun u hu↦if_neg (fun (eq:u=x)↦no (eq▸hu)))
 exact ((Xb n).ne (P.Zi.injective.ne ab)) (sub_eq_zero.mp (by
  simpa[Zd.Tc,XT,ne a aj,ne b bj] using hzero))
end LI
namespace LI
def Zk {n:ℕ} (S:List (Za n)):CM (Fin n) :=
 (S.map (fun P↦Zb P.Zi)).foldr (·∪ ·) ∅
def Zl {n:ℕ} (S:List (Za n)):=Zk (S.map Za.CO)
lemma Qn {n:ℕ} {S:List (Za n)} {x y:Fin n} (d:Ai S x y) :
  x∈Zk S∧y∈Zl S:=by
 induction S with
 | nil => obtain⟨P,h,_⟩:=d;contradiction
 | cons P S ih =>
  obtain⟨Q,h,e⟩:=d
  rcases EG.mp h with rfl|h
  ·obtain⟨i,j,_,rfl,rfl⟩:=e
   exact⟨BA _ (Bn _ (BC i)),
    BA _ (Bn _ (BC j))⟩
  ·have r:=ih ⟨Q,h,e⟩
   exact⟨BB _ r.1,BB _ r.2⟩
lemma Qo {n:ℕ} {P:Za n} {S:List (Za n)} {x y:Fin n}
  (e:Ai (P::S) x y):Dc P x y∨Ai S x y:=by
 obtain⟨Q,h,f⟩:=e
 rcases EG.mp h with rfl|h
 ·exact Or.inl f
 ·exact Or.inr ⟨Q,h,f⟩
def Qp {n:ℕ} (P:Za n) (S:List (Za n)):Prop :=
 (Zb P.Zi∩Zk S).card=2 ∧
 (Zb P.Zj∩Zl S).card=2 ∧
 ∀x∈Zb P.Zi∩Zk S,∀y∈Zb P.Zj∩Zl S,
  Dc P x y∧Ai S x y
private inductive Qq {n:ℕ} (Q:Za n):List (Za n)→ Prop
 | root:Qq Q [Q]
 | step {P S}:Qq Q S→ Qp P S→ Qq Q (P::S)
lemma Qr {n:ℕ} {P:Za n} {A B:CM (Fin n)}
  (ha:A.card=2) (_hb:B.card=2) (all: ∀x∈A,∀y∈B,Dc P x y)
  {x y z:Fin n} (hy:y∈B) (hz:z∈B) (xy:Dc P x y) (xz:Dc P x z)
  (out:x∉A):y=z:=by
 obtain⟨i,j,ij,rfl,rfl⟩:=xy
 obtain⟨i',k,ik,e,rfl⟩:=xz
 obtain rfl:=P.Zi.injective e
 by_contra ne
 have jk:j≠k:=fun e↦ne (congrArg P.Zj e)
 obtain⟨a,ah,b,bh,ab⟩:=BI.mp (by omega:1< A.card)
 have get {u:Fin n} (h:u∈A): ∃l,P.Zi l=u∧l≠j∧l≠k:=by
  obtain⟨l,s,ls,rfl,es⟩:=all u h _ hy
  obtain⟨m,t,mt,em,et⟩:=all _ h _ hz
  exact⟨l,rfl,by rwa [←P.Zj.injective es],by rwa [←P.Zi.injective em,←P.Zj.injective et]⟩
 obtain⟨l,rfl,lj,lk⟩:=get ah
 obtain⟨m,rfl,mj,mk⟩:=get bh
 have lm:l≠m:=fun e↦ab (congrArg P.Zi e)
 have Eh: ∀i j k l m:Fin 4,i≠j→ i≠k→ j≠k→ l≠j→ l≠k→ m≠j→ m≠k →
   l≠m→ i=l∨i=m:=by decide
 rcases Eh _ _ _ _ _ ij ik jk lj lk mj mk lm with rfl|rfl
 ·exact out ah
 ·exact out bh
lemma Qs {n:ℕ} {P:Za n} {x y:Fin n} (h:Dc P x y) :
  Dc P.CO y x:=by
 obtain⟨i,j,ij,rfl,rfl⟩:=h
 exact⟨j,i,ij.symm,rfl,rfl⟩
lemma Qt {n:ℕ} {Q:Za n} {S:List (Za n)}
  (ord:Qq Q S) (sep: ∀P∈S,∀i j,P.Zi i≠P.Zj j)
  {a b x:Fin n} (ha:a∈Zb Q.Zi) (hb:b∈Zb Q.Zi)
  (ab:a≠b) (xa:x≠a) (xb:x≠b) :
  a∈Zk S∧b∈Zk S ∧
  (Ai S a b→ Ai S b a→ Ai S x a→ Ai S x b→ False):=by
 induction ord with
 | root =>
  refine⟨BA _ ha,BA _ hb,?_⟩
  rintro⟨P,h,i,j,_,_,e⟩
  obtain rfl:=EM.mp h
  obtain⟨k,_,f⟩:=Bm.mp hb
  exact (sep _ EI k j (f.trans e.symm)).elim
 | @step P S _ DW ih =>
  obtain⟨aS,bS,old⟩:=ih (fun U h↦sep U (EH _ h))
  refine⟨BB _ aS,BB _ bS,?_⟩
  intro p q r s
  let A:=Zb P.Zi∩Zk S
  let B:=Zb P.Zj∩Zl S
  have sq: ∀u∈A,∀v∈B,Dc P u v:=fun u hu v hv↦(DW.2.2 u hu v hv).1
  have prev {u v:Fin n} (d:Ai (P::S) u v) (hu:u∈Zk S) (hv:v∈Zl S) :
    Ai S u v:=by
   rcases Qo d with⟨i,j,_,rfl,rfl⟩|e
   ·exact (DW.2.2 _ (Br.mpr ⟨Bn _ (BC i),hu⟩)
     _ (Br.mpr ⟨Bn _ (BC j),hv⟩)).2
   ·exact e
  have head {u v:Fin n} (hu:u∈Zk S) (hv:x∈Zk S) (ne:x≠u)
    (e:Ai (P::S) u v) (f:Ai (P::S) x v):v∈Zl S:=by
   by_contra no
   have i:=(Qo e).resolve_right fun h↦no (Qn h).2
   have j:=(Qo f).resolve_right fun h↦no (Qn h).2
   have mem {w:Fin n} (d:Dc P w v) (h:w∈Zk S):w∈A:=by
    obtain⟨l,_,_,rfl,_⟩:=d
    exact Br.mpr ⟨Bn _ (BC l),h⟩
   exact ne (Qr (P:=P.CO) DW.2.1 DW.1
    (fun y hy z hz↦Qs (sq z hz y hy)) (mem j hv) (mem i hu) (Qs j) (Qs i)
    (fun h↦no (Br.mp h).2))
  by_cases hx:x∈Zk S
  ·have aH:=head bS hx xb q r
   have bH:=head aS hx xa p s
   exact old (prev p aS bH) (prev q bS aH) (prev r hx aH) (prev s hx bH)
  ·have i:=(Qo r).resolve_right fun h↦hx (Qn h).1
   have j:=(Qo s).resolve_right fun h↦hx (Qn h).1
   have mem {u v:Fin n} (d:Dc P x u) (f:Dc P x v)
     (e:Ai (P::S) v u):u∈B:=by
    obtain⟨_,l,_,_,el⟩:=d
    obtain⟨_,k,_,_,ek⟩:=f
    have z:=(Qo e).resolve_left (by
     rintro⟨m,_,_,em,_⟩
     exact sep _ EI m k (em.trans ek.symm))
    exact Br.mpr ⟨Bm.mpr ⟨l,BC _,el⟩,(Qn z).2⟩
   exact ab (Qr DW.1 DW.2.1 sq (mem i j q) (mem j i p) i j
    (fun h↦hx (Br.mp h).2))
end LI
namespace LI
lemma Qu {n:ℕ} [Ze n] {S:List (Za n)} {D:qn n}
  (h: ∀P∈S,P.CN≤ D):We S≤ D:=by
 induction S with
 | nil => exact bot_le
 | cons P S ih => exact sup_le (h P EI) (ih fun Q q↦h Q (EH _ q))
lemma Qv {n:ℕ} [Ze n] {L U V:List (Za n)}
  (ind:Af L) (u:U⊆L) (v:V⊆L) (sep: ∀P∈U,P∉V) :
  Disjoint (We U) (We V):=by
 let p:=fun P↦decide (P∈U)
 let q:=fun P↦ !(p P)
 have cut:Disjoint (We (L.filter p)) (We (L.filter q)):=by
  clear u v
  induction ind with
  | nil => exact disjoint_bot_left
  | @cons P S hd _ ih =>
   have add {A B:qn n} (a:A≤ We S) (b:B≤ We S) (d:Disjoint A B) :
     Disjoint (P.CN⊔A) B:=by
    apply Cu.mpr
    intro r m h
    obtain⟨x,hx,y,hy,e⟩:=CH.mp m
    have eq:=WT hd hx (a hy) (Gf _) (b h) (e.trans (zero_add r).symm)
    exact Cu.mp d r (eq.2▸hy) h
   cases e:p P
   ·simpa[Ez,q,e,We] using
     (add (RB q S).1 (RB p S).1 ih.symm).symm
   ·simpa[Ez,q,e,We] using
     add (RB p S).1 (RB q S).1 ih
 exact cut.mono (Qu fun P h↦WR
  (EJ.mpr ⟨u h,decide_eq_true h⟩)) (Qu fun P h↦WR
  (EJ.mpr ⟨v h,by simp[q,p,show P∉U from fun m↦sep P m h]⟩))
lemma Qw {n:ℕ} [Ze n] {S:List (Za n)} {Q:Za n}
  (ord:Qq Q S) :
  Zd.CN Ad (Zk S)=We S ∧
  Zd.CN Ad (Zl S)=We (S.map Za.CO):=by
 induction ord with
 | root => simp[Zk,Zl,We,Za.CN,Sq]
 | @step P S _ DW ih =>
  have merge (p:Fin 4↪Fin n) (A:CM (Fin n)) (c:(Zb p∩A).card=2) :
    Zd.CN Ad (Zb p∪A)=CZ p⊔Zd.CN Ad A:=by
   obtain⟨a,ha,b,hb,ab⟩:=BI.mp (by omega:1<(Zb p∩A).card)
   rw[Sq,Zd.Ta (Xb n) ab ha hb]
  change Zd.CN Ad (Zb P.Zi∪Zk S)=CZ P.Zi⊔We S ∧
   Zd.CN Ad (Zb P.Zj∪Zl S) =
    CZ P.Zj⊔We (S.map Za.CO)
  rw[merge _ _ DW.1,merge _ _ DW.2.1,ih.1,ih.2]
  exact⟨rfl,rfl⟩
def Qx {n:ℕ} (P Q:Za n) :=
 ∃A B:CM (Fin n),A.card=2∧B.card=2∧ ∀a∈A,∀b∈B,Dc P a b∧Dc Q a b
def Qy {n:ℕ} (S:List (Za n)) :=
 ∀C:Za n→ Prop,(∃P∈S,C P) →
  (∀P∈S,∀Q∈S,Qx P Q→ C Q→ C P)→ ∀P∈S,C P
lemma Qz {n:ℕ} [Ze n] {L U:List (Za n)}
  (ind:Af L) (Dh: ∀P∈L,P.CO∈L) (sub:U⊆L)
  {P Q F:Za n} (ord:Qq F U) (p:P∈L) (Ef:P∉U) (q:Q∈U)
  (DW:Qx P Q):Qp P U:=by
 obtain⟨A,B,ca,cb,sq⟩:=DW
 have DS (X:Za n) (h:X∈L) (S:List (Za n)) (le:S⊆L) (no:X∉S)
   (R C:CM (Fin n)) (eq:Zd.CN Ad R=We S)
   (Di:C.card=2) (inc:C⊆Zb X.Zi∩R):Zb X.Zi∩R=C:=by
  have dis:=Qv ind (show [X]⊆L by simpa) le (by simpa)
  rw[We,We,sup_eq_left.mpr bot_le,←eq,Za.CN,Sq] at dis
  have c:=(Qb (Di▸AB inc) dis).1
  exact (AS inc (by omega)).symm
 obtain⟨a,ha⟩:=AF.mp (show 0< A.card by omega)
 obtain⟨b,hb⟩:=AF.mp (show 0< B.card by omega)
 have left:=DS P p U sub Ef _ A (Qw ord).1 ca (by
  intro x hx
  obtain⟨⟨i,_,_,e,_⟩,d⟩:=sq x hx b hb
  exact Br.mpr ⟨Bm.mpr ⟨i,BC _,e⟩,(Qn ⟨Q,q,d⟩).1⟩)
 have right:Zb P.Zj∩Zl U=B :=
  DS P.CO (Dh P p) (U.map Za.CO)
   (by intro Y hy;obtain⟨Z,hZ,rfl⟩:=EK.mp hy;exact Dh _ (sub hZ))
   (by
    intro h
    obtain⟨Z,hZ,eq⟩:=EK.mp h
    have zz:Z=P:=congrArg Za.CO eq
    exact Ef (zz▸hZ)) _ B (Qw ord).2 cb (by
     intro y hy
     obtain⟨⟨_,j,_,_,e⟩,d⟩:=sq a ha y hy
     exact Br.mpr ⟨Bm.mpr ⟨j,BC _,e⟩,(Qn ⟨Q,q,d⟩).2⟩)
 unfold Qp
 rw[left,right]
 exact⟨ca,cb,fun x hx y hy↦⟨(sq x hx y hy).1,Q,q,(sq x hx y hy).2⟩⟩
lemma QA {n:ℕ} [Ze n] {L S:List (Za n)}
  (ind:Af L) (Dh: ∀P∈L,P.CO∈L)
  (sub:S⊆L) (Er:Qy S) {F:Za n} (f:F∈S) :
  ∃U,Qq F U∧U⊆S∧S⊆U:=by
 have grow (k:ℕ) (U:List (Za n)) (ord:Qq F U)
   (inc:U⊆S) (Dg:n< k+(Zk U).card): ∃V,Qq F V∧V⊆S∧S⊆V:=by
  induction k generalizing U with
  | zero =>
   have card:=AD (Zk U)
   rw[FO] at card
   omega
  | succ k ih =>
   by_cases h:S⊆U
   ·exact⟨U,ord,inc,h⟩
   have next: ∃P∈S,P∉U∧ ∃Q∈U,Qx P Q:=by
    by_contra! no
    apply h
    have ne:U≠[]:=by cases ord<;>simp
    obtain⟨Q,q⟩: ∃Q,Q∈U:=by cases U with|nil => contradiction|cons Q _ => exact⟨Q,EI⟩
    exact fun _ m↦Er (·∈U) ⟨Q,inc q,q⟩ (fun P p Y _ e y↦by
     by_contra Ef
     exact no P p Ef Y y e) _ m
   obtain⟨P,p,no,Q,q,sq⟩:=next
   have j:=Qz ind Dh (fun _ m↦sub (inc m)) ord (sub p) no q sq
   refine ih (P::U) (.step ord j) (by simpa only[List.cons_subset] using And.intro p inc) ?_
   change n< k+(Zb P.Zi∪Zk U).card
   have e:=AL (Zb P.Zi) (Zk U)
   rw[SA,j.1] at e
   omega
 exact grow (n+1) [F] .root (by simpa using f) (by omega)
end LI
namespace LI
open Zf
lemma QB {n:ℕ} {F:Za n} {S:List (Za n)}
  (ord:Qq F S) {a b y z:Fin n} (ab:a≠b) (yz:y≠z)
  (ay:Ai S a y) (by':Ai S b y) (az:Ai S a z) (bz:Ai S b z) :
  ∃P∈S,a∈Zb P.Zi∧b∈Zb P.Zi ∧
   Dc P a y∧Dc P b y∧Dc P a z∧Dc P b z:=by
 induction ord with
 | root =>
  have u:=(Qn ay).1
  have v:=(Qn bz).1
  have recover {i j:Fin n} (e:Ai [F] i j):Dc F i j:=by
   obtain⟨P,p,d⟩:=e
   exact EM.mp p▸d
  exact⟨F,EI,by simpa[Zk] using u,by simpa[Zk] using v,
   recover ay,recover by',recover az,recover bz⟩
 | @step P S _ DW ih =>
  let A:=Zb P.Zi∩Zk S
  let B:=Zb P.Zj∩Zl S
  have sq: ∀u∈A,∀v∈B,Dc P u v:=fun u hu v hv↦(DW.2.2 u hu v hv).1
  have mem {u v:Fin n} (d:Dc P u v) :
    u∈Zb P.Zi∧v∈Zb P.Zj:=by
   obtain⟨i,j,_,rfl,rfl⟩:=d
   exact⟨Bn _ (BC i),Bn _ (BC j)⟩
  have tail {u v:Fin n} (d:Ai (P::S) u v) (h:u∉Zk S):Dc P u v :=
   (Qo d).resolve_right fun e↦h (Qn e).1
  have Ef {u w:Fin n} (h:u∉Zk S)
    (p:Ai (P::S) u y) (q:Ai (P::S) u z)
    (r:Ai (P::S) w y) (s:Ai (P::S) w z):w∈Zb P.Zi:=by
   by_contra no
   have yS:=(Qn ((Qo r).resolve_left fun e↦no (mem e).1)).2
   have zS:=(Qn ((Qo s).resolve_left fun e↦no (mem e).1)).2
   exact yz (Qr DW.1 DW.2.1 sq
    (Br.mpr ⟨(mem (tail p h)).2,yS⟩) (Br.mpr ⟨(mem (tail q h)).2,zS⟩)
    (tail p h) (tail q h) (fun e↦h (Br.mp e).2))
  have here {u v:Fin n} (e:Ai (P::S) u v)
    (x:u∈Zb P.Zi) (y:v∈Zb P.Zj):Dc P u v:=by
   rcases Qo e with d|d
   ·exact d
   ·exact sq _ (Br.mpr ⟨x,(Qn d).1⟩) _ (Br.mpr ⟨y,(Qn d).2⟩)
  by_cases ha:a∈Zk S
  ·by_cases hb:b∈Zk S
   ·have prev {u v:Fin n} (d:Ai (P::S) u v) (hu:u∈Zk S)
      (hv:v∈Zl S):Ai S u v:=by
     rcases Qo d with e|e
     ·exact (DW.2.2 _ (Br.mpr ⟨(mem e).1,hu⟩)
       _ (Br.mpr ⟨(mem e).2,hv⟩)).2
     ·exact e
    have head {v:Fin n} (p:Ai (P::S) a v) (q:Ai (P::S) b v) :
      v∈Zl S:=by
     by_contra no
     have i:=(Qo p).resolve_right fun e↦no (Qn e).2
     have j:=(Qo q).resolve_right fun e↦no (Qn e).2
     exact ab (Qr (P:=P.CO) DW.2.1 DW.1
      (fun y hy z hz↦Qs (sq z hz y hy)) (Br.mpr ⟨(mem i).1,ha⟩)
      (Br.mpr ⟨(mem j).1,hb⟩) (Qs i) (Qs j)
      (fun e↦no (Br.mp e).2))
    obtain⟨Q,hq,e⟩:=ih (prev ay ha (head ay by')) (prev by' hb (head ay by'))
     (prev az ha (head az bz)) (prev bz hb (head az bz))
    exact⟨Q,EH _ hq,e⟩
   ·have aP:=Ef hb by' bz ay az
    exact⟨P,EI,aP,(mem (tail by' hb)).1,here ay aP (mem (tail by' hb)).2,
     tail by' hb,here az aP (mem (tail bz hb)).2,tail bz hb⟩
  ·have bP:=Ef ha ay az by' bz
   exact⟨P,EI,(mem (tail ay ha)).1,bP,tail ay ha,here by' bP (mem (tail ay ha)).2,
    tail az ha,here bz bP (mem (tail az ha)).2⟩
def FoldRole {n:ℕ} (L:List (Za n)) (R T:CM (Fin n)):Prop :=
 (∀P∈Ru L R,Zb P.Zj⊆T) ∧
 (∀v∈T,∃P∈Ru L R,v∈Zb P.Zj)∧Qy (Ru L R)
private structure qe {n:ℕ} [Ze n] (G:CL (Fin n))
  (L:List (Za n)) (R T:CM (Fin n)):Prop where
 ind:Af L
 Dh: ∀P∈L,P.CO∈L
 CY: ∀P∈L,P.Ag G
 sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j
 qN: ∀ ⦃a b⦄,G.Adj a b→(a∈R∧b∈T)∨(a∈T∧b∈R)
 split:(R∩T).card=2
 Ee:G.edgeSet.ncard+1=2*(R∪T).card
 rt:FoldRole L R T
 tr:FoldRole L T R
section
variable {n:ℕ} [Ze n] {G:CL (Fin n)} {L:List (Za n)}
 {R T:CM (Fin n)}
lemma qe.swap (h:qe G L R T):qe G L T R :=
 ⟨h.ind,h.Dh,h.CY,h.sep,fun _ _ e↦(h.qN e).symm,by rw[Bb,h.split],
  by rw[Finset.union_comm,h.Ee],h.tr,h.rt⟩
lemma qe.root (h:qe G L R T) {Q:Za n} (q:Q∈Ru L R) :
  ∃U,Qq Q U∧U⊆Ru L R∧Ru L R⊆U :=
 QA h.ind h.Dh (fun _ e↦(Rv.mp e).1) h.rt.2.2 q
lemma qe.QC (h:qe G L R T) :
  (∀v∈T,RG G L R v=0)∧(internal G (R∩T)).card=1:=by
 obtain⟨a,ha,b,hb,ab⟩:=BI.mp (by rw[h.split];decide:1<(R∩T).card)
 obtain⟨P,p,_⟩:=h.rt.2.1 _ (Br.mp ha).2
 obtain⟨U,ord,sub,all⟩:=h.root p
 have mem (S:List (Za n)) (x:Fin n) :
   x∈Zk S↔ ∃Q∈S,x∈Zb Q.Zi:=by
  induction S with
  | nil => simp[Zk]
  | cons Q S ih => simp[Zk] at ih ⊢; exact or_congr Iff.rfl ih
 have eq:Zk U=R:=by
  ext v
  rw[mem]
  constructor
  ·rintro⟨Q,q,e⟩
   exact (Rv.mp (sub q)).2 e
  ·intro hv
   obtain⟨Q,q,e⟩:=h.tr.2.1 v hv
   exact⟨Q.CO,all (Rv.mpr ⟨h.Dh Q (Rv.mp q).1,h.tr.1 Q q⟩),e⟩
 have sp:=(Qw ord).1
 rw[eq] at sp
 have same:We U=We (Ru L R):=le_antisymm
  (Qu fun _ m↦WR (sub m))
  (Qu fun _ m↦WR (all m))
 have qg:=(h.ind.filter (fun Q↦decide (Zb Q.Zi⊆R))).qg
 change Ak ℚ (We (Ru L R))=2*(Ru L R).length at qg
 rw[←same,←sp,Zd.Tb ((Xb n).ne ab)
  (Br.mp ha).1 (Br.mp hb).1] at qg
 have lo:=AB (Bg:R∩T⊆R)
 rw[h.split] at lo
 refine Ql h.ind h.CY h.rt.1 ?_ h.split (by omega) h.Ee
 intro v hv
 obtain⟨Q,q,e⟩:=h.rt.2.1 v hv
 exact SN Q (h.CY Q (Rv.mp q).1) (Rv.mp q).2 e
lemma qe.dart (h:qe G L R T) {x v:Fin n} (hx:x∈R) (hv:v∈T)
  (e:G.Adj x v):Ai (Ru L R) x v :=
 Qm h.CY h.QC.1 h.rt.2.1 hx hv e
lemma qe.doubled (h:qe G L R T) {a b:Fin n} (ha:a∈R∩T)
  (hb:b∈R∩T) (ab:a≠b):G.Adj a b:=by
 have eq:R∩T={a,b} :=
  (AS (by simp[Ba,ha,hb])
   (by rw[h.split];simp[ab]):({a,b}:CM (Fin n))=R∩T).symm
 obtain⟨e,he⟩:=AF.mp (by rw[h.QC.2];decide:0<(internal G (R∩T)).card)
 induction e using Sym2.inductionOn with
 | _ x y =>
  rw[eq] at he
  obtain⟨adj,hx,hy⟩:=Ri.mp he
  simp only[Bo,By] at hx hy
  rcases hx with rfl|rfl<;>rcases hy with rfl|rfl
  all_goals first|exact adj|exact adj.symm|exact (adj.ne rfl).elim
omit [Ze n] in
lemma QD {S U:List (Za n)} (le:S⊆U) {x y:Fin n}
  (d:Ai S x y):Ai U x y:=by
 obtain⟨P,p,e⟩:=d
 exact⟨P,le p,e⟩
lemma qe.no_mixed (h:qe G L R T) {a b x y z:Fin n}
  (ha:a∈R∩T) (hb:b∈R∩T) (ab:a≠b) (xR:x∈R) (yT:y∈T) (zT:z∈T)
  (yz:y≠z) (ax:G.Adj a x) (bx:G.Adj b x) (ay:G.Adj a y) (by':G.Adj b y)
  (az:G.Adj a z) (bz:G.Adj b z):False:=by
 have e:=h.doubled ha hb ab
 obtain⟨ar,at'⟩:=Br.mp ha
 obtain⟨br,bt⟩:=Br.mp hb
 obtain⟨Q,q,_⟩:=h.rt.2.1 a at'
 obtain⟨U,o,l,r⟩:=h.root q
 obtain⟨P,p,pa,pb,_⟩:=QB o ab yz (QD r (h.dart ar yT ay))
  (QD r (h.dart br yT by')) (QD r (h.dart ar zT az)) (QD r (h.dart br zT bz))
 obtain⟨V,ord,sub,all⟩:=h.root (l p)
 exact (Qt ord (fun _ m↦h.sep _ (Rv.mp (sub m)).1) pa pb ab ax.ne.symm bx.ne.symm).2.2
  (QD all (h.dart ar bt e)) (QD all (h.dart br at' e.symm))
  (QD all (h.dart xR at' ax.symm)) (QD all (h.dart xR bt bx.symm))
end
end LI
namespace LI
open Zf
section
variable {n:ℕ} [Ze n] {G:CL (Fin n)} {L:List (Za n)}
 {R T:CM (Fin n)}
lemma qe.codegree (h:qe G L R T):Dt.ZA G:=by
 intro a b x y z ab ax bx ay by' az bz
 by_contra! bad
 obtain⟨xy,xz,yz⟩:=bad
 have mono {A B:CM (Fin n)} (f:qe G L A B) (u:x∈A) (v:y∈A) (w:z∈A) :
   False:=by
  have role {c:Fin n} (ex:G.Adj c x) (ey:G.Adj c y) (ez:G.Adj c z):c∈B:=by
   by_contra no
   have get {r:Fin n} (e:G.Adj c r):r∈B:=((f.qN e).resolve_right fun h↦no h.1).2
   have inc:({x,y,z}:CM (Fin n))⊆A∩B:=by
    simp[Ba,u,v,w,get ex,get ey,get ez]
   have le:=AB inc
   rw[f.split] at le
   simp[xy,xz,yz] at le
  rcases Qf h.ind h.CY ab xy xz yz u v w ax.symm ay.symm az.symm
   bx.symm by'.symm bz.symm with e|e
  ·exact e.ne' (f.QC.1 a (role ax ay az))
  ·exact e.ne' (f.QC.1 b (role bx by' bz))
 have split {c:Fin n} (ex:G.Adj c x) (ey:G.Adj c y) (ez:G.Adj c z):c∈R∩T:=by
  apply Br.mpr
  constructor
  ·by_contra no
   have get {r:Fin n} (e:G.Adj c r):=((h.qN e).resolve_left fun m↦no m.1).2
   exact mono h (get ex) (get ey) (get ez)
  ·by_contra no
   have get {r:Fin n} (e:G.Adj c r):=((h.qN e).resolve_right fun m↦no m.1).2
   exact mono h.swap (get ex) (get ey) (get ez)
 have sa:=split ax ay az
 have sb:=split bx by' bz
 have ra:=sa;have rb:=sb
 rw[Bb] at ra rb
 have role {u:Fin n} (e:G.Adj a u):u∈R∨u∈T:=(h.qN e).elim
  (fun g↦Or.inr g.2) (fun g↦Or.inl g.2)
 rcases role ax with i|i<;>rcases role ay with j|j<;>rcases role az with k|k
 ·exact mono h i j k
 ·exact h.swap.no_mixed ra rb ab k i j xy az bz ax bx ay by'
 ·exact h.swap.no_mixed ra rb ab j i k xz ay by' ax bx az bz
 ·exact h.no_mixed sa sb ab i j k yz ax bx ay by' az bz
 ·exact h.swap.no_mixed ra rb ab i j k yz ax bx ay by' az bz
 ·exact h.no_mixed sa sb ab j i k xz ay by' ax bx az bz
 ·exact h.no_mixed sa sb ab k i j xy az bz ax bx ay by'
 ·exact mono h.swap i j k
lemma qe.fits (h:qe G L R T) {P:Za n} {j:Fin 4}
  (head:P.Zj j∈T) (inR: ∀i,i≠j→ P.Zi i∈R)
  (adj: ∀i,i≠j→ G.Adj (P.Zi i) (P.Zj j)) :
  Zm P.Zi j∈Wf L (P.Zj j):=by
 obtain⟨Q,q,e⟩:=h.rt.2.1 _ head
 have ports:=SN Q (h.CY _ (Rv.mp q).1) (Rv.mp q).2 e
 apply (RB (fun U↦decide (Zb U.Zi⊆R)) L).2 _
 change _∈Wf (Ru L R) _
 rw[RI h.CY ports (h.QC.1 _ head)]
 have sub:RT P.Zi j⊆Rl G R (P.Zj j):=by
  intro x hx
  obtain⟨ne,mem⟩:=Bk.mp hx
  obtain⟨i,_,rfl⟩:=Bm.mp mem
  have ij:i≠j:=fun e↦ne (congrArg P.Zi e)
  exact Rm.mpr ⟨inR i ij,adj i ij⟩
 apply Zd.UX _ sub
 rw[←RV]
 exact CK (FG _)
lemma qe.QE (h:qe G L R T) (P:Za n)
  {i₀ j₀:Fin 4} (ne:i₀≠j₀) (missing: ¬G.Adj (P.Zi i₀) (P.Zj j₀))
  (old: ∀i j,i≠j→(i≠i₀∨j≠j₀)→ G.Adj (P.Zi i) (P.Zj j)) :
  ∃j,j≠j₀∧P.Zj j∈R∩T∧Zm P.Zi j∉Wf L (P.Zj j):=by
 by_contra! no
 refine Vf h.codegree h.ind h.Dh h.CY P ne missing old (fun j hj↦ ?_)
 have adj (i) (ij:i≠j):=old i j ij (Or.inr hj)
 by_cases r:P.Zj j∈R
 ·by_cases t:P.Zj j∈T
  ·exact no j hj (Br.mpr ⟨r,t⟩)
  ·exact h.swap.fits r (fun i ij↦((h.qN (adj i ij)).resolve_left fun e↦t e.2).1) adj
 ·have t:=((h.qN (adj j₀ hj.symm)).resolve_right fun e↦r e.2).2
  exact h.fits t (fun i ij↦((h.qN (adj i ij)).resolve_right fun e↦r e.2).1) adj
lemma qe.Ei (h:qe G L R T) (P:Za n)
  (sep: ∀i j,P.Zi i≠P.Zj j) (missing: ¬G.Adj (P.Zi 0) (P.Zj 1))
  (old: ∀i j,i≠j→(i≠0∨j≠1)→ G.Adj (P.Zi i) (P.Zj j)):False:=by
 obtain⟨j,hj,sj,_⟩:=h.QE P (by decide:(0:Fin 4)≠1) missing old
 have rev (a b:Fin 4) (e:a≠b) (d:a≠1∨b≠0):G.Adj (P.CO.Zi a) (P.CO.Zj b) :=
  (old b a e.symm d.symm).symm
 obtain⟨i,hi,si,piv⟩:=h.QE P.CO (by decide:(1:Fin 4)≠0)
  (fun e↦missing e.symm) rev
 change P.Zi i∈R∩T at si
 have eq:R∩T={P.Zi i,P.Zj j}:=by
  symm
  apply AS
  ·simp[Ba,si,sj]
  ·rw[h.split];simp[sep]
 obtain⟨a,b,ab,ai,a₀,bi,b₀⟩:=Ab.Zu i 0 hi
 have ordinary {k:Fin 4} (ki:k≠i):P.Zi k∉R∩T:=by
  rw[eq];simp[sep,P.Zi.injective.eq_iff,ki]
 have port: ∀a b j:Fin 4,∃k:Fin 4,a≠k∧b≠k∧k≠j:=by decide
 obtain⟨k,ak,bk,kj⟩:=port a b j
 have kOrd:P.Zj k∉R∩T:=by
  rw[eq];simp[Ne.symm (sep i k),P.Zj.injective.eq_iff,kj]
 have ea:=old a k ak (Or.inl a₀)
 have eb:=old b k bk (Or.inl b₀)
 have align {A B:CM (Fin n)} (f:qe G L A B)
   (ak':P.Zj k∈B) (out:P.Zj k∉A) (ha:P.Zi i∈A)
   (oa:P.Zi a∉A∩B) (ob:P.Zi b∉A∩B):False:=by
  have ra:=((f.qN ea).resolve_right fun e↦out e.2).1
  have rb:=((f.qN eb).resolve_right fun e↦out e.2).1
  have all (l:Fin 4):P.Zj l∈B:=by
   by_cases al:a=l
   ·exact ((f.qN (old b l (fun e↦ab (al.trans e.symm)) (Or.inl b₀))).resolve_right
     fun e↦ob (Br.mpr ⟨rb,e.1⟩)).2
   ·exact ((f.qN (old a l al (Or.inl a₀))).resolve_right fun e↦oa (Br.mpr ⟨ra,e.1⟩)).2
  exact piv (f.swap.fits (P:=P.CO) ha (fun l _↦all l) (fun l e↦rev l i e (Or.inr hi)))
 rcases h.qN ea with g|g
 ·exact align h g.2 (fun e↦kOrd (Br.mpr ⟨e,g.2⟩)) (Br.mp si).1
   (ordinary ai) (ordinary bi)
 ·exact align h.swap g.2 (fun e↦kOrd (Br.mpr ⟨g.2,e⟩)) (Br.mp si).2
   (by rw[Bb];exact ordinary ai) (by rw[Bb];exact ordinary bi)
end
end LI
namespace LI
def Ek {n:ℕ} (L:List (Za n)) :=
 ∀U:List (Za n),U⊆L→ U≠[]→(∀P∈U,P.CO∉U) →
  (¬ ∀P∈L,P∈U∨P.CO∈U) →
  ∃P∈L,P∉U∧P.CO∉U∧ ∃Q∈U,Qx P Q
section
variable {n:ℕ} {L S:List (Za n)}
lemma Qx.symm {P Q:Za n} (h:Qx P Q):Qx Q P:=by
 obtain⟨A,B,a,b,d⟩:=h
 exact⟨A,B,a,b,fun x hx y hy↦(d x hx y hy).symm⟩
lemma Qx.CO {P Q:Za n} (h:Qx P Q):Qx P.CO Q.CO:=by
 obtain⟨A,B,a,b,d⟩:=h
 exact⟨B,A,b,a,fun y hy x hx↦⟨Qs (d x hx y hy).1,Qs (d x hx y hy).2⟩⟩
lemma Qy.cons {P Q:Za n} (h:Qy S) (q:Q∈S)
  (e:Qx P Q):Qy (P::S):=by
 rintro C ⟨Y,m,c⟩ step
 have inc {A:Za n} (a:A∈S):=EH P a
 have start: ∃X∈S,C X:=by
  rcases EG.mp m with rfl|m
  ·exact⟨Q,q,step Q (inc q) _ EI e.symm c⟩
  ·exact⟨Y,m,c⟩
 have all:=h C start (fun X x Z z↦step X (inc x) Z (inc z))
 intro Z z
 rcases EG.mp z with rfl|z
 ·exact step _ EI Q (inc q) e (all Q q)
 ·exact all Z z
lemma Qy.CO (h:Qy S):Qy (S.map Za.CO):=by
 rintro C ⟨P,p,c⟩ step Y y
 obtain⟨Q,q,rfl⟩:=EK.mp p
 obtain⟨Z,z,rfl⟩:=EK.mp y
 exact h (fun X↦C X.CO) ⟨Q,q,c⟩ (fun X x W w e ↦
  step _ (EL x) _ (EL w) e.CO) Z z
lemma Dx {x:Fin n}:x∈Zk S↔ ∃P∈S,x∈Zb P.Zi:=by
 induction S with
 | nil => simp[Zk]
 | cons Q S ih => simp[Zk] at ih ⊢; exact or_congr Iff.rfl ih
lemma QF {x:Fin n}:x∈Zl S↔ ∃P∈S,x∈Zb P.Zj:=by
 simp[Zl,Dx,Za.CO]
lemma QG (sub:S⊆L) (Er:Qy S)
  (all: ∀P∈L,P∈S∨P.CO∈S) (split:(Zk S∩Zl S).card=2) :
  FoldRole L (Zk S) (Zl S):=by
 have inc {P:Za n} (p:P∈S):P∈Ru L (Zk S) :=
  Rv.mpr ⟨sub p,fun _ e↦Dx.mpr ⟨P,p,e⟩⟩
 have rev {P:Za n} (p:P∈Ru L (Zk S)):P∈S:=by
  obtain⟨m,a⟩:=Rv.mp p
  refine (all P m).resolve_right fun f↦ ?_
  have b:Zb P.Zi⊆Zl S:=fun _ e↦QF.mpr ⟨P.CO,f,e⟩
  have le:=AB (BO a b)
  rw[SA,split] at le
  omega
 refine⟨fun P p _ e↦QF.mpr ⟨P,rev p,e⟩,fun v hv↦ ?_,?_⟩
 ·obtain⟨P,p,e⟩:=QF.mp hv
  exact⟨P,inc p,e⟩
 ·rintro C ⟨P,p,c⟩ step Q q
  exact Er C ⟨P,rev p,c⟩ (fun X x Y y↦step X (inc x) Y (inc y)) Q (rev q)
lemma Qq.roles {F:Za n} (ord:Qq F S) :
  (Zk S).card+(Zl S).card=2*(S.length+S.length)+4:=by
 induction ord with
 | root => simp[Zk,Zl,SA]
 | @step P V _ j ih =>
  have a:=AL (Zb P.Zi) (Zk V)
  have b:=AL (Zb P.Zj) (Zl V)
  rw[SA,j.1] at a
  rw[SA,j.2.1] at b
  change (Zb P.Zi∪Zk V).card+(Zb P.Zj∪Zl V).card =
   2*((V.length+1)+(V.length+1))+4
  omega
variable [Ze n]
lemma Ek.orient (comp:Ek L) (ind:Af L)
  (Dh: ∀P∈L,P.CO∈L) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  {F:Za n} (f:F∈L) :
  ∃U,U⊆L∧Qy U∧(∀P∈L,P∈U∨P.CO∈U) ∧
   (Zk U).card+(Zl U).card=2*L.length+4∧Qq F U∧(∀P∈U,P.CO∉U)∧L.length=U.length+U.length:=by
 have nodup {M:List (Za n)} (i:Af M):M.Nodup:=by
  induction i with
  | nil => exact .nil
  | @cons P S d _ ih =>
   refine EP.mpr ⟨fun p↦ ?_,ih⟩
   have m:Zm P.Zi 0∈P.CN:=CK ⟨0,rfl⟩
   exact XV _ _ (Cu.mp d _ m (WR p m))
 have nd:=nodup ind
 have fixed (P:Za n) (p:P∈L) (eq:P.CO=P):False :=
  sep P p 0 0 (congrArg (fun X:Za n↦X.Zi 0) eq.symm)
 let Good (U:List (Za n)):=U⊆L∧U.Nodup∧(∀P∈U,P.CO∉U) ∧
  Qq F U∧Qy U
 have grow (k:ℕ) (U:List (Za n)) (ok:Good U) (Dg:L.length< k+U.length) :
   ∃V,Good V∧ ∀P∈L,P∈V∨P.CO∈V:=by
  induction k generalizing U with
  | zero =>
   have le:=AB (show U.toFinset⊆L.toFinset by
    intro _ m;exact EO.mpr (ok.1 (EO.mp m)))
   rw[EV ok.2.1,EV nd] at le
   omega
  | succ k ih =>
   by_cases done: ∀P∈L,P∈U∨P.CO∈U
   ·exact⟨U,ok,done⟩
   obtain⟨sub,nu,unique,ord,Er⟩:=ok
   obtain⟨P,p,no,nf,Q,q,e⟩:=comp U sub (by cases ord<;>simp) unique done
   refine ih (P::U) ⟨by simpa only[List.cons_subset] using And.intro p sub,
    EP.mpr ⟨no,nu⟩,?_,.step ord (Qz ind Dh sub ord p no q e),Er.cons q e⟩
    (by rw[EC];omega)
   intro X x y
   rcases EG.mp x with rfl|x<;>rcases EG.mp y with m|m
   ·exact fixed _ p m
   ·exact nf m
   ·have ex:X=P.CO:=congrArg Za.CO m
    exact nf (ex▸x)
   ·exact unique X x m
 have start:Good [F]:=by
  refine⟨by simpa using f,by simp,?_,.root,?_⟩
  ·simpa using fixed F f
  ·rintro C ⟨P,p,c⟩ _ Q q
   rw[EM.mp q,←EM.mp p];exact c
 obtain⟨U,⟨sub,nu,unique,ord,Er⟩,all⟩:=grow (L.length+1) [F] start (by omega)
 refine⟨U,sub,Er,all,?_⟩
 have un:L.toFinset=U.toFinset∪U.toFinset.image Za.CO:=by
  ext P
  simp only[Bz,EO,Bm]
  constructor
  ·intro p
   exact (all P p).imp_right (fun m↦⟨P.CO,m,rfl⟩)
  ·rintro (p|⟨Q,q,rfl⟩)
   ·exact sub p
   ·exact Dh Q (sub q)
 have dis:Disjoint U.toFinset (U.toFinset.image Za.CO):=by
  apply AQ.mpr
  intro P p h
  obtain⟨Q,q,rfl⟩:=Bm.mp h
  exact unique Q (EO.mp q) (EO.mp p)
 have Di:=congrArg EW un
 rw[AN dis,Ay _
  (show Et (@Za.CO n) from fun _ _ e↦congrArg Za.CO e),
  EV nd,EV nu] at Di
 exact⟨by rw[Di];exact ord.roles,ord,unique,Di⟩
end
end LI
namespace LI
open Zf
section
variable {n:ℕ}
def QH (G:CL (Fin n)) (A B:CM (Fin n)):Prop :=
 A.card=2∧B.card=2∧ ∀x∈A,∀y∈B,G.Adj x y
lemma QI {G:CL (Fin n)} {A B:CM (Fin n)}
  (a:A.card≤2) (b:B.card≤2) (no: ¬QH G A B) :
  (edges G A B).card≤3 ∧
  (3≤(edges G A B).card→4≤ A.card+B.card) ∧
  (2≤(edges G A B).card→3≤ A.card+B.card ∧
   (A.card+B.card=3→ Disjoint A B)):=by
 have sub:Dm G A B⊆A×ˢB:=AW _ _
 have le:=AB sub
 rw[AG] at le
 have ec:(edges G A B).card≤(Dm G A B).card:=Ax
 have fill (rev:A.card*B.card≤(edges G A B).card): ∀x∈A,∀y∈B,G.Adj x y:=by
  have eq:=AS sub (by rw[AG];exact rev.trans ec)
  intro x hx y hy
  have m:(x,y)∈Dm G A B:=eq.symm▸Bv.mpr ⟨hx,hy⟩
  exact (Rh.mp m).2.2
 have Dg:A.card*B.card≤ A.card+B.card ∧
   (A.card+B.card≤3→ A.card*B.card≤2) ∧
   (A.card+B.card≤2→ A.card*B.card≤1):=by
  have fin: ∀i j:Fin 3,i.val*j.val≤ i.val+j.val ∧
    (i.val+j.val≤3→ i.val*j.val≤2)∧(i.val+j.val≤2→ i.val*j.val≤1):=by decide
  exact fin ⟨A.card,Gn a⟩ ⟨B.card,Gn b⟩
 refine⟨?_,by omega,fun e↦⟨by omega,fun eq↦ ?_⟩⟩
 ·by_contra! h
  exact no ⟨by omega,by omega,fill (by omega)⟩
 ·exact AQ.mpr fun x hx hy↦(fill (by omega) x hx x hy).ne rfl
lemma QJ {G:CL (Fin n)} {A B C D:CM (Fin n)}
  (a:A.card≤2) (b:B.card≤2) (c:C.card≤2) (d:D.card≤2)
  (qQ:A.card+B.card+C.card+D.card≤7)
  (DS:A.card+B.card+C.card+D.card=7→ ¬Disjoint A B∧ ¬Disjoint C D)
  (five:5≤(edges G A B).card+(edges G C D).card) :
  QH G A B∨QH G C D:=by
 by_contra! no
 obtain⟨u,v,w⟩:=QI a b no.1
 obtain⟨x,y,z⟩:=QI c d no.2
 obtain⟨i,j⟩:=w (by omega)
 obtain⟨k,l⟩:=z (by omega)
 obtain⟨p,q⟩:=DS (by omega)
 have n₁:=mt j p
 have n₂:=mt l q
 omega
lemma QK (G:CL (Fin n)) (R T U V:CM (Fin n))
  (one:(R∩T).card≤1) (two:(U∩V).card≤1)
  (Di:((R∪T)∩(U∪V)).card+(R∩T).card+(U∩V).card≤6)
  (ru:(R∩U).card≤2) (tv:(T∩V).card≤2)
  (rv:(R∩V).card≤2) (tu:(T∩U).card≤2)
  (Eh: ∀ ⦃x y⦄,G.Adj x y →
   ((x∈R∧y∈T)∨(x∈T∧y∈R))∧((x∈U∧y∈V)∨(x∈V∧y∈U)))
  (five:5≤ G.edgeSet.ncard) :
  QH G (R∩U) (T∩V)∨QH G (R∩V) (T∩U):=by
 have sum (A B C:CM (Fin n)) :
   (A∩B).card+(A∩C).card=(A∩(B∪C)).card+(A∩(B∩C)).card:=by
  rw[Finset.inter_union_distrib_left,Finset.inter_inter_distrib_left,AL]
 have e:=sum R U V
 have f:=sum T U V
 have g:=sum (U∪V) R T
 have i:=sum (U∩V) R T
 rw[Bb _ R,Bb _ T,Bb _ (R∪T)] at g i
 have h₁:=AB (Bh:(U∪V)∩(R∩T)⊆R∩T)
 have h₂:=AB (Bh:(R∪T)∩(U∩V)⊆U∩V)
 have h₃:=AB (Bg:(U∩V)∩(R∩T)⊆U∩V)
 refine QJ ru tv rv tu (by omega) (fun CY↦ ?_) ?_
 ·obtain⟨x,hx⟩:=AF.mp (show 0<((U∩V)∩(R∩T)).card by omega)
  simp only[Br] at hx
  exact⟨fun h↦AQ.mp h (Br.mpr ⟨hx.2.1,hx.1.1⟩)
   (Br.mpr ⟨hx.2.2,hx.1.2⟩),fun h↦AQ.mp h
   (Br.mpr ⟨hx.2.1,hx.1.2⟩) (Br.mpr ⟨hx.2.2,hx.1.1⟩)⟩
 ·rw[←Fj,FH] at five
  apply five.trans
  refine le_trans (AB ?_) (AM _ _)
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
   have edge:G.Adj x y:=Fr.mp he
   have put {a b:Fin n} {A B:CM (Fin n)} (ha:a∈A) (hb:b∈B) (adj:G.Adj a b) :
     s(a,b)∈edges G A B:=Bn Sym2.mk.uncurry (Rh.mpr ⟨ha,hb,adj⟩)
   rw[Bz]
   rcases Eh edge with⟨⟨a,b⟩|⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩
   ·exact Or.inl (put (Br.mpr ⟨a,c⟩) (Br.mpr ⟨b,d⟩) edge)
   ·exact Or.inr (put (Br.mpr ⟨a,c⟩) (Br.mpr ⟨b,d⟩) edge)
   ·rw[Gd]
    exact Or.inr (put (Br.mpr ⟨b,d⟩) (Br.mpr ⟨a,c⟩) edge.symm)
   ·rw[Gd]
    exact Or.inl (put (Br.mpr ⟨b,d⟩) (Br.mpr ⟨a,c⟩) edge.symm)
end
end LI
namespace LI
section
variable {n:ℕ} {F:Za n} {S:List (Za n)}
lemma QL (ord:Qq F S) {A B:CM (Fin n)}
  (a:A.card=2) (b:B.card=2) (d: ∀x∈A,∀y∈B,Ai S x y) :
  ∃P∈S,∀x∈A,∀y∈B,Dc P x y:=by
 obtain⟨x,u,xu,rfl⟩:=Ar.mp a
 obtain⟨y,v,yv,rfl⟩:=Ar.mp b
 obtain⟨P,p,_,_,xy,uy,xv,uv⟩:=QB ord xu yv
  (d x (by simp) y (by simp)) (d u (by simp) y (by simp)) (d x (by simp) v (by simp))
  (d u (by simp) v (by simp))
 refine⟨P,p,?_⟩
 simp only[Bo,By]
 rintro _ (rfl|rfl) _ (rfl|rfl)<;>assumption
lemma Qq.Er (ord:Qq F S):Qy S:=by
 induction ord with
 | root =>
  rintro C ⟨P,p,c⟩ _ Q q
  rw[EM.mp q,←EM.mp p]
  exact c
 | @step P U o j ih =>
  obtain⟨Q,q,d⟩:=QL o j.1 j.2.1 (fun x hx y hy↦(j.2.2 x hx y hy).2)
  exact ih.cons q ⟨_,_,j.1,j.2.1,fun x hx y hy↦⟨(j.2.2 x hx y hy).1,d x hx y hy⟩⟩
lemma QM {G:CL (Fin n)}
  (one:(Zk S∩Zl S).card≤1)
  (Eh: ∀ ⦃x y⦄,G.Adj x y→ Ai S x y∨Ai S y x)
  {x y:Fin n} (e:G.Adj x y) (a:x∈Zk S) (b:y∈Zl S):Ai S x y:=by
 refine (Eh e).resolve_right (fun d↦ ?_)
 obtain⟨u,v⟩:=Qn d
 exact e.ne (AC.mp one x (Br.mpr ⟨a,v⟩) y (Br.mpr ⟨u,b⟩))
lemma QN {G:CL (Fin n)} {M:List (Za n)}
  {Q:Za n} (ord:Qq F S) (ord':Qq Q M)
  (one:(Zk S∩Zl S).card≤1) (two:(Zk M∩Zl M).card≤1)
  (Di:((Zk S∪Zl S)∩(Zk M∪Zl M)).card +
   (Zk S∩Zl S).card+(Zk M∩Zl M).card≤6)
  [Ze n] {L:List (Za n)} (ind:Af L)
  (su:S ++S.map Za.CO⊆L) (mu:M ++M.map Za.CO⊆L)
  (sep: ∀P∈S ++S.map Za.CO,P∉M ++M.map Za.CO)
  (s: ∀ ⦃x y⦄,G.Adj x y→ Ai S x y∨Ai S y x)
  (m: ∀ ⦃x y⦄,G.Adj x y→ Ai M x y∨Ai M y x)
  (five:5≤ G.edgeSet.ncard) :
  ∃P∈S,∃Y∈M,Qx P Y∨Qx P Y.CO:=by
 have qN {U:List (Za n)} {x y:Fin n} (e:Ai U x y∨Ai U y x) :
   (x∈Zk U∧y∈Zl U)∨(x∈Zl U∧y∈Zk U) :=
  e.imp Qn (fun d↦(Qn d).symm)
 have first {A B:CM (Fin n)} (f:QH G (Zk S∩A) (Zl S∩B)) :=
  QL ord f.1 f.2.1 (fun x hx y hy↦QM one s (f.2.2 x hx y hy)
   (Br.mp hx).1 (Br.mp hy).1)
 have sub {D:List (Za n)} {H:Za n} (o:Qq H D) :
   Zd.CN Ad (Zk D)⊔Zd.CN Ad (Zl D) ≤
    We (D ++D.map Za.CO):=by
  rw[(Qw o).1,(Qw o).2]
  exact sup_le (Qu fun _ p↦WR (EE _ p))
   (Qu fun _ p↦WR (EF _ p))
 have dis:=(Qv ind su mu sep).mono (sub ord) (sub ord')
 have DX {A B:CM (Fin n)} (h:Disjoint (Zd.CN Ad A) (Zd.CN Ad B)) :
   (A∩B).card≤2:=by
  by_contra! gt
  exact gt.ne (Qb gt.le h).1.symm
 rcases QK G _ _ _ _ one two Di
   (DX (dis.mono le_sup_left le_sup_left)) (DX (dis.mono le_sup_right le_sup_right))
   (DX (dis.mono le_sup_left le_sup_right)) (DX (dis.mono le_sup_right le_sup_left))
   (fun _ _ e↦⟨qN (s e),qN (m e)⟩) five with f|f
 ·obtain⟨P,p,d⟩:=first f
  obtain⟨Y,y,g⟩:=QL ord' f.1 f.2.1 (fun x hx y hy↦QM two m (f.2.2 x hx y hy)
   (Br.mp hx).2 (Br.mp hy).2)
  exact⟨P,p,Y,y,Or.inl ⟨_,_,f.1,f.2.1,fun x hx y hy↦⟨d x hx y hy,g x hx y hy⟩⟩⟩
 ·obtain⟨P,p,d⟩:=first f
  obtain⟨Y,y,g⟩:=QL ord' f.2.1 f.1 (fun y hy x hx↦QM two m (f.2.2 x hx y hy).symm
   (Br.mp hy).2 (Br.mp hx).2)
  exact⟨P,p,Y,y,Or.inr ⟨_,_,f.1,f.2.1,fun x hx y hy↦⟨d x hx y hy,Qs (g y hy x hx)⟩⟩⟩
end
end LI
namespace LI
open Dt
def QO {n:ℕ} (G:CL (Fin n)):Prop :=
 ZA G∧ ∀P:Za n,(∀i j,P.Zi i≠P.Zj j) →
  (∀i j,i≠j→(i≠0∨j≠1)→ G.Adj (P.Zi i) (P.Zj j))→ G.Adj (P.Zi 0) (P.Zj 1)
private structure Graft {n:ℕ} (K G:CL (Fin n)) where
 f:Fin n→ Bool
 m:Fin n→ Fin n
 old: ∀ ⦃x y⦄,f x=false→ f y=false→(K.Adj x y↔G.Adj x y)
 mate: ∀ ⦃x⦄,f x=true→ f (m x)=false∧G.Adj x (m x)
 unique: ∀ ⦃x y⦄,f x=true→ f y=false→ G.Adj x y→ m x=y
 inj: ∀ ⦃x y⦄,f x=true→ f y=true→ m x=m y→ x=y
 maps: ∀ ⦃x y⦄,f x=true→ f y=true→ G.Adj x y→ K.Adj (m x) (m y)
 path: ∀ ⦃x a b y⦄,f x=true→ f a=true→ f b=true→ f y=true →
  G.Adj x a→ G.Adj a b→ G.Adj b y→ G.Adj x y
 degree: ∀ ⦃x a b c⦄,f x=true→ f a=true→ f b=true→ f c=true →
  G.Adj x a→ G.Adj x b→ G.Adj x c→ a=b∨a=c∨b=c
def cutPair (u p r:Bool):=u=p∨u=r
def QP (u p q r:Bool):=cutPair u p q∧cutPair u p r∧cutPair u q r
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1800000 in
lemma QQ: ∀u v p q r s t w:Bool,cutPair u p r→ cutPair v q s →
  QP p u q t→ QP q v p w→ QP r u s t→ QP s v r w →
  QP t p r w→ QP w q s t →
  (u=false∧v=false∧p=false∧q=false∧r=false∧s=false∧t=false∧w=false) ∨
  (u=v∧((p=true∧q=true)∨(r=true∧s=true))) ∨
  (u≠v∧p=u∧q=v∧r=u∧s=v∧t=u∧w=v):=by
 unfold QP cutPair
 decide
section
variable {n:ℕ} {K G:CL (Fin n)}
lemma Graft.Dk (d:Graft K G) {x a b:Fin n}
  (ne:a≠b) (xa:G.Adj x a) (xb:G.Adj x b):cutPair (d.f x) (d.f a) (d.f b):=by
 unfold cutPair
 by_contra! no
 cases h:d.f x with
 | false =>
  have ha:d.f a=true:=by cases e:d.f a<;>simp_all
  have hb:d.f b=true:=by cases e:d.f b<;>simp_all
  exact ne (d.inj ha hb ((d.unique ha h xa.symm).trans (d.unique hb h xb.symm).symm))
 | true =>
  have ha:d.f a=false:=by cases e:d.f a<;>simp_all
  have hb:d.f b=false:=by cases e:d.f b<;>simp_all
  exact ne ((d.unique h ha xa).symm.trans (d.unique h hb xb))
lemma Graft.tri (d:Graft K G) {x a b c:Fin n}
  (ab:a≠b) (ac:a≠c) (bc:b≠c) (xa:G.Adj x a) (xb:G.Adj x b) (xc:G.Adj x c) :
  QP (d.f x) (d.f a) (d.f b) (d.f c) :=
 ⟨d.Dk ab xa xb,d.Dk ac xa xc,d.Dk bc xb xc⟩
lemma Graft.free (d:Graft K G) (h:ZA K):ZA G:=by
 intro a b x y z ab ax bx ay by' az bz
 by_contra! bad
 obtain⟨xy,xz,yz⟩:=bad
 have DT:d.f a=d.f b:=by
  have m: ∀a b x y z:Bool,QP a x y z→ QP b x y z→ a=b:=by
   unfold QP cutPair
   decide
  exact m _ _ _ _ _ (d.tri xy xz yz ax ay az) (d.tri xy xz yz bx by' bz)
 have same {u:Fin n} (e:G.Adj a u) (g:G.Adj b u):d.f u=d.f a :=
  (d.Dk ab e.symm g.symm).elim id (fun f↦f.trans DT.symm)
 have clear: ¬(x=y∨x=z∨y=z):=by tauto
 apply clear
 cases ha:d.f a with
 | true => exact d.degree ha ((same ax bx).trans ha) ((same ay by').trans ha) ((same az bz).trans ha) ax ay az
 | false =>
  have st {u:Fin n} (e:G.Adj a u) (g:G.Adj b u):K.Adj a u∧K.Adj b u :=
   ⟨(d.old ha ((same e g).trans ha)).mpr e,(d.old (DT.symm.trans ha) ((same e g).trans ha)).mpr g⟩
  exact h ab (st ax bx).1 (st ax bx).2 (st ay by').1 (st ay by').2 (st az bz).1 (st az bz).2
lemma Graft.bridge (d:Graft K G) (h:ZA K)
  {u v p q r s t w:Fin n} (qs:q≠s) (ut:u≠t) (vw:v≠w)
  (a:d.f u=true) (b:d.f v=false) (c:d.f p=true) (g:d.f q=false)
  (i:d.f r=true) (j:d.f s=false) (k:d.f t=true) (l:d.f w=false)
  (up:G.Adj u p) (pq:G.Adj p q) (qv:G.Adj q v)
  (ur:G.Adj u r) (rs:G.Adj r s) (sv:G.Adj s v)
  (qw:G.Adj q w) (sw:G.Adj s w) (tw:G.Adj t w):G.Adj u v:=by
 have qu:=d.maps c a up.symm
 have su:=d.maps i a ur.symm
 rw[d.unique c g pq] at qu
 rw[d.unique i j rs] at su
 rcases h qs ((d.old g b).mpr qv) ((d.old j b).mpr sv) ((d.old g l).mpr qw)
  ((d.old j l).mpr sw) qu su with e|e|e
 ·exact (vw e).elim
 ·rw[e];exact (d.mate a).2
 ·exact (ut (d.inj a k (e.symm.trans (d.unique k l tw).symm))).elim
lemma Graft.stable (d:Graft K G) (h:QO K):QO G:=by
 refine⟨d.free h.1,?_⟩
 intro P sep old
 let A:=P.Zi
 let B:=P.Zj
 have up:=old 0 2 (by decide) (by decide)
 have ur:=old 0 3 (by decide) (by decide)
 have vq:=(old 3 1 (by decide) (by decide)).symm
 have vs:=(old 2 1 (by decide) (by decide)).symm
 have pq:=(old 3 2 (by decide) (by decide)).symm
 have rs:=(old 2 3 (by decide) (by decide)).symm
 have tp:=old 1 2 (by decide) (by decide)
 have tr:=old 1 3 (by decide) (by decide)
 have wq:=(old 3 0 (by decide) (by decide)).symm
 have ws:=(old 2 0 (by decide) (by decide)).symm
 have tw:=old 1 0 (by decide) (by decide)
 have diffA {i j} (ne:i≠j):=A.injective.ne ne
 have diffB {i j} (ne:i≠j):=B.injective.ne ne
 have e:=QQ _ _ _ _ _ _ _ _ (d.Dk (diffB (by decide:(2:Fin 4)≠3)) up ur)
  (d.Dk (diffA (by decide:(3:Fin 4)≠2)) vq vs)
  (d.tri (diffA (by decide)) (diffA (by decide)) (diffA (by decide)) up.symm pq tp.symm)
  (d.tri (diffB (by decide)) (diffB (by decide)) (diffB (by decide)) vq.symm pq.symm wq.symm)
  (d.tri (diffA (by decide)) (diffA (by decide)) (diffA (by decide)) ur.symm rs tr.symm)
  (d.tri (diffB (by decide)) (diffB (by decide)) (diffB (by decide)) vs.symm rs.symm ws.symm)
  (d.tri (diffB (by decide)) (diffB (by decide)) (diffB (by decide)) tp tr tw)
  (d.tri (diffA (by decide)) (diffA (by decide)) (diffA (by decide)) wq ws tw.symm)
 rcases e with⟨a,b,c,g,i,j,k,l⟩|⟨eq,path⟩|⟨ne,c,g,i,j,k,l⟩
 ·have left (u:Fin 4):d.f (A u)=false:=by fin_cases u<;>first|exact a|exact g|exact j|exact k
  have right (u:Fin 4):d.f (B u)=false:=by fin_cases u<;>first|exact b|exact c|exact i|exact l
  exact (d.old a b).mp (h.2 P sep (fun x y p q↦(d.old (left x) (right y)).mpr (old x y p q)))
 ·have close {p q:Fin n} (hp:d.f p=true) (hq:d.f q=true)
    (x:G.Adj (A 0) p) (y:G.Adj p q) (z:G.Adj q (B 1)):G.Adj (A 0) (B 1):=by
   cases a:d.f (A 0) with
   | true => exact d.path a hp hq (eq.symm.trans a) x y z
   | false =>
    have b:=eq.symm.trans a
    have m:=d.maps hp hq y
    rw[d.unique hp a x.symm,d.unique hq b z] at m
    exact (d.old a b).mp m
  exact path.elim (fun e↦close e.1 e.2 up pq vq.symm) (fun e↦close e.1 e.2 ur rs vs.symm)
 ·cases a:d.f (A 0) with
  | true =>
   have b:d.f (B 1)=false:=by cases f:d.f (B 1)<;>first|rfl|exact (ne (a.trans f.symm)).elim
   exact d.bridge h.1 (diffA (by decide)) (diffA (by decide)) (diffB (by decide)) a b
    (c.trans a) (g.trans b) (i.trans a) (j.trans b) (k.trans a) (l.trans b)
    up pq vq.symm ur rs vs.symm wq.symm ws.symm tw
  | false =>
   have b:d.f (B 1)=true:=by cases f:d.f (B 1)<;>first|rfl|exact (ne (a.trans f.symm)).elim
   exact (d.bridge h.1 (diffB (by decide)) (diffB (by decide)) (diffA (by decide)) b a
    (g.trans b) (c.trans a) (j.trans b) (i.trans a) (l.trans b) (k.trans a)
    vq pq.symm up.symm vs rs.symm ur.symm tp.symm tr.symm tw.symm).symm
end
end LI
namespace LI
private inductive qd {n:ℕ} [Ze n]:CL (Fin n)→ Prop
 | base {G L R T}:qe G L R T→ qd G
 | graft {K G}:qd K→ Graft K G→ qd G
lemma qd.stable {n:ℕ} [Ze n] {G:CL (Fin n)} (h:qd G) :
  QO G:=by
 induction h with
 | base d => exact⟨d.codegree,fun P s e↦by by_contra no;exact d.Ei P s no e⟩
 | graft _ d ih => exact d.stable ih
lemma QR {n:ℕ} [Ze n] {H U:List (Za n)}
  (ind:Af H) (Dh: ∀P∈H,P.CO∈H)
  (sep: ∀P∈H,∀i j,P.Zi i≠P.Zj j) (inc:U⊆H) (Er:Qy U)
  (split:(Zk U∩Zl U).card=2)
  (Ee:(Qh U).edgeSet.ncard+1=2*(Zk U∪Zl U).card) :
  qd (Qh U):=by
 let L:=H.filter (fun P↦decide (P∈U∨P.CO∈U))
 let R:=Zk U
 let T:=Zl U
 have mem {P:Za n}:P∈L↔P∈H∧(P∈U∨P.CO∈U):=by simp[L]
 have sub:U⊆L:=fun _ p↦mem.mpr ⟨inc p,Or.inl p⟩
 have all (P:Za n) (p:P∈L):=(mem.mp p).2
 have Dk (P:Za n) (p:P∈L):P.CO∈L :=
  mem.mpr ⟨Dh _ (mem.mp p).1,(all P p).symm⟩
 have dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j:=fun P p↦sep P (mem.mp p).1
 have CY (P:Za n) (p:P∈L):P.Ag (Qh U):=by
  intro i j e
  refine⟨dis P p i j,?_⟩
  exact (all P p).imp (fun m↦⟨P,m,i,j,e,rfl,rfl⟩) (fun m↦⟨P.CO,m,j,i,e.symm,rfl,rfl⟩)
 have rt:=QG sub Er all split
 have tr:FoldRole L T R:=by
  have fs:U.map Za.CO⊆L:=by
   intro P p
   obtain⟨Q,q,rfl⟩:=EK.mp p
   exact Dk Q (sub q)
  have fa (P:Za n) (p:P∈L):P∈U.map Za.CO∨P.CO∈U.map Za.CO :=
   (all P p).symm.imp (fun m↦EK.mpr ⟨P.CO,m,rfl⟩) (fun m↦EL m)
  have e:Zl (U.map Za.CO)=R:=by
   ext x
   simp[QF,R,Dx,Za.CO]
  rw[←e]
  exact QG fs Er.CO fa (by rw[e,Bb];exact split)
 exact .base (L:=L) (R:=R) (T:=T) ⟨ind.filter _,Dk,CY,dis,fun _ _ e ↦
  e.2.imp Qn (fun m↦(Qn m).symm),split,Ee,rt,tr⟩
end LI
namespace LI
open Zf
section
variable {n:ℕ} [Ze n] {L S M:List (Za n)} {F Q:Za n}
lemma QS (ind:Af L) (dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (sub:S⊆L) (ord:Qq F S) :
  2*(Zk S).card+2*(Zl S).card ≤
   (Qh S).edgeSet.ncard+(Zk S∩Zl S).card.choose 2+4:=by
 let R:=Zk S
 let T:=Zl S
 let U:=L.filter (fun P↦decide (P∈S))
 have mem {P:Za n}:P∈U↔P∈S:=by
  simp only[U,EJ,decide_eq_true_eq]
  exact⟨And.right,fun p↦⟨sub p,p⟩⟩
 have CY (P:Za n) (p:P∈U):P.Ag (Qh S) :=
  fun i j e↦⟨dis P (sub (mem.mp p)) i j,Or.inl ⟨P,mem.mp p,i,j,e,rfl,rfl⟩⟩
 have tail (P:Za n) (p:P∈S):Zb P.Zi⊆R :=
  fun _ h↦Dx.mpr ⟨P,p,h⟩
 have step:T⊆SL (Qh S) R:=by
  intro x hx
  obtain⟨P,p,h⟩:=QF.mp hx
  exact SN P (CY P (mem.mpr p)) (tail P p) h
 have ii:Af U:=ind.filter _
 have low:=Qk (T:=T) ii CY (fun P p _ h↦QF.mpr ⟨P,mem.mp (Rv.mp p).1,h⟩) step
 have le:Zd.CN Ad R≤ We (Ru U R):=by
  rw[show Zd.CN Ad R=_ from (Qw ord).1]
  exact Qu fun P p↦WR (Rv.mpr ⟨mem.mpr p,tail P p⟩)
 have qg:=Cz le
 have bi:Af (Ru U R):=ii.filter _
 rw[bi.qg] at qg
 have a:R.card≤2*(Ru U R).length+2:=by
  by_cases h:1< R.card
  ·obtain⟨x,hx,y,hy,ne⟩:=BI.mp h
   rw[Zd.Tb ((Xb n).ne ne) hx hy] at qg
   omega
  ·omega
 have upper:=Ro (Qh S) (R∩T)
 change 2*R.card+2*T.card≤(Qh S).edgeSet.ncard+(R∩T).card.choose 2+4
 omega
lemma QT {D:List (Za n)} {x y:Fin n}
  (h:(Qh D).Adj x y):x∈Zk D∪Zl D :=
 h.2.elim (fun d↦BA _ (Qn d).1)
  (fun d↦BB _ (Qn d).2)
set_option maxHeartbeats 1500000 in
lemma QU (ind:Af L) (dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (Dh: ∀P∈L,P.CO∈L) (ord:Qq F S) (ord':Qq Q M)
  (su:S ++S.map Za.CO⊆L) (mu:M ++M.map Za.CO⊆L)
  (sep: ∀P∈S ++S.map Za.CO,P∉M ++M.map Za.CO)
  (unique: ∀P∈S,P.CO∉S)
  (apart: ¬ ∃P∈S,∃Y∈M,Qx P Y∨Qx P Y.CO)
  (sorted:(Zk M∩Zl M).card≤(Zk S∩Zl S).card)
  (Di:((Zk S∪Zl S)∪(Zk M∪Zl M)).card=4*(S.length+M.length)+2)
  (budget:(Qh S⊔Qh M).edgeSet.ncard+1 ≤
   2*((Zk S∪Zl S)∪(Zk M∪Zl M)).card) :
  let X:=(Zk S∪Zl S)∩(Zk M∪Zl M)
  (Zk S∩Zl S).card=2∧(Zk M∩Zl M).card=0 ∧
  (Qh S).edgeSet.ncard+1=2*(Zk S∪Zl S).card ∧
  qd (Qh S)∧X.card=4∧QH (Qh S⊓Qh M) (X∩Zk M) (X∩Zl M) ∧
  ∃P∈M,∀x∈X∩Zk M,∀y∈X∩Zl M,Dc P x y:=by
 intro X
 have a:=QS ind dis (fun _ p↦su (EE _ p)) ord
 have b:=QS ind dis (fun _ p↦mu (EE _ p)) ord'
 have c:=AL (Zk S) (Zl S)
 have d:=AL (Zk M) (Zl M)
 have k:=AL (Zk S∪Zl S) (Zk M∪Zl M)
 have w:=Set.ncard_union_add_ncard_inter (Qh S).edgeSet (Qh M).edgeSet
 rw[←SimpleGraph.edgeSet_inf,←Fn] at w
 have six:X.card+(Zk S∩Zl S).card+(Zk M∩Zl M).card=6:=by
  have l:=ord.roles
  have r:=ord'.roles
  unfold X
  omega
 have big:(Zk S∩Zl S).card=2:=by
  have DX:2≤(Zk S∩Zl S).card:=by
   by_contra! h
   have one:(Zk S∩Zl S).card≤1:=by omega
   rw[Nat.choose_eq_zero_of_lt h] at a
   rw[Nat.choose_eq_zero_of_lt (sorted.trans_lt h)] at b
   apply apart
   refine QN (G:=Qh S⊓Qh M) ord ord' one
    (sorted.trans one) six.le ind su mu sep (fun _ _ e↦e.1.2) (fun _ _ e↦e.2.2) ?_
   unfold X at six
   omega
  apply (Qb DX ?_).1
  rw[(Qw ord).1,(Qw ord).2]
  refine Qv ind (fun _ p↦su (EE _ p))
   (fun _ p↦su (EF _ p)) ?_
  intro P p m
  obtain⟨Y,y,rfl⟩:=EK.mp m
  exact unique Y y p
 let G:=Qh S⊓Qh M
 have vertex {x y:Fin n} (e:G.Adj x y):x∈X :=
  Br.mpr ⟨QT e.1,QT e.2⟩
 have hi:G.edgeSet.ncard≤ X.card.choose 2:=by
  rw[←Fj,FH]
  refine le_trans (AB ?_) (Ro G X)
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
   intro m
   have t:G.Adj x y:=Fr.mp m
   exact Ri.mpr ⟨t,vertex t,vertex t.symm⟩
 have need:4≤ G.edgeSet.ncard+(Zk M∩Zl M).card.choose 2:=by
  rw[big,show jz 2 2=1 by decide] at a
  unfold X at six
  unfold G
  omega
 have zero:(Zk M∩Zl M).card=0:=by
  by_contra no
  have cases:(Zk M∩Zl M).card=1∨(Zk M∩Zl M).card=2:=by omega
  rcases cases with h|h
  ·rw[show X.card=3 by omega,show jz 3 2=3 by decide] at hi
   rw[h,show jz 1 2=0 by decide] at need
   omega
  ·rw[show X.card=2 by omega,show jz 2 2=1 by decide] at hi
   rw[h,show jz 2 2=1 by decide] at need
   omega
 rw[zero,show jz 0 2=0 by decide,add_zero] at need
 let A:=X∩Zk M
 let B:=X∩Zl M
 have Eh:G≤ qf G A B:=by
  intro x y e
  rcases e.2.2 with h|h
  ·exact Or.inl ⟨Br.mpr ⟨vertex e,(Qn h).1⟩,
    Br.mpr ⟨vertex e.symm,(Qn h).2⟩,e⟩
  ·exact Or.inr ⟨Br.mpr ⟨vertex e.symm,(Qn h).1⟩,
    Br.mpr ⟨vertex e,(Qn h).2⟩,e.symm⟩
 have upper:=FK (Fm Eh)
 rw[Rk] at upper
 have prod:(edges G A B).card≤ A.card*B.card:=by
  rw[←AG]
  have sub:Dm G A B⊆A×ˢB:=by
   rintro⟨x,y⟩ e
   exact Bv.mpr ⟨(Rh.mp e).1,(Rh.mp e).2.1⟩
  exact le_trans Ax (AB sub)
 have Dg:A.card+B.card≤4:=by
  have eq:=AL A B
  have u:=AB (show A∪B⊆X from
   Cp Bg Bg)
  have v:=AB (show A∩B⊆Zk M∩Zl M from
   Bf Bh Bh)
  omega
 have fin: ∀i j:Fin 5,i.val+j.val≤4→4≤ i.val*j.val→ i.val=2∧j.val=2:=by decide
 obtain⟨ca,cb⟩:=fin ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ Dg (need.trans (upper.trans prod))
 change A.card=2 at ca
 change B.card=2 at cb
 have sq:QH G A B:=by
  by_contra no
  have:=(QI ca.le cb.le no).1
  omega
 have Ee:(Qh S).edgeSet.ncard+1=2*(Zk S∪Zl S).card:=by
  rw[ca,cb] at prod
  rw[zero,show jz 0 2=0 by decide] at b
  rw[big,show jz 2 2=1 by decide] at a
  have top:=upper.trans prod
  unfold G at top
  unfold X at six
  omega
 refine⟨big,zero,Ee,QR ind Dh dis (fun _ p↦su (EE _ p))
  ord.Er big Ee,by omega,sq,QL ord' ca cb (fun x hx y hy ↦
  QM (G:=G) (by omega) (fun _ _ e↦e.2.2) (sq.2.2 x hx y hy)
   (Br.mp hx).2 (Br.mp hy).2)⟩
end
end LI
namespace LI
section
variable {n:ℕ} {P:Za n} {A B:CM (Fin n)}
lemma QV (hb:B.card=2) {x:Fin n} (hx:x∈Zb P.Zi)
  (sub:B⊆Zb P.Zj): ∃y∈B,Dc P x y:=by
 obtain⟨i,_,rfl⟩:=Bm.mp hx
 obtain⟨u,hu,v,hv,ne⟩:=BI.mp (by omega:1< B.card)
 obtain⟨j,_,rfl⟩:=Bm.mp (sub hu)
 obtain⟨k,_,rfl⟩:=Bm.mp (sub hv)
 by_cases h:i=j
 ·subst j
  exact⟨_,hv,i,k,fun e↦ne (congrArg P.Zj e),rfl,rfl⟩
 ·exact⟨_,hu,i,j,h,rfl,rfl⟩
lemma QW (ha:A.card=2) (hb:B.card=2)
  (sq: ∀x∈A,∀y∈B,Dc P x y) (sub:B⊆Zb P.Zj) :
  ∀x∈Zb P.Zi \ A,∀y∈Zb P.Zj \ B,Dc P x y:=by
 intro x hx y hy
 obtain⟨xt,no⟩:=Bw.mp hx
 obtain⟨yh,out⟩:=Bw.mp hy
 obtain⟨i,_,rfl⟩:=Bm.mp xt
 obtain⟨j,_,rfl⟩:=Bm.mp yh
 refine⟨i,j,?_,rfl,rfl⟩
 rintro rfl
 have all (z) (h:z∈B):Dc P (P.Zi i) z:=by
  obtain⟨k,_,rfl⟩:=Bm.mp (sub h)
  exact⟨i,k,fun e↦out (e.symm▸h),rfl,rfl⟩
 obtain⟨u,hu,v,hv,ne⟩:=BI.mp (by omega:1< B.card)
 exact ne (Qr ha hb sq hu hv (all _ hu) (all _ hv) no)
lemma QX (c:A.card=2) {x y z:Fin n} (a:x∈A) (b:y∈A) (d:z∈A) :
  x=y∨x=z∨y=z:=by
 obtain⟨u,v,_,rfl⟩:=Ar.mp c
 simp only[Bo,By] at a b d
 rcases a with rfl|rfl<;>rcases b with rfl|rfl<;>rcases d with rfl|rfl<;>simp
set_option maxHeartbeats 1200000 in
lemma QY {K:CL (Fin n)}
  (sep: ∀i j,P.Zi i≠P.Zj j)
  (ha:A.card=2) (hb:B.card=2)
  (sq: ∀x∈A,∀y∈B,Dc P x y∧K.Adj x y)
  (freshL: ∀x∈Zb P.Zi,∀y,K.Adj x y→ x∈A)
  (freshR: ∀x∈Zb P.Zj,∀y,K.Adj x y→ x∈B) :
  Nonempty (Graft K (K⊔Qh [P])):=by
 let C:=Zb P.Zi \ A
 let D:=Zb P.Zj \ B
 let H:=K⊔Qh [P]
 have DW:=fun x hx y hy↦(sq x hx y hy).1
 obtain⟨a,ax⟩:=AF.mp (by omega:0< A.card)
 obtain⟨b,bx⟩:=AF.mp (by omega:0< B.card)
 have l {x y} (d:Dc P x y):x∈Zb P.Zi∧y∈Zb P.Zj:=by
  obtain⟨i,j,_,rfl,rfl⟩:=d
  exact⟨Bn _ (BC _),Bn _ (BC _)⟩
 have la:A⊆Zb P.Zi:=fun x h↦(l (DW x h b bx)).1
 have rb:B⊆Zb P.Zj:=fun y h↦(l (DW a ax y h)).2
 have cc:C.card=2:=by unfold C;rw[AJ la,SA,ha]
 have dd:D.card=2:=by unfold D;rw[AJ rb,SA,hb]
 have comp:=QW ha hb DW rb
 have diff {x y} (hx:x∈Zb P.Zi) (hy:y∈Zb P.Zj):x≠y:=by
  obtain⟨i,_,rfl⟩:=Bm.mp hx
  obtain⟨j,_,rfl⟩:=Bm.mp hy
  exact sep i j
 have new {x y} (e:Dc P x y):H.Adj x y :=
  Or.inr ⟨diff (l e).1 (l e).2,Or.inl ⟨P,EI,e⟩⟩
 let f:=fun x↦decide (x∈C∨x∈D)
 have mark {x}:f x=true↔x∈C∨x∈D:=decide_eq_true_iff
 have oldL {x} (h:x∈Zb P.Zi):f x=false↔x∈A:=by
  have out:x∉D:=fun d↦diff h (Bw.mp d).1 rfl
  simp[f,out,C,h]
 have oldR {x} (h:x∈Zb P.Zj):f x=false↔x∈B:=by
  have out:x∉C:=fun c↦diff (Bw.mp c).1 h rfl
  simp[f,out,D,h]
 have edge {x y} (e:H.Adj x y):K.Adj x y∨Dc P x y∨Dc P y x:=by
  refine e.imp_right fun d↦ ?_
  simpa[Ai] using d.2
 have fromL {x y} (c:x∈C) (e:H.Adj x y):Dc P x y:=by
  obtain⟨h,no⟩:=Bw.mp c
  exact ((edge e).resolve_left fun k↦no (freshL x h y k)).resolve_right fun d↦diff h (l d).2 rfl
 have fromR {x y} (d:x∈D) (e:H.Adj x y):Dc P y x:=by
  obtain⟨h,no⟩:=Bw.mp d
  exact ((edge e).resolve_left fun k↦no (freshR x h y k)).resolve_left fun w↦diff (l w).1 h rfl
 have oppL {x y} (c:x∈C) (hy:f y=true) (e:H.Adj x y):y∈D :=
  (mark.mp hy).resolve_left fun w↦diff (Bw.mp w).1 (l (fromL c e)).2 rfl
 have oppR {x y} (d:x∈D) (hy:f y=true) (e:H.Adj x y):y∈C :=
  (mark.mp hy).resolve_right fun w↦diff (l (fromR d e)).1 (Bw.mp w).1 rfl
 have existsM (x): ∃y,f x=true→ f y=false∧H.Adj x y:=by
  by_cases h:f x=true
  ·rcases mark.mp h with c|d
   ·obtain⟨y,m,e⟩:=QV (P:=P) hb (Bw.mp c).1 rb
    exact⟨y,fun _↦⟨(oldR (rb m)).mpr m,new e⟩⟩
   ·obtain⟨y,m,e⟩:=QV (P:=P.CO) ha (Bw.mp d).1 la
    exact⟨y,fun _↦⟨(oldL (la m)).mpr m,(new (Qs e)).symm⟩⟩
  ·exact⟨x,fun e↦(h e).elim⟩
 choose m hm using existsM
 have ml {x} (h:f x=true) (c:x∈C):=(oldR (l (fromL c (hm x h).2)).2).mp (hm x h).1
 have mr {x} (h:f x=true) (d:x∈D):=(oldL (l (fromR d (hm x h).2)).1).mp (hm x h).1
 refine⟨⟨f,m,?_,fun {_}↦hm _,?_,?_,?_,?_,?_⟩⟩
 ·intro x y hx hy
  have old {u v} (a:f u=false) (b:f v=false) (d:Dc P u v) :=
   (sq u ((oldL (l d).1).mp a) v ((oldR (l d).2).mp b)).2
  exact⟨Or.inl,fun e↦(edge e).elim id fun z↦z.elim (old hx hy) fun t↦(old hy hx t).symm⟩
 ·intro x y hx hy e
  rcases mark.mp hx with c|d
  ·exact Qr ha hb DW (ml hx c) ((oldR (l (fromL c e)).2).mp hy)
    (fromL c (hm x hx).2) (fromL c e) (Bw.mp c).2
  ·exact Qr (P:=P.CO) hb ha (fun y h x g↦Qs (DW x g y h))
    (mr hx d) ((oldL (l (fromR d e)).1).mp hy) (Qs (fromR d (hm x hx).2))
    (Qs (fromR d e)) (Bw.mp d).2
 ·intro x y hx hy eq
  have e:=(hm y hy).2
  rw[←eq] at e
  rcases mark.mp hx with c|d<;>rcases mark.mp hy with u|v
  ·exact Qr (P:=P.CO) dd cc (fun y h x g↦Qs (comp x g y h))
    c u (Qs (fromL c (hm x hx).2)) (Qs (fromL u e))
    (fun t↦(Bw.mp t).2 (ml hx c))
  ·exact (diff (la (mr hy v)) (rb (ml hx c)) eq.symm).elim
  ·exact (diff (la (mr hx d)) (rb (ml hy u)) eq).elim
  ·exact Qr cc dd comp d v (fromR d (hm x hx).2) (fromR v e)
    (fun t↦(Bw.mp t).2 (mr hx d))
 ·intro x y hx hy e
  rcases mark.mp hx with c|d
  ·exact (sq _ (mr hy (oppL c hy e)) _ (ml hx c)).2.symm
  ·exact (sq _ (mr hx d) _ (ml hy (oppR d hy e))).2
 ·intro x i j y hx hi hj hy e g h
  rcases mark.mp hx with c|d
  ·exact new (comp _ c _ (oppL (oppR (oppL c hi e) hj g) hy h))
  ·exact (new (comp _ (oppR (oppL (oppR d hi e) hj g) hy h) _ d)).symm
 ·intro x i j k hx hi hj hk e g h
  rcases mark.mp hx with c|d
  ·exact QX dd (oppL c hi e) (oppL c hj g) (oppL c hk h)
  ·exact QX cc (oppR d hi e) (oppR d hj g) (oppR d hk h)
end
end LI
namespace LI
section
variable {n:ℕ} {U V:List (Za n)} {P F:Za n}
lemma QZ (sub:U⊆V):Qh U≤ Qh V:=by
 intro x y e
 have go {a b}:Ai U a b→ Ai V a b:=by
  rintro⟨Q,q,d⟩
  exact⟨Q,sub q,d⟩
 exact⟨e.1,e.2.imp go go⟩
lemma Pa:Qh (P::U)=Qh U⊔Qh [P]:=by
 apply le_antisymm _ (sup_le (QZ (by simp)) (QZ (by simp)))
 intro x y e
 rcases e.2 with d|d<;>rcases Qo d with r|r
 ·exact Or.inr ⟨e.1,Or.inl ⟨P,EI,r⟩⟩
 ·exact Or.inl ⟨e.1,Or.inl r⟩
 ·exact Or.inr ⟨e.1,Or.inr ⟨P,EI,r⟩⟩
 ·exact Or.inl ⟨e.1,Or.inr r⟩
lemma Qq.contains (ord:Qq F U):F∈U:=by
 induction ord with
 | root => simp
 | step _ _ ih => exact EH _ ih
variable [Ze n]
lemma Pb {K:CL (Fin n)} (base:qd K)
  (ord:Qq F U) (sub:U⊆V) (dis:Disjoint (Zk V) (Zl V))
  {A B:CM (Fin n)} (ca:A.card=2) (cb:B.card=2)
  (sq: ∀x∈A,∀y∈B,Dc F x y∧K.Adj x y)
  (touch: ∀ ⦃x y⦄,K.Adj x y→(x∈Zk V→ x∈A)∧(x∈Zl V→ x∈B)) :
  qd (K⊔Qh U):=by
 have diff {x y} (l:x∈Zk V) (r:y∈Zl V):x≠y :=
  fun e↦AQ.mp dis l (e.symm▸r)
 have sep (P:Za n) (p:P∈V) (i j):P.Zi i≠P.Zj j :=
  diff (Dx.mpr ⟨P,p,Bn _ (BC i)⟩)
   (QF.mpr ⟨P,p,Bn _ (BC j)⟩)
 induction ord with
 | root =>
  have f:=sub EI
  exact .graft base (QY (sep F f) ca cb sq
   (fun x hx _ e↦(touch e).1 (Dx.mpr ⟨F,f,hx⟩))
   (fun y hy _ e↦(touch e).2 (QF.mpr ⟨F,f,hy⟩))).some
 | @step P S ord join ih =>
  have p:=sub EI
  have inc:S⊆V:=fun _ h↦sub (EH _ h)
  have l {x} (h:x∈Zk S):x∈Zk V:=by
   obtain⟨Q,q,w⟩:=Dx.mp h
   exact Dx.mpr ⟨Q,inc q,w⟩
  have r {x} (h:x∈Zl S):x∈Zl V:=by
   obtain⟨Q,q,w⟩:=QF.mp h
   exact QF.mpr ⟨Q,inc q,w⟩
  rw[Pa,←sup_assoc]
  apply qd.graft (ih inc)
  apply Nonempty.some
  refine QY (sep P p) join.1 join.2.1 ?_ ?_ ?_
  ·intro x hx y hy
   obtain⟨a,b⟩:=join.2.2 x hx y hy
   exact⟨a,Or.inr ⟨diff (l (Qn b).1) (r (Qn b).2),Or.inl b⟩⟩
  ·intro x hx y e
   have v:=(Dx (S:=V)).mpr ⟨P,p,hx⟩
   refine Br.mpr ⟨hx,?_⟩
   rcases e with k|g
   ·obtain⟨b,hb⟩:=AF.mp (by omega:0< B.card)
    exact (Qn (S:=S) ⟨F,ord.contains,(sq x ((touch k).1 v) b hb).1⟩).1
   ·rcases g.2 with d|d
    ·exact (Qn d).1
    ·exact (diff v (r (Qn d).2) rfl).elim
  ·intro x hx y e
   have v:=(QF (S:=V)).mpr ⟨P,p,hx⟩
   refine Br.mpr ⟨hx,?_⟩
   rcases e with k|g
   ·obtain⟨a,ha⟩:=AF.mp (by omega:0< A.card)
    exact (Qn (S:=S) ⟨F,ord.contains,(sq a ha x ((touch k).2 v)).1⟩).2
   ·rcases g.2 with d|d
    ·exact (diff (l (Qn d).1) v rfl).elim
    ·exact (Qn d).2
lemma Pc {L S M:List (Za n)} {Q:Za n}
  (ind:Af L) (dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (Dh: ∀P∈L,P.CO∈L) (ord:Qq F S) (ord':Qq Q M)
  (su:S ++S.map Za.CO⊆L) (mu:M ++M.map Za.CO⊆L)
  (sep: ∀P∈S ++S.map Za.CO,P∉M ++M.map Za.CO)
  (unique: ∀P∈S,P.CO∉S)
  (apart: ¬ ∃P∈S,∃Y∈M,Qx P Y∨Qx P Y.CO)
  (sorted:(Zk M∩Zl M).card≤(Zk S∩Zl S).card)
  (Di:((Zk S∪Zl S)∪(Zk M∪Zl M)).card=4*(S.length+M.length)+2)
  (budget:(Qh S⊔Qh M).edgeSet.ncard+1 ≤
   2*((Zk S∪Zl S)∪(Zk M∪Zl M)).card) :
  qd (Qh S⊔Qh M):=by
 obtain⟨_,zero,_,hull,_,⟨ca,cb,sq⟩,Y,y,dart⟩ :=
  QU ind dis Dh ord ord' su mu sep unique apart sorted Di budget
 obtain⟨W,w,u,v⟩:=QA ind Dh (fun _ p↦mu (EE _ p)) ord'.Er y
 rw[show Qh M=Qh W from le_antisymm (QZ v) (QZ u)]
 refine Pb hull w u (AP.mpr (At.mp zero)) ca cb
  (fun x hx z hz↦⟨dart x hx z hz,(sq x hx z hz).1⟩) ?_
 intro x z e
 have old:=QT e
 exact⟨fun h↦Br.mpr ⟨Br.mpr ⟨old,BA _ h⟩,h⟩,
  fun h↦Br.mpr ⟨Br.mpr ⟨old,BB _ h⟩,h⟩⟩
end
end LI
namespace LI
section
variable {n:ℕ} {L A:List (Za n)} {P Q R:Za n}
def Pd (L:List (Za n)) (P Q:Za n):Prop :=
 ∀C:Za n→ Prop,(∀X∈L,C X↔C X.CO) →
  (∀X∈L,∀Y∈L,Qx X Y→ C Y→ C X)→(C P↔C Q)
def El (L:List (Za n)):Prop :=
 ∃P∈L,∃Q∈L,∃R∈L,¬Pd L P Q∧ ¬Pd L P R∧ ¬Pd L Q R
lemma Pd.refl (L:List (Za n)) (P):Pd L P P :=
 fun _ _ _↦Iff.rfl
lemma Pd.rev (h:Pd L P Q):Pd L Q P :=
 fun C f s↦(h C f s).symm
lemma Pd.DI (h:Pd L P Q) (k:Pd L Q R):Pd L P R :=
 fun C f s↦(h C f s).trans (k C f s)
lemma Pd.Em (p:P∈L):Pd L P P.CO:=fun _ f _↦f P p
lemma Pd.DW (p:P∈L) (q:Q∈L) (e:Qx P Q):Pd L P Q :=
 fun _ _ s↦⟨s Q q P p e.symm,s P p Q q e⟩
lemma Pe (Dk: ∀X∈L,X.CO∈L)
  (Ei: ∀X∈A,∀Y∈L,Pd L X Y→ Y∈A)
  (one: ∀X∈A,∀Y∈A,Pd L X Y):Ek A:=by
 intro U sub ne _ missing
 by_contra no
 let C (X:Za n):=X∈U∨X.CO∈U
 have stable (X) (x:X∈L) (Y) (y:Y∈L) (s:Qx X Y) (h:C Y):C X:=by
  by_contra bad
  have Ef:X∉U∧X.CO∉U:=not_or.mp bad
  rcases h with t|t
  ·exact no ⟨X,Ei Y (sub t) X x (Pd.DW y x s.symm),Ef.1,Ef.2,Y,t,s⟩
  ·exact no ⟨X.CO,Ei _ (sub t) _ (Dk _ x) (Pd.DW (Dk _ y) (Dk _ x) s.CO.symm),
    Ef.2,Ef.1,Y.CO,t,s.CO⟩
 apply missing
 obtain⟨X,x⟩: ∃X,X∈U:=by cases U with|nil => contradiction|cons X _ => exact⟨X,EI⟩
 intro Y y
 exact (one X (sub x) Y y C (fun _ _↦or_comm) stable).mp (Or.inl x)
lemma Pf (Dk: ∀X∈L,X.CO∈L) (many: ¬Ek L)
  (few: ¬El L) :
  ∃c:Za n→ Bool,
   let A:=L.filter c
   let B:=L.filter (fun P↦ !(c P))
   (∃P,P∈A)∧(∃P,P∈B) ∧
   (∀X∈A,X.CO∈A)∧(∀X∈B,X.CO∈B) ∧
   Ek A∧Ek B ∧
   ∀X∈A,∀Y∈B,¬Qx X Y:=by
 have diff: ∃P∈L,∃Q∈L,¬Pd L P Q:=by
  by_contra! no
  exact many (Pe Dk (fun _ _ _ y _↦y) no)
 obtain⟨P,p,Q,q,pq⟩:=diff
 let c (X):=decide (Pd L P X)
 let A:=L.filter c
 let B:=L.filter (fun X↦ !(c X))
 have a {X}:X∈A↔X∈L∧Pd L P X:=by simp[A,c]
 have b {X}:X∈B↔X∈L∧Pd L Q X:=by
  simp only[B,c,EJ,Bool.not_eq_true',decide_eq_false_iff_not]
  exact⟨fun⟨x,m⟩↦⟨x,by by_contra h;exact few ⟨P,p,Q,q,X,x,pq,m,h⟩⟩,
   fun⟨x,m⟩↦⟨x,fun h↦pq (h.DI m.rev)⟩⟩
 have cls (D:List (Za n)) (R:Za n)
   (e: ∀{X},X∈D↔X∈L∧Pd L R X) :
   (∀X∈D,X.CO∈D)∧Ek D:=by
  refine⟨fun X x↦e.mpr ⟨Dk _ (e.mp x).1,(e.mp x).2.DI (.Em (e.mp x).1)⟩,
   Pe Dk ?_ ?_⟩
  ·exact fun _ x _ y h↦e.mpr ⟨y,(e.mp x).2.DI h⟩
  ·exact fun _ x _ y↦(e.mp x).2.rev.DI (e.mp y).2
 obtain⟨pa,ca⟩:=cls A P a
 obtain⟨pb,cb⟩:=cls B Q b
 refine⟨c,⟨P,a.mpr ⟨p,.refl _ _⟩⟩,⟨Q,b.mpr ⟨q,.refl _ _⟩⟩,pa,pb,ca,cb,?_⟩
 intro X x Y y h
 exact pq (((a.mp x).2.DI (.DW (a.mp x).1 (b.mp y).1 h)).DI (b.mp y).2.rev)
end
end LI
namespace LI
section
variable {n:ℕ} [Ze n] {L:List (Za n)}
lemma Pg {A:List (Za n)}
  (ind:Af A) (Dk: ∀X∈A,X.CO∈A)
  (sep: ∀X∈A,∀i j,X.Zi i≠X.Zj j)
  (ne: ∃X,X∈A) (comp:Ek A) :
  ∃F S,Qq F S∧(∀P∈S,P.CO∉S)∧A.length=S.length+S.length ∧
   (S ++S.map Za.CO⊆A)∧Zk A=Zk S∪Zl S ∧
   Qh A=Qh S:=by
 obtain⟨F,f⟩:=ne
 obtain⟨S,sub,_,all,_,ord,unique,Di⟩:=comp.orient ind Dk sep f
 have fs (P:Za n) (p:P∈S):=Dk _ (sub p)
 refine⟨F,S,ord,unique,Di,?_,?_,le_antisymm ?_ (QZ sub)⟩
 ·intro P p
  rcases ED.mp p with p|p
  ·exact sub p
  ·obtain⟨Q,q,rfl⟩:=EK.mp p
   exact fs _ q
 ·ext x
  rw[Bz]
  constructor
  ·intro h
   obtain⟨P,p,e⟩:=Dx.mp h
   exact (all P p).imp (fun a↦Dx.mpr ⟨P,a,e⟩) (fun b↦QF.mpr ⟨P.CO,b,e⟩)
  ·rintro (h|h)
   ·obtain⟨P,p,e⟩:=Dx.mp h
    exact Dx.mpr ⟨P,sub p,e⟩
   ·obtain⟨P,p,e⟩:=QF.mp h
    exact Dx.mpr ⟨P.CO,fs _ p,e⟩
 ·have go {x y} (d:Ai A x y):(Qh S).Adj x y:=by
   obtain⟨P,p,i,j,h,rfl,rfl⟩:=d
   exact⟨sep P p i j,(all P p).imp (fun a↦⟨P,a,i,j,h,rfl,rfl⟩)
    (fun a↦⟨P.CO,a,j,i,h.symm,rfl,rfl⟩)⟩
  exact fun _ _ e↦e.2.elim go (fun d↦(go d).symm)
set_option maxHeartbeats 1000000 in
lemma Ph (ind:Af L) (Dk: ∀X∈L,X.CO∈L)
  (sep: ∀X∈L,∀i j,X.Zi i≠X.Zj j)
  (Di:(Zk L).card=2*L.length+2)
  (Ee:(Qh L).edgeSet.ncard+1=2*(Zk L).card)
  (many: ¬Ek L) (few: ¬El L):qd (Qh L):=by
 obtain⟨c,na,nb,pa,pb,ca,cb,apart⟩:=Pf Dk many few
 let A:=L.filter c
 let B:=L.filter (fun X↦ !(c X))
 have sa:A⊆L:=fun _ x↦(EJ.mp x).1
 have sb:B⊆L:=fun _ x↦(EJ.mp x).1
 obtain⟨F,S,o,u,asize,s,la,ga⟩:=Pg (ind.filter _) pa (fun X x↦sep X (sa x)) na ca
 obtain⟨Q,M,p,v,bsize,m,lb,gb⟩:=Pg (ind.filter _) pb (fun X x↦sep X (sb x)) nb cb
 have Eh (X) (x:X∈L):X∈A∨X∈B:=by
  cases e:c X<;>simp[A,B,x,e]
 have lengths:A.length+B.length=L.length:=by
  have aux (U:List (Za n)) :
    (U.filter c).length+(U.filter (fun X↦ !(c X))).length=U.length:=by
   induction U with
   | nil => simp
   | cons X U ih => cases e:c X<;>simp[Ez,e]<;>omega
  exact aux L
 have qf:Qh L=Qh S⊔Qh M:=by
  rw[←ga,←gb]
  refine le_antisymm ?_ (sup_le (QZ sa) (QZ sb))
  have go {x y} (d:Ai L x y) (ne:x≠y):(Qh A⊔Qh B).Adj x y:=by
   obtain⟨X,h,t⟩:=d
   exact (Eh X h).imp (fun a↦⟨ne,Or.inl ⟨X,a,t⟩⟩) (fun b↦⟨ne,Or.inl ⟨X,b,t⟩⟩)
  exact fun _ _ e↦e.2.elim (fun d↦go d e.1) (fun d↦(go d e.1.symm).symm)
 have sets:Zk L=(Zk S∪Zl S)∪(Zk M∪Zl M):=by
  rw[←la,←lb]
  ext x
  rw[Bz]
  constructor
  ·intro h
   obtain⟨X,t,d⟩:=Dx.mp h
   exact (Eh X t).imp (fun a↦Dx.mpr ⟨X,a,d⟩) (fun b↦Dx.mpr ⟨X,b,d⟩)
  ·rintro (h|h)
   ·obtain⟨X,t,d⟩:=Dx.mp h
    exact Dx.mpr ⟨X,sa t,d⟩
   ·obtain⟨X,t,d⟩:=Dx.mp h
    exact Dx.mpr ⟨X,sb t,d⟩
 have no (X) (x:X∈A) (y:X∈B):False:=by
  have a:=(EJ.mp x).2
  have b:=(EJ.mp y).2
  simp[a] at b
 have inc:=List.Subset.trans s sa
 have inc':=List.Subset.trans m sb
 rw[qf] at Ee ⊢
 rw[sets] at Ee Di
 change A.length=S.length+S.length at asize
 change B.length=M.length+M.length at bsize
 rcases le_total (Zk M∩Zl M).card (Zk S∩Zl S).card with le|le
 ·refine Pc ind sep Dk o p inc inc' (fun X x y↦no X (s x) (m y)) u ?_ le (by omega) Ee.le
  rintro⟨X,x,Y,y,h⟩
  have a:=s (EE _ x)
  have b:=m (EE _ y)
  exact h.elim (apart X a Y b) (apart X a _ (pb _ b))
 ·rw[sup_comm] at Ee ⊢
  rw[Finset.union_comm (Zk S∪Zl S)] at Ee Di
  refine Pc ind sep Dk p o inc' inc (fun X x y↦no X (s y) (m x)) v ?_ le (by omega) Ee.le
  rintro⟨X,x,Y,y,h⟩
  have a:=m (EE _ x)
  have b:=s (EE _ y)
  exact h.elim (fun e↦apart Y b X a e.symm) (fun e↦apart _ (pa _ b) X a e.symm)
end
end LI
namespace LI
lemma Pj {n:ℕ} [Ze n] {G:CL (Fin n)}
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  {S:List (Za n)} (ind:Af S)
  (Ag: ∀P∈S,P.Ag G) (sep: ∀P∈S,∀i j,P.Zi i≠P.Zj j)
  (Dh: ∀P∈S,P.CO∈S) (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {B:CM (Fin n)} (Dd:Zc.CR (Su S) B) (self:SL G B=B)
  (few: ¬El (Ru S B)):qd (Zf.qf G B B):=by
 let L:=Ru S B
 let K:=Qc S B
 have CX:=(SC genT S ind.qg).1
 have bs (P:Za n) (p:P∈L):Zb P.Zj⊆B :=
  self▸SN P (Ag _ (Rv.mp p).1) (Rv.mp p).2
 have Dk: ∀P∈L,P.CO∈L:=fun P p↦Rv.mpr ⟨Dh P (Rv.mp p).1,bs P p⟩
 have dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j:=fun P p↦sep _ (Rv.mp p).1
 have CY: ∀P∈L,P.Ag K:=fun P p i j e↦⟨dis P p i j,Or.inl ⟨P,p,i,j,e,rfl,rfl⟩⟩
 have cov {v:Fin n} (hv:v∈B): ∃Q∈L,v∈Zb Q.Zi:=by
  obtain⟨Q,q,t,e⟩:=RQ genT CX Dd hv
  exact⟨Q,Rv.mpr ⟨q,t⟩,e⟩
 have Di:B.card=2*L.length+2:=SF genT S ind.qg Dd
 obtain⟨v,hv⟩:=AF.mp (show 0< B.card by omega)
 obtain⟨F,f,_⟩:=cov hv
 have ii:Af L:=ind.filter _
 by_cases comp:Ek L
 case neg =>
  have left:Zk L=B:=by
   ext x
   exact⟨fun h↦by
    obtain⟨P,p,e⟩:=Dx.mp h
    exact (Rv.mp p).2 e,fun h↦Dx.mpr (cov h)⟩
  obtain⟨union,Ee⟩:=Qd gen genT ind Ag sep Dh qa Dd self
  rw[←union]
  exact Ph ii Dk dis (L:=L) ((congrArg EW left).trans Di) (by rw[left];exact Ee) comp few
 obtain⟨U,sub,Er,all,card,_⟩:=comp.orient ii Dk dis f
 let R:=Zk U
 let T:=Zl U
 have eq:R∪T=B:=by
  ext x
  rw[Bz]
  constructor
  ·rintro (h|h)
   ·obtain⟨Q,q,e⟩:=Dx.mp h
    exact (Rv.mp (sub q)).2 e
   ·obtain⟨Q,q,e⟩:=QF.mp h
    exact bs Q (sub q) e
  ·intro xB
   obtain⟨Q,q,e⟩:=cov xB
   exact (all Q q).imp (fun m↦Dx.mpr ⟨Q,m,e⟩) (fun m↦QF.mpr ⟨Q.CO,m,e⟩)
 have split:(R∩T).card=2:=by
  have h:=AL R T
  rw[eq] at h
  change R.card+T.card=2*L.length+4 at card
  omega
 obtain⟨union,Ee⟩:=Qd gen genT ind Ag sep Dh qa Dd self
 have graphs:K=Qh U:=by
  have En {x y:Fin n} (e:Ai L x y):(Qh U).Adj x y:=by
   obtain⟨P,p,i,j,h,rfl,rfl⟩:=e
   exact⟨dis P p i j,(all P p).imp (fun m↦⟨P,m,i,j,h,rfl,rfl⟩)
    (fun m↦⟨P.CO,m,j,i,h.symm,rfl,rfl⟩)⟩
  have back {x y:Fin n} (e:Ai U x y):K.Adj x y:=by
   obtain⟨P,p,i,j,h,rfl,rfl⟩:=e
   exact CY P (sub p) i j h
  exact le_antisymm (fun _ _ e↦e.2.elim En (fun d↦(En d).symm))
   (fun _ _ e↦e.2.elim back (fun d↦(back d).symm))
 rw[←union]
 change qd K
 rw[graphs]
 apply QR ii Dk dis sub Er split
 rw[←graphs,show Zk U∪Zl U=B from eq]
 exact Ee
lemma Pk {n:ℕ} [Ze n] {G H:CL (Fin n)}
  (W:Ae G H) {B:CM (Fin n)}
  (Df:Zb W.CP.Zi∪Zb W.CP.Zj⊆B)
  (hull:qd (Zf.qf G B B)):False:=by
 apply W.missing
 rw[←W.Wu,←W.DA]
 apply Zf.graph_le G B B
 refine hull.stable.2 W.CP W.Wv (fun i j e old↦ ?_)
 exact Or.inl ⟨Df (BA _ (Bn _ (BC i))),
  Df (BB _ (Bn _ (BC j))),W.Wy e old⟩
end LI
namespace LI
section
open Aa
variable {n:ℕ} [Ze n]
def Pl (P Q:Za n) (S:List (Za n)) (B:CM (Fin n)):Prop :=
 ∃A,A⊆Su (P::Q::S)∧Zc.CT A ∧
  TK Ad A=We (P::Q::S)∧Zc.CR A B ∧
  Zb P.Zi∪Zb Q.Zi⊆B ∧
  Zd.CN Ad B≤ We (Ru (P::Q::S) B) ∧
  (∀v∈B,∃X∈Ru (P::Q::S) B,v∈Zb X.Zi) ∧
  (∀v,Wf (P::Q::S) v⊓Zd.CN Ad B≤ Wf (Ru (P::Q::S) B) v) ∧
  B.card=Ak ℚ (We (Ru S B))+5
def Pm (P Q:Za n) (S:List (Za n)):Prop :=
 ∃B,Pl P Q S B
lemma Pn {D E:qn n} (d:Disjoint D E) :
  Ak ℚ (D⊔E:qn n)=Ak ℚ D+Ak ℚ E:=by
 have a:=CA D E
 rw[d.eq_bot,finrank_bot,add_zero] at a
 exact a
lemma Po {L:List (Za n)} {B:CM (Fin n)}
  {T:qn n} (dis:Disjoint (Zd.CN Ad B) T)
  (out: ∀X∈L,¬Zb X.Zi⊆B→ X.CN≤ T)
  (v:Fin n):Wf L v⊓Zd.CN Ad B≤ Wf (Ru L B) v:=by
 have le:Wf L v≤ Wf (Ru L B) v⊔T:=by
  induction L with
  | nil => exact bot_le
  | cons X L ih =>
   have prev:=ih (fun Y y↦out Y (EH _ y))
   by_cases h:Zb X.Zi⊆B
   ·rw[show Ru (X::L) B=X::Ru L B by simp[Ru,h],Wf,Wf]
    exact sup_le (le_sup_left.trans le_sup_left) (prev.trans (sup_le_sup le_sup_right le_rfl))
   ·rw[show Ru (X::L) B=Ru L B by simp[Ru,h],Wf]
    exact sup_le (((X.Wc v).trans (out _ EI h)).trans le_sup_right) prev
 have inc:We (Ru L B)≤ Zd.CN Ad B:=by
  apply Qu
  intro X x
  rw[Za.CN,Sq]
  exact Zd.UX _ (Rv.mp x).2
 intro z hz
 obtain⟨x,hx,y,hy,add⟩:=CH.mp (le hz.1)
 have e:=WT dis (inc (Wg _ v hx)) hy hz.2 (Gf _) (add.trans (add_zero z).symm)
 exact e.1▸hx
set_option maxHeartbeats 1600000 in
lemma Pp (gen:CQ (Ad (n:=n))) {S:List (Za n)}
  (P Q:Za n)
  (dp:Disjoint P.CN (We S)) (dq:Disjoint Q.CN (We S))
  (drop:Ah (We S) (P.CN⊔Q.CN)=3) :
  Pm P Q S:=by
 let L:=P::Q::S
 let D:=We S
 obtain⟨A,sub,sp,eq⟩:=Sg (Xb n) (Su L) (Sv L)
 rw[←Sw] at eq
 have sz:=fun T (t:T∈A)↦Sv L T (sub t)
 have find (X:Za n) (x:X∈L) :
   ∃B,Zc.CR A B∧Zb X.Zi⊆B:=by
  apply Sj gen sz sp (by rw[SA];decide)
  rw[eq,←Sq]
  exact WR x
 obtain⟨B,Dd,hp⟩:=find P EI
 let R:=Zd.CN Ad B
 let T:=TK Ad (A.filter (fun U↦ ¬U⊆B))
 have dis:Disjoint R T:=Sm (Xb n) gen sz sp Dd
 have Df (X:Za n) (h:Zb X.Zi⊆B):X.CN≤ R:=by
  rw[Za.CN,Sq]
  exact Zd.UX Ad h
 have Dj (X:Za n) (x:X∈L) (h: ¬Zb X.Zi⊆B):X.CN≤ T:=by
  obtain⟨C,c,u⟩:=find X x
  have Dl:=Zc.Tz sp Dd c (fun e↦h (e.symm▸u))
  rw[Za.CN,Sq]
  refine (Zd.UX Ad u).trans ?_
  rw[←Sk (Xb n) gen sz sp c]
  apply Cm
  intro Y y
  obtain⟨a,b⟩:=Bl.mp y
  refine Bl.mpr ⟨a,fun t↦ ?_⟩
  have low:=AB (BO t b)
  have:=sz Y a
  omega
 let I:=We (Ru S B)
 let J:=D⊓T
 have ir:I≤ R:=Qu fun X x↦Df X (Rv.mp x).2
 have id':I≤ D:=(RB _ _).1
 have jt:J≤ T:=inf_le_right
 have split:D=I⊔J:=by
  refine le_antisymm (Qu ?_) (sup_le id' inf_le_left)
  intro X x
  by_cases h:Zb X.Zi⊆B
  ·exact (WR (Rv.mpr ⟨x,h⟩)).trans le_sup_left
  ·exact (le_inf (WR x) (Dj X (by simp[L,x]) h)).trans le_sup_right
 have d0:=Pn (dis.mono ir jt)
 rw[←split] at d0
 have CY:We L=D⊔(P.CN⊔Q.CN):=by
  change P.CN⊔(Q.CN⊔D)=_
  ac_rfl
 have dim:Ak ℚ (We L)=Ak ℚ D+3:=by
  rw[CY,WG,drop]
 have ip:=Pn (dp.mono_right id')
 have p2:Ak ℚ P.CN=2:=XY _
 have pr:=Df P hp
 have hq:Zb Q.Zi⊆B:=by
  by_contra no
  have qt:=Dj Q (by simp[L]) no
  have jq:=Pn (dq.mono_right (show J≤ D from inf_le_left))
  have q2:Ak ℚ Q.CN=2:=XY _
  have d:=Pn (dis.mono (sup_le pr ir) (sup_le qt jt))
  rw[CY,split] at dim
  rw[split] at d0
  rw[show (I⊔J)⊔(P.CN⊔Q.CN)=(P.CN⊔I)⊔(Q.CN⊔J) by ac_rfl] at dim
  omega
 have qr:=Df Q hq
 have rle:R≤ We L:=by
  rw[←eq,show R=Zd.CN Ad B from rfl,←Sk (Xb n) gen sz sp Dd]
  exact Cm (AW _ _)
 have endeq:We L=R⊔J:=by
  refine le_antisymm ?_ (sup_le rle ((show J≤ D from inf_le_left).trans (CY.symm▸le_sup_left)))
  rw[CY,split]
  exact sup_le (sup_le_sup ir le_rfl) ((sup_le pr qr).trans le_sup_left)
 have fin:=Pn (dis.mono_right jt)
 rw[←endeq] at fin
 have big:=AB hp
 rw[SA] at big
 obtain⟨a,ha,b,hb,ne⟩:=BI.mp (by omega:1< B.card)
 have rk:=Zd.Tb ((Xb n).ne ne) ha hb
 refine⟨B,A,sub,sp,eq,Dd,Cp hp hq,?_,?_,Po dis Dj,?_⟩
 ·let E:=P.CN⊔(Q.CN⊔I)
  have er:E≤ R:=sup_le pr (sup_le qr ir)
  have dec:We L=E⊔J:=by rw[CY,split];unfold E;ac_rfl
  have list:Ru (P::Q::S) B=P::Q::Ru S B:=by
   simp[Ru,hp,hq]
  rw[list]
  intro z hz
  obtain⟨x,hx,y,hy,add⟩:=CH.mp (show z∈E⊔J from dec▸rle hz)
  have e:=WT dis (er hx) (jt hy) hz (Gf _) (add.trans (add_zero z).symm)
  exact e.1▸hx
 ·intro v hv
  obtain⟨F,fs,_,fe⟩:=Dd.1
  obtain⟨U,u,m⟩:=Bj.mp (show v∈Zc.CS F by rwa [fe])
  obtain⟨X,x,t⟩:=Sx.mp (sub (fs u))
  obtain⟨C,c,w⟩:=find X x
  have same:B=C:=by
   by_contra ne
   have Dl:=Zc.Tz sp Dd c ne
   have ub:U⊆B:=fe▸Zc.Tm u
   have high:=AB (BO ub ((Sy t).trans w))
   have:=sz U (fs u)
   omega
  exact⟨X,Rv.mpr ⟨x,same.symm▸w⟩,Sy t m⟩
 change B.card=Ak ℚ I+5
 unfold R at fin
 rw[dim,d0,rk] at fin
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
lemma Pq (CY:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (S:CM (Fin n)) (ne:S.Nonempty) (supp: ∀a b,G.Adj a b→ a∈S∧b∈S) :
  G.edgeSet.ncard+1≤2*S.card:=by
 let O:={v:Fin n // v∉S}
 let X:=ℚ×(O→ ℚ×ℚ)
 let L:X →ₗ[ℚ] (Fin n→ ℚ×ℚ):=jg (fun v↦if h:v∈S then
   ((-Ad v)•(LinearMap.fst ℚ _ _:X →ₗ[ℚ] ℚ)).prod (LinearMap.fst ℚ _ _) else
   (jf (⟨v,h⟩:O)).comp (LinearMap.snd ℚ _ _))
 have Df (p:X) (v:Fin n) (h:v∈S):L p v=(-Ad v*p.1,p.1):=by
  simp only[L,LinearMap.pi_apply,dif_pos h]
  rfl
 have Dj (p:X) (v:O):L p v.val=p.2 v:=by
  simp[L,v.property]
  rfl
 have hz (p:X):(Rx n).symm (L p)∈VI (-1) G:=(VJ _ _).mpr (by
  intro a b he
  obtain⟨ha,hb⟩:=supp a b he
  change Ac.Zo (Ad b) (L p a)= -1*Ac.Zo (Ad a) (L p b)
  rw[Df p a ha,Df p b hb]
  simp only[Ac.Zo]
  ring)
 let F:=((Rx n).symm.toLinearMap.comp L).codRestrict (VI (-1) G) hz
 have inj:Et F:=by
  intro p q h
  have eq (v:Fin n):L p v=L q v:=by
   have e:=congrArg (fun w:VI (-1) G↦Rx n w.val v) h
   change Rx n ((Rx n).symm (L p)) v=Rx n ((Rx n).symm (L q)) v at e
   simpa only[LinearEquiv.apply_symm_apply] using e
  obtain⟨a,ha⟩:=ne
  have u:=eq a
  rw[Df p a ha,Df q a ha] at u
  exact jj (congrArg jo u) (funext fun v↦(Dj p v).symm.trans ((eq v).trans (Dj q v)))
 have Dg:=Fu inj
 change Ak ℚ (ℚ×({v:Fin n // ¬v∈S}→ ℚ×ℚ))≤_ at Dg
 rw[Fe,Fd] at Dg
 simp only[Fe,Ff,BW,AO,
  FP,FN,FO,nsmul_eq_mul,Gl] at Dg
 omega
lemma Pr (CY:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (R T:CM (Fin n)) (ne:R.Nonempty) :
  (edges G R T).card+1≤2*(R∪T).card:=by
 rw[←Rk]
 apply Pq (Rr (graph_le G R T) CY) _ (ne.mono BP)
 intro x y e
 rcases e with h|h
 ·exact⟨BA _ h.1,BB _ h.2.1⟩
 ·exact⟨BB _ h.2.1,BA _ h.1⟩
lemma Ps (CY:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (R:CM (Fin n)) (ne:R.Nonempty):(internal G R).card+1≤2*R.card:=by
 have h:=Pr CY R R ne
 rw[Co] at h
 have sub:internal G R⊆edges G R R:=by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
   intro m
   obtain⟨a,b,c⟩:=Ri.mp m
   exact Bm.mpr ⟨(x,y),Rh.mpr ⟨b,c,a⟩,rfl⟩
 exact le_trans (Gj (AB sub) _) h
lemma Pt {S:List (Za n)}
  (ind:Af S) (P:Za n) (sep: ∀i j,P.Zi i≠P.Zj j)
  (dp:Disjoint P.CN (We S)) (dq:Disjoint P.CO.CN (We S)) :
  (∑ v,Ak ℚ (Wf (P::P.CO::S) v))=4*(P::P.CO::S).length:=by
 have each (X:Za n) (v:Fin n) :
   Ak ℚ (X.Dn v)=if v∈Zb X.Zj then 1 else 0:=by
  by_cases h:v∈Zb X.Zj
  ·obtain⟨i,_,rfl⟩:=Bm.mp h
   rw[if_pos h,X.Wb,qb,finrank_span_singleton (XV _ _)]
  ·rw[if_neg h,X.WN v,finrank_bot]
   exact fun⟨i,e⟩↦h (Bm.mpr ⟨i,BC _,e⟩)
 have d (v:Fin n):Disjoint (P.Dn v) (Wf (P.CO::S) v):=by
  by_cases h: ∃i,P.Zj i=v
  ·obtain⟨i,rfl⟩:=h
   have off:=P.CO.WN (P.Zj i) (fun⟨j,e⟩↦sep j i e)
   rw[Wf,off,bot_sup_eq]
   exact dp.mono (P.Wc _) (Wg _ _)
  ·rw[P.WN v h];exact disjoint_bot_left
 have r (v:Fin n):Ak ℚ (Wf (P::P.CO::S) v) =
   Ak ℚ (P.Dn v)+Ak ℚ (Wf (P.CO::S) v):=Pn (d v)
 have old:=(show Af (P.CO::S) from .cons dq ind).RC
 simp only[r,BS,old,each,←Cc,AV,
  Cr,BW,nsmul_eq_mul,Nat.mul_one,SA,EC]
 omega
end
end LI
namespace LI
section
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
lemma Pu (tr:Aa.CQ (Ad (n:=n)))
  {P:Za n} {S:List (Za n)} {B:CM (Fin n)}
  (h:Pl P P.CO S B)
  (CY: ∀X∈P::P.CO::S,X.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We (P::P.CO::S)).dualCoannihilator ∧
   z.val.2∈(We (P::P.CO::S)).dualCoannihilator)
  {E:CM (Fin n)} (sat: ∀v:Fin n,v∉E→ ∀r:Row n,r∈Wh {u|G.Adj u v}→ Ui G r →
   r∈Wf (P::P.CO::S) v) :
  ∀ ⦃v w⦄,v∉E→ v∈SL G B→ w∈SL G B→ G.Adj v w→ w∈B:=by
 let T:=SL G B
 let L:=P::P.CO::S
 obtain⟨A,sub,sp,eq,Dd,whole,span,_⟩:=h
 obtain⟨l,r⟩:=Cq.mp whole
 have Ep:Zb P.Zj⊆B∩T :=
  BO r (SN P (CY _ EI) l)
 have zero:P.Zj 0∈B∩T:=Ep (Bn _ (BC _))
 have one:P.Zj 1∈B∩T:=Ep (Bn _ (BC _))
 have diff:=P.Zj.injective.ne (by decide:(0:Fin 4)≠1)
 have base:Zd.CN Ad B≤ We L:=span.trans (RB _ _).1
 have kill {x:Row n} (hx:x∈Zd.CN Ad (B∪T)):Ui G x:=by
  intro z
  let w:VE G:=⟨(z.val,-z.val),Ul z⟩
  have a:=(SO _ _).mp base (aff z).1
  have b:=(SO _ _).mp base (aff z).2
  have both:=SP w a b
  have c: -z.val.1∈Zd.DQ Ad T:=both.1
  have d: -z.val.2∈Zd.DQ Ad T:=both.2
  rw[Zd.Ta (Xb n) diff zero one] at hx
  obtain⟨p,hp,q,hq,rfl⟩:=CH.mp hx
  have ann {u:Row n} {D:CM (Fin n)} {f:CU n} (hu:u∈Zd.CN Ad D)
    (hf:f∈Zd.DQ Ad D):u f=0:=(CC _).mp hu f hf
  have e:=ann hq c
  have g:=ann hq d
  rw[map_neg,neg_eq_zero] at e g
  simp only[LinearMap.add_apply,ann hp a,ann hp b,e,g,add_zero,and_self]
 intro v w good vT wT vw
 change w∈T at wT
 have claim:w∈B:=by
  obtain⟨a,ha,b,hb,ne,av,bv⟩:=SM.mp vT
  let x:=Zd.Tc Ad a b w
  have CS:x∈Wh {u|G.Adj u v}:=by
   intro f hf
   simp[x,Zd.Tc,hf a av,hf b bv,hf w vw.symm]
  have incl:({a,b,w}:CM (Fin n))⊆B∪T:=by simp[Ba,ha,hb,wT]
  have m:x∈Zd.CN Ad (B∪T):=Zd.UX _ incl (Zd.Td _ _ _ _)
  have loc:=Wg L v (sat v good x CS (kill m))
  exact Aa.So (Xb n) tr
   (fun U u↦Sv L U (sub u)) sp Dd ha hb ne (by rw[eq];exact loc)
 exact claim
lemma Pv (tr:Aa.CQ (Ad (n:=n)))
  {P:Za n} {S:List (Za n)} {B:CM (Fin n)}
  (h:Pl P P.CO S B)
  (CY: ∀X∈P::P.CO::S,X.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We (P::P.CO::S)).dualCoannihilator ∧
   z.val.2∈(We (P::P.CO::S)).dualCoannihilator)
  (sat: ∀v:Fin n,∀r:Row n,r∈Wh {u|G.Adj u v}→ Ui G r →
   r∈Wf (P::P.CO::S) v) :
  SL G B=B:=by
 let T:=SL G B
 let L:=P::P.CO::S
 have near:=Pu tr h CY aff (E:= ∅) (fun v _↦sat v)
 obtain⟨A,sub,sp,eq,Dd,whole,span,_⟩:=h
 obtain⟨l,r⟩:=Cq.mp whole
 have Ep:Zb P.Zj⊆B∩T :=
  BO r (SN P (CY _ EI) l)
 have zero:P.Zj 0∈B∩T:=Ep (Bn _ (BC _))
 have one:P.Zj 1∈B∩T:=Ep (Bn _ (BC _))
 have diff:=P.Zj.injective.ne (by decide:(0:Fin 4)≠1)
 have neighbor {v w} (_vB:v∈B) (vT:v∈T) (wT:w∈T) (vw:G.Adj v w):w∈B :=
  near (BF _) vT wT vw
 have spread (X:Za n) (x:X∈Ru L B) (i:Fin 4) (hi:X.Zi i∈T) :
   ∀j,X.Zi j∈T:=by
  obtain⟨p,m⟩:=Rv.mp x
  have all:=SN X (CY X p) m
  have good (k:Fin 4) (ik:i≠k):X.Zj k∈B :=
   neighbor (m (Bn _ (BC _))) hi
    (all (Bn _ (BC _))) (CY _ p i k ik)
  intro j
  have two: ∀i j:Fin 4,∃a b:Fin 4,a≠b∧i≠a∧i≠b∧j≠a∧j≠b:=by decide
  obtain⟨a,b,ne,ia,ib,ja,jb⟩:=two i j
  exact SM.mpr ⟨_,good a ia,_,good b ib,X.Zj.injective.ne ne,
   (CY _ p j a ja).symm,(CY _ p j b jb).symm⟩
 let f:CU n:=fun v↦if v∈T then 0 else 1
 have fit:f∈(We (Ru L B)).dualCoannihilator:=by
  apply VT
  intro X x
  by_cases h: ∃i,X.Zi i∈T
  ·obtain⟨i,m⟩:=h
   exact⟨0,0,fun j↦by simp[f,spread X x i m j]⟩
  ·push Not at h
   exact⟨1,0,fun j↦by simp[f,h j]⟩
 obtain⟨a,b,hf⟩:=Zd.UW.mp ((SO _ _).mp span fit)
 obtain⟨zB,zT⟩:=Br.mp zero
 obtain⟨oB,oT⟩:=Br.mp one
 have hz:=hf _ zB
 have ho:=hf _ oB
 simp only[f,if_pos zT,if_pos oT] at hz ho
 have bz:b=0:=by
  apply (mul_eq_zero.mp (show (Ad (P.Zj 0)-Ad (P.Zj 1))*b=0 by linear_combination ho-hz)).resolve_left
  exact sub_ne_zero.mpr ((Xb n).ne diff)
 have az:a=0:=by simpa[bz] using hz.symm
 have inc:B⊆T:=by
  intro v hv
  by_contra no
  simpa[f,no,az,bz] using hf v hv
 apply Finset.Subset.antisymm _ inc
 intro w wT
 obtain⟨v,hv,_,_,_,e,_⟩:=SM.mp wT
 exact neighbor hv (inc hv) wT e
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
 {B R E:CM (Fin n)} {P:Za n} {S:List (Za n)}
lemma Pw (S:List (Za n)) (sub:R⊆B) (DX:E.card≤2)
  (split: ∀X∈Ru S B,¬Zb X.Zi⊆R→ Zb X.Zi∩R⊆E) :
  Ak ℚ (We (Ru S B))+R.card ≤
   Ak ℚ (We (Ru S R))+B.card:=by
 let V:=B \ R∪E
 let I:=We (Ru S R)
 let C:=We (Ru S B)
 have big:R.card≤ B.card:=AB sub
 have Dl:V.card≤ B.card-R.card+2:=by
  have h:=AM (B \ R) E
  rw[AJ sub] at h
  exact h.trans (Nat.add_le_add_left DX _)
 have goes (X:Za n) (m:X∈Ru S B) (out: ¬Zb X.Zi⊆R) :
   Zb X.Zi⊆V:=by
  intro a ha
  by_cases r:a∈R
  ·exact BB _ (split X m out (Br.mpr ⟨ha,r⟩))
  ·exact BA _ (Bw.mpr ⟨(Rv.mp m).2 ha,r⟩)
 have old (X:Za n) (m:X∈Ru S B) (h:Zb X.Zi⊆R) :
   X.CN≤ I:=WR (Rv.mpr ⟨(Rv.mp m).1,h⟩)
 change Ak ℚ C+_≤ Ak ℚ I+_
 by_cases hv:1< V.card
 ·obtain⟨a,ha,b,hb,ne⟩:=BI.mp hv
  have le:C≤ I⊔Zd.CN Ad V:=by
   apply Qu
   intro X m
   by_cases h:Zb X.Zi⊆R
   ·exact (old X m h).trans le_sup_left
   rw[Za.CN,Sq]
   exact (Zd.UX Ad (goes X m h)).trans le_sup_right
  have hi:=Cz le
  have inc:=WH I (Zd.CN Ad V)
  rw[Zd.Tb ((Xb n).ne ne) ha hb] at inc
  rw[WG] at hi
  omega
 have le:C≤ I:=by
  apply Qu
  intro X m
  apply old X m
  by_contra out
  have low:=AB (goes X m out)
  rw[SA] at low
  omega
 have:=Cz le
 omega
lemma Px {D I F:qn n} (sub:I≤ D) :
  Ah D F≤ Ah I F:=by
 have le:=Cz (show I⊓F≤ D⊓F from inf_le_inf_right _ sub)
 have a:=CA D F
 have b:=CA I F
 rw[WG] at a b
 omega
set_option maxHeartbeats 900000 in
lemma Py (tr:Aa.CQ (Ad (n:=n)))
  (h:Pl P P.CO S B) (Dk: ∀X∈P::P.CO::S,X.CO∈P::P.CO::S)
  (CY: ∀X∈P::P.CO::S,X.Ag G)
  (near: ∀ ⦃v w⦄,v∉E→ v∈SL G B→ w∈SL G B→ G.Adj v w→ w∈B)
  (X:Za n) (x:X∈P::P.CO::S) (tail:Zb X.Zi⊆B)
  {v} (m:v∈Zb X.Zi) (vt:v∈SL G B) (ev:v∉E) :
  Zb X.Zi∪Zb X.Zj⊆B∩SL G B:=by
 obtain⟨A,sub,sp,eq,Dd,_⟩:=h
 obtain⟨i,_,rfl⟩:=Bm.mp m
 have hd:=SN X (CY X x) tail
 have good (j:Fin 4) (ne:i≠j):X.Zj j∈B :=
  near ev vt (hd (Bn _ (BC j))) (CY X x i j ne)
 obtain⟨a,b,_,ab,_,_,ai,bi,_⟩:=Vc i
 have head:Zb X.Zj⊆B:=by
  intro w hw
  apply Aa.So (Xb n) tr
   (fun U u↦Sv _ U (sub u)) sp Dd (good a ai.symm) (good b bi.symm) (X.Zj.injective.ne ab)
  rw[eq]
  have le:Zd.CN Ad (Zb X.Zj)≤ We (P::P.CO::S):=by
   rw[←Sq]
   change X.CO.CN≤_
   exact WR (Dk X x)
  have inc:{X.Zj a,X.Zj b,w}⊆Zb X.Zj:=by
   simp only[Ba,BL];exact⟨Bn _ (BC _),Bn _ (BC _),hw⟩
  exact le (Zd.UX Ad inc (Zd.Td _ _ _ _))
 exact Cp (BO tail (SN X.CO (CY _ (Dk X x)) head))
  (BO head hd)
lemma Pz (h:Pl P P.CO S B)
  (drop:Ah (We S) (P.CN⊔P.CO.CN)=3)
  (sub:R⊆B) (DX:E.card≤2)
  (cube:Zb P.Zi∪Zb P.Zj⊆R)
  (split: ∀X∈Ru S B,¬Zb X.Zi⊆R→ Zb X.Zi∩R⊆E) :
  let L:=P::P.CO::S
  R.card=Ak ℚ (We (Ru S R))+5 ∧
   Zk (Ru L R)=R∧We (Ru L R)=Zd.CN Ad R ∧
   Ah (We (Ru S R)) (P.CN⊔P.CO.CN)=3:=by
 intro L
 obtain⟨_,_,_,_,_,_,_,_,_,Di⟩:=h
 let U:=Ru L R
 let V:=Zk U
 let I:=We (Ru S R)
 let F:=P.CN⊔P.CO.CN
 have pre:R.card≤ Ak ℚ I+5:=by
  have Dg:=Pw S sub DX split
  unfold I
  omega
 have low:3≤ Ah I F:=drop.ge.trans (Px (F:=F) (show I≤ We S from (RB _ _).1))
 obtain⟨l,r⟩:=Cq.mp cube
 have eq:U=P::P.CO::Ru S R:=by
  simp[U,L,Ru,l,show Zb P.CO.Zi⊆R from r]
 have val:We U=I⊔F:=by
  rw[eq]
  change P.CN⊔(P.CO.CN⊔I)=I⊔(P.CN⊔P.CO.CN)
  ac_rfl
 have vr:V⊆R:=by
  intro a x
  obtain⟨X,m,w⟩:=Dx.mp x
  exact (Rv.mp m).2 w
 have Df:We U≤ Zd.CN Ad V:=by
  apply Qu
  intro X m
  rw[Za.CN,Sq]
  exact Zd.UX _ (fun _ x↦Dx.mpr ⟨X,m,x⟩)
 have p (i:Fin 4):P.Zi i∈V :=
  Dx.mpr ⟨P,by rw[eq];exact EI,Bn _ (BC i)⟩
 have hi:=Cz Df
 have dim:=Zd.Tb ((Xb n).ne (P.Zi.injective.ne (by decide:(0:Fin 4)≠1))) (p 0) (p 1)
 rw[val,WG,dim] at hi
 have Ee:=AB vr
 have same:=AS vr (by omega)
 refine⟨by change R.card=Ak ℚ I+5;omega,same,?_,by change Ah I F=3;omega⟩
 change We U=Zd.CN Ad R
 rw[←same]
 exact Cw Df (by rw[val,WG,dim];omega)
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
 {B R E:CM (Fin n)} {P:Za n} {S:List (Za n)}
lemma PA {Zg:ℕ} {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (t:Fin (Zg+1))
  (Zj: ∀X∈Ru (Vi W t) R,Zb X.Zj⊆R) :
  ∃k,(Ru (Vi W t) R).length=2*k:=by
 induction t using Fin.induction with
 | zero => exact⟨0,rfl⟩
 | succ i ih =>
  let X:=(W i).CP
  let L:=Vi W i.castSucc
  have eq:Vi W i.succ=X::X.CO::L:=by simp[X,L,Vi]
  rw[eq] at Zj ⊢
  obtain⟨k,hk⟩:=ih (fun Y y↦Zj Y (Rv.mpr
   ⟨EH _ (EH _ (Rv.mp y).1),(Rv.mp y).2⟩))
  change (Ru L R).length=2*k at hk
  by_cases x:Zb X.Zi⊆R
  ·have y:Zb X.CO.Zi⊆R:=Zj X (Rv.mpr ⟨EI,x⟩)
   refine⟨k+1,?_⟩
   simp[Ru,x,y] at hk ⊢
   omega
  ·have y: ¬Zb X.CO.Zi⊆R:=fun h ↦
    x (Zj X.CO (Rv.mpr ⟨EH _ EI,h⟩))
   refine⟨k,?_⟩
   simpa[Ru,x,y] using hk
lemma PB {L:List (Za n)}
  (Ag: ∀X∈L,X.Ag G) (Dk: ∀X∈L,X.CO∈L)
  (Zj: ∀X∈Ru L R,Zb X.Zj⊆R)
  (left:Zk (Ru L R)=R)
  (Di:R.card=2*(Ru L R).length+1)
  (rk:(∑ v,Ak ℚ (Wf (Ru L R) v))=4*(Ru L R).length)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n) :
  (∀v∈R,RG G L R v=0) ∧
  Qc L R=qf G R R∧(qf G R R).edgeSet.ncard+1=2*R.card:=by
 have Eh (v) (hv:v∈R): ∃X∈Ru L R,v∈Zb X.Zj:=by
  obtain⟨X,x,e⟩:=Dx.mp (show v∈Zk (Ru L R) by rwa [left])
  exact⟨X.CO,Rv.mpr ⟨Dk _ (Rv.mp x).1,Zj X x⟩,e⟩
 have ports:R⊆SL G R:=by
  intro v hv
  obtain⟨X,x,e⟩:=Eh v hv
  exact SN X (Ag _ (Rv.mp x).1) (Rv.mp x).2 e
 have ne:=AF.mp (show 0< R.card by omega)
 have cnt:=Qj Ag Zj ports rk
 have cross:=Pr qa R R ne
 have inner:=Ps qa R ne
 rw[Be] at cnt
 rw[Co] at cross
 have zero: ∀v∈R,RG G L R v=0:=Ca.mp (by omega)
 have En {x y} (d:Ai (Ru L R) x y):(qf G R R).Adj x y:=by
  obtain⟨X,m,i,j,ne,rfl,rfl⟩:=d
  exact Or.inl ⟨(Rv.mp m).2 (Bn _ (BC _)),
   Zj X m (Bn _ (BC _)),Ag _ (Rv.mp m).1 i j ne⟩
 refine⟨zero,le_antisymm (fun _ _ e↦e.2.elim En (fun d↦(En d).symm)) ?_,by rw[Rk];omega⟩
 intro x y e
 exact⟨e.ne,e.imp (fun d↦Qm Ag zero Eh d.1 d.2.1 d.2.2)
  (fun d↦Qm Ag zero Eh d.1 d.2.1 d.2.2)⟩
def PC (G:CL (Fin n)) (P:Za n) (S:List (Za n))
  (R:CM (Fin n)):Prop :=
 let L:=P::P.CO::S
 Zb P.Zi∪Zb P.Zj⊆R ∧
  (∀X∈Ru L R,Zb X.Zj⊆R) ∧
  Zk (Ru L R)=R∧We (Ru L R)=Zd.CN Ad R ∧
  Ah (We (Ru S R)) (P.CN⊔P.CO.CN)=3 ∧
  (∃k,(Ru L R).length=2*k∧R.card=4*k+1) ∧
  (∀v∈R,RG G L R v=0) ∧
  Qc L R=qf G R R∧(qf G R R).edgeSet.ncard+1=2*R.card
set_option maxHeartbeats 1300000 in
lemma PD (tr:Aa.CQ (Ad (n:=n)))
  (h:Pl P P.CO S B) (Dk: ∀X∈P::P.CO::S,X.CO∈P::P.CO::S)
  (CY: ∀X∈P::P.CO::S,X.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We (P::P.CO::S)).dualCoannihilator ∧
   z.val.2∈(We (P::P.CO::S)).dualCoannihilator)
  (sat: ∀v:Fin n,v∉E→ ∀r:Row n,r∈Wh {u|G.Adj u v}→ Ui G r →
   r∈Wf (P::P.CO::S) v) (DX:E.card≤2)
  (ind:Af S) (sep: ∀i j,P.Zi i≠P.Zj j)
  (dp:Disjoint P.CN (We S)) (dq:Disjoint P.CO.CN (We S))
  (drop:Ah (We S) (P.CN⊔P.CO.CN)=3)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (even: ∀U,(∀X∈Ru (P::P.CO::S) U,Zb X.Zj⊆U) →
   ∃k,(Ru (P::P.CO::S) U).length=2*k) :
  PC G P S (B∩SL G B):=by
 let L:=P::P.CO::S
 let R:=B∩SL G B
 have near:=Pu tr h CY aff sat
 have hit:=Py tr h Dk CY near
 have sub:R⊆B:=Bg
 have split (X) (x:X∈Ru S B) (out: ¬Zb X.Zi⊆R) :
   Zb X.Zi∩R⊆E:=by
  intro v hv
  obtain⟨m,t⟩:=Br.mp hv
  by_contra no
  exact out (Cq.mp (hit X (by simp[(Rv.mp x).1])
   (Rv.mp x).2 m (Br.mp t).2 no)).1
 have Zj (X) (x:X∈Ru L R):Zb X.Zj⊆R:=by
  obtain⟨m,t⟩:=Rv.mp x
  have big: ¬Zb X.Zi⊆E:=by
   intro Dl
   have:=AB Dl
   rw[SA] at this
   omega
  obtain⟨v,hv,ev⟩:=Finset.not_subset.mp big
  exact (Cq.mp (hit X m (t.trans sub) hv (Br.mp (t hv)).2 ev)).2
 have cube:Zb P.Zi∪Zb P.Zj⊆R:=by
  obtain⟨_,_,_,_,_,u,_⟩:=h
  obtain⟨l,r⟩:=Cq.mp u
  exact BO u (Cp (SN P.CO
   (CY _ (EH _ EI)) r) (SN P (CY _ EI) l))
 obtain⟨Di,left,span,inc⟩:=Pz h drop sub DX cube split
 obtain⟨l,r⟩:=Cq.mp cube
 have eq:Ru L R=P::P.CO::Ru S R:=by
  simp[Ru,L,l,show Zb P.CO.Zi⊆R from r]
 have ii:Af (Ru S R):=ind.filter _
 have le:We (Ru S R)≤ We S:=(RB _ _).1
 have rk:(∑ v,Ak ℚ (Wf (Ru L R) v))=4*(Ru L R).length:=by
  rw[eq]
  exact Pt ii P sep (dp.mono_right le) (dq.mono_right le)
 have Ee:R.card=2*(Ru L R).length+1:=by
  rw[ii.qg] at Di
  rw[eq,EC,EC]
  omega
 obtain⟨k,hk⟩:=even R Zj
 change (Ru L R).length=2*k at hk
 exact⟨cube,Zj,left,span,inc,⟨k,hk,by change R.card=4*k+1;omega⟩,PB CY Dk Zj left Ee rk qa⟩
end
end LI
namespace LI
section
open Aa Zf
variable {n:ℕ} [Ze n] {G:CL (Fin n)} {L:List (Za n)}
 {Y Z:CM (Fin n)} {P:Za n}
def StarSat (G:CL (Fin n)) (L:List (Za n)) :=
 ∀(v:Fin n) (r:Row n),r∈Wh {u|G.Adj u v}→ Ui G r →
  r∈Wf L v
lemma StarSat.free (sat:StarSat G L) (ind:Af L) :
  Dt.ZA G:=by
 intro u v a b c uv au av bu bv cu cv
 by_contra no
 push Not at no
 have r:=Um uv au.symm bu.symm cu.symm av.symm bv.symm cv.symm
 exact WZ no.1 no.2.1 no.2.2 (Cu.mp (WU ind uv) _
  (sat u _ (Vl au.symm bu.symm cu.symm) r) (sat v _ (Vl av.symm bv.symm cv.symm) r))
lemma PE (gen:Vt (Ad (n:=n))) (CY: ∀X∈L,X.Ag G)
  (sep: ∀X∈L,∀i j,X.Zi i≠X.Zj j) (z:VI (-1) G) :
  z.val.1∈(We L).dualCoannihilator∧z.val.2∈(We L).dualCoannihilator:=by
 let w:VE G:=⟨(z.val,-z.val),Ul z⟩
 have fit (X) (m:X∈L):=VR gen X (sep X m) (CY X m) w
 exact⟨VT L _ (fun X x↦(fit X x).1),VT L _ (fun X x↦(fit X x).2)⟩
lemma PF (sat:StarSat G L)
  (aff: ∀z:VI (-1) G,z.val.1∈(We L).dualCoannihilator ∧
   z.val.2∈(We L).dualCoannihilator)
  (base:Zd.CN Ad Y≤ We L)
  (Ei: ∀ ⦃a b w⦄,a∈Z→ b∈Z→ a≠b→ Zd.Tc Ad a b w∈We L→ w∈Z)
  {v w:Fin n} (mark:v∈SL G (SL G Y∩Z))
  (port:w∈SL G Y) (vw:G.Adj v w):w∈Z:=by
 obtain⟨a,ha,b,hb,ne,av,bv⟩:=SM.mp mark
 obtain⟨at',az⟩:=Br.mp ha
 obtain⟨bt,bz⟩:=Br.mp hb
 apply Ei az bz ne
 apply Wg L v
 apply sat v
 ·intro f hf
  simp[Zd.Tc,hf a av,hf b bv,hf w vw.symm]
 intro z
 let raw:VE G:=⟨(z.val,-z.val),Ul z⟩
 have ab:=(SO _ _).mp base
 have both:=SP raw (ab (aff z).1) (ab (aff z).2)
 have inc:{a,b,w}⊆SL G Y:=by simp[Ba,at',bt,port]
 have h:=Zd.UX Ad inc (Zd.Td _ _ _ _)
 have vanish (f:CU n) (hf: -f∈Zd.DQ Ad (SL G Y)) :
   Zd.Tc Ad a b w f=0:=by
  have e:=(CC _).mp h _ hf
  rwa [map_neg,neg_eq_zero] at e
 exact⟨vanish _ both.1,vanish _ both.2⟩
set_option maxHeartbeats 850000 in
lemma PG (sat:StarSat G L)
  (aff: ∀z:VI (-1) G,z.val.1∈(We L).dualCoannihilator ∧
   z.val.2∈(We L).dualCoannihilator)
  (CY: ∀X∈L,X.Ag G) (Dk: ∀X∈L,X.CO∈L)
  (base:Zd.CN Ad Y≤ We (Ru L Y))
  (Ei: ∀ ⦃a b w⦄,a∈Z→ b∈Z→ a≠b→ Zd.Tc Ad a b w∈We L→ w∈Z)
  (m:P∈L) (l:Zb P.Zi⊆Y) (r:Zb P.Zj⊆Z) :
  SL G Y⊆Z∧Y⊆SL G Z:=by
 let T:=SL G Y
 let M:=SL G (T∩Z)
 have near {v w:Fin n}:=PF (v:=v) (w:=w) sat aff (base.trans (RB _ _).1) Ei
 have root:Zb P.Zi⊆M:=SN P.CO (CY _ (Dk _ m))
  (BO (SN P (CY _ m) l) r)
 have spread (X) (x:X∈Ru L Y) (i:Fin 4) (h:X.Zi i∈M) (j:Fin 4):X.Zi j∈M:=by
  obtain⟨p,t⟩:=Rv.mp x
  have good (k:Fin 4) (ne:i≠k):X.Zj k∈T∩Z:=by
   have port:=SN X (CY X p) t (Bn _ (BC k))
   exact Br.mpr ⟨port,near h port (CY X p i k ne)⟩
  have two: ∀i j:Fin 4,∃a b:Fin 4,a≠b∧i≠a∧i≠b∧j≠a∧j≠b:=by decide
  obtain⟨a,b,ne,ia,ib,ja,jb⟩:=two i j
  exact SM.mpr ⟨_,good a ia,_,good b ib,X.Zj.injective.ne ne,
   (CY X p j a ja).symm,(CY X p j b jb).symm⟩
 let f:CU n:=fun v↦if v∈M then 0 else 1
 have fit:f∈(We (Ru L Y)).dualCoannihilator:=by
  apply VT
  intro X x
  by_cases h: ∃i,X.Zi i∈M
  ·obtain⟨i,m⟩:=h
   exact⟨0,0,fun j↦by simp[f,spread X x i m j]⟩
  ·push Not at h
   exact⟨1,0,fun j↦by simp[f,h j]⟩
 obtain⟨a,b,hf⟩:=Zd.UW.mp ((SO _ _).mp base fit)
 have zero (i:Fin 4):0=a+Ad (P.Zi i)*b:=by
  have p:P.Zi i∈Zb P.Zi:=Bn _ (BC i)
  simpa only[f,if_pos (root p)] using hf _ (l p)
 have bz:b=0:=by
  apply (mul_eq_zero.mp (show (Ad (P.Zi 0)-Ad (P.Zi 1))*b=0 by
   linear_combination zero 1-zero 0)).resolve_left
  exact sub_ne_zero.mpr ((Xb n).ne (P.Zi.injective.ne (by decide)))
 have az:a=0:=by simpa[bz] using (zero 0).symm
 have all:Y⊆M:=by
  intro v hv
  by_contra no
  simpa[f,no,az,bz] using hf v hv
 constructor
 ·intro w hw
  obtain⟨v,hv,_,_,_,e,_⟩:=SM.mp hw
  exact near (all hv) hw e
 ·intro v hv
  obtain⟨x,hx,y,hy,ne,a,b⟩:=SM.mp (all hv)
  exact SM.mpr ⟨x,(Br.mp hx).2,y,(Br.mp hy).2,ne,a,b⟩
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G H:CL (Fin n)}
 {R B:CM (Fin n)} {S:List (Za n)}
lemma PH (le:G≤ H) {v:Fin n} {r:Row n}
  (supp:r∈Wh {u | (qf G R R).Adj u v}) (kill:Ui (qf G R R) r) :
  r∈Zd.CN Ad (Rl H R v):=by
 apply (CC _).mpr
 intro f hf
 obtain⟨a,b,h⟩:=Zd.UW.mp hf
 have zero:=kill ⟨_,Uu _⟩
 let g:CU n:=a•(fun _↦(1:ℚ))+(-b)•(fun v↦ -Ad v)
 have aux:r (f-g)=0:=supp (f-g) (by
  intro u e
  have hR:u∈R:=e.elim (fun m↦m.1) (fun m↦m.2.1)
  have hu:=h u (Rm.mpr ⟨hR,le (graph_le G R R e)⟩)
  simp[g,hu,mul_comm])
 change r (fun v↦ -Ad v)=0∧r (fun _↦1)=0 at zero
 simpa[g,map_sub,map_add,map_smul,zero.1,zero.2] using aux
lemma PI (gen:Vt (Ad (n:=n))) (W:Ae G H)
  (CY: ∀X∈W.CP::W.CP.CO::S,X.Ag H)
  (old: ∀X∈S,X.Ag G) (sep: ∀X∈S,∀i j,X.Zi i≠X.Zj j)
  (Eb:Ak ℚ (VI (-1) H)< Ak ℚ (VI (-1) G))
  (h:PC H W.CP S R):StarSat (qf G R R) (Ru S R):=by
 intro v r supp kill
 obtain⟨u,Zj,left,_,_,_,zero,_⟩:=h
 let L:=W.CP::W.CP.CO::S
 have f (X) (x:X∈Ru S R):=old X (Rv.mp x).1
 apply Us W _ f (PE gen f (fun X x↦sep _ (Rv.mp x).1))
  v r (Wi (fun _ e↦graph_le G R R e) supp) (Uk (graph_le G R R) kill)
 ·by_cases vr:v∈R
  case neg =>
   have z:r=0:=by
    apply LinearMap.ext
    intro g
    exact supp g (fun _ e↦(vr (e.elim (fun d↦d.2.1) (fun d↦d.1))).elim)
   rw[z]
   exact Gf _
  obtain⟨X,x,m⟩:=Dx.mp (show v∈Zk (Ru L R) by rwa [left])
  have ports:=SN X.CO (fun i j a↦(CY X (Rv.mp x).1 j i a.symm).symm)
   (Zj X x) m
  obtain⟨l,t⟩:=Cq.mp u
  have eq:Ru L R=W.CP::W.CP.CO::Ru S R:=by
   simp[Ru,L,l,show Zb W.CP.CO.Zi⊆R from t]
  rw[←eq,RI CY ports (zero v vr)]
  exact PH W.DH supp kill
 ·exact fun e↦(Eb.ne e).elim
end
end LI
namespace LI
section
open Aa Zf
variable {n Zg:ℕ} [Ze n] {G:CL (Fin n)}
 {L U:List (Za n)} {Y Z:CM (Fin n)} {D:CM (CM (Fin n))} {P:Za n}
def BasisFor (L:List (Za n)) (D:CM (CM (Fin n))):Prop :=
 D⊆Su L∧Zc.CT D∧TK Ad D=We L
lemma PJ (L:List (Za n)): ∃D,BasisFor L D:=by
 obtain⟨D,s,b,e⟩:=Sg (Xb n) _ (Sv L)
 exact⟨D,s,b,e.trans (Sw L).symm⟩
lemma PK (a:BasisFor L D): ∀d∈D,d.card=3 :=
 fun d m↦Sv L d (a.1 m)
lemma PL (tr:CQ (Ad (n:=n))) (a:BasisFor L D)
  (m:P∈L): ∃Y,Zc.CR D Y∧Zb P.Zi⊆Y:=by
 apply Sj tr (PK a) a.2.1 (by rw[SA];decide)
 rw[a.2.2,←Sq]
 exact WR m
lemma PM (tr:CQ (Ad (n:=n))) (a:BasisFor L D)
  (b:Zc.CR D Y) {d:CM (Fin n)} (m:d∈D) (h:d⊆Y) :
  ∃Q∈L,Zb Q.Zi⊆Y∧d∈Sr Q.Zi:=by
 obtain⟨Q,q,t⟩:=Sx.mp (a.1 m)
 obtain⟨Z,z,u⟩:=PL tr a q
 have e:Y=Z:=by
  by_contra no
  have:=Zc.Tz a.2.1 b z no
  have:=AB (BO h ((Sy t).trans u))
  have:=PK a d m
  omega
 exact⟨Q,q,e.symm▸u,t⟩
lemma PN (tr:CQ (Ad (n:=n))) (a:BasisFor L D) (b:Zc.CR D Y) :
  Zd.CN Ad Y≤ We (Ru L Y):=by
 rw[←Sk (Xb n) tr (PK a) a.2.1 b,Sw]
 apply Cm
 intro d m
 obtain⟨q,t⟩:=Bl.mp m
 obtain⟨Q,x,h,r⟩:=PM tr a b q t
 exact Sx.mpr ⟨Q,Rv.mpr ⟨x,h⟩,r⟩
lemma PO (tr:CQ (Ad (n:=n))) (a:BasisFor L D)
  (b:Zc.CR D Y) {v:Fin n} (m:v∈Y) :
  ∃Q∈L,Zb Q.Zi⊆Y∧v∈Zb Q.Zi:=by
 obtain⟨F,s,_,e⟩:=b.1
 obtain⟨d,q,t⟩:=Bj.mp (show v∈Zc.CS F by rwa [e])
 obtain⟨Q,x,h,r⟩:=PM tr a b (s q) (e▸Zc.Tm q)
 exact⟨Q,x,h,Sy r t⟩
lemma PP (tr:CQ (Ad (n:=n))) (a:BasisFor L D)
  (b:Zc.CR D Y) (u:U⊆L) (v:Fin n) :
  Wf U v⊓Zd.CN Ad Y≤ Wf (Ru U Y) v:=by
 have sz:=PK a
 apply Po (Sm (Xb n) tr sz a.2.1 b)
 intro X x no
 obtain⟨C,c,m⟩:=PL tr a (u x)
 have Dl:=Zc.Tz a.2.1 b c (fun e↦no (e.symm▸m))
 rw[Za.CN,Sq]
 refine (Zd.UX Ad m).trans ?_
 rw[←Sk (Xb n) tr sz a.2.1 c]
 apply Cm
 intro d y
 obtain⟨q,h⟩:=Bl.mp y
 refine Bl.mpr ⟨q,fun t↦ ?_⟩
 have:=AB (BO t h)
 have:=sz d q
 omega
lemma PQ (tr:CQ (Ad (n:=n))) (a:BasisFor L D)
  (b:Zc.CR D Y) (u:U⊆L) (sat:StarSat G U) :
  StarSat (qf G Y Y) (Ru U Y):=by
 intro v r supp kill
 apply PP tr a b u v
 exact⟨sat v r (Wi (fun _ e↦graph_le G Y Y e) supp)
  (Uk (graph_le G Y Y) kill),Zd.UX Ad
   (show Rl G Y v⊆Y from fun _ m↦(Rm.mp m).1)
   (PH le_rfl supp kill)⟩
lemma PR (tr:CQ (Ad (n:=n))) (sat:StarSat G L)
  (aff: ∀z:VI (-1) G,z.val.1∈(We L).dualCoannihilator ∧
   z.val.2∈(We L).dualCoannihilator)
  (CY: ∀X∈L,X.Ag G) (Dk: ∀X∈L,X.CO∈L)
  (a:BasisFor L D) (y:Zc.CR D Y) :
  Zc.CR D (SL G Y)∧SL G (SL G Y)=Y:=by
 have Ei {A} (c:Zc.CR D A) :
   ∀ ⦃u v w⦄,u∈A→ v∈A→ u≠v→ Zd.Tc Ad u v w∈We L→ w∈A :=
  fun _ _ _ h k e m↦So (Xb n) tr (PK a) a.2.1 c h k e
   (by rw[a.2.2];exact m)
 obtain⟨F,_,DS,eq⟩:=y.1
 have big:0< Y.card:=by unfold Zc.Tight at DS;rw[←eq,←DS];omega
 obtain⟨v,hv⟩:=AF.mp big
 obtain⟨X,x,l,_⟩:=PO tr a y hv
 have Db:Zd.CN Ad (Zb X.Zj)≤ TK Ad D:=by
  rw[a.2.2,←Sq]
  change X.CO.CN≤_
  exact WR (Dk X x)
 obtain⟨Z,z,r⟩:=Sj tr (PK a) a.2.1 (by rw[SA];decide) Db
 have go {A C:CM (Fin n)} (b:Zc.CR D A) (c:Zc.CR D C) :=
  PG (P:=X) sat aff CY Dk (PN tr a b)
   (Ei c)
 have ab:=go y z x l r
 have ba:=PG (P:=X.CO) sat aff CY Dk (PN tr a z)
  (Ei y) (Dk X x) r l
 rw[Finset.Subset.antisymm ab.1 ba.2]
 exact⟨z,Finset.Subset.antisymm ba.1 ab.2⟩
end
end LI
namespace LI
section
open Aa Zf
variable {n Zg:ℕ} [Ze n] {G H:CL (Fin n)}
 {L S U:List (Za n)} {Y B:CM (Fin n)} {D:CM (CM (Fin n))} {P:Za n}
def Projects (S:List (Za n)) (Y:CM (Fin n)) :=
 ∀U⊆S,∀v,Wf U v⊓Zd.CN Ad Y≤ Wf (Ru U Y) v
lemma PS (sub:U⊆L) (v:Fin n):Wf U v≤ Wf L v:=by
 induction U with
 | nil => exact bot_le
 | cons X U ih =>
  exact sup_le (RW (sub EI) v)
   (ih (fun _ m↦sub (EH _ m)))
lemma PT (tr:CQ (Ad (n:=n))) (outer:Projects S B)
  (a:BasisFor (Ru S B) D) (y:Zc.CR D Y):Projects S Y:=by
 have sub:Y⊆B:=by
  intro v h
  obtain⟨Q,q,_,m⟩:=PO tr a y h
  exact (Rv.mp q).2 m
 intro U u v r hr
 have f:Ru U B⊆Ru S B:=fun _ m↦Rv.mpr
  ⟨u (Rv.mp m).1,(Rv.mp m).2⟩
 have h:=outer U u v (show r∈Wf U v⊓Zd.CN Ad B from
  ⟨hr.1,Zd.UX _ sub hr.2⟩)
 refine PS (U:=Ru (Ru U B) Y) ?_ v (PP tr a y f v ⟨h,hr.2⟩)
 exact fun _ m↦Rv.mpr ⟨(Rv.mp (Rv.mp m).1).1,(Rv.mp m).2⟩
lemma PU (W:Ae G H) (l:Zb W.CP.Zi⊆Y)
  (r:Zb W.CP.Zj⊆Y): ∃V:Ae (qf G Y Y) (qf H Y Y),V.CP=W.CP:=by
 have all (v:CubeVertex):W.emb v∈Y:=by
  obtain⟨j,rfl⟩:=Xp v
  have ranges: ∀x y z:Fin 8,(∃i,Xr x y i=qM z) ∨
    (∃i,Xs x y i=qM z):=by decide
  rcases ranges W.x W.y j with⟨i,eq⟩|⟨i,eq⟩
  ·rw[←eq]
   exact l (Bn W.CP.Zi (BC i))
  rw[←eq]
  exact r (Bn W.CP.Zj (BC i))
 refine⟨⟨W.emb,W.x,W.y,W.adjacent,fun e↦W.missing (graph_le G Y Y e),?_,
  fun u v h↦Or.inl ⟨all u,all v,W.present u v h⟩⟩,rfl⟩
 intro u v
 constructor
 ·intro e
  rcases (W.change u v).mp (graph_le H Y Y e) with k|k
  ·exact Or.inl (Or.inl ⟨e.elim (fun m↦m.1) (fun m↦m.2.1),e.elim (fun m↦m.2.1) (fun m↦m.1),k⟩)
  exact Or.inr k
 ·rintro (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  ·exact e.imp (fun m↦⟨m.1,m.2.1,W.DH m.2.2⟩) (fun m↦⟨m.1,m.2.1,W.DH m.2.2⟩)
  ·exact Or.inl ⟨all _,all _,W.present _ _ W.adjacent⟩
  ·exact Or.inr ⟨all _,all _,W.present _ _ W.adjacent⟩
def PV (S:List (Za n)) (P:Za n) :=
 let g:=Ah (We S) (P.CN⊔P.CO.CN)
 let r:=((Aj S P).erase 1).card+((Aj S P.CO).erase 0).card
 4≤ g∨r≤2∧r≤2*g
lemma PW (h:PV U P) (p:Projects S Y) (s:U⊆S)
  (l:Zb P.Zi⊆Y) (r:Zb P.Zj⊆Y) :
  PV (Ru U Y) P:=by
 have Eb:=Px (show We (Ru U Y)≤ We U from
  (RB _ _).1) (F:=P.CN⊔P.CO.CN)
 have Dg (Q:Za n) (u:Zb Q.Zi⊆Y) (i:Fin 4) :
   ((Aj (Ru U Y) Q).erase i).card≤((Aj U Q).erase i).card:=by
  apply AB
  intro j m
  obtain⟨ne,hm⟩:=Bk.mp m
  refine Bk.mpr ⟨ne,Bl.mpr ⟨BC _,fun old↦ ?_⟩⟩
  apply (Bl.mp hm).2
  apply p U s _
  have a:Zm Q.Zi j∈Q.CN:=XR Q.Zi j (CG _)
  rw[Za.CN,Sq] at a
  exact⟨old,Zd.UX _ u a⟩
 have b:=Gi (Dg P l 1) (Dg P.CO r 0)
 unfold PV at h ⊢
 dsimp only at h ⊢
 omega
def Paid (G:CL (Fin n)) (L:List (Za n)) :=
 (∑ v,Ak ℚ (Wf L v))+4*n ≤
  2*(Ak ℚ (We L)+G.edgeSet.ncard+Ak ℚ (VI (-1) G))
set_option maxHeartbeats 1000000 in
lemma pay_step (gen:Vt (Ad (n:=n))) (W:Ae G H)
  (CY: ∀Q∈L,Q.Ag G) (sep: ∀Q∈L,∀i j,Q.Zi i≠Q.Zj j)
  (h:PV L W.CP) (prev:Paid G L):Paid H (W.CP::W.CP.CO::L):=by
 let P:=W.CP
 let D:=We L
 have g:We (P::P.CO::L)=D⊔(P.CN⊔P.CO.CN):=by
  change P.CN⊔(P.CO.CN⊔D)=_
  ac_rfl
 unfold Paid at prev ⊢
 rw[WO _ _ (fun i j he↦W.Wv j i he.symm),g,WG]
 have mono:=RK (by norm_num:(-1:ℚ)* -1=1) W.DH
 unfold PV at h
 dsimp only at h
 rcases h with high|⟨Dl,DX⟩
 ·have a:(Aj L P).card≤4:=AD _
  have b:(Aj L P.CO).card≤4:=AD _
  dsimp only[P,D] at *
  omega
 have c:=(WQ W L CY).2.1
 have eq:=Ub W D (PE gen CY sep) (Or.inl (by unfold D;omega))
 have hp:1∈Aj L P:=WP L CY P (by decide:(0:Fin 4)≠1)
  (by simpa only[P,W.Wu,W.DA] using W.missing)
 have hq:0∈Aj L P.CO:=WP L CY P.CO (by decide:(1:Fin 4)≠0)
  (by simpa only[P,Za.CO,W.Wu,W.DA,Fg] using W.missing)
 have:=Au hp
 have:=Au hq
 rw[W.Wz,eq]
 dsimp only[P,D] at *
 omega
lemma PX {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) {s t:Fin (Zg+1)}
  (h:s≤ t):Vi W s⊆Vi W t:=by
 have le:Monotone (fun k↦{X|X∈Vi W k}):=by
  apply Fin.monotone_iff_le_succ.mpr
  intro i X m
  exact EH _ (EH _ m)
 exact fun _ m↦le h m
lemma PY (G:CL (Fin n)) (h:Af S):Paid G S:=by
 unfold Paid
 rw[h.RC,h.qg]
 have:=VM (by norm_num:(-1:ℚ)* -1=1) G
 omega
set_option maxHeartbeats 1200000 in
lemma PZ (gen:Vt (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i:Fin Zg)
  (p:Projects (Vi W i.castSucc) Y)
  (Zj: ∀Q∈Ru (Vi W i.castSucc) Y,Zb Q.Zj⊆Y)
  (cheap: ∀k< i,PV (Vi W k.castSucc) (W k).CP) :
  Paid (qf (Zh i.castSucc) Y Y) (Ru (Vi W i.castSucc) Y):=by
 suffices aux: ∀t≤ i.castSucc,Paid (qf (Zh t) Y Y) (Ru (Vi W t) Y) from aux _ le_rfl
 intro t
 induction t using Fin.induction with
 | zero => intro;exact PY _ .nil
 | succ k ih =>
  intro le
  have l:=k.castSucc_le_succ.trans le
  have prev:=ih l
  let X:=(W k).CP
  let S:=Vi W k.castSucc
  let J:=qf (Zh k.castSucc) Y Y
  let K:=qf (Zh k.succ) Y Y
  have x:X∈Vi W k.succ:=EI
  have hd (Q) (m:Q∈Vi W k.succ) (u:Zb Q.Zi⊆Y) :=
   Zj Q (Rv.mpr ⟨PX W le m,u⟩)
  rw[show Vi W k.succ=X::X.CO::S by simp[X,S,Vi]]
  by_cases tail:Zb X.Zi⊆Y
  case neg =>
   have nt: ¬Zb X.CO.Zi⊆Y:=fun m↦tail (hd X.CO (Vk W k.succ X x) m)
   rw[show Ru (X::X.CO::S) Y=Ru S Y by simp[Ru,tail,nt]]
   have sub:J≤ K:=fun _ _ e↦e.imp (fun m↦⟨m.1,m.2.1,(W k).DH m.2.2⟩)
    (fun m↦⟨m.1,m.2.1,(W k).DH m.2.2⟩)
   have mono:=RK (by norm_num:(-1:ℚ)* -1=1) sub
   change Paid J (Ru S Y) at prev
   change Paid K (Ru S Y)
   unfold Paid at prev ⊢
   omega
  have right:Zb X.CO.Zi⊆Y:=hd X x tail
  rw[show Ru (X::X.CO::S) Y=X::X.CO::Ru S Y by simp[Ru,tail,right]]
  obtain⟨V,e⟩:=PU (W k) tail right
  have CY (Q) (q:Q∈Ru S Y):Q.Ag J:=by
   obtain⟨m,u⟩:=Rv.mp q
   have r:=hd Q (PX W k.castSucc_le_succ m) u
   exact fun a b ne↦Or.inl ⟨u (Bn _ (BC a)),
    r (Bn _ (BC b)),Vj W k.castSucc Q m a b ne⟩
  have h:=PW (cheap k le) p (PX W l) tail right
  change V.CP=X at e
  rw[←e]
  exact pay_step gen V CY (fun Q q↦VS W _ Q (Rv.mp q).1) (e.symm▸h) prev
end
end LI
namespace LI
section
open Zf Aa
variable {n:ℕ} [Ze n] {G H:CL (Fin n)}
 {B Y:CM (Fin n)} {S:List (Za n)} {P:Za n}
set_option maxHeartbeats 1600000 in
lemma Oa (gen:Vt (Ad (n:=n)))
  (tr:CQ (Ad (n:=n))) (sat:StarSat H S)
  (CY: ∀Q∈S,Q.Ag H) (sep: ∀Q∈S,∀i j,Q.Zi i≠Q.Zj j)
  {D:CM (CM (Fin n))} (a:BasisFor S D) (b:Zc.CR D B)
  (self:SL H B=B)
  (Eg:Paid (qf H B B) (Ru S B)):False:=by
 have span:=PN tr a b
 have proj:=PP tr a b (U:=S) (fun _ h↦h)
 obtain⟨F,_,DS,fe⟩:=b.1
 have large:1< B.card:=by unfold Zc.Tight at DS;rw[←fe,←DS];omega
 have zero (v) (h:v∈SL H B):RG H S B v=0:=by
  let N:=Rl H B v
  have low:Zd.CN Ad N≤ Wf (Ru S B) v:=by
   intro r hr
   have supp:r∈Wh {u|H.Adj u v}:=by
    intro f hf
    apply (CC _).mp hr
    exact Zd.UW.mpr ⟨0,0,fun x xN↦by simp[hf x (Rm.mp xN).2]⟩
   have m:r∈Zd.CN Ad B:=Zd.UX Ad
    (show N⊆B from fun _ x↦(Rm.mp x).1) hr
   have g:We (Ru S B)≤ We S:=(RB _ _).1
   exact proj v ⟨sat v r supp (Uj (PE gen CY sep) (g (span m))),m⟩
  obtain⟨a,ha,c,hc,ne,av,cv⟩:=SM.mp h
  have le:=Cz low
  rw[Zd.Tb ((Xb n).ne ne) (show a∈N from Rm.mpr ⟨ha,av⟩)
   (show c∈N from Rm.mpr ⟨hc,cv⟩)] at le
  exact Gs le
 have Zj (Q) (q:Q∈Ru S B):Zb Q.Zj⊆B :=
  self▸SN Q (CY _ (Rv.mp q).1) (Rv.mp q).2
 rw[self] at zero
 have d:=Qj CY Zj self.ge rfl
 rw[BZ zero,Be] at d
 have eq:edges H B B=internal H B:=by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
   rw[edges,Bm,Ri]
   constructor
   ·rintro⟨⟨u,v⟩,m,e⟩
    obtain⟨a,b,c⟩:=Rh.mp m
    rcases Gc.mp e with⟨rfl,rfl⟩|⟨rfl,rfl⟩
    ·exact⟨c,a,b⟩
    ·exact⟨c.symm,b,a⟩
   ·rintro⟨a,b,c⟩
    exact⟨(x,y),Rh.mpr ⟨b,c,a⟩,rfl⟩
 rw[←eq,←Rk] at d
 let C:=qf H B B
 let E:=between H B B
 let e:=Ry H B B
 have ports (b:Fin n) (hb:b∈B): ∃a a',a≠a'∧E a b∧E a' b:=by
  obtain⟨a,ha,c,hc,ne,p,q⟩:=SM.mp (show b∈SL H B by rwa [self])
  exact⟨a,c,ne,⟨ha,hb,p⟩,⟨hc,hb,q⟩⟩
 have fit (w:Fin n→ ℚ×ℚ) (hw:w∈Dp.Rc Ad E) :
   ∃M:Ac.CV ℚ,∀v∈B,w v=M.eval (Ad v):=by
  let z:=e.symm ⟨w,hw⟩
  have retained (Q) (q:Q∈Ru S B):Q.Ag C :=
   fun i j h↦Or.inl ⟨(Rv.mp q).2 (Bn _ (BC i)),
    Zj Q q (Bn _ (BC j)),CY _ (Rv.mp q).1 i j h⟩
  have f:=PE gen retained (fun Q q↦sep _ (Rv.mp q).1) z
  have sub:=(SO _ _).mp span
  obtain⟨a,b,ha⟩:=Zd.UW.mp (sub f.1)
  obtain⟨c,d,hc⟩:=Zd.UW.mp (sub f.2)
  have equal (v):(z.val.1 v,z.val.2 v)=w v :=
   congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)) v
  exact⟨⟨a,b,c,d⟩,fun v hv↦(equal v).symm.trans (jj (ha v hv) (hc v hv))⟩
 have dim:=e.finrank_eq.trans
  (Dp.Rg Ad (Xb n) E B B large (fun _ _ a↦⟨a.1,a.2.1⟩) ports fit)
 rw[Co,Be,FO,Dp.SW,
  if_neg (by omega:B.card≠0),if_neg (by omega:B.card≠1)] at dim
 have upper:B.card≤ n:=by simpa using AD B
 have le:We (Ru S B)≤ Zd.CN Ad B:=by
  apply Qu
  intro Q q
  rw[Za.CN,Sq]
  exact Zd.UX _ (Rv.mp q).2
 obtain⟨u,hu,v,hv,ne⟩:=BI.mp large
 unfold Paid at Eg
 rw[le_antisymm le span,Zd.Tb ((Xb n).ne ne) hu hv] at Eg
 omega
lemma Ob (sub:B⊆Y) (Eg:Paid (qf G B B) (Ru S B)) :
  Paid (qf (qf G Y Y) B B) (Ru (Ru S Y) B):=by
 have g:qf (qf G Y Y) B B=qf G B B:=by
  refine le_antisymm (fun _ _ e↦e.imp (fun m↦⟨m.1,m.2.1,graph_le G Y Y m.2.2⟩)
   (fun m↦⟨m.1,m.2.1,graph_le G Y Y m.2.2⟩)) ?_
  exact fun _ _ e↦e.imp (fun m↦⟨m.1,m.2.1,Or.inl ⟨sub m.1,sub m.2.1,m.2.2⟩⟩)
   (fun m↦⟨m.1,m.2.1,Or.inl ⟨sub m.1,sub m.2.1,m.2.2⟩⟩)
 have l:Ru (Ru S Y) B=Ru S B:=by
  unfold Ru
  rw[EA]
  congr 1
  funext Q
  by_cases h:Zb Q.Zi⊆B
  ·simp[h,h.trans sub]
  simp[h]
 rwa [g,l]
end
end LI
namespace LI
section
open Aa Zf
variable {n Zg:ℕ} [Ze n] {G:CL (Fin n)}
 {S L:List (Za n)} {Y Z R:CM (Fin n)} {D:CM (CM (Fin n))}
lemma Oc (X:Za n) (f:Za n→ Bool) (h:Af (S.filter f))
  (drop:Ah (We S) (X.CN⊔X.CO.CN)=4) :
  Af (X::X.CO::S.filter f):=by
 let D:=We (S.filter f)
 let Q:=X.CO
 have lo:4≤ Ah D (X.CN⊔Q.CN) :=
  drop.ge.trans (Px (show D≤ We S from (RB _ _).1))
 have p:=WH (Q.CN⊔D) X.CN
 have q:=WH D Q.CN
 have a:=WG D (X.CN⊔Q.CN)
 have b:=WG (Q.CN⊔D) X.CN
 have c:=WG D Q.CN
 rw[show D⊔(X.CN⊔Q.CN)=(Q.CN⊔D)⊔X.CN by ac_rfl] at a
 rw[sup_comm D Q.CN] at c
 have px:Ak ℚ X.CN=2:=XY _
 have qx:Ak ℚ Q.CN=2:=XY _
 exact .cons (Vg (Q.CN⊔D) X.CN (by omega))
  (.cons (Vg D Q.CN (by omega)) h)
def role (Y Z:CM (Fin n)) (X:Za n):Bool :=
 decide (Zb X.Zi⊆Y) || decide (Zb X.Zi⊆Z)
lemma role_iff (X:Za n) :
  role Y Z X↔Zb X.Zi⊆Y∨Zb X.Zi⊆Z:=by simp[role]
def Od {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i j:Fin Zg) :=
 ∀k:Fin Zg,k< i→ k≠j →
  let S:=Vi W k.castSucc
  let X:=(W k).CP
  Ah (We S) (X.CN⊔X.CO.CN)=4 ∨
  ((Aj S X).erase 1).card+((Aj S X.CO).erase 0).card=0
set_option maxHeartbeats 1200000 in
lemma Oe {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i j:Fin Zg)
  (py:Projects (Vi W i.castSucc) Y) (pz:Projects (Vi W i.castSucc) Z)
  (Zj: ∀X∈Vi W i.castSucc,role Y Z X→ role Y Z X.CO)
  (out: ¬role Y Z (W j).CP) (reg:Od W i j) :
  Af ((Vi W i.castSucc).filter (role Y Z)):=by
 let f:=role Y Z
 suffices aux: ∀t≤ i.castSucc,Af ((Vi W t).filter f) from aux _ le_rfl
 intro t
 induction t using Fin.induction with
 | zero => intro;exact .nil
 | succ k ih =>
  intro le
  have l:=k.castSucc_le_succ.trans le
  have ind:=ih l
  let X:=(W k).CP
  let S:=Vi W k.castSucc
  have x:X∈Vi W k.succ:=EI
  have eq:Vi W k.succ=X::X.CO::S:=by simp[X,S,Vi]
  rw[eq]
  by_cases tail:f X
  case neg =>
   have nt: ¬f X.CO:=fun m↦tail (Zj X.CO
    (PX W le (Vk W k.succ X x)) m)
   simpa[Ez,tail,nt,S] using ind
  have hd:f X.CO:=Zj X (PX W le x) tail
  rw[show (X::X.CO::S).filter f=X::X.CO::S.filter f by simp[tail,hd]]
  have ne:k≠j:=by rintro rfl;exact out tail
  rcases reg k le ne with Eb|zero
  ·exact Oc X f ind Eb
  change ((Aj S X).erase 1).card+((Aj S X.CO).erase 0).card=0 at zero
  have proj (Q:Za n) (q:f Q) (v:Fin n) (r:Row n)
    (a:r∈Wf S v) (b:r∈Q.CN):r∈Wf (S.filter f) v:=by
   rw[Za.CN,Sq] at b
   have one (C:CM (Fin n)) (p:Projects (Vi W i.castSucc) C)
     (h:Zb Q.Zi⊆C) (hf: ∀A:Za n,Zb A.Zi⊆C→ f A) :
     r∈Wf (S.filter f) v:=by
    refine PS (U:=Ru S C) ?_ v
     (p _ (PX W l) v ⟨a,Zd.UX _ h b⟩)
    exact fun _ m↦EJ.mpr ⟨(Rv.mp m).1,hf _ (Rv.mp m).2⟩
   rcases (role_iff Q).mp q with y|z
   ·exact one Y py y (fun _ m↦(role_iff _).mpr (.inl m))
   exact one Z pz z (fun _ m↦(role_iff _).mpr (.inr m))
  have p (Q) (a:Q∈S.filter f):=EJ.mp a
  have Dh (Q) (a:Q∈S.filter f):Q.CO∈S.filter f :=
   EJ.mpr ⟨Vk W k.castSucc Q (p Q a).1,
    Zj Q (PX W l (p Q a).1) (p Q a).2⟩
  exfalso
  apply Qg (W k) ind Dh (fun Q a↦Vj W k.castSucc Q (p Q a).1)
  ·intro b ne
   exact proj X tail _ _ (Vh S X 1 (by omega) b ne)
    (XR X.Zi b (CG _))
  ·intro b ne
   exact proj X.CO hd _ _ (Vh S X.CO 0 (by omega) b ne)
    (XR X.CO.Zi b (CG _))
def Few (K:CL (Fin n)) (Y:CM (Fin n)) :=
 ∀ ⦃u v a b c⦄,a∈Y→ b∈Y→ c∈Y→ u≠v→ K.Adj u a→ K.Adj v a→ K.Adj u b →
  K.Adj v b→ K.Adj u c→ K.Adj v c→ a=b∨a=c∨b=c
lemma Of (tr:CQ (Ad (n:=n))) (sat:StarSat G L)
  (a:BasisFor L D) (y:Zc.CR D Y) (sub:L⊆S)
  (ind:Af (S.filter (role Y Z))):Few G Y:=by
 intro u v x b c hx hb hc uv xu xv bu bv cu cv
 by_contra no
 push Not at no
 have r:=Um uv xu.symm bu.symm cu.symm xv.symm bv.symm cv.symm
 have aff:XG x b c∈Zd.CN Ad Y :=
  Zd.UX _ (show {x,b,c}⊆Y by simp[Ba,hx,hb,hc])
   (Zd.Td Ad x b c)
 have loc (w) (e:G.Adj x w) (f:G.Adj b w) (g:G.Adj c w) :
   XG x b c∈Wf (S.filter (role Y Z)) w:=by
  refine PS (U:=Ru L Y) ?_ w (PP tr a y (fun _ h↦h) w
   ⟨sat w _ (Vl e f g) r,aff⟩)
  exact fun _ m↦EJ.mpr ⟨sub (Rv.mp m).1,(role_iff _).mpr (.inl (Rv.mp m).2)⟩
 exact WZ no.1 no.2.1 no.2.2 (Cu.mp (WU ind uv) _
  (loc _ xu.symm bu.symm cu.symm) (loc _ xv.symm bv.symm cv.symm))
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {K:CL (Fin n)} {A B X Y Z:CM (Fin n)}
lemma Og (free:Few K Z)
  (h:Y.card=2):(Dm K Z Y).card≤ Y.card+Z.card:=by
 obtain⟨x,y,ne,rfl⟩:=Ar.mp h
 let U:=Rl K Z x
 let V:=Rl K Z y
 have Dl:(U∩V).card≤2:=by
  by_contra! large
  obtain⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=Cn.mp large
  have adj {u} (h:u∈U∩V):K.Adj x u∧K.Adj y u :=
   ⟨(Rm.mp (Br.mp h).1).2.symm,(Rm.mp (Br.mp h).2).2.symm⟩
  have Df {u} (h:u∈U∩V):u∈Z:=(Rm.mp (Br.mp h).1).1
  exact (free (Df ha) (Df hb) (Df hc) ne (adj ha).1 (adj ha).2 (adj hb).1 (adj hb).2 (adj hc).1 (adj hc).2).elim ab
   (fun h↦h.elim ac bc)
 have sub:U∪V⊆Z:=Cp (AW _ _) (AW _ _)
 have:=AB sub
 have eq:=AL U V
 rw[Rn,Ci ne,AE ne]
 change U.card+V.card≤_
 omega
lemma Oh (K:CL (Fin n)) (Y Z:CM (Fin n)) :
  (Dm K Y Z).card=(Dm K Z Y).card:=by
 apply Am (fun p _↦p.swap)
 ·rintro⟨x,y⟩ m
  obtain⟨a,b,c⟩:=Rh.mp m
  exact Rh.mpr ⟨b,a,c.symm⟩
 ·exact fun _ _ _ _ h↦FB h
 ·rintro⟨x,y⟩ m
  obtain⟨a,b,c⟩:=Rh.mp m
  exact⟨(y,x),Rh.mpr ⟨b,a,c.symm⟩,rfl⟩
lemma Oi (dis:Disjoint A B) (C:CM (Fin n)) :
  (C∩(A∪B)).card=(C∩A).card+(C∩B).card:=by
 rw[Finset.inter_union_distrib_left,AN (dis.mono Bh Bh)]
lemma Oj (dis:Disjoint A B) (ya:(Y∩A).card≤2) (yb:(Y∩B).card≤2)
  (za:(Z∩A).card≤2) (zb:(Z∩B).card≤2)
  (extra:ℕ) (hx:extra=0∨extra=1 ∧
   (Y∩(A∪B)).card+(Z∩(A∪B)).card=6 ∧
   ((Y∩A).card=2∧(Z∩A).card=2∨(Y∩B).card=2∧(Z∩B).card=2))
  (s:4<(Y∩(A∪B)).card+(Z∩(A∪B)).card)
  (t:(Y∩(A∪B)).card+(Z∩(A∪B)).card<8) :
  ((Dm K Y Z)∩(A×ˢB∪B×ˢA)).card+extra<(Y∩(A∪B)).card+(Z∩(A∪B)).card:=by
 have sub:Dm K Y Z∩(A×ˢB∪B×ˢA)⊆(Y∩A)×ˢ(Z∩B)∪(Y∩B)×ˢ(Z∩A):=by
  rintro⟨x,y⟩ h
  obtain⟨m,w⟩:=Br.mp h
  obtain⟨a,b,e⟩:=Rh.mp m
  simpa[a,b] using w
 have high:=(AB sub).trans (AM _ _)
 rw[AG,AG] at high
 rw[Oi dis,Oi dis] at s t hx ⊢
 rcases hx with rfl|⟨rfl,h,u⟩
 ·have ar: ∀a b c d:Fin 3,4< a.val+b.val+(c.val+d.val)→ a.val+b.val+(c.val+d.val)<8 →
    a.val*d.val+b.val*c.val< a.val+b.val+(c.val+d.val):=by decide
  exact lt_of_le_of_lt high (ar ⟨_,Gn ya⟩ ⟨_,Gn yb⟩ ⟨_,Gn za⟩ ⟨_,Gn zb⟩ s t)
 rcases u with⟨a,b⟩|⟨a,b⟩<;>rw[a,b] at high<;>omega
lemma Ok (F:CM (CM (Fin n))) (T:CM (Fin n)→ CM (Fin n))
  (p:CM (Fin n)→ ℕ) (lo: ∀Y∈F,2≤ p Y)
  (perm: ∀Y∈F,T Y∈F∧T (T Y)=Y∧T Y≠Y)
  (bad:CM (Fin n)→ Prop)
  (unique: ∀Y∈F,∀Z∈F,bad Y→ bad Z→ Y=Z∨Y=T Z)
  (sum: ∑ Y∈F,(p Y-2)=3) :
  ∃D∈F,4< p D+p (T D)∧p D+p (T D)<8 ∧
   ∀Y∈F,Y≠D→ Y≠T D→ p Y+p (T Y)≤5 ∧
    (bad Y→ p Y+p (T Y)=5→ p D+p (T D)=6):=by
 have ne:F.Nonempty:=by
  by_contra h
  simp[BG.mp h] at sum
 let f (Y:CM (Fin n)):=if bad Y then 1 else 0
 have DX (Y):f Y≤1:=by unfold f;split<;>decide
 obtain⟨D,d,maxi⟩:=Finset.exists_max_image F (fun Y↦2*(p Y+p (T Y))+f Y) ne
 have fd:=DX D
 have big:4< p D+p (T D):=by
  by_contra! h
  have z: ∑ Y∈F,(p Y-2)=0:=BZ (fun Y y↦by
   have a:=maxi Y y
   have b:=lo _ (perm Y y).1
   omega)
  omega
 obtain⟨q,e,no⟩:=perm D d
 have Dk:({D,T D}:CM _)⊆F:=by simp[Ba,d,q]
 have le: ∑ Y∈({D,T D}:CM _),(p Y-2)≤ ∑ Y∈F,(p Y-2) :=
  Cg Dk
 rw[Ci no.symm] at le
 refine⟨D,d,big,by omega,?_⟩
 intro Y y a b
 obtain⟨t,r,h⟩:=perm Y y
 have c:T Y≠D:=fun he↦b (r.symm.trans (congrArg T he))
 have nf:T Y≠T D:=fun he↦a (r.symm.trans ((congrArg T he).trans e))
 have sub:({Y,T Y,D,T D}:CM _)⊆F:=by simp[Ba,y,t,d,q]
 have k: ∑ U∈({Y,T Y,D,T D}:CM _),(p U-2)≤ ∑ Y∈F,(p Y-2) :=
  Cg sub
 rw[Ce (by simp[a,b,h.symm]),Ce (by simp[c,nf]),Ci no.symm] at k
 have m:=maxi Y y
 have l:=lo Y y
 have w:=lo (T Y) t
 refine⟨by omega,fun badY five↦ ?_⟩
 have noD: ¬bad D:=fun h↦(unique Y y D d badY h).elim a b
 change 2*(p Y+p (T Y))+f Y≤2*(p D+p (T D))+f D at m
 simp only[f,if_pos badY,if_neg noD] at m
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {K:CL (Fin n)} {A B Y Z D E:CM (Fin n)}
lemma Ol (yd:(Y∩D).card≤1) (ye:(Y∩E).card≤1)
  (two:1<(Y∩A).card) (one:0<(Z∩A).card)
  (h: ∀u∈Y∩A,∀v∈Z∩A,u≠v∧(u∈D∧v∈E∨u∈E∧v∈D)) :
  2≤(D∩A).card∧2≤(E∩A).card:=by
 obtain⟨x,hx,y,hy,ne⟩:=BI.mp two
 obtain⟨z,hz⟩:=AF.mp one
 obtain⟨a,b⟩:=h x hx z hz
 obtain⟨c,d⟩:=h y hy z hz
 obtain⟨xx,xa⟩:=Br.mp hx
 obtain⟨yy,ya⟩:=Br.mp hy
 have za:=(Br.mp hz).2
 have Dg {C:CM (Fin n)} {u:Fin n} (uc:u∈C) (ua:u∈A) (zc:z∈C) (uz:u≠z) :
   2≤(C∩A).card:=BI.mpr ⟨_,Br.mpr ⟨uc,ua⟩,_,Br.mpr ⟨zc,za⟩,uz⟩
 rcases b with⟨p,q⟩|⟨p,q⟩<;>rcases d with⟨r,s⟩|⟨r,s⟩
 ·exact (ne (AC.mp yd _ (Br.mpr ⟨xx,p⟩) _ (Br.mpr ⟨yy,r⟩))).elim
 ·exact⟨Dg p xa s a,Dg r ya q c⟩
 ·exact⟨Dg r ya q c,Dg p xa s a⟩
 ·exact (ne (AC.mp ye _ (Br.mpr ⟨xx,p⟩) _ (Br.mpr ⟨yy,r⟩))).elim
lemma Om (yd:(Y∩D).card≤1) (ye:(Y∩E).card≤1)
  (zd:(Z∩D).card≤1) (ze:(Z∩E).card≤1)
  (ya:(Y∩A).card≤2) (za:(Z∩A).card≤2) (big:3≤(Y∩A).card+(Z∩A).card)
  (h: ∀u∈Y∩A,∀v∈Z∩A,u≠v∧(u∈D∧v∈E∨u∈E∧v∈D)) :
  2≤(D∩A).card∧2≤(E∩A).card:=by
 by_cases t:1<(Y∩A).card
 ·exact Ol yd ye t (by omega) h
 refine Ol (Z:=Y) zd ze (by omega) (by omega) ?_
 intro v hv u hu
 obtain⟨a,b⟩:=h u hu v hv
 exact⟨a.symm,b.symm.imp And.symm And.symm⟩
lemma On (dis:Disjoint A B)
  (yd:(Y∩D).card≤1) (ye:(Y∩E).card≤1)
  (zd:(Z∩D).card≤1) (ze:(Z∩E).card≤1)
  (ya:(Y∩A).card≤2) (yb:(Y∩B).card≤2)
  (za:(Z∩A).card≤2) (zb:(Z∩B).card≤2)
  (five:(Y∩(A∪B)).card+(Z∩(A∪B)).card=5)
  (loss:(Y∩(A∪B))×ˢ(Z∩(A∪B))⊆Dm K Y Z ∩
   (A×ˢB∪B×ˢA∪(D×ˢE∪E×ˢD))) :
  2≤(D∩A).card∧2≤(E∩A).card∨2≤(D∩B).card∧2≤(E∩B).card:=by
 have aux (u v) (x:u∈Y) (y:v∈Z) (s:u∈A∪B) (t:v∈A∪B)
   (no:(u,v)∉A×ˢB∪B×ˢA) :
   u≠v∧(u∈D∧v∈E∨u∈E∧v∈D):=by
  obtain⟨e,m⟩:=Br.mp (loss (x:=(u,v)) (Bv.mpr
   ⟨Br.mpr ⟨x,s⟩,Br.mpr ⟨y,t⟩⟩))
  exact⟨(Rh.mp e).2.2.ne,by simpa using (Bz.mp m).resolve_left no⟩
 rw[Oi dis,Oi dis] at five
 by_cases high:3≤(Y∩A).card+(Z∩A).card
 ·left
  apply Om yd ye zd ze ya za high
  intro u hu v hv
  obtain⟨x,s⟩:=Br.mp hu
  obtain⟨y,t⟩:=Br.mp hv
  exact aux _ _ x y (BA _ s) (BA _ t)
   (by simp[AQ.mp dis s,AQ.mp dis t])
 right
 apply Om yd ye zd ze yb zb (by omega)
 intro u hu v hv
 obtain⟨x,s⟩:=Br.mp hu
 obtain⟨y,t⟩:=Br.mp hv
 exact aux _ _ x y (BB _ s) (BB _ t)
  (by simp[AQ.mp dis.symm s,AQ.mp dis.symm t])
end
end LI
namespace LI
section
lemma Oo {α:Type} (F:CM α) (T:α→ α) (C P:α→ ℕ) {D:α}
  (perm: ∀Y∈F,T Y∈F∧T (T Y)=Y∧T Y≠Y) (d:D∈F)
  (save:C D< P D)
  (exceeds: ∀Y∈F,P Y< C Y→ C Y≤ P Y+1∧C D+1< P D∧C (T D)+1< P (T D) ∧
   ∀Z∈F,P Z< C Z→ Z=Y∨Z=T Y) :
  ∑ Y∈F,C Y< ∑ Y∈F,P Y:=by
 by_cases all: ∀Y∈F,C Y≤ P Y
 ·exact Ch all ⟨D,d,save⟩
 push Not at all
 obtain⟨Y,y,h⟩:=all
 obtain⟨_,a,b,unique⟩:=exceeds Y y h
 let f (Q Z:α):=if Z=Q then 1 else 0
 have e (Q) (q:Q∈F): ∑ Z∈F,f Q Z=1:=by simp[f,q]
 have Dg (Z) (z:Z∈F):C Z+f D Z+f (T D) Z≤ P Z+f Y Z+f (T Y) Z:=by
  by_cases w:Z=D
  ·subst Z;simp only[f];split_ifs<;>omega
  by_cases t:Z=T D
  ·subst Z;simp only[f];split_ifs<;>omega
  simp only[f,if_neg w,if_neg t,add_zero]
  by_cases k:P Z< C Z
  ·have:=(exceeds Z z k).1
   rcases unique Z z k with u|u<;>rw[if_pos u]<;>omega
  omega
 have strict:C D+f D D+f (T D) D< P D+f Y D+f (T Y) D:=by
  simp only[f,if_pos rfl,if_neg (perm D d).2.2.symm]
  omega
 have s:=Ch Dg ⟨D,d,strict⟩
 simp only[BS,e D d,e (T D) (perm D d).1,e Y y,e (T Y) (perm Y y).1] at s
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {K:CL (Fin n)} {A B R:CM (Fin n)}
set_option maxHeartbeats 3500000 in
lemma Op
  (F:CM (CM (Fin n))) (T:CM (Fin n)→ CM (Fin n))
  (perm: ∀Y∈F,T Y∈F∧T (T Y)=Y∧T Y≠Y)
  (one: ∀Y∈F,∀Z∈F,Y≠Z→(Y∩Z).card≤1)
  (bad:CM (Fin n)→ Prop)
  (unique: ∀Y∈F,∀Z∈F,bad Y→ bad Z→ Y=Z∨Y=T Z)
  (free: ∀Y∈F,¬bad Y→ Few K Y∧Few K (T Y))
  (Dj: ∀Y∈F,∀Z∈F,∀x∈Y,x∈Z→ x∉A∪B→ Y=Z)
  (dis:Disjoint A B)
  (Dl: ∀Y∈F,(Y∩A).card≤2∧(Y∩B).card≤2)
  (lo: ∀Y∈F,2≤(Y∩(A∪B)).card)
  (Ee: ∑ Y∈F,((Y∩(A∪B)).card-2)=3)
  (budget:CM (Fin n×Fin n))
  (room:budget.card+4*F.card+6≤ ∑ Y∈F,(Dm K Y (T Y)).card)
  (fits: ∀Y∈F,Dm K Y (T Y) \ (A×ˢB∪B×ˢA)⊆budget):False:=by
 let X:=A∪B
 let p (Y:CM (Fin n)):=(Y∩X).card
 obtain⟨D,d,big,high,Db⟩:=Ok F T p lo perm bad unique Ee
 let good (Y:CM (Fin n)):=Y=D∨Y=T D
 let O:=A×ˢB∪B×ˢA
 let J:=D×ˢT D∪T D×ˢD
 let M (Y:CM (Fin n)):=if good Y then O else
  if bad Y then X×ˢX∩(O∪J) else X×ˢX
 let V (Y:CM (Fin n)):=Dm K Y (T Y) \ M Y
 let C (Y:CM (Fin n)):=Dm K Y (T Y)∩M Y
 have td:=(perm D d).1
 have inv:=(perm D d).2.1
 let Strong:=p D+p (T D)=6 ∧
  ((D∩A).card=2∧(T D∩A).card=2∨(D∩B).card=2∧(T D∩B).card=2)
 have drop (Y) (y:Y∈F) (h:good Y) (k:ℕ) (w:k=0∨k=1∧Strong) :
   (C Y).card+k< p Y+p (T Y):=by
  have b:4< p Y+p (T Y)∧p Y+p (T Y)<8:=by
   rcases h with rfl|rfl
   ·exact⟨big,high⟩
   ·rw[inv,Gh];exact⟨big,high⟩
  have t:=Dl _ (perm Y y).1
  unfold C M
  rw[if_pos h]
  apply Oj dis (Dl Y y).1 (Dl Y y).2 t.1 t.2 k _ b.1 b.2
  rcases h with rfl|rfl
  ·exact w
  rw[inv,Gh]
  exact w.imp_right (fun e↦⟨e.1,e.2.1,e.2.2.imp And.symm And.symm⟩)
 have excess (Y) (y:Y∈F) (exceeds:p Y+p (T Y)<(C Y).card) :
   bad Y∧(C Y).card≤ p Y+p (T Y)+1∧Strong:=by
  have h: ¬good Y:=fun e↦(drop Y y e 0 (.inl rfl)).asymm exceeds
  obtain⟨ny,nt⟩:=not_or.mp h
  obtain⟨ty,iv,_⟩:=perm Y y
  obtain⟨Dg,six⟩:=Db Y y ny nt
  have yl:2≤ p Y:=lo _ y
  have zl:2≤ p (T Y):=lo _ ty
  have sub:C Y⊆Dm K (Y∩X) (T Y∩X):=by
   rintro⟨a,b⟩ m
   obtain⟨e,x⟩:=Br.mp m
   obtain⟨u,v,w⟩:=Rh.mp e
   have xx:(a,b)∈X×ˢX:=by
    unfold M at x
    rw[if_neg h] at x
    split at x
    ·exact (Br.mp x).1
    exact x
   exact Rh.mpr ⟨Br.mpr ⟨u,(Bv.mp xx).1⟩,
    Br.mpr ⟨v,(Bv.mp xx).2⟩,w⟩
  have badY:bad Y:=by
   by_contra no
   apply exceeds.not_ge
   apply (AB sub).trans
   have few {U V:CM (Fin n)} (f:Few K U) (e:p V=2) :
     (Dm K (U∩X) (V∩X)).card≤ p V+p U :=
    Og (fun _ _ _ _ _ a b c ↦
     f (Br.mp a).1 (Br.mp b).1 (Br.mp c).1) e
   rcases (show p Y=2∨p (T Y)=2 by omega) with a|a
   ·rw[Oh]
    exact few (free Y y no).2 a
   ·rw[Gh]
    exact few (free Y y no).1 a
  have prod:C Y⊆(Y∩X)×ˢ(T Y∩X):=by
   rintro⟨a,b⟩ m
   obtain⟨u,v,_⟩:=Rh.mp (sub m)
   exact Bv.mpr ⟨u,v⟩
  have z:=AB prod
  rw[AG] at z
  change (C Y).card≤ p Y*p (T Y) at z
  have cases:p Y=2∧p (T Y)=3∨p Y=3∧p (T Y)=2∨p Y=2∧p (T Y)=2:=by omega
  have six':(C Y).card=6∧p Y+p (T Y)=5∧p Y*p (T Y)=6:=by
   rcases cases with⟨a,b⟩|⟨a,b⟩|⟨a,b⟩<;>rw[a,b] at z ⊢ <;> omega
  refine⟨badY,by omega,six badY six'.2.1,?_⟩
  have eq:C Y=(Y∩X)×ˢ(T Y∩X):=AS prod (by
   rw[AG,six'.1];exact six'.2.2.le)
  have t:T Y≠D:=fun e↦nt (iv.symm.trans (congrArg T e))
  have u:T Y≠T D:=fun e↦ny (iv.symm.trans ((congrArg T e).trans inv))
  have loss:(Y∩X)×ˢ(T Y∩X)⊆Dm K Y (T Y)∩(O∪J):=by
   rw[←eq]
   unfold C M
   rw[if_neg h,if_pos badY]
   exact Bf (Finset.Subset.refl _) Bh
  have f:=On dis (one Y y D d ny) (one Y y _ td nt) (one _ ty D d t) (one _ ty _ td u)
   (Dl Y y).1 (Dl Y y).2 (Dl _ ty).1 (Dl _ ty).2 six'.2.1 loss
  have:=Dl D d
  have:=Dl _ td
  omega
 have strict: ∑ Y∈F,(C Y).card< ∑ Y∈F,(p Y+p (T Y)):=by
  apply Oo F T (fun Y↦(C Y).card) (fun Y↦p Y+p (T Y)) perm d
   (drop D d (.inl rfl) 0 (.inl rfl))
  intro Y y a
  obtain⟨b,c,e⟩:=excess Y y a
  exact⟨c,drop D d (.inl rfl) 1 (.inr ⟨rfl,e⟩),drop _ td (.inr rfl) 1 (.inr ⟨rfl,e⟩),
   fun Z z h↦unique Z z Y y (excess Z z h).1 b⟩
 have pay:F.biUnion V⊆budget:=by
  intro u hu
  obtain⟨Y,y,m⟩:=Bj.mp hu
  obtain⟨e,h⟩:=Bw.mp m
  refine fits Y y (Bw.mpr ⟨e,fun a↦h ?_⟩)
  have sub:O⊆X×ˢX:=Cp
   (Finset.product_subset_product BP BQ)
   (Finset.product_subset_product BQ BP)
  unfold M
  split
  ·exact a
  split
  ·exact Br.mpr ⟨sub a,BA _ a⟩
  exact sub a
 have sep:(F:Set _).PairwiseDisjoint V:=by
  intro Y y Z z ne
  apply AQ.mpr
  rintro⟨a,b⟩ e f
  obtain⟨m,q⟩:=Bw.mp e
  obtain⟨m',q'⟩:=Bw.mp f
  obtain⟨u,v,w⟩:=Rh.mp m
  obtain⟨s,t,_⟩:=Rh.mp m'
  have ax:a∈X:=by by_contra h;exact ne (Dj Y y Z z a u s h)
  have bx:b∈X:=by
   by_contra h
   have same:=Dj _ (perm Y y).1 _ (perm Z z).1 b v t h
   exact ne ((perm Y y).2.1.symm.trans ((congrArg T same).trans (perm Z z).2.1))
  have xx:(a,b)∈X×ˢX:=Bv.mpr ⟨ax,bx⟩
  have alt (U) (m:(a,b)∈Dm K U (T U)) (no:(a,b)∉M U) :
    good U∧(a,b)∈J∨bad U∧(a,b)∉J:=by
   by_cases h:good U
   ·refine Or.inl ⟨h,?_⟩
    obtain⟨l,r,_⟩:=Rh.mp m
    rcases h with rfl|rfl
    ·exact BA _ (Bv.mpr ⟨l,r⟩)
    rw[inv] at r
    exact BB _ (Bv.mpr ⟨l,r⟩)
   unfold M at no
   rw[if_neg h] at no
   split at no
   ·exact Or.inr ⟨by assumption,fun j↦no (Br.mpr ⟨xx,BB _ j⟩)⟩
   exact (no xx).elim
  have same:Z=T Y:=by
   rcases alt Y m q with⟨gy,j⟩|⟨gy,j⟩<;>rcases alt Z m' q' with⟨gz,k⟩|⟨gz,k⟩
   ·rcases gy with l|l<;>rcases gz with r|r
    ·exact (ne (l.trans r.symm)).elim
    ·rw[l,r]
    ·rw[l,r,inv]
    ·exact (ne (l.trans r.symm)).elim
   ·exact (k j).elim
   ·exact (j k).elim
   exact (unique Z z Y y gz gy).resolve_left ne.symm
  rw[same,(perm Y y).2.1] at t
  rw[same] at s
  exact w.ne (AC.mp (one Y y _ (perm Y y).1 (perm Y y).2.2.symm) _ (Br.mpr ⟨u,s⟩) _ (Br.mpr ⟨t,v⟩))
 have Dg:=AB pay
 rw[Al sep] at Dg
 have rearr (f:CM (Fin n)→ ℕ): ∑ Y∈F,f (T Y)= ∑ Y∈F,f Y :=
  BT (fun Y _↦T Y) (fun Y _↦T Y) (fun Y y↦(perm Y y).1)
   (fun Y y↦(perm Y y).1) (fun Y y↦(perm Y y).2.1) (fun Y y↦(perm Y y).2.1) (fun _ _↦rfl)
 have e (Y) (_:Y∈F):(V Y).card+(C Y).card=(Dm K Y (T Y)).card :=
  AI _ _
 have qQ:=BV (s₁:=F) rfl e
 have port:=BV (s₁:=F) rfl (fun Y y↦Gr (show 2≤ p Y from lo Y y))
 change ∑ Y∈F,(p Y-2)=3 at Ee
 rw[BS,rearr p] at strict
 rw[BS,Ee,BW,smul_eq_mul] at port
 rw[BS] at qQ
 change 3+F.card*2= ∑ Y∈F,p Y at port
 omega
end
end LI
namespace LI
section
open Zf Aa
variable {n:ℕ} [Ze n] {G H:CL (Fin n)}
 {A B X R Y Z:CM (Fin n)} {L:List (Za n)} {P:Za n}
lemma Oq {n:ℕ} [Ze n]
  (gen:Aa.CQ (Ad (n:=n))) {L:List (Za n)}
  {I:CM (CM (Fin n))} (sp:BasisFor L I) {A B N:CM (Fin n)}
  (left:Zc.CR I A) (right:Zc.CR I B)
  (hA:3≤(A∩N).card) (hB:3≤(B∩N).card)
  (DQ:Zd.CN Ad N≤ We L):A=B:=by
 have Di:=hA.trans (AB (Bh:A∩N⊆N))
 obtain⟨F,Dd,sub⟩:=Aa.Sj gen (PK sp) sp.2.1 Di
  (by rw[sp.2.2];exact DQ)
 have ha:A=F:=by
  by_contra ne
  have h:=Zc.Tz sp.2.1 left Dd ne
  have le:=AB (Finset.inter_subset_inter_left sub (s:=A))
  omega
 have hb:B=F:=by
  by_contra ne
  have h:=Zc.Tz sp.2.1 right Dd ne
  have le:=AB (Finset.inter_subset_inter_left sub (s:=B))
  omega
 exact ha.trans hb.symm
lemma Os (tr:CQ (Ad (n:=n))) {I:CM (CM (Fin n))} (sp:BasisFor L I)
  (CY: ∀X∈L,X.Ag G)
  (y:Zc.CR I Y)
  (z:Zc.CR I Z)
  (each: ∀D,Zc.CR I D →
   Zc.CR I (SL G D)∧SL G (SL G D)=D)
  {v} (vy:v∈Y) (vz:v∈Z) {N:CM (Fin n)}
  (all: ∀a,G.Adj a v→ a∈N) (aff:Zd.CN Ad N≤ We L):Y=Z:=by
 have meet {D} (d:Zc.CR I D) (h:v∈D) :
   3≤(SL G D∩N).card:=by
  obtain⟨U,u,l,w⟩:=PO tr sp d h
  obtain⟨i,_,rfl⟩:=Bm.mp w
  have right:=SN U (CY U u) l
  have hit (j) (ne:j≠i):U.Zj j∈SL G D∩N:=Br.mpr
   ⟨right (Bn _ (BC _)),all _ (CY U u i j ne.symm).symm⟩
  obtain⟨a,b,c,ab,ac,bc,ai,bi,ci,_⟩:=Vc i
  exact Cn.mpr ⟨_,hit a ai,_,hit b bi,_,hit c ci,U.Zj.injective.ne ab,
   U.Zj.injective.ne ac,U.Zj.injective.ne bc⟩
 have same:=Oq tr sp (each _ y).1 (each _ z).1 (meet y vy) (meet z vz) aff
 exact (each _ y).2.symm.trans ((congrArg (SL G) same).trans (each _ z).2)
lemma Ot (tr:CQ (Ad (n:=n))) {I:CM (CM (Fin n))} (sp:BasisFor L I)
  (y:Zc.CR I Y)
  (Zi: ∀Q∈L,Zb Q.Zi⊆R)
  (yr:Y⊆R) (xr:X⊆R) (big:1< X.card)
  (Dj: ∀Z,Zc.CR I Z→ ∀v∈Y,v∈Z→ v∉X→ Y=Z)
  (span:Zd.CN Ad R≤ We L⊔Zd.CN Ad X) :
  2≤(Y∩X).card:=by
 let V:=(R \ Y)∪X
 have xv:X⊆V:=BQ
 have le:We L≤ Zd.CN Ad Y⊔Zd.CN Ad V:=by
  apply Qu
  intro Q q
  obtain⟨Z,z,m⟩:=PL tr sp q
  rw[Za.CN,Sq]
  by_cases e:Y=Z
  ·subst Z
   exact (Zd.UX Ad m).trans le_sup_left
  refine (Zd.UX Ad ?_).trans le_sup_right
  intro v hv
  by_cases h:v∈X
  ·exact xv h
  have no:v∉Y:=fun p↦e (Dj Z z v p (m hv) h)
  exact BA _ (Bw.mpr ⟨Zi Q q hv,no⟩)
 have inc:=Cz (span.trans (sup_le le ((Zd.UX Ad xv).trans le_sup_right)))
 have ar:=WH (Zd.CN Ad Y) (Zd.CN Ad V)
 rw[WG] at inc
 obtain⟨a,ha,b,hb,ab⟩:=BI.mp big
 obtain⟨D,_,DS,eq⟩:=y.1
 have two:1< Y.card:=by unfold Zc.Tight at DS;rw[←eq,←DS];omega
 obtain⟨c,hc,d,hd,cd⟩:=BI.mp two
 rw[Zd.Tb ((Xb n).ne ab) (xr ha) (xr hb),
  Zd.Tb ((Xb n).ne cd) hc hd] at inc
 rw[Zd.Tb ((Xb n).ne ab) (xv ha) (xv hb)] at ar
 have eq:V=R \ Y∪Y∩X:=by
  ext v
  simp only[V,Bz,Bw,Br]
  have:v∈X→ v∈R:=fun h↦xr h
  tauto
 have h:=AM (R \ Y) (Y∩X)
 rw[←eq,AJ yr] at h
 have:=AB yr
 have:=AB xv
 omega
lemma Ou (tr:CQ (Ad (n:=n))) {I:CM (CM (Fin n))} (sp:BasisFor L I)
  (F:CM (CM (Fin n))) (mem: ∀Y,Y∈F↔Zc.CR I Y)
  (qg:Ak ℚ (We L)+5=R.card)
  (sub: ∀Y∈F,Y⊆R) (Eh: ∀v∈R,v∉X→ ∃Y∈F,v∈Y)
  (xr:X⊆R) (eight:X.card=8)
  (ext: ∀Y∈F,∀Z∈F,∀v∈Y,v∈Z→ v∉X→ Y=Z)
  (lo: ∀Y∈F,2≤(Y∩X).card) :
  (∑ Y∈F,((Y∩X).card-2))=3∧(∑ Y∈F,Y.card)+5=R.card+2*F.card:=by
 have CN:F.sup (Zd.CN Ad)=We L:=by
  refine le_antisymm (Fb (fun Y y↦(PN tr sp ((mem Y).mp y)).trans
   (RB _ _).1)) (Qu ?_)
  intro Q q
  obtain⟨Y,y,t⟩:=PL tr sp q
  rw[Za.CN,Sq]
  exact (Zd.UX _ t).trans (Bi ((mem Y).mpr y))
 have dim:=Sp (Xb n) tr (PK sp) sp.2.1 F (fun Y y↦(mem Y).mp y)
 rw[CN] at dim
 let U:=fun Y:CM (Fin n)↦Y \ X
 have eq:F.biUnion U=R \ X:=by
  ext v
  constructor
  ·intro h
   obtain⟨Y,y,m⟩:=Bj.mp h
   obtain⟨k,t⟩:=Bw.mp m
   exact Bw.mpr ⟨sub Y y k,t⟩
  ·intro h
   obtain⟨k,t⟩:=Bw.mp h
   obtain⟨Y,y,m⟩:=Eh v k t
   exact Bj.mpr ⟨Y,y,Bw.mpr ⟨m,t⟩⟩
 have dis:(F:Set _).PairwiseDisjoint U:=by
  intro Y y Z z ne
  apply AQ.mpr
  intro v m e
  obtain⟨k,t⟩:=Bw.mp m
  exact ne (ext Y y Z z v k (Bw.mp e).1 t)
 have e:=Al dis
 rw[eq] at e
 have extcnt:=AH xr
 have both (Y) (y:Y∈F) :
   Y.card-2=(U Y).card+((Y∩X).card-2):=by
  have a:=AI Y X
  have b:=lo Y y
  unfold U
  omega
 have p:=BV (s₁:=F) rfl both
 rw[BS,←e,←dim] at p
 have Di:=BV (s₁:=F) rfl (fun Y y↦Gr
  ((lo Y y).trans (AB Bg)))
 rw[BS,←dim,BW,smul_eq_mul] at Di
 change Ak ℚ (We L)+F.card*2= ∑ Y∈F,Y.card at Di
 rw[eight] at extcnt
 rw[p,←extcnt,Gg] at qg
 have eq:=Nat.add_left_cancel qg
 constructor
 ·exact Gk (show _+5=3+5 from eq)
 ·rw[←Di,←extcnt,p,Gg,Nat.add_right_comm]
  omega
lemma Ov (Ag:P.Ag H)
  :
  12≤(Dm H (Zb P.Zi) (Zb P.Zj)).card:=by
 let D:=(jd:CM (Fin 4)).offDiag
 let f:=fun q:Fin 4×Fin 4↦(P.Zi q.1,P.Zj q.2)
 have inj:Et f:=fun _ _ e↦jj (P.Zi.injective (congrArg jl e))
  (P.Zj.injective (congrArg jo e))
 have sub:D.image f⊆Dm H (Zb P.Zi) (Zb P.Zj):=by
  intro p h
  obtain⟨⟨i,j⟩,m,rfl⟩:=Bm.mp h
  exact Rh.mpr ⟨Bn _ (BC _),
   Bn _ (BC _),Ag i j (Bt.mp m).2.2⟩
 have:=AB sub
 rw[Ay D inj,show D.card=12 by simp[D,BH]] at this
 exact this
lemma Ow (ab:Disjoint A B) (ar:A⊆R) (br:B⊆R)
  (low:12≤(Dm H A B).card) :
  (Dm H R R \ (A×ˢB∪B×ˢA)).card+24≤(Dm H R R).card:=by
 have dis:Disjoint (Dm H A B) (Dm H B A):=by
  apply AQ.mpr
  rintro⟨x,y⟩ m k
  exact AQ.mp ab (Rh.mp m).1 (Rh.mp k).1
 have sub:Dm H A B∪Dm H B A⊆Dm H R R∩(A×ˢB∪B×ˢA):=by
  rintro⟨x,y⟩ h
  rcases Bz.mp h with m|m<;>obtain⟨a,b,c⟩:=Rh.mp m
  ·exact Br.mpr ⟨Rh.mpr ⟨ar a,br b,c⟩,BA _ (Bv.mpr ⟨a,b⟩)⟩
  ·exact Br.mpr ⟨Rh.mpr ⟨br a,ar b,c⟩,BB _ (Bv.mpr ⟨a,b⟩)⟩
 have le:=AB sub
 rw[AN dis,Oh H B A] at le
 have t:=AI (Dm H R R) (A×ˢB∪B×ˢA)
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G H:CL (Fin n)}
 {A B R:CM (Fin n)} {L:List (Za n)} {P:Za n}
lemma Ox (F:CM (CM (Fin n)))
  (Eh: ∀Q∈L,∃Y∈F,Zb Q.Zi⊆Y) :
  (∑ v,Ak ℚ (Wf L v)) ≤
   ∑ Y∈F,∑ v,Ak ℚ (Wf (Ru L Y) v):=by
 rw[BU]
 apply Cf
 intro v _
 let D:=fun Y↦Wf (Ru L Y) v
 have le:Wf L v≤ F.sup D:=by
  have aux (S:List (Za n)) (m:S⊆L):Wf S v≤ F.sup D:=by
   induction S with
   | nil => exact bot_le
   | cons Q S ih =>
    have q:=m (show Q∈Q::S from EI)
    obtain⟨Y,y,h⟩:=Eh Q q
    exact sup_le ((RW (Rv.mpr ⟨q,h⟩) v).trans (Bi (f:=D) y))
     (ih (fun _ a↦m (EH _ a)))
  exact aux L (by exact fun _ h↦h)
 refine (Cz le).trans ?_
 suffices aux: ∀U:CM (CM (Fin n)),Ak ℚ (U.sup D:qn n)≤ ∑ Y∈U,Ak ℚ (D Y) from aux F
 intro U
 induction U using EY with
 | empty => simp
 | @insert Y U h ih =>
  rw[Cl,Ce h]
  have:=CA (D Y) (U.sup D)
  omega
lemma Oy (F:CM (CM (Fin n)))
  (CY: ∀Q∈L,Q.Ag G)
  (Eh: ∀Q∈L,∃Y∈F,Zb Q.Zi⊆Y)
  (perm: ∀Y∈F,SL G Y∈F∧SL G (SL G Y)=Y) :
  2*(∑ Y∈F,Y.card)+(∑ v,Ak ℚ (Wf L v)) ≤
   ∑ Y∈F,(Dm G Y (SL G Y)).card:=by
 let T:=SL G
 have e:(∑ Y∈F,(T Y).card)= ∑ Y∈F,Y.card :=
  BT (fun Y _↦T Y) (fun Y _↦T Y) (fun Y y↦(perm Y y).1)
   (fun Y y↦(perm Y y).1) (fun Y y↦(perm Y y).2) (fun Y y↦(perm Y y).2) (fun _ _↦rfl)
 refine (Nat.add_le_add_left (Ox F Eh) _).trans ?_
 rw[←e,BD,←BS]
 apply Cf
 intro Y _
 have d:=Qj (R:=Y) (T:=T Y) CY
  (fun Q q↦SN Q (CY Q (Rv.mp q).1) (Rv.mp q).2) le_rfl rfl
 rw[Rj]
 rw[←d];omega
lemma Oz (F:CM (CM (Fin n))) {S:List (Za n)}
  (CY: ∀Q∈L,Q.Ag G)
  (Eh: ∀Q∈L,∃Y∈F,Zb Q.Zi⊆Y)
  (perm: ∀Y∈F,SL G Y∈F∧SL G (SL G Y)=Y)
  (Eo: ∀Q∈S,Q.Ag H) (list:Ru S R=P::P.CO::L)
  (sep: ∀i j,P.Zi i≠P.Zj j)
  (Zj: ∀Q∈Ru S R,Zb Q.Zj⊆R)
  (ports:R⊆SL H R) (zero: ∀v∈R,RG H S R v=0)
  (Di:(∑ Y∈F,Y.card)+5=R.card+2*F.card)
  (room:(Dm H R R \ (A×ˢB∪B×ˢA)).card+24≤(Dm H R R).card) :
  (Dm H R R \ (A×ˢB∪B×ˢA)).card+4*F.card+6 ≤
   ∑ Y∈F,(Dm G Y (SL G Y)).card:=by
 have e:=Oy F CY Eh perm
 have d:=Qj Eo Zj ports rfl
 rw[BZ zero,←Rj,list,WO P P.CO (fun i j↦(sep j i).symm)] at d
 have Dg (Q:Za n):(Aj L Q).card≤4:=by
  simpa using AD (Aj L Q)
 have x:=Dg P
 have y:=Dg P.CO
 omega
end
end LI
namespace LI
section
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
lemma OA (tr:Aa.CQ (Ad (n:=n)))
  {P:Za n} {S:List (Za n)} {B:CM (Fin n)}
  (h:Pl P P.CO S B)
  (Dk: ∀X∈P::P.CO::S,X.CO∈P::P.CO::S)
  (CY: ∀X∈P::P.CO::S,X.Ag G)
  (aff: ∀z:VI (-1) G,z.val.1∈(We (P::P.CO::S)).dualCoannihilator ∧
   z.val.2∈(We (P::P.CO::S)).dualCoannihilator)
  (sat: ∀v:Fin n,∀r:Row n,r∈Wh {u|G.Adj u v}→ Ui G r →
   r∈Wf (P::P.CO::S) v) :
  SL G B=B∧Qc (P::P.CO::S) B=Zf.qf G B B ∧
   ∀v∈B,RG G (P::P.CO::S) B v=0:=by
 have self:=Pv tr h CY aff sat
 let L:=P::P.CO::S
 obtain⟨_,_,_,_,_,_,span,cov,proj,_⟩:=h
 have head (X) (x:X∈Ru L B):Zb X.Zj⊆B :=
  self▸SN X (CY _ (Rv.mp x).1) (Rv.mp x).2
 have Eh (v) (hv:v∈B): ∃X∈Ru L B,v∈Zb X.Zj:=by
  obtain⟨X,x,e⟩:=cov v hv
  exact⟨X.CO,Rv.mpr ⟨Dk _ (Rv.mp x).1,head X x⟩,e⟩
 have zero (v) (hv:v∈B):RG G L B v=0:=by
  let N:=Zf.Rl G B v
  have low:Zd.CN Ad N≤ Wf (Ru L B) v:=by
   intro r hr
   have supp:r∈Wh {u|G.Adj u v}:=by
    intro f hf
    apply (CC _).mp hr
    exact Zd.UW.mpr ⟨0,0,fun x xN↦by simp[hf x (Zf.Rm.mp xN).2]⟩
   have m:r∈Zd.CN Ad B:=Zd.UX Ad
    (show N⊆B from fun _ x↦(Zf.Rm.mp x).1) hr
   have g:We (Ru L B)≤ We L:=(RB _ _).1
   exact proj v ⟨sat v r supp (Uj aff (g (span m))),m⟩
  have l:=Cz low
  obtain⟨a,ha,b,hb,ne,av,bv⟩:=SM.mp (show v∈SL G B by rwa [self])
  have an:a∈N:=Zf.Rm.mpr ⟨ha,av⟩
  have bn:b∈N:=Zf.Rm.mpr ⟨hb,bv⟩
  rw[Zd.Tb ((Xb n).ne ne) an bn] at l
  exact Gs l
 have En {x y} (d:Ai (Ru L B) x y):(Zf.qf G B B).Adj x y:=by
  obtain⟨X,m,i,j,ne,rfl,rfl⟩:=d
  exact Or.inl ⟨(Rv.mp m).2 (Bn _ (BC _)),
   head X m (Bn _ (BC _)),CY _ (Rv.mp m).1 i j ne⟩
 refine⟨self,le_antisymm (fun _ _ e↦e.2.elim En (fun d↦(En d).symm)) ?_,zero⟩
 intro x y e
 refine⟨e.ne,?_⟩
 exact e.imp (fun d↦Qm CY zero Eh d.1 d.2.1 d.2.2)
  (fun d↦Qm CY zero Eh d.1 d.2.1 d.2.2)
end
end LI
namespace LI
section
open Zf Aa
variable {n Zg:ℕ} [Ze n] {R:CM (Fin n)}
set_option maxHeartbeats 2200000 in
lemma OB (gen:Vt (Ad (n:=n))) (tr:CQ (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i j:Fin Zg)
  (reg:Od W i j) (cheap: ∀k< i,PV (Vi W k.castSucc) (W k).CP)
  (I F:CM (CM (Fin n))) :
  let S:=Vi W i.castSucc
  let L:=Ru S R
  let K:=qf (Zh i.castSucc) R R
  let T:=SL K
  let bad (Y):=role Y (T Y) (W j).CP=true
  Af S∨Projects S R→ StarSat K L→ BasisFor L I →
  (∀Y,Y∈F↔Zc.CR I Y) →
  (∀Q∈L,Q.Ag K)→(∀Q∈L,Q.CO∈L) →
  (∀Y∈F,T Y∈F∧T (T Y)=Y∧T Y≠Y) ∧
  (∀Y∈F,∀Z∈F,bad Y→ bad Z→ Y=Z∨Y=T Z) ∧
  (∀Y∈F,¬bad Y→ Few K Y∧Few K (T Y)):=by
 intro S L K T bad ctrl sat sp mem CY Dk
 have sub:L⊆S:=fun _ m↦(Rv.mp m).1
 have sep (Q) (q:Q∈L):=VS W i.castSucc Q (sub q)
 have each (Y) (y:Y∈F):T Y∈F∧T (T Y)=Y:=by
  have p:=PR tr sat (PE gen CY sep) CY Dk sp ((mem Y).mp y)
  exact⟨(mem _).mpr p.1,p.2⟩
 have CS (Y) (y:Y∈F):Y⊆R:=by
  intro v m
  obtain⟨Q,q,_,h⟩:=PO tr sp ((mem _).mp y) m
  exact (Rv.mp q).2 h
 have opp (Y) (y:Y∈F) (Q) (q:Q∈S) (l:Zb Q.Zi⊆Y) :
   Zb Q.CO.Zi⊆T Y :=
  SN Q (CY Q (Rv.mpr ⟨q,l.trans (CS _ y)⟩)) l
 have perm (Y) (y:Y∈F):T Y∈F∧T (T Y)=Y∧T Y≠Y:=by
  refine⟨(each Y y).1,(each Y y).2,fun e↦ ?_⟩
  have b:=(mem Y).mp y
  apply Oa gen tr sat CY sep sp b e
  apply Ob (CS Y y)
  rcases ctrl with ind|p
  ·exact PY _ (ind.filter _)
  apply PZ gen W i (PT tr p sp b) _ cheap
  exact fun Q q↦e▸opp Y y Q (Rv.mp q).1 (Rv.mp q).2
 have free (Y) (y:Y∈F) (no: ¬bad Y):Few K Y:=by
  apply Of (Z:=T Y) tr sat sp ((mem _).mp y) sub
  rcases ctrl with ind|p
  ·exact ind.filter _
  apply Oe W i j (PT tr p sp ((mem _).mp y))
   (PT tr p sp ((mem _).mp (each Y y).1)) _ no reg
  intro Q q h
  apply (role_iff _).mpr
  rcases (role_iff _).mp h with t|t
  ·exact Or.inr (opp Y y Q q t)
  exact Or.inl ((each Y y).2▸opp _ (each Y y).1 Q q t)
 refine⟨perm,?_,?_⟩
 ·intro Y y Z z h k
  have same (U V) (u:U∈F) (v:V∈F) (l:Zb (W j).CP.Zi⊆U)
    (r:Zb (W j).CP.Zi⊆V):U=V:=by
   by_contra ne
   have:=Zc.Tz sp.2.1 ((mem _).mp u) ((mem _).mp v) ne
   have m:=AB (BO l r)
   rw[SA] at m
   omega
  rcases (role_iff _).mp h with a|a<;>rcases (role_iff _).mp k with b|b
  ·exact Or.inl (same _ _ y z a b)
  ·exact Or.inr (same _ _ y (each _ z).1 a b)
  ·exact Or.inr ((each Y y).2.symm.trans (congrArg T (same _ _ (each _ y).1 z a b)))
  exact Or.inl ((each Y y).2.symm.trans ((congrArg T (same _ _ (each _ y).1 (each _ z).1 a b)).trans (each Z z).2))
 intro Y y h
 refine⟨free Y y h,free _ (each Y y).1 (fun e↦h ?_)⟩
 apply (role_iff _).mpr
 have a:=(role_iff _).mp e
 rw[(each Y y).2] at a
 exact a.symm
end
end LI
namespace LI
section
open Zf Aa
variable {n Zg:ℕ} [Ze n] {G H:CL (Fin n)}
 {R:CM (Fin n)} {S:List (Za n)}
set_option maxHeartbeats 3000000 in
lemma OC (gen:Vt (Ad (n:=n))) (tr:CQ (Ad (n:=n)))
  {Zh:Fin (Zg+1)→ CL (Fin n)}
  (U: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ)) (i j:Fin Zg)
  (reg:Od U i j) (cheap: ∀k< i,PV (Vi U k.castSucc) (U k).CP) :
  let G:=Zh i.castSucc
  let H:=Zh i.succ
  let W:=U i
  let S:=Vi U i.castSucc
  let J:=W.CP::W.CP.CO::S
  Af S∨Projects S R→ StarSat (qf G R R) (Ru S R) →
  (∀Q∈J,Q.Ag H) →
  Disjoint W.CP.CN (We S)→ Disjoint W.CP.CO.CN (We S) →
  Zb W.CP.Zi∪Zb W.CP.Zj⊆R →
  (∀Q∈Ru J R,Zb Q.Zj⊆R) →
  Zk (Ru J R)=R→ Zd.CN Ad R≤ We (Ru J R) →
  Ak ℚ (We (Ru S R))+5=R.card →
  (∀v∈R,RG H J R v=0)→ False:=by
 intro G H W S J ctrl sat CY dp dq xr Zj left span qg zero
 have old:=Vj U i.castSucc
 have Dk:=Vk U i.castSucc
 let P:=W.CP
 let A:=Zb P.Zi
 let B:=Zb P.Zj
 let X:=A∪B
 let K:=qf G R R
 let L:=Ru S R
 obtain⟨I,sp⟩:=PJ L
 let F:=jd.filter (fun Y↦Zc.CR I Y)
 let T:=SL K
 have mem (Y):Y∈F↔Zc.CR I Y:=by simp[F]
 change X⊆R at xr
 obtain⟨ar,br⟩:=Cq.mp xr
 have ab:Disjoint A B:=by
  apply AQ.mpr
  intro v a b
  obtain⟨i,_,e⟩:=Bm.mp a
  obtain⟨j,_,f⟩:=Bm.mp b
  exact W.Wv i j (e.trans f.symm)
 have eight:X.card=8:=by
  rw[show X=A∪B from rfl,AN ab]
  simp only[A,B,SA]
 have list:Ru J R=P::P.CO::L:=by
  simp[Ru,J,L,P,show Zb W.CP.Zi⊆R from ar,show Zb W.CP.CO.Zi⊆R from br]
 have sub (Q) (m:Q∈L):Q∈S:=(Rv.mp m).1
 have Zi (Q) (m:Q∈L):Zb Q.Zi⊆R:=(Rv.mp m).2
 have hd (Q) (m:Q∈L):Zb Q.Zj⊆R :=
  Zj Q (show Q∈Ru J R by rw[list];simp[m])
 have Dh (Q) (m:Q∈L):Q.CO∈L:=Rv.mpr ⟨Dk _ (sub _ m),hd Q m⟩
 have Ag (Q) (m:Q∈L):Q.Ag K:=fun i j e ↦
  Or.inl ⟨Zi Q m (Bn _ (BC i)),
   hd Q m (Bn _ (BC j)),old _ (sub Q m) i j e⟩
 obtain⟨perm,unique,free⟩:=OB gen tr U i j reg cheap I F ctrl sat sp mem Ag Dh
 have one (Y) (y:Y∈F) (Z) (z:Z∈F) :=
  Zc.Tz sp.2.1 ((mem _).mp y) ((mem _).mp z)
 have each (Y) (y:Zc.CR I Y):Zc.CR I (T Y)∧T (T Y)=Y :=
  ⟨(mem _).mp (perm Y ((mem Y).mpr y)).1,(perm Y ((mem Y).mpr y)).2.1⟩
 have CS (Y) (y:Y∈F):Y⊆R:=by
  intro v m
  obtain⟨Q,q,_,h⟩:=PO tr sp ((mem _).mp y) m
  exact Zi Q q h
 have point {v} (m:v∈R) (h:v∉X): ∃Q∈L,v∈Zb Q.Zi:=by
  obtain⟨Q,q,e⟩:=Dx.mp (show v∈Zk (Ru J R) by rw[left];exact m)
  rw[list,EG,EG] at q
  rcases q with rfl|rfl|q
  ·exact (h (BA _ e)).elim
  ·exact (h (BB _ e)).elim
  ·exact⟨Q,q,e⟩
 have Eh (v) (m:v∈R) (h:v∉X): ∃Y∈F,v∈Y:=by
  obtain⟨Q,q,e⟩:=point m h
  obtain⟨Y,y,l⟩:=PL tr sp q
  exact⟨Y,(mem _).mpr y,l e⟩
 have Dj (Y) (y:Y∈F) (Z) (z:Z∈F) (v) (vy:v∈Y) (vz:v∈Z) (no:v∉X):Y=Z:=by
  have vr:=CS Y y vy
  obtain⟨Q,q,e⟩:=point vr no
  have q':Q.CO∈Ru J R:=by rw[list];simp[Dh Q q]
  have ports:v∈SL H R:=SN Q.CO (CY _ (Rv.mp q').1)
   (hd Q q) e
  have eq:=RI CY ports (zero _ vr)
  have p:P.Dn v= ⊥ :=P.WN v (fun⟨i,h⟩↦no (BB _
   (Bm.mpr ⟨i,BC _,h⟩)))
  have f:P.CO.Dn v= ⊥ :=P.CO.WN v (fun⟨i,h⟩↦no (BA _
   (Bm.mpr ⟨i,BC _,h⟩)))
  change Wf (Ru J R) v=_ at eq
  rw[list,Wf,Wf,p,f,bot_sup_eq,bot_sup_eq] at eq
  apply Os tr sp Ag ((mem Y).mp y) ((mem Z).mp z) each vy vz (N:=Rl H R v)
  ·intro a h
   exact Rm.mpr ⟨h.elim (fun b↦b.1) (fun b↦b.2.1),W.DH (graph_le G R R h)⟩
  ·rw[←eq]
   exact Wg L v
 have low (Y) (y:Y∈F):2≤(Y∩X).card:=by
  apply Ot tr sp ((mem _).mp y) Zi (CS Y y) xr (by omega)
   (fun Z z↦Dj Y y Z ((mem Z).mpr z))
  refine span.trans ?_
  rw[list,We,We]
  have lift (Q:Za n) (h:Zb Q.Zi⊆X):Q.CN≤ Zd.CN Ad X:=by
   rw[Za.CN,Sq]
   exact Zd.UX _ h
  exact sup_le ((lift P BP).trans le_sup_right)
   (sup_le ((lift P.CO BQ).trans le_sup_right) le_sup_left)
 have Dl (Y) (y:Y∈F):(Y∩A).card≤2∧(Y∩B).card≤2:=by
  have le:Zd.CN Ad Y≤ We S :=
   (PN tr sp ((mem _).mp y)).trans ((RB _ _).1.trans (RB _ _).1)
  have Dg (Q:Za n) (d:Disjoint Q.CN (We S)) :
    (Y∩Zb Q.Zi).card≤2:=by
   by_contra! big
   rw[Za.CN,Sq] at d
   exact big.ne (Qb big.le (d.symm.mono_left le)).1.symm
  exact⟨Dg P dp,Dg P.CO dq⟩
 obtain⟨ports,qQ⟩:=Ou tr sp F mem qg CS Eh xr eight Dj low
 have room:=Ow ab ar br (Ov (P:=P) (CY _ EI))
 have rp:R⊆SL H R:=by
  intro v m
  obtain⟨Q,q,e⟩:=Dx.mp (show v∈Zk (Ru J R) by rw[left];exact m)
  exact SN Q.CO (fun i j a↦(CY _ (Rv.mp q).1 j i a.symm).symm)
   (Zj Q q) e
 have cov (Q) (q:Q∈L): ∃Y∈F,Zb Q.Zi⊆Y:=by
  obtain⟨Y,y,h⟩:=PL tr sp q
  exact⟨Y,(mem _).mpr y,h⟩
 have Ea:=Oz F Ag cov (fun Y y↦⟨(perm Y y).1,(perm Y y).2.1⟩)
  CY list W.Wv Zj rp zero qQ room
 apply Op F T perm one _ unique free Dj ab Dl low ports _ Ea
 intro Y y
 rintro⟨a,b⟩ h
 obtain⟨e,no⟩:=Bw.mp h
 obtain⟨u,v,w⟩:=Rh.mp e
 exact Bw.mpr ⟨Rh.mpr ⟨CS Y y u,CS _ (perm Y y).1 v,
  W.DH (graph_le G R R w)⟩,no⟩
end
end LI
namespace LI
section
variable {n Zg:ℕ} [Ze n]
set_option maxHeartbeats 2500000 in
lemma mixed_excluded (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) (tr:Aa.CQ (Ad (n:=n)))
  (Zh:Fin (Zg+1)→ CL (Fin n)) (ending:Zh (jy Zg)= ⊤)
  (step: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4) (res:n % 4=2) (i j:Fin Zg) :
  let S (l:Fin (Zg+1)):=Vi W l
  let e (l:Fin Zg):=UH (W l) (S l.castSucc) (Vj W l.castSucc)
   (fun z↦VU gen W l.castSucc ⟨(z.val,-z.val),Ul z⟩)
  (e i).Eb=1→(e i).drop=3→(e j).Eb=0→(e j).drop=1→(e j).Aj=2 →
  (∀k,k≠i→ k≠j→(e k).drop=4*(e k).Eb∧(e k).DP=0)→ False:=by
 intro S e gi di gj dj pj reg
 let b (l:Fin (Zg+1)):=Ak ℚ (VI (-1) (Zh l))
 have Eb (l:Fin Zg):(e l).Eb=b l.castSucc-b l.succ:=rfl
 have start:=Rt hn gen ending step W defect res
 have DU (l:Fin Zg) (hl:l< min i j) :
   b l.succ< b l.castSucc∧(e l).drop=4:=by
  induction l using WellFoundedLT.induction with
  | ind l ih =>
   obtain⟨a,c⟩:=reg l (lt_of_lt_of_le hl (min_le_left _ _)).ne (lt_of_lt_of_le hl (min_le_right _ _)).ne
   have good:(e l).Eb≠0:=by
    intro zero
    have d:(e l).drop=0:=by rw[a,zero,mul_zero]
    unfold Ds.Event.DP at c
    have piv:(e l).Aj=0:=by omega
    have ind:=(Qa W l.castSucc start (fun k h ↦
     ih k (FW.mp h) ((FW.mp h).trans hl))).1
    let P:=(W l).CP
    let U:=S l.castSucc
    change ((Aj U P).erase 1).card+((Aj U P.CO).erase 0).card=0 at piv
    obtain⟨x,h,no⟩:=RX (W l) ind (Vk W l.castSucc)
     (Vj W l.castSucc) (Vh U P 1 (by omega))
    exact no (Vh U P.CO 0 (by omega) x h)
   have DX:=(e l).gain_le
   have eq:=Eb l
   omega
 obtain⟨ind,CY⟩:=Qa W (min i j).castSucc start
  (fun l h↦DU l (FW.mp h))
 have tie:b j.succ=b j.castSucc:=by
  have le:b j.succ≤ b j.castSucc:=(VO (by norm_num:(-1:ℚ)* -1=1) (W j)).1
  rw[Eb] at gj
  omega
 obtain⟨E,DX,virtual⟩:=UL hn gen Zh ending step W defect j tie pj
 have g:b i.succ< b i.castSucc:=by rw[Eb] at gi;omega
 let D:=We (S i.castSucc)
 let P:=(W i).CP
 have big: ¬(Ah D P.CN≤1∨Ah D P.CO.CN≤1):=by
  intro Dl
  have eq:=Ub (W i) D
   (fun z↦VU gen W _ ⟨(z.val,-z.val),Ul z⟩) Dl
  unfold b at g
  rw[eq] at g
  exact (lt_irrefl _ g)
 have qg (X:Za n) (h: ¬Ah D X.CN≤1):Disjoint X.CN D:=by
  have Dg:=WH D X.CN
  have two:Ak ℚ X.CN=2:=XY _
  exact Vg _ _ (by omega)
 have dp:=qg P (not_or.mp big).1
 have dq:=qg P.CO (not_or.mp big).2
 have done: ∀X∈P::P.CO::S i.castSucc,X.Ag (Zh i.succ):=by
  have all:=Vj W i.succ
  simpa only[P,S,Vi,FY] using all
 have loc:=Pp tr (S:=S i.castSucc) P P.CO dp dq di
 have regular:Od W i j:=by
  intro k ki kj
  obtain⟨d,c⟩:=reg k ki.ne kj
  change (e k).drop=4∨(e k).Aj=0
  unfold Ds.Event.DP at c
  have:=(e k).gain_le
  omega
 have cheap (k) (ki:k< i):PV (S k.castSucc) (W k).CP:=by
  change 4≤(e k).drop∨(e k).Aj≤2∧(e k).Aj≤2*(e k).drop
  by_cases kj:k=j
  ·subst k;omega
  have m:(e k).drop=4∨(e k).Aj=0:=regular k ki kj
  omega
 obtain⟨B,h⟩:=loc
 have eql:Vi W i.succ=P::P.CO::S i.castSucc:=by simp[P,S,Vi]
 have Dk:=Vk W i.succ
 rw[eql] at Dk
 have aff (z:VI (-1) (Zh i.succ)):=VU gen W i.succ ⟨(z.val,-z.val),Ul z⟩
 simp only[eql] at aff
 have ne:i≠j:=by rintro rfl;omega
 rcases lt_or_gt_of_ne ne with lt|lt
 ·rw[min_eq_left lt.le] at ind CY
  have Eo:=Rs (W i) CY g
  let R:=B∩SL (Zh i.succ) B
  have core:PC (Zh i.succ) P (S i.castSucc) R:=by
   refine PD tr h Dk done aff ?_ DX ind (W i).Wv dp dq di Eo ?_
   ·intro v ev
    simpa only[eql] using virtual i.succ v (Or.inr ev)
   ·rw[←eql]
    exact fun U↦PA W i.succ (R:=U)
  have sat:=PI gen (W i) done (Vj W i.castSucc)
   (VS W i.castSucc) g core
  obtain⟨u,Zj,left,span,_,⟨k,hk,sz⟩,zero,_⟩:=core
  apply OC gen tr W i j regular cheap (Or.inl ind) sat done dp dq u Zj left span.ge _ zero
  obtain⟨l,r⟩:=Cq.mp u
  have list:Ru (P::P.CO::S i.castSucc) R=P::P.CO::Ru (S i.castSucc) R:=by
   simp[Ru,l,show Zb P.CO.Zi⊆R from r]
  change (Ru (P::P.CO::S i.castSucc) R).length=2*k at hk
  rw[list,EC,EC] at hk
  have ii:Af (Ru (S i.castSucc) R):=ind.filter _
  change Ak ℚ (We (Ru (S i.castSucc) R))+5=R.card
  rw[ii.qg]
  omega
 ·have v:=fun u↦virtual i.succ u (Or.inl (Fin.succ_le_succ_iff.mpr lt.le))
  simp only[eql] at v
  obtain⟨self,_,zero⟩:=OA tr h Dk done aff v
  obtain⟨A,sub,sp,eq,b',u,span,cov,_,sz⟩:=h
  let L:=P::P.CO::S i.castSucc
  have a:BasisFor L A:=⟨sub,sp,eq⟩
  have s:S i.castSucc⊆L:=fun _ m↦EH _ (EH _ m)
  have p:Projects (S i.castSucc) B:=fun U m↦PP (U:=U) tr a b' (fun _ x↦s (m x))
  have sat:StarSat (Zh i.castSucc) (S i.castSucc):=fun w↦virtual i.castSucc w (Or.inl lt)
  have Zj (Q) (m:Q∈Ru L B):Zb Q.Zj⊆B :=
   self▸SN Q (done _ (Rv.mp m).1) (Rv.mp m).2
  have left:Zk (Ru L B)=B:=by
   ext w
   refine⟨fun m↦ ?_,fun m↦Dx.mpr (cov w m)⟩
   obtain⟨Q,q,t⟩:=Dx.mp m
   exact (Rv.mp q).2 t
  exact OC gen tr W i j regular cheap (Or.inr p) (PQ tr a b' s sat)
   done dp dq u Zj left span sz.symm zero
end
end LI
namespace LI
section
open Zf Aa
variable {n:ℕ} [Ze n] {G:CL (Fin n)} {L S:List (Za n)}
def OD (L:List (Za n)) :=
 (∀P∈L,P.CO∈L)∧(Zk L).card=2*L.length+2
def OE (L:List (Za n)) :=
 OD L∧ ¬qd (Qh L) ∧
  ∀f:Za n→ Bool,(L.filter f).length< L.length →
   OD (L.filter f)→ qd (Qh (L.filter f))
lemma OF (h:OD L) (no: ¬qd (Qh L)) :
  ∃f:Za n→ Bool,OE (L.filter f):=by
 let P (k:ℕ):= ∃f:Za n→ Bool,(L.filter f).length=k ∧
  OD (L.filter f)∧ ¬qd (Qh (L.filter f))
 have some: ∃k,P k:=⟨L.length,fun _↦true,by simp,by simpa using h,by simpa using no⟩
 obtain⟨f,len,t,bad⟩:=Nat.find_spec some
 refine⟨f,t,bad,fun g lt DS↦ ?_⟩
 by_contra fail
 rw[len] at lt
 apply Nat.find_min some lt
 rw[EA] at DS fail ⊢
 exact⟨_,rfl,DS,fail⟩
lemma OG (Dk: ∀P∈L,P.CO∈L)
  {x y} (e:(Qh L).Adj x y):x∈Zk L:=by
 rcases Bz.mp (QT e) with m|m
 ·exact m
 obtain⟨Q,q,h⟩:=QF.mp m
 exact Dx.mpr ⟨Q.CO,Dk Q q,h⟩
lemma OH (tr:CQ (Ad (n:=n))) (ind:Af L) (ne:L≠[]) :
  2*L.length+2≤(Zc.CS (Su L)).card ∧
  Zc.CS (Su L)⊆Zk L:=by
 obtain⟨sp,s⟩:=SC tr L ind.qg
 have pos:=List.length_pos_iff.mpr ne
 constructor
 ·rw[←s]
  exact sp _ (Finset.Subset.refl _) (AF.mp (by omega))
 intro v m
 obtain⟨d,q,r⟩:=Bj.mp m
 obtain⟨Q,h,t⟩:=Sx.mp q
 exact Dx.mpr ⟨Q,h,Sy t r⟩
set_option maxHeartbeats 1500000 in
lemma OI (gen:Vt (Ad (n:=n))) (tr:CQ (Ad (n:=n)))
  (ind:Af L) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) (Qh L))+(Qh L).edgeSet.ncard=2*n)
  (DS:OD L) :
  (Qh L).edgeSet.ncard+1=2*(Zk L).card ∧
   (¬El L→ qd (Qh L)):=by
 obtain⟨Dk,sz⟩:=DS
 have ne:L≠[]:=by
  rintro rfl
  simp[Zk] at sz
 let B:=Zk L
 let K:=Qh L
 obtain⟨low,sub⟩:=OH tr ind ne
 have eq:Zc.CS (Su L)=B:=AS sub (sz.le.trans low)
 have b:Zc.CR (Su L) B:=by
  refine⟨⟨_,Finset.Subset.refl _,?_,eq⟩,?_⟩
  ·unfold Zc.Tight
   rw[eq,(SC tr L ind.qg).2]
   exact sz.symm
  rintro T ⟨A,m,_,rfl⟩ h
  exact Finset.Subset.antisymm h ((Zc.Tl m).trans sub)
 have CY (P) (p:P∈L):P.Ag K :=
  fun i j e↦⟨sep P p i j,Or.inl ⟨P,p,i,j,e,rfl,rfl⟩⟩
 have left (P) (p:P∈L):Zb P.Zi⊆B:=fun _ h↦Dx.mpr ⟨P,p,h⟩
 have self:SL K B=B:=by
  apply Finset.Subset.antisymm
  ·intro v m
   obtain⟨a,_,_,_,_,e,_⟩:=SM.mp m
   exact OG Dk e.symm
  intro v m
  obtain⟨P,p,h⟩:=Dx.mp m
  exact SN P.CO (CY _ (Dk P p)) (left _ (Dk P p)) h
 have same:Ru L B=L:=List.filter_eq_self.mpr (fun P p↦decide_eq_true (left P p))
 have graphEq:qf K B B=K:=le_antisymm (graph_le _ _ _) (fun _ _ e ↦
  Or.inl ⟨OG Dk e,OG Dk e.symm,e⟩)
 obtain⟨w,c⟩:=Qd gen tr ind CY sep Dk qa b self
 rw[w,graphEq] at c
 refine⟨c,fun few↦ ?_⟩
 rw[←same] at few
 have a:=Pj gen tr ind CY sep Dk qa b self few
 rwa [graphEq] at a
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {L M:List (Za n)} {Q:Za n}
set_option maxHeartbeats 1600000 in
lemma OJ (ind:Af L) (dis: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (Dh: ∀P∈L,P.CO∈L) (ord:Qq Q M) (sub:M⊆L)
  (K:CL (Fin n)) (D:CM (Fin n)) (base:qd K)
  (supp: ∀ ⦃x y⦄,K.Adj x y→ x∈D)
  (Di:(D∩(Zk M∪Zl M)).card+(Zk M∩Zl M).card=4)
  (split:(Zk M∩Zl M).card≤2)
  (budget:(K⊔Qh M).edgeSet.ncard≤ K.edgeSet.ncard+4*(M.length+M.length)) :
  qd (K⊔Qh M):=by
 let X:=D∩(Zk M∪Zl M)
 let G:=K⊓Qh M
 have vertex {x y:Fin n} (e:G.Adj x y):x∈X:=Br.mpr ⟨supp e.1,QT e.2⟩
 have w:=Set.ncard_union_add_ncard_inter K.edgeSet (Qh M).edgeSet
 rw[←SimpleGraph.edgeSet_inf,←Fn] at w
 have need:4≤ G.edgeSet.ncard+(Zk M∩Zl M).card.choose 2:=by
  have a:=QS ind dis sub ord
  have b:=ord.roles
  unfold G
  omega
 change X.card+(Zk M∩Zl M).card=4 at Di
 have hi:G.edgeSet.ncard≤ X.card.choose 2:=by
  rw[←Fj,FH]
  refine le_trans (AB ?_) (Ro G X)
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
   intro m
   have t:G.Adj x y:=Fr.mp m
   exact Ri.mpr ⟨t,vertex t,vertex t.symm⟩
 have zero:(Zk M∩Zl M).card=0:=by
  by_contra no
  have cases:(Zk M∩Zl M).card=1∨(Zk M∩Zl M).card=2:=by omega
  rcases cases with h|h
  ·rw[show X.card=3 by omega,show jz 3 2=3 by decide] at hi
   rw[h,show jz 1 2=0 by decide] at need
   omega
  ·rw[show X.card=2 by omega,show jz 2 2=1 by decide] at hi
   rw[h,show jz 2 2=1 by decide] at need
   omega
 rw[zero,show jz 0 2=0 by decide,add_zero] at need
 let A:=X∩Zk M
 let B:=X∩Zl M
 have Eh:G≤ qf G A B:=by
  intro x y e
  rcases e.2.2 with h|h
  ·exact Or.inl ⟨Br.mpr ⟨vertex e,(Qn h).1⟩,
    Br.mpr ⟨vertex e.symm,(Qn h).2⟩,e⟩
  ·exact Or.inr ⟨Br.mpr ⟨vertex e.symm,(Qn h).1⟩,
    Br.mpr ⟨vertex e,(Qn h).2⟩,e.symm⟩
 have upper:=FK (Fm Eh)
 rw[Rk] at upper
 have prod:(edges G A B).card≤ A.card*B.card:=by
  rw[←AG]
  have sub:Dm G A B⊆A×ˢB:=by
   rintro⟨x,y⟩ e
   exact Bv.mpr ⟨(Rh.mp e).1,(Rh.mp e).2.1⟩
  exact le_trans Ax (AB sub)
 have Dg:A.card+B.card≤4:=by
  have eq:=AL A B
  have u:=AB (show A∪B⊆X from
   Cp Bg Bg)
  have v:=AB (show A∩B⊆Zk M∩Zl M from
   Bf Bh Bh)
  omega
 have fin: ∀i j:Fin 5,i.val+j.val≤4→4≤ i.val*j.val→ i.val=2∧j.val=2:=by decide
 obtain⟨ca,cb⟩:=fin ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ Dg (need.trans (upper.trans prod))
 change A.card=2 at ca
 change B.card=2 at cb
 have sq:QH G A B:=by
  by_contra no
  have:=(QI ca.le cb.le no).1
  omega
 obtain⟨P,p,dart⟩:=QL ord ca cb (fun x hx y hy ↦
  QM (G:=G) (by omega) (fun _ _ e↦e.2.2) (sq.2.2 x hx y hy)
   (Br.mp hx).2 (Br.mp hy).2)
 obtain⟨W,o,u,v⟩:=QA ind Dh sub ord.Er p
 rw[show Qh M=Qh W from le_antisymm (QZ v) (QZ u)]
 refine Pb base o u (AP.mpr (At.mp zero)) ca cb
  (fun x hx y hy↦⟨dart x hx y hy,(sq.2.2 x hx y hy).1⟩) ?_
 intro x y e
 exact⟨fun h↦Br.mpr ⟨Br.mpr ⟨supp e,BA _ h⟩,h⟩,
  fun h↦Br.mpr ⟨Br.mpr ⟨supp e,BB _ h⟩,h⟩⟩
end
end LI
namespace LI
section
open Zf Aa
variable {n:ℕ} [Ze n] {L:List (Za n)}
def NoPeel (L:List (Za n)) :=
 ∀c:Za n→ Bool,
  let B:=L.filter c
  let A:=L.filter (fun X↦ !(c X))
  (∃P,P∈A)→(∃P,P∈B)→(∀X∈A,X.CO∈A)→(∀X∈B,X.CO∈B) →
  Ek A→2*B.length+3≤(Zk B).card
set_option maxHeartbeats 1600000 in
lemma no_peel (gen:Vt (Ad (n:=n))) (tr:CQ (Ad (n:=n)))
  (ind:Af L) (sep: ∀P∈L,∀i j,P.Zi i≠P.Zj j)
  (qa:Ak ℚ (VI (-1) (Qh L))+(Qh L).edgeSet.ncard=2*n)
  (minL:OE L):NoPeel L:=by
 intro c B A na nb pa pb ca
 have sa:A⊆L:=fun _ x↦(EJ.mp x).1
 have sb:B⊆L:=fun _ x↦(EJ.mp x).1
 obtain⟨F,M,o,_,len,inc,la,ga⟩:=Pg (ind.filter _) pa (fun X x↦sep X (sa x)) na ca
 change A.length=M.length+M.length at len
 have Eh (X) (x:X∈L):X∈B∨X∈A:=by
  cases e:c X<;>simp[A,B,x,e]
 have lengths:B.length+A.length=L.length:=by
  have aux (U:List (Za n)) :
    (U.filter c).length+(U.filter (fun X↦ !(c X))).length=U.length:=by
   induction U with
   | nil => simp
   | cons X U ih => cases e:c X<;>simp[e]<;>omega
  exact aux L
 have qf:Qh L=Qh B⊔Qh M:=by
  rw[←ga]
  refine le_antisymm ?_ (sup_le (QZ sb) (QZ sa))
  have go {x y} (d:Ai L x y) (ne:x≠y):(Qh B⊔Qh A).Adj x y:=by
   obtain⟨X,h,t⟩:=d
   exact (Eh X h).imp (fun a↦⟨ne,Or.inl ⟨X,a,t⟩⟩) (fun b↦⟨ne,Or.inl ⟨X,b,t⟩⟩)
  exact fun _ _ e↦e.2.elim (fun d↦go d e.1) (fun d↦(go d e.1.symm).symm)
 have sets:Zk L=Zk B∪(Zk M∪Zl M):=by
  rw[←la]
  ext x
  rw[Bz]
  constructor
  ·intro h
   obtain⟨X,t,d⟩:=Dx.mp h
   exact (Eh X t).imp (fun a↦Dx.mpr ⟨X,a,d⟩) (fun b↦Dx.mpr ⟨X,b,d⟩)
  ·rintro (h|h)
   ·obtain⟨X,t,d⟩:=Dx.mp h
    exact Dx.mpr ⟨X,sb t,d⟩
   ·obtain⟨X,t,d⟩:=Dx.mp h
    exact Dx.mpr ⟨X,sa t,d⟩
 have big (S:List (Za n)) (ne: ∃P,P∈S) (ii:Af S) :
   2*S.length+2≤(Zk S).card:=by
  obtain⟨P,p⟩:=ne
  obtain⟨h,u⟩:=OH tr ii (List.ne_nil_of_mem p)
  exact h.trans (AB u)
 have b:=big B nb (ind.filter _)
 by_contra! short
 have sz:=minL.1.2
 have DS:OD B:=⟨pb,by omega⟩
 have cnt:=(OI gen tr ind sep qa minL.1).1
 have cnt':=(OI gen tr (L:=B) (ind.filter _) (fun Q m↦sep Q (sb m))
  (Rr (QZ sb) qa) DS).1
 have lt:B.length< L.length:=by
  obtain⟨P,p⟩:=na
  have:=List.length_pos_iff.mpr (List.ne_nil_of_mem p)
  omega
 have bh:qd (Qh B):=minL.2.2 c lt DS
 have a:=big A na (ind.filter _)
 rw[la] at a
 have m:=o.roles
 have t:=AL (Zk M) (Zl M)
 have u:=AL (Zk B) (Zk M∪Zl M)
 rw[←sets] at u
 apply minL.2.1
 rw[qf]
 have aux:M⊆L:=by
  exact fun _ p↦sa (inc (EE _ p))
 apply OJ ind sep minL.1.1 o aux _ (Zk B) bh (fun _ _ e↦OG pb e)
 ·omega
 ·omega
 rw[←qf]
 omega
end
end LI
namespace LI
section
open Zf Aa
variable {n:ℕ} [Ze n] {G:CL (Fin n)} {S:List (Za n)}
def OK (L:List (Za n)) :=
 OE L∧Af L∧(∀P∈L,∀i j,P.Zi i≠P.Zj j) ∧
  Ak ℚ (VI (-1) (Qh L))+(Qh L).edgeSet.ncard=2*n ∧
  (Qh L).edgeSet.ncard+1=2*(Zk L).card∧El L∧NoPeel L
set_option maxHeartbeats 1100000 in
lemma OL (gen:Vt (Ad (n:=n))) (tr:CQ (Ad (n:=n)))
  (ind:Af S) (CY: ∀P∈S,P.Ag G)
  (sep: ∀P∈S,∀i j,P.Zi i≠P.Zj j) (Dk: ∀P∈S,P.CO∈S)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  {B:CM (Fin n)} (b:Zc.CR (Su S) B) (self:SL G B=B)
  (no: ¬qd (qf G B B)) :
  ∃f:Za n→ Bool,OK (S.filter f):=by
 let U:=Ru S B
 have old (P) (p:P∈U):=Rv.mp p
 have DS:OD U:=by
  have sp:=(SC tr S ind.qg).1
  have left:Zk U=B:=by
   ext v
   constructor
   ·intro h
    obtain⟨X,x,m⟩:=Dx.mp h
    exact (old X x).2 m
   intro h
   obtain⟨X,x,u,m⟩:=RQ tr sp b h
   exact Dx.mpr ⟨X,Rv.mpr ⟨x,u⟩,m⟩
  exact⟨fun P p↦Rv.mpr ⟨Dk P (old P p).1,self ▸
   SN P (CY P (old P p).1) (old P p).2⟩,
   (show (Zk U).card=2*U.length+2 by rw[left];exact SF tr S ind.qg b)⟩
 have eq:Qh U=qf G B B:=(Qd gen tr ind CY sep Dk qa b self).1
 obtain⟨g,m⟩:=OF DS (fun h↦no (eq▸h))
 let L:=U.filter g
 have ii:Af L:=(ind.filter _).filter _
 have se (P) (p:P∈L):=sep P (old P (EJ.mp p).1).1
 have le:Qh L≤ G:=(QZ (show L⊆U from fun _ x↦(EJ.mp x).1)).trans
  (eq.le.trans (graph_le G B B))
 have qg:=Rr le qa
 obtain⟨Ee,few⟩:=OI gen tr ii se qg m.1
 have a:OK L:=⟨m,ii,se,qg,Ee,by by_contra h;exact m.2.1 (few h),no_peel gen tr ii se qg m⟩
 unfold L U Ru at a
 rw[EA] at a
 exact⟨_,a⟩
end
end LI
namespace LI
section
open Zf Dp
variable {n:ℕ} {G:CL (Fin n)} {R T:CM (Fin n)}
lemma OM [Ze n]
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (r:1< R.card) (t:1< T.card) (DX:(R∩T).card≤2) :
  (Dm G R T).card+4≤2*(R.card+T.card):=by
 let E:=fun x y↦x∈R∧y∈T
 obtain⟨a,ha,b,hb,ne⟩:=BI.mp r
 obtain⟨x,hx,y,hy,xy⟩:=BI.mp t
 have fit (w) (h:w∈Rc Ad E): ∃M:Ac.CV ℚ,∀v∈R,w v=M.eval (Ad v):=by
  obtain⟨M,p,q⟩:=Ac.Zq ((Xb n).ne xy) (w x) (w y)
  refine⟨M.Zn (-1),fun v hv↦ ?_⟩
  apply Ac.Zs M (-1) _ _ _ _ ((Xb n).ne xy)
  ·rw[p]
   linear_combination Rd.mp h v x ⟨hv,hx⟩
  ·rw[q]
   linear_combination Rd.mp h v y ⟨hv,hy⟩
 have dim:=Rg Ad (Xb n) E R T r (fun _ _ h↦h)
  (fun z hz↦⟨a,b,ne,⟨ha,hz⟩,⟨hb,hz⟩⟩) fit
 have le:Rc Ad E≤ Rc Ad (between G R T) :=
  fun _ h↦Rd.mpr fun v u e↦Rd.mp h v u ⟨e.1,e.2.1⟩
 have qg:=Cz le
 rw[dim,FO,←(Ry G R T).finrank_eq] at qg
 have c:=Rr (graph_le G R T) qa
 rw[Rk] at c
 have u:=AL R T
 have i:=Ro G (R∩T)
 rw[Rj]
 have aux: ∀j:Fin 3,j.val.choose 2+4≤ SW j.val+2*j.val:=by decide
 have d:=aux ⟨_,Gn DX⟩
 dsimp only at d
 omega
def qR (S:List (Za n)):CM (Fin n×Fin n):=by
 exact jd.filter fun p↦Ai S p.1 p.2
lemma ON {p:Fin n×Fin n} {S:List (Za n)} :
  p∈qR S↔Ai S p.1 p.2:=by
 simp[qR]
lemma one_lift (P:Za n):(qR [P]).card=12:=by
 let f:=fun p:Fin 4×Fin 4↦(P.Zi p.1,P.Zj p.2)
 have inj:Et f:=fun _ _ e↦jj (P.Zi.injective (congrArg jl e))
  (P.Zj.injective (congrArg jo e))
 have eq:qR [P]=(jd:CM (Fin 4)).offDiag.image f:=by
  ext ⟨x,y⟩
  simp[ON,Ai,Dc,f]
 rw[eq,Ay _ inj]
 decide
lemma OO (S M:List (Za n)) :
  qR S∩qR M⊆(Zk S∩Zk M)×ˢ(Zl S∩Zl M):=by
 intro p h
 obtain⟨s,m⟩:=Br.mp h
 obtain⟨x,y⟩:=Qn (ON.mp s)
 obtain⟨a,b⟩:=Qn (ON.mp m)
 exact Bv.mpr ⟨Br.mpr ⟨x,a⟩,Br.mpr ⟨y,b⟩⟩
lemma OP {F:Za n} {S:List (Za n)} (o:Qq F S) :
  (qR S).card=8*S.length+4:=by
 induction o with
 | root => exact one_lift _
 | @step P S _ j ih =>
  have eq:qR (P::S)=qR [P]∪qR S:=by
   ext p
   simp[ON,Ai]
  have a:=OO [P] S
  simp only[Zk,Zl,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
   Finset.union_empty] at a
  have c:=AB a
  change _≤((Zb P.Zi∩Zk S)×ˢ(Zb P.Zj∩Zl S)).card at c
  rw[AG,j.1,j.2.1] at c
  have b:=AL (qR [P]) (qR S)
  rw[eq,EC]
  have l:=one_lift P
  have rev:(Zb P.Zi∩Zk S)×ˢ(Zb P.Zj∩Zl S) ⊆
    qR [P]∩qR S:=by
   intro p m
   obtain⟨h,t⟩:=Bv.mp m
   obtain⟨d,e⟩:=j.2.2 _ h _ t
   exact Br.mpr ⟨ON.mpr ⟨P,List.mem_singleton_self _,d⟩,ON.mpr e⟩
  have k:=AB rev
  rw[AG,j.1,j.2.1] at k
  omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} [Ze n] {G:CL (Fin n)}
  {S M L:List (Za n)} {F Q:Za n}
lemma OQ {R T:CM (Fin n)} (s:S⊆L) (CY: ∀P∈L,P.Ag G)
  (ls:Zk S⊆R) (rs:Zl S⊆T):qR S⊆Dm G R T:=by
 intro p h
 have d:=ON.mp h
 obtain⟨x,y⟩:=Qn d
 refine Rh.mpr ⟨ls x,rs y,?_⟩
 obtain⟨P,a,i,j,ne,b,c⟩:=d
 rw[←b,←c]
 exact CY P (s a) i j ne
set_option maxHeartbeats 800000 in
lemma OR
  (ind:Af L) (CY: ∀P∈L,P.Ag G)
  (qa:Ak ℚ (VI (-1) G)+G.edgeSet.ncard=2*n)
  (o:Qq F S) (p:Qq Q M) (s:S⊆L) (m:M⊆L)
  (fl:(S ++M).map Za.CO⊆L)
  (sep: ∀P∈S ++M,P∉(S ++M).map Za.CO)
  (a:(Zk S∩Zk M).card=2) (b:(Zl S∩Zl M).card=2) :
  ∃P∈S,∃Y∈M,Qx P Y:=by
 let R:=Zk S∪Zk M
 let T:=Zl S∪Zl M
 have span {U V:List (Za n)} {A B:CM (Fin n)}
   (x:Zd.CN Ad A=We U) (y:Zd.CN Ad B=We V)
   (c:(A∩B).card=2):Zd.CN Ad (A∪B)≤ We (U ++V):=by
  obtain⟨i,hi,j,hj,ne⟩:=BI.mp (by omega:1<(A∩B).card)
  rw[Zd.Ta (Xb n) ne hi hj,x,y]
  exact sup_le (Qu fun _ h↦WR (EE _ h))
   (Qu fun _ h↦WR (EF _ h))
 have dl:=span (Qw o).1 (Qw p).1 a
 have dr:=span (Qw o).2 (Qw p).2 b
 rw[←List.map_append] at dr
 have both:S ++M⊆L:=fun _ h↦(ED.mp h).elim (@s _) (@m _)
 have dis:=(Qv ind both fl sep).mono dl dr
 have DX:(R∩T).card≤2:=by
  by_contra! big
  exact (ne_of_gt big) (Qb (by exact le_of_lt big) dis).1
 have large {A B:CM (Fin n)} (c:(A∩B).card=2):1<(A∪B).card:=by
  have:=AL A B
  have:=AB (Bg (s₁:=A) (s₂:=B))
  have:=AB (Bh (s₁:=A) (s₂:=B))
  omega
 have lim:=OM qa (large a) (large b) DX
 have sub:qR S∪qR M⊆Dm G R T:=Cp
  (OQ s CY BP BP)
  (OQ m CY BQ BQ)
 have lo:=AB sub
 have eq:=AL (qR S) (qR M)
 rw[OP o,OP p] at eq
 have x:=AL (Zk S) (Zk M)
 have y:=AL (Zl S) (Zl M)
 have u:=o.roles
 have v:=p.roles
 have entire:=AS (OO S M) (by
  rw[AG,a,b]
  unfold R T at lo
  omega)
 have Ep (i) (hi:i∈Zk S∩Zk M) (j) (hj:j∈Zl S∩Zl M) :
   Ai S i j∧Ai M i j:=by
  have h:(i,j)∈qR S∩qR M:=entire.symm▸Bv.mpr ⟨hi,hj⟩
  exact (Br.mp h).imp ON.mp ON.mp
 obtain⟨P,h,d⟩:=QL o a b (fun i hi j hj↦(Ep i hi j hj).1)
 obtain⟨Y,k,e⟩:=QL p a b (fun i hi j hj↦(Ep i hi j hj).2)
 exact⟨P,h,Y,k,_,_,a,b,fun i hi j hj↦⟨d i hi j hj,e i hi j hj⟩⟩
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
abbrev Tag (n:ℕ):=List (Za n)×Bool
def Db (i:Tag n):Tag n:=(i.1,!i.2)
def partOf (L:List (Za n)) (P:Za n) :=
 L.filter fun X↦decide (Pd L P X)
lemma Dy {P X:Za n} :
  X∈partOf L P↔X∈L∧Pd L P X:=by simp[partOf]
lemma part_eq {P Q:Za n} (h:Pd L P Q) :
  partOf L P=partOf L Q:=by
 unfold partOf
 congr 1
 funext X
 simp only[decide_eq_decide]
 exact⟨h.rev.DI,h.DI⟩
lemma turned {S:List (Za n)} {F} (o:Qq F S) :
  Qq F.CO (S.map Za.CO):=by
 induction o with
 | root => exact .root
 | @step P S _ j ih =>
  have eq:Zl (S.map Za.CO)=Zk S:=by
   simp[Zl,List.map_map,Ew,Za.Wa]
  apply Qq.step ih
  unfold Qp
  rw[eq]
  refine⟨j.2.1,j.1,fun x a y b↦ ?_⟩
  obtain⟨d,Q,q,e⟩:=j.2.2 y b x a
  exact⟨Qs d,Q.CO,EL q,Qs e⟩
private structure Board (L:List (Za n)) where
 C:CM (List (Za n))
 cl: ∀A,A∈C↔ ∃P∈L,partOf L P=A
 S:Tag n→ List (Za n)
 ord: ∀i,i.1∈C→ ∃F,Qq F (S i)
 rev: ∀i,S (Db i)=(S i).map Za.CO
 len: ∀i,i.1∈C→ i.1.length=2*(S i).length
 sub: ∀i,i.1∈C→ S i⊆i.1
 sep: ∀i,i.1∈C→ ∀P∈S i,P.CO∉S i
 cov: ∀A∈C,∀P∈A,∃b,P∈S (A,b)
variable [Ze n]
lemma OS (h:OK L):Nonempty (Board L):=by
 let C:=L.toFinset.image (partOf L)
 have cl (A):A∈C↔ ∃P∈L,partOf L P=A:=by simp[C]
 have Dk:=h.1.1.1
 have get (A) (a:A∈C): ∃U:List (Za n),
   (∃F,Qq F U)∧A.length=2*U.length∧U⊆A ∧
   (∀P∈U,P.CO∉U)∧(∀P∈A,P∈U∨P.CO∈U)∧(∀P∈A,P.CO∈A):=by
  obtain⟨P,p,rfl⟩:=(cl A).mp a
  have pa: ∀X∈partOf L P,X.CO∈partOf L P:=by
   intro X x
   obtain⟨m,s⟩:=Dy.mp x
   exact Dy.mpr ⟨Dk X m,s.DI (.Em m)⟩
  have conn:Ek (partOf L P):=Pe Dk
   (fun _ x _ y e↦Dy.mpr ⟨y,(Dy.mp x).2.DI e⟩)
   (fun _ x _ y↦(Dy.mp x).2.rev.DI (Dy.mp y).2)
  obtain⟨U,s,_,v,_,o,u,l⟩:=conn.orient (h.2.1.filter _) pa
   (fun X x↦h.2.2.1 X (Dy.mp x).1) (Dy.mpr ⟨p,.refl _ _⟩)
  exact⟨U,⟨_,o⟩,by rw[l,two_mul],s,u,v,pa⟩
 choose! U u using get
 let S:=fun i:Tag n↦if i.2 then (U i.1).map Za.CO else U i.1
 refine⟨C,cl,S,?_,?_,?_,?_,?_,?_⟩
 ·rintro⟨A,b⟩ a
  obtain⟨F,o⟩:=(u A a).1
  cases b
  ·exact⟨_,o⟩
  ·exact⟨_,turned o⟩
 ·rintro⟨A,b⟩
  cases b<;>simp[S,Db,List.map_map,Ew,Za.Wa]
 ·rintro⟨A,b⟩ a
  cases b<;>simpa[S] using (u A a).2.1
 ·rintro⟨A,b⟩ a
  have s:=(u A a).2.2.1
  cases b
  ·exact s
  intro X x
  obtain⟨P,p,rfl⟩:=EK.mp x
  exact (u A a).2.2.2.2.2 _ (s p)
 ·rintro⟨A,b⟩ a
  have s:=(u A a).2.2.2.1
  cases b
  ·exact s
  intro X x y
  obtain⟨P,p,rfl⟩:=EK.mp x
  obtain⟨Q,q,e⟩:=EK.mp y
  exact s _ p (show P.CO∈U A by
   have eq:Q=P.CO:=congrArg Za.CO e
   exact eq▸q)
 ·intro A a P p
  rcases (u A a).2.2.2.2.1 P p with x|x
  ·exact⟨false,x⟩
  ·exact⟨true,EK.mpr ⟨P.CO,x,rfl⟩⟩
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def DN:=D.C×ˢ(jd:CM Bool)
lemma DZ:i∈D.DN↔i.1∈D.C:=by simp[DN]
lemma back (a:i∈D.DN):Db i∈D.DN:=D.DZ.mpr ((D.DZ (i:=i)).mp a)
lemma cls {A} (a:A∈D.C) (p:P∈A):P∈L∧partOf L P=A:=by
 obtain⟨X,h,rfl⟩:=(D.cl A).mp a
 exact⟨(Dy.mp p).1,part_eq (Dy.mp p).2.rev⟩
lemma inc (a:i∈D.DN):D.S i⊆L :=
 fun _ h↦(D.cls (D.DZ.mp a) (D.sub _ (D.DZ.mp a) h)).1
lemma own (a:i∈D.DN) (p:P∈D.S i):partOf L P=i.1 :=
 (D.cls (D.DZ.mp a) (D.sub _ (D.DZ.mp a) p)).2
lemma Eh (p:P∈L): ∃i∈D.DN,P∈D.S i:=by
 have a:=(D.cl _).mpr ⟨P,p,rfl⟩
 obtain⟨b,t⟩:=D.cov _ a P (Dy.mpr ⟨p,.refl _ _⟩)
 exact⟨(_,b),D.DZ.mpr a,t⟩
lemma flip_mem (i:Tag n) (p:P∈D.S i):P.CO∈D.S (Db i):=by
 rw[D.rev]
 exact EL p
lemma sides (h:i.1=j.1) (ne:i≠j):j=Db i:=by
 rcases i with⟨A,b⟩
 rcases j with⟨B,c⟩
 change A=B at h
 subst B
 cases b<;>cases c<;>simp_all[Db]
lemma apart (a:i∈D.DN) (b:j∈D.DN) (ne:i≠j) (p:P∈D.S i)
  (q:P∈D.S j):False:=by
 have eq:=sides ((D.own a p).symm.trans (D.own b q)) ne
 subst j
 exact D.sep _ (D.DZ.mp a) P p (by simpa[Db] using D.flip_mem _ q)
lemma many (h:El L):3≤ D.C.card:=by
 obtain⟨X,u,Y,v,Z,w,r,s,t⟩:=h
 have diff {P Q} (q:Q∈L) (e: ¬Pd L P Q):partOf L P≠partOf L Q :=
  fun f↦e (Dy.mp (show Q∈partOf L P from f.symm▸Dy.mpr ⟨q,.refl _ _⟩)).2
 have m (P) (p:P∈L):=(D.cl _).mpr ⟨P,p,rfl⟩
 exact Cn.mpr ⟨_,m X u,_,m Y v,_,m Z w,diff v r,diff w s,diff w t⟩
lemma lengths: ∑ i∈D.DN,(D.S i).length=L.length:=by
 have one (A) (a:A∈D.C):L.filter (fun P↦decide (partOf L P=A))=A:=by
  obtain⟨Q,q,rfl⟩:=(D.cl A).mp a
  unfold partOf at *
  apply List.filter_congr
  intro P p
  change decide (partOf L P=partOf L Q)=decide (Pd L Q P)
  simp only[decide_eq_decide]
  exact⟨fun e↦(Dy.mp (show P∈partOf L Q from e▸Dy.mpr ⟨p,.refl _ _⟩)).2,
   fun h↦part_eq h.rev⟩
 have Ee (M:List (Za n)) (s:M⊆L) :
   ∑ A∈D.C,(M.filter (fun P↦decide (partOf L P=A))).length=M.length:=by
  induction M with
  | nil => simp
  | cons P M ih =>
   have a:=(D.cl _).mpr ⟨P,s EI,rfl⟩
   have step (A):((P::M).filter (fun X↦decide (partOf L X=A))).length =
     (M.filter (fun X↦decide (partOf L X=A))).length+if partOf L P=A then 1 else 0:=by
    by_cases h:partOf L P=A<;>simp[Ez,h]
   simp only[step,BS,ih (fun _ h↦s (EH _ h))]
   simp[a]
 unfold DN
 rw[Cj,←Ee L (by exact fun _ h↦h)]
 refine BV rfl fun A a↦ ?_
 rw[one _ a,FR]
 have u:=D.len (A,true) a
 have v:=D.len (A,false) a
 dsimp at u v
 omega
lemma OT:D.DN.card=2*D.C.card:=by
 simp[DN,AG,mul_comm]
lemma Di (a:i∈D.DN):(Zk (D.S i)).card=2*(D.S i).length+2:=by
 obtain⟨F,o⟩:=D.ord _ (D.DZ.mp a)
 suffices ∀{S:List (Za n)},Qq F S→(Zk S).card=2*S.length+2 from this o
 intro S k
 induction k with
 | root => simp[Zk,SA]
 | @step P S _ j ih =>
  have t:=AL (Zb P.Zi) (Zk S)
  rw[SA,j.1] at t
  change (Zb P.Zi∪Zk S).card=2*(S.length+1)+2
  omega
lemma OU: ∑ i∈D.DN,(Zk (D.S i)).card=2*L.length+4*D.C.card:=by
 rw[BV rfl (fun i a↦D.Di a),BS,←BD,
  D.lengths,BW,D.OT,smul_eq_mul]
 omega
lemma OV: ∑ i∈D.DN,(qR (D.S i)).card=8*L.length+8*D.C.card:=by
 have u (i) (a:i∈D.DN):=OP (D.ord i (D.DZ.mp a)).choose_spec
 rw[BV rfl u,BS,←BD,
  D.lengths,BW,D.OT,smul_eq_mul]
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
def hits {α β:Type} [DecidableEq β] (I:CM α) (f:α→ CM β) (x:β) :=
 I.filter fun i↦x∈f i
lemma OW {α β:Type} [DecidableEq β] [Fintype β] (I:CM α) (f:α→ CM β) :
  ∑ x,(hits I f x).card= ∑ i∈I,(f i).card:=by
 simp only[hits,EX]
 rw[BU]
 simp[←Cc]
lemma excess {α β:Type} [DecidableEq β] [Fintype β] (I:CM α) (f:α→ CM β) :
  (∑ x,((hits I f x).card-1))+(I.biUnion f).card= ∑ i∈I,(f i).card:=by
 have t:(I.biUnion f).card= ∑ x,if x∈I.biUnion f then 1 else 0:=by rw[←Cc,AV,Cr];simp
 rw[←OW,t,←BS]
 refine BV rfl fun x _↦ ?_
 have a:x∈I.biUnion f↔0<(hits I f x).card:=by
  simp[AF,Finset.Nonempty,hits]
 by_cases m:x∈I.biUnion f
 ·rw[if_pos m,Gr (a.mp m)]
 ·rw[if_neg m,Nat.eq_zero_of_not_pos (mt a.mpr m)]
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def Y (i:Tag n):=Zk (D.S i)
def Z (i:Tag n):=Zl (D.S i)
def H (x:Fin n):=hits D.DN D.Z x
def N (x:Fin n) (i:Tag n) :=
 jd.filter fun y↦Ai (D.S i) y x
def I (x y:Fin n):=hits D.DN (D.N x) y
lemma hmem:i∈D.H x↔i∈D.DN∧x∈D.Z i:=Bl
lemma nmem:y∈D.N x i↔Ai (D.S i) y x:=by simp[N]
lemma imem:i∈D.I x y↔i∈D.DN∧Ai (D.S i) y x :=
 Bl.trans (and_congr_right fun _↦D.nmem)
lemma isub:D.I x y⊆D.H x :=
 fun _ m↦D.hmem.mpr ⟨(D.imem.mp m).1,(Qn (D.imem.mp m).2).2⟩
lemma OX (h:Ai (D.S i) y x):Ai (D.S (Db i)) x y:=by
 obtain⟨P,p,d⟩:=h
 exact⟨_,D.flip_mem _ p,Qs d⟩
lemma DD (i:Tag n):D.Y (Db i)=D.Z i:=by rw[Y,D.rev];rfl
lemma OY: ∑ x,(D.H x).card=2*L.length+4*D.C.card:=by
 unfold H
 rw[OW,←D.OU]
 exact BT (fun i _↦Db i) (fun i _↦Db i) (fun _ a↦D.back a)
  (fun _ a↦D.back a) (by simp[Db]) (by simp[Db]) (fun i _↦by rw[←D.DD];rfl)
lemma OZ :
  ∑ x,∑ i∈D.H x,(D.N x i).card=8*L.length+8*D.C.card:=by
 have eq (x): ∑ i∈D.H x,(D.N x i).card= ∑ i∈D.DN,(D.N x i).card:=by
  refine Fa (AW _ _) fun i a m↦At.mpr ?_
  exact AR.mpr fun y b↦m (D.hmem.mpr ⟨a,(Qn (D.nmem.mp b)).2⟩)
 simp_rw[eq]
 rw[BU,←D.OV]
 refine BV rfl fun i _↦ ?_
 rw[Ap (f:=jo) (t:=jd) (fun p _↦BC _)]
 refine BV rfl fun x _↦ ?_
 have a:((qR (D.S i)).filter fun p↦p.2=x)=(D.N x i).image (·,x):=by
  ext ⟨y,z⟩
  simp[ON,D.nmem]
  constructor<;>rintro⟨m,rfl⟩<;>exact⟨m,rfl⟩
 rw[a,Ay _ (fun _ _ eq↦congrArg jl eq)]
lemma Na: ∑ x,∑ y,(D.I x y).card=8*L.length+8*D.C.card:=by
 rw[←D.OZ]
 refine BV rfl fun x _↦ ?_
 have eq (y):D.I x y=hits (D.H x) (D.N x) y :=
  Finset.Subset.antisymm (fun i a↦Bl.mpr ⟨D.isub a,(Bl.mp a).2⟩)
   (fun i a↦Bl.mpr ⟨(D.hmem.mp (Bl.mp a).1).1,(Bl.mp a).2⟩)
 simp_rw[eq]
 exact OW _ _
variable [Ze n] (h:OK L)
include h
lemma CY (P) (p:P∈L):P.Ag (Qh L) :=
 fun i j e↦⟨h.2.2.1 P p i j,Or.inl ⟨P,p,i,j,e,rfl,rfl⟩⟩
lemma active:D.DN.biUnion D.Z=Zk L:=by
 ext x
 rw[Bj]
 constructor
 ·rintro⟨i,a,b⟩
  obtain⟨P,p,m⟩:=QF.mp b
  exact Dx.mpr ⟨_,h.1.1.1 P (D.inc a p),m⟩
 intro t
 obtain⟨P,p,m⟩:=Dx.mp t
 obtain⟨i,a,b⟩:=D.Eh (h.1.1.1 _ p)
 exact⟨i,a,QF.mpr ⟨_,b,m⟩⟩
lemma Nb (x:Fin n):D.DN.biUnion (D.N x) =
  Rl (Qh L) jd x:=by
 ext y
 rw[Bj,Rm,and_iff_right (BC y)]
 constructor
 ·rintro⟨i,a,b⟩
  obtain⟨P,p,r,s,e,rfl,rfl⟩:=D.nmem.mp b
  exact CY h P (D.inc a p) r s e
 intro e
 rcases e.2 with⟨P,p,d⟩|⟨P,p,d⟩
 ·obtain⟨i,a,b⟩:=D.Eh p
  exact⟨i,a,D.nmem.mpr ⟨_,b,d⟩⟩
 ·obtain⟨i,a,b⟩:=D.Eh (h.1.1.1 _ p)
  exact⟨i,a,D.nmem.mpr ⟨_,b,Qs d⟩⟩
lemma repeats :
  (∑ x,((D.H x).card-1))+2=4*D.C.card ∧
  (∑ x,∑ y,((D.I x y).card-1))+6=8*D.C.card:=by
 have v:=excess D.DN D.Z
 rw[D.active h,←OW] at v
 change (∑ x,((D.H x).card-1))+_=(∑ x,(D.H x).card) at v
 rw[D.OY] at v
 have e (x):(∑ y,((D.I x y).card-1))+(Qh L).degree x= ∑ y,(D.I x y).card:=by
  have a:=excess D.DN (D.N x)
  rw[D.Nb h,←OW] at a
  have eq:Rl (Qh L) jd x=(Qh L).neighborFinset x:=by
   ext y
   simp[Rm,Fg]
  rw[eq,Fi] at a
  exact a
 have s:=BV (s₁:=jd) rfl (fun x _↦e x)
 rw[BS,SimpleGraph.sum_degrees_eq_twice_card_edges,
  ←FH,Fj,D.Na] at s
 have:=h.1.1.2
 have:=h.2.2.2.2.1
 constructor<;>omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
lemma nsub:D.N x i⊆D.Y i:=fun _ e↦(Qn (D.nmem.mp e)).1
lemma nwide (a:i∈D.H x):1<(D.N x i).card:=by
 obtain⟨P,p,m⟩:=QF.mp (D.hmem.mp a).2
 obtain⟨j,_,rfl⟩:=Bm.mp m
 obtain⟨r,s,t,rs,_,_,rj,sj,_⟩:=Vc j
 exact BI.mpr ⟨_,D.nmem.mpr ⟨_,p,r,j,rj,rfl,rfl⟩,
  _,D.nmem.mpr ⟨_,p,s,j,sj,rfl,rfl⟩,P.Zi.injective.ne rs⟩
lemma ywide (a:i∈D.DN):1<(D.Y i).card:=by
 unfold Y
 rw[D.Di a]
 omega
variable [Ze n] (h:OK L)
lemma arank {V:CM (Fin n)} (a:1< V.card) :
  Ak ℚ (Zd.CN Ad V)+2=V.card:=by
 obtain⟨x,p,y,q,r⟩:=BI.mp a
 rw[Zd.Tb ((Xb n).ne r) p q]
 omega
include h
lemma Nc {J:CM (Tag n)} (a:J⊆D.DN)
  (f:Tag n→ CM (Fin n)) (s: ∀i∈J,f i⊆D.Y i) (w: ∀i∈J,1<(f i).card) :
  Ak ℚ (J.sup (fun i↦Zd.CN Ad (f i)):qn n)+2*J.card =
   ∑ i∈J,(f i).card:=by
 let R:=fun i↦Zd.CN Ad (f i)
 induction J using EY with
 | empty => simp
 | @insert i J no ih =>
  have b:=Ba.mp a
  have c {j} (m:j∈insert i J):R j≤ We (D.S j) :=
   (Zd.UX _ (s j m)).trans (Qw (D.ord _ (D.DZ.mp (a m))).choose_spec).1.le
  let M:=J.toList.flatMap D.S
  have mem {X}:X∈M↔ ∃j∈J,X∈D.S j:=by simp[M]
  have u:M⊆L:=by
   intro X p
   obtain⟨j,m,t⟩:=mem.mp p
   exact D.inc (b.2 m) t
  have v (X) (p:X∈D.S i) (q:X∈M):False:=by
   obtain⟨j,m,t⟩:=mem.mp q
   exact D.apart b.1 (b.2 m) (fun e↦no (e.symm▸m)) p t
  have le:J.sup R≤ We M:=Fb fun j m ↦
   (c (Bp m)).trans (Qu fun X p↦WR (mem.mpr ⟨j,m,p⟩))
  have d:=(Qv h.2.1 (D.inc b.1) u v).mono (c (Bq _ _)) le
  have e:=ih b.2 (fun j m↦s j (Bp m)) (fun j m↦w j (Bp m))
  have z:=arank (w i (Bq _ _))
  rw[Cl,AA no,Ce no,Pn d]
  unfold R at *
  rw[←z,←e,mul_add,mul_one]
  rw[Gh (2*J.card),←Nat.add_add_add_comm]
lemma CX {J:CM (Tag n)} (a:J⊆D.DN) (e:J.Nonempty) :
  (∑ i∈J,(D.Y i).card)+2≤(J.biUnion D.Y).card+2*J.card:=by
 have q:=D.Nc h a D.Y (fun _ _↦Finset.Subset.refl _) (fun _ m↦D.ywide (a m))
 have le:J.sup (fun i↦Zd.CN Ad (D.Y i))≤ Zd.CN Ad (J.biUnion D.Y) :=
  Fb fun i m↦Zd.UX _ (BM D.Y m)
 obtain⟨i,m⟩:=e
 have:=arank ((D.ywide (a m)).trans_le (AB (BM D.Y m)))
 have eq:=Cz le
 rw[←this,←q,Nat.add_right_comm]
 exact Gj (Gj eq 2) _
omit h in
lemma star_in (x:Fin n) :
  Wf L x≤(D.H x).sup (fun i↦Zd.CN Ad (D.N x i)):=by
 suffices ∀M:List (Za n),M⊆L →
   Wf M x≤(D.H x).sup (fun i↦Zd.CN Ad (D.N x i)) from
  this L (by exact fun _ m↦m)
 intro M a
 induction M with
 | nil => exact bot_le
 | cons P M ih =>
  apply sup_le _ (ih fun _ m↦a (EH _ m))
  by_cases u: ∃j,P.Zj j=x
  ·obtain⟨j,rfl⟩:=u
   obtain⟨i,b,p⟩:=D.Eh (a EI)
   have m:=D.hmem.mpr ⟨b,QF.mpr ⟨_,p,Bn _ (BC j)⟩⟩
   refine le_trans ?_ (Bi (f:=fun i↦Zd.CN Ad (D.N (P.Zj j) i)) m)
   rw[P.Wb,qb,CJ]
   let r:=Ab.CW j
   have q (k):P.Zi (r k)∈D.N (P.Zj j) i :=
    D.nmem.mpr ⟨_,p,_,j,((Ab.Zt j).2 _).mp ⟨k,rfl⟩,rfl,rfl⟩
   have sub:{P.Zi (r 0),P.Zi (r 1),P.Zi (r 2)}⊆D.N (P.Zj j) i:=by
    simp[Ba,q]
   exact Zd.UX Ad sub (Zd.Td _ _ _ _)
  rw[P.WN _ u];exact bot_le
lemma Nd (x:Fin n) :
  Ak ℚ (Wf L x)+2*(D.H x).card= ∑ i∈D.H x,(D.N x i).card:=by
 have le (y:Fin n) (_:y∈jd) :
   Ak ℚ (Wf L y)+2*(D.H y).card≤ ∑ i∈D.H y,(D.N y i).card:=by
  rw[←D.Nc h (show D.H y⊆D.DN from AW _ _) (D.N y)
   (fun _ _↦D.nsub) (fun _ a↦D.nwide a)]
  exact Gj (Cz (D.star_in y)) _
 refine (BY le).mp ?_ x (BC _)
 rw[BS,h.2.1.RC,←BD,D.OY,D.OZ]
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
lemma hit_eq (x y:Fin n):hits (D.H x) (D.N x) y=D.I x y :=
 Finset.Subset.antisymm
  (fun _ a↦Bl.mpr ⟨(D.hmem.mp (Bl.mp a).1).1,(Bl.mp a).2⟩)
  (fun _ a↦Bl.mpr ⟨D.isub a,(Bl.mp a).2⟩)
lemma hsub:D.H x⊆D.DN:=AW _ _
lemma ecount (x:Fin n) :
  (∑ y,((D.I x y).card-1))+(D.DN.biUnion (D.N x)).card =
   ∑ i∈D.H x,(D.N x i).card:=by
 have e:(D.H x).biUnion (D.N x)=D.DN.biUnion (D.N x):=by
  ext y
  simp only[Bj]
  exact⟨fun⟨i,a,b⟩↦⟨i,D.hsub a,b⟩,fun⟨i,a,b⟩ ↦
   ⟨i,D.hmem.mpr ⟨a,(Qn (D.nmem.mp b)).2⟩,b⟩⟩
 simpa only[e,D.hit_eq] using excess (D.H x) (D.N x)
variable [Ze n]
def delta (L:List (Za n)) (x:Fin n) :=
 (Rl (Qh L) jd x).card-2-Ak ℚ (Wf L x)
variable (h:OK L)
include h
lemma Nf (x:Fin n) :
  (∑ y,((D.I x y).card-1))+delta L x=2*((D.H x).card-1) ∧
  (delta L x=0→ Wf L x=Zd.CN Ad (Rl (Qh L) jd x)):=by
 let V:=Rl (Qh L) jd x
 have a:=D.Nd h x
 have b:=D.ecount x
 have nv:=D.Nb h x
 change _=V at nv
 rw[nv] at b
 have le:Wf L x≤ Zd.CN Ad V :=
  RE L _ _ (CY h) (fun _ _↦BR _)
 have k:Ak ℚ (Wf L x)≤ Ak ℚ (Zd.CN Ad V):=Cz le
 change (∑ y,((D.I x y).card-1))+(V.card-2-Ak ℚ (Wf L x))=_ ∧
  (V.card-2-Ak ℚ (Wf L x)=0→_)
 by_cases m:(D.H x).Nonempty
 ·obtain⟨i,p⟩:=m
  have w:=AF.mpr (show (D.H x).Nonempty from⟨_,p⟩)
  have z:1< V.card:=(D.nwide p).trans_le (AB
   (nv▸BM (D.N x) (D.hsub p)))
  have r:=arank z
  refine⟨by omega,fun t↦Cw le ?_⟩
  change Ak ℚ (Wf L x)=Ak ℚ (Zd.CN Ad V)
  omega
 ·have t:=BG.mp m
  rw[t,BX] at a b
  have r:V.card=0:=by omega
  have u:Zd.CN Ad V= ⊥ :=by
   rw[At.mp r]
   simp[Zd.CN]
   exact top_unique fun f _↦Zd.UW.mpr ⟨0,0,by simp⟩
  have z:(∑ y,((D.I x y).card-1))=0:=by omega
  exact⟨by rw[t,z,r];simp,fun _↦le_antisymm le (u▸bot_le)⟩
lemma Ng (D:Board L): ∑ x,delta L x=2:=by
 have s:=BV (s₁:=jd) rfl (fun x _↦(D.Nf h x).1)
 rw[BS,←BD] at s
 obtain⟨a,b⟩:=D.repeats h
 omega
lemma Nh {w} (xw:x≠w) (u:delta L x=0) (v:delta L w=0)
  (D:Board L) :
  (Rl (Qh L) jd x∩Rl (Qh L) jd w).card≤2:=by
 have d:=WU h.2.1 xw
 rw[(D.Nf h x).2 u,(D.Nf h w).2 v] at d
 by_contra! big
 exact (ne_of_gt big) (Qb (by exact le_of_lt big) d).1
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def Ni (J:CM (Tag n)) :=
 (∑ i∈J,(D.Y i).card)+2=(J.biUnion D.Y).card+2*J.card
lemma Nj {J} (t:D.Ni J) :
  (∑ y,((hits J D.Y y).card-1))+2=2*J.card:=by
 have:=excess J D.Y
 unfold Ni at t
 omega
lemma Df (x y:Fin n):D.I x y⊆hits (D.H x) D.Y y :=
 fun _ a↦Bl.mpr ⟨D.isub a,(Qn (D.imem.mp a).2).1⟩
variable [Ze n] (h:OK L)
include h
lemma Nk {A B:CM (Tag n)} (a:A⊆D.DN) (b:B⊆D.DN)
  (u:D.Ni A) (v:D.Ni B) (m:(A∩B).Nonempty) :
  D.Ni (A∩B):=by
 have s:=D.CX h (Cp a b) ((m.mono Bg).mono BP)
 have t:=D.CX h (Bg.trans a) m
 have e:(∑ i∈A∪B,(D.Y i).card)+(∑ i∈A∩B,(D.Y i).card) =
   (∑ i∈A,(D.Y i).card)+ ∑ i∈B,(D.Y i).card:=Finset.sum_union_inter
 have f:=AL A B
 have g:=AL (A.biUnion D.Y) (B.biUnion D.Y)
 rw[Finset.union_biUnion] at s
 have k:(A∩B).biUnion D.Y⊆A.biUnion D.Y∩B.biUnion D.Y:=by
  intro z l
  obtain⟨i,p,q⟩:=Bj.mp l
  obtain⟨r,w⟩:=Br.mp p
  exact Br.mpr ⟨Bj.mpr ⟨i,r,q⟩,Bj.mpr ⟨i,w,q⟩⟩
 have:=AB k
 unfold Ni at *
 omega
lemma Nl (u:delta L x=0) (a:(D.H x).Nonempty) :
  D.Ni (D.H x)∧ ∀y,1<(hits (D.H x) D.Y y).card→ hits (D.H x) D.Y y=D.I x y:=by
 have s:=D.CX h D.hsub a
 have p:=excess (D.H x) D.Y
 rw[←p] at s
 have e:=(D.Nf h x).1
 have l (y) (_:y∈jd) :
   (D.I x y).card-1≤(hits (D.H x) D.Y y).card-1 :=
  Nat.sub_le_sub_right (AB (D.Df x y)) _
 have k:=Cf l
 have r:=AF.mpr a
 refine⟨by unfold Ni;rw[←p];omega,fun y q↦ ?_⟩
 have eq:=(BY l).mp (by omega) y (BC _)
 exact (AS (D.Df x y) (by omega)).symm
lemma Nm {w} (u:delta L x=0) (v:delta L w=0) (ne:x≠w)
  (m:1<(D.H x∩D.H w).card) :
  ∃y z,y≠z∧ ∀i∈D.H x∩D.H w,i∈D.I x y∧i∈D.I w y∧i∈D.I x z∧i∈D.I w z:=by
 let J:=D.H x∩D.H w
 have a:J.Nonempty:=AF.mp (by exact Nat.zero_lt_of_lt m)
 have l:J⊆D.H x:=Bg
 have r:J⊆D.H w:=Bh
 obtain⟨t,f⟩:=D.Nl h u (a.mono l)
 obtain⟨s,g⟩:=D.Nl h v (a.mono r)
 have q:=D.Nj (D.Nk h D.hsub D.hsub t s a)
 let V:=Rl (Qh L) jd x∩Rl (Qh L) jd w
 let F (y):=(hits J D.Y y).card-1
 have inc (y) (b:1<(hits J D.Y y).card):hits J D.Y y⊆D.I x y∧hits J D.Y y⊆D.I w y:=by
  have i:=AX (fun i↦y∈D.Y i) l
  have j:=AX (fun i↦y∈D.Y i) r
  rw[←f y (b.trans_le (AB i)),←g y (b.trans_le (AB j))]
  exact⟨i,j⟩
 have e: ∑ y∈V,F y= ∑ y,F y:=by
  refine Fa (BR _) fun y _ no↦ ?_
  by_contra big
  unfold F at big
  obtain⟨i,k⟩:=AF.mp (show 0<(hits J D.Y y).card by omega)
  obtain⟨d,b⟩:=inc y (by omega)
  apply no
  unfold V
  rw[←D.Nb h,←D.Nb h]
  exact Br.mpr ⟨Bj.mpr ⟨i,Bl.mp (d k)⟩,
   Bj.mpr ⟨i,Bl.mp (b k)⟩⟩
 have Dg (y) (_:y∈V):F y≤ J.card-1 :=
  Nat.sub_le_sub_right (AB (AW _ _)) _
 have lim:V.card≤2:=D.Nh h ne u v
 have sum:=Cf Dg
 rw[BW,smul_eq_mul] at sum
 change (∑ y,F y)+2=2*J.card at q
 change 1< J.card at m
 have eq:V.card=2:=by
  by_contra bad
  have:=Nat.mul_le_mul_right (J.card-1) (show V.card≤1 by omega)
  omega
 have all (y) (b:y∈V): ∀i∈J,i∈D.I x y∧i∈D.I w y:=by
  have p:=(BY Dg).mp (by rw[BW,smul_eq_mul,eq];omega) y b
  unfold F at p
  have k:=inc y (by omega)
  have hit:hits J D.Y y=J:=AS (AW _ _) (by omega)
  rw[hit] at k
  exact fun i a↦⟨k.1 a,k.2 a⟩
 obtain⟨y,b,z,c,d⟩:=BI.mp (show 1< V.card by omega)
 exact⟨y,z,d,fun i k↦⟨(all y b i k).1,(all y b i k).2,all z c i k⟩⟩
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
lemma turnI (a:i∈D.I x y):Db i∈D.I y x :=
 D.imem.mpr ⟨D.back (D.imem.mp a).1,D.OX (D.imem.mp a).2⟩
lemma inY (a:i∈D.I x y):y∈D.Y i:=(Qn (D.imem.mp a).2).1
lemma inZ (a:i∈D.I x y):x∈D.Z i:=(Qn (D.imem.mp a).2).2
variable [Ze n] (h:OK L)
include h
lemma edge (a:i∈D.I x y):(Qh L).Adj y x:=by
 obtain⟨b,P,p,r,s,e,rfl,rfl⟩:=D.imem.mp a
 exact CY h P (D.inc b p) r s e
lemma DX (a:i∈D.DN) (b:j∈D.DN) (ne:i≠j) :
  (D.Y i∩D.Y j).card≤2:=by
 have d:=Qv h.2.1 (D.inc a) (D.inc b) (fun _ p q↦D.apart a b ne p q)
 rw[←(Qw (D.ord i (D.DZ.mp a)).choose_spec).1,
   ←(Qw (D.ord j (D.DZ.mp b)).choose_spec).1] at d
 by_contra! big
 exact (ne_of_gt big) (Qb (by exact le_of_lt big) d).1
lemma Nn (a:i∈D.DN) (b:j∈D.DN) (ne:i.1≠j.1)
  (u:1<(D.Y i∩D.Y j).card) (v:1<(D.Z i∩D.Z j).card):False:=by
 have d:i≠j:=fun e↦ne (congrArg jl e)
 have A:=D.DX h a b d
 have B:=D.DX h (D.back a) (D.back b) (fun e↦ne (show (Db i).1=(Db j).1 from congrArg jl e))
 rw[D.DD,D.DD] at B
 have pieces (P) (p:P∈D.S i ++D.S j):P∈L :=
  (ED.mp p).elim (fun m↦D.inc a m) (fun m↦D.inc b m)
 have rev:(D.S i ++D.S j).map Za.CO⊆L:=by
  intro X x
  obtain⟨P,p,rfl⟩:=EK.mp x
  exact h.1.1.1 _ (pieces P p)
 have sep (P) (p:P∈D.S i ++D.S j) (q:P∈(D.S i ++D.S j).map Za.CO):False:=by
  obtain⟨Q,m,rfl⟩:=EK.mp q
  rcases ED.mp m with r|r<;>rcases ED.mp p with s|s
  ·exact D.sep _ (D.DZ.mp a) _ r s
  ·exact ne ((D.own (D.back a) (D.flip_mem _ r)).symm.trans (D.own b s))
  ·exact ne ((D.own a s).symm.trans (D.own (i:=Db j) (D.back b) (D.flip_mem _ r)))
  ·exact D.sep _ (D.DZ.mp b) _ r s
 obtain⟨X,p,Q,q,f⟩:=OR h.2.1 (CY h) h.2.2.2.1 (D.ord _ (D.DZ.mp a)).choose_spec
  (D.ord _ (D.DZ.mp b)).choose_spec (D.inc a) (D.inc b) rev sep
  (le_antisymm A u) (le_antisymm B v)
 exact ne ((D.own a p).symm.trans ((part_eq (.DW (D.inc a p) (D.inc b q) f)).trans (D.own b q)))
lemma no_path {z w} (d:i≠j) (yz:y≠z) (xw:x≠w)
  (p:i∈D.I x y) (q:j∈D.I x y) (r:i∈D.I x z) (s:j∈D.I x z)
  (t:i∈D.I w y) (u:j∈D.I w y):False:=by
 have a:=(D.imem.mp p).1
 have b:=(D.imem.mp q).1
 have l:=Br.mpr ⟨D.inY p,D.inY q⟩
 have m:=Br.mpr ⟨D.inY r,D.inY s⟩
 by_cases eq:i.1=j.1
 ·have e:=sides eq d
  have xr:x∈D.Y j:=by rw[e,D.DD];exact D.inZ p
  have xl:x∈D.Y i:=by
   have k:=sides eq.symm d.symm
   rw[k,D.DD];exact D.inZ q
  exact (not_lt_of_ge (D.DX h a b d)) (Cn.mpr
   ⟨_,l,_,m,_,Br.mpr ⟨xl,xr⟩,yz,(D.edge h p).ne,(D.edge h r).ne⟩)
 exact D.Nn h a b eq (BI.mpr ⟨_,l,_,m,yz⟩)
  (BI.mpr ⟨_,Br.mpr ⟨D.inZ p,D.inZ q⟩,
   _,Br.mpr ⟨D.inZ t,D.inZ u⟩,xw⟩)
lemma No (ne:x≠y) (u:delta L x=0) (v:delta L y=0) :
  (D.H x∩D.H y).card≤1:=by
 by_contra! m
 obtain⟨z,w,c,f⟩:=D.Nm h u v ne m
 obtain⟨i,p,j,q,d⟩:=BI.mp m
 obtain⟨a,b,e,_⟩:=f i p
 obtain⟨r,s,t,_⟩:=f j q
 exact D.no_path h d c ne a r e t b s
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
lemma Np {α β:Type} [DecidableEq α] [DecidableEq β]
  {A:CM α} {C:CM β} {f:α→ CM β} (s: ∀x∈A,f x⊆C)
  (d: ∀x∈A,∀y∈A,x≠y→(f x∩f y).card≤1) :
  4*(∑ x∈A,(f x).card)≤ C.card*C.card-C.card+6*A.card:=by
 have sep:(A:Set α).PairwiseDisjoint (fun x↦(f x).offDiag):=by
  intro x a y b ne
  refine AQ.mpr fun p i j↦ ?_
  obtain⟨u,v,h⟩:=Bt.mp i
  obtain⟨w,z,_⟩:=Bt.mp j
  exact h (AC.mp (d x a y b ne) _ (Br.mpr ⟨u,w⟩) _ (Br.mpr ⟨v,z⟩))
 have sub:A.biUnion (fun x↦(f x).offDiag)⊆C.offDiag:=by
  intro p m
  obtain⟨x,a,b⟩:=Bj.mp m
  obtain⟨u,v,h⟩:=Bt.mp b
  exact Bt.mpr ⟨s x a u,s x a v,h⟩
 have le:=AB sub
 rw[Al sep,BH] at le
 have point (x) (_:x∈A):4*(f x).card≤(f x).offDiag.card+6:=by
  rw[BH]
  have aux (k:ℕ):4*k≤ k*k-k+6:=by
   by_cases h:3≤ k
   ·nlinarith[Gr (show k≤ k*k by nlinarith)]
   interval_cases k<;>decide
  exact aux _
 have t:=Cf point
 rw[←BD,BS,BW,smul_eq_mul,mul_comm A.card] at t
 exact t.trans (Gj le _)
lemma Nq {α β:Type} [DecidableEq α] [DecidableEq β]
  {A:CM α} {C:CM β} {f:α→ CM β} (c:1< C.card)
  (s: ∀x∈A,f x⊆C) (w: ∀x∈A,1<(f x).card)
  (t:(∑ x∈A,(f x).card)+2=2*C.card+A.card)
  (d: ∀x∈A,∀y∈A,x≠y→(f x∩f y).card≤1):6≤ A.card:=by
 have dual (i) (_:i∈C) (j) (_:j∈C) (ne:i≠j) :
   (hits A f i∩hits A f j).card≤1:=by
  refine AC.mpr fun x p y q↦ ?_
  obtain⟨a,b⟩:=Br.mp p
  obtain⟨u,v⟩:=Br.mp q
  by_contra h
  exact ne (AC.mp (d x (Bl.mp a).1 y (Bl.mp u).1 h)
   _ (Br.mpr ⟨(Bl.mp a).2,(Bl.mp u).2⟩)
   _ (Br.mpr ⟨(Bl.mp b).2,(Bl.mp v).2⟩))
 have e: ∑ i∈C,(hits A f i).card= ∑ x∈A,(f x).card:=by
  simp only[hits,EX]
  rw[BU]
  refine BV rfl fun x p↦ ?_
  rw[←Cc,AV,Bd.mpr (s x p)]
  simp
 have b:=Np s d
 have a:=Np (C:=A) (f:=hits A f) (fun _ _↦AW _ _) dual
 rw[e] at a
 have l:=Cf (show ∀x∈A,2≤(f x).card from w)
 rw[BW,smul_eq_mul] at l
 have r:=Cf (show ∀x∈A,(f x).card≤ C.card from fun x h↦AB (s x h))
 rw[BW,smul_eq_mul] at r
 by_contra! bad
 have k:C.card≤4:=by
  clear* -bad a t
  interval_cases A.card<;>omega
 clear* -k c b t l r bad
 interval_cases C.card<;>omega
lemma Nr {α:Type} [DecidableEq α] {C A B E Z:CM α}
  (a:A⊆C) (b:B⊆C) (e:E⊆C) (z:Z⊆C)
  (u:1< A.card) (v:1< B.card) (ab:(A∩B).card≤1)
  (ae:(A∩E).card≤1) (az:(A∩Z).card≤1)
  (be:(B∩E).card≤1) (bz:(B∩Z).card≤1)
  (t:A.card+B.card+E.card+Z.card=2*C.card+2):E=Z:=by
 have k:=AL A B
 have l {X:CM α} (p:X⊆C) (i:(A∩X).card≤1) (j:(B∩X).card≤1) :
   (A∪B).card+X.card≤ C.card+2:=by
  have y:=AB (Cp (Cp a b) p)
  have q:=AL (A∪B) X
  rw[Finset.union_inter_distrib_right] at q
  have:=AM (A∩X) (B∩X)
  omega
 have m:=l e ae be
 have n:=l z az bz
 obtain⟨i,p⟩:=AF.mp (show 0<(A∩B).card by omega)
 obtain⟨r,s⟩:=Br.mp p
 have eq {X:CM α} (h:X⊆C) (y:(A∩X).card≤1) (w:(B∩X).card≤1)
   (f:X.card+1=C.card):X=C.erase i:=by
  have no:i∉X:=by
   intro g
   have Dl:(A∪B)∩X⊆{i}:=by
    intro j z
    obtain⟨j1,j2⟩:=Br.mp z
    apply By.mpr
    rcases Bz.mp j1 with o|o
    ·exact AC.mp y _ (Br.mpr ⟨o,j2⟩) _ (Br.mpr ⟨r,g⟩)
    exact AC.mp w _ (Br.mpr ⟨o,j2⟩) _ (Br.mpr ⟨s,g⟩)
   have q:=AL (A∪B) X
   have:=AB (Cp (Cp a b) h)
   have g':=AB Dl
   rw[AK] at g'
   omega
  exact AS (fun j m↦Bk.mpr ⟨fun d↦no (d▸m),h m⟩)
   (by have:=Au (a r);omega)
 exact (eq e ae be (by omega)).trans (eq z az bz (by omega)).symm
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def adj (x:Fin n):=jd.filter fun y↦1<(D.I x y).card
lemma DC:y∈D.adj x↔1<(D.I x y).card:=by simp[adj]
lemma Ns (x y:Fin n):(D.I x y).card=(D.I y x).card :=
 Finset.card_bij' (fun i _↦Db i) (fun i _↦Db i)
  (fun _ a↦D.turnI a) (fun _ a↦D.turnI a) (by simp[Db]) (by simp[Db])
lemma sym (a:y∈D.adj x):x∈D.adj y :=
 D.DC.mpr (by rw[D.Ns];exact D.DC.mp a)
lemma DY (a:y∈D.adj x):1<(D.H x).card :=
 (D.DC.mp a).trans_le (AB D.isub)
variable [Ze n] (h:OK L)
include h
lemma loopless (a:y∈D.adj x):y≠x:=by
 obtain⟨i,p,_⟩:=BI.mp (D.DC.mp a)
 exact (D.edge h p).ne
lemma Nt (x:Fin n) :
  (∑ y∈D.adj x,((D.I x y).card-1))+delta L x=2*((D.H x).card-1):=by
 rw[Fa (BR _) (fun y _ m↦Gs (le_of_not_gt (mt D.DC.mpr m)))]
 exact (D.Nf h x).1
lemma Nu (c:1<(D.H x).card) :
  (∑ y∈D.adj x,(D.I x y).card)+2+delta L x=2*(D.H x).card+(D.adj x).card:=by
 have e:=BV (s₁:=D.adj x) rfl (fun y a↦Gr
  (show 1≤(D.I x y).card from (D.DC.mp a).le))
 rw[BS,BW,smul_eq_mul] at e
 have u:=D.Nt h x
 omega
lemma deg_two (u:delta L x=0) (c:1<(D.H x).card) :
  2≤(D.adj x).card∧((D.adj x).card=2→ ∀y∈D.adj x,D.I x y=D.H x):=by
 have t:=D.Nu h c
 have Dg (y) (_:y∈D.adj x):(D.I x y).card≤(D.H x).card:=AB D.isub
 have a:=Cf Dg
 rw[BW,smul_eq_mul] at a
 refine⟨?_,fun d y p↦AS D.isub ?_⟩
 ·by_contra! l
  interval_cases (D.adj x).card<;>omega
 ·exact ((BY Dg).mp (by rw[BW,smul_eq_mul,d];omega) y p).ge
lemma Nv {z} (ne:y≠z) (u:delta L y=0) (v:delta L z=0) (x) :
  (D.I x y∩D.I x z).card≤1:=by
 apply AC.mpr
 intro i p j q
 have into {i} (a:i∈D.I x y∩D.I x z):Db i∈D.H y∩D.H z :=
  Br.mpr ⟨D.isub (D.turnI (Br.mp a).1),D.isub (D.turnI (Br.mp a).2)⟩
 have e:=AC.mp (D.No h ne u v) _ (into p) _ (into q)
 simpa[Db] using congrArg Db e
lemma Nw {z} (ne:y≠z) (u:delta L y=0) (v:(D.adj y).card=2)
  (p:y∈D.adj x) :
  (D.I x y∩D.I x z).card≤1:=by
 have q:=D.sym p
 have all:=(D.deg_two h u (D.DY q)).2 v
 obtain⟨w,m,wx⟩: ∃w∈D.adj y,x≠w:=by
  obtain⟨a,r,b,s,t⟩:=BI.mp (show 1<(D.adj y).card by omega)
  by_cases e:x=a
  ·exact⟨_,s,e.symm▸t⟩
  exact⟨_,r,e⟩
 have Em {i} (e:i∈D.I x y):i∈D.I w y:=by
  have a:Db i∈D.I y w:=by rw[all w m];exact D.isub (D.turnI e)
  simpa[Db] using D.turnI a
 by_contra! bad
 obtain⟨i,a,j,b,d⟩:=BI.mp bad
 obtain⟨r,s⟩:=Br.mp a
 obtain⟨k,l⟩:=Br.mp b
 exact D.no_path h d ne wx r k s l (Em r) (Em k)
lemma six (u:delta L x=0) (c:1<(D.H x).card)
  (lin: ∀y∈D.adj x,∀z∈D.adj x,y≠z→(D.I x y∩D.I x z).card≤1) :
  6≤(D.adj x).card:=by
 have t:=D.Nu h c
 rw[u,add_zero] at t
 exact Nq c (fun _ _↦D.isub) (fun _ a↦D.DC.mp a) t lin
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n]
def good (x:Fin n):=(D.adj x).filter fun y↦delta L y=0
def bad (x:Fin n):=(D.adj x).filter fun y↦delta L y≠0
def low (x:Fin n):=(D.good x).filter fun y↦(D.adj y).card=2
lemma qN (x:Fin n):(D.good x).card+(D.bad x).card=(D.adj x).card :=
 Aw _
lemma Dz:y∈D.good x↔y∈D.adj x∧delta L y=0:=Bl
lemma DE:y∈D.bad x↔y∈D.adj x∧delta L y≠0:=Bl
lemma DG:y∈D.low x↔y∈D.good x∧(D.adj y).card=2:=Bl
lemma low_le (x):(D.low x).card≤(D.good x).card :=
 AB (AW _ _)
def pin (x y:Fin n):= ∃z,y≠z∧D.I x y⊆D.I x z
variable (h:OK L)
include h
lemma pin_opp (a:y∈D.adj x) (p:D.pin x y) (q:D.pin y x):False:=by
 obtain⟨z,yz,t⟩:=p
 obtain⟨w,xw,s⟩:=q
 have k {i} (r:i∈D.I x y):i∈D.I w y:=by simpa[Db] using D.turnI (s (D.turnI r))
 obtain⟨i,r,j,m,d⟩:=BI.mp (D.DC.mp a)
 exact D.no_path h d yz xw r m (t r) (t m) (k r) (k m)
lemma scarcity (u:delta L x=0) (c:1<(D.H x).card) (d:(D.adj x).card<6) :
  1≤(D.bad x).card∧((D.bad x).card=1→(D.low x).card<(D.good x).card):=by
 have ex: ∃y∈D.adj x,∃z∈D.adj x,y≠z∧1<(D.I x y∩D.I x z).card:=by
  by_contra! no
  exact (not_le_of_gt d) (D.six h u c no)
 obtain⟨y,a,z,b,e,f⟩:=ex
 have y0:y∉D.low x:=fun m ↦
  (not_le_of_gt f) (D.Nw h e (D.Dz.mp (D.DG.mp m).1).2 (D.DG.mp m).2 a)
 have z0:z∉D.low x:=by
  rw[Bb] at f
  exact fun m↦(not_le_of_gt f) (D.Nw h e.symm (D.Dz.mp (D.DG.mp m).1).2 (D.DG.mp m).2 b)
 have one:(D.bad x).Nonempty:=by
  by_cases r:delta L y=0
  ·exact⟨_,D.DE.mpr ⟨b,fun s↦(not_le_of_gt f) (D.Nv h e r s x)⟩⟩
  exact⟨_,D.DE.mpr ⟨a,r⟩⟩
 refine⟨AF.mpr one,fun g↦ ?_⟩
 by_contra! no
 have eq:D.low x=D.good x:=AS (AW _ _) no
 rw[eq] at y0 z0
 exact e (AC.mp g.le y (D.DE.mpr ⟨a,fun b↦y0 (D.Dz.mpr ⟨a,b⟩)⟩)
  z (D.DE.mpr ⟨b,fun c↦z0 (D.Dz.mpr ⟨b,c⟩)⟩))
lemma pin_two (u:delta L x=0) (d:(D.adj x).card=2) (a:y∈D.adj x) :
  D.pin x y:=by
 obtain⟨r,b,s,f,t⟩:=BI.mp (show 1<(D.adj x).card by omega)
 have all:=(D.deg_two h u (D.DY a)).2 d
 by_cases e:y=r
 ·exact⟨_,e.symm▸t,by rw[all s f];exact D.isub⟩
 exact⟨_,e,by rw[all r b];exact D.isub⟩
lemma Nx (u:delta L x=0) (b:(D.bad x).card=1) (g:(D.good x).card=2)
  (a:y∈D.bad x):D.I x y=D.H x:=by
 obtain⟨r,s,rs,e⟩:=Ar.mp g
 have m:r∈D.good x:=by simp[e]
 have n:s∈D.good x:=by simp[e]
 have k:=D.Nv h rs (D.Dz.mp m).2 (D.Dz.mp n).2 x
 have le:=AB (Cp (D.isub (x:=x) (y:=r)) (D.isub (x:=x) (y:=s)))
 have z:=AL (D.I x r) (D.I x s)
 have j:=D.qN x
 have t:=D.Nu h (D.DY (D.DE.mp a).1)
 have ys (w) (p:w∈D.good x):y≠w:=fun h↦(D.DE.mp a).2 (h.symm▸(D.Dz.mp p).2)
 have v:D.adj x={y,r,s}:=by
  symm
  exact AS (by simp[Ba,(D.DE.mp a).1,
   (D.Dz.mp m).1,(D.Dz.mp n).1]) (by
    rw[AA (by simp[ys r m,ys s n]),AA (by simp[rs]),
     AK];omega)
 rw[v,Ce (by simp[ys r m,ys s n]),Ce (by simp[rs]),Finset.sum_singleton] at t
 rw[←v] at t
 exact AS D.isub (by omega)
lemma Ny (u:delta L x=0) (b:(D.bad x).card=1) (g:(D.good x).card=2)
  (a:y∈D.good x):D.pin x y:=by
 obtain⟨z,p⟩:=AF.mp (show 0<(D.bad x).card by omega)
 exact⟨z,fun e↦(D.DE.mp p).2 (e▸(D.Dz.mp a).2),by rw[D.Nx h u b g p];exact D.isub⟩
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n] (h:OK L)
include h
lemma pin_four (u:delta L x=0) (b:(D.bad x).card=1)
  (g:(D.good x).card=3) (l:(D.low x).card=2) (a:y∈D.good x) (ny:(D.adj y).card≠2) :
  D.pin x y:=by
 obtain⟨e,m⟩:=AF.mp (show 0<(D.bad x).card by omega)
 obtain⟨r,s,rs,t⟩:=Ar.mp l
 have r0:r∈D.low x:=by simp[t]
 have s0:s∈D.low x:=by simp[t]
 have arr {z} (p:z∈D.low x):=(D.Dz.mp (D.DG.mp p).1).1
 have yz {z} (p:z∈D.low x):z≠y:=fun f↦ny (f▸(D.DG.mp p).2)
 have ez {z} (p:z∈D.good x):z≠e:=fun f↦(D.DE.mp m).2 (f▸(D.Dz.mp p).2)
 have re:=ez (D.DG.mp r0).1
 have se:=ez (D.DG.mp s0).1
 have ye:=ez a
 have c:=D.DY (D.DE.mp m).1
 have Di:=D.qN x
 have num:=D.Nu h c
 have eq:D.adj x={r,s,e,y}:=by
  symm
  refine AS (by simp[Ba,arr r0,arr s0,
   (D.DE.mp m).1,(D.Dz.mp a).1]) ?_
  simp[rs,re,se,ye.symm,yz r0,yz s0]
  omega
 rw[eq,Ce (by simp[rs,re,yz r0]),Ce (by simp[se,yz s0]),
  Ce (by simp[ye.symm]),Finset.sum_singleton,←eq] at num
 have lin {z w} (p:z∈D.low x) (n:z≠w) :=
  D.Nw h n (D.Dz.mp (D.DG.mp p).1).2 (D.DG.mp p).2 (arr p)
 refine⟨e,ye,?_⟩
 exact (Nr D.isub D.isub D.isub D.isub (D.DC.mp (arr r0)) (D.DC.mp (arr s0))
  (lin r0 rs) (lin r0 re) (lin r0 (yz r0)) (lin s0 se) (lin s0 (yz s0)) (by omega)).symm.subset
lemma no_low (u:delta L x=0) (c:1<(D.H x).card)
  (Dl:(D.adj x).card=2∨((D.bad x).card=1∧(D.good x).card=2)) :
  (D.low x).card=0:=by
 by_contra! e
 obtain⟨y,p⟩:=AF.mp (Gq e)
 obtain⟨a,b⟩:=D.DG.mp p
 obtain⟨m,n⟩:=D.Dz.mp a
 refine D.pin_opp h m ?_ (D.pin_two h n b (D.sym m))
 exact Dl.elim (fun t↦D.pin_two h u t m) (fun t↦D.Ny h u t.1 t.2 a)
lemma Nz (u:delta L x=0) (b:(D.bad x).card=1)
  (g:(D.good x).card=3) (l:(D.low x).card=2)
  (all: ∀y,delta L y=0→1<(D.H y).card→(D.adj y).card≠2 →
   (D.bad y).card=1∧((D.good y).card=2∨((D.good y).card=3∧(D.low y).card=2))):False:=by
 obtain⟨y,a,r⟩: ∃y∈D.good x,(D.adj y).card≠2:=by
  by_contra! no
  have eq:D.low x=D.good x:=Finset.filter_true_of_mem no
  rw[eq] at l;omega
 obtain⟨m,n⟩:=D.Dz.mp a
 obtain⟨e,f⟩:=all y n (D.DY (D.sym m)) r
 have q:=D.qN x
 have yx:=D.Dz.mpr ⟨D.sym m,u⟩
 refine D.pin_opp h m (D.pin_four h u b g l a r) ?_
 exact f.elim (fun t↦D.Ny h n e t yx) (fun t↦D.pin_four h n e t.1 t.2 yx (by omega))
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n]
def pay (x:Fin n):=(D.good x).card+2*(D.bad x).card-4
def mark (x:Fin n):=if (D.adj x).card=2 then (1:ℕ) else 0
def bare (x:Fin n):=if (D.bad x).card=0 then (1:ℕ) else 0
def single (x:Fin n):=if (D.adj x).card=2 then (D.good x).card else 0
def fee (x:Fin n):= ∑ y∈D.bad x,((D.I x y).card-1)
variable (h:OK L)
include h
lemma fee_le (x):(D.bad x).card≤ D.fee x:=by
 have t (y) (p:y∈D.bad x):1≤(D.I x y).card-1:=by
  have:=D.DC.mp (D.DE.mp p).1
  omega
 simpa[fee] using Cf t
set_option maxHeartbeats 1300000 in
lemma NA (u:delta L x=0) (c:1<(D.H x).card) (DX:(D.bad x).card≤2) :
  (D.good x).card+2*(D.bad x).card+D.single x=4+D.pay x ∧
  2*D.bare x≤ D.pay x∧(D.low x).card≤2*D.pay x+2*D.bare x ∧
  (D.bare x=0→(D.low x).card=2*D.pay x→(D.adj x).card≠2 →
   (D.bad x).card=1∧((D.good x).card=2∨((D.good x).card=3∧(D.low x).card=2))) ∧
  (D.bare x=0→(D.low x).card=2*D.pay x→0<(D.low x).card →
   (D.bad x).card=1∧(D.good x).card=3∧(D.low x).card=2):=by
 have i:=D.qN x
 have j:=(D.deg_two h u c).1
 have k:=D.scarcity h u c
 have t:=D.no_low h u c
 have z:=D.low_le x
 unfold single bare pay
 clear* -i j k t z DX
 split_ifs<;>simp only[Nat.one_ne_zero,false_implies,true_and,and_true]<;>omega
lemma NB (u:delta L x=0) (c:1<(D.H x).card) (DX:(D.bad x).card≤2) :
  5≤2*((D.H x).card-1)+D.fee x+D.single x+D.mark x ∧
  6+2*D.bare x≤2*((D.H x).card-1)+D.fee x+D.single x+2*D.mark x+D.pay x:=by
 have z:=D.fee_le h x
 have i:=D.qN x
 have j:=(D.deg_two h u c).1
 have k:=D.scarcity h u c
 have r:=D.Nt h x
 have t:(D.adj x).card≤2*((D.H x).card-1):=by
  have le (y) (a:y∈D.adj x):1≤(D.I x y).card-1:=by have:=D.DC.mp a;omega
  simpa[u] using (Cf le).trans ((Nat.le_add_right _ _).trans r.le)
 have m (b:(D.bad x).card=1) (g:(D.good x).card=2):(D.H x).card-1≤ D.fee x:=by
  obtain⟨y,a⟩:=AF.mp (show 0<(D.bad x).card by omega)
  unfold fee
  rw[←D.Nx h u b g a]
  exact BK (f:=fun z↦(D.I x z).card-1) (fun _ _↦Gt _) a
 unfold single bare pay mark
 clear* -i j k m t DX c z
 split_ifs<;>omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def J:=jd.filter fun x↦1<(D.H x).card
lemma jmem:x∈D.J↔1<(D.H x).card:=by simp[J]
variable [Ze n]
def O:=D.J.filter fun x↦delta L x=0
def E:=D.J.filter fun x↦delta L x≠0
lemma omem:x∈D.O↔1<(D.H x).card∧delta L x=0:=by simp[O,D.jmem]
lemma emem:x∈D.E↔1<(D.H x).card∧delta L x≠0:=by simp[E,D.jmem]
lemma splitJ:D.O.card+D.E.card=D.J.card:=Aw _
lemma divide (f:Fin n→ ℕ): ∑ x∈D.O,f x+ ∑ x∈D.E,f x= ∑ x∈D.J,f x :=
 Finset.sum_filter_add_sum_filter_not _ _ _
lemma gb (x) :
  D.good x=D.O.filter (fun y↦y∈D.adj x)∧D.bad x=D.E.filter (fun y↦y∈D.adj x):=by
 have go (y) (a:y∈D.adj x):=D.DY (D.sym a)
 constructor
 ·ext y
  rw[D.Dz,Bl,D.omem]
  exact⟨fun⟨a,b⟩↦⟨⟨go _ a,b⟩,a⟩,fun⟨⟨_,b⟩,a⟩↦⟨a,b⟩⟩
 ext y
 rw[D.DE,Bl,D.emem]
 exact⟨fun⟨a,b⟩↦⟨⟨go _ a,b⟩,a⟩,fun⟨⟨_,b⟩,a⟩↦⟨a,b⟩⟩
lemma flip_sum (A B:CM (Fin n)) (f:Fin n→ Fin n→ ℕ) :
  (∑ x∈A,∑ y∈B.filter (fun y↦y∈D.adj x),f x y) =
  ∑ y∈B,∑ x∈A.filter (fun x↦x∈D.adj y),f x y:=by
 simp only[Cc]
 rw[BU]
 exact BV rfl fun y _↦BV rfl fun x _↦if_congr ⟨D.sym,D.sym⟩ rfl rfl
lemma NC:(∑ x∈D.O,(D.low x).card)= ∑ x∈D.O,D.single x:=by
 have e:=D.flip_sum D.O D.O (fun _ y↦D.mark y)
 simp_rw[←(D.gb _).1] at e
 refine Eq.trans ?_ (e.trans ?_)
 ·refine BV rfl fun x _↦ ?_
  simp[mark,low,←Cc]
 refine BV rfl fun x _↦ ?_
 simp[mark,single]
lemma ND:(∑ x∈D.O,(D.bad x).card)= ∑ x∈D.E,(D.good x).card:=by
 have e:=D.flip_sum D.O D.E (fun _ _↦1)
 simpa only[←(D.gb _).1,←(D.gb _).2,BW,smul_eq_mul,mul_one] using e
lemma insideJ:(∑ x∈D.J,((D.H x).card-1))= ∑ x,((D.H x).card-1) :=
 Fa (BR _) fun x _ m↦Gs (le_of_not_gt (mt D.jmem.mpr m))
lemma NE (h:OK L) :
  (∑ x∈D.J,(D.H x).card)+2=4*D.C.card+D.J.card:=by
 have a:=BV (s₁:=D.J) rfl fun x p↦Gr (show 1≤(D.H x).card from (D.jmem.mp p).le)
 rw[BS,D.insideJ,BW,smul_eq_mul] at a
 have:=(D.repeats h).1
 omega
variable (h:OK L)
include h
lemma NF :
  (∑ x∈D.E,delta L x)=2∧D.E.card≤2:=by
 have a:(∑ x∈D.E,delta L x)=2:=by
  rw[←Ng h D]
  refine Fa (BR _) fun x _ m↦ ?_
  by_contra e
  have:=(D.Nf h x).1
  exact m (D.emem.mpr ⟨by omega,e⟩)
 refine⟨a,?_⟩
 have le (x) (m:x∈D.E):1≤ delta L x:=Gq (D.emem.mp m).2
 simpa using (Cf le).trans a.le
lemma bcap (x):(D.bad x).card≤2:=by
 rw[(D.gb x).2]
 exact (AB (AW _ _)).trans (D.NF h).2
lemma all_fees :
  (∑ x∈D.O,D.fee x)+2≤2*(∑ x∈D.E,((D.H x).card-1)):=by
 have e:=D.flip_sum D.O D.E (fun x y↦(D.I x y).card-1)
 simp_rw[←(D.gb _).1,←(D.gb _).2] at e
 unfold fee
 rw[e,←(D.NF h).1,←BS,BD]
 refine Cf fun y a↦ ?_
 rw[(D.NF h).1,←D.Nt h y]
 refine Gj ?_ _
 calc
  _= ∑ x∈D.good y,((D.I y x).card-1) :=
   BV rfl fun x _↦by rw[D.Ns]
  _≤_:=Cg (AW _ _)
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
set_option maxHeartbeats 1800000 in
lemma NG {m k Q j B T U P S:ℕ}
  (many:3≤ m) (ex:k≤2) (bt:B≤ T) (occ:S+2=4*m+j)
  (Ea:P+2+2*Q=4*k+B) (debt:2*U≤ P)
  (Eg:B≤2*P+2*U) (wide:0< U→ k+7≤ j)
  (rigid:U=0→ B=2*P→ B=0)
  (Dl:8*m≤ S+3*Q) (high:3*m+2*T≤ S)
  (slack:8*m+4*T≤ S+7*Q)
  (weight:5*j+6≤8*m+5*k+B+T) (ww:6*j+2*Q+2*U≤8*m+12+2*B+2*T) :
  m=3∧k=2∧Q=3∧(j=5∨j=6):=by
 have b:B≤3*P:=by clear* -Eg debt;omega
 have lo:10*T+2*Q+2*U≤14*m+2*B:=by clear* -high occ ww;omega
 have hi:16*m+22*T+2*U≤40*Q+2*B:=by clear* -slack occ ww;omega
 have r:17*B≤22*Q:=by clear* -lo hi bt;omega
 have g:Q≤5:=by clear* -r b Ea ex;omega
 have h:16*m≤16*Q+2*B+2*T:=by clear* -Dl occ ww;omega
 have d:3≤ Q:=by clear* -h hi many bt;omega
 have kk:k=2:=by clear* -b Ea d r ex;omega
 have f:Q≤4:=by
  by_contra! n
  have e:B=6∧Q=5∧P=2:=by clear* -n r b Ea kk g;omega
  have a:1≤ U:=by clear* -Eg e;omega
  clear* -lo hi e a bt
  omega
 have eq:Q=3:=by
  by_contra n
  have e:Q=4:=by clear* -n f d;omega
  have s:B≤4:=by clear* -lo hi e bt;omega
  have z:U=0:=by
   by_contra! ne
   have a:B=4:=by clear* -debt Ea kk e ne s;omega
   have m4:m≤4:=by clear* -hi e a ne bt;omega
   clear* -m4 ww e a ne wide kk hi
   omega
  clear* -Eg z s e Ea kk rigid
  omega
 have m3:m=3:=by clear* -eq many hi h bt;omega
 clear* -eq kk m3 weight bt Dl occ hi
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n]
def Bsum:= ∑ x∈D.O,D.single x
def Tsum:= ∑ x∈D.O,D.mark x
def Usum:= ∑ x∈D.O,D.bare x
def Psum:=(∑ x∈D.O,D.pay x)+ ∑ x∈D.E,(D.bad x).card
variable (h:OK L)
include h
lemma balance :
  (∑ x∈D.J,(D.adj x).card)+D.Bsum+4*D.E.card=4*D.J.card+D.Psum:=by
 have s:=BV (s₁:=D.O) rfl (fun x a ↦
  (D.NA h (D.omem.mp a).2 (D.omem.mp a).1 (D.bcap h x)).1)
 rw[BS,BS,←BD,D.ND,BS,
  BW,smul_eq_mul] at s
 rw[←D.divide]
 simp_rw[←D.qN,BS,D.ND]
 unfold Bsum Psum
 have:=D.splitJ
 omega
lemma bt:D.Bsum≤ D.Tsum:=by
 unfold Bsum Tsum
 refine Cf fun x a↦ ?_
 have k:=D.scarcity h (D.omem.mp a).2 (D.omem.mp a).1
 have:=D.qN x
 unfold mark single
 split<;>omega
lemma breadth (p:0< D.Usum):D.E.card+7≤ D.J.card:=by
 obtain⟨x,a,z⟩:=Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt p)
 have q:=D.scarcity h (D.omem.mp a).2 (D.omem.mp a).1
 have b:(D.bad x).card=0:=by unfold bare at z;split at z<;>simp_all only[ne_eq,not_true_eq_false]
 have l:D.good x⊂D.O:=by
  refine⟨(by rw[(D.gb x).1];exact AW _ _),fun t↦ ?_⟩
  exact D.loopless h (D.Dz.mp (t a)).1 rfl
 have:=D.splitJ
 have:=D.qN x
 have:=Finset.card_lt_card l
 omega
lemma payments :
  2*D.Usum≤ D.Psum∧D.Bsum≤2*D.Psum+2*D.Usum ∧
  (D.Usum=0→ D.Bsum=2*D.Psum→ D.Bsum=0):=by
 have c (x) (a:x∈D.O):=(D.NA h (D.omem.mp a).2 (D.omem.mp a).1 (D.bcap h x)).2
 have u:=Cf (s:=D.O) (fun x a↦(c x a).1)
 have e:=Cf (s:=D.O) (fun x a↦(c x a).2.1)
 rw[←BD] at u
 rw[D.NC,BS,←BD,←BD] at e
 unfold Usum Psum Bsum
 refine⟨by omega,by omega,fun z t↦ ?_⟩
 have r (x) (a:x∈D.O):=Ca.mp z x a
 have j (x) (a:x∈D.O):(D.low x).card≤2*D.pay x:=by simpa[r x a] using (c x a).2.1
 have k:=(BY j).mp (by rw[D.NC,←BD];omega)
 rw[←D.NC]
 exact BZ fun x a↦by
  by_contra! big
  obtain⟨b,g,l⟩:=(c x a).2.2.2 (r x a) (k x a) (Gq big)
  refine D.Nz h (D.omem.mp a).2 b g l fun y sy cy↦ ?_
  have m:=D.omem.mpr ⟨cy,sy⟩
  exact (c y m).2.2.1 (r y m) (k y m)
lemma weights {Q:ℕ} (Ea:D.Psum+2+2*Q=4*D.E.card+D.Bsum) :
  5*D.J.card+6≤8*D.C.card+5*D.E.card+D.Bsum+D.Tsum ∧
  6*D.J.card+2*Q+2*D.Usum≤8*D.C.card+12+2*D.Bsum+2*D.Tsum:=by
 have w (x) (a:x∈D.O):=D.NB h (D.omem.mp a).2 (D.omem.mp a).1 (D.bcap h x)
 have a:=Cf (s:=D.O) (fun x p↦(w x p).1)
 have b:=Cf (s:=D.O) (fun x p↦(w x p).2)
 simp only[BS,←BD,BW,smul_eq_mul] at a b
 have e:=D.all_fees h
 have d:=(D.repeats h).1
 rw[←D.insideJ,←D.divide] at d
 have k:=(D.NF h).2
 have l:=D.splitJ
 unfold Bsum Tsum Usum
 unfold Psum Bsum at Ea
 constructor<;>omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def Da (i:Tag n):=D.J.filter fun x↦i∈D.H x
def DO (i:Tag n) :=
 (qR (D.S i)).filter fun p↦p.1∈D.adj p.2
lemma dat {p:Fin n×Fin n} :
  p∈D.DO i↔Ai (D.S i) p.1 p.2∧p.1∈D.adj p.2 :=
 Bl.trans (and_congr_left fun _↦ON)
lemma opp_card (i:Tag n):(D.DO i).card=(D.DO (Db i)).card:=by
 have go {j:Tag n} {p} (a:p∈D.DO j):FA p∈D.DO (Db j) :=
  D.dat.mpr ⟨D.OX (D.dat.mp a).1,D.sym (D.dat.mp a).2⟩
 exact Finset.card_bij' (fun p _↦FA p) (fun p _↦FA p) (fun _ a↦go a)
  (fun _ a↦by simpa[Db] using go a) (fun _ _↦rfl) (fun _ _↦rfl)
lemma tilted (A:CM (Fin n)) :
  (∑ i∈D.DN,(A.filter fun x↦i∈D.H x).card)= ∑ x∈A,(D.H x).card:=by
 simp only[EX]
 rw[BU]
 exact BV rfl fun x _↦by rw[←Cc,AV,Bd.mpr D.hsub];simp
lemma NH (i:Tag n) (a:i∈D.DN) :
  (D.DO i).card= ∑ x,((D.adj x).filter fun y↦i∈D.I x y).card:=by
 rw[Ap (f:=jo) (t:=jd) (fun p _↦BC _)]
 refine BV rfl fun x _↦ ?_
 have e:((D.DO i).filter fun p↦p.2=x)=((D.adj x).filter fun y↦i∈D.I x y).image (·,x):=by
  ext ⟨y,z⟩
  by_cases q:z=x
  ·subst z
   simp[D.dat,D.imem,a,and_comm]
  simp[q,Ne.symm q]
 rw[e,Ay _ (fun _ _ h↦congrArg jl h)]
lemma NI (f:Tag n→ ℕ) :
  (∑ A∈D.C,(f (A,true)+f (A,false)))= ∑ i∈D.DN,f i:=by
 simp[DN,Cj,FR]
def sz (A:List (Za n)) :=
 (D.Da (A,true)).card+(D.Da (A,false)).card
def ec (A:List (Za n)):=(D.DO (A,true)).card
variable [Ze n]
def lows:=D.O.filter fun x↦(D.adj x).card=2
def DF (i:Tag n):=D.lows.filter fun x↦i∈D.H x
def tc (A:List (Za n)) :=
 (D.DF (A,true)).card+(D.DF (A,false)).card
lemma low_sum:2*D.Tsum≤ ∑ A∈D.C,D.tc A:=by
 have e:D.Tsum=D.lows.card:=by unfold Tsum lows mark;rw[EX]
 unfold tc
 rw[D.NI (fun i↦(D.DF i).card),e]
 unfold DF
 rw[D.tilted]
 have a:=Cf (show ∀x∈D.lows,2≤(D.H x).card from
  fun x p↦(D.omem.mp (Bl.mp p).1).1)
 simpa[mul_comm] using a
variable (h:OK L)
include h
lemma NJ:(∑ A∈D.C,D.sz A)+2=4*D.C.card+D.J.card:=by
 unfold sz
 rw[D.NI (fun i↦(D.Da i).card)]
 unfold Da
 rw[D.tilted,D.NE h]
lemma edge_sum :
  2*(∑ A∈D.C,D.ec A)+6=(∑ x∈D.J,(D.adj x).card)+8*D.C.card:=by
 have rev:2*(∑ A∈D.C,D.ec A)= ∑ i∈D.DN,(D.DO i).card:=by
  rw[two_mul,←BS,←D.NI]
  refine BV rfl fun A _↦congrArg (_+ ·) ?_
  exact D.opp_card (A,true)
 rw[rev,BV rfl (fun i a↦D.NH i a),BU]
 have per (x:Fin n) :
   (∑ i∈D.DN,((D.adj x).filter fun y↦i∈D.I x y).card) =
   (D.adj x).card+ ∑ y,((D.I x y).card-1):=by
  have e:(∑ y∈D.adj x,((D.I x y).card-1))= ∑ y,((D.I x y).card-1) :=
   Fa (BR _) fun y _ n↦Gs (le_of_not_gt (mt D.DC.mpr n))
  rw[←e,Finset.card_eq_sum_ones (D.adj x),←BS]
  simp only[EX]
  rw[BU]
  refine BV rfl fun y a↦ ?_
  rw[←Cc,AV,Bd.mpr (D.isub.trans D.hsub)]
  simp only[BW,smul_eq_mul,mul_one]
  have:=D.DC.mp a
  omega
 have g: ∑ x∈D.J,(D.adj x).card= ∑ x,(D.adj x).card:=by
  refine Fa (BR _) fun x _ n↦At.mpr ?_
  exact AR.mpr fun y p↦n (D.jmem.mpr (D.DY p))
 simp_rw[per]
 rw[BS,g,add_assoc,(D.repeats h).2]
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
lemma zsize (a:i∈D.DN):(D.Z i).card=i.1.length+2:=by
 rw[←D.DD,Y,D.Di (D.back a),←D.len _ (D.DZ.mp (D.back a))]
 rfl
lemma unmarked (a:i∈D.DN) :
  (D.Z i \ D.J).card+(D.Da i).card=i.1.length+2:=by
 have e:D.Da i=D.Z i∩D.J:=by
  ext x
  simp[Da,D.hmem,a,and_comm]
 rw[e,AI,D.zsize a]
variable [Ze n] (h:OK L)
include h
lemma NK {A} (a:A∈D.C) :
  ∃B:List (Za n),B.length+A.length=L.length ∧
   (∀P∈B,P∈L∧partOf L P≠A)∧2*B.length+3≤(Zk B).card:=by
 obtain⟨P,p,rfl⟩:=(D.cl _).mp a
 let c (X):= !(decide (Pd L P X))
 let B:=L.filter c
 have eq:L.filter (fun X↦ !(c X))=partOf L P:=by simp[c,partOf]
 have mem {X}:X∈B↔X∈L∧ ¬Pd L P X:=by simp[B,c]
 have nb: ∃X,X∈B:=by
  by_contra! no
  have sub:D.C⊆{partOf L P}:=by
   intro V v
   obtain⟨X,x,rfl⟩:=(D.cl _).mp v
   exact By.mpr (part_eq (Pd.rev (by by_contra b;exact no X (mem.mpr ⟨x,b⟩))))
  have s:=AB sub
  rw[AK] at s
  have:=D.many h.2.2.2.2.2.1
  omega
 have Dk:=h.1.1.1
 have r:=h.2.2.2.2.2.2 c
 dsimp only at r
 rw[eq] at r
 refine⟨B,?_,?_,r ⟨P,Dy.mpr ⟨p,.refl _ _⟩⟩ nb ?_ ?_ ?_⟩
 ·rw[←eq]
  exact (List.length_eq_length_filter_add c).symm
 ·intro X x
  obtain⟨m,t⟩:=mem.mp x
  exact⟨m,fun e↦t (Dy.mp (show X∈partOf L P from e▸Dy.mpr ⟨m,.refl _ _⟩)).2⟩
 ·intro X x
  obtain⟨m,t⟩:=Dy.mp x
  exact Dy.mpr ⟨Dk _ m,t.DI (.Em m)⟩
 ·intro X x
  obtain⟨m,t⟩:=mem.mp x
  exact mem.mpr ⟨Dk _ m,fun e↦t (e.DI (.rev (.Em m)))⟩
 exact Pe Dk (fun _ x _ y s↦Dy.mpr ⟨y,(Dy.mp x).2.DI s⟩)
  (fun _ x _ y↦(Dy.mp x).2.rev.DI (Dy.mp y).2)
lemma five {A} (a:A∈D.C):5≤ D.sz A:=by
 obtain⟨B,len,b,r⟩:=D.NK h a
 let W (t:Bool):=D.Z (A,t) \ D.J
 have tg (t):(A,t)∈D.DN:=D.DZ.mpr a
 have uniq {t x} (m:x∈W t) {j} (q:j∈D.H x):j=(A,t):=by
  obtain⟨u,v⟩:=Bw.mp m
  exact AC.mp (le_of_not_gt (mt D.jmem.mpr v)) _ q _ (D.hmem.mpr ⟨tg t,u⟩)
 have dis:Disjoint (W true) (W false):=by
  refine AQ.mpr fun x u v↦ ?_
  have:=uniq u (D.hmem.mpr ⟨tg false,(Bw.mp v).1⟩)
  simp at this
 have sep (t):Disjoint (W t) (Zk B):=by
  refine AQ.mpr fun x u v↦ ?_
  obtain⟨P,p,q⟩:=Dx.mp v
  obtain⟨i,m,d⟩:=D.Eh (b P p).1
  have e:=uniq u (D.hmem.mpr ⟨D.back m,QF.mpr ⟨_,D.flip_mem _ d,q⟩⟩)
  exact (b P p).2 ((D.own m d).trans (show (Db i).1=(A,t).1 from congrArg jl e))
 have sub (t):W t⊆Zk L:=by
  rw[←D.active h]
  exact fun _ u↦Bj.mpr ⟨_,tg t,(Bw.mp u).1⟩
 have sb:Zk B⊆Zk L:=by
  intro x u
  obtain⟨P,p,q⟩:=Dx.mp u
  exact Dx.mpr ⟨_,(b _ p).1,q⟩
 have k:=AB (Cp (Cp (sub true) (sub false)) sb)
 rw[AN (Finset.disjoint_union_left.mpr ⟨sep true,sep false⟩),
  AN dis,h.1.1.2] at k
 have f (t):(W t).card+(D.Da (A,t)).card=A.length+2:=D.unmarked (tg t)
 have:=f true
 have:=f false
 unfold sz
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
lemma NL (i:Tag n):Db (Db i)=i:=by simp[Db]
lemma Ej (a:i∈D.DN):D.Da i⊆D.Z i :=
 fun _ p↦(D.hmem.mp (Bl.mp p).2).2
lemma NM (a:i∈D.DN):D.DO i⊆D.Da (Db i)×ˢD.Da i:=by
 intro p m
 obtain⟨d,r⟩:=D.dat.mp m
 exact Bv.mpr ⟨Bl.mpr ⟨D.jmem.mpr (D.DY (D.sym r)),
   D.hmem.mpr ⟨D.back a,(Qn (D.OX d)).2⟩⟩,
  Bl.mpr ⟨D.jmem.mpr (D.DY r),D.hmem.mpr ⟨a,(Qn d).2⟩⟩⟩
variable [Ze n] (h:OK L)
include h
lemma NO (a:i∈D.DN) (x:Fin n) :
  Zd.CN Ad (D.N x i)≤ Wf L x:=by
 by_cases m:i∈D.H x
 ·have eq:=D.Nc h D.hsub (D.N x) (fun _ _↦D.nsub) (fun _ a↦D.nwide a)
    (J:=D.H x)
  rw[←D.Nd h x] at eq
  rw[Cw (D.star_in x) (Gk eq).symm]
  exact Bi (f:=fun j↦Zd.CN Ad (D.N x j)) m
 have e:D.N x i= ∅ :=AR.mpr fun y p ↦
  m (D.hmem.mpr ⟨a,(Qn (D.nmem.mp p)).2⟩)
 have z:Zd.DQ Ad (∅ :CM (Fin n))= ⊤ :=
  top_unique fun f _↦Zd.UW.mpr ⟨0,0,by simp⟩
 simp[e,Zd.CN,z]
lemma codeg (a:i∈D.DN) (b:j∈D.DN) (ne:x≠y) :
  (D.N x i∩D.N y j).card≤2:=by
 have d:=(WU h.2.1 ne).mono (D.NO h a x) (D.NO h b y)
 by_contra! big
 exact (ne_of_gt big) (Qb (by exact le_of_lt big) d).1
lemma size_cap {A} (a:A∈D.C):D.ec A+4≤2*D.sz A:=by
 let i:=(A,true)
 let R:=D.Da (Db i)
 let T:=D.Da i
 have p:i∈D.DN:=D.DZ.mpr a
 have u:R⊆D.Y i:=by
  have z:=D.Ej (D.back p)
  rw[←D.DD,NL] at z
  exact z
 have v:T⊆D.Y (Db i):=by rw[D.DD];exact D.Ej p
 have DX:=(AB (Bf u v)).trans
  (D.DX h p (D.back p) (by simp[i,Db]))
 have eq:D.sz A=T.card+R.card:=rfl
 have m:=D.five h a
 have l:=AB (D.NM p)
 change D.ec A≤(R×ˢT).card at l
 rw[AG] at l
 by_cases r:1< R.card
 ·by_cases t:1< T.card
  ·have sub:D.DO i⊆Dm (Qh L) R T:=by
    intro q g
    obtain⟨x,y⟩:=Bv.mp (D.NM p g)
    exact Rh.mpr ⟨x,y,D.edge h (D.imem.mpr ⟨p,(D.dat.mp g).1⟩)⟩
   have k:D.ec A≤(Dm (Qh L) R T).card:=AB sub
   have:=OM h.2.2.2.1 r t DX
   omega
  have:=Gp R.card (le_of_not_gt t)
  omega
 have:=Nat.mul_le_mul_right T.card (le_of_not_gt r)
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n]
lemma NP :
  x∈D.DF i↔x∈D.O∧(D.adj x).card=2∧i∈D.H x:=by
 simp[DF,lows,and_assoc]
lemma NQ (i):D.DF i⊆D.Da i:=by
 intro x p
 obtain⟨m,_,t⟩:=D.NP.mp p
 exact Bl.mpr ⟨D.jmem.mpr (D.omem.mp m).1,t⟩
def DB (i):=D.Da i \ D.DF i
variable (h:OK L)
include h
lemma NR (p:x∈D.DF i) :
  D.adj x⊆D.DB (Db i)∧D.adj x⊆D.N x i:=by
 obtain⟨m,d,t⟩:=D.NP.mp p
 obtain⟨c,u⟩:=D.omem.mp m
 have use (y) (a:y∈D.adj x):i∈D.I x y:=by rw[(D.deg_two h u c).2 d y a];exact t
 refine⟨fun y a↦Bw.mpr ⟨Bl.mpr ⟨D.jmem.mpr (D.DY (D.sym a)),
  D.isub (D.turnI (use y a))⟩,fun b↦ ?_⟩,fun y a↦(Bl.mp (use y a)).2⟩
 obtain⟨g,e,_⟩:=D.NP.mp b
 exact D.pin_opp h a (D.pin_two h u d a) (D.pin_two h (D.omem.mp g).2 e (D.sym a))
lemma low_side (a:i∈D.DN) (m:(D.DF i).Nonempty)
  (k:(D.DB (Db i)).card+(D.DB i).card≤2) :
  (D.DB (Db i)).card=2∧(D.DB i).card=0∧(D.DF i).card≤2:=by
 have same {x} (p:x∈D.DF i):D.adj x=D.DB (Db i) :=
  AS (D.NR h p).1 (by rw[(D.NP.mp p).2.1];omega)
 obtain⟨x,p⟩:=m
 have e:(D.DB (Db i)).card=2:=by rw[←same p];exact (D.NP.mp p).2.1
 obtain⟨y,b,z,c,ne⟩:=BI.mp (show 1<(D.DB (Db i)).card by omega)
 refine⟨e,by omega,le_trans (AB ?_) (D.codeg h (D.back a) (D.back a) ne)⟩
 intro w q
 have get {v} (r:v∈D.DB (Db i)):w∈D.N v (Db i) :=
  D.nmem.mpr (D.OX (D.nmem.mp ((D.NR h q).2 (by rw[same q];exact r))))
 exact Br.mpr ⟨get b,get c⟩
lemma high {A} (a:A∈D.C):D.tc A+3≤ D.sz A:=by
 have m:=D.five h a
 have card (b):(D.DB (A,b)).card+(D.DF (A,b)).card=(D.Da (A,b)).card :=
  AH (D.NQ _)
 have t:=card true
 have f:=card false
 unfold tc sz at *
 by_contra! bad
 have one (b:Bool) (z:0<(D.DF (A,b)).card) :
   (D.DB (A,!b)).card=2∧(D.DB (A,b)).card=0∧(D.DF (A,b)).card≤2:=by
  apply D.low_side h (D.DZ.mpr a) (AF.mp z)
  cases b<;>simp only[Db,Bool.not_true,Bool.not_false]<;>omega
 have u:=one true
 have v:=one false
 simp only[Bool.not_true,Bool.not_false] at u v
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
def Half (s t m e:ℕ):Prop :=
 s≤4∧t≤ s∧m≤ s∧e≤ s∧(s=3→ e≤2)∧(s=2→ e≤1) ∧
  (s=1→ e=0)∧(0< e→ t< s)∧(e=4→ t+m≤ s)
def Margin (s t e:ℕ):Prop :=
 e+4≤2*s∧8+3*(e+4)≤7*s∧t+3*(e+4)≤6*s+1 ∧
  (e+4=2*s→ t=0)∧(s=8→ t+3*(e+4)≤6*s)
lemma NS {s t e a b m f} (h:Half a b m f) (l:5≤ s)
  (k:Margin s t e):Margin (s+a) (t+b) (e+f+m):=by
 have aux:f+m≤2*a∧b+3*(f+m)≤6*a ∧
   (0< a→ a≤3→ b+3*(f+m)<6*a):=by
  unfold Half at h
  omega
 unfold Margin at *
 omega
lemma NT {a b e c d m f} (u:Half a b m e) (v:Half c d m f)
  (h:5≤ a+c):Margin (a+c) (b+d) (e+f+m):=by
 unfold Half at *
 unfold Margin
 omega
lemma NU {s t e} (h:5≤ s) (u:Margin s t e) (a:t+3≤ s)
  (w:t+3=s→3≤ t→ e=2*t) :
  8≤ s+3*(2*s-4-e)∧8+2*t≤ s+7*(2*s-4-e):=by
 unfold Margin at *
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Cut
variable {U V W M:CM (Bool×Fin n)} {E K:CM (Fin n×Fin n)}
 {p r:Fin n×Fin n} {x:Bool×Fin n}
def Df (U:CM (Bool×Fin n)) (p:Fin n×Fin n) :=
 (true,p.1)∈U∧(false,p.2)∈U
def touch (x:Bool×Fin n) (p:Fin n×Fin n) :=
 x=(true,p.1)∨x=(false,p.2)
def body (E:CM (Fin n×Fin n)) (U:CM (Bool×Fin n)) :=
 E.filter (Df U)
def atV (E:CM (Fin n×Fin n)) (x:Bool×Fin n) :=
 E.filter (touch x)
def marksOK (E:CM (Fin n×Fin n)) (M:CM (Bool×Fin n)) :=
 (∀p∈E,¬Df M p)∧ ∀x∈M,(atV E x).card≤2
lemma bip (E:CM (Fin n×Fin n)) (U:CM (Bool×Fin n)) :
  4*(body E U).card≤ U.card*U.card:=by
 let B (b:Bool):=jd.filter fun x↦(b,x)∈U
 have s:U.card=(B true).card+(B false).card:=by
  rw[Ap (f:=jl) (t:=jd) (fun _ _↦BC _)]
  have eq (b):U.filter (fun p↦p.1=b)=(B b).image (b,·):=by
   ext ⟨c,x⟩
   by_cases d:c=b
   ·subst c;simp[B]
   simp[d,Ne.symm d]
  rw[FR,eq,eq,Ay _ (fun _ _ e↦congrArg jo e),
    Ay _ (fun _ _ e↦congrArg jo e)]
 have sub:body E U⊆B true×ˢB false:=by
  intro p h
  obtain⟨_,a,b⟩:=Bl.mp h
  exact Bv.mpr ⟨Bl.mpr ⟨BC _,a⟩,Bl.mpr ⟨BC _,b⟩⟩
 have q:=AB sub
 rw[AG] at q
 rw[s]
 nlinarith[sq_nonneg (((B true).card:ℤ)-(B false).card)]
lemma no_match (s:U.card≤4) (z:(body E U).card=4) (a:marksOK E M)
  (m:x∈M) (b:x∈U) (k:p∈E) (o:p∉body E U) (t:touch x p):False:=by
 have q:=bip E (U.erase x)
 have:=Au b
 have c:(U.erase x).card≤3:=by omega
 have w:=Nat.mul_le_mul c c
 have sub:insert p (body E U)⊆body E (U.erase x)∪atV E x:=by
  intro r f
  rcases Bo.mp f with rfl|f
  ·exact BB _ (Bl.mpr ⟨k,t⟩)
  obtain⟨l,i,j⟩:=Bl.mp f
  by_cases y:touch x r
  ·exact BB _ (Bl.mpr ⟨l,y⟩)
  exact BA _ (Bl.mpr ⟨l,Bk.mpr
   ⟨fun e↦y (.inl e.symm),i⟩,Bk.mpr ⟨fun e↦y (.inr e.symm),j⟩⟩)
 have d:=(AB sub).trans (AM _ _)
 rw[AA o] at d
 have:=a.2 x m
 omega
lemma half (s:U.card≤4) (a:marksOK E M)
  (e:K⊆E) (Dj: ∀p∈K,p∉body E U)
  (meet: ∀p∈K,∃x∈U,touch x p)
  (inj: ∀p∈K,∀r∈K,∀x,touch x p→ touch x r→ p=r) :
  Half U.card (M∩U).card K.card (body E U).card:=by
 have t:=AB (Bh (s₁:=M) (s₂:=U))
 have aux (V:CM (Bool×Fin n)) (v: ∀p∈K,∃x∈V,touch x p):K.card≤ V.card:=by
  by_cases ne:K.Nonempty
  case neg => rw[BG.mp ne,An];omega
  haveI:Nonempty (Bool×Fin n):=⟨true,ne.choose.1⟩
  choose! f u w using v
  exact Finset.card_le_card_of_injOn f (fun p m↦u p m)
   (fun p m r n d↦inj p m r n _ (w p m) (d.symm▸w r n))
 have l:=aux U meet
 have b:=bip E U
 have j:(body E U).card≤ U.card∧(U.card=3→(body E U).card≤2) ∧
   (U.card=2→(body E U).card≤1)∧(U.card=1→(body E U).card=0):=by
  clear* -b s
  interval_cases U.card<;>omega
 refine⟨s,t,l,j.1,j.2.1,j.2.2.1,j.2.2.2,?_,?_⟩
 ·intro m
  obtain⟨p,h⟩:=AF.mp m
  obtain⟨z,i,r⟩:=Bl.mp h
  by_contra! no
  have v:=AS (Bh (s₁:=M) (s₂:=U)) no
  have sub:U⊆M:=v▸Bg
  exact a.1 p z ⟨sub i,sub r⟩
 ·intro z
  have w:=aux (U \ M) (by
   intro p m
   obtain⟨x,h,q⟩:=meet p m
   exact⟨x,Bw.mpr ⟨h,fun u↦no_match s z a u h (e m) (Dj p m) q⟩,q⟩)
  have d:=AI U M
  rw[Bb] at d
  omega
end Cut
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Cut
variable {U V W M:CM (Bool×Fin n)} {E K:CM (Fin n×Fin n)}
 {p r:Fin n×Fin n} {x:Bool×Fin n}
def splitAt (R:CM (Bool×Fin n)) (p:Fin n×Fin n) :=
 (true,p.1)∈R↔(false,p.2)∉R
lemma NV (a:marksOK E M) (U):marksOK (body E U) M:=by
 refine⟨fun p m↦a.1 p (Bl.mp m).1,fun x m↦le_trans (AB ?_) (a.2 x m)⟩
 exact AX _ (AW _ _)
lemma combine (R:CM (Bool×Fin n))
  (inW: ∀p∈E,Df W p) (a:marksOK E M) (s:5≤ W.card) (f:(W \ R).card≤4)
  (inj: ∀p∈E,splitAt R p→ ∀r∈E,splitAt R r→ ∀x,touch x p→ touch x r→ p=r)
  (old:5≤(W∩R).card →
   Margin (W∩R).card (M∩(W∩R)).card (body E (W∩R)).card) :
  Margin W.card (M∩W).card E.card:=by
 let U:=W∩R
 let V:=W \ R
 let K:=E \ (body E U∪body E V)
 have info (p) (m:p∈K):p∈E∧p∉body E U∧p∉body E V∧splitAt R p ∧
   (∃x∈U,touch x p)∧(∃x∈V,touch x p):=by
  obtain⟨e,h⟩:=Bw.mp m
  obtain⟨u,v⟩:=not_or.mp (mt Bz.mpr h)
  obtain⟨l,r⟩:=inW p e
  refine⟨e,u,v,?_⟩
  by_cases i:(true,p.1)∈R
  ·have j:(false,p.2)∉R:=fun q↦u (Bl.mpr
    ⟨e,Br.mpr ⟨l,i⟩,Br.mpr ⟨r,q⟩⟩)
   exact⟨iff_of_true i j,⟨_,Br.mpr ⟨l,i⟩,.inl rfl⟩,⟨_,Bw.mpr ⟨r,j⟩,.inr rfl⟩⟩
  have j:(false,p.2)∈R:=by
   by_contra q
   exact v (Bl.mpr ⟨e,Bw.mpr ⟨l,i⟩,Bw.mpr ⟨r,q⟩⟩)
  exact⟨iff_of_false i (not_not.mpr j),⟨_,Br.mpr ⟨r,j⟩,.inr rfl⟩,
   ⟨_,Bw.mpr ⟨l,i⟩,.inl rfl⟩⟩
 have uniq (p) (m:p∈K) (r) (n:r∈K) :=
  inj p (info p m).1 (info p m).2.2.2.1 r (info r n).1 (info r n).2.2.2.1
 have sub:K⊆E:=Finset.sdiff_subset
 have Dl:=half f a sub (fun p m↦(info p m).2.2.1) (fun p m↦(info p m).2.2.2.2.2) uniq
 have c:W.card=U.card+V.card:=(Finset.card_inter_add_card_sdiff W R).symm
 have k:(M∩W).card=(M∩U).card+(M∩V).card:=by
  have h:=Finset.card_inter_add_card_sdiff (s:=M∩W) R
  rw[Finset.inter_assoc,Finset.inter_sdiff_assoc] at h
  exact h.symm
 have d:Disjoint (body E U) (body E V):=by
  intro T t v p m
  have b:=(Bl.mp (show p∈body E U from t m)).2.1
  have g:=(Bl.mp (show p∈body E V from v m)).2.1
  exact ((Bw.mp g).2 (Br.mp b).2).elim
 have e:E.card=(body E U).card+(body E V).card+K.card:=by
  have l:body E U∪body E V⊆E:=Cp (AW _ _) (AW _ _)
  have h:=AH l
  rw[AN d,add_comm] at h
  exact h.symm
 rw[c,k,e]
 by_cases q:5≤ U.card
 ·exact NS Dl q (old q)
 exact NT (half (by omega:U.card≤4) a sub (fun p m↦(info p m).2.1)
  (fun p m↦(info p m).2.2.2.2.1) uniq) Dl (by omega)
end Cut
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Cut
variable {U V W M:CM (Bool×Fin n)} {E K:CM (Fin n×Fin n)}
 {p r:Fin n×Fin n} {x:Bool×Fin n}
def box (A B:CM (Fin n)) :=
 A.image (true,·)∪B.image (false,·)
lemma box_l {A B:CM (Fin n)} {y}:(true,y)∈box A B↔y∈A:=by simp[box]
lemma box_r {A B:CM (Fin n)} {y}:(false,y)∈box A B↔y∈B:=by simp[box]
lemma box_card (A B:CM (Fin n)):(box A B).card=A.card+B.card:=by
 have d:Disjoint (A.image (true,·)) (B.image (false,·)):=by
  simp[AQ]
 rw[box,AN d,Ay _ (fun _ _ e↦congrArg jo e),
  Ay _ (fun _ _ e↦congrArg jo e)]
lemma box_out {A B C D:CM (Fin n)} :
  box A B \ box C D=box (A \ C) (B \ D):=by
 ext ⟨b,x⟩
 cases b<;>simp[box_l,box_r]
lemma NW {A B C D:CM (Fin n)} :
  box A B∩box C D=box (A∩C) (B∩D):=by
 ext ⟨b,x⟩
 cases b<;>simp[box_l,box_r]
lemma bag_end {P:Za n} {x y} (d:Dc P x y) :
  x∈Zb P.Zi∧y∈Zb P.Zj:=by
 obtain⟨i,j,_,rfl,rfl⟩:=d
 exact⟨Bn _ (BC i),Bn _ (BC j)⟩
lemma across {P:Za n} {A B:CM (Fin n)}
  (a:(Zb P.Zi∩A).card=2) (b:(Zb P.Zj∩B).card=2)
  (sq: ∀x∈Zb P.Zi∩A,∀y∈Zb P.Zj∩B,Dc P x y)
  {x y z} (p:Dc P x y) (q:Dc P x z)
  (u:x∈A↔y∉B) (v:x∈A↔z∉B):y=z:=by
 obtain⟨l,r⟩:=bag_end p
 have s:=(bag_end q).2
 by_cases j:x∈A
 ·let R:=Zb P.Zi∩A
  let T:=Zb P.Zj∩B
  have d:(Zb P.Zi \ R).card=2:=by
   rw[AJ Bg,SA,a]
  have e:(Zb P.Zj \ T).card=2:=by
   rw[AJ Bg,SA,b]
  exact Qr d e (QW a b sq Bg)
   (Bw.mpr ⟨r,fun m↦u.mp j (Br.mp m).2⟩)
   (Bw.mpr ⟨s,fun m↦v.mp j (Br.mp m).2⟩) p q
   (fun m↦(Bw.mp m).2 (Br.mpr ⟨l,j⟩))
 exact Qr a b sq
  (Br.mpr ⟨r,by by_contra h;exact j (u.mpr h)⟩)
  (Br.mpr ⟨s,by by_contra h;exact j (v.mpr h)⟩) p q
  (fun m↦j (Br.mp m).2)
lemma matching {P:Za n} {A B:CM (Fin n)}
  (a:(Zb P.Zi∩A).card=2) (b:(Zb P.Zj∩B).card=2)
  (sq: ∀x∈Zb P.Zi∩A,∀y∈Zb P.Zj∩B,Dc P x y)
  (p':Dc P p.1 p.2) (q':Dc P r.1 r.2)
  (u:splitAt (box A B) p) (v:splitAt (box A B) r)
  (x) (t:touch x p) (s:touch x r):p=r:=by
 simp only[splitAt,box_l,box_r] at u v
 rcases p with⟨i,j⟩
 rcases r with⟨k,l⟩
 simp only[touch] at t s
 rcases t with rfl|rfl<;>simp at s<;>subst_vars
 ·exact jj rfl (across a b sq p' q' u v)
 ·exact jj (across (P:=P.CO) b a (fun _ c _ d↦Qs (sq _ d _ c))
   (Qs p') (Qs q') (by tauto) (by tauto)) rfl
end Cut
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Cut
variable {U V W M:CM (Bool×Fin n)} {E K:CM (Fin n×Fin n)}
 {p r:Fin n×Fin n} {x:Bool×Fin n}
lemma cut_bag {P:Za n} {A B:CM (Fin n)}
  (a:(Zb P.Zi∩A).card=2) (b:(Zb P.Zj∩B).card=2)
  (sq: ∀x∈Zb P.Zi∩A,∀y∈Zb P.Zj∩B,Dc P x y)
  (w:W⊆box (Zb P.Zi∪A) (Zb P.Zj∪B))
  (inW: ∀p∈E,Df W p) (marks:marksOK E M) (s:5≤ W.card)
  (cross: ∀p∈E,splitAt (box A B) p→ Dc P p.1 p.2)
  (old:5≤(W∩box A B).card →
   Margin (W∩box A B).card (M∩(W∩box A B)).card (body E (W∩box A B)).card) :
  Margin W.card (M∩W).card E.card:=by
 refine combine _ inW marks s ?_ (fun p e c r f d↦matching a b sq (cross p e c) (cross r f d) c d) old
 refine le_trans (AB (Finset.sdiff_subset_sdiff w (Finset.Subset.refl _))) ?_
 rw[box_out,Finset.union_sdiff_right,Finset.union_sdiff_right,box_card]
 have i:=AI (Zb P.Zi) A
 have j:=AI (Zb P.Zj) B
 rw[a,SA] at i
 rw[b,SA] at j
 omega
lemma tree {F:Za n} {S:List (Za n)}
  (o:Qq F S) (w:W⊆box (Zk S) (Zl S))
  (d:E⊆qR S) (inW: ∀p∈E,Df W p) (marks:marksOK E M) (s:5≤ W.card) :
  Margin W.card (M∩W).card E.card:=by
 induction o generalizing W E with
 | root =>
  let A:CM (Fin n):={F.Zi 0,F.Zi 1}
  let B:CM (Fin n):={F.Zj 2,F.Zj 3}
  have aq:A.card=2:=AE (F.Zi.injective.ne (by decide))
  have bq:B.card=2:=AE (F.Zj.injective.ne (by decide))
  have sub {f:Fin 4↪Fin n} (i j):{f i,f j}⊆Zb f:=by
   simp[Ba,Zb]
  have u:Zb F.Zi∩A=A:=Bd.mpr (sub _ _)
  have v:Zb F.Zj∩B=B:=Bd.mpr (sub _ _)
  refine cut_bag (P:=F) (A:=A) (B:=B) (by rw[u,aq]) (by rw[v,bq]) ?_ ?_ inW marks s ?_ ?_
  ·rw[u,v]
   simp only[A,B,Bo,By]
   rintro _ (rfl|rfl) _ (rfl|rfl)
   ·exact⟨0,2,by decide,rfl,rfl⟩
   ·exact⟨0,3,by decide,rfl,rfl⟩
   ·exact⟨1,2,by decide,rfl,rfl⟩
   ·exact⟨1,3,by decide,rfl,rfl⟩
  ·simpa[Zk,Zl,Za.CO,Finset.union_eq_left.mpr (show A⊆Zb F.Zi from sub _ _),
    Finset.union_eq_left.mpr (show B⊆Zb F.Zj from sub _ _)] using w
  ·intro p m _
   obtain⟨Q,q,r⟩:=ON.mp (d m)
   exact EM.mp q▸r
  ·intro k
   have t:=AB (Bh (s₁:=W) (s₂:=box A B))
   rw[box_card,aq,bq] at t
   omega
 | @step P S ord j ih =>
  refine cut_bag j.1 j.2.1 (fun x a y b↦(j.2.2 x a y b).1) w inW marks s ?_ ?_
  ·intro p m c
   simp only[splitAt,box_l,box_r] at c
   exact (Qo (ON.mp (d m))).resolve_right fun k↦c.mp (Qn k).1 (Qn k).2
  ·intro l
   refine ih Bh ?_ (fun p m↦(Bl.mp m).2) (NV marks _) l
   intro p m
   obtain⟨a,b,c⟩:=Bl.mp m
   apply ON.mpr
   rcases Qo (ON.mp (d a)) with t|t
   ·exact (j.2.2 _ (Br.mpr ⟨(bag_end t).1,box_l.mp (Br.mp b).2⟩)
     _ (Br.mpr ⟨(bag_end t).2,box_r.mp (Br.mp c).2⟩)).2
   exact t
end Cut
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
open Cut
variable [Ze n] (h:OK L)
include h
lemma NX (i) :
  marksOK (D.DO i) (box (D.DF (Db i)) (D.DF i)):=by
 constructor
 ·intro p e m
  have u:=box_l.mp m.1
  have v:=box_r.mp m.2
  exact (Bw.mp ((D.NR h v).1 (D.dat.mp e).2)).2 u
 rintro⟨b,x⟩ a
 cases b
 ·have t:=(D.NP.mp (box_r.mp a)).2.1
  refine le_trans (AB (show atV (D.DO i) (false,x)⊆(D.adj x).image (·,x) from ?_))
   (Ax.trans t.le)
  rintro⟨y,z⟩ p
  obtain⟨e,m⟩:=Bl.mp p
  simp[touch] at m
  subst z
  exact Bn _ (D.dat.mp e).2
 ·have t:=(D.NP.mp (box_l.mp a)).2.1
  refine le_trans (AB (show atV (D.DO i) (true,x)⊆(D.adj x).image (x,·) from ?_))
   (Ax.trans t.le)
  rintro⟨y,z⟩ p
  obtain⟨e,m⟩:=Bl.mp p
  simp[touch] at m
  subst y
  exact Bn _ (D.sym (D.dat.mp e).2)
lemma margin {A} (a:A∈D.C):Margin (D.sz A) (D.tc A) (D.ec A):=by
 let i:=(A,true)
 let W:=box (D.Da (Db i)) (D.Da i)
 have p:i∈D.DN:=D.DZ.mpr a
 have sub:W⊆box (Zk (D.S i)) (Zl (D.S i)):=by
  have u:=D.Ej (D.back p)
  rw[←D.DD,NL] at u
  exact Finset.union_subset_union (Finset.image_mono _ u) (Finset.image_mono _ (D.Ej p))
 have eq:W.card=D.sz A:=by rw[box_card,add_comm];rfl
 have inW (q) (m:q∈D.DO i):Cut.Df W q :=
  ⟨box_l.mpr (Bv.mp (D.NM p m)).1,box_r.mpr (Bv.mp (D.NM p m)).2⟩
 have z:=tree (D.ord i a).choose_spec sub (AW _ _) inW (D.NX h i) (eq.ge.trans' (D.five h a))
 rw[eq] at z
 have rel:(box (D.DF (Db i)) (D.DF i)∩W).card=D.tc A:=by
  rw[NW,Bc.mpr (D.NQ _),Bc.mpr (D.NQ _),
   box_card,add_comm]
  rfl
 rw[rel] at z
 exact z
lemma low_all (a:i∈D.DN) (b:(D.DB i).card=0) :
  (D.DO i).card=2*(D.DF i).card:=by
 have sub:D.Da i⊆D.DF i:=Finset.sdiff_eq_empty_iff_subset.mp (At.mp b)
 rw[D.NH i a,←Fa (BR (D.DF i)) (fun x _ m↦ ?_)]
 ·have eq (x) (p:x∈D.DF i):((D.adj x).filter fun y↦i∈D.I x y).card=2:=by
   obtain⟨u,d,t⟩:=D.NP.mp p
   rw[Finset.filter_true_of_mem (by
    intro y e
    rw[(D.deg_two h (D.omem.mp u).2 (D.omem.mp u).1).2 d y e]
    exact t),d]
  rw[BV rfl eq,BW,smul_eq_mul,mul_comm]
 ·exact At.mpr (AR.mpr fun y p ↦
   m (sub (Bl.mpr ⟨D.jmem.mpr (D.DY (Bl.mp p).1),D.isub (Bl.mp p).2⟩)))
lemma NY (a:i∈D.DN) (m:3≤(D.DF i).card)
  (r:(D.DB i).card+(D.DB (Db i)).card=3) :
  (D.DB i).card=0:=by
 by_contra! big
 have same {x} (p:x∈D.DF i):D.adj x=D.DB (Db i) :=
  AS (D.NR h p).1 (by rw[(D.NP.mp p).2.1];omega)
 obtain⟨x,p⟩:=AF.mp (show 0<(D.DF i).card by omega)
 have e:(D.DB (Db i)).card=2:=by rw[←same p];exact (D.NP.mp p).2.1
 obtain⟨y,b,z,c,ne⟩:=BI.mp (show 1<(D.DB (Db i)).card by omega)
 have le:D.DF i⊆D.N y (Db i)∩D.N z (Db i):=by
  intro w q
  have get {v} (v0:v∈D.DB (Db i)):w∈D.N v (Db i) :=
   D.nmem.mpr (D.OX (D.nmem.mp ((D.NR h q).2 (by rw[same q];exact v0))))
  exact Br.mpr ⟨get b,get c⟩
 have:=(AB le).trans (D.codeg h (D.back a) (D.back a) ne)
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable [Ze n] (h:OK L)
def loss (A:List (Za n)):=2*D.sz A-4-D.ec A
include h
lemma min_rest (a:i∈D.DN) (p:0<(D.DF i).card) :
  2≤(D.DB (Db i)).card:=by
 obtain⟨x,m⟩:=AF.mp p
 exact (D.NP.mp m).2.1.ge.trans (AB (D.NR h m).1)
lemma slack {A} (a:A∈D.C) :
  8≤ D.sz A+3*D.loss A∧8+2*D.tc A≤ D.sz A+7*D.loss A:=by
 apply NU (D.five h a) (D.margin h a) (D.high h a)
 intro e g
 have tg (t):(A,t)∈D.DN:=D.DZ.mpr a
 have u (t):(D.DB (A,t)).card+(D.DF (A,t)).card=(D.Da (A,t)).card :=
  AH (D.NQ _)
 have v:=u true
 have w:=u false
 have c:=D.min_rest h (tg true)
 have d:=D.min_rest h (tg false)
 change 0<(D.DF (A,true)).card→2≤(D.DB (A,false)).card at c
 change 0<(D.DF (A,false)).card→2≤(D.DB (A,true)).card at d
 unfold tc at e g ⊢
 unfold sz at e
 unfold ec
 by_cases p:0<(D.DF (A,true)).card
 ·have r:=D.NY h (tg true) (by omega) (by change (D.DB (A,true)).card+(D.DB (A,false)).card=3;omega)
  rw[D.low_all h (tg true) r];omega
 have r:=D.NY h (tg false) (by omega) (by change (D.DB (A,false)).card+(D.DB (A,true)).card=3;omega)
 rw[D.opp_card,show Db (A,true)=(A,false) from rfl,D.low_all h (tg false) r];omega
lemma loss_eq {A} (a:A∈D.C):D.loss A+4+D.ec A=2*D.sz A:=by
 have k:=D.size_cap h a
 unfold loss
 omega
lemma NZ :
  D.C.card=3∧D.E.card=2∧(∑ A∈D.C,D.loss A)=3 ∧
  (D.J.card=5∨D.J.card=6):=by
 have bal:=D.balance h
 have occ:=D.NJ h
 have g:=D.edge_sum h
 have t:=D.low_sum
 have e:=BV (s₁:=D.C) rfl (fun _ a↦D.loss_eq h a)
 have u:=Cf (s:=D.C) (fun _ a↦(D.slack h a).1)
 have v:=Cf (s:=D.C) (fun _ a↦(D.slack h a).2)
 have w:=Cf (s:=D.C) (fun _ a↦D.high h a)
 simp only[BS,←BD,BW,smul_eq_mul] at e u v w
 have Ea:D.Psum+2+2*(∑ A∈D.C,D.loss A)=4*D.E.card+D.Bsum:=by omega
 obtain⟨x,y,z⟩:=D.payments h
 obtain⟨b,c⟩:=D.weights h Ea
 exact NG (D.many h.2.2.2.2.2.1) (D.NF h).2 (D.bt h) occ Ea x y
  (D.breadth h) z (by omega) (by omega) (by omega) b c
lemma Ma :
  (∀A∈D.C,D.sz A=5∨D.sz A=6) ∧
  (∀A∈D.C,D.ec A+5=2*D.sz A) ∧
  (∑ x∈D.J,(D.adj x).card)+8=4*D.J.card:=by
 obtain⟨m,k,q,j⟩:=D.NZ h
 have occ:=D.NJ h
 have g:=D.edge_sum h
 have e:=BV (s₁:=D.C) rfl (fun _ a↦D.loss_eq h a)
 simp only[BS,←BD,BW,smul_eq_mul] at e
 have f (A) (a:A∈D.C):D.sz A=5∨D.sz A=6:=by
  have r (B) (b:B∈D.C.erase A):=D.five h (Bk.mp b).2
  have z:=Cf r
  rw[BW,smul_eq_mul,Av a] at z
  have:=Cb _ D.sz a
  have:=D.five h a
  omega
 have l (A) (a:A∈D.C):1≤ D.loss A:=by
  have:=f A a
  have:=(D.slack h a).1
  omega
 refine⟨f,fun A a↦ ?_,by omega⟩
 have u:=(BY l).mp (by simp[m,q]) A a
 have:=D.loss_eq h a
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def net:=ji (fun x y↦y∈D.adj x)
def links:=D.net.edgeFinset
def painted:= ∃f:Fin n→ ZMod 2,∀x,∀y∈D.adj x,f x≠f y
variable [Ze n] (h:OK L)
include h
lemma net_adj:D.net.Adj x y↔y∈D.adj x :=
 ⟨fun e↦e.2.elim id D.sym,fun p↦⟨(D.loopless h p).symm,Or.inl p⟩⟩
lemma link:s(x,y)∈D.links↔y∈D.adj x:=by
 unfold links
 rw[Fr,Fs,D.net_adj h]
lemma Mb:D.links.card+4=2*D.J.card:=by
 have eq (x):D.net.neighborFinset x=D.adj x:=by
  ext
  rw[SimpleGraph.mem_neighborFinset,D.net_adj h]
 have k:=D.net.sum_degrees_eq_twice_card_edges
 have s:(∑ x∈D.J,D.net.degree x)= ∑ x,D.net.degree x:=by
  refine Fa (BR _) fun x _ p↦ ?_
  rw[←Fi,eq]
  exact At.mpr (AR.mpr fun y m↦p (D.jmem.mpr (D.DY m)))
 rw[←s] at k
 simp_rw[←Fi,eq] at k
 have:=(D.Ma h).2.2
 unfold links
 omega
lemma has_edge (a:x∈D.J):(D.adj x).Nonempty:=by
 have le (v) (p:v∈D.E):1≤ delta L v:=Gq (D.emem.mp p).2
 have eq:=(BY le).mp (by
  rw[BW,smul_eq_mul,(D.NF h).1,(D.NZ h).2.1])
 by_contra! no
 have c:=D.jmem.mp a
 have s:=D.Nt h x
 rw[no,BX] at s
 have:=eq x (D.emem.mpr ⟨c,by omega⟩)
 omega
lemma Mc {f:Fin n→ ZMod 2} (e: ∀x,∀y∈D.adj x,f x=f y)
  (a:x∈D.J) (b:y∈D.J):f x=f y:=by
 by_contra nxy
 let A:=D.J.filter fun z↦f x=f z
 let B:=D.J.filter fun z↦ ¬f x=f z
 have p:x∈A:=Bl.mpr ⟨a,rfl⟩
 have q:y∈B:=Bl.mpr ⟨b,nxy⟩
 have r (z) (u:z∈A) (t) (v:t∈D.adj z):t∈A :=
  Bl.mpr ⟨D.jmem.mpr (D.DY (D.sym v)),(Bl.mp u).2.trans (e z t v)⟩
 have s (z) (u:z∈B) (t) (v:t∈D.adj z):t∈B :=
  Bl.mpr ⟨D.jmem.mpr (D.DY (D.sym v)),fun g↦(Bl.mp u).2 (g.trans (e z t v).symm)⟩
 have Dg (C:CM (Fin n)) (z) (m:z∈C) (j:z∈D.J)
   (Ei: ∀u∈C,∀v∈D.adj u,v∈C) :
   2≤ C.card∧(∑ v∈C,(D.adj v).card)+C.card≤ C.card*C.card:=by
  obtain⟨w,t⟩:=D.has_edge h j
  refine⟨BI.mpr ⟨_,Ei _ m _ t,_,m,D.loopless h t⟩,?_⟩
  have g (u) (k:u∈C):(D.adj u).card+1≤ C.card:=by
   have d:insert u (D.adj u)⊆C:=AZ k (fun {v}↦Ei u k v)
   rw[←AA (show u∉D.adj u from fun z↦D.loopless h z rfl)]
   exact AB d
  simpa[BS] using Cf g
 obtain⟨i,k⟩:=Dg A _ p a r
 obtain⟨l,t⟩:=Dg B _ q b s
 have z:A.card+B.card=D.J.card:=Aw _
 have d:(∑ v∈A,(D.adj v).card)+(∑ v∈B,(D.adj v).card)= ∑ v∈D.J,(D.adj v).card :=
  Finset.sum_filter_add_sum_filter_not _ _ _
 have j:=(D.NZ h).2.2.2
 have y':=(D.Ma h).2.2
 clear* -i k l t z d j y'
 have aa:A.card≤4:=by omega
 have bb:B.card≤4:=by omega
 interval_cases A.card<;>interval_cases B.card<;>omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def signal (f:Fin n→ ZMod 2) (b:ZMod 2) (e:D.links) :=
 Sym2.lift ⟨fun x y↦f x+f y+b,fun x y↦by simp[add_comm (f x)]⟩ e.val
def fillBit (T:CM (Fin n)) (a:T→ ZMod 2) (x:Fin n) :=
 if m:x∈T then a ⟨x,m⟩ else 0
def Md (T:CM (Fin n)) :
  ((T→ ZMod 2)×ZMod 2) →ₗ[ZMod 2] (D.links→ ZMod 2) where
 toFun a:=D.signal (fillBit T a.1) a.2
 map_add':=by
  intro a b
  ext ⟨e,h⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
   simp only[signal,Sym2.lift_mk,FS,Fy,Fz,fillBit]
   split_ifs<;>abel
 map_smul':=by
  intro c a
  ext ⟨e,h⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
   simp only[signal,Sym2.lift_mk,FU,Prod.smul_fst,Prod.smul_snd,fillBit,RingHom.id_apply]
   split_ifs<;>simp[mul_add]
def quiet (r:je (ZMod 2) (D.links→ ZMod 2)) :=
 ∀f b,r (D.signal f b)=0
variable [Ze n] (h:OK L)
include h
lemma bit_inj (x) (a:x∈D.J) (no: ¬D.painted) :
  Et (D.Md (D.J.erase x)):=by
 let T:=D.J.erase x
 rw[←Fw]
 apply bot_unique
 rintro⟨u,b⟩ m
 let f:=fillBit T u
 have z:D.signal f b=0:=Fx.mp m
 have eq (y) (w) (q:w∈D.adj y):f y+f w+b=0 :=
  congrFun z ⟨s(y,w),(D.link h).mpr q⟩
 have zero:b=0:=by
  by_contra k
  apply no
  refine⟨f,fun y w q↦ ?_⟩
  have t: ∀r s t:ZMod 2,r+s+t=0→ t≠0→ r≠s:=by decide
  exact t _ _ _ (eq y w q) k
 have same (y) (w) (q:w∈D.adj y):f y=f w:=by
  have t: ∀r s:ZMod 2,r+s+0=0→ r=s:=by decide
  exact t _ _ (zero▸eq y w q)
 change (u,b)=0
 refine jj ?_ zero
 funext v
 have e:=D.Mc h same (Finset.mem_of_mem_erase v.property) a
 simpa[f,fillBit,T,v.property] using e
lemma too_few (R:CM (je (ZMod 2) (D.links→ ZMod 2)))
  (sub: ∀r∈R,D.quiet r) (nz:0∉R) (large:D.J.card≤ R.card+2):D.painted:=by
 by_contra no
 have j:=(D.NZ h).2.2.2
 obtain⟨x,a⟩:=AF.mp (show 0< D.J.card by omega)
 let g:=D.Md (D.J.erase x)
 let K:=g.range.dualAnnihilator
 have d:=FE g.range
 rw[Fv (show Et g from D.bit_inj h x a no),
  Fe,Fc,Ff,Fc,
  FN,FN,Av a] at d
 have use (r) (m:r∈insert 0 R):r∈K:=by
  rcases Bo.mp m with rfl|e
  ·exact K.zero_mem
  apply (CC _).mpr
  rintro _ ⟨y,rfl⟩
  exact sub r e _ _
 let b:=(Module.finBasis (ZMod 2) K).equivFun
 let f (r: ↥(insert 0 R)):=b ⟨r.1,use _ r.2⟩
 have inj:Et f:=fun _ _ e↦jA (congrArg (fun k:K↦k.val) (b.injective e))
 have q:=Fintype.card_le_of_injective f inj
 rw[FN,AA nz,Fintype.card_fun,FO,ZMod.card] at q
 have t:=D.Mb h
 change _+Ak (ZMod 2) K=_ at d
 rcases j with j|j
 ·rw[show Ak (ZMod 2) K=1 by omega] at q;omega
 rw[show Ak (ZMod 2) K=2 by omega] at q;omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
def windows (R T:CM (Fin n)) (F:CM (Fin n×Fin n)) :=
 ((R.powersetCard 2)×ˢ(T.powersetCard 2)).filter fun p↦p.1×ˢp.2⊆F
lemma Me {R T:CM (Fin n)} {F} {p} :
  p∈windows R T F↔(p.1⊆R∧p.1.card=2)∧(p.2⊆T∧p.2.card=2)∧p.1×ˢp.2⊆F:=by
 simp[windows,Finset.mem_powersetCard,and_assoc]
lemma Mf {R T:CM (Fin n)} {F}
  (s:F⊆R×ˢT) (Di:R.card+T.card=5∨R.card+T.card=6)
  (e:F.card+5=2*(R.card+T.card)) (le:R.card≤ T.card) :
  R.card+T.card≤(windows R T F).card+4:=by
 let N (i):=T.filter fun j↦(i,j)∈F
 have sub (i):N i⊆T:=AW _ _
 have cnt:F.card= ∑ i∈R,(N i).card:=by
  rw[Ap (f:=jl) (t:=R) (fun _ m↦(Bv.mp (s m)).1)]
  refine BV rfl fun i _↦ ?_
  have a:F.filter (fun p↦p.1=i)=(N i).image (i,·):=by
   ext ⟨j,k⟩
   by_cases c:j=i
   ·subst j
    simp[N]
    exact fun m↦(Bv.mp (s m)).2
   simp[c,Ne.symm c]
  rw[a,Ay _ (fun _ _ h↦congrArg jo h)]
 obtain⟨x,m,f⟩: ∃x∈R,T⊆N x:=by
  by_contra! no
  have b (i) (a:i∈R):(N i).card+1≤ T.card :=
   Finset.card_lt_card (show N i⊂T from⟨sub _,no i a⟩)
  have k:=Cf b
  rw[BS,BW,BW,←cnt,smul_eq_mul,smul_eq_mul] at k
  have l:R.card≤3:=by omega
  clear* -l le Di k e
  interval_cases R.card<;>omega
 let B (i):=((N i).powersetCard 2).image fun S↦(({x,i}:CM (Fin n)),S)
 have d:(↑(R.erase x):Set (Fin n)).PairwiseDisjoint B:=by
  intro i a j b ne
  refine AQ.mpr fun p u v↦ ?_
  obtain⟨Y,_,rfl⟩:=Bm.mp u
  obtain⟨Z,_,q⟩:=Bm.mp v
  have w:i∈({x,j}:CM (Fin n)):=by rw[show ({x,j}:CM (Fin n))={x,i} from congrArg jl q];simp
  exact ne ((Bo.mp w).resolve_left (Bk.mp a).1 |> By.mp)
 have inc:(R.erase x).biUnion B⊆windows R T F:=by
  intro p h
  obtain⟨i,a,b⟩:=Bj.mp h
  obtain⟨u,v⟩:=Bk.mp a
  obtain⟨S,w,rfl⟩:=Bm.mp b
  obtain⟨l,r⟩:=Finset.mem_powersetCard.mp w
  refine Me.mpr ⟨⟨by simp[Ba,m,v],AE u.symm⟩,
   ⟨l.trans (sub _),r⟩,?_⟩
  rintro⟨j,k⟩ p
  obtain⟨q,z⟩:=Bv.mp p
  change j∈({x,i}:CM (Fin n)) at q
  simp at q
  rcases q with rfl|rfl
  ·exact (Bl.mp (f (sub i (l z)))).2
  exact (Bl.mp (l z)).2
 have p:=AB inc
 rw[Al d] at p
 have Dg (i) (_:i∈R.erase x):(N i).card≤(B i).card+1:=by
  unfold B
  rw[Ay _ (fun _ _ e↦congrArg jo e),Finset.card_powersetCard]
  have q:=AB (sub i)
  have l:(N i).card≤6:=by omega
  interval_cases (N i).card<;>decide
 have r:=Cf Dg
 rw[BS,BW,smul_eq_mul,Av m] at r
 have k:=Cb _ (fun i↦(N i).card) m
 have:=AB (sub x)
 rw[cnt,←k] at e
 have pos:=AF.mpr (show R.Nonempty from⟨_,m⟩)
 omega
lemma Mg {R T:CM (Fin n)} {F}
  (s:F⊆R×ˢT) (Di:R.card+T.card=5∨R.card+T.card=6)
  (e:F.card+5=2*(R.card+T.card)):R.card+T.card≤(windows R T F).card+4:=by
 rcases le_total R.card T.card with l|l
 ·exact Mf s Di e l
 let G:=F.image FA
 have inc:G⊆T×ˢR:=by
  intro p a
  obtain⟨q,b,rfl⟩:=Bm.mp a
  exact Bv.mpr (Bv.mp (s b)).symm
 have eq:G.card=F.card:=Ay _ FB
 have v:=Mf inc (by omega) (by omega) l
 have k:(windows T R G).card≤(windows R T F).card:=by
  refine Finset.card_le_card_of_injOn FA ?_ FB.injOn
  intro p m
  obtain⟨a,b,c⟩:=Me.mp m
  refine Me.mpr ⟨b,a,fun q h↦ ?_⟩
  have r:q.swap∈G:=c (Bv.mpr (Bv.mp h).symm)
  obtain⟨z,u,m⟩:=Bm.mp r
  exact FB m▸u
 omega
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
def panes (i:Tag n):=windows (D.Da (Db i)) (D.Da i) (D.DO i)
def rim (p:CM (Fin n)×CM (Fin n)):=(p.1×ˢp.2).image Sym2.mk.uncurry
lemma rim_mem {p:CM (Fin n)×CM (Fin n)} :
  s(x,y)∈rim p↔(x∈p.1∧y∈p.2)∨(y∈p.1∧x∈p.2):=by
 constructor
 ·rintro m
  obtain⟨⟨a,b⟩,r,e⟩:=Bm.mp m
  rcases Gc.mp e with⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact Or.inl (Bv.mp r)
  exact Or.inr (Bv.mp r)
 exact fun t↦t.elim (fun a↦Bm.mpr ⟨(x,y),Bv.mpr a,rfl⟩)
  (fun a↦Bm.mpr ⟨(y,x),Bv.mpr a,Gd⟩)
def readEdge (e:Sym2 (Fin n)):je (ZMod 2) (D.links→ ZMod 2) :=
 if m:e∈D.links then jf ⟨e,m⟩ else 0
def circuit (p:CM (Fin n)×CM (Fin n)) :=
 ∑ e∈rim p,D.readEdge e
variable {p q:CM (Fin n)×CM (Fin n)}
variable [Ze n] (h:OK L)
include h
lemma Mh (a:p∈D.panes i) :
  (∀x∈p.1,∀y∈p.2,y∈D.adj x)∧Disjoint p.1 p.2∧rim p⊆D.links:=by
 have u (x) (m:x∈p.1) (y) (t:y∈p.2):y∈D.adj x :=
  by
   have e:(x,y)∈D.DO i:=(Me.mp a).2.2 (Bv.mpr ⟨m,t⟩)
   exact D.sym (D.dat.mp e).2
 refine⟨u,AQ.mpr fun x m t↦D.loopless h (u x m x t) rfl,?_⟩
 intro e k
 obtain⟨⟨x,y⟩,l,rfl⟩:=Bm.mp k
 exact (D.link h).mpr (u x (Bv.mp l).1 y (Bv.mp l).2)
lemma test_bit (a:p∈D.panes i) (e:Sym2 (Fin n)) :
  D.circuit p (fun r↦if r.val=e then 1 else 0)=if e∈rim p then 1 else 0:=by
 rw[circuit,LinearMap.sum_apply]
 have v (r) (m:r∈rim p):D.readEdge r (fun t↦if t.val=e then 1 else 0) =
   if r=e then 1 else 0:=by
  rw[readEdge,dif_pos ((D.Mh h a).2.2 m)]
  rfl
 rw[BV rfl v]
 simp
lemma Mi (a:p∈D.panes i) (b:q∈D.panes j)
  (eq:D.circuit p=D.circuit q):rim p=rim q:=by
 ext e
 have z:=D.test_bit h a e
 rw[eq,D.test_bit h b] at z
 split_ifs at z<;>simp_all only[one_ne_zero,zero_ne_one,iff_true,iff_false,not_false_eq_true]
lemma Mj (a:p∈D.panes i):D.circuit p≠0∧D.quiet (D.circuit p):=by
 obtain⟨⟨_,u⟩,⟨_,v⟩,w⟩:=Me.mp a
 obtain⟨x,y,xy,r⟩:=Ar.mp u
 obtain⟨z,t,zt,s⟩:=Ar.mp v
 constructor
 ·intro e
  have k:=D.test_bit h a s(x,z)
  rw[e,LinearMap.zero_apply,if_pos (rim_mem.mpr (Or.inl (by simp[r,s])))] at k
  exact zero_ne_one k
 intro f b
 have dis:=(D.Mh h a).2.1
 have inj:Set.InjOn Sym2.mk.uncurry ((p.1×ˢp.2:CM (Fin n×Fin n)):Set (Fin n×Fin n)):=by
  rintro⟨i,j⟩ m ⟨k,l⟩ n e
  rcases Gc.mp e with⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·rfl
  exact (AQ.mp dis (Bv.mp m).1 (Bv.mp n).2).elim
 unfold circuit rim
 rw[Cd inj,LinearMap.sum_apply]
 have q (e) (m:e∈p.1×ˢp.2) :
   D.readEdge (Sym2.mk.uncurry e) (D.signal f b)=f e.1+f e.2+b:=by
  rw[readEdge,dif_pos ((D.Mh h a).2.2 (Bn _ m))]
  rfl
 rw[BV rfl q,Cj,r,s,Ci xy,Ci zt,Ci zt]
 exact (by decide: ∀i j k l m:ZMod 2,(i+k+m+(i+l+m))+(j+k+m+(j+l+m))=0) _ _ _ _ _
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
namespace Board
variable (D:Board L) {i j:Tag n} {P Q:Za n} {x y:Fin n}
variable {p q:CM (Fin n)×CM (Fin n)}
lemma recover (a:p.1.card=2) (b:p.2.card=2) (c:q.1.card=2) (d:q.2.card=2)
  (m:Disjoint q.1 q.2) (e:rim p=rim q):p=q∨p=q.swap:=by
 have cross (x) (u:x∈p.1) (y) (v:y∈p.2) :=
  rim_mem.mp (show s(x,y)∈rim q by rw[←e];exact rim_mem.mpr (.inl ⟨u,v⟩))
 obtain⟨x,u⟩:=AF.mp (show 0< p.1.card by omega)
 obtain⟨y,v⟩:=AF.mp (show 0< p.2.card by omega)
 rcases cross _ u _ v with⟨l,r⟩|⟨l,r⟩
 ·left
  exact jj
   (AS (fun z w↦((cross z w y v).resolve_right
    fun t↦AQ.mp m t.1 r).1) (by omega))
   (AS (fun z w↦((cross x u z w).resolve_right
    fun t↦AQ.mp m l t.2).2) (by omega))
 right
 exact jj
  (AS (fun z w↦((cross z w y v).resolve_left
   fun t↦AQ.mp m l t.2).2) (by exact le_of_eq (d.trans a.symm)))
  (AS (fun z w↦((cross x u z w).resolve_left
   fun t↦AQ.mp m t.1 r).1) (by exact le_of_eq (c.trans b.symm)))
lemma loc (a:i∈D.DN) (m:p∈D.panes i) :
  p.1⊆D.Y i∧p.2⊆D.Z i:=by
 obtain⟨⟨u,_⟩,⟨v,_⟩,_⟩:=Me.mp m
 have e:=D.Ej (D.back a)
 rw[←D.DD,NL] at e
 exact⟨u.trans e,v.trans (D.Ej a)⟩
variable [Ze n] (h:OK L)
include h
lemma Mk (a:i∈D.DN) (b:j∈D.DN) (u:p.1.card=2) (v:p.2.card=2)
  (l:p.1⊆D.Y i∧p.2⊆D.Z i) (r:p.1⊆D.Y j∧p.2⊆D.Z j):i.1=j.1:=by
 by_contra ne
 exact D.Nn h a b ne
  ((show 1< p.1.card by omega).trans_le (AB (BO l.1 r.1)))
  ((show 1< p.2.card by omega).trans_le (AB (BO l.2 r.2)))
lemma Ml {A B} (a:A∈D.C) (b:B∈D.C) (m:p∈D.panes (A,true))
  (n:q∈D.panes (B,true)) (e:D.circuit p=D.circuit q):A=B∧p=q:=by
 have i:(A,true)∈D.DN:=D.DZ.mpr a
 have j:(B,true)∈D.DN:=D.DZ.mpr b
 obtain⟨⟨_,u⟩,⟨_,v⟩,_⟩:=Me.mp m
 obtain⟨⟨_,w⟩,⟨_,z⟩,_⟩:=Me.mp n
 have l:=D.loc i m
 have r:=D.loc j n
 rcases recover u v w z (D.Mh h n).2.1 (D.Mi h m n e) with t|t
 ·subst q
  exact⟨D.Mk h i j u v l r,rfl⟩
 have rev:p.1⊆D.Y (Db (B,true))∧p.2⊆D.Z (Db (B,true)):=by
  rw[t,D.DD,←D.DD (Db (B,true)),NL]
  exact⟨r.2,r.1⟩
 have ab:A=B:=D.Mk h i (D.back j) u v l rev
 subst B
 have Dg:=D.DX h i (D.back i) (by simp[Db])
 rw[D.DD] at Dg
 rw[D.DD,←D.DD (Db (A,true)),NL] at rev
 have sub:=AB (Cp (BO l.1 rev.1)
  (BO rev.2 l.2))
 rw[AN (D.Mh h m).2.1] at sub
 omega
lemma paint:D.painted:=by
 let V:=D.C.sigma fun A↦D.panes (A,true)
 let f:=fun p:Σ _:List (Za n),CM (Fin n)×CM (Fin n)↦D.circuit p.2
 apply D.too_few h (V.image f)
 ·intro r a
  obtain⟨p,m,rfl⟩:=Bm.mp a
  exact (D.Mj h (Bx.mp m).2).2
 ·intro a
  obtain⟨p,m,e⟩:=Bm.mp a
  exact (D.Mj h (Bx.mp m).2).1 e
 have inj:Set.InjOn f ↑V:=by
  rintro⟨A,p⟩ a ⟨B,q⟩ b e
  obtain⟨a,m⟩:=Bx.mp a
  obtain⟨b,n⟩:=Bx.mp b
  obtain⟨rfl,rfl⟩:=D.Ml h a b m n e
  rfl
 rw[Finset.card_image_iff.mpr inj,Finset.card_sigma]
 have le (A) (m:A∈D.C):D.sz A≤(D.panes (A,true)).card+4:=by
  have s:=(D.Ma h).1 A m
  have e:=(D.Ma h).2.1 A m
  have eq:(D.Da (Db (A,true))).card+(D.Da (A,true)).card=D.sz A:=by rw[add_comm];rfl
  unfold ec at e
  rw[←eq] at s e ⊢
  exact Mg (D.NM (i:=(A,true)) (D.DZ.mpr m)) s e
 have k:=Cf le
 rw[BS,BW,smul_eq_mul] at k
 have:=D.NJ h
 have:=(D.NZ h).1
 omega
end Board
end
end LI
namespace LI
section
open Zf
variable {n:ℕ} {L:List (Za n)}
lemma Mm {R T:CM (Fin n)} {F}
  (s:F⊆R×ˢT) (Di:R.card+T.card=5∨R.card+T.card=6)
  (e:F.card+5=2*(R.card+T.card)) (f:Fin n→ ZMod 2)
  (d: ∀p∈F,f p.1≠f p.2) :
  ((∀x∈R,f x=0)∧(∀y∈T,f y≠0)) ∨
  ((∀y∈T,f y=0)∧(∀x∈R,f x≠0)):=by
 let A:=R.filter fun x↦f x=0
 let B:=R.filter fun x↦f x≠0
 let C:=T.filter fun x↦f x=0
 let D:=T.filter fun x↦f x≠0
 have l:A.card+B.card=R.card:=Aw _
 have r:C.card+D.card=T.card:=Aw _
 have sub:F⊆A×ˢD∪B×ˢC:=by
  intro p h
  obtain⟨a,b⟩:=Bv.mp (s h)
  by_cases k:f p.1=0
  ·exact BA _ (Bv.mpr ⟨Bl.mpr ⟨a,k⟩,
    Bl.mpr ⟨b,fun u↦d _ h (k.trans u.symm)⟩⟩)
  have t: ∀u v:ZMod 2,u≠v→ u≠0→ v=0:=by decide
  exact BB _ (Bv.mpr ⟨Bl.mpr ⟨a,k⟩,
   Bl.mpr ⟨b,t _ _ (d p h) k⟩⟩)
 have Dg:=(AB sub).trans (AM _ _)
 rw[AG,AG] at Dg
 have dich:B.card+C.card=0∨A.card+D.card=0:=by
  by_contra! no
  have u:=Nat.mul_self_le_mul_self (show 1≤ B.card+C.card by omega)
  have v:0≤(A.card+D.card-1:ℤ)*(B.card+C.card-1) :=
   mul_nonneg (by omega) (by omega)
  have t:4*(A.card*D.card+B.card*C.card) ≤
    (A.card+D.card)*(A.card+D.card)+(B.card+C.card)*(B.card+C.card):=by
   nlinarith[sq_nonneg ((A.card:ℤ)-D.card),sq_nonneg ((B.card:ℤ)-C.card)]
  rcases Di with z|z <;>
   have a:=congrArg (fun x:ℕ↦x*x) (by omega:A.card+D.card+(B.card+C.card)=R.card+T.card) <;>
   rw[z] at a<;>dsimp at a<;>nlinarith
 rcases dich with h|h
 ·have a:B= ∅ :=At.mp (by omega)
  have b:C= ∅ :=At.mp (by omega)
  left
  constructor
  ·intro x m
   by_contra t
   exact BF x (a▸(show x∈B from Bl.mpr ⟨m,t⟩))
  ·intro x m t
   exact BF x (b▸(show x∈C from Bl.mpr ⟨m,t⟩))
 have a:A= ∅ :=At.mp (by omega)
 have b:D= ∅ :=At.mp (by omega)
 right
 constructor
 ·intro x m
  by_contra t
  exact BF x (b▸(show x∈D from Bl.mpr ⟨m,t⟩))
 ·intro x m t
  exact BF x (a▸(show x∈A from Bl.mpr ⟨m,t⟩))
namespace Board
variable (D:Board L) {i j:Tag n} [Ze n] (h:OK L)
include h
lemma DT (a:i∈D.DN) (b:j∈D.DN) (ne:i.1≠j.1) :
  (D.Da i∩D.Da j).card≤2:=by
 have k:=D.DX h (D.back a) (D.back b) (fun e↦ne (show (Db i).1=(Db j).1 from congrArg jl e))
 rw[D.DD,D.DD] at k
 exact (AB (Bf (D.Ej a) (D.Ej b))).trans k
lemma impossible (D:Board L):False:=by
 obtain⟨m,_,_,Di⟩:=D.NZ h
 obtain⟨f,p⟩:=D.paint h
 have align (A) (a:A∈D.C): ∃b:Bool,
   (∀x∈D.Da (A,b),f x=0)∧(∀x∈D.Da (Db (A,b)),f x≠0):=by
  have s:=(D.Ma h).1 A a
  have e:=(D.Ma h).2.1 A a
  have eq:(D.Da (Db (A,true))).card+(D.Da (A,true)).card=D.sz A:=by rw[add_comm];rfl
  unfold ec at e
  rw[←eq] at e s
  rcases Mm (D.NM (i:=(A,true)) (D.DZ.mpr a)) s e f
    (fun q r↦p _ _ (D.sym (D.dat.mp r).2)) with u|u
  ·exact⟨false,u⟩
  exact⟨true,u⟩
 have top: ∃A∈D.C,D.J.card≤ D.sz A:=by
  by_contra! no
  have t:=Cf (s:=D.C) (fun A a↦(show D.sz A+1≤ D.J.card from no A a))
  rw[BS,BW,BW,smul_eq_mul,smul_eq_mul,m] at t
  have:=D.NJ h
  omega
 obtain⟨A,a,s⟩:=top
 obtain⟨B,b⟩:=AF.mp (show 0<(D.C.erase A).card by rw[Av a];omega)
 obtain⟨ne,t⟩:=Bk.mp b
 obtain⟨u,r,w⟩:=align A a
 obtain⟨v,g,k⟩:=align B t
 have card (X) (b:Bool):(D.Da (X,b)).card+(D.Da (Db (X,b))).card=D.sz X:=by
  cases b<;>simp[sz,Db,add_comm]
 have Eh:D.Da (A,u)∪D.Da (Db (A,u))=D.J:=by
  refine AS (Cp (AW _ _) (AW _ _)) ?_
  rw[AN (AQ.mpr (fun x a b↦w _ b (r _ a))),card]
  exact s
 have use {i} {x} (a:x∈D.Da i):x∈D.Da (A,u)∨x∈D.Da (Db (A,u)) :=
  Bz.mp (Eh.symm▸(show x∈D.J from (Bl.mp a).1))
 have l:D.Da (B,v)⊆D.Da (A,u) :=
  fun _ m↦(use m).resolve_right fun n↦w _ n (g _ m)
 have q:D.Da (Db (B,v))⊆D.Da (Db (A,u)) :=
  fun _ m↦(use m).resolve_left fun n↦k _ m (r _ n)
 have x:=D.DT h (i:=(B,v)) (j:=(A,u)) (D.DZ.mpr t) (D.DZ.mpr a) ne
 have y:=D.DT h (i:=Db (B,v)) (j:=Db (A,u)) (D.DZ.mpr t) (D.DZ.mpr a) ne
 rw[Bc.mpr l] at x
 rw[Bc.mpr q] at y
 have z:=D.five h t
 rw[←card B v] at z
 omega
end Board
end
end LI
namespace LI
lemma Mn {n Zg:ℕ} [Ze n] (hn:6≤ n)
  (gen:Vt (Ad (n:=n))) (genT:Aa.CQ (Ad (n:=n)))
  (Zh:Fin (Zg+1)→ CL (Fin n)) (ending:Zh (jy Zg)= ⊤)
  (hstep: ∀i:Fin Zg,GC (Zh i.castSucc) (Zh i.succ))
  (W: ∀i:Fin Zg,Ae (Zh i.castSucc) (Zh i.succ))
  (defect:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4) (residue:n % 4=2)
  (profile: ∀k,Ah (We (Vi W k.castSucc)) ((W k).CP.CN⊔(W k).CP.CO.CN) =
   4*(Ak ℚ (VI (-1) (Zh k.castSucc))-Ak ℚ (VI (-1) (Zh k.succ)))) :
  ∃k:Fin Zg,∃R,Zc.CR (Su (Vi W k.castSucc)) R ∧
   SL (Zh k.castSucc) R=R ∧
   Zb (W k).CP.Zi∪Zb (W k).CP.Zj⊆R ∧
   Af (Vi W k.castSucc) ∧
   Ak ℚ (VI (-1) (Zh k.castSucc))+(Zh k.castSucc).edgeSet.ncard=2*n ∧
   (El (Ru (Vi W k.castSucc) R)) ∧
   ¬qd (Zf.qf (Zh k.castSucc) R R):=by
 let b (i:Fin (Zg+1)):=Ak ℚ (VI (-1) (Zh i))
 let gaining (k:Fin Zg):=b k.succ< b k.castSucc
 have start:=Rt hn gen ending hstep W defect residue
 have fullDrop (i:Fin Zg) (g:gaining i) :
   Ah (We (Vi W i.castSucc)) ((W i).CP.CN⊔(W i).CP.CO.CN)=4:=by
  have le:=(VO (by norm_num:(-1:ℚ)* -1=1) (W i)).2
  change b i.castSucc≤ b i.succ+1 at le
  rw[profile i]
  change 4*(b i.castSucc-b i.succ)=4
  change b i.succ< b i.castSucc at g
  omega
 have someNeutral: ∃k,¬gaining k:=by
  by_contra! g
  have last:=(Qa W (jy Zg) start (fun k _↦⟨g k,fullDrop k (g k)⟩)).2
  rw[ending,←Fj,FH,
   Fh,FO,Nat.choose_two_right] at last
  have lower:n*5≤ n*(n-1):=Gp n (by omega)
  omega
 let e (d:ℕ):= ∃k:Fin Zg,k.val=d∧ ¬gaining k
 have ex: ∃d,e d:=by obtain⟨k,h⟩:=someNeutral;exact⟨k.val,k,rfl,h⟩
 obtain⟨k,hk,ng⟩:=Nat.find_spec ex
 have earlier (i:Fin Zg) (hi:i.castSucc< k.castSucc):gaining i:=by
  by_contra ni
  have low:=Nat.find_min' ex (show e i.val from⟨i,rfl,ni⟩)
  change i.val< k.val at hi
  omega
 obtain⟨ind,qa⟩:=Qa W k.castSucc start (fun i hi↦⟨earlier i hi,fullDrop i (earlier i hi)⟩)
 have DV:Ah (We (Vi W k.castSucc)) ((W k).CP.CN⊔(W k).CP.CO.CN)=0:=by
  rw[profile k]
  change ¬b k.succ< b k.castSucc at ng
  change 4*(b k.castSucc-b k.succ)=0
  omega
 obtain⟨R,r,self,Df⟩:=RZ (by omega) gen genT W k
  (WA Zh ending hstep _) defect ind qa DV
 have no:=Pk (W k) Df
 exact⟨k,R,r,self,Df,ind,qa,by by_contra comp;exact no (Pj gen genT ind (Vj W _)
  (VS W _) (Vk W _) qa r self comp),no⟩
end LI
namespace LI
lemma answer :
  ∀n:ℕ,HasWeakSaturationNumber n (proposedValue n):=by
 apply fullFormulaOfNoDefectFour
 intro n hn res G sat bad
 obtain⟨Zg,Zh,start,ending,step⟩:=sat
 obtain⟨t,inj,gen,tr⟩:=SG n
 letI:Ze n:=⟨t,inj⟩
 let W:=fun i↦Classical.choice (Wt (step i))
 have d:4*((Zh 0).edgeSet.ncard:ℤ)+6=7*n+4:=by rw[start];omega
 rcases UK (by omega) gen Zh ending step W d res with DU|mixed
 ·obtain⟨k,R,b,self,u,ind,qa,many,no⟩ :=
   Mn (by omega) gen tr Zh ending step W d res DU
  obtain⟨f,h⟩:=OL gen tr ind (Vj W _) (VS W _)
   (Vk W _) qa b self no
  obtain⟨D⟩:=OS h
  exact Board.impossible h D
 ·obtain⟨i,j,gi,di,gj,dj,pj,sum,others⟩:=mixed
  exact mixed_excluded (by omega) gen tr Zh ending step W d res i j gi di gj dj pj others
end LI
end
end OMA.S_opg_weak_saturation_of_the_cube_in_the_clique
theorem OMA.solution : type_of% @OMA.S_opg_weak_saturation_of_the_cube_in_the_clique.main := OMA.S_opg_weak_saturation_of_the_cube_in_the_clique.LI.answer
