import OMAReductions.R_erdos_1156_R4
namespace OMA.S_erdos_1156
open Filter Classical
open Finset renaming card_biUnion->iC,card_biUnion_le->ek,card_eq_zero->gx,card_fin->bB,card_image_le->iX,card_insert_of_notMem->dR,card_le_card->aC,card_le_card_of_injOn->lI,card_le_univ->gA,card_pair->kZ,card_pos->cZ,card_powersetCard->aP,card_product->iT,card_sdiff_of_subset->dV,card_singleton->gj,disjoint_iff_inter_eq_empty->aQ,disjoint_left->bg,eq_of_subset_of_card_le->aL,ext_iff->dO,filter_subset->aJ,insert_subset->iH,inter_subset_left->aN,inter_subset_right->cO,mem_biUnion->bN,mem_filter->ac,mem_image->bG,mem_image_of_mem->hS,mem_insert->gM,mem_powerset->gw,mem_powersetCard->ah,mem_product->gJ,mem_range->ky,mem_sdiff->ag,mem_singleton->eg,mem_singleton_self->jy,mem_union->bF,mem_univ->hR,not_nonempty_iff_eq_empty->gT,sdiff_subset->aO,sdiff_subset_sdiff->dk,sdiff_union_of_subset->jL,single_le_sum->gD,singleton_subset_iff->dJ,subset_biUnion_of_mem->gQ,subset_union_left->fK,subset_union_right->gP,subset_univ->bT,sum_add_distrib->aH,sum_boole->jM,sum_comm->fE,sum_congr->aX,sum_div->lS,sum_fiberwise_of_maps_to->hH,sum_filter->bv,sum_le_sum->aE,sum_le_sum_of_subset_of_nonneg->ao,sum_sub_distrib->bC,union_subset->mN
open Fintype renaming card->iE,card_fin->kW
open _root_.Nat renaming add_sub_cancel->kA,add_sub_of_le->kN,card_Icc->lq,cast_add->dI,cast_choose_two->cG,cast_le->aB,cast_mul->ku,cast_one->kj,cast_pos->eJ,cast_sub->gX,cast_succ->nB,cast_sum->fu,choose_le_pow->fd,choose_pos->fF,choose_succ_right_eq->fX,le_succ->mQ,mul_le_mul->ig,mul_le_mul_left->eI,mul_le_mul_right->lM,one_le_cast->mR,sub_le->cJ,zero_le->lK
open Real renaming exp_add->lB,exp_neg->nh,exp_pos->iB,log_div->ko,log_exp->nj,log_le_log->gL,log_le_log_iff->fD,log_le_sub_one_of_pos->cX,log_mul->fj,log_nonneg->lA,log_pow->hL,log_rpow->eX,log_two_gt_d9->gG,log_two_lt_d9->hI,rpow_add->hN,rpow_natCast->fH,rpow_pos_of_pos->jX
open Set renaming MapsTo->lX
open _root_ renaming add_zero->hO,div_le_iff₀->bW,div_mul_cancel₀->bI,div_pos->kL,if_neg->bA,if_pos->aZ,le_add_of_nonneg_left->ej,le_add_of_nonneg_right->bJ,le_div_iff₀->dC,le_mul_of_one_le_right->gy,le_of_eq->gN,le_total->jC,le_trans->aM,lt_of_not_ge->jI,min_eq_right->mM,min_le_left->gC,mul_add->eV,mul_assoc->aT,mul_comm->cY,mul_div_assoc->hJ,mul_div_cancel₀->gZ,mul_le_mul->bk,mul_le_of_le_one_right->eT,mul_left_comm->dZ,mul_nonneg->ak,mul_pow->mX,mul_sub->mB,mul_zero->ei,nsmul_eq_mul->aD,one_div->eZ,one_div_le_one_div_of_le->bV,one_le_pow₀->fW,pow_nonneg->iL,pow_one->jO,pow_pos->jE,pow_succ->iK,sq_nonneg->bH,sub_le_self->eD,sub_mul->nI,true_and->jF,zero_mul->eL
noncomputable section
alias⟨O6,O7⟩:=ac
alias⟨O8,O9⟩:=ah
alias⟨P0,P1⟩:=ag
alias⟨P2,P3⟩:=aB
alias⟨P6,P7⟩:=eJ
alias⟨P8,P9⟩:=cZ
alias⟨Q0,Q1⟩:=bG
alias⟨Q6,Q7⟩:=bg
alias⟨Q8,Q9⟩:=bN
alias⟨R5,_⟩:=aQ
alias⟨R8,R9⟩:=gw
alias⟨S1,S2⟩:=bF
alias⟨S3,S4⟩:=ky
alias⟨_,S6⟩:=dJ
alias⟨S7,S8⟩:=gJ
alias⟨S9,_⟩:=dO
alias⟨T6,_⟩:=gM
alias⟨T7,_⟩:=gT
alias mulR := mul_le_mul_of_nonneg_right
alias mulL := mul_le_mul_of_nonneg_left
alias powL := pow_le_pow_left₀
alias powR := pow_le_pow_right₀
alias castNN := Nat.cast_nonneg
alias cancelL := le_of_mul_le_mul_left
alias cancelR := le_of_mul_le_mul_right
alias expInc := Real.rpow_le_rpow_of_exponent_le
abbrev Graph (n:ℕ):=SimpleGraph (Fin n)
def powN (n:ℕ) (x:ℝ):=(n:ℝ)^x
def err (n:ℕ):ℝ:=min (1/100) (1/Real.log n)
def L (n:ℕ):ℝ:=Real.log n/Real.log 2
def g (n:ℕ):ℝ:=2*L n-2*Real.log (L n)/Real.log 2-2
def Win (n k:ℕ):Prop:=
 2<=k∧k<=n∧|(n:ℝ)/k-g n|<=1/Real.sqrt (L n)
def Base (n k:ℕ):Prop:=Win n (k+1)
variable {n:ℕ}
def pr (n:ℕ) (A:Graph n->Prop):ℝ:=
 ((Finset.univ.filter A).card:ℝ)/(Fintype.card (Graph n):ℝ)
def num {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
 ((s.filter P).card:ℝ)
def mass {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
 num s P/s.card
def av {α:Type} (s:Finset α) (Z:α->ℝ):ℝ:=
 (∑ a∈s,Z a)/s.card
def fiber {β:Type} [DecidableEq β] (Y:Graph n->β) (b:β):=
 Finset.univ.filter fun G=>Y G=b
theorem L7 {α:Type} (s:Finset α) (P:α->Prop) :
   num s P=∑ x∈s,if P x then (1:ℝ) else 0:=by
 rw[<-bv]
 simp[num]
def ε:ℝ:=1/100
abbrev Block (n:ℕ):=Finset (Fin n)
abbrev Fam (n:ℕ):=Finset (Block n)
abbrev Item (n:ℕ):=Fam n×Fam n
def indep (G:Graph n) (U:Block n):Prop:=
 ∀ u∈U,∀ v∈U,¬ G.Adj u v
def proper (G:Graph n) (P:Fam n):=∀ U∈P,indep G U
def family (a:ℕ) (G:Graph n):Fam n:=
 Finset.univ.filter fun U=>U.card=a∧indep G U
def d (a:ℕ):ℝ:=Nat.choose a 2
def nu (M a:ℕ):ℝ:=(Nat.choose M a:ℝ)*(2:ℝ)^(-d a)
def pwr (a:ℕ):ℝ:=(2:ℝ)^a
def allG (n:ℕ):Finset (Graph n):=Finset.univ
def fibers (a:ℕ) (H:Fam n):=fiber (family a) H
def tiny (n:ℕ):=powN n (1/1000)
structure RangeOK (n b:ℕ) (x:ℝ):Prop where
 mean:nu n b=powN n x
 lo:504/1000<=x
 hi:x<=151/100
 gap:2378/1000<=(b:ℝ)-g n∧(b:ℝ)-g n<=3378/1000
 big:10^16<=Real.log n
 bL:19999/10000*L n<=b∧(b:ℝ)<=20001/10000*L n
 small:L n<=tiny n∧(b:ℝ)<=tiny n∧Real.log n<=tiny n∧1000<=tiny n
section
open Real
theorem facLog {a:ℕ} (ha:0 < a) :
   (a:ℝ)*log a-a<=log (a.factorial:ℝ) ∧
   log (a.factorial:ℝ)<=a*log a-a+1+log a:=by
 induction a with
 | zero=>omega
 | succ a ih=>
   by_cases hz:a=0
   · subst a
     norm_num
   have hp:(0:ℝ) < a:=eJ.mpr (by omega)
   have hp':0 < (a.factorial:ℝ):=eJ.mpr (Nat.factorial_pos _)
   have hs:0 < (a:ℝ)+1:=by positivity
   have h₁:=cX (show 0 < ((a:ℝ)+1)/a by positivity)
   have h₂:=cX (show 0 < (a:ℝ)/(a+1:ℝ) by positivity)
   rw[ko hs.ne' hp.ne'] at h₁
   rw[ko hp.ne' hs.ne'] at h₂
   have h₃:=mulR h₁ hp.le
   have h₄:=mulR h₂ hs.le
   rw[nI,nI,bI _ hp.ne'] at h₃
   rw[nI,nI,bI _ hs.ne'] at h₄
   rw[Nat.factorial_succ,ku,nB,fj hs.ne' hp'.ne']
   obtain⟨ih₁,ih₂⟩:=ih (by omega)
   constructor <;> linarith only[ih₁,ih₂,h₃,h₄]
lemma stepLog {u v:ℝ} (hu:0<u) (hv:0<v) (h:u<=10001/10000*v) :
   log u<=log v+1/10000:=by
 have t:=cX (kL hu hv)
 rw[ko hu.ne' hv.ne'] at t
 linarith only[t,(bW hv).mpr h]
lemma nuLog {b:ℕ} (hp:0 < b) (hn:20000*(b:ℝ)<=n)
   (hb:1+log b<=(b:ℝ)/10000) :
   let t:=log n-log b+1-((b:ℝ)-1)*log 2/2
   (b:ℝ)*(t-2/10000)<=log (nu n b)∧log (nu n b)<=b*t:=by
 intro t
 have bp:(0:ℝ)<b:=by positivity
 have bn:b<=n:=by exact_mod_cast (show(b:ℝ)<=n by linarith)
 have y:0 < ((n+1-b:ℕ):ℝ):=eJ.mpr (by omega)
 have nn:(0:ℝ)<n:=by linarith
 have a:=stepLog nn y (by rw[gX (by omega),nB];linarith)
 have c:(0:ℝ) < n.choose b:=eJ.mpr (fF bn)
 have f:0 < (b.factorial:ℝ):=eJ.mpr (Nat.factorial_pos _)
 have i:=gL (kL (jE y b) f) (Nat.pow_le_choose b n)
 have j:=gL c (Nat.choose_le_pow_div b n)
 rw[ko (by positivity) f.ne',hL] at i j
 unfold nu d
 rw[fj c.ne' (by positivity),eX (by norm_num),cG]
 obtain⟨k,l⟩:=facLog hp
 dsimp[t]
 constructor <;> linarith only[i,j,k,l,hb,mulL a bp.le]
lemma largeScale (hn:10^16<=log n) :
   10^16<=L n∧L n<=2*log n∧log (L n)<=L n/100000 ∧
   1000000*log n<=(n:ℝ)∧log n=L n*log 2:=by
 have a:=gG
 have b:=hI
 have e:log n=L n*log 2:=(bI _ (by linarith only[a])).symm
 have h:10^16<=L n:=by
   apply cancelR _ (show 0 < log 2 by linarith)
   linarith only[hn,e,b]
 have p:0 < L n:=by linarith
 have t:=log_le_self (show 0<=L n/1000000 by positivity)
 rw[ko p.ne' (by norm_num)] at t
 refine⟨h,by nlinarith only[a,h,e],?_,?_,e⟩
 · linarith only[t,h,log_le_self (by norm_num:(0:ℝ)<=1000000)]
 have np:(0:ℝ)<n:=by
   by_contra! h₀
   have:=le_antisymm h₀ (castNN n)
   rw[this,log_zero] at hn
   norm_num at hn
 have u:=add_one_le_exp (log n/2)
 have v:exp (log n/2)^2=n:=by rw[sq,<-lB,add_halves,exp_log np]
 nlinarith only[u,v,hn,bH (exp (log n/2)-10^7)]
end
def pairs (U:Block n):=U.powersetCard 2
def inside (P:Fam n):=P.biUnion pairs
def absent (G:Graph n) (R:Block n):=(pairs R).filter (indep G)
theorem pairAbsent (G:Graph n) {v w:Fin n} (h:v≠w) :
   ({v,w}:Block n)∈absent G Finset.univ↔¬ G.Adj v w:=by
 constructor
 · intro hv
   exact(ac.mp hv).2 v (by simp) w (by simp)
 intro hv
 refine ac.mpr ⟨ah.mpr
   ⟨bT _,kZ h⟩,?_⟩
 intro a ha b hb
 simp only[gM,eg] at ha hb
 rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
 · exact G.irrefl
 · exact hv
 · exact λ h=>hv h.symm
 exact G.irrefl
theorem proper_iff (G:Graph n) (P:Fam n) :
   proper G P↔inside P⊆absent G Finset.univ:=by
 constructor
 · intro hp U hu
   obtain⟨V,hV,hU⟩:=bN.mp hu
   obtain⟨hs,hc⟩:=ah.mp hU
   exact ac.mpr ⟨ah.mpr ⟨bT _,hc⟩,
     λ v hv w hw=>hp V hV v (hs hv) w (hs hw)⟩
 intro hp V hV a ha b hb hab
 have hs:({a,b}:Block n)⊆V:=iH ha (dJ.mpr hb)
 exact(pairAbsent G hab.ne).mp (hp (bN.mpr
   ⟨V,hV,ah.mpr ⟨hs,kZ hab.ne⟩⟩)) hab
theorem realize (R:Fam n) (hr:R⊆pairs Finset.univ) :
   ∃ G:Graph n,absent G Finset.univ=R:=by
 let G:Graph n:={
   Adj:=λ v w=>v≠w∧({v,w}:Block n)∉R
   symm:=by
     constructor
     intro v w h
     exact⟨h.1.symm,by rw[show({w,v}:Block n)={v,w} by ext;simp[or_comm]];exact h.2⟩
   loopless:=by constructor;exact λ _ h=>h.1 rfl
 }
 refine⟨G,?_⟩
 ext U
 by_cases hu:U∈pairs (Finset.univ:Block n)
 · obtain⟨a,b,h,rfl⟩:=Finset.card_eq_two.mp (ah.mp hu).2
   rw[pairAbsent G h]
   change (¬ (a≠b∧({a,b}:Block n)∉R))↔_
   simp[h]
 exact iff_of_false (λ h=>hu (ac.mp h).1) (λ h=>hu (hr h))
theorem inside_sub (P:Fam n):inside P⊆pairs Finset.univ:=by
 intro U hu
 obtain⟨V,_,hV⟩:=bN.mp hu
 exact Finset.powersetCard_mono (bT _) hV
theorem countProper (P:Fam n) :
   ((allG n).filter λ G=>proper G P).card =
     2^((pairs (Finset.univ:Block n)).card-(inside P).card):=by
 let E:=pairs (Finset.univ:Block n)
 let F:=inside P
 have hf:F⊆E:=inside_sub P
 rw[<-dV hf,<-Finset.card_powerset]
 refine Finset.card_bij (λ G _=>absent G Finset.univ\F) ?_ ?_ ?_
 · intro G _
   exact gw.mpr λ e he=>ag.mpr
     ⟨(ac.mp (ag.mp he).1).1,(ag.mp he).2⟩
 · intro G hG D hD he
   have hg:=(proper_iff G P).mp (ac.mp hG).2
   have hd:=(proper_iff D P).mp (ac.mp hD).2
   have he':absent G Finset.univ=absent D Finset.univ:=by
     rw[<-jL hg,<-jL hd]
     exact congrArg (λ B=>B∪F) he
   ext a b
   by_cases h:a=b
   · subst b
     simp
   have hi:=pairAbsent G h
   rw[he',pairAbsent D h] at hi
   exact not_iff_not.mp hi.symm
 intro R hr
 have hs:=gw.mp hr
 have hu:R∪F⊆E:=mN (hs.trans aO) hf
 obtain⟨G,hg⟩:=realize _ hu
 refine⟨G,ac.mpr ⟨hR _,(proper_iff G P).mpr
   (by rw[hg];exact gP)⟩,?_⟩
 rw[hg]
 ext e
 simp only[ag,bF]
 exact⟨λ h=>h.1.resolve_right h.2,λ h=>
   ⟨Or.inl h,(ag.mp (hs h)).2⟩⟩
theorem countExp (P:Fam n) :
   (((allG n).filter λ G=>proper G P).card:ℝ) =
     (iE (Graph n):ℝ)*Real.exp (-((inside P).card:ℝ)*Real.log 2):=by
 have hz:iE (Graph n)=2^(pairs (Finset.univ:Block n)).card:=by
   simpa[allG,proper,inside] using countProper (∅:Fam n)
 rw[hz,countProper,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
   pow_sub₀ _ (by norm_num) (aC (inside_sub P)),neg_mul,nh,
   Real.exp_nat_mul,Real.exp_log (by norm_num)]
def unionV (P:Fam n):Block n:=P.biUnion id
def leftV (P:Fam n):Block n:=Finset.univ\unionV P
def disj (P:Fam n):Prop:=(P:Set (Block n)).Pairwise Disjoint
open Finset
open OMA.S_erdos_1156 renaming Graph->T9,Block->U0,Fam->U2,family->U3,RangeOK->U4,tiny->U5,powN->U6,pairs->U7,inside->U8,unionV->U9,leftV->V0,castNN->V2,proper->V3,indep->V4,fibers->V5,pwr->V6
open _root_ renaming Real->Ml,Nat->Mm,Finset->Mn
def off (G:Graph n):=absent G univ
lemma off_le {G D:T9 n}(h:off D⊆off G):G<=D:=by
 intro v w hv
 by_contra ha
 exact(pairAbsent G hv.ne).mp (h ((pairAbsent D hv.ne).mpr ha)) hv
lemma family_mono {G D:T9 n}(h:G<=D)(b:Mm):U3 b D⊆U3 b G:=by
 intro U hu
 obtain⟨p,k,h'⟩:=O6 hu
 exact O7 ⟨p,k,λ v hv w hw e=>h' v hv w hw (h e)⟩
lemma onFiber {G D:T9 n}{b:Mm}{H:U2 n}(h:G∈V5 b H)(le:G<=D)
   (hp:V3 D H):D∈V5 b H:=by
 have hg:U3 b G=H:=(O6 h).2
 refine O7 ⟨hR _,Subset.antisymm ((family_mono le b).trans hg.subset) ?_⟩
 intro U hu
 exact O7 ⟨hR _,(O6 (hg.symm ▸ hu:U∈U3 b G)).2.1,hp U hu⟩
def addBack (x:Graph n×Fam n):Graph n:=
 (realize (off x.1\x.2) (sdiff_subset.trans (filter_subset _ _))).choose
lemma off_addBack (x:T9 n×U2 n):off (addBack x)=off x.1\x.2:=
 (realize (off x.1\x.2) (aO.trans (aJ _ _))).choose_spec
lemma flipBound (s t:Mn (T9 n))(E:U2 n)(w:T9 n->Ml)
   (h:∀ G∈t,E⊆off G∧∀ A⊆E,addBack (G,A)∈s)
   (pos:∀ G∈s,0<=w G) (inc:Monotone w) :
   (∑ G∈t,w G)*V6 E.card<=∑ G∈s,w G:=by
 let d:=t×ˢE.powerset
 have sub (x:T9 n×U2 n) (hx:x∈d):=h x.1 (S7 hx).1
 have inj:Set.InjOn addBack (d:Set (T9 n×U2 n)):=by
   intro x hx y hy eq
   have a:=(sub x hx).1
   have b:=(sub y hy).1
   have c:=R8 (S7 hx).2
   have e:=R8 (S7 hy).2
   have f:=congrArg off eq
   rw[off_addBack,off_addBack] at f
   have l:x.2=y.2:=by
     ext v
     have r:=S9 f v
     exact⟨λ hv=>Classical.byContradiction λ hn=>
         (P0 (r.mpr (P1 ⟨b (c hv),hn⟩))).2 hv,
       λ hv=>Classical.byContradiction λ hn=>
         (P0 (r.mp (P1 ⟨a (e hv),hn⟩))).2 hv⟩
   have g:off x.1=off y.1:=by
     rw[<-jL (c.trans a),<-jL (e.trans b),f,l]
   exact Prod.ext (le_antisymm (off_le g.symm.subset) (off_le g.subset)) l
 have m:d.image addBack⊆s:=by
   intro u hu
   obtain⟨x,hx,rfl⟩:=Q0 hu
   exact(sub x hx).2 x.2 (R8 (S7 hx).2)
 refine aM ?_ (ao m (λ G hg _=>pos G hg))
 rw[sum_image inj]
 calc
   _=∑ x∈d,w x.1:=by
     simp[d,sum_product,V6,sum_mul,cY]
   _<=_:=aE λ x _=>inc (off_le (by rw[off_addBack];exact aO))
structure Trial (n:ℕ) where
 C:Finset (Item n)
 source:Item n->Graph n->ℝ
 raw:Item n->ℝ
 norm:ℝ
 near:Item n->Item n->Prop
 farCost:Item n->Item n->ℝ
 loss:ℝ
 cap:ℝ
def bins (S:Block n) (k a:ℕ):Finset (Fam n):=
 univ.filter fun P=>
   disj P∧unionV P=S∧P.card=k∧∀ U∈P,1<=U.card∧U.card<=a
def wt (z:ℝ) (i:ℕ):ℝ:=z^i*(2:ℝ)^(-d i)/i.factorial
def Hpoly (c:ℕ) (z:ℝ):=∑ i∈Icc 1 c,wt z i
def distSize (c:ℕ) (z:ℝ) (i:ℕ):=wt z i/Hpoly c z
def Saddle (M K c:ℕ) (z:ℝ):Prop:=
 0 < z∧(∑ i∈Icc 1 c,(i:ℝ)*distSize c z i)=(M:ℝ)/K
def zeta (M K c:ℕ):=Classical.epsilon (Saddle M K c)
def S (M K c:ℕ):ℝ:=
 let z:=zeta M K c
 M*Real.log M-M-K*Real.log K+K+K*Real.log (Hpoly c z)-M*Real.log z
def topCount (M K c:ℕ):ℝ:=K*distSize c (zeta M K c) c
def Dscore (n M K c:ℕ):=S M K c-(topCount M K c)^2/(2*nu n c)
abbrev Profile:=ℕ->ℕ
def shapes (R:Block n) (K c:ℕ) (r:Profile):Finset (Fam n):=
 (bins R K c).filter fun P=>∀ i∈Icc 1 c,
   (P.filter fun U=>U.card=i).card=r i
def edgesIn (c:ℕ) (r:Profile):ℝ:=
 ∑ i∈Icc 1 c,(r i:ℝ)*d i
def multiplicity (M c:ℕ) (r:Profile):ℝ:=
 M.factorial/(∏ i∈Icc 1 c,(i.factorial:ℝ)^(r i)*(r i).factorial)
def Rounded (n M K c:ℕ) (r:Profile):Prop:=
 (∑ i∈Icc 1 c,r i)=K∧(∑ i∈Icc 1 c,i*r i)=M ∧
 (∀ i∈Icc 1 c,0 < r i->|(i:ℝ)-(M:ℝ)/K|<=10*Real.sqrt (L n)) ∧
 (∀ i∈Icc 1 c,i≠M/K->i≠M/K+1 ->
   r i=⌊K*distSize c (zeta M K c) i⌋₊) ∧
 (∑ i∈Icc 1 c,|(r i:ℝ)-K*distSize c (zeta M K c) i|)<=(L n)^4
def Params (n M K c:ℕ):Prop:=
 85*n<=100*M∧M<=n∧0 < K ∧
 |(M:ℝ)/K-g n|<=1∧13/10<=(c:ℝ)-M/(K:ℝ)∧(c:ℝ)-M/(K:ℝ)<=3
def ProfileOK (n M K c:ℕ) (r:Profile):Prop:=
 Rounded n M K c r ∧
 |Real.log (multiplicity M c r)-edgesIn c r*Real.log 2-S M K c|<=(L n)^8
def component (H:Fam n) (U:Block n):Fam n:=
 H.filter fun V=>Relation.ReflTransGen
   (fun X Y=>X∈H∧Y∈H∧¬ Disjoint X Y) U V
def regular (n A:ℕ) (H:Fam n):Prop:=
 (H.card:ℝ)<=2*nu n A ∧
 (∀ U∈H,U.card=A∧(component H U).card<=1100) ∧
 ∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
def typical (n A:ℕ) (H:Fam n):Prop:=
 regular n A H∧num H (fun U=>1 < (component H U).card) <=
   nu n A*powN n (-2/1000)
def matchings (H:Fam n) (j:ℕ):=H.powerset.filter fun P=>P.card=j∧disj P
def maxSet (H:Fam n):Finset ℕ:=
 (range (H.card+1)).filter fun j=>(matchings H j).Nonempty
def value (A k:ℕ) (H:Fam n) (j:ℕ):ℝ:=
 Dscore n (n-A*j) (k-j) (A-1)+Real.log (matchings H j).card
def sparseD (A k:ℕ) (H:Fam n):ℝ:=
 if h:(maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def thinT (n:ℕ):=powN n (1/4)
def admissS (H P:Fam n):Prop:=
 ∀ U∈P,(U∩unionV H).card<=1100 ∧
   ∀ V∈H,(U∩unionV (component H V)).card<=1
def Ipair (P Q:Fam n):ℝ:=(inside P∩inside Q).card
def bigJ (c:ℕ) (P Q:Fam n):ℝ:=
 num (P×ˢQ) fun UV=>3*c < 4*(UV.1∩UV.2).card
def cores (P Q:Fam n):ℝ:=
 ∑ uv∈P×ˢQ,if 3*L n<=2*((uv.1∩uv.2).card:ℝ)
   then ((uv.1∩uv.2).card:ℝ) else 0
def tokens (D:Finset (Fam n)) (K c:ℕ) (r:Profile)
   (ok:Fam n->Prop):Finset (Item n):=
 univ.filter fun i=>
   i.1∈D∧i.2∈shapes (leftV i.1) K c r∧ok i.2
def tiltWeight (A B:Fam n) (h q l z:ℝ) (G:Graph n):=
 Real.exp (min h 0*num A (indep G)-max q 0*num B (indep G)+l) /
   max z 0
def clip (A B:Fam n) (h q l z u:ℝ) (G:Graph n):=
 min (tiltWeight A B h q l z G) (Real.exp u)
def sparseTrial (A k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Trial n:=
 let B:=A-1
 let M:=n-A*j
 let D:=matchings H j
 let R:=leftV H
 let N:=d n
 let V:=nu R.card B
 let f:=edgesIn B r
 let q:=(r B:ℝ)/V
 let h:=2*(q*V*d B-f)/N
 let extn:=(r B:ℝ)*n/pwr B
 let lam:=(r B:ℝ)^2/nu M B
 let l:=-q*(A*nu n A-V)-h*(N/2)
 let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r B:ℝ)^2/(2*nu M B)-extn)
 { C:=tokens D (k-j) B r (admissS H)
   source:=fun _=>tiltWeight (pairs univ) (R.powersetCard B) h q l 1
   raw:=fun _=>a
   norm:=D.card*multiplicity M B r*a
   near:=fun i u=>(1-Real.exp (-1000000))*M < cores i.2 u.2
   farCost:=fun i u=>
     let I:=Ipair i.2 u.2
     let J:=bigJ B i.2 u.2
     Real.exp (I*Real.log 2-f^2/N-lam+2*f*I/N+2*q*J+2*J*n/pwr B)
   loss:=Real.exp (2*powN n (249/1000))
   cap:=Real.exp (powN n (1/10)) }
def frac (y:ℝ):ℝ:=
 ((if y<=75/1000 then 54 else if y<=16/100 then 77 else if y<=25/100 then 89 else
   if y<=33/100 then 102 else if y<=40/100 then 118 else if y<=46/100 then 128
   else 140:ℕ):ℝ)/1000+2/1000
def available (b:ℕ) (H:Fam n):=H ∪
 (univ.filter fun U:Block n=>U.card=b+1∧U.powersetCard b⊆H)
def packs (b:ℕ) (H:Fam n) (p:ℝ):=
 (available b H).powerset.filter fun P=>disj P∧((unionV P).card:ℝ)<=p*n
def logWt (b k:ℕ) (P:Fam n):=S (leftV P).card (k-P.card) (b-1)
def ZZ (b k:ℕ) (H:Fam n) (p:ℝ):=
 ∑ P∈packs b H p,Real.exp (logWt b k P)
def bigT (n:ℕ):=powN n (21/100)
def tests (b:ℕ) (H:Fam n):=(univ:Block n).powersetCard b\H
def free (H:Fam n) (U:Block n):=pairs U\inside H
def exceptional (b:ℕ) (H:Fam n):=
 (tests b H).filter fun U=>2<=(pairs U∩inside H).card
def fair (F:Fam n):=1/pwr F.card
def LocalB (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
 (∀ v:Fin n,num (inside H) (fun e=>v∈e)<=powN n (max 0 y+1/10000)) ∧
 (∑ U∈exceptional b H,fair (free H U))<=powN n (56/100)
def RegularB (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
 (H.card:ℝ)<=powN n (1+y+1/10000)∧LocalB b y H
def bias (b:ℕ) (H:Fam n) (e:Block n):=
 2*mass (fibers b H) (fun G=>indep G e)-1
def theta (n b:ℕ):=nu n b*d b/d n
def bitTilt (b:ℕ) (H:Fam n):Prop:=
 let D:=free H univ
 (∑ e∈D,|bias b H e+theta n b|)<=powN n (105/100) ∧
 ∀ h:Block n->ℝ,(∀ e∈D,|h e|<=(L n)^6/n) ->
   |Real.log (av (fibers b H) (fun G=>
       Real.exp (∑ e∈D,if indep G e then h e else 0))) -
     (∑ e∈D,(h e*(1+bias b H e)/2+(h e)^2/8))|<=err n/10000
def goodPack (b:ℕ) (H P:Fam n):Prop:=
 (-(powN n (109/100))<=∑ e∈pairs (leftV P),bias b H e) ∧
 num H (fun U=>68*b<=100*(U\leftV P).card∧∀ V∈P,¬ U⊆V)<=powN n (6/100)
def chosen (b _k:ℕ) (y:ℝ) (H:Fam n):=
 (packs b H (frac y)).filter (goodPack b H)
def HalfGood (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
 ZZ b k H (frac y)/2<=∑ P∈chosen b k y H,Real.exp (logWt b k P)
def Good (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
 RegularB b y H∧((available b H\H).card:ℝ)<=powN n (53/100)∧HalfGood b k y H
def retained (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ):=
 (chosen b k y H).filter fun P=>(leftV P).card=M∧P.card+K=k
def ordinary (b:ℕ) (H:Fam n):=tests b H\exceptional b H
def localTheta (b:ℕ) (H:Fam n) (e:Block n):=
 ∑ U∈ordinary b H with e∈free H U,fair (free H U)
def penalty (b:ℕ) (H:Fam n) (e:Block n):=
 localTheta b H e*(1-(d b-1)*theta n b)+(theta n b)^2/2
def capOK (H P:Fam n):Prop:=∀ U∈P,(pairs U∩inside H).card<=4
def partWeight (b:ℕ) (H P:Fam n):ℝ:=
 if capOK H P then
   ∏ e∈inside P,if e∈inside H then (2:ℝ) else Real.exp (-penalty b H e)
 else 0
def normalizer (b:ℕ) (H:Fam n) (K:ℕ) (r:Profile) (R:Block n):=
 av (shapes R K (b-1) r) (partWeight b H)
def star (U:Block n) (v:Fin n):=pairs (insert v U)\pairs U
def stars (c:ℕ) (H P:Fam n):=
 (P×ˢ(univ:Block n)).filter fun uv=>
   uv.1.card=c∧uv.2∉uv.1∧Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b:ℕ) (H P:Fam n):Prop:=
 let W:=inside P\inside H
 let E:=exceptional b H
 capOK H P∧Ipair H P<=powN n (55/100) ∧
 (∑ U∈E with ¬ Disjoint (free H U) W,fair (free H U\W))<=powN n (-1/10) ∧
 (∑ uv∈stars (b-1) H P,
    ∑ U∈E with ¬ Disjoint (free H U) (star uv.1 uv.2),
      fair (free H U∪star uv.1 uv.2))<=powN n (-1/10)
def clean (c:ℕ) (H:Fam n) (R:Block n):=
 (R.powersetCard c).filter fun U=>Disjoint (pairs U) (inside H)
def centerB (b:ℕ) (H:Fam n) (R:Block n):=
 ∑ V∈clean (b-1) H R,∑ U∈ordinary b H,
   (fair (pairs V∪free H U)-fair (pairs V)*fair (free H U))
def countIn (c:ℕ) (P:Fam n) (R:Block n):=
 num P (fun U=>U.card=c∧U⊆R)
def denseTrial (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Trial n:=
 let c:=b-1
 let D:=retained b k y H M K
 let N:=d M
 let V:=nu M c
 let f:=edgesIn c r
 let q:=if y<=46/100 then (r c:ℝ)/V else 0
 let h:=2*(q*V*d c-f)/N
 let xi:=-f/N
 let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r c:ℝ)^2/(2*V)-r c*n/pwr c)
 let z:=normalizer b H K r
 { C:=tokens D K c r (admB b H)
   source:=fun i=>
     let R:=leftV i.1
     let l:=h*(∑ e∈free H R,(1+bias b H e)/2) -
       q*((clean c H R).card/pwr (Nat.choose c 2))+q*centerB b H R
     tiltWeight (free H R) (clean c H R) h q (-l) (z R)
   raw:=fun i=>a*partWeight b H i.2/z (leftV i.1)
   norm:=D.card*multiplicity M c r*a
   near:=fun i u=>98/100*(M:ℝ) < cores i.2 u.2
   farCost:=fun i u=>
     let R:=leftV i.1
     let T:=leftV u.1
     let l:=(R∩T).card
     let I:=Ipair i.2 u.2
     Real.exp (I*(Real.log 2+powN n (-45/100)) +
       xi^2*d l+q^2*nu l c +
       xi*(((inside i.2∩pairs T).card:ℝ)+(inside u.2∩pairs R).card) -
       q*(countIn c i.2 T+countIn c u.2 R))
   loss:=Real.exp (2*powN n (1/5))
   cap:=Real.exp (powN n (1/10)) }
def Thin (b k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Prop:=
 j<=k∧j∈maxSet H∧typical n b H ∧
 thinT n<=value b k H j∧value b k H j=sparseD b k H ∧
 ((H.card-j:ℕ):ℝ)<=2*nu n b*powN n (-1/750) ∧
 ProfileOK n (n-b*j) (k-j) (b-1) r
def Thick (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Prop:=
 Good b k y H∧bitTilt b H∧(retained b k y H M K).Nonempty ∧
 Params n M K (b-1) ∧
 bigT n-4*Real.log n<=Real.log (retained b k y H M K).card+S M K (b-1) ∧
 ProfileOK n M K (b-1) r
def route (n b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n) (T:Trial n):Prop:=
 2<=b∧Base n k∧(fibers b H).Nonempty ∧
 ((x<=996/1000∧∃ j r,Thin b k H j r∧T=sparseTrial b k H j r) ∨
  (996/1000 < x∧∃ M K r,Thick b k (x-1) H M K r∧T=denseTrial b k (x-1) H M K r))
def Hot (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=∃ T,route n b x k H T
def width (n:ℕ):=powN n (1/100)/3
def score (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 if x<=996/1000 then sparseD b k H else Real.log (ZZ b k H (frac (x-1)))
def threshold (n:ℕ) (x:ℝ):=if x<=996/1000 then thinT n else bigT n
def Short (n k l:ℕ):=Win n l∧k < l∧(l:ℝ)<=(k:ℝ)+1+powN n (1/100)
def Reg (p:ℕ->ℕ->ℝ->Prop):Prop:=
 ∀ᶠ n:ℕ in atTop,∀ b x,RangeOK n b x->p n b x
def frequency (b:ℕ) (H:Fam n):=((fibers b H).card:ℝ)/Fintype.card (Graph n)
def forced (b:ℕ) (H P:Fam n) (W:Graph n->ℝ):ℝ:=
 Real.exp (-((inside (H∪P)).card:ℝ)*Real.log 2) *
 av ((allG n).filter fun G=>proper G (H∪P)) (fun G=>if family b G=H then W G else 0)
def gated (P:Fam n) (W:Graph n->ℝ) (G:Graph n):=if proper G P then W G else 0
lemma proper_union (G:T9 n)(P Q:U2 n) :
   V3 G (P∪Q)↔V3 G P∧V3 G Q:=by
 simp only[V3,bF]
 grind
lemma planting (b:Mm)(H P:U2 n)(W:T9 n->Ml)(hs:(V5 b H).Nonempty) :
   forced b H P W=av (V5 b H) (gated P W)*frequency b H:=by
 let D:=(allG n).filter λ G=>V3 G (H∪P)
 have eq:(∑ G∈D,if U3 b G=H then W G else 0) =
     ∑ G∈V5 b H,gated P W G:=by
   simp only[D,allG,V5,fiber,bv,gated]
   apply aX rfl
   intro G _
   by_cases e:U3 b G=H
   · have h:V3 G H:=by
       rw[<-e]
       exact λ U hu=>(O6 hu).2.2
     simp[e,h,proper_union]
   simp[e]
 have hp:=(P7 (P9 hs):(0:Ml) < (V5 b H).card)
 have cp:(0:Ml) < iE (T9 n):=by positivity
 unfold forced frequency av
 rw[eq,countExp]
 field_simp
def Single (b:ℕ) (H:Fam n) (T:Trial n):=
 ∀ i∈T.C,
   let w:=T.source i
   let m:=T.raw i*frequency b H
   (1-ε/2)*m<=forced b H i.2 w ∧
   ∃ t:ℝ,0<=t ∧
     forced b H i.2 (fun G=>w G*(w G/T.loss)^t)<=ε/2*m
def Pair (b:ℕ) (H:Fam n) (T:Trial n):=
 ∀ i∈T.C,∀ j∈T.C,¬T.near i j ->
   forced b H (i.2∪j.2) (fun G=>T.source i G*T.source j G) <=
     (1+ε)*(T.raw i*T.raw j*T.farCost i j)*frequency b H
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma tiny_pow (n j:Mm):U5 n^j=U6 n ((j:Ml)/1000):=by
 unfold U5 U6
 rw[<-rpow_mul_natCast (V2 n)]
 ring_nf
lemma nuSize (h:U4 n b x) :
   4<=(n:Ml)∧2<=b∧1000*(b:Ml)<=n∧(b:Ml)<=3*log n∧1<=nu n b ∧
   (n:Ml)^2<=2*(U5 n)^2*V6 (b-1) ∧
   (n:Ml)*nu n b<=2*(U5 n)^2*nu n (b-1):=by
 obtain⟨hl,hu,_,hs,e⟩:=largeScale h.big
 have u:=gG
 have v:=hI
 have l:0 < L n:=by linarith
 have p:0 < log 2:=by linarith
 have nn:4<=(n:Ml):=by linarith[h.big]
 have np:0 < (n:Ml):=by linarith
 obtain⟨r,j⟩:=h.bL
 have bp:(2:Ml)<=b:=by linarith
 have ha:1<=b:=by exact_mod_cast (show(1:Ml)<=b by linarith)
 have hb:b<=n:=by exact_mod_cast (show(b:Ml)<=n by linarith)
 have hm:1<=nu n b:=by rw[h.mean];exact one_le_rpow (by linarith) (by linarith[h.lo])
 have hg:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ p.ne',aT,<-e]
 have a:(n:Ml)^2<=2*(U5 n)^2*V6 (b-1):=by
   apply aM (b:=2*(L n)^2*V6 (b-1))
   · unfold V6
     apply(fD (by positivity) (by positivity)).mp
     rw[fj (by positivity) (by positivity),fj (by norm_num) (by positivity),
       hL,hL,hL,gX ha,kj]
     push_cast
     linarith only[hg,mulR h.gap.1 p.le,u]
   exact mulR (mulL
     (powL l.le h.small.1 2) (by norm_num)) (by unfold V6;positivity)
 refine⟨nn,by exact_mod_cast bp,by linarith,?_,hm,a,?_⟩
 · linarith only[j,e,mulL u.le l.le,hl]
 have he:nu n b*(b:Ml)*V6 (b-1) =
     nu n (b-1)*((n:Ml)-(b-1:Mm)):=by
   have ht:=congrArg (Nat.cast:Mm->Ml) (fX n (b-1))
   rw[Nat.sub_add_cancel ha,ku,ku,gX (by omega)] at ht
   have hd:-d b+((b-1:Mm):Ml)=-d (b-1):=by
     unfold d
     rw[cG,cG,gX ha,kj]
     ring
   unfold nu V6
   rw[<-fH,show ∀ a b c e:Ml,a*b*c*e=a*c*(b*e) by intros;ring,
     <-hN (by norm_num:(0:Ml) < 2),hd,ht]
   ring
 have hv:0<=nu n (b-1):=by unfold nu;positivity
 have hi:nu n b*V6 (b-1)<=nu n (b-1)*n:=by
   have ht:=mulL (show 1<=(b:Ml) by linarith)
     (show 0<=nu n b*V6 (b-1) by unfold V6 nu;positivity)
   linarith only[ht,he,ak hv (V2 (b-1))]
 apply cancelR _ np
 linarith only[mulL hi (bH (U5 n)),
   mulL a (show 0<=nu n b by linarith)]
lemma ratioNu {m c:Mm}{a:Ml}(ha:0<=a)(h:a*n+c<=m) :
   a^c*nu n c<=nu m c:=by
 have i:c<=m:=P2 ((ej
   (ak ha (V2 n))).trans h)
 have j:a*n<=((m+1-c:Mm):Ml):=by rw[gX (by omega),nB];linarith
 unfold nu
 rw[<-aT]
 apply mulR _ (by positivity)
 refine(mulL (Nat.choose_le_pow_div c n) (iL ha _)).trans ?_
 rw[<-hJ,<-mX]
 exact(div_le_div_of_nonneg_right (powL (by positivity) j c) (by positivity)).trans
   (Nat.pow_le_choose _ _)
end
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma fracBound (y:Ml)(hy:-1/100<=y) :
   let a:=1-frac y-1/1000
   0 < a∧a<=1∧3*(1/a-1)<=y+195/1000:=by
 dsimp[frac]
 split_ifs <;> norm_num <;> linarith
lemma denseNu {M:Mm}(h:U4 n b x)(hx:996/1000 < x)
   (hm:(n:Ml)-M<=frac (x-1)*n) :
   (n:Ml)^2<=U5 n^200*nu M (b-1):=by
 obtain⟨nn,_,s,l,_,_,u⟩:=nuSize h
 have np:0 < (n:Ml):=by linarith
 let a:=1-frac (x-1)-1/1000
 obtain⟨p,q,r⟩:=fracBound (x-1) (by linarith)
 have cb:((b-1:Mm):Ml)<=b:=P3 (cJ _ _)
 have j:U6 n (1-x-195/1000)<=a^(b-1):=by
   have lp:0<=log n:=lA (by linarith)
   have z:log a<=0:=log_nonpos p.le q
   have i:=cX (show 0 < 1/a from one_div_pos.mpr p)
   rw[ko one_ne_zero p.ne',log_one] at i
   have f:1-x-195/1000<=3*log a:=by change 3*(1/a-1)<=_ at r;linarith
   unfold U6
   apply(fD (jX np _) (jE p _)).mp
   rw[eX np,hL]
   linarith only[mulR f lp,mul_le_mul_of_nonpos_right (cb.trans l) z]
 have m:a*n+((b-1:Mm):Ml)<=M:=by unfold a;linarith
 have z:U6 n (1-x-195/1000)*nu n (b-1)<=nu M (b-1):=
   (mulR j (by unfold nu;positivity)).trans (ratioNu p.le m)
 have w:(n:Ml)^2=(n*nu n b)*U6 n (1-x-195/1000)*U5 n^195:=by
   rw[h.mean,tiny_pow]
   unfold U6
   rw[aT,aT,<-hN np,<-hN np]
   rw[show x+(1-x-195/1000+(↑(195:Mm):Ml)/1000)=1 by push_cast;ring,rpow_one,sq]
 have gt:=h.small.2.2.2
 calc
   _=_:=w
   _<=(2*U5 n^2*nu n (b-1))*U6 n (1-x-195/1000)*U5 n^195:=
     mulR (mulR u (rpow_nonneg np.le _)) (by positivity)
   _=2*U5 n^197*(U6 n (1-x-195/1000)*nu n (b-1)):=by ring
   _<=2*U5 n^197*nu M (b-1):=mulL z (by positivity)
   _<=_:=by
     apply mulR _ (by unfold nu;positivity)
     have v:1<=U5 n:=by linarith
     refine aM ?_ (powR v (by decide:198<=200))
     rw[pow_succ' (U5 n) 197]
     exact mulR (by linarith only[gt]) (by positivity)
end
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma thinBudget (h:U4 n b x)(hx:x<=996/1000) :
   6*U5 n^2*nu n b<=n:=by
 have a:=h.small.2.2.2
 have nn:=(nuSize h).1
 have g:6*U5 n^2<=U5 n^4:=by
   nlinarith only[mulR (show 6<=U5 n^2 by nlinarith) (bH (U5 n))]
 refine(mulR g (by unfold nu;positivity:0<=nu n b)).trans ?_
 rw[tiny_pow,h.mean]
 unfold U6
 rw[<-hN (by linarith:(0:Ml)<n)]
 simpa using expInc (by linarith:(1:Ml)<=n)
   (by push_cast;linarith:(↑(4:Mm):Ml)/1000+x<=1)
lemma sparseNu {M:Mm}(h:U4 n b x)(hx:x<=996/1000)
   (hm:(n:Ml)-M<=2*U5 n*nu n b) :
   let V:=nu n (b-1)
   let W:=nu M (b-1)
   0 < V∧0 < W∧V<=2*W∧(V-W)*n<=3*U5 n^2*nu n b*V:=by
 intro V W
 obtain⟨nn,_,_,_,z,_,s⟩:=nuSize h
 have np:0 < (n:Ml):=by linarith
 have vp:0 < V:=pos_of_mul_pos_right
   ((mul_pos np (show 0 < nu n b by linarith)).trans_le s) (by positivity)
 have t:=h.small.2.2.2
 have cb:((b-1:Mm):Ml)<=U5 n:=
   (P3 (cJ _ _)).trans h.small.2.1
 have q:=thinBudget h hx
 let u:=3*U5 n*nu n b/n
 have un:u*n=3*U5 n*nu n b:=bI _ np.ne'
 have up:0<=u:=by unfold u;positivity
 have ul:u<=1:=by
   apply(bW np).mpr
   nlinarith only[q,mulR (show 3*U5 n<=6*U5 n^2 by nlinarith)
     (show 0<=nu n b by linarith)]
 have r:(1-u)*n+((b-1:Mm):Ml)<=M:=by
   linarith only[un,cb,hm,mulL z (by linarith:0<=U5 n)]
 have j:(1-U5 n*u)*V<=W:=by
   refine aM (mulR ?_ vp.le) (ratioNu (by linarith) r)
   rw[sub_eq_add_neg 1 u]
   exact aM (by linarith only[mulR cb up])
     (one_add_mul_le_pow (by linarith:-2<=-u) (b-1))
 have d':(V-W)*n<=3*U5 n^2*nu n b*V:=by
   linarith only[mulR j np.le,congrArg (λ a=>U5 n*V*a) un]
 have v:V<=2*W:=by
   apply cancelR _ np
   linarith only[d',mulR q vp.le]
 exact⟨vp,by linarith,v,d'⟩
lemma thinCorrection {m z V W t r a:Ml}
   (p:0 < m) (z₁:1<=z) (v:0 < V) (w:0 < W) (u:V<=2*W)
   (d':(V-W)*m<=3*t^2*z*V) (q:m*z<=2*t^2*V) (t₁:1000<=t)
   (r₀:0<=r) (r₁:r<=m) (ra:r-a<=t^4) :
   r^2/(2*W)-a^2/(2*V)<=8*t^6:=by
 have r₂:r^2<=m^2:=by gcongr
 have d₁:r^2/(2*W)-r^2/(2*V)<=6*t^4:=by
   rw[div_sub_div _ _ (by positivity) (by positivity)]
   apply(bW (by positivity)).mpr
   have j:m*z<=4*t^2*W:=by linarith only[q,mulL u (bH t)]
   have l:m^2*(V-W)<=12*t^4*V*W:=by
     linarith only[mulR d' p.le,
       mulR j (show 0<=t^2*V by positivity)]
   rcases jC V W with h|h
   · linarith only[mulR h (bH r),show 0<=t^4*V*W by positivity]
   linarith only[l,mulR r₂ (sub_nonneg.mpr h)]
 have d₂:r^2/(2*V)-a^2/(2*V)<=2*t^6:=by
   rw[<-sub_div]
   apply(bW (by positivity)).mpr
   have y:m<=2*t^2*V:=(gy p.le z₁).trans q
   linarith only[bH (r-a),mulR ra r₀,
     mulR (r₁.trans y) (show 0<=t^4 by positivity)]
 have f:=powR (show 1<=t by linarith) (by decide:4<=6)
 linarith only[d₁,d₂,f]
end
section
open Real
variable {b k c M K:ℕ} {x:ℝ} {r:Profile}
lemma roundBounds (h:Rounded n M K c r)(hc:1<=c) :
   (r c:Ml)<=M∧(r c:Ml)-topCount M K c<=(L n)^4 ∧
   0<=edgesIn c r∧edgesIn c r<=(M:Ml)*c:=by
 have ci:=mem_Icc.mpr ⟨hc,le_refl c⟩
 have a:r c<=M:=by
   rw[<-h.2.1]
   exact aM (Nat.le_mul_of_pos_left _ hc) (gD (f:=λ i=>i*r i) (λ _ _=>lK _) ci)
 have e:=h.2.2.2.2
 refine⟨P3 a,(le_abs_self _).trans ((gD (λ _ _=>abs_nonneg _) ci).trans e),
   sum_nonneg (λ _ _=>by unfold d;positivity),?_⟩
 rw[<-h.2.1,fu,sum_mul]
 apply aE
 intro i hi
 have hi':(i:Ml)<=c:=P3 (mem_Icc.mp hi).2
 have j:d i<=(i:Ml)*c:=by
   rw[d,cG]
   nlinarith[show(0:Ml)<=i by positivity]
 rw[ku]
 linarith only[mulL j (V2 (r i))]
lemma mult_pos (M c:Mm)(r:Profile):0 < multiplicity M c r:=
 kL (P7 (Nat.factorial_pos _)) (prod_pos λ _ _=>
   mul_pos (jE (P7 (Nat.factorial_pos _)) _) (P7 (Nat.factorial_pos _)))
end
section
open Real
variable {r:Profile} {H:Fam n} {x:ℝ} {A j k:ℕ}
variable{R U:Block n}{K c t:ℕ}
lemma L40_s1(ht:t∈Icc 1 c)(hu:U∈R.powersetCard t)(hr:0<r t): #{P∈shapes R (K+1) c r | U∈P}= #(shapes (R\U) K c (λ i=>if i=t then r i-1 else r i)):=by
 obtain⟨hs,rfl⟩:=ah.1 hu
 let q:=λ i=>if i=#U then r i-1 else r i
 have hn(P)(hp:P∈shapes (R\U) K c q):U∉P:=by
  obtain⟨a,ha⟩:=P8 (mem_Icc.1 ht).1
  intro h
  simp only[shapes,bins,ac] at hp
  exact(ag.1 (hp.1.2.2.1 ▸ (show a∈U9 P from bN.2 ⟨U,h,ha⟩):
   a∈R\U)).2 ha
 have e(P:U2 n)(h:U∉P):
   insert U P∈shapes R (K+1) c r↔P∈shapes (R\U) K c q:=by
  have ef(i:Mm): #{V∈insert U P | #V=i}=r i↔#{V∈P | #V=i}=q i:=by
   rw[filter_insert]
   split<;>simp only[q,dR (show U∉{V∈P | #V=i} by simp[h])]
   all_goals grind
  have ed:disj (insert U P)↔disj P∧Disjoint U (U9 P):=by
   simp[disj,Set.pairwise_insert,U9,disjoint_biUnion_right]
   grind[Disjoint.symm]
  have eu:Disjoint U (U9 P)∧U∪U9 P=R↔U9 P=R\U:=by
   simp[dO,bg,Finset.subset_iff] at hs ⊢
   grind
  simp only[shapes,bins,ac,hR,jF,ed,dR h,
   Nat.succ.injEq,forall_mem_insert,ef]
  rw[show U9 (insert U P)=U∪U9 P from biUnion_insert,<-eu]
  have:=mem_Icc.1 ht;tauto
 refine card_bij' (λ P _=>P.erase U) (λ P _=>insert U P) ?_ ?_ ?_ ?_
 ·intro P hp
  rw[<-e _ (notMem_erase _ _),insert_erase (ac.1 hp).2]
  exact(ac.1 hp).1
 ·exact λ P hp=>ac.2 ⟨(e P (hn P hp)).mpr hp,mem_insert_self ..⟩
 ·exact λ P hp=>insert_erase (ac.1 hp).2
 exact λ P hp=>erase_insert (hn P hp)
lemma L40_s2(hk:∑i∈Icc 1 c,r i=K)(hm:∑i∈Icc 1 c,i*r i=#R):
  let C:=shapes R K c r
  (#C:Ml)=multiplicity #R c r∧
  ∀t∈Icc 1 c,∀f:U0 n->Ml,(∑U∈R.powersetCard t,f U)<=0->
   (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
 induction K generalizing R r with
 | zero=>
  have a:=(sum_eq_zero_iff_of_nonneg λ i _=>lK (r i)).mp hk
  have he:R=∅:=gx.1 (hm.symm.trans (sum_eq_zero λ i hi=>by simp[a i hi]))
  subst R
  have hs:shapes (∅:U0 n) 0 c r={∅}:=by
   ext P
   simp[shapes,bins]
   constructor
   ·tauto
   rintro rfl
   simp[disj,U9]
   exact λ i h j=>(a i (mem_Icc.2 ⟨h,j⟩)).symm
  have hw:(∏i∈Icc 1 c,(i.factorial:Ml)^r i*(r i).factorial)=1:=
   prod_eq_one λ i hi=>by simp[a i hi]
  simp[hs,multiplicity,hw]
 | succ K ih=>
  let C:=shapes R (K+1) c r
  have e(t)(ht:t∈Icc 1 c)(hr:0<r t):
    (#C:Ml)=multiplicity #R c r∧
    ∀f:U0 n->Ml,(∑U∈R.powersetCard t,f U)<=0->
     (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
   let q:=λ i=>if i=t then r i-1 else r i
   have hq(i):r i=q i+if i=t then 1 else 0:=by
    by_cases h:i=t<;>simp[q,h];omega
   have a:∑i∈Icc 1 c,q i=K:=by
    conv at hk=>lhs;arg 2;ext i;rw[hq i]
    simpa[aH,ht] using hk
   have b:(∑i∈Icc 1 c,i*q i)+t=#R:=by
    conv at hm=>lhs;arg 2;ext i;rw[hq i]
    simpa[eV,mul_ite,aH,ht] using hm
   let z:=multiplicity (#R-t) c q
   have hz:0<z:=by unfold z multiplicity;positivity
   have hf(f:U0 n->Ml):
     (∑P∈C,∑U∈P with #U=t,f U)=z*∑U∈R.powersetCard t,f U:=by
    calc
     _=∑P∈C,∑U∈R.powersetCard t,if U∈P then f U else 0:=by
      refine aX rfl λ P hp=>?_
      rw[<-bv]
      simp only[C,shapes,bins,ac] at hp
      have hu:=hp.1.2.2.1
      congr 1
      ext U
      have h(hU:U∈P):U⊆R:=hu ▸ λ _ h=>bN.2 ⟨U,hU,h⟩
      simp only[ac,ah]
      tauto
     _=_:=by
      rw[fE,mul_sum]
      refine aX rfl λ U hu=>?_
      rw[<-bv,sum_const,aD,L40_s1 ht hu hr]
      have he:(R\U).card=#R-t:=by
       rw[dV (ah.1 hu).1,(ah.1 hu).2]
      rw[(ih a (show(∑i∈Icc 1 c,i*q i)=(R\U).card by omega)).1,he]
   refine⟨?_,λ f h=>(hf f).trans_le (mul_nonpos_of_nonneg_of_nonpos hz.le h)⟩
   have g:=hf λ _=>1
   have hc:=aX (s₁:=C) (g:=λ _=>(r t:Ml)) rfl
    λ P hp=>show(∑U∈P with #U=t,(1:Ml))=r t by
     simp only[C,shapes,ac] at hp
     simp[hp.2 t ht]
   rw[hc] at g;simp at g
   let W:=λ(p:Profile)(i:Mm)=>(i.factorial:Ml)^p i*(p i).factorial
   have w:(∏i∈Icc 1 c,W r i)=(r t:Ml)*t.factorial*∏i∈Icc 1 c,W q i:=by
    have u:(∏i∈(Icc 1 c).erase t,W r i)=∏i∈(Icc 1 c).erase t,W q i:=
     prod_congr rfl λ i hi=>by simp[W,q,(mem_erase.1 hi).1]
    rw[<-prod_erase_mul _ (W r) ht,<-prod_erase_mul _ (W q) ht,u]
    unfold W
    rw[show r t=q t+1 by simpa using hq t,Nat.factorial_succ,ku,iK]
    ring
   unfold multiplicity;apply(eq_div_iff (by positivity)).2
   rw[w,<-aT,<-aT,g,<-Nat.choose_mul_factorial_mul_factorial (show t<=#R by omega)]
   have h:=bI ((#R-t).factorial:Ml) (show(∏i∈Icc 1 c,W q i)≠0 by unfold W;positivity)
   push_cast
   unfold z multiplicity
   unfold W at h ⊢
   linear_combination (R.card.choose t:Ml)*t.factorial*h
  obtain⟨i,hi,hr⟩:∃i∈Icc 1 c,0<r i:=by
   by_contra! h
   have:=sum_eq_zero (s:=Icc 1 c) (f:=r) λ i hi=>Nat.eq_zero_of_le_zero (h i hi)
   omega
  refine⟨(e i hi hr).1,λ t ht f h=>?_⟩
  by_cases a:0<r t
  ·exact(e t ht a).2 f h
  apply sum_nonpos
  intro P hp
  simp only[shapes,ac] at hp
  rw[gx.1 ((hp.2 t ht).trans (Nat.eq_zero_of_not_pos a)),sum_empty]
lemma L40_s3(D:U0 n){l:Mm}(hc:l<=#R)
  {z:Ml} (hz:0<=z)(hb:(#D:Ml)*t<=z*((#R+1-l:Mm):Ml)):
  (∑U∈R.powersetCard t,if l<=(U∩D).card then (1:Ml) else 0)<=
   (#(R.powersetCard t):Ml)*z^l:=by
 by_cases ht:l<=t
 case neg=>
  refine aM (sum_nonpos ?_) (by positivity)
  intro U hu
  have h:(U∩D).card<=t:=(aC aN).trans_eq (ah.1 hu).2
  rw[bA (by omega)]
 let B:={U∈R.powersetCard t | l<=(U∩D).card}
 let E:=(R∩D).powersetCard l
 have a:B⊆E.biUnion λ W=>((R\W).powersetCard (t-l)).image (·∪W):=by
  intro U hu
  simp only[B,E,bN,ac,bG,ah] at hu ⊢
  obtain⟨⟨hs,he⟩,h⟩:=hu
  obtain⟨W,hw⟩:=powersetCard_nonempty.mpr h
  obtain⟨hw,hc⟩:=ah.1 hw
  have i:=hw.trans aN
  exact⟨W,⟨hw.trans (inter_subset_inter hs (Subset.refl _)),hc⟩,U\W,
   ⟨dk hs (Subset.refl _),by rw[dV i,he,hc]⟩,jL i⟩
 have b:#B<=#D^l*(#R-l).choose (t-l):=by
  refine((aC a).trans ek).trans ?_
  calc
   _<=∑_∈E,(#R-l).choose (t-l):=by
    refine aE λ W hw=>iX.trans ?_
    obtain⟨hs,he⟩:=ah.1 hw
    rw[aP,dV (hs.trans aN),he]
   _<=_:=by
    simp[E]
    refine lM _ ((fd _ _).trans ?_)
    exact Nat.pow_le_pow_left (aC cO) _
 have g:#B*(#R+1-l)^l<=R.card.choose t*(#D*t)^l:=by
  have x:=Nat.pow_sub_le_descFactorial #R l
  have y:=Nat.descFactorial_le_pow t l
  rw[Nat.descFactorial_eq_factorial_mul_choose] at x y
  refine(ig b x).trans ?_
  rw[mX]
  refine aM ?_ (eI _ (eI _ y))
  have w:R.card.choose t*t.choose l=R.card.choose l*(#R-l).choose (t-l):=Nat.choose_mul ht
  rw[show R.card.choose t*(#D^l*(l.factorial*t.choose l))=
   R.card.choose t*t.choose l*(#D^l*l.factorial) by ring,w]
  apply gN;ring
 have hp:0<((#R+1-l:Mm):Ml):=eJ.2 (by omega)
 rw[jM,aP]
 apply cancelR _ (jE hp l)
 rw[aT,<-mX]
 exact aM (by exact_mod_cast g) (mulL
  (powL (by positivity) hb _) (by positivity))
lemma L40_s6(hr:regular n A H){P:U2 n}(hs:P⊆H):
  (#(U9 P):Ml)<=#P*(A:Ml):=by
 norm_cast
 refine ek.trans ?_
 simpa using aE (s:=P) (f:=λ U=>#U) (g:=λ _=>A) λ U hu=>(hr.2.1 _ (hs hu)).1.le
end
section
open Finset Real
variable {c M K i:ℕ} {z:ℝ}
def meanSize (c:ℕ) (z:ℝ):=∑ i∈Icc 1 c,(i:ℝ)*distSize c z i
lemma wt_pos (hz:0 < z)(i:Mm):0 < wt z i:=by unfold wt;positivity
lemma Hpos (hc:1<=c)(hz:0 < z):0 < Hpoly c z:=
 sum_pos (λ i _=>wt_pos hz i) ⟨c,mem_Icc.mpr ⟨hc,le_rfl⟩⟩
lemma probPos (hc:1<=c)(hz:0 < z)(i:Mm):0 < distSize c z i:=
 kL (wt_pos hz i) (Hpos hc hz)
structure Stats (n M K c:ℕ):Prop where
 far:10^16<=L n
 large:L n<=c
 small:(c:ℝ)<=3*L n
 big:100<=(c:ℝ)
 low:(c:ℝ)-3<=(M:ℝ)/K
 high:(M:ℝ)/K<=(c:ℝ)-1
 kp:0 < (K:ℝ)
 mp:0 < (M:ℝ)
 ml:(M:ℝ)<=n
 ls:log c<=sqrt (L n)/10
 kl:60*log c<=log K
 kh:log K<=L n
 nl:log n<=L n
end
section
open Real
variable {H J:Fam n} {b j k:ℕ} {x:ℝ}
def universeB (n b:ℕ):=(univ:Block n).powersetCard b
def coin (b:ℕ):=(2:ℝ)^(-d b)
lemma μeq (n b:Mm):((universeB n b).card:Ml)*coin b=nu n b:=by
 simp[universeB,coin,nu]
lemma famSub (b:Mm)(G:T9 n):U3 b G⊆universeB n b:=
 λ _ hu=>O9 ⟨bT _,(O6 hu).2.1⟩
lemma coinPos (b:Mm):0 < coin b:=by unfold coin;positivity
lemma forcedCard (P:U2 n) :
   (((allG n).filter λ G=>V3 G P).card:Ml)=iE (T9 n)*fair (U8 P):=by
 rw[countExp,neg_mul,nh,exp_nat_mul,exp_log (by norm_num),fair,V6,eZ]
lemma coinEq {U:U0 n}(hu:U.card=b):coin b=fair (U7 U):=by
 rw[coin,d,fair,V6,U7,aP,hu,rpow_neg (by norm_num),fH,eZ]
variable {l:ℕ} {U:Block n}
def layer (U:Block n) (b l:ℕ):=(universeB n b).filter fun V=>(V∩U).card=l
def condWt (b l:ℕ):=coin b*(2:ℝ)^d l
lemma bsmall (h:U4 n b x):(b:Ml)<=U6 n (1/10000)∧log b<=log n/10000:=by
 obtain⟨hl,hu,hll,_⟩:=largeScale h.big
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have bp:0 < (b:Ml):=P7 (by have:=(nuSize h).2.1;omega)
 have a:=gL bp (show(b:Ml)<=3*L n by linarith[h.bL.2])
 rw[fj (by norm_num) (by linarith)] at a
 have z:log b<=log n/10000:=by
   linarith only[a,hll,hu,h.big,log_le_self (by norm_num:(0:Ml)<=3)]
 refine⟨(fD bp (jX np _)).mp ?_,z⟩
 rw[eX np]
 linarith only[z]
lemma boundD (h:U4 n b x)(hl:l<=b) :
   1100*(b:Ml)*b<=U6 n (-999/1000)*((n+1-l:Mm):Ml):=by
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have bl:2*(b:Ml)<=n:=by linarith[(nuSize h).2.2.1,V2 (α:=Ml) b]
 have l':2*l<=n:=Nat.le_trans (eI 2 hl) (by exact_mod_cast bl)
 have w:=(bsmall h).1
 have y:(b:Ml)*b*2200<=U5 n:=by
   have z:2200<=U6 n (1/10000):=by linarith[h.bL.1,(largeScale h.big).1]
   have u:=bk (bk w w (by positivity) (by linarith)) z
     (by norm_num) (by unfold U6;positivity)
   refine u.trans ?_
   unfold U5 U6
   rw[<-hN np,<-hN np]
   exact expInc (by linarith) (by norm_num)
 have e:U5 n=U6 n (-999/1000)*n:=by
   unfold U5 U6
   rw[<-rpow_add_one np.ne']
   norm_num
 rw[e] at y
 have c:(n:Ml)<=2*((n+1-l:Mm):Ml):=by exact_mod_cast (by omega:n<=2*(n+1-l))
 linarith only[y,mulL c (show 0<=U6 n (-999/1000) by unfold U6;positivity)]
def linked (U V:Block n):Prop:=V≠U∧2<=(V∩U).card
def tailB (n b:ℕ):=b*powN n (-997/1000)
lemma tailSmall (h:U4 n b x)(hx:x<=996/1000) :
   nu n b*tailB n b<=1/10000:=by
 have np:(0:Ml)<n:=by linarith only[(nuSize h).1]
 have bp:(0:Ml)<b:=P7 (by have:=(nuSize h).2.1;omega)
 rw[tailB,h.mean]
 unfold U6
 apply(fD (by positivity) (by norm_num)).mp
 rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),
   eX np,eX np,eZ,log_inv]
 linarith only[(bsmall h).2,h.big,mulR hx
   (show 0<=log n by linarith[h.big]),log_le_self (by norm_num:(0:Ml)<=10000)]
def Separate (H:Fam n):=∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
end
end
end OMA.S_erdos_1156
section
open _root_ renaming Real->Ml
open _root_ renaming Nat->Mm
open _root_ renaming Finset->Mn
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open _root_.Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open _root_ renaming mul_nonneg->ak,nsmul_eq_mul->aD,le_trans->aM,mul_assoc->aT,if_pos->aZ,mul_le_mul->bk,if_neg->bA,sq_nonneg->bH,div_mul_cancel₀->bI,le_add_of_nonneg_right->bJ,one_div_le_one_div_of_le->bV,div_le_iff₀->bW,congrArg->bZ,pow_add->cr,abs_of_nonneg->cK,mul_comm->cY,div_mul_eq_mul_div->du,le_div_iff₀->dC,mul_le_of_le_one_left->dQ,add_nonneg->dX,mul_left_comm->dZ,mul_zero->ei,le_add_of_nonneg_left->ej,div_eq_mul_inv->es,sub_le_self->eD,min_le_right->eK,zero_mul->eL,min_eq_left->eO,le_add_of_nonneg_of_le->eS,mul_le_of_le_one_right->eT,mul_add->eV,one_div->eZ,le_max_right->fy,le_add_of_le_of_nonneg->fG,abs_nonneg->fI,le_max_left->fO,mul_nonpos_of_nonpos_of_nonneg->fU,one_le_pow₀->fW,pow_zero->fY,le_mul_of_one_le_right->gy,min_le_left->gC,le_of_eq->gN,mul_div_cancel₀->gZ,mul_div_assoc->hJ,add_zero->hO,mul_right_comm->ik,zero_add->ir,le_self_pow₀->ix,sub_le_sub_left->iG,div_le_div_iff₀->iJ,pow_succ->iK,pow_nonneg->iL,le_of_not_ge->iV,add_mul->jq,le_total->jC,inv_mul_eq_div->jD,pow_pos->jE,true_and->jF,lt_of_not_ge->jI,pow_one->jO,neg_mul->jP,sub_le_sub->kF,div_pos->kL,le_sub_iff_add_le->kP,DecidablePred->kS,add_comm->kV,pow_mul->lC,two_mul->lE,abs_mul->lG,mul_pos->lQ,div_pow->mA,mul_sub->mB,add_div->mG,mul_neg->mH,min_eq_right->mM,mul_pow->mX,and_comm->nr,sub_mul->nI
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open _root_ renaming Disjoint->M8,le_rfl->M9,add_le_add->N1,one_mul->N2,abs_le->N3,sub_nonneg->N4,mul_one->N5,sub_zero->N6,le_min->N7,div_nonneg->N8,zero_le_one->N9,sub_self->O1,add_le_add_left->O2,mul_div_right_comm->O3
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156
alias⟨P4,P5⟩:=aF
alias⟨Q2,Q3⟩:=aR
alias⟨Q4,Q5⟩:=aK
alias⟨R0,_⟩:=ck
alias⟨R6,R7⟩:=bx
alias⟨S5,_⟩:=cD
alias⟨T0,T5⟩:=eW
alias⟨_,T8⟩:=fJ
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156
namespace Sc
open Filter Classical Finset Real
noncomputable section
alias⟨mf,fm⟩:=mem_filter
alias⟨mc,cm⟩:=mem_powersetCard
alias⟨mp,pm⟩:=mem_powerset
alias⟨_,bm⟩:=mem_biUnion
alias⟨md,dm⟩:=Finset.mem_sdiff
alias⟨mu,_⟩:=mem_union
alias⟨mi,im⟩:=mem_Icc
alias⟨_,Cl⟩:=Nat.cast_le
alias⟨dl,dlr⟩:=Finset.disjoint_left
open _root_ renaming mul_sum->mS,sum_mul->sM,mul_le_mul_of_nonpos_left->nnL,le_rfl->lR,mul_one->mo
open _root_.Nat renaming sub_add_cancel->nsA,factorial_succ->nf
open Finset renaming sum_nonneg->sn,sum_const->sc,mem_of_mem_erase->me
open Real renaming exp->E,exp_le_exp->ee
open OMA.S_erdos_1156 renaming tiny->N,threshold->th,distSize->ds,matchings->mT,castNN->NN,mulL->o,mulR->O,off_addBack->oa,probPos->pP,topCount->tc
abbrev Z:=Ml
abbrev Gr:=eN
variable {n b c k j s K M:Mm}{q x z:Z}{R U V:aG n}{P Q H:Mo n}{G:Gr n}
lemma en(hq:0<=q):E (-q)<=1-q+q^2/2:=by
 rw[nh,inv_le_iff_one_le_mul₀ (iB _)];let t:0<=1-q+q^2/2:=by nlinarith[bH (1-q)]
 linarith[O (quadratic_le_exp_of_nonneg hq) t,bH (q^2)]
end
end Sc
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->Lf,regular->Ll,tailB->Ln,matchings->Lr,sparseTrial->Lu,pwr->Lw
section
alias⟨ja,ka⟩:=Finset.mem_sdiff
alias⟨jb,kb⟩:=mem_filter
alias⟨jc,kc⟩:=mem_powersetCard
alias⟨jd,kd⟩:=mem_inter
alias⟨je,ke⟩:=mem_union
alias⟨jf,kf⟩:=mem_insert
alias⟨jg,kg⟩:=mem_erase
alias⟨ji,ki⟩:=mem_image
alias lt:=le_trans
alias pm:=powersetCard_mono
alias aa:=add_le_add
alias qS:=sum_const
alias po:=one_le_pow₀
alias zo:=zero_le_one
alias qY:=div_le_div_of_nonneg_right
alias no:=Nat.cast_one
alias ss:=sdiff_subset
alias lf:=le_rfl
alias⟨Za,Zb⟩:=mem_biUnion
alias⟨Zc,Zd⟩:=disjoint_left
alias⟨Ze,Zf⟩:=card_pos
alias⟨_,Zh⟩:=Nat.cast_le
alias⟨Zi,Zj⟩:=Nat.cast_pos
alias⟨Zk,_⟩:=disjoint_iff_inter_eq_empty
alias⟨Zm,_⟩:=mem_powerset
alias⟨_,Zp⟩:=mem_product
alias⟨Zq,_⟩:=card_eq_zero
alias⟨Zs,_⟩:=card_eq_two
alias⟨Zu,Zv⟩:=inter_eq_left
alias⟨Zw,Zx⟩:=sdiff_eq_empty_iff_subset
alias⟨_,Zz⟩:=singleton_subset_iff
alias⟨ZA,ZB⟩:=not_disjoint_iff
alias⟨_,ZD⟩:=neg_nonneg
alias⟨_,ZF⟩:=neg_nonpos
alias⟨_,ZH⟩:=sub_nonneg
alias⟨_,ZJ⟩:=sub_pos
alias⟨_,ZL⟩:=exp_le_one_iff
alias⟨_,ZN⟩:=inter_eq_right
alias⟨_,ZP⟩:=union_eq_left
alias⟨ZQ,_⟩:=insert_subset_iff
alias ZS:=L40_s6
alias Yd:=Nat.eq_zero_of_le_zero
alias Yh:=Nat.sub_add_cancel
alias Yi:=Subset.antisymm
alias Yk:=add_neg_cancel
alias Yn:=add_sum_erase
alias Yp:=and_iff_right_iff_imp
alias YA:=card_image_of_injective
alias YB:=card_insert_le
alias YF:=card_le_card_sdiff_add_card
alias YJ:=card_range
alias YN:=castNN
alias YQ:=div_le_div_of_nonneg_left
alias YR:=div_le_self
alias YU:=div_nonneg
alias YV:=div_nonpos_of_nonpos_of_nonneg
alias Xb:=exp_log
alias Xl:=inter_union_distrib_left
alias Xo:=le_mul_of_one_le_left
alias Xr:=le_of_not_gt
alias Xv:=log_le_self
alias XB:=max_eq_left
alias XE:=mem_of_mem_erase
alias XP:=mul_nonpos_of_nonneg_of_nonpos
alias XQ:=mul_one
alias XV:=mul_sum
alias XX:=neg_add_cancel
alias XZ:=one_add_mul_le_pow
alias Wc:=one_mul
alias Wi:=prod_insert
alias Wj:=Finset.prod_le_prod
alias Wk:=prod_nonneg
alias Wl:=proper_union
alias Wo:=rpow_add_one
alias Wp:=rpow_le_rpow_of_exponent_le
alias Ws:=rpow_one
alias Wx:=sparseNu
alias Wz:=sub_eq_add_neg
alias WA:=sub_le_iff_le_add
alias WH:=subset_inter
alias WM:=sum_empty
alias WR:=sum_insert
alias WS:=sum_mul
alias WU:=sum_nonneg
alias WV:=sum_nonpos
alias Vb:=union_empty
alias Vc:=union_right_comm
alias Ve:=union_subset_union
alias Vg:=zero_div
alias Vh:=zero_lt_one
alias He3:=abs_le
alias He4:=exp_le_exp
alias He5:=one_le_rpow
lemma Hd0:(0:Ml)<2:=by norm_num
lemma Hd1:(0:Ml)<=2:=by norm_num
lemma Hd2:(1:Ml)<=2:=by norm_num
lemma Hd3:(0:Ml)<=10:=by norm_num
lemma Hd4:(0:Ml)<=100000000:=by norm_num
lemma Hd5:(0:Ml)<=10000000:=by norm_num
lemma Hd6:(0:Ml)<=4:=by norm_num
lemma Hd7:(0:Ml)<=8:=by norm_num
lemma Hd8:0<=log 2:=by linarith[gG]
variable {n b k j M K c t:Mm}{H P:Lf n}{x:Ml}{r:fB}
def mg (b:Mm)(H P:Mo n)(X:eN n->Ml) :=
 av (dE b H) (gated P λ G=>exp (X G))
def d5 (b:Mm)(H P:Mo n) :=
 ∀ U∈gY b H,¬ aI U⊆aA (H∪P)
lemma oN(hf:(dE b H).Nonempty)(P:Lf n):
 d5 b H P↔∃G∈dE b H,gB G P:=by
 constructor
 ·intro t
  obtain⟨G,g⟩:=realize _ (cR (H∪P));obtain⟨h,p⟩:=(Wl ..).mp ((gO ..).mpr g.symm.subset);obtain⟨L,l⟩:=hf;have y:dW b L=H:=(jb l).2;refine⟨G,kb ⟨hR _,Yi ?_ ?_⟩,p⟩
  ·intro U i
   obtain⟨_,s,e⟩:=jb i;by_contra a;apply t U (ka ⟨kc ⟨bT _,s⟩,a⟩);rw[<-g];intro V j;have r:=(jc j).1;exact kb ⟨pm (bT _) j,λ _ u _ v=>e _ (r u) _ (r v)⟩
  intro U i;exact kb ⟨hR _,(jb (y.symm ▸ i:U∈dW b L)).2.1,h U i⟩
 rintro⟨G,g,p⟩ U u m;have y:dW b G=H:=(jb g).2;have h:gB G H:=by rw[<-y];exact λ _ i=>(jb i).2.2
 have s:=m.trans ((gO ..).mp ((Wl ..).mpr ⟨h,p⟩));have a:gB G {U}:=(gO ..).mpr (by simpa[aA] using s)
 obtain⟨v,f⟩:=ja u;apply f;rw[<-y];exact kb ⟨hR _,(jc v).2,a U (by simp)⟩
lemma oH (hf:(dE b H).Nonempty):d5 b H ∅:=by
 obtain⟨G,h⟩:=hf;exact(oN ⟨G,h⟩ _).mpr ⟨G,h,by simp[gB]⟩
lemma tC{R:aG n}(h:bs n b x)(hf:(dE b H).Nonempty)
 (p:P∈dF R K (b-1) r)(a:gR H P∨iU b H P):
 d5 b H P:=by
 have k:=(bw h).2.1;simp only[dF,kJ,ac] at p;intro U i s;have z:=oH hf
 have u:=z U i;rw[Vb] at u;obtain⟨e,v,y⟩:=not_subset.mp u;rw[aA,bX] at s;obtain⟨V,m,rV⟩:=Za ((je (s v)).resolve_left y);obtain⟨l,o⟩:=jc v;have sub:=(jc rV).1;have bU:=(jc (ja i).1).2;have cV:=(p.1.2.2.2.2 V m).2;obtain⟨w,j,q⟩:=not_subset.mp (show ¬U⊆V by
  intro r;have:=aC r;omega)
 have t (d) (hd:d∈e):({d,w}:aG n)∈aI U∩aA H:=by
  have e':({d,w}:aG n)∈aI U:=
   kc ⟨iH (l hd) (Zz j),
    kZ (by rintro rfl;exact q (sub hd))⟩
  refine kd ⟨e',(je (s e')).resolve_right ?_⟩;intro f;obtain⟨B,hB,r⟩:=Za f;have L:=(jc r).1;have ne:V≠B:=by rintro rfl;exact q (L (by simp))
  exact Zc (p.1.2.1 m hB ne) (sub hd) (L (by simp))
 obtain⟨d,g,ne,rfl⟩:=Zs o;have D:d∈({d,g}:aG n):=by simp
 have G:g∈({d,g}:aG n):=by simp
 have A:=t d D;have B:=t g G;rcases a with r|r
 ·obtain⟨X,x,hX⟩:=Za (jd A).2
  obtain⟨Y,b',hY⟩:=Za (jd B).2;have I:=(jc hX).1;have J:=(jc hY).1;have K:¬M8 X Y:=λ dis=>Zc dis
   (I (by simp:w∈({d,w}:aG n))) (J (by simp))
  have xx:X∈kY H X:=kb ⟨x,Relation.ReflTransGen.refl⟩;have yy:Y∈kY H X:=kb ⟨b',Relation.ReflTransGen.single ⟨x,b',K⟩⟩;exact ne (iQ.mp ((r V m).2 X x) d
   (kd ⟨sub D,Zb ⟨X,xx,I (by simp)⟩⟩) g
   (kd ⟨sub G,Zb ⟨Y,yy,J (by simp)⟩⟩))
 have c:2<=#(aI U∩aA H):=by
  by_contra! e;have L:=iQ.mp (show #(aI U∩aA H)<=1 by omega) _ A _ B
  have d':d≠w:=by rintro rfl;exact q (sub D)
  have:d∈({g,w}:aG n):=L ▸ (iZ ..);simp[d',ne] at this
 have f:aY H U⊆aA P\aA H:=by
  intro F hF;obtain⟨j,k⟩:=ja hF;exact ka ⟨(je (s j)).resolve_left k,k⟩
 have n':¬M8 (aY H U) (aA P\aA H):=by
  have u:({d,g}:aG n)∈aY H U:=ka ⟨v,y⟩;exact λ m=>Zc m u (f u)
 have i':U∈(iA b H).filter (λ V=>¬M8 (aY H V) (aA P\aA H)):=
  kb ⟨kb ⟨i,c⟩,n'⟩
 have l:=(gD (f:=λ U=>cI (aY H U\(aA P\aA H)))
  (λ _ _=>by unfold cI Lw;positivity) i').trans r.2.2.1
 rw[Zx f] at l;have n1:(1:Ml)<n:=by linarith[(bw h).1]
 exact(rpow_lt_one_of_one_lt_of_neg n1 (by norm_num:(-1/10:Ml)<0)).not_ge
  (by simpa[cI,Lw,bE] using l)
lemma uI(hf:(dE b H).Nonempty)(s:d5 b H P)(X:eN n->Ml):
 0< mg b H P X:=by
 obtain⟨G,h,g⟩:=(oN hf P).mp s;apply kL _ (Zj (Zf hf));refine sum_pos' (λ _ _=>by unfold gated;split;exact(iB _).le;exact lf) ⟨G,h,?_⟩
 simp[gated,g,iB]
def estimate (b:Mm)(H:Mo n)(T:Trial n)(D:Ml)(X:gS n->eN n->Ml)
    (w:gS n->Ml) (a v:Ml) (pair:gS n->gS n->Ml) :=
 (∀ i∈T.C,d5 b H i.2->log (1-ε/2)+(a-v/2)+log (w i)<=log (mg b H i.2 (X i)) ∧
    let s:=1+10/D;
    log (mg b H i.2 (λ G=>s*X i G))<=log (ε/2)+(a-v/2)+log (w i)+10) ∧
 ∀ i∈T.C,∀ j∈T.C,
   d5 b H (i.2∪j.2)->log (mg b H (i.2∪j.2) (λ G=>X i G+X j G)) <=
   pair i j+log (1+ε)+(log (w i)+log (w j))
lemma s8(b:Mm)(H P:Lf n)(X:eN n->Ml)(t:Ml):
 mg b H P (λ G=>X G+t)=mg b H P X*exp t:=by
 unfold mg av;rw[du,WS];congr 1;exact aX rfl λ G _=>by simp[gated,lB,ite_mul]
set_option maxHeartbeats 800000 in
lemma Jz{T:Trial n}{X:gS n->eN n->Ml}{w z:gS n->Ml}
 {a v D:Ml}{pair:gS n->gS n->Ml}
 (hf:(dE b H).Nonempty)(dp:0<D)
 (hl:T.loss=exp (2*D))
 (ok:∀i∈T.C,d5 b H i.2)
 (hw:∀i∈T.C,0<w i)
 (hz:∀i∈T.C,exp (-D)<=z i)
 (hs:∀i∈T.C,∀G,T.source i G=exp (X i G)/z i)
 (hr:∀i∈T.C,T.raw i=exp (a-v/2)*w i/z i)
 (hc:∀i∈T.C,∀j∈T.C,exp (pair i j)<=exp (2*a-v)*T.farCost i j)
 (e:estimate b H T D X w a v pair):Single b H T∧Pair b H T:=by
 have pf:0<=frequency b H:=by unfold frequency;positivity
 have pos i hi:0<z i:=(iB _).trans_le (hz i hi);have zz i hi:exp (log (z i))=z i:=Xb (pos i hi);have src i (hi:i∈T.C) G:T.source i G=exp (X i G+-log (z i)):=by
  rw[hs i hi,lB,nh,zz i hi,es]
 constructor
 ·intro i hi
  have wi:=hw i hi;have zi:=pos i hi;obtain⟨lo,up⟩:=e.1 i hi (ok i hi);dsimp only;rw[hr i hi,planting _ _ _ _ hf,<-aT];constructor
  ·apply aW _ pf
   rw[show T.source i=_ from funext (src i hi)];change _<=mg b H i.2 _;rw[s8,nh,zz i hi,<-es,<-hJ];apply qY _ zi.le;rw[<-He4,lB,lB,Xb wi,Xb (uI hf (ok i hi) _),
    Xb (show 0<1-ε/2 by norm_num[ε]),aT] at lo
   exact lo
  let t:=10/D;have tp:0<=t:=by unfold t;positivity
  have td:t*D=10:=bI _ dp.ne';refine⟨t,tp,?_⟩;rw[planting _ _ _ _ hf,<-aT];apply aW _ pf;let u:=-log (z i);have ul:u<=D:=by
   have m:=gL (iB _) (hz i hi);rw[nj] at m;unfold u;linarith
  have f:(λ G=>T.source i G*(T.source i G/T.loss)^t)=
   λ G=>exp ((1+t)*X i G+(u+t*(u-2*D))):=by
   funext G;rw[src i hi,hl,<-exp_sub,<-exp_mul,<-lB];congr 1;unfold u;ring
  rw[f];change mg b H i.2 _<=_;rw[s8];dsimp only at up;rw[<-He4,lB,lB,lB,Xb wi,Xb (uI hf (ok i hi) _),
   Xb (show 0<ε/2 by norm_num[ε]),aT (ε/2) (exp _) (w i)] at up
  refine(aW up (iB _).le).trans ?_;have l:exp 10*exp (u+t*(u-2*D))<=(z i)⁻¹:=by
   rw[<-lB,<-zz i hi,<-nh,He4];unfold u at ul ⊢;linarith only[td,bj ul tp]
  rw[aT,<-hJ,es _ (z i)];exact bj l (by unfold ε;positivity)
 intro i hi j hj far;have wi:=hw i hi;have wj:=hw j hj;have zi:=pos i hi;have zj:=pos j hj;have f:(λ G=>T.source i G*T.source j G)=
  λ G=>exp (X i G+X j G+-(log (z i)+log (z j))):=by
  funext G;rw[src i hi,src j hj,<-lB];congr 1;ring
 rw[planting _ _ _ _ hf,f,hr i hi,hr j hj];apply aW _ pf;change mg b H (i.2∪j.2) _<=_;rw[s8,nh,lB (log _),zz i hi,zz j hj];have e':mg b H (i.2∪j.2) (λ G=>X i G+X j G)<=exp (pair i j)*(1+ε)*(w i*w j):=by
  by_cases y:∃G∈dE b H,gB G (i.2∪j.2)
  ·have d:=(oN hf _).mpr y
   have m:=e.2 i hi j hj d;rw[<-He4,lB,lB,lB,Xb wi,Xb wj,
    Xb (uI hf d _),Xb (show 0<1+ε by norm_num[ε])] at m
   exact m
  unfold mg av;rw[gF,Vg]
  ·unfold ε;positivity
  intro G g;exact bA (λ f=>y ⟨G,g,f⟩)
 refine(aW e' (by positivity)).trans ?_
 have h:=aW (hc i hi j hj) (show 0<=1+ε by unfold ε;norm_num)
 rw[show 2*a-v=(a-v/2)+(a-v/2) by ring,lB] at h
 convert aW h (show 0<=w i*w j*(z i*z j)⁻¹ by positivity) using 1<;>ring
lemma oF(hc:1<=c)(r:fB){q V:Ml}(p:0<=V)
 (h:q=(r c:Ml)/V∨q=0)(m:Mm):
 2*(q*V*d c-dD c r)/d m<=0∧0<=q:=by
 have w:(r c:Ml)*d c<=dD c r:=gD
  (f:=λ i=>(r i:Ml)*d i) (λ _ _=>by unfold d;positivity) (fo.mpr ⟨hc,lf⟩)
 have a:q*V<=r c∧0<=q:=by
  rcases h with rfl|rfl
  ·refine⟨?_,YU (YN _) p⟩
   by_cases e:V=0
   ·simp[e]
   rw[bI _ e]
  simp
 exact⟨YV (XP (by norm_num)
  (sub_nonpos.mpr ((aW a.1 (YN _)).trans w))) (YN _),a.2⟩
def tD (A B:Mo n)(h q l:Ml)(G:eN n) :=
 h*num A (jU G)-q*num B (jU G)+l
lemma v6(A B:Lf n){h q z:Ml}(l:Ml)
 (hh:h<=0)(hq:0<=q)(hz:0<=z)(G:eN n):
 tiltWeight A B h q l z G=exp (tD A B h q l G)/z:=by
 rw[tiltWeight,eO hh,XB hq,XB hz]
 rfl
def rC (b k:Mm)(H:Mo n)(j:Mm)(r:fB) :=
 let c:=b-1
 let m:=(r c:Ml)
 let R:=cC H
 let V:=nu R.card c
 let W:=nu (n-b*j) c
 let N:=d n
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/N
 let l:=-q*(b*nu n b-V)-h*(N/2)
 let X:=tD (aI univ) (R.powersetCard c) h q l
 estimate b H (sparseTrial b k H j r) (bE n (249/1000)) (λ _=>X) (λ _=>1)
    (-f*log 2-m*n/pwr c) (f^2/N+m^2/W) λ i j =>
   let I:=dS i.2 j.2
   let J:=bigJ c i.2 j.2
   (-(2*f-I))*log 2-(2*m-2*J)*n/pwr c-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W+2*q*J
set_option maxHeartbeats 800000 in
lemma yC(h:bs n b x)(_hx:x<=996/1000)(hf:(dE b H).Nonempty)
 (_p:mI b k H j r)(e:rC b k H j r):
 let T:=Lu b k H j r
 Single b H T∧Pair b H T:=by
 intro T;let c:=b-1;let m:=(r c:Ml);let W:=nu (n-b*j) c;let V:=nu #(cC H) c;let f:=dD c r;let D:=bE n (249/1000);have nn:=(bw h).1;have np:0<(n:Ml):=by linarith
 have dl:0<D:=by unfold D bE;positivity
 unfold rC at e;refine Jz (T:=T) (z:=λ _=>1) hf dl rfl ?_ (λ _ _=>by norm_num)
  (λ _ _=>ZL (by linarith)) ?_ ?_ ?_ e
 ·intro i hi
  exact tC h hf (jb hi).2.2.1 (Or.inl (jb hi).2.2.2)
 ·intro i hi G
  have s:=oF (c:=c) (by unfold c;have:=(bw h).2.1;omega) r
   (show 0<=V by unfold V nu;positivity) (Or.inl rfl) n
  exact v6 _ _ _ s.1 s.2 (by norm_num) G
 ·intro i hi
  dsimp only[T,Lu,f,m,W,c];rw[XQ,div_one];congr 1;ring
 ·intro i hi u hu
  dsimp only[T,Lu,f,m,W,c];rw[<-lB];exact gN (by congr 1;ring)
def px (b k:Mm)(y:Ml)(H:Mo n)(M K:Mm)(r:fB) :=
 let c:=b-1
 let m:=(r c:Ml)
 let V:=nu M c
 let N:=d M
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/N
 let X:=λ i:gS n =>
   let R:=cC i.1
   let l:=h*(∑ e∈aY H R,(1+ny b H e)/2) -
       q*((O5 c H R).card/pwr (cS c 2))+q*centerB b H R
   tD (aY H R) (O5 c H R) h q (-l)
 let w:=λ i:gS n=>iF b H i.2
 estimate b H (dA b k y H M K r) (bE n (1/5)) X w (-f*log 2-m*n/pwr c) (f^2/N+m^2/V)
    λ i j =>
     let R:=cC i.1
     let T:=cC j.1
     let l:=(R∩T).card
     let I:=dS i.2 j.2
     let Y:=((aA i.2∩aI T).card:Ml)+(aA j.2∩aI R).card
     let Z:=ey c i.2 T+ey c j.2 R
     (-(2*f-I))*log 2-2*m*n/pwr c-f/N*(2*f+Y)-2*m^2/V-q*Z+
       f^2/N+m^2/V+(-f/N)^2*d l+q^2*nu l c+I*bE n (-45/100)
set_option maxHeartbeats 1000000 in
lemma w7(h:bs n b x)(_hx:996/1000<x)(hf:(dE b H).Nonempty)
 (_p:fQ b k (x-1) H M K r)(e:px b k (x-1) H M K r)
 (z:∀{P},P∈retained b k (x-1) H M K->exp (-bE n (15/100))<=lY b H K r (cC P)):
 let T:=dA b k (x-1) H M K r
 Single b H T∧Pair b H T:=by
 intro T;let c:=b-1;let m:=(r c:Ml);let V:=nu M c;let f:=dD c r;let D:=bE n (1/5);have nn:=(bw h).1;have np:0<(n:Ml):=by linarith
 have dl:0<D:=by unfold D bE;positivity
 let Z:=λ i:gS n=>lY b H K r (cC i.1);have zl:∀i∈T.C,exp (-D)<=Z i:=λ i hi=>
  lt (He4.mpr (neg_le_neg (jv (by linarith:(1:Ml)<=n)
    (by norm_num:(15:Ml)/100<=1/5)))) (z (jb hi).2.1)
 unfold px at e;refine Jz (T:=T) hf dl rfl ?_ ?_ zl ?_ ?_ ?_ e
 ·intro i hi
  exact tC h hf (jb hi).2.2.1 (Or.inr (jb hi).2.2.2)
 ·intro i hi
  have t:iU b H i.2:=(jb hi).2.2.2;rw[iF,aZ t.1];apply prod_pos;intro _ _;split<;>positivity
 ·intro i hi G
  have s:=oF (c:=c) (by unfold c;have:=(bw h).2.1;omega) r
   (show 0<=V by unfold V nu;positivity)
   (q:=if x-1<=46/100 then m/V else 0) (by split;exact .inl rfl;exact .inr rfl) M
  exact v6 _ _ _ s.1 s.2 ((iB _).le.trans (zl i hi)) G
 ·intro i hi
  dsimp only[Z,T,dA,f,m,V,c];congr 3;ring
 ·intro i hi u hu
  dsimp only[T,dA,f,m,V,c];rw[<-lB];exact gN (by congr 1;ring)
variable {R U V:aG n}{a u v:Fin n}{s B D δ:Ml}
def hit (H:Mo n)(U:aG n):Ml:=(aI U∩aA H).card
def pay (H:Mo n)(s:Ml)(U:aG n):=1+s*hit H U
def nR (H:Mo n)(s:Ml)(P:Mo n):=∏ U∈P,pay H s U
def h6 (P:Mo n)(v:Fin n):=fz (P.filter (λ U=>v∈U))
def nbr (H:Mo n)(v:Fin n):=fz ((aA H).filter (λ U=>v∈U))
def Gd (H:Mo n)(D:Ml):=∀ v,((nbr H v).card:Ml)<=D
lemma b7:u∈h6 P v↔∃U∈P,v∈U∧u∈U:=by
 simp only[h6,fz,bN,ac,id_eq];grind
lemma oO(d:ev P)(h:∀W∈P,#W<=c)(v:Fin n): #(h6 P v)<=c:=by
 by_cases e:∃U∈P,v∈U
 ·obtain⟨U,hu,hv⟩:=e
  refine(aC ?_).trans (h U hu);intro u a;obtain⟨V,hV,hv',h'⟩:=b7.mp a;by_cases y:U=V
  ·rwa[y]
  exact(Zc (d hu hV y) hv hv').elim
 have:h6 P v=∅:=by ext;simp[b7];grind
 simp[this]
lemma oY(H:Lf n)(U:aG n):0<=hit H U:=YN _
lemma G3(H:Lf n)(U:aG n)(h:0<=s):1<=pay H s U:=
 bJ (ak h (oY _ _))
lemma tE(H:Lf n)(U:aG n)(h:0<=s):0<=pay H s U:=
 zo.trans (G3 _ _ h)
lemma sK(H P:Lf n)(h:0<=s):0<=nR H s P:=
 Wk λ U _=>tE H U h
def ren (u v:Fin n)(U:aG n):=U.image (Equiv.swap u v)
def oP (u v:Fin n)(P:Mo n):=P.image (ren u v)
lemma s9(u v:Fin n)(U:aG n):#(ren u v U)=#U:=
 YA _ (Equiv.swap u v).injective
lemma oK(u v w:Fin n)(U:aG n):
 w∈ren u v U↔Equiv.swap u v w∈U:=by
 constructor
 ·intro i
  obtain⟨a,h,rfl⟩:=ji i;simpa using h
 intro h;exact ki ⟨_,h,by simp⟩
lemma tF(u v:Fin n)(U:aG n):ren u v (ren u v U)=U:=by
 ext;simp[oK]
lemma tG(u v:Fin n):Function.Injective (ren u v):=
 Function.LeftInverse.injective (tF u v)
lemma uJ(u v:Fin n)(P:Lf n):oP u v (oP u v P)=P:=by
 simp[oP,image_image,Function.comp_def,tF]
lemma xR(hu:u∉U)(hv:v∉U):ren u v U=U:=by
 ext z;rw[oK];by_cases e:z=u
 ·simp[e,hu,hv]
 by_cases f:z=v
 ·simp[f,hu,hv]
 rw[Equiv.swap_apply_of_ne_of_ne e f]
lemma zM(hu:u∈R)(hv:v∈R)(hp:P∈dF R K c r):
 oP u v P∈dF R K c r:=by
 simp only[dF,kJ,ac,hR,jF] at hp ⊢;obtain⟨⟨d,h,e,k⟩,g⟩:=hp;refine⟨⟨?_,?_,?_,?_⟩,?_⟩
 ·intro A ha C hc ne
  obtain⟨U,hU,rfl⟩:=ji ha;obtain⟨V,hV,rfl⟩:=ji hc;exact Zd λ z i j=>Zc
   (d hU hV (λ l=>ne (l ▸ rfl))) ((oK ..).mp i) ((oK ..).mp j)
 ·ext z
  have q:Equiv.swap u v z∈R↔z∈R:=by
   by_cases e:z=u
   ·simp[e,hu,hv]
   by_cases f:z=v
   ·simp[f,hu,hv]
   rw[Equiv.swap_apply_of_ne_of_ne e f]
  rw[<-q,<-h];simp[fz,oP,oK]
 ·rw[oP,YA _ (tG u v),e]
 ·intro W hw
  obtain⟨V,i,rfl⟩:=ji hw;rw[s9];exact k V i
 ·intro i hi
  have h':((oP u v P).filter λ W=>#W=i)=
   oP u v (P.filter λ W=>#W=i):=by
   ext W;simp only[oP,ac,bG];constructor
   ·rintro⟨⟨V,hV,rfl⟩,t⟩
    rw[s9] at t;exact⟨V,⟨hV,t⟩,rfl⟩
   rintro⟨V,⟨hV,t⟩,rfl⟩;exact⟨⟨V,hV,rfl⟩,(s9 ..).trans t⟩
  rw[h',oP,YA _ (tG u v),g i hi]
def m5 (R:aG n)(K c:Mm)(r:fB)(U:aG n) :=
 (dF R K c r).filter λ P=>U∈P
lemma zN(hu:u∈R)(hv:v∈R)(K c:Mm)(r:fB)
 (U:aG n)(f:Lf n->Ml):
 (∑P∈m5 R K c r U,f (oP u v (P.erase U)))=
  ∑P∈m5 R K c r (ren u v U),f (P.erase (ren u v U)):=by
 have a {X:aG n} {Q:Lf n} (h:Q∈m5 R K c r X):
  oP u v Q∈m5 R K c r (ren u v X):=
  kb ⟨zM hu hv (jb h).1,
   hS _ (jb h).2⟩
 refine sum_bij' (λ Q _=>oP u v Q) (λ Q _=>oP u v Q)
  (λ _ h=>a h) (λ _ h=>by simpa only[tF] using a h)
  (λ _ _=>uJ ..) (λ _ _=>uJ ..) ?_
 intro Q _;congr 1;ext W;simp only[oP,bG,eW];constructor
 ·rintro⟨X,⟨ne,h⟩,rfl⟩
  exact⟨λ i=>ne (tG u v i),X,h,rfl⟩
 rintro⟨ne,X,h,rfl⟩;exact⟨X,⟨λ i=>ne (by rw[i]),h⟩,rfl⟩
lemma v7(_hs:0<=s)(hs':s<=1)(h:#U<=c)(H:Lf n):
 pay H s U<=1+(c:Ml)^2:=by
 have z:hit H U<=(c:Ml)^2:=by
  unfold hit
  norm_cast
  refine(aC aN).trans ?_;rw[aI,aP];exact(fd _ _).trans (gv h _)
 exact aa lf (dQ (oY H U) hs' |>.trans z)
lemma G4(hs:0<=s)(hs':s<=1)(d:ev P)(h:∀U∈P,#U<=c)
 (H:Lf n)(u v:Fin n):
 nR H s P<=(1+(c:Ml)^2)^2*nR H s (oP u v P):=by
 let D:=λ z=>P.filter λ U=>z∈U;have card z:#(D z)<=1:=by
  apply iQ.mpr;intro U a V b;obtain⟨i,j⟩:=jb a;obtain⟨k,l⟩:=jb b;exact by_contra λ e=>Zc (d i k e) j l
 let A:=D u∪D v;have sub:A⊆P:=mN (aJ _ _) (aJ _ _);have a:#A<=2:=(dK _ _).trans (kD (card u) (card v));have e:(∏U∈A,pay H s U)<=(1+(c:Ml)^2)^2:=
  (show _<=(1+(c:Ml)^2)^#A by
   rw[<-kB];exact Wj (λ _ _=>tE _ _ hs) (λ U i=>v7 hs hs' (h U (sub i)) H)).trans
   (fT (by simp) a)
 unfold nR oP;rw[prod_image (tG u v).injOn,<-prod_sdiff sub,<-prod_sdiff (f:=λ U=>pay H s (ren u v U)) sub];rw[cY _ (∏U∈A,pay H s U)];refine bk e ?_ (Wk λ _ _=>tE _ _ hs) (by positivity)
 apply lt _ (gy (Wk λ _ _=>tE _ _ hs)
  (one_le_prod (λ _ _=>G3 H _ hs)))
 apply gN;apply prod_congr rfl;intro U i;obtain⟨ip,ia⟩:=ja i;rw[xR (λ y=>ia (ke (Or.inl (kb ⟨ip,y⟩))))
  (λ y=>ia (ke (Or.inr (kb ⟨ip,y⟩))))]
def p5 (H:Mo n)(s:Ml)(R:aG n)(K c:Mm)(r:fB)(U:aG n) :=
 ∑ P∈m5 R K c r U,nR H s (P.erase U)
lemma oQ(hp:P∈m5 R K c r U):
 ev (P.erase U)∧(∀V∈P.erase U,#V<=c)∧
  (∀V∈P.erase U,V⊆R∧M8 V U):=by
 simp only[m5,dF,kJ,ac,hR,jF] at hp;obtain⟨⟨⟨d,h,_,k⟩,_⟩,q⟩:=hp;refine⟨λ _ a _ b ne=>d (jg a).2 (jg b).2 ne,
  λ V i=>(k V (jg i).2).2,?_⟩
 intro V j;obtain⟨ne,i⟩:=jg j;exact⟨λ w l=>h ▸ (show w∈fz P from Zb ⟨V,i,l⟩),d i q ne⟩
lemma uK(H:Lf n)(hs:0<=s)(R:aG n)(K c:Mm)(r:fB)(U:aG n):
 0<=p5 H s R K c r U:=WU λ _ _=>sK _ _ hs
lemma yD(hs:0<=s)(hs':s<=1)(hU:#U<=c)
 (hr:2*(c+1)<=#R)(a v:Fin n):
 (#R:Ml)*(∑P∈m5 R K c r U,if v≠a∧v∈h6 (P.erase U) a then
  nR H s (P.erase U) else 0)<=
  2*(1+(c:Ml)^2)^2*c*p5 H s R K c r U:=by
 let T:=R\insert a U;let C:=m5 R K c r U;let W:=nR H s;let Z:=(1+(c:Ml)^2)^2;let g:=λ v Q=>if v≠a∧v∈h6 Q a then W Q else 0;have gp v Q:0<=g v Q:=by unfold g W;split;exact sK _ _ hs;exact lf
 by_cases hv:v∈T
 ·have j z (hz:z∈T):
   (∑P∈C,g v (P.erase U))<=Z*∑P∈C,g z (P.erase U):=by
   obtain⟨vr,vf⟩:=ja hv;obtain⟨zr,zf⟩:=ja hz;simp only[gM,not_or] at vf zf;have e:=zN vr zr K c r U (g z);rw[xR vf.2 zf.2] at e;unfold C;rw[<-e,XV];refine aE λ P hP=>?_;unfold g;split
   next t=>
    obtain⟨V,i,j,k⟩:=b7.mp t.2;have o:z∈h6 (oP v z (P.erase U)) a:=
     b7.mpr ⟨ren v z V,hS _ i,(oK ..).mpr (by
      rw[Equiv.swap_apply_of_ne_of_ne (Ne.symm vf.1) (Ne.symm zf.1)];exact j),
      (oK ..).mpr (by simp[k])⟩
    rw[aZ ⟨zf.1,o⟩];exact G4 hs hs' (oQ hP).1 (oQ hP).2.1 _ _ _
   exact ak (bH _) (gp _ _)
  have q:=aE j;rw[qS,aD,<-XV,fE] at q;have l:(#R:Ml)<=2*#T:=by
   have i:=aC (show R∩insert a U⊆insert a U from cO);have f:=YB a U;have m:=bO R (insert a U);unfold T;exact_mod_cast (show #R<=2*#(R\insert a U) by omega)
  change (#R:Ml)*(∑P∈C,g v (P.erase U))<=2*Z*c*_;refine(aW l (WU λ _ _=>gp _ _)).trans ?_;rw[aT,aT (2*Z),aT 2];refine(bj q Hd1).trans (bj (bj ?_ (bH _)) (by norm_num))
  rw[p5,XV];refine aE λ P hP=>?_;unfold g;rw[<-bv,qS,aD];apply aW _ (sK _ _ hs);exact Zh ((aC (λ _ i=>(jb i).2.2)).trans
   (oO (oQ hP).1 (oQ hP).2.1 a))
 have h:(∑P∈C,g v (P.erase U))=0:=by
  apply gF;intro P hp;apply bA;rintro⟨ne,l⟩;obtain⟨V,i,j,k⟩:=b7.mp l;obtain⟨r,d⟩:=(oQ hp).2.2 V i;exact hv (ka ⟨r k,by simp[ne,Zc d k]⟩)
 change _*(∑P∈C,g v (P.erase U))<=_;rw[h,ei];exact ak (by positivity) (uK _ hs ..)
lemma JR(hs:0<=s)(hP:P∈m5 R K c r U)(hu:u∈U)
 (v:Fin n)(H:Lf n):
 nR H s (P.erase U)<=nR H s (oP u v (P.erase U))+
  ∑a∈nbr H v,if a≠v∧a∈h6 (P.erase U) v then nR H s (P.erase U) else 0:=by
 by_cases m:∃a∈nbr H v,a≠v∧a∈h6 (P.erase U) v
 ·obtain⟨a,ha,b⟩:=m
  refine eS (sK _ _ hs) ?_;rw[<-bv];exact gD (f:=λ _=>nR H s (P.erase U)) (λ _ _=>sK _ _ hs)
   (kb ⟨ha,b⟩)
 refine fG ?_ (WU λ _ _=>by split;exact sK _ _ hs;exact lf)
 rw[nR,nR,oP,prod_image (tG u v).injOn];refine Wj (λ _ _=>tE _ _ hs) λ V hV=>aa lf (bj ?_ hs);apply Zh;apply aC;intro e he;obtain⟨i,j⟩:=jd he;obtain⟨sub,card⟩:=jc i;have nv:v∉e:=by
  intro ve;obtain⟨a,b,ne,rfl⟩:=Zs card;have A:a∈V:=sub (by simp)
  have B:b∈V:=sub (by simp)
  simp only[gM,eg] at ve;rcases ve with rfl|rfl
  ·exact m ⟨b,b7.mpr ⟨_,j,by simp,by simp⟩,ne.symm,b7.mpr ⟨V,hV,A,B⟩⟩
  exact m ⟨a,b7.mpr ⟨_,j,by simp,by simp⟩,ne,b7.mpr ⟨V,hV,B,A⟩⟩
 refine kd ⟨kc ⟨?_,card⟩,j⟩;intro w hw;have a:w≠u:=by rintro rfl;exact Zc ((oQ hP).2.2 V hV).2 (sub hw) hu
 have b:w≠v:=by rintro rfl;exact nv hw
 rw[oK,Equiv.swap_apply_of_ne_of_ne a b];exact sub hw
lemma zO(hs:0<=s)(hs':s<=1)(hU:#U<=c)
 (hr:2*(c+1)<=#R)(hd:Gd H D)
 (hδ:D*(2*(1+(c:Ml)^2)^2*c)<=#R*δ)
 (hu:u∈U)(hur:u∈R)(hv:v∈R)(K:Mm)(r:fB):
 (1-δ)*p5 H s R K c r U<=p5 H s R K c r (ren u v U):=by
 have h:=aE λ P hP=>JR (K:=K) (r:=r) (R:=R) (c:=c) hs hP hu v H;rw[aH,zN hur hv,fE (s:=m5 R K c r U)] at h;have e:=aE (s:=nbr H v) λ a _=>yD (H:=H) (K:=K) (r:=r) hs hs' hU hr v a;rw[<-XV,qS,aD,<-aT] at e;have m:=e.trans (aW ((aW (hd v) (by positivity)).trans hδ) (uK _ hs ..))
 have p:(0:Ml) < #R:=Zj (by omega)
 unfold p5 at *;apply gs _ p;linarith only[bj h p.le,m]
lemma uL(hs:0<=s)(hs':s<=1)(tc:t<=c)
 (hr:2*(c+1)<=#R)(hd:Gd H D)
 (hδ:D*(2*(1+(c:Ml)^2)^2*c)<=#R*δ)(δp:0<=δ)
 (K:Mm)(r:fB):
 ∃z:Ml,0<=z∧∀U∈R.powersetCard t,
  (1-c*δ)*z<=p5 H s R K c r U∧p5 H s R K c r U<=z:=by
 let F:=p5 H s R K c r;obtain⟨X,hX,g⟩:=exists_max_image (R.powersetCard t) F
  (powersetCard_nonempty.mpr (by omega))
 refine⟨F X,uK _ hs ..,λ V hV=>⟨?_,g V hV⟩⟩;obtain⟨vR,vh⟩:=jc hV;have i (m:Mm) (U:aG n) (hU:U∈R.powersetCard t) (l:#(U\V)<=m):
  F U - (m:Ml)*δ*F X<=F V:=by
  induction m generalizing U with
  | zero=>
   have s:=Zw (Zq (Yd l));have e:=aL s (by rw[vh,(jc hU).2])
   simp[e]
  | succ m ih=>
   obtain⟨uR,uh⟩:=jc hU;by_cases e:U⊆V
   ·have:=aL e (by omega)
    rw[this];exact eD _ (ak (by positivity) (uK _ hs ..))
   obtain⟨u,hu,un⟩:=not_subset.mp e;have j:¬V⊆U:=λ h=>e (aL h (by omega)).symm.subset
   obtain⟨v,hv,vn⟩:=not_subset.mp j;have w:ren u v U⊆R:=by
    intro a ha;by_cases i:a=u
    ·exact i.symm ▸ uR hu
    by_cases o:a=v
    ·exact o.symm ▸ vR hv
    rw[oK,Equiv.swap_apply_of_ne_of_ne i o] at ha;exact uR ha
   have y:ren u v U\V⊆(U\V).erase u:=by
    intro a ha;simp only[ag,oK,eW] at ha ⊢;by_cases i:a=u
    ·simp[i,vn] at ha
    by_cases o:a=v
    ·simp[o,hv] at ha
    rw[Equiv.swap_apply_of_ne_of_ne i o] at ha;exact⟨i,ha⟩
   have k:=aC y;rw[eB (ka ⟨hu,un⟩)] at k;have o:=zO hs hs' (uh.le.trans tc) hr hd hδ hu (uR hu) (vR hv) K r;refine lt ?_ (ih _ (kc ⟨w,(s9 ..).trans uh⟩) (by omega))
   change (1-δ)*F U<=F _ at o;push_cast;linarith only[o,bj (g U hU) δp]
 have a:=i c X hX ((aC ss).trans ((jc hX).2.le.trans tc));unfold F at a ⊢;linarith only[a]
lemma i9{e:aG n}(h:e⊆R)(k:#e<=t): #((R.powersetCard t).filter λ U=>e⊆U)=(#R-#e).choose (t-#e):=by
 rw[<-dV h,<-aP];refine card_bij' (λ U _=>U\e) (λ V _=>V∪e) ?_ ?_ ?_ ?_
 ·intro U hu
  obtain⟨i,j⟩:=jb hu;obtain⟨a,b⟩:=jc i;exact kc ⟨dk a (Subset.refl _),by rw[dV j,b]⟩
 ·intro V hv
  obtain⟨a,b⟩:=jc hv;have d:M8 V e:=Zd λ u i=>(ja (a i)).2;exact kb ⟨kc ⟨mN (a.trans ss) h,by
   rw[cQ d,b,Yh k]⟩,gP⟩
 ·exact λ U h=>jL (jb h).2
 ·intro V h
  have a:=(jc h).1;ext z;simp only[jB,ag,bF] at a ⊢;grind
lemma oG(H:Lf n)(R:aG n)(t:Mm)(hd:0<d #R):
 (∑U∈R.powersetCard t,hit H U)=
  (#(R.powersetCard t):Ml)*(d t*(hit H R/d #R)):=by
 let B:=aI R∩aA H;have w (U) (hu:U∈R.powersetCard t):
  hit H U=∑e∈B,if e⊆U then (1:Ml) else 0:=by
  have f:B.filter (·⊆U)=aI U∩aA H:=by
   ext e;simp only[B,ac,aI,ah,aR];exact⟨λ h=>⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,λ h=>
    ⟨⟨⟨h.1.1.trans (jc hu).1,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw[<-bv,f,qS,aD,XQ,hit]
 rw[aX rfl w,fE];by_cases h:2<=t
 ·have a (e) (he:e∈B):
   (∑U∈R.powersetCard t,if e⊆U then (1:Ml) else 0)=
    ((#R-2).choose (t-2):Ml):=by
   obtain⟨s,k⟩:=jc (jd he).1;rw[<-bv,qS,aD,XQ,i9 s (k.le.trans h),k]
  rw[aX rfl a,qS,aD,aP];have y:(R.card.choose t:Ml)*d t=d #R*((#R-2).choose (t-2):Ml):=by
   unfold d;exact_mod_cast hZ (n:=#R) h
  rw[<-aT,y];change hit H R*_=_;field_simp
 ·have u (e) (he:e∈B):(∑U∈R.powersetCard t,if e⊆U then (1:Ml) else 0)=0:=by
   refine gF λ U hu=>bA λ s=>h ?_;exact(jc (jd he).1).2.symm.le.trans
    ((aC s).trans (jc hu).2.le)
  rw[gF u];simp[d,iW (jI h)]
def d8 (H:Mo n)(R:aG n)(t k:Mm) :=
 (R.powersetCard t).filter λ U=>k<=(aI U∩aA H).card
def edgeFloor (t:Mm):=if t=0 then 0 else t.choose 2+1
set_option maxHeartbeats 600000 in
lemma VE{U A:aG n}{t:Mm}(i:U∈d8 H A (k+1) (t.choose 2+1))(h:1<=t):
 ∃V∈d8 H A k (edgeFloor (t-1)),∃a∈V,∃v∈nbr H a,insert v V=U:=by
 let E:=aI U∩aA H;let W:=fz E;obtain⟨j,b0⟩:=jb i;obtain⟨s,c⟩:=jc j;have d0:t.choose 2+1<=#E:=b0;have r e (he:e∈E):e⊆W:=gQ id he;have ew:E⊆aI W:=λ e m=>kc
  ⟨r e m,(jc (jd m).1).2⟩
 have wt:t<#W:=by
  have y:=aC ew;rw[aI,aP] at y;by_contra! g;have:=cH 2 g;omega
 have w:(t+1:Ml)<=#W:=by exact_mod_cast (show t+1<=#W from wt)
 have cc:(∑v∈W,(#(E.filter (v∈·)):Ml))=#E*(2:Ml):=by
  simp_rw[<-jM];rw[fE];refine Eq.trans (aX (g:=λ _=>(2:Ml)) rfl ?_) (by simp)
  intro e m;rw[jM,eH,ZN (r e m),(jc (ew m)).2];norm_num
 obtain⟨v,a,b⟩:∃v∈W,t=1∨#(E.filter (v∈·))+(t-1).choose 2<#E:=by
  by_cases u:t=1
  · obtain⟨v,m⟩:=Ze (show 0<#W by omega)
    exact⟨v,m,.inl u⟩
  have h:2<=t:=by omega
  suffices e:∃v∈W,#(E.filter (v∈·))+(t-1).choose 2<#E by
    obtain⟨v,m,d⟩:=e;exact⟨v,m,.inr d⟩
  by_contra! l;have p:=(aE (s:=W) (f:=λ _=>(#E:Ml))
   (g:=λ v=>(#(E.filter (v∈·)):Ml)+(t-1:Mm).choose 2)
   (λ v m=>by exact_mod_cast l v m))
  rw[aH,cc,qS,qS,aD,aD] at p;have x:((t.choose 2):Ml)+1<=#E:=by exact_mod_cast d0
  have y:(2:Ml)<=t:=by exact_mod_cast h
  rw[cG] at x;rw[cG,gX (by omega),no] at p
  linarith only[p,aW x (show 0<=(#W:Ml)-2 by linarith),aW w (YN t),y]
 obtain⟨e,m,v0⟩:=Za a;change v∈e at v0;obtain⟨z,o⟩:=jd m;obtain⟨l,q⟩:=jc z;obtain⟨u,g,ne,rfl⟩:=Zs q;have v1:=l v0;refine⟨U.erase v,kb ⟨kc
  ⟨(fV _ _).trans s,by rw[eB v1,c];omega⟩,?_⟩,?_⟩
 ·have j:E⊆E.filter (v∈·)∪(aI (U.erase v)∩aA H):=by
   intro e t;by_cases m:v∈e
   ·exact dG _ (kb ⟨t,m⟩)
   obtain⟨a,b⟩:=jd t;obtain⟨a,d⟩:=jc a;exact cF _ (kd ⟨kc
    ⟨λ w hw=>kg ⟨by rintro rfl;contradiction,a hw⟩,d⟩,b⟩)
  have:=(aC j).trans (dK _ _);unfold edgeFloor;split <;> omega
 simp at v0;rcases v0 with rfl|rfl
 ·exact⟨g,kg ⟨ne.symm,l (by simp)⟩,_,b7.mpr ⟨_,o,by simp,by simp⟩,kv v1⟩
 exact⟨u,kg ⟨ne,l (by simp)⟩,_,b7.mpr ⟨_,o,by simp,by simp⟩,kv v1⟩
lemma reinsert{Y E:Mo n}{N:Mm}(hd:Gd H D)(p:0<=D)
 (jt:j<=t)(tc:t+1<=c)(big:2*c<=N)(h:2*(c:Ml)^2*D<=N*δ)
 (b:0<=B)(l:(#Y:Ml)<=(N-j).choose (t-j)*B)(m:∀V∈Y,#V<=c)
 (z:E⊆Y.biUnion λ V=>V.biUnion λ u=>(nbr H u).image λ v=>insert v V):
 (#E:Ml)<=(N-j).choose (t+1-j)*(B*δ):=by
 refine lt (Zh ((aC z).trans ek)) ?_;rw[fu];refine lt (b:=∑_∈Y,(c:Ml)*D) (aE ?_) ?_
 · intro V i;apply lt (Zh ek);rw[fu]
   refine lt (aE λ u (_:u∈V)=>(Zh iX).trans (hd u)) ?_;rw[qS,aD]
   exact aW (Zh (m _ i)) p
 rw[qS,aD];refine(aW l (by positivity)).trans ?_
 have r:(N-j).choose (t-j)*N<=2*(N-j).choose (t+1-j)*c:=by
   have u:=fX (N-j) (t-j);rw[show t-j+1=t+1-j by omega] at u
   calc
     _<=(N-j).choose (t-j)*(2*(N-j-(t-j))):=eI _ (by omega)
     _=2*(N-j).choose (t+1-j)*(t+1-j):=by rw[<-aT,cY _ 2,aT,<-u,<-aT]
     _<=_:=eI _ (by omega)
 have y:((N-j).choose (t-j):Ml)*N<=2*(N-j).choose (t+1-j)*c:=by exact_mod_cast r
 apply gs _ (show (0:Ml)<N by exact_mod_cast (show 0<N by omega))
 linarith only[aW y (show 0<=(c:Ml)*B*D by positivity),
   bj h (show 0<=((N-j).choose (t+1-j):Ml)*B by positivity)]
lemma oR(hd:Gd H D)(hD:0<=D)(r:Mm)
 (tc:t<=c)(hr:2*(c+1)<=#R)
 (q:2*(c:Ml)^2*D<=#R*δ)(δp:0<=δ)
 : (#(d8 H R t (edgeFloor r)):Ml)<=(R.card.choose t:Ml)*δ^r:=by
 induction r generalizing t with
 | zero=>simp[edgeFloor,d8]
 | succ r ih=>
  let k:=(r+1).choose 2+1;let j:=edgeFloor r
  have p:1<=k:=by unfold k;omega
  have a:=λ t h=>ih (t:=t) h
  rw[iK,show edgeFloor (r+1)=k by simp[edgeFloor,k]]
  cases t with
  | zero=>
   have e:d8 H R 0 k=∅:=by
    apply kK;intro U hu;obtain⟨_,v⟩:=jb hu;have l:=(jc (jb hu).1).2;rw[Zq l] at v;have u:=v.trans (aC aN);rw[aI,aP,dY,iW (by decide)] at u
    omega
   rw[e,dY,gE];positivity
  | succ t=>
   have z:d8 H R (t+1) k⊆(d8 H R t j).biUnion λ V=>
    V.biUnion λ u=>(nbr H u).image λ v=>insert v V:=by
    intro U i;obtain⟨V,l,u,m,v,b,e⟩:=VE (t:=r+1) i (by omega);exact Zb ⟨V,l,Zb ⟨u,m,ki ⟨v,b,e⟩⟩⟩
   exact reinsert (j:=0) (N:=#R) hd hD (by omega) tc (by omega) q
      (by positivity:0<=δ^r) (a t (by omega)) (λ V i=>((jc (jb i).1).2.le.trans (by omega))) z
lemma w8(hd:Gd H D)(hD:0<=D)
 (tc:t<=c)(hr:2*(c+1)<=#R)
 (q:2*(c:Ml)^2*D<=#R*δ)(δp:0<=δ):
 (#(d8 H R t 5):Ml)<=(#(R.powersetCard t):Ml)*δ^3:=by
 rw[aP];refine lt (Zh (aC ?_)) (oR hd hD 3 tc hr q δp)
 intro U u;exact kb ⟨(jb u).1,(show edgeFloor 3<=5 by decide).trans (jb u).2⟩
lemma v8(Q:aG n->Ml)
 (h:∀t∈Icc 1 c,(∑U∈R.powersetCard t,p5 H s R K c r U*Q U)<=0):
 (∑P∈dF R K c r,∑U∈P,nR H s (P.erase U)*Q U)<=0:=by
 have y:(∑t∈Icc 1 c,∑U∈R.powersetCard t,p5 H s R K c r U*Q U)<=0:=
  WV h
 refine lt (gN ?_) y;simp only[p5,m5,WS,bv]
 conv=>rhs;arg 2;ext t;rw[fE]
 rw[fE (s:=Icc 1 c)];apply aX rfl;intro P hp;simp only[dF,kJ,ac] at hp;obtain⟨⟨_,_,g,_,k⟩,_⟩:=hp;rw[<-hH (g:=card) (t:=Icc 1 c)
  (s:=P) (λ U hu=>fo.mpr (k U hu))]
 refine aX rfl λ t _=>?_;simp only[ite_mul,eL,<-bv];apply aX _ (λ _ _=>rfl);ext U;have a (i:U∈P):U⊆R:=g ▸ λ _ h=>Zb ⟨U,i,h⟩;simp only[ac,ah];tauto
structure Light (H:Mo n) (R:aG n) (c:Mm) (D δ:Ml):Prop where
 big:2*(c+1)<=R.card
 deg:Gd H D
 dp:0<=D
 dp':0<=δ
 small:(c:Ml)*δ<=1/2
 e:D*(2*(1+(c:Ml)^2)^2*c)<=R.card*δ
 e':2*(c:Ml)^2*D<=R.card*δ
 mean:d c*(hit H R/d R.card)<=δ
 cap:(R.card:Ml)*(2*(1+(c:Ml)^2)*δ^3)<=1/2
def p6 (H:Mo n)(R:aG n)(c K:Mm)(r:fB)(δ:Ml) :=
 dD c r*(hit H R/d R.card)-K*(2*((c:Ml)+1)*δ^2)
lemma u6(hp:P∈dF R K c r):
 (∑U∈P,d #U)=dD c r:=by
 simp only[dF,kJ,ac] at hp;rw[<-hH (g:=card) (t:=Icc 1 c)
  (s:=P) (λ U hu=>fo.mpr (hp.1.2.2.2.2 U hu))]
 apply aX rfl;intro i hi;rw[aX rfl (g:=λ _=>d i) (λ _ h=>bZ d (jb h).2),
  qS,aD,hp.2 i hi]
def nY (H:Mo n)(R:aG n)(K c:Mm)(r:fB)(s:Ml) :=
 ∑ P∈dF R K c r,nR H s P
def rD (H:Mo n)(R:aG n)(K c:Mm)(r:fB)(s:Ml) :=
 ∑ P∈dF R K c r,∑ U∈P,nR H s (P.erase U)*hit H U
lemma yE(l:Light H R c D δ)(hs:0<=s)(h:s<=1)(K:Mm)(r:fB):
 nY H R K c r s*p6 H R c K r δ<=rD H R K c r s:=by
 let q:=hit H R/d #R;let E:=2*((c:Ml)+1)*δ^2;let W:=pay H s;let A:=p5 H s R K c r;let Q:=λ U:aG n=>W U*(d #U*q-E)-hit H U;have y:∀t∈Icc 1 c,(∑U∈R.powersetCard t,A U*Q U)<=0:=by
  intro t ht;have tc:=(fo.mp ht).2;obtain⟨z,hz,m⟩:=uL hs h tc l.big l.deg l.e l.dp' K r;have hd:0<d #R:=Zj (fF (by have:=l.big;omega))
  have qp:0<=q:=YU (oY ..) hd.le;let p:=d t*q;have pp:0<=p:=ak (YN _) qp;have pd:p<=δ:=(aW (Zh (cH 2 tc)) qp).trans l.mean;let C:=R.powersetCard t;have e:(∑U∈C,hit H U)=(#C:Ml)*p:=oG _ _ _ hd;refine lt (b:=∑U∈C,(z*(1+hit H U)*p - z/2*E - (1-c*δ)*z*hit H U))
   (aE ?_) ?_
  ·intro U i
   have a:=(m U i).1;have b:=(m U i).2;have b':A U*W U<=z*(1+hit H U):=bk b
    (aa lf (dQ (oY _ _) h)) (tE _ _ hs) hz
   have a':z/2<=A U*W U:=by
    refine lt ?_ (gy (uK _ hs ..) (G3 _ _ hs));exact lt (by linarith only[aW l.small hz]) a
   dsimp only[Q];rw[(jc i).2,mB (A U),<-aT (A U) (W U),mB (A U*W U)];exact kF (kF (aW b' pp) (aW a' (show 0<=E by unfold E;positivity))) (aW a (oY ..))
  simp only[bC,<-WS,<-XV,aH,qS,aD,e];unfold E;linarith only[bj (kI pp pd 2) (show 0<=(#C:Ml)*z by positivity),
   bj pd (show 0<=(#C:Ml)*z*c*δ from ak (by positivity) l.dp')]
 have t:=v8 (H:=H) (R:=R) (s:=s) (c:=c) (K:=K) (r:=r) Q y;rw[<-sub_nonpos,nY,rD,WS,<-bC];refine lt (aE λ P hp=>?_) t;have e:p6 H R c K r δ=∑U∈P,(d #U*q-E):=by
  have k:#P=K:=by simp only[dF,kJ,ac] at hp;exact hp.1.2.2.2.1
  rw[bC,qS,aD,k,<-WS,u6 hp]
  rfl
 rw[e,XV,<-bC];refine aE λ U i=>?_;dsimp only[Q,W];rw[mB (nR H s (P.erase U)) (pay H s U*_) _,<-aT (nR H s (P.erase U)) (pay H s U),nR,nR,prod_erase_mul _ _ i]
lemma tH(l:Light H R c D δ)(K:Mm)(r:fB):
 (#(dF R K c r):Ml)*exp (p6 H R c K r δ)<=nY H R K c r 1:=by
 let L:=p6 H R c K r δ;let Z:=nY H R K c r;let F:=λ s=>Z s*exp (-L*s);have h (s:Ml):HasDerivAt Z (rD H R K c r s) s:=by
  have y (P:Lf n):HasDerivAt (λ u=>nR H u P)
   (∑U∈P,nR H s (P.erase U)*hit H U) s:=by
   have v:=HasDerivAt.finsetProd (u:=P) (f:=λ U u=>pay H u U)
    (f':=hit H) (x:=s) λ U _=>by
     simpa[pay] using (((hasDerivAt_id' s).mul_const (hit H U)).const_add 1)
   simpa only[nR,Finset.prod_fn,smul_eq_mul] using v
  simpa only[Z,nY,rD,Finset.sum_fn] using!
   (HasDerivAt.sum (u:=dF R K c r) (A:=λ P u=>nR H u P) λ P _=>y P)
 have a s:HasDerivAt F _ s:=(h s).mul (((hasDerivAt_id' s).const_mul (-L)).exp);have m:MonotoneOn F (nJ 0 1):=by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (λ x _=>(a x).continuousAt.continuousWithinAt)
   (λ x _=>(a x).differentiableAt.differentiableWithinAt) ?_
  intro x i;obtain⟨j,k⟩:=interior_subset i;rw[(a x).deriv];unfold L;linarith only[aW (yE l j k K r) (iB (-p6 H R c K r δ*x)).le]
 have v:=m (show(0:Ml)∈nJ 0 1 by simp) (by simp:(1:Ml)∈nJ 0 1) zo
 have o:Z 0=(#(dF R K c r):Ml):=by simp[Z,nY,nR,pay]
 simp only[F,o,ei,nL,XQ,nh,<-es] at v;exact(dC (iB _)).mp v
lemma zP(l:Light H R c D δ)(k:K<=#R)(r:fB):
 nY H R K c r 1 / 2<=
  ∑P∈dF R K c r with nN H P,nR H 1 P:=by
 let B:=2*(1+(c:Ml)^2)*δ^3;let bad:=λ U:aG n=>if 5<=#(aI U∩aA H) then (1:Ml) else 0;let W:=nR H 1;let Q:=λ U=>pay H 1 U*(bad U-B);let C:=dF R K c r;have bp:0<=B:=by have:=l.dp';unfold B;positivity
 have y:∀t∈Icc 1 c,(∑U∈R.powersetCard t,p5 H 1 R K c r U*Q U)<=0:=by
  intro t ht;have tc:=(fo.mp ht).2;obtain⟨z,hz,m⟩:=uL zo lf tc l.big l.deg l.e l.dp' K r;let S:=R.powersetCard t;refine lt (b:=∑U∈S,(z*(1+(c:Ml)^2)*bad U - z/2*B))
   (aE ?_) ?_
  ·intro U i
   have a:=(m U i).1;have b:=(m U i).2;dsimp only[Q];rw[<-aT,mB];refine kF (aW (bk b (v7 zo lf
    ((jc i).2.le.trans tc) H) (tE _ _ zo) hz)
    (by unfold bad;split<;>norm_num)) (aW ?_ bp)
   exact lt (by linarith only[aW l.small hz,a]:
    z/2<=p5 H 1 R K c r U) (gy (uK _ zo ..) (G3 _ _ zo))
  have e:=w8 l.deg l.dp tc l.big l.e' l.dp';rw[bC,<-XV,qS,aD];unfold S bad B;rw[<-bv,qS,aD];unfold d8 at e;linarith only[bj e (show 0<=z*(1+(c:Ml)^2) by positivity)]
 have t:=v8 Q y;have v:(∑P∈C,(W P - (if nN H P then W P else 0) - W P*((K:Ml)*B)))<=0:=by
  refine lt (aE λ P hp=>?_) t;have kp:#P=K:=by simp only[C,dF,kJ,ac] at hp;exact hp.1.2.2.2.1
  have j:(∑U∈P,nR H 1 (P.erase U)*Q U)=W P*((∑U∈P,bad U)-K*B):=by
   rw[<-kp,<-aD,<-qS,<-bC,XV];apply aX rfl;intro U i;dsimp only[Q];rw[<-aT];exact bZ (·*(bad U-B)) (prod_erase_mul P (pay H 1) i)
  rw[j,mB];refine kF ?_ lf;have b (U):0<=bad U:=by unfold bad;split<;>norm_num
  have w:0<=W P:=sK _ _ zo;split
  ·rw[O1]
   exact ak w (WU λ _ _=>b _)
  next h=>
   unfold nN at h
   push Not at h
   obtain⟨U,i,hi⟩:=h;rw[N6];exact gy w (lt (by unfold bad;rw[aZ (by omega)])
    (gD (f:=bad) (λ _ _=>b _) i))
 rw[bC,bC,<-bv,<-WS] at v;have p:0<=∑P∈C,W P:=WU λ _ _=>sK _ _ zo;have g:(K:Ml)*B<=1/2:=(aW (Zh k) bp).trans l.cap;change (∑P∈C,W P)/2<=∑P∈C with nN H P,W P;linarith only[v,bj g p]
section
variable {e:aG n}{Y:Mo n}{L₀:Ml}
def n8 (R e:aG n)(k:Mm):=(R.powersetCard k).filter (λ U=>e⊆U)
def ray (m k:Mm):=nu m k*d k/d m
lemma ug (he:e∈aI R)(hk:2<=k):
 (n8 R e k).card=(R.card-2).choose (k-2):=by
 obtain⟨l,t⟩:=O8 he;unfold n8;rw[i9 l (t.le.trans hk),t]
lemma pW (he:e∈aI R)(hk:2<=k):
 ((n8 R e k).card:Ml)*cx k=ray R.card k:=by
 have hn:2<=R.card:=by
   obtain⟨s,f⟩:=O8 he;exact f.symm.le.trans (aC s)
 rw[ug he hk,ray,nu,d,d];apply(eq_div_iff (P7 (fF hn):(0:Ml)<R.card.choose 2).ne').mpr;have w:=bZ (Nat.cast (R:=Ml)) (hZ (n:=R.card) hk);push_cast at w;unfold cx d
 linear_combination -(2:Ml)^(-(k.choose 2:Ml))*w
set_option maxHeartbeats 900000 in
lemma wQ (he:e∈aI R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=L₀) (w:2*(k:Ml)^2*L₀<=(R.card:Ml)*δ)
 (g:Gd H L₀)(s:Y⊆n8 R e k)(h:∀ U∈Y,¬aI U∩aA H⊆{e}):
 (Y.card:Ml)<=(n8 R e k).card*δ:=by
 let B:=nbr H
 have ec:= (O8 he).2
 have v:Y⊆(n8 R e (k-1)).biUnion λ V=>
     V.biUnion λ u=>(B u).image λ z=>insert z V:=by
   intro U i;obtain⟨m,q⟩:=O6 (s i);obtain⟨j,r⟩:=O8 m;have step:∃ z∈U,z∉e∧∃ u∈U.erase z,z∈B u:=by
     have w:=h U i
     obtain⟨p,h,j⟩:=not_subset.mp w;obtain⟨q,m⟩:=Q2 h;obtain⟨l,o⟩:=O8 q;have a:¬p⊆e:=λ s=>j (eg.mpr (aL s (by rw[o,ec])))
     obtain⟨v,vp,ve⟩:=not_subset.mp a;obtain⟨u,hu⟩:=P8 (show 0<(p.erase v).card by rw[eB vp,o];decide)
     obtain⟨ne,up⟩:=T0 hu;exact⟨v,l vp,ve,u,T5 ⟨ne,l up⟩,b7.mpr ⟨p,m,up,vp⟩⟩
   obtain⟨z,t,a,u,y,f⟩:=step;exact Q9 ⟨U.erase z,O7 ⟨O9
      ⟨(fV _ _).trans j,by rw[eB t,r]⟩,
       λ w o=>T5 ⟨by grind,q o⟩⟩,Q9
      ⟨u,y,Q1 ⟨_,f,kv t⟩⟩⟩
 have j:=reinsert (j:=2) (t:=k-1) g l (by omega) (by omega) hr w N9
   (Y:=n8 R e (k-1)) (by rw[ug he (by omega),XQ])
   (λ _ i=>((O8 (O6 i).1).2.le.trans (by omega))) v
 rw[show k-1+1=k by omega,N2,<-ug he (by omega)] at j;exact j
lemma wY {y:Ml}(he:e∈aY H R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Ml)^2*x<=(R.card:Ml)*y) (g:Gd H x)
 (s:Y⊆n8 R e k) (h:∀ U∈Y,(aI U∩aA H).Nonempty):
 (Y.card:Ml)*cx k<=ray R.card k*y:=by
 obtain⟨a,b⟩:=P0 he;rw[<-pW a (by omega),ik]
 refine aW (wQ a hk hr l w g s ?_) (cE _).le
 intro U i z;obtain⟨p,hp⟩:=h U i;exact b ((eg.mp (z hp)) ▸ (Q2 hp).2)
end
lemma partEdges(d:ev P):(P:Set (aG n)).PairwiseDisjoint aI:=by
  intro U i V j ne;apply Zd;intro e a f;obtain⟨l,o⟩:=jc a;obtain⟨z,h⟩:=Ze (show 0 < #e by omega)
  exact Zc (d i j ne) (l h) ((jc f).1 h)
lemma p9 (a:P∈dF R K c r):((aA P).card:Ml)=dD c r:=by
 have g:=partEdges (P:=P) (by simp only[dF,kJ,ac] at a;exact a.1.2.1)
 rw[aA,iC g,fu,<-u6 a];simp[aI,OMA.S_erdos_1156.d]
lemma countHit (dp:ev P)(H:Mo n):
 ∑F∈P,#(aI F∩aA H)=#(aA P∩aA H):=by
 have g:=partEdges dp
 have t:aA P∩aA H=P.biUnion (λ U=>aI U∩aA H):=by
   ext;simp only[aR,aA,bN];grind
 have c:(P:Set (aG n)).PairwiseDisjoint (λ U=>aI U∩aA H):=
   λ _ i _ j ne=>(g i j ne).mono aN aN
 rw[t,iC c]
lemma G5(hp:P∈dF R K (b-1) r)(m:nN H P)(q:0<=x)
 (w:∀e∈aY H univ,jQ b H e<=x):
 exp (-(dD (b-1) r)*x)*nR H 1 P<=iF b H P:=by
 let B:=aA P∩aA H;have f:=p9 hp
 have a:nR H 1 P<=(2:Ml)^#B:=by
  have dp:ev P:=by simp only[dF,kJ,ac] at hp;exact hp.1.2.1
  unfold B;rw[<-countHit dp,<-lU];refine Wj (λ _ _=>tE _ _ zo) λ U i=>?_;have h:=m U i;unfold pay hit
  generalize #(aI U∩aA H)=k at *
  interval_cases k<;>norm_num
 refine lt (bj a (iB _).le) ?_;rw[<-f,jP,<-mH,exp_nat_mul,iF,aZ m];have y:(2:Ml)^#B=∏e∈aA P,if e∈aA H then (2:Ml) else 1:=by
  rw[<-prod_filter,kB,eH]
 rw[y,<-kB,<-prod_mul_distrib];apply Wj (λ e _=>by split<;>positivity)
 intro e i;split
 ·exact dQ (by norm_num) (ZL (by linarith))
 next h=>
  rw[XQ,He4,neg_le_neg_iff];exact w e (ka ⟨cR _ i,h⟩)
lemma zQ(l:Light H R (b-1) D δ)(k:K<=#R)
 (p:ProfileOK n #R K (b-1) r)(q:0<=x)
 (w:∀e∈aY H univ,jQ b H e<=x)
 (u:dD (b-1) r*x+1<=p6 H R (b-1) K r δ+bE n (15/100)):
 exp (-bE n (15/100))<=lY b H K r R:=by
 let C:=dF R K (b-1) r;let f:=dD (b-1) r;have cp:(0:Ml) < #C:=(L40_s2 p.1.1 p.1.2.1).1.symm ▸ mult_pos _ _ _;apply(dC cp).mpr;have a:=(qY (tH l K r) Hd1).trans
  (zP l k r)
 apply lt (b:=exp (-f*x)*(((#C:Ml)*exp (p6 H R (b-1) K r δ))/2))
 ·rw[<-hJ,dC Hd0,cY _ (#C:Ml),
   dZ _ (#C:Ml),aT,<-lB]
  apply bj _ cp.le;refine(bj (show(2:Ml)<=exp 1 by linarith[fg 1]) (iB _).le).trans ?_
  rw[<-lB,He4];unfold f;linarith only[u]
 apply(bj a (iB _).le).trans;rw[XV];exact(aE λ _ i=>G5 (jb i).1 (jb i).2 q w).trans
  (ao (aJ _ _) λ U _ h=>by
   unfold iF;split;exact Wk λ _ _=>by split<;>positivity
   exact lf)
lemma zR(a:bitTilt b H)
 (h:-bE n (109/100)<=∑e∈aI R,ny b H e):
 d #R*bS n b-hit H R<=
 bE n (109/100)+bE n (105/100)+hit H R*bS n b:=by
 let A:=aI R;let B:=A∩aA H;let F:=aY H R;have s:F⊆aY H univ:=
  λ e i=>ka ⟨kc ⟨bT _,
  (jc (ja i).1).2⟩,(ja i).2⟩
 have z (e:aG n):ny b H e<=1:=by
  unfold ny;have m:mass (dE b H) (λ G=>jU G e)<=1:=
   div_le_one_of_le₀ (Zh (jG ..)) (YN _)
  linarith
 have g:=aE (s:=B) λ e _=>z e;rw[qS,aD,XQ] at g;have t:=((aE (s:=F) λ e _=>le_abs_self (ny b H e+bS n b)).trans
  (ao s λ _ _ _=>fI _)).trans a.1
 rw[aH,qS,aD] at t;have u:(∑e∈F,ny b H e)+(∑e∈B,ny b H e)=∑e∈aI R,ny b H e:=by
  have v:M8 F B:=Zd λ _ a b=>(ja a).2 (jd b).2;rw[<-kX v,
   show F∪B=aI R by ext;simp[F,B,A,aY];tauto]
 have e:(#F:Ml)+#B=d #R:=by
  unfold F B A aY d;rw[<-dI,bO,aI,aP]
 change _ - (#B:Ml)<=_+#B*_;linarith only[h,g,t,u,bZ (·*bS n b) e]
lemma d6{m:Mm}(h:(m:Ml)<=x):d m<=x^2:=
 (show d m<=(m:Ml)^2 by unfold d;exact_mod_cast fd m 2).trans (kI (YN _) h 2)
lemma a8{a:Ml}(p:1000<=a){i j:Mm}(h:i<j):1000*a^i<=a^j:=by
 exact(aW p (by positivity)).trans (by rw[<-pow_succ'];exact fT (by linarith) h)
set_option maxHeartbeats 1500000 in
lemma i6(h:bs n b x)(g:RegularB b (x-1) H)
 (hM:85*n<=100*#R):
 let A:=aV n;let δ:=A^540/(n:Ml)
 Light H R (b-1) (A^514) δ∧bS n b<=δ∧
 2*(b:Ml)^2*A^514<=(n:Ml)*δ∧hit H R<=A^1514∧(n:Ml)^2<=10*d #R:=by
 intro A δ;have p:=h.small.2.2.2;change 1000<=A at p;have a:1<=A:=by linarith
 have b':=h.small.2.1;have c':((b-1:Mm):Ml)<=A:=(Zh (cJ _ _)).trans b';have nn:=(bw h).1;have np:0<(n:Ml):=by linarith
 have m:(#R:Ml)<=n:=by exact_mod_cast (show #R<=n by simpa using gA R)
 have l:85*(n:Ml)<=100*#R:=by exact_mod_cast hM
 have d':(n:Ml)^2<=10*d #R:=by
  rw[d,cG];nlinarith
 have dp:0<d #R:=by nlinarith
 have z:(n:Ml)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 have pp:0<δ:=by unfold δ;positivity
 have dz:(n:Ml)*δ=A^540:=gZ _ np.ne';have grow (y:Ml) (i:Mm) (u:y<=(i:Ml)/1000):bE n y<=A^i:=by
  unfold A;rw[cW];exact jv (by linarith) u
 have xx:=h.hi;have hb:3<=b:=by
  have y:(3:Ml)<=b:=by linarith[(dN h.big).1,h.bL.1]
  exact_mod_cast y
 have k:=(bw h).2.2.1;have i:1000*b<=n:=by exact_mod_cast k
 have bR:2*((b-1)+1)<=#R:=by omega
 have mu:nu n b<=A^1510:=h.mean.le.trans (grow _ 1510 (by push_cast;linarith))
 have ht:bS n b<=δ:=by
  apply(bW (show 0<d n by rw[d,cG];nlinarith)).mpr
  apply lt (bk mu (d6 b') (YN _) (by positivity))
  have w:=bj (show(n:Ml)^2<=10*d n by rw[d,cG];nlinarith) pp.le
  have t:δ*(n:Ml)^2=A^1540:=by rw[sq,<-aT,cY δ,dz,z,<-cr]
  linarith only[w,t,a8 p (by decide:1512<1540),show 0<=A^1512 by positivity]
 let F (v:Fin n):=(aA H).filter λ U=>v∈U
 have e (v:Fin n):(#(F v):Ml)<=A^511:=by
   have fe:(#(F v):Ml)=num (aA H) (λ e=>v∈e):=by
    unfold num;apply bZ (Nat.cast:Mm->Ml);apply bZ mP;ext;simp[F]
   rw[fe];exact(g.2.1 v).trans (grow _ 511 (by push_cast;cases jC 0 (x-1) with
    | inl h=>rw[max_eq_right h];linarith
    | inr h=>rw[XB h];norm_num))
 have gh:Gd H (A^514):=by
  intro v
  have q:#(nbr H v)<=#(F v)*2:=by
   refine ek.trans ?_;exact lt (aE λ U hU=>(jc
    (cR H (jb hU).1)).2.le) (by simp[F])
  have q':(#(nbr H v):Ml)<=(#(F v):Ml)*2:=by exact_mod_cast q
  linarith only[q',e v,a8 p (by decide:511<514),YN (α:=Ml) #(F v)]
 have eh:hit H R<=A^1514:=by
  have s:aA H⊆univ.biUnion F:=by
   intro U u;obtain⟨v,i⟩:=Ze (show 0<#U by rw[(jc (cR _ u)).2];decide)
   exact Zb ⟨v,hR _,kb ⟨u,i⟩⟩
  have l:=(Zh ((aC s).trans ek):(#(aA H):Ml)<=_)
  rw[fu] at l;refine lt (Zh (aC cO)) (l.trans ((aE (λ v _=>e v)).trans ?_))
  rw[qS,aD,bB,z,<-cr];exact fT a (by decide)
 have u:2*(b:Ml)^2*A^514<=(n:Ml)*δ:=by
  rw[dz];apply lt (aW (bj (kI (YN _) b' 2) Hd1) (by positivity))
  linarith only[a8 p (by decide:516<540),show 0<=A^516 by positivity]
 have o:1+((b-1:Mm):Ml)^2<=2*A^2:=by linarith[kI (YN _) c' 2,po a (n:=2)]
 refine⟨⟨bR,gh,by positivity,pp.le,?_,?_,?_,?_,?_⟩,ht,u,eh,d'⟩
 ·apply gs _ np
  rw[dZ,dz,z];linarith only[a8 p (by decide:541<1000),aW c' (show 0<=A^540 by positivity),show 0<=A^541 by positivity]
 ·refine lt (b:=A^514*(2*(2*A^2)^2*A)) (by gcongr) ?_
  linarith only[aW l pp.le,dz,a8 p (by decide:519<540),show 0<=A^519 by positivity]
 ·refine lt (b:=2*A^2*A^514) (by gcongr) ?_
  linarith only[aW l pp.le,dz,a8 p (by decide:516<540),show 0<=A^516 by positivity]
 ·rw[<-hJ,bW dp]
  refine lt (bk (d6 c') eh (oY ..) (by positivity)) ?_
  have t:δ*(n:Ml)^2=A^1540:=by rw[sq,<-aT,cY δ,dz,z,<-cr]
  linarith only[bj d' pp.le,t,a8 p (by decide:1516<1540),show 0<=A^1516 by positivity]
 refine lt (b:=(n:Ml)*(2*(2*A^2)*δ^3)) (by gcongr) ?_
 apply gs _ (jE np 2);have t:(n:Ml)^3*δ^3=A^1620:=by rw[<-mX,dz,<-lC]
 rw[z] at t ⊢;linarith only[bj t.le (bH A),a8 p (by decide:1622<2000),show 0<=A^1622 by positivity]
def j5 (b:Mm)(H:Mo n)(t:aG n->Ml)(G:eN n) :=
 ∑ e∈aY H univ,((if jU G e then t e else 0)-t e*(1+ny b H e)/2)
end
def neededThin:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀ j r,mI b k H j r->rC b k H j r)
lemma rJ {q:Ml}(h:0<=q):q-q^2/2<=1-exp (-q)∧1-exp (-q)<=q:=by
 exact⟨by linarith only[Sc.en h],by linarith only[fg (-q)]⟩
lemma cubic{Q:Ml}(u:0<=Q)(w:Q<=1):|Q-(1-exp (-Q))-Q^2/2|≤Q^3:=by
 have e:=Real.exp_bound (x:= -Q) (n:=3) (by rwa[abs_neg,cK u]) (by decide)
 rw[abs_neg,cK u] at e;norm_num[sum_range_succ,kR] at e
 rw[N3] at e ⊢;constructor <;> linarith only[e.1,e.2,show 0<=Q^3 by positivity]
namespace ThinCalc
section
variable {n b:Mm}{F A X T S H P:Lf n}{i j:aG n}{w:aG n->Ml}
def l6 (A:Mo n)(G:eN n):Ml:=if A⊆off G then 1 else 0
def f4 (F:Mo n)(i:aG n):=aI i\F
def p (F:Mo n)(i:aG n):=cI (f4 F i)
def fac (w:aG n->Ml)(F:Mo n)(G:eN n)(i:aG n):=
 1-w i*l6 (f4 F i) G
def wtG (w:aG n->Ml)(F S:Mo n)(G:eN n):=∏ i∈S,fac w F G i
def Z (w:aG n->Ml)(F S:Mo n):=∑ G,wtG w F S G
lemma joint(A B:Lf n)(G:eN n):l6 (A∪B) G=l6 A G*l6 B G:=by
 simp only[l6,union_subset_iff];split_ifs<;>simp_all
lemma G6(a:A⊆aI univ):(∑G,l6 A G)=cI A*iE (eN n):=by
 have e:aA A=A:=by
  ext i;simp only[aA,bN];constructor
  ·rintro⟨j,h,u⟩
   obtain⟨s,t⟩:=jc u;rwa[aL s (by rw[t,(jc (a h)).2])]
  exact λ h=>⟨i,h,kc ⟨Subset.rfl,(jc (a h)).2⟩⟩
 have t:(∑G,l6 A G)=num univ (λ G:eN n=>gB G A):=by
  rw[L7];refine aX rfl λ G _=>?_;by_cases h:A⊆absent G univ<;>simp[gO,e,l6,off,h]
 rw[t,num,cY];exact(forcedCard A).trans (by rw[e])
lemma tI(F:Lf n)(i:aG n):f4 F i⊆aI univ:=
 ss.trans (pm (bT _))
lemma xS(w:aG n->Ml)(F S:Lf n)(a:A⊆aI univ):
 (∑G,l6 A G*wtG w F S G)=cI A*Z w (F∪A) S:=by
 induction S using dH generalizing A F with
 | empty=>simpa[Z,wtG] using G6 a
 | @insert i S h ih=>
  have d:A∪f4 F i⊆aI univ:=mN a (tI F i);have e:cI (A∪f4 F i)=cI A*cI (f4 (F∪A) i):=by
   have k:A∪f4 F i=A∪f4 (F∪A) i:=by ext;simp[f4];tauto
   have l:M8 A (f4 (F∪A) i):=by
    apply Zd;exact λ _ m t=>(ja t).2 (cF _ m)
   rw[k,cI,cI,cI,Lw,Lw,Lw,cQ l,cr];ring
  have t:F∪(A∪f4 F i)=F∪A∪f4 (F∪A) i:=by ext;simp[f4];tauto
  have r:=ih F d;rw[e,t] at r;have u:=ih (F∪A) (tI (F∪A) i);simp only[joint,aT] at r;have step (L:Lf n) G:wtG w L (insert i S) G=wtG w L S G-
   w i*(l6 (f4 L i) G*wtG w L S G):=by
   rw[wtG,Wi h,fac,wtG];ring
  conv_rhs=>rw[Z]
  simp only[step,mB,dZ (l6 A _) (w i),bC,
   <-XV]
  rw[ih F a,r,u];unfold Z;ring
def ok (w:aG n->Ml)(A:Mo n):=∀ i∈A,0<=w i∧w i<=1
lemma zT(G:eN n)(i:aG n)(a:F⊆A):
 l6 (f4 F i) G<=l6 (f4 A i) G:=by
 unfold l6;split_ifs with h k k
 ·exact lf
 ·exact(k ((dk Subset.rfl a).trans h)).elim
 all_goals norm_num
lemma JA(A:Lf n)(G:eN n):0<=l6 A G:=by unfold l6;split<;>norm_num
lemma f0(F:Lf n)(G:eN n)(h:0<=w i∧w i<=1):0<=fac w F G i:=by
 unfold fac l6;split<;>simp[h.2]
lemma w0(h:ok w S)(F:Lf n)(G:eN n):0<=wtG w F S G:=
 Wk λ i hi=>f0 _ _ (h i hi)
lemma mZ(h:ok w S)(a:F⊆A):Z w A S<=Z w F S:=
 aE λ G _=>Wj (λ i hi=>f0 _ _ (h i hi))
  λ i hi=>iG (bj (zT G i a) (h i hi).1) _
lemma z0(h:ok w S)(F:Lf n):0<=Z w F S:=WU λ G _=>w0 h F G
lemma pd(F X:Lf n)(i:aG n):p F i<=p (F∪X) i:=by
 apply bV (by unfold Lw;positivity)
 exact fT (by norm_num) (aC (dk Subset.rfl fK))
lemma p0(F:Lf n)(i:aG n):0<=p F i:=by unfold p cI Lw;positivity
lemma KH(w:aG n->Ml)(F S X:Lf n)(i:aG n):
 (∑G,l6 (f4 F i) G*wtG w (F∪X) S G)=p F i*Z w (F∪X∪aI i) S:=by
 rw[xS _ _ _ (tI F i),show F∪X∪f4 F i=F∪X∪aI i by ext;simp[f4];tauto]
 rfl
lemma row(w:aG n->Ml)(F S:Lf n)(i:aG n):
 (∑G,l6 (f4 F i) G*wtG w F S G)=p F i*Z w (F∪aI i) S:=by
 simpa using KH w F S ∅ i
lemma zU(F:Lf n)(hi:i∉S)(w:aG n->Ml):
 Z w F (insert i S)=Z w F S-w i*p F i*Z w (F∪aI i) S:=by
 rw[aT,<-row,XV,Z,Z,<-bC];apply aX rfl;intro G _;rw[wtG,Wi hi,fac,wtG];ring
lemma wg{α:Type}[DecidableEq α](T:Mn α)(f g:α->Ml)
 (h:∀i∈T,0<=g i∧g i<=f i):
 (∑i∈T,(f i-g i)*∏j∈T.erase i,g j)<=(∏i∈T,f i)-(∏i∈T,g i)∧
 (∏i∈T,f i)-(∏i∈T,g i)<=∑i∈T,(f i-g i)*∏j∈T.erase i,f j:=by
 induction T using dH with
 | empty=>simp
 | @insert i T hi ih=>
  have r:=h i (iZ ..);obtain⟨a,c⟩:=ih λ j t=>h j (kM t);have e (v:α->Ml):(∑j∈insert i T,(f j-g j)*∏k∈(insert i T).erase j,v k)=
   (f i-g i)*(∏k∈T,v k)+v i*∑j∈T,(f j-g j)*∏k∈T.erase j,v k:=by
   rw[WR hi,erase_insert hi,XV];congr 1;refine aX rfl λ j t=>?_;rw[erase_insert_of_ne (show i≠j by rintro rfl;contradiction),
    Wi (λ l=>hi (XE l))]
   ring
  rw[e,e,Wi hi,Wi hi];have d:=Wj (s:=T) (f:=g) (g:=f)
   (λ j t=>(h j (kM t)).1) (λ j t=>(h j (kM t)).2)
  constructor<;>linarith only[bj a r.1,bj c (r.1.trans r.2),
   ak (ZH r.2) (ZH d)]
def diff (w:aG n->Ml)(F X:Mo n)(i:aG n)(G:eN n):=
 w i*(l6 (f4 (F∪X) i) G-l6 (f4 F i) G)
lemma bracket(h:ok w S)(F X:Lf n):
 (∑i∈S,∑G,diff w F X i G*wtG w (F∪X) (S.erase i) G)<=Z w F S-Z w (F∪X) S∧
 Z w F S-Z w (F∪X) S<=∑i∈S,∑G,diff w F X i G*wtG w F S G:=by
 rw[fE,fE (s:=S),Z,Z,<-bC];have a (G:eN n):=wg S (fac w F G) (fac w (F∪X) G)
  λ i hi=>⟨f0 _ _ (h i hi),iG
   (bj (zT G i fK) (h i hi).1) _⟩
 have d G i:fac w F G i-fac w (F∪X) G i=diff w F X i G:=by unfold fac diff;ring
 simp only[d] at a;refine⟨aE λ G _=>(a G).1,aE λ G _=>(a G).2.trans_eq ?_⟩;refine aX rfl λ i hi=>?_;rw[wtG,<-mul_prod_erase _ _ hi];have m:=zT G i (show F⊆F∪X from fK);unfold fac diff;unfold l6 at *;by_cases h1:f4 F i⊆off G<;>by_cases h2:f4 (F∪X) i⊆off G<;>simp[h1,h2] at m ⊢
 norm_num at m
def charge (w:aG n->Ml)(F X:Mo n)(i:aG n):=
 if f4 (F∪X) i=f4 F i then 0 else w i*p (F∪X) i
def bill (w:aG n->Ml)(F X S:Mo n):=∑ i∈S,charge w F X i
lemma zV(h:ok w A)(s:S⊆A)(F X:Lf n):
 Z w F S-Z w (F∪X) S<=bill w F X A*Z w F S:=by
 have k:ok w S:=λ _ u=>h _ (s u);rw[bill,WS];refine(bracket k F X).2.trans ((aE ?_).trans (ao s ?_))
 ·intro i m
  unfold charge diff;split
  next e=>simp[e]
  have r:=(h i (s m)).1;simp only[aT,<-XV,nI,bC];apply bj _ r;refine(eD _ (WU λ G _=>ak (JA _ _) (w0 k _ _))).trans ?_;rw[xS _ _ _ (tI (F∪X) i)];exact bj (mZ k fK) (p0 _ _)
 intro i m _;apply ak _ (z0 k F);unfold charge;split
 ·exact lf
 exact ak (h i m).1 (p0 _ _)
def bot (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 w j*(p (F∪aI i) j-p F j)*
 max 0 (1-bill w F (aI i∪aI j) ((A.erase i).erase j))
def top (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 if f4 (F∪aI i) j=f4 F j then 0 else
 w j*(p (F∪aI i) j-p F j+p F j*bill w F (aI j) A)
lemma mS(h:ok w A)(s:S⊆A)(F:Lf n):Z w F A<=Z w F S:=by
 apply aE;intro G _;unfold wtG;rw[<-prod_sdiff s];apply dQ (Wk λ i t=>f0 F _ (h i (s t)));apply prod_le_one
 ·exact λ i t=>f0 F _ (h i (ss t))
 exact λ i t=>eD _ (ak (h i (ss t)).1 (JA _ _))
lemma bump(h:ok w A)(s:S⊆A)(F:Lf n)(hi:i∉S):
 (∑j∈S,bot w F A i j)*Z w F S<=Z w F S-Z w (F∪aI i) S∧
 Z w F S-Z w (F∪aI i) S<=(∑j∈S,top w F A i j)*Z w F S:=by
 have k:ok w S:=λ _ u=>h _ (s u);obtain⟨l,u⟩:=bracket k F (aI i);rw[WS,WS];constructor
 ·refine lt ?_ l
  apply aE;intro j m;have r:ok w (S.erase j):=λ _ t=>k _ (XE t);have a:ok w ((A.erase i).erase j):=λ _ t=>h _ (XE (XE t));have b:S.erase j⊆(A.erase i).erase j:=by
   intro x t;obtain⟨ne,y⟩:=jg t;exact kg ⟨ne,kg ⟨by rintro rfl;contradiction,s y⟩⟩
  have v:=zV a b F (aI i∪aI j);rw[<-union_assoc] at v;simp only[bot,diff,aT,<-XV,nI,bC];rw[row,KH];apply bj _ (k j m).1;have d:=ZH (pd F (aI i) j);have q:=mS k (fV j S) F;rcases jC 0 (1-bill w F (aI i∪aI j) ((A.erase i).erase j)) with y|y
  ·rw[max_eq_right y]
   nlinarith only[bj ((bj q y).trans (by linarith only[v]:
    (1-bill w F (aI i∪aI j) ((A.erase i).erase j))*Z w F (S.erase j)<=
    Z w (F∪aI i∪aI j) (S.erase j))) d]
  rw[XB y];nlinarith only[ak d (z0 r (F∪aI i∪aI j))]
 refine u.trans (aE ?_);intro j m;unfold top diff;split
 next e=>simp[e]
 simp only[aT,<-XV,nI,bC,row];apply bj _ (k j m).1;rw[xS _ _ _ (tI (F∪aI i) j)];have v:=zV h s F (aI j);have y:=bj (mZ k (show F⊆F∪f4 (F∪aI i) j from fK))
  (p0 (F∪aI i) j)
 change p (F∪aI i) j*_ - _<=_;linarith only[y,bj v (p0 F j)]
def w9 (w:aG n->Ml)(F A:Mo n):=ok w A∧∀ i∈A,w i*p F i<1
lemma xa(h:w9 w F A)(s:S⊆A):0<Z w F S:=by
 induction S using dH with
 | empty=>simp[Z,wtG];exact Fintype.card_pos
 | @insert i S hi ih=>
  have a:=(ZQ s);have k:ok w S:=λ _ t=>h.1 _ (a.2 t);rw[zU F hi];exact ZJ ((bj (mZ k fK) (ak (h.1 i a.1).1
   (p0 F i))).trans_lt (mul_lt_of_lt_one_left (ih a.2) (h.2 i a.1)))
lemma pO{x y:Ml}(a:0<x)(b:0<y):x*(log y-log x)<=y-x:=by
 have v:=cX (kL b a);rw[ko b.ne' a.ne'] at v;have t:=aW v a.le;rw[nI (y/x),bI _ a.ne'] at t;linarith
lemma logLower{x:Ml}(k:x<=1/2):-(x+2*x^2)<=log (1-x):=by
 have g:0<1-x:=by linarith
 apply gs _ g;have r:=pO g Vh;rw[mY] at r;linarith only[r,bj k (bH x)]
lemma pHalf(h:¬aI i⊆F):p F i<=1/2:=by
 apply bV (by norm_num)
 simpa[Lw] using (fT Hd2 (show 1<=#(f4 F i) from Zf (sdiff_nonempty.mpr h)))
def lo (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 w i*p F i*bot w F A i j
def hi (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 w i*p F i*top w F A i j/(1-w i*p F i)
def cost (w:aG n->Ml)(F:Mo n)(i:aG n):=log (1-w i*p F i)
lemma G7(h:w9 w F A)(s:S⊆A)(a:i∈A)(u:i∉S):
 let x:=log (Z w F (insert i S))-log (Z w F S)-cost w F i
 (∑j∈S,lo w F A i j)<=x∧x<=∑j∈S,hi w F A i j:=by
 intro x;have z:=xa h s;have y:=xa h (iH a s);have m:=ak (h.1 i a).1 (p0 F i);have d:=ZJ (h.2 i a);have v:=lQ d z;have l:=pO y v;have r:=pO v y;have k:ok w S:=λ _ t=>h.1 _ (s t);have e:=(zU F u w);have q:(1-w i*p F i)*Z w F S<=Z w F (insert i S):=by
  rw[e,nI,Wc];exact iG (bj (mZ k fK) m) _
 have o:=gL v q;rw[fj d.ne' z.ne'] at l r o;have j:=mS (show ok w (insert i S) from λ _ t=>h.1 _ (iH a s t))
  (fC i S) F
 obtain⟨p1,p2⟩:=bump h.1 s F u;unfold lo hi;simp only[<-lS,<-XV];unfold x cost;constructor
 ·apply eG _ z
  linarith only[e,l,bj p1 m,aW j (ZH o)]
 apply(dC d).mpr;apply eG _ z;linarith only[e,r,bj p2 m]
def nS (f:aG n->aG n->Ml)(S:Mo n):=
 (∑ i∈S,∑ j∈S,if i=j then 0 else f i j)/2
lemma xT(f:aG n->aG n->Ml)(h:∀i j,f i j=f j i)(u:i∉S):
 nS f (insert i S)=nS f S+∑j∈S,f i j:=by
 have a (j) (t:j∈S):i≠j:=by rintro rfl;contradiction
 have l:(∑j∈S,if i=j then 0 else f i j)=∑j∈S,f i j:=
  aX rfl λ j t=>bA (a j t)
 have r:(∑j∈S,if j=i then 0 else f j i)=∑j∈S,f i j:=
  aX rfl λ j t=>by rw[bA (a j t).symm,h]
 unfold nS;simp only[WR u,if_true,aH,l,r];ring
def tJ (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 min (lo w F A i j) (lo w F A j i)
def up (w:aG n->Ml)(F A:Mo n)(i j:aG n):=
 max (hi w F A i j) (hi w F A j i)
lemma sandwich(h:w9 w F A)(s:S⊆A):
 let y:=log (Z w F S)-log (iE (eN n))-∑i∈S,cost w F i
 nS (tJ w F A) S<=y∧y<=nS (up w F A) S:=by
 induction S using dH with
 | empty=>simp[Z,wtG,nS]
 | @insert i S u ih=>
  obtain⟨a,b⟩:=ZQ s;obtain⟨l,r⟩:=ih b;obtain⟨c,d⟩:=G7 h b a u;have e:(∑j∈S,tJ w F A i j)<=∑j∈S,lo w F A i j:=
   aE λ _ _=>gC _ _
  have f:(∑j∈S,hi w F A i j)<=∑j∈S,up w F A i j:=
   aE λ _ _=>fO _ _
  dsimp only;rw[xT (tJ w F A) (λ x y=>min_comm _ _) u,xT (up w F A) (λ x y=>max_comm _ _) u,WR u];constructor<;>linarith only[l,r,c,d,e,f]
def low (w:aG n->Ml)(F A S:Mo n):=
 (∑ i∈A,cost w F i)+nS (tJ w F S) S
def high (w:aG n->Ml)(F S:Mo n):=
 (∑ i∈S,cost w F i)+nS (up w F S) S
lemma zW(h:w9 w F A)(s:S⊆A):
 let y:=log (Z w F A)-log (iE (eN n))
 low w F A S<=y∧y<=high w F S:=by
 have m:w9 w F S:=⟨λ _ t=>h.1 _ (s t),λ _ t=>h.2 _ (s t)⟩;obtain⟨l,u⟩:=sandwich m Subset.rfl;have d:log (Z w F S)-(∑i∈S,cost w F i)<=log (Z w F A)-∑i∈A,cost w F i:=by
  suffices ∀T:Lf n,T⊆A->M8 T S->log (Z w F S)-(∑i∈S,cost w F i)<=
   log (Z w F (T∪S))-∑i∈T∪S,cost w F i by
   simpa[jL s] using this (A\S) ss sdiff_disjoint
  intro T
  induction T using dH with
  | empty=>simp
  | @insert i T t ih=>
   intro r e;obtain⟨a,b⟩:=ZQ r;obtain⟨k,o⟩:=disjoint_insert_left.mp e;have ne:i∉T∪S:=by simp[t,k]
   have y:=mN b s;have q:=gL (lQ (ZJ (h.2 i a)) (xa h y))
    (show(1-w i*p F i)*Z w F (T∪S)<=Z w F (insert i (T∪S)) by
     rw[zU F ne,nI,Wc];exact iG (bj (mZ (λ _ m=>h.1 _ (y m)) fK)
      (ak (h.1 i a).1 (p0 F i))) _)
   rw[fj (ZJ (h.2 i a)).ne' (xa h y).ne'] at q;rw[insert_union,WR ne];change cost w F i+_<=_ at q;linarith only[ih b o,q]
 dsimp only[low,high];constructor<;>linarith only[l,u,d,gL (xa h Subset.rfl) (mS h.1 s F)]
def B (b:Mm)(H:Mo n):=(cC H).powersetCard (b-1)
def all (b:Mm)(H:Mo n):=gY b H∪aI univ∪B b H
def mark (b:Mm)(h q t:Ml)(i:aG n):Ml:=
 if i.card=b then 1 else if i.card=2 then 1-exp (t*h) else 1-exp (-(t*q))
lemma wh{h' q t:Ml}(a:h'<=(0:Ml))(d:0<=q)(e:0<=t)(v:d5 b H P)(hb:4<=b):
 w9 (mark (n:=n) b h' q t) (aA (H∪P)) (all b H):=by
 have w (i:aG n):0<=mark b h' q t i∧mark b h' q t i<=1:=by
  unfold mark;have g:=ZL (XP e a);have r:=ZL (ZF (ak e d));split_ifs<;>constructor<;>linarith[iB (t*h'),iB (-(t*q))]
 refine⟨λ i _=>w i,?_⟩;intro i m;have r:1<=Lw (f4 (aA (H∪P)) i).card:=po (by norm_num)
 by_cases k:#i=b
 ·have y:i∈gY b H:=by
   rcases je m with j|j
   ·rcases je j with l|l
    ·exact l
    have:=(jc l).2;omega
   have:=(jc j).2;omega
  rw[mark,aZ k,Wc];exact (pHalf (v i y)).trans_lt (by norm_num)
 apply lt_of_le_of_lt (eT (w i).1 (show p (aA (H∪P)) i<=1 from
  (bV (by norm_num) r).trans (by norm_num)))
 rw[mark,bA k];split<;>exact sub_lt_self _ (iB _)
lemma raw(G:eN n)(i:aG n):
 l6 (f4 ∅ i) G=if jU G i then 1 else 0:=by
 have e:jU G i↔aI i⊆off G:=by
  simpa[gB,aA,off] using gO G {i}
 by_cases h:jU G i<;>simp[l6,f4,<-e,h]
lemma JB(w:aG n->Ml)(S:Lf n)(G:eN n)(x:Ml)
 (h:∀i∈S,w i=1-exp x):wtG w ∅ S G=exp (x*num S (jU G)):=by
 rw[L7,XV,my,wtG];refine prod_congr rfl λ i m=>?_;rw[fac,h i m,raw];split<;>simp
lemma G8(hf:(dE b H).Nonempty)(G:eN n)(a:gB G H):
 (∀i∈gY b H,¬jU G i)↔dW b G=H:=by
 obtain⟨D,y⟩:=hf;have e:dW b D=H:=(jb y).2;constructor
 ·intro t
  apply Yi
  ·intro i h
   by_contra k;exact t i (ka ⟨famSub _ _ h,k⟩) (jb h).2.2
  intro i m;exact kb ⟨hR _,(jb (e.symm ▸ m:i∈dW b D)).2.1,a i m⟩
 intro z i m l;obtain⟨k,r⟩:=ja m;apply r;rw[<-z];exact kb ⟨hR _,(jc k).2,l⟩
lemma G9(hf:(dE b H).Nonempty)(hb:4<=b)(h q t:Ml)
 (G:eN n)(a:gB G H):
 wtG (mark b h q t) ∅ (all b H) G=
 if dW b G=H then exp (t*tD (aI univ) (B b H) h q 0 G) else 0:=by
 let w:aG n->Ml:=mark b h q t;have d i (m:i∈gY b H):#i=b:=(jc (ja m).1).2;have y i (m:i∈aI (univ:aG n)):#i=2:=(jc m).2;have r i (m:i∈B b H):#i=b-1:=(jc m).2;have l:M8 (gY b H) (aI univ):=by
  exact Zd λ i m k=>by have:=d i m;have:=y i k;omega
 have v:M8 (gY b H∪aI univ) (B b H):=by
  apply Zd;intro i m k;have:=r i k;rcases je m with z|z
  ·have:=d i z;omega
  have:=y i z;omega
 have e:wtG w ∅ (gY b H) G=if dW b G=H then 1 else 0:=by
  simp only[<-G8 hf G a,wtG];split
  next k=>exact prod_eq_one λ i m=>by simp[fac,raw,k i m]
  next k=>
   push Not at k
   obtain⟨i,m,g⟩:=k;exact prod_eq_zero m (by simp[fac,w,mark,raw,g,d i m])
 have j:=JB w (aI univ) G (t*h) λ i m=>by simp[w,mark,y i m,show 2≠b by omega]
 have k:=JB w (B b H) G (-(t*q)) λ i m=>by
  simp[w,mark,r i m,show b-1≠b by omega,show b-1≠2 by omega]
 unfold wtG at e j k;rw[all,wtG,prod_union v,prod_union l,e,j,k];split
 ·rw[Wc,<-lB,tD]
  congr 1;ring
 simp
def vol (b:Mm)(H P:Mo n)(h q t:Ml):=
 Z (mark b h q t) (aA (H∪P)) (all b H)
lemma ratio(hf:(dE b H).Nonempty)(hb:4<=b)(P:Lf n)(h q t:Ml):
 (∑G∈dE b H,gated P (λ G=>exp (t*tD (aI univ) (B b H) h q 0 G)) G)=
 cI (aA (H∪P))*vol b H P h q t:=by
 have f:=xS (mark b h q t) ∅ (all b H) (cR (H∪P));rw[empty_union] at f;rw[vol,<-f,dE,fiber,bv];refine aX rfl λ G _=>?_;by_cases m:gB G H
 ·rw[G9 hf hb _ _ _ _ m]
  have l:aA (H∪P)⊆off G↔gB G P:=by rw[off,<-gO,Wl];simp[m]
  simp only[gated,l6,l];split_ifs<;>ring
 have a:dW b G≠H:=by
  intro e;apply m;rw[<-e];exact λ i j=>(jb j).2.2
 have k:¬aA (H∪P)⊆off G:=by rw[off,<-gO,Wl];simp[m]
 simp[l6,k,a]
def tilt (b:Mm)(H:Mo n)(h q l t:Ml)(G:eN n):=
 t*tD (aI univ) (B b H) h q l G
lemma KI(hf:(dE b H).Nonempty)(hb:4<=b)(P:Lf n)(h q l t:Ml)
 (a:h<=0)(d:0<=q)(e:0<=t)(v:d5 b H P)(s:S⊆all b H)(r:T⊆all b H):
 let A:=all b H;let F:=aA (H∪P);let w:=mark (n:=n) b h q t;let u:=mark (n:=n) b h q 0
 ∃ y z:Ml,log (mg b H P (tilt b H h q l t))=t*l-(#F:Ml)*log 2+(#(aA H):Ml)*log 2+y-z∧
  (low w F A S<=y∧y<=high w F S)∧low u (aA H) A T<=z∧z<=high u (aA H) T:=by
 intro A F w u₀
 have u:=oH hf
 have i:=wh a d e v hb;have j:=wh a d lf u hb
 have z:0<vol b H P h q t:=xa i Subset.rfl
 have y:0<vol b H ∅ h q 0:=xa j Subset.rfl
 rw[Vb] at j;refine⟨_,_,?_,zW i s,zW j r⟩
 have u:tilt b H h q l t=λ G=>t*tD (aI univ) (B b H) h q 0 G+t*l:=by
  funext G;unfold tilt tD;ring
 have a:=ratio hf hb ∅ h q 0;simp only[eL,nL,gated,show ∀G:eN n,gB G ∅ by simp[gB],
  if_true,qS,aD,XQ,Vb] at a
 have b0 (T:Lf n):0<cI T:=by unfold cI Lw;positivity
 have c (T:Lf n):log (cI T)=-((#T:Ml)*log 2):=by
  rw[cI,Lw,eZ,lF,hL]
 rw[u,s8,mg,av,ratio hf hb,a,fj (kL (lQ (b0 _) z) (lQ (b0 _) y)).ne' (iB _).ne',nj,
  ko (lQ (b0 _) z).ne' (lQ (b0 _) y).ne',
  fj (b0 _).ne' z.ne',fj (b0 _).ne' y.ne',c,c]
 simp only[vol,Vb,F,w,u₀,A];ring
lemma g4{x:Ml}(h:bs n b x):4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith[h.bL.1,(dN h.big).1])
lemma g5{x:Ml}(h:bs n b x):0<(n:Ml):=by linarith[(bw h).1]
variable {x:Ml}
lemma p7(h:bs n b x)(u:x<=996/1000):
 cx b<=Ln n b∧Ln n b<=1/2:=by
 have v:0<=Ln n b:=by unfold Ln bE;positivity
 refine⟨?_,by linarith only[tailSmall h u,aW (bw h).2.2.2.2.1 v]⟩
 have d0:(3:Ml)<=b:=by linarith[h.bL.1,(dN h.big).1]
 have r:(b:Ml)<=d b:=by unfold d;rw[cG];nlinarith
 have e:=(dN h.big).2.2.2.2;have m:=(bw h).1;refine lt (b:=bE n (-997/1000)) ?_ (Xo
  (by unfold bE;positivity) (by linarith))
 apply(fD (cE _) (jX (by linarith) _)).mp
 rw[cx,eX (by norm_num),eX (show 0<(n:Ml) by linarith)]
 linarith only[e,h.big,aW (h.bL.1.trans r) Hd8]
lemma H0(r:f4 F j=aI j)(a:#j=b):
 p (F∪aI i) j=eo b #(j∩i):=by
 have k:f4 (F∪aI i) j=f4 F j\aI i:=by ext;simp[f4];tauto
 have e:aI i∩aI j=aI (j∩i):=by
  ext u;simp only[aI,ah,aR,gK];tauto
 have s:=(aC (show aI i∩aI j⊆aI j from cO));rw[p,k,r,cI,Lw,kH,eZ,<-fH,<-kz Hd1,
  gX s,e,neg_sub,Wz,kV,hN Hd0]
 simp[eo,cx,d,aI,a]
lemma tK(h:bs n b x)(u:x<=996/1000)(hf:(dE b H).Nonempty)
 (l q:Ml):
 let S:=gY b H;
 -nu n b-2/10000-4*(∑i∈S,(p (aA H) i-cx b))<=
  low (mark b l q 0) (aA H) (all b H) ∅:=by
 intro S;have b0:=g4 h;let w:aG n->Ml:=mark b l q 0;have e:S⊆all b H:=fK.trans fK;have a:(∑i∈all b H,cost w (aA H) i)=∑i∈S,cost w (aA H) i:=by
  refine(dT e ?_).symm;intro i m k;have y:#i≠b:=by
   rcases je m with t|t
   ·have:=(jc ((je t).resolve_left k)).2;omega
   have:=(jc t).2;omega
  simp[cost,w,mark,y]
 have v:=oH hf
 rw[low,a];simp only[nS,WM,Vg,hO];have z:=cE b;obtain⟨c,t⟩:=p7 h u;have s:S⊆gU n b:=ss;have r:(∑i∈S,-cost w (aA H) i)<=
  ∑i∈S,(cx b*(1+2*Ln n b)+4*(p (aA H) i-cx b)):=by
  refine aE λ i m=>?_;have y:=v i m;rw[Vb] at y;have cl:cx b<=p (aA H) i:=by
   rw[fS (jc (s m)).2];apply bV (by unfold Lw;positivity)
   exact fT (by norm_num) (aC ss)
  have d:=pHalf y
  rw[cost,show w i=1 by rw[show w=mark b l q 0 from rfl,mark,
   aZ (jc (s m)).2],Wc]
  refine lt (b:=p (aA H) i+2*p (aA H) i^2) (by linarith only[logLower d]) ?_
  nlinarith only[bj c z.le,cl,d,aW (show p (aA H) i+cx b<=1 by linarith)
   (ZH cl)]
 rw[jn,aH,qS,aD,<-XV] at r;have k:(#S:Ml)*cx b<=nu n b:=by rw[<-μeq];exact aW (Zh (aC s)) z.le
 linarith only[r,k,aW k (z.le.trans c),tailSmall h u]
end
open OMA.S_erdos_1156.PlantCalc.ThinCalc renaming f4->LA,nS->LB,charge->LD,mark->LF
section
variable {n b k j c M R:Mm}{x:Ml}{r:fB}{H P:Lf n}
lemma nz(n:Mm):0<=(n:Ml):=YN _
lemma kk{n m:Mm}(h:n<=m):(n:Ml)<=m:=Zh h
abbrev Rg:=bs
def sc(n:Mm)(e:Ml):=(n:Ml)^(e/10000)
structure Bd(n:Mm)(y e:Ml):Prop where
 nn:0<=y
 ub:y<=sc n e
 np:1<=(n:Ml)
variable {a a' t t' u:Ml}
lemma Br(p:1<=(n:Ml))(a b:Ml):sc n a*sc n b=sc n (a+b):=by
 unfold sc;rw[<-hN (by linarith:(0:Ml)<n),mG]
lemma sc0(n:Mm):sc n 0=1:=by simp[sc]
lemma scN(n:Mm):sc n 10000=n:=by norm_num[sc]
lemma Bd.mul(h:Bd n a t)(j:Bd n a' t'):Bd n (a*a') (t+t'):=
 ⟨ak h.nn j.nn,(bk h.ub j.ub j.nn (h.nn.trans h.ub)).trans_eq (Br h.np _ _),h.np⟩
lemma Bd.sq(h:Bd n a t):Bd n (a^2) (t+t):=by rw[pow_two];exact h.mul h
lemma Bd.to(h:Bd n a t)(k:t<=u):Bd n a u:=
 ⟨h.nn,h.ub.trans (jv h.np (by gcongr)),h.np⟩
lemma Bd.sub(h:Bd n a t)(k:0<=a')(l:a'<=a):Bd n a' t:=⟨k,l.trans h.ub,h.np⟩
lemma Bd.tiny(h:Bd n a t)(g:Rg n b x)(k:t<=-1):a<=1/100000000:=by
 have s:100000000<=sc n 1:=by
  have z:=(bsmall g).1;change (b:Ml)<=sc n 1 at z;linarith[(dN g.big).1,g.bL.1]
 rw[dC (by norm_num:(0:Ml)<100000000)]
 refine(bk (h.to k).ub s (by norm_num) (h.nn.trans (h.to k).ub)).trans_eq ?_
 rw[Br h.np,XX,sc0]
lemma Bd.sm(h:Bd n a t)(g:Rg n b x)(k:t<=-1):a<=1/100000:=(h.tiny g k).trans (by norm_num)
lemma Ba(g:Rg n b x):100000<=(b:Ml):=by linarith[(dN g.big).1,g.bL.1]
lemma B0(g:Rg n b x):100000<=b:=by exact_mod_cast Ba g
lemma Dg(g:Rg n b x):Bd n b 1:=
 ⟨nz _,(bsmall g).1,by linarith[(bw g).1]⟩
lemma Be(g:Rg n b x):Bd n n 10000:=
 ⟨nz _,(scN n).ge,by linarith[(bw g).1]⟩
lemma Bb(g:Rg n b x)(h:c<=b):Bd n (d c) 2:=
 (((Dg g).sq.sub (nz _) (d6 (kk h))).to (by norm_num))
lemma Ae(g:Rg n b x)(h:0<a)(e:1<=a*sc n t):Bd n (1/a) t:=by
 exact⟨by positivity,(bW h).mpr (by rwa[cY]),(Be g).np⟩
lemma Bp(g:Rg n b x)(hx:x<=996/1000):Bd n (nu n b) 9960:=by
 refine⟨by unfold nu;positivity,?_,(Be g).np⟩
 rw[g.mean];exact jv (Be g).np (show x<=9960/10000 by linarith)
lemma Z2(g:Rg n b x):Bd n 2 1:=(Dg g).sub (by norm_num) (by linarith[Ba g])
lemma Ak(g:Rg n b x):Bd n (1/Lw (b-1)) (-19998):=by
 have m:=(bw g).1;have h:=(bw g).2.1;have l:=aW g.bL.1 Hd8;refine Ae g (by unfold Lw;positivity) ?_
 unfold Lw sc;apply(fD Vh (by positivity)).mp
 rw[mY,fj (by positivity) (by positivity),hL,eX (by linarith:(0:Ml)<n),
  gX (by omega),no]
 linarith only[l,g.big,hI,(dN g.big).2.2.2.2]
lemma Aj(g:Rg n b x)(t:Ml):Bd n (sc n t) t:=⟨by unfold sc;positivity,lf,(Be g).np⟩
lemma cn(g:Rg n b x)(p:0<=a)(h:a<=100000):Bd n a 1:=
 (Dg g).sub p (h.trans (Ba g))
lemma monomial(g:Rg n b x)(e:Ml):Bd n (bE n e) (e*10000):=by
 unfold bE;simpa only[sc,mul_div_cancel_right₀ _ (by norm_num:(10000:Ml)≠0)] using Aj g (e*10000)
lemma tailRate(g:Rg n b x):Bd n (Ln n b) (-9969):=
 ((Dg g).mul (monomial g (-997/1000))).to (by norm_num)
lemma extractRate{q:Ml}(g:Rg n b x)(z:0<=q)(y:Bd n (q*nu n b) 3):Bd n q (-5037):=by
 have np:=y.np;refine⟨z,?_,np⟩;apply eG _ (show 0<nu n b by linarith[(bw g).2.2.2.2.1])
 refine y.ub.trans ?_;have d:sc n 5040<=nu n b:=by rw[g.mean];exact jv np (by show(5040:Ml)/10000<=x;linarith[g.lo])
 refine lt ?_ (bj d (show 0<=sc n (-5037) by unfold sc;positivity))
 rw[Br np];norm_num
lemma sixSmall(g:Rg n b x):(b:Ml)^6*bE n (-1/750)<=1/100000000:=by
 rw[show (b:Ml)^6=(b^2)^2*b^2 by ring]
 exact (((Dg g).sq.sq.mul (Dg g).sq).mul (monomial g (-1/750))).tiny g (by norm_num)
set_option maxHeartbeats 800000 in
lemma Vj(a:bs n b x)(u:x<=996/1000):
 let z:=bE n (-1/750);let μ:=nu n b
 10^9*(b:Ml)^4*z<=1∧1<=μ*z∧μ<=n*z∧
 (n:Ml)<=μ*bE n (249/1000)^2*z∧(n:Ml)*μ<=2*b^2*nu n (b-1):=by
 intro z μ;obtain⟨nn,hb,bn,_,_,_,_⟩:=bw a;have np:0<(n:Ml):=by linarith
 have bp:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by omega)
 have nb:b<=n:=by exact_mod_cast (show(b:Ml)<=n by linarith)
 have p:(0:Ml)<b:=by linarith
 have h:(n:Ml)^2<=2*b^2*Lw (b-1):=by
  have g:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g;rw[nI,nI,bI _ (by linarith[gG]),
    aT,<-(dN a.big).2.2.2.2]
  unfold Lw;apply(fD (by positivity) (by positivity)).mp
  rw[fj (by positivity) (by positivity),fj (by norm_num) (by positivity),
   hL,hL,hL,gX (by omega),no]
  push_cast;have l:=gL (show 0<L n by linarith[(dN a.big).1])
   (show L n<=b by linarith[a.bL.1,(dN a.big).1])
  linarith only[l,g,aW a.gap.1 Hd8,gG]
 refine⟨?_,?_,?_,?_,?_⟩
 ·have i:10^9<=(b:Ml)^2:=by nlinarith[Ba a]
  unfold z;linarith only[sixSmall a,aW i (show 0<=(b:Ml)^4*bE n (-1/750) by unfold bE;positivity)]
 ·unfold μ z
  rw[a.mean,bE,bE,<-hN np];exact He5 (by linarith) (by linarith[a.lo])
 ·unfold μ z
  rw[a.mean,bE,bE,cY (n:Ml),<-Wo np.ne'];exact jv (by linarith) (by linarith)
 ·unfold μ z
  rw[a.mean,bE,bE,bE,<-rpow_mul_natCast np.le,<-hN np,<-hN np];simpa using jv (by linarith:(1:Ml)<=n)
   (by push_cast;linarith[a.lo]:(1:Ml)<=x+249/1000*↑(2:Mm)+-1/750)
 have e:μ*b*Lw (b-1)=nu n (b-1)*((n:Ml)-(b-1:Mm)):=by
  have i:=bZ (Nat.cast:Mm->Ml) (fX n (b-1));rw[Yh (by omega),ku,ku,gX (by omega)] at i
  have d':-d b+((b-1:Mm):Ml)=-d (b-1):=by
   unfold d;rw[cG,cG,gX (by omega),no]
   ring
  unfold μ nu Lw;rw[<-fH,show ∀a b c e:Ml,a*b*c*e=a*c*(b*e) by intros;ring,
   <-hN Hd0,d',i]
  ring
 have j:μ*Lw (b-1)<=nu n (b-1)*n:=by
  linarith only[e,bj bp (show 0<=μ*Lw (b-1) by unfold μ nu Lw;positivity),
   ak (show 0<=nu n (b-1) by unfold nu;positivity) (YN (b-1))]
 apply eG _ np;linarith only[bj h (show 0<=μ by unfold μ nu;positivity),bj j (bH (b:Ml))]
lemma excluded(a:Ll n b H):(n:Ml)-#(cC H)<=2*b*nu n b:=by
 have y:#(fz H)<=n:=by simpa using gA (fz H)
 rw[cC,dV (bT _),bB,gX y];linarith only[ZS a (Subset.refl H),aW a.1 (YN b)]
lemma Cf(g:Rg n b x)(hx:x<=996/1000)(a:Ll n b H):
 (n:Ml)-#(cC H)<=2*aV n*nu n b∧n<=2*#(cC H):=by
 have z:=(Bp g hx).nn;have h:(n:Ml)-#(cC H)<=2*aV n*nu n b:=by
  linarith only[excluded a,aW g.small.2.1 z]
 exact⟨h,by exact_mod_cast (show(n:Ml)<=2*#(cC H) by
  linarith only[h,thinBudget g hx,aW (show 4*aV n<=6*aV n^2 by nlinarith[g.small.2.2.2]) z])⟩
lemma Vk(a:bs n b x)(u:x<=996/1000)(p:mI b k H j r)
 (w:P∈Lr H j):
 let R:=#(cC H);let M:=n-b*j
 R<=M∧(M:Ml)-R<=2*b*nu n b*bE n (-1/750)∧
 b<=R∧0<nu R (b-1)∧nu n (b-1)<=2*nu R (b-1):=by
 intro R M;have g:=p.2.2.1.1;obtain⟨s,h,d'⟩:=jb w;have i:=Zm s;have e:#(fz P)=b*j:=by
  rw[fz,iC (show(P:Set (aG n)).PairwiseDisjoint id from d'),
   aX (s₁:=P) (f:=λ U=>#(id U)) (g:=λ _=>b) rfl (λ U hu=>(g.2.1 _ (i hu)).1)]
  simp[h,cY]
 have y:#(fz H)<=n:=by simpa using gA (fz H)
 have t:b*j<=#(fz H):=e ▸ aC (show fz P⊆fz H by
  intro v hv;obtain⟨U,hU,hv⟩:=Za hv;exact Zb ⟨U,i hU,hv⟩)
 have l:R=n-#(fz H):=by rw[show R=#(cC H) from rfl,cC,
  dV (bT _),bB]
 obtain⟨q,rr⟩:=Cf a u g
 obtain⟨_,v,m,_⟩:=Wx a u q;refine⟨by unfold M;omega,?_,?_,v,m⟩
 ·have jh:j<=#H:=h ▸ aC i
  have z:=p.2.2.2.2.2.1;rw[gX jh] at z;unfold M;rw[l,gX (t.trans y),ku,gX y];linarith only[ZS g (Subset.refl H),bj z (YN b)]
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 change n<=2*R at rr;omega
lemma Vl{m:Ml}(d:0<(M:Ml))(h:c<=R)(s:R<=M)(v:0<nu R c)
 (p:0<=m)(t:m<=M):
 let q:=m/nu R c
 0<=q*m-m^2/nu M c∧q*m-m^2/nu M c<=q*c*((M:Ml)-R+c):=by
 intro q;have vw:nu R c<=nu M c:=aW (Zh (cH c s)) (by positivity)
 have w:=v.trans_le vw;have m1:q*nu R c=m:=bI _ v.ne';have q0:0<=q:=YU p v.le;let y:=((M:Ml)-R+c)/M;have a:1-y=((R:Ml)-c)/M:=by unfold y;field_simp;ring
 have l:0<=1-y:=by rw[a];exact YU (ZH (Zh h)) d.le
 have e:(1-(c:Ml)*y)*nu M c<=nu R c:=by
  refine lt (aW ?_ w.le) (ratioNu l (by rw[a,bI _ d.ne'];linarith))
  rw[Wz 1 y];refine lt ?_ (XZ (by linarith:-2<=-y) c)
  ring_nf;exact lf
 have ym:m*y<=(M:Ml)-R+c:=by
  have u:0<=y:=YU (by linarith[show(R:Ml)<=M from Zh s,YN (α:=Ml) c]) d.le
  exact(aW t u).trans_eq (gZ _ d.ne')
 constructor
 ·rw[N4,bW w]
  linarith only[bj vw (ak q0 p),bZ (m*·) m1]
 rw[sub_le_comm,dC w];linarith only[bj e (ak q0 p),bZ (m*·) m1,
  bj ym (show 0<=q*c*nu M c by positivity)]
set_option maxHeartbeats 800000 in
lemma Vm(a:bs n b x)(u:x<=996/1000)(p:mI b k H j r)
 (w:P∈Lr H j):
 let c:=b-1;let V:=nu #(cC H) c;let W:=nu (n-b*j) c;let m:=(r c:Ml);let q:=m/V;let f:=dD c r;let T:=bE n (249/1000)
 0<d n∧q*V=m∧0<=q*m-m^2/W∧q*m-m^2/W<=1/1000∧
 10<=T∧100*(f^2/d n+q*m)<=T^2∧q<=1/4∧q^2*m<=1/100000∧
 m<=n∧f<=(n:Ml)*b∧0<=q∧q*nu n b<=4*b^2∧q<=4*b^2*bE n (-1/750):=by
 intro c V W m q f T;let z:=bE n (-1/750);let μ:=nu n b;obtain⟨nn,hb,_,_,mp,_,_⟩:=bw a;have np:0<(n:Ml):=by linarith
 have bp:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by omega)
 have cb:(c:Ml)<=b:=Zh (cJ _ _);have zp:0<z:=by unfold z bE;positivity
 have up:0<μ:=by unfold μ;linarith
 obtain⟨z1,z2,z3,z4,z5⟩:=Vj a u;obtain⟨s,g,y,v,o⟩:=Vk a u p w;change 10^9*(b:Ml)^4*z<=1 at z1;change 1<=μ*z at z2;change μ<=n*z at z3;change (n:Ml)<=μ*T^2*z at z4;change ((n-b*j:Mm):Ml)-#(cC H)<=2*b*μ*z at g;obtain⟨m1,_,fp,f1⟩:=fR p.2.2.2.2.2.2.1 (show 1<=b-1 by omega)
 have M1:((n-b*j:Mm):Ml)<=n:=Zh (cJ _ _);have m2:m<=n:=m1.trans M1;have m0:0<=m:=YN _;have q0:0<=q:=YU m0 v.le;have e:q*V=m:=bI _ v.ne';have l:((n:Ml)^2)<=4*d n:=by rw[d,cG];nlinarith
 have d1:0<d n:=by nlinarith
 have f2:f<=(n:Ml)*b:=f1.trans (bk M1 cb (YN _) np.le);have q1:q*μ<=4*b^2:=by
  apply gs _ np;linarith only[bj z5 q0,bj o (show 0<=q*b^2 by positivity),
   bj (e.le.trans m2) (bH (b:Ml))]
 obtain⟨i,t⟩:=Vl (show(0:Ml)<(n-b*j:Mm) from Zj (by omega))
  (show c<=#(cC H) from(cJ _ _).trans y) s v m0 m1
 refine⟨d1,e,i,t.trans ?_,?_,?_⟩
 ·have e1:((n-b*j:Mm):Ml)-#(cC H)+c<=3*b*μ*z:=by
   linarith only[g,cb,bj z2 (YN b)]
  have e2:q*c<=q*b:=bj cb q0;change q*c*(((n-b*j:Mm):Ml)-#(cC H)+c)<=1/1000;linarith only[bj e1 (show 0<=q*c by positivity),aW e2 (show 0<=(b:Ml)*μ*z by positivity),
   aW q1 (show 0<=(b:Ml)^2*z by positivity),z1]
 ·unfold T bE
  apply(fD (by norm_num) (by positivity)).mp
  rw[eX np];linarith only[a.big,Xv Hd3]
 have f3:f^2/d n<=4*b^2:=by
  rw[bW d1];linarith only[kI fp f2 2,aW l (bH (b:Ml))]
 have h:(b:Ml)^2<=(b:Ml)^4:=fT bp (by decide)
 have k:10^6*(b:Ml)^2*z<=1:=by linarith only[z1,aW h zp.le,ak (bH (b:Ml)) zp.le]
 have t1:μ<=n:=by
  have j:1<=(b:Ml)^2:=po bp;linarith only[z3,bj (show z<=1 by linarith only[k,aW j zp.le]) np.le]
 have b0:100*(f^2/d n+q*m)<=T^2:=by
  apply eG _ up;linarith only[aW f3 up.le,bj t1 (bH (b:Ml)),bj m2 (ak q0 up.le),
   aW q1 np.le,bj z4 (bH (b:Ml)),aW k (show 0<=μ*T^2 by positivity),
   show 0<=μ*T^2 by positivity]
 refine⟨b0,?_,?_,m2,f2,q0,q1,by change q<=4*b^2*z;linarith only[bj z2 q0,aW q1 zp.le]⟩
 ·linarith only[bj z2 q0,aW q1 zp.le,k,q0]
 have tt:T^2<=μ*z:=by
  unfold T μ z bE;rw[a.mean,bE,<-rpow_mul_natCast np.le,<-hN np];exact jv (by linarith) (by push_cast;linarith[a.lo])
 have mt:100*(q*m)<=μ*z:=by linarith only[b0,tt,YU (bH f) d1.le]
 linarith only[bj mt q0,aW q1 zp.le,k,ak (bH q) m0]
lemma Vn{K:Mm}{U:aG n}(h:P∈dF U K c r)(u:gR H P):
 (#(aA P):Ml)=dD c r∧M8 (aA H) (aA P):=by
 have y:M8 (aA H) (aA P):=by
  refine Zd λ e m l=>?_;obtain⟨i,a,t⟩:=Za m;obtain⟨j,b,d⟩:=Za l;have s:i∈kY H i:=kb ⟨a,Relation.ReflTransGen.refl⟩;have v:i⊆fz (kY H i):=gQ id s;have q:=aC (WH (jc d).1
   ((jc t).1.trans v))
  have:=q.trans ((u j b).2 i a);have:=(jc t).2;omega
 exact⟨p9 h,y⟩
lemma Vo{K:Mm}{U:aG n}(h:P∈dF U K c r)(u:gR H P):
 (#(aA (H∪P)):Ml)=#(aA H)+dD c r:=by
 obtain⟨e,d⟩:=Vn h u;unfold aA at d e ⊢;rw[bX,cQ d,dI,e]
lemma Vp{y:Ml}(p:0<=y)(h:y<=1/2):
 |log ((1+exp (-2*y))/2)-(-y+y^2/2)|<=2*y^3:=by
 let v:=exp (-y);let a:=(1-v)^2/(2*v);have vp:0<v:=iB _;have v0:1-y<=v:=by unfold v;linarith only[fg (-y)]
 have v1:v<=1:=ZL (by linarith)
 have v2:v*(1+y)<=1:=by
  linarith only[bj (fg y) vp.le,show v*exp y=1 by unfold v;rw[<-lB,XX,nL]]
 have k:0<=a:=by unfold a;positivity
 have r:a<=y^2/2+y^3:=by
  rw[show a=(1-v)^2/(2*v) from rfl,bW (by positivity)]
  linarith only[kI (ZH v1) (show 1-v<=y by linarith) 2,
   aW v0 (bH y),aW v0 (show 0<=y^3 by positivity),
   aW h (show 0<=y^3 by positivity)]
 have l:v*y^2/2<=a:=by
  unfold a;rw[dC (by positivity)]
  linarith only[kI (ak vp.le p) (show v*y<=1-v by linarith only[v2]) 2]
 have t:=pO (show 0<1+a by positivity) Vh
 rw[mY] at t;have o:=cX (show 0<1+a by positivity)
 have b:a<=y^2:=by linarith only[r,aW h (bH y)]
 have e:(1+exp (-2*y))/2=v*(1+a):=by
  rw[show -2*y=-y+-y by ring,lB]
  change (1+v*v)/2=_;unfold a;field_simp;ring
 rw[e,fj vp.ne' (by positivity),show log v=-y from nj _]
 apply He3.mpr;constructor<;>linarith only[t,o,r,l,bj o k,bj b k,aW b (bH y),
  aW h (show 0<=y^3 by positivity),aW v0 (bH y),show 0<=y^3 by positivity]
set_option maxHeartbeats 900000 in
lemma Vq{N f y μ b n D z:Ml}
 (np:0<n)(bp:1<=b)(mp:1<=μ)(nz:μ<=n*z)(zm:10^9*b^4*z<=1)
 (dp:0<=D)(dt:D<=2*μ*b^2)(fp:0<=f)(ft:f<=n*b)
 (sn:D+f<=N)(sq:n^2<=4*N)(yp:0<=y)(yl:y*N<=2*f):
 |(D+f)*(-2*y)+(N-(D+f))*log ((1+exp (-2*y))/2)-
  (-N*y-y*f+N*y^2/2)|<=1/1000:=by
 have big:10^9*b^4*μ<=n:=by
  linarith only[bj nz (show 0<=b^4 by positivity),aW zm np.le]
 have bn:10^9*b^3<=n:=by
  linarith only[big,bj mp (show 0<=b^4 by positivity),fT bp (by decide:3<=4)]
 have yn:y*n<=8*b:=by
  apply eG _ np;linarith only[bj sq yp,yl,ft]
 have yh:y<=1/2:=by
  apply eG _ np;linarith only[bn,yn,show b<=b^3 by simpa using fT bp (by decide:1<=3),bp]
 have yd:y*D*n<=16*b^4*μ:=by
  linarith only[aW yn dp,bj dt (show 0<=b by linarith),
   aW (fT bp (by decide:3<=4)) (show 0<=μ by linarith)]
 have yf:y^2*f*n<=64*b^3:=by
  linarith only[bj ft (show 0<=y^2*n by positivity),
   aW (kI (ak yp np.le) yn 2) (show 0<=b by linarith)]
 obtain⟨l,r⟩:=He3.mp (Vp yp yh);have v:0<=(N-(D+f))*n:=ak (ZH sn) np.le;apply He3.mpr;constructor<;>apply eG _ np<;>
  linarith only[bj l v,bj r v,yd,yf,bn,big,
   aW yh (show 0<=y*D*n by positivity),aW yl (show 0<=y^2*n by positivity),
   show 0<=D*y^3*n by positivity,show 0<=f*y^3*n by positivity,
   show 0<=D*y*n by positivity,show 0<=f*y^2*n by positivity,
   show 0<=D*y^2*n by positivity,np]
def Vr(N f h t:Ml):=N*(t*h)/2+t*h*f/2+N*(t*h)^2/8
def Vs(w:aG n->Ml)(F A:Lf n):=∑i∈A,cost w F i
lemma ed(F:Lf n)(l:F⊆aI univ)(z:3<=b)(h q t:Ml):
 Vs (LF b h q t) F (aI univ)=#F*(t*h)+(d n-#F)*log ((1+exp (t*h))/2):=by
 let E:=aI (univ:aG n);let y:=log ((1+exp (t*h))/2);have j:(#E:Ml)=d n:=by simp[E,aI,d]
 have m i (pi:i∈E):cost (LF b h q t) F i=(if i∈F then t*h-y else 0)+y:=by
  have c:=(jc pi).2;have w:aI i={i}:=by rw[aI,<-c,powersetCard_self]
  unfold y;rw[cost,LF,c,bA (by omega),aZ rfl,p,LA,w]
  by_cases j:i∈F
  ·rw[aZ j,Zx (Zz j)];simp[cI,Lw]
  rw[bA j,cj (disjoint_singleton_left.mpr j),ir];simp only[cI,Lw,gj,jO];congr 1;ring
 rw[Vs,aX rfl m,aH,<-bv,eH,ZN l,qS,qS,aD,aD,j];unfold y;ring
set_option maxHeartbeats 1000000 in
lemma Vt(a:bs n b x)(u:x<=996/1000)
 (g:Ll n b H){f h t:Ml}(q:Ml)
 (e:(#(aA (H∪P)):Ml)=#(aA H)+f)
 (ft:f<=(n:Ml)*b)(hp:h<=0)(hl:-h*d n<=2*f)(tp:0<=t)(tl:t<=2):
 |Vs (LF b h q t) (aA (H∪P)) (aI univ)-Vr (d n) f h t|<=1/1000:=by
 let D:=aA H;let F:=aA (H∪P);let E:=aI (univ:aG n);let y:=-(t*h)/2;have l:F⊆E:=cR _;have r:D⊆F:=by unfold D F aA;rw[bX];exact fK
 have j:(#E:Ml)=d n:=by simp[E,aI,d]
 have v:#F<=#E:=aC l;have z:3<=b:=by exact_mod_cast (show(3:Ml)<=b by linarith[a.bL.1,(dN a.big).1])
 let z0:=log ((1+exp (-2*y))/2);have s:Vs (LF b h q t) F E=
  (#D+f)*(-2*y)+(d n-(#D+f))*z0:=by
  rw[ed F l z];unfold F D z0;rw[e,show -2*y=t*h by unfold y;ring]
 have d':(#D:Ml)<=2*nu n b*b^2:=by
  unfold D aA;refine lt (Zh ek) ?_;rw[fu];refine lt (aE (g:=λ _=>(b:Ml)^2) ?_) ?_
  ·intro i p;rw[aI,aP,(g.2.1 i p).1];exact d6 lf
  rw[qS,aD];exact aW g.1 (bH _)
 have fp:0<=f:=by linarith only[e,(aB (α:=Ml)).mpr (aC r)]
 obtain⟨nn,_,_,_,mp,_⟩:=bw a;obtain⟨zm,_,nz,_⟩:=Vj a u;have k:=Vq (by linarith:(0:Ml)<n)
  (show(1:Ml)<=b by exact_mod_cast (show 1<=b by omega)) mp nz zm (YN #D) d' fp ft
  (show(#D:Ml)+f<=d n by rw[<-j,<-show(#F:Ml)=#D+f from e];exact Zh v)
  (by rw[d,cG];nlinarith only[nn,bH ((n:Ml)-2)]) (show 0<=y from YU
   (ZD (XP tp hp)) (by norm_num))
  (by unfold y;linarith only[bj hl tp,aW tl fp])
 rw[s];rw[show Vr (d n) f h t=-d n*y-y*f+d n*y^2/2 by unfold Vr y;ring]
 exact k
def Vu(N f m d q t:Ml):=-t*m+t^2*q*m/2-t*m*d*f/N-t*q*m
def Vv(N m d B h q t:Ml):=t*q*B-t^2*h*m*d/2+t^2*(m*d)^2/(2*N)
set_option maxHeartbeats 600000 in
lemma Vw{N V m q h:Ml}(f d B t:Ml)(p:0<N)(e:q*V=m)
 (i:h=2*(q*V*d-f)/N):
 t*(-q*(B-V)-h*(N/2))+Vr N f h t+Vu N f m d q t+Vv N m d B h q t=
 -((f^2/N+q*m)/2)+(t-1)^2*(f^2/N+q*m)/2:=by
 rw[i,e];unfold Vr Vu Vv;rw[jP q,mB q B V,e];field_simp;ring
lemma Vx{s T:Ml}(p:10<=T)(u:100*s<=T^2):
 0<=1+10/T∧1+10/T<=2∧(1+10/T-1)^2*s/2<=1/2∧
 log (1-ε/2)<=-5/1000∧-8<=log (ε/2):=by
 have t:0<T:=by linarith
 refine⟨by positivity,by linarith[div_le_one_of_le₀ p t.le],?_,?_,?_⟩
 ·rw[add_sub_cancel_left,mA]
  field_simp;linarith only[u]
 ·unfold ε
  linarith only[cX (by norm_num:(0:Ml)<1-1/100/2)]
 unfold ε;have r:=gL (by norm_num:(0:Ml)<(2^8)⁻¹) (by norm_num:((2:Ml)^8)⁻¹<=1/100/2)
 rw[lF,hL] at r;push_cast at r;linarith only[r,hI]
lemma Vy{V m q t:Ml}(vp:0<=V)(e:q*V=m)(p:0<=q)(u:q<=1/4)
 (a:0<=t)(b:t<=2)(z:q^2*m<=1/100000):
 |(1-exp (-(t*q)))*V-(t*m-t^2*q*m/2)|<=1/10000:=by
 obtain⟨k,l⟩:=He3.mp (cubic (ak a p) (by nlinarith));rw[<-e] at z ⊢
 apply He3.mpr;constructor<;>linarith only[aW k vp,aW l vp,z,
  aW (kI a b 3) (show 0<=q^3*V by positivity)]
def Vz(b:Mm)(H:Lf n):=gY b H∪B b H
lemma VA{S:Lf n}(b0:4<=b)(s:S⊆Vz b H):
 M8 S (aI univ)∧S∪aI univ⊆all b H:=by
 constructor
 ·refine Zd λ i a l=>?_
  have:=(jc l).2;rcases je (s a) with k|k
  ·have:=(jc (ja k).1).2;omega
  have:=(jc k).2;omega
 unfold all;rw[Vc];exact Ve s Subset.rfl
def VB(w:aG n->Ml)(F S:Lf n)(z:Ml):=
 ∑i∈S,(w i*p F i+z*(w i*p F i)^2)
lemma VC(hb:4<=b){h q:Ml}(v:d5 b H P)(u:q<=1/4):
 let w:=LF (n:=n) b h q 1;let F:=aA (H∪P);
 -VB w F (Vz b H) 2<=Vs w F (Vz b H):=by
 intro w F;unfold VB Vs;rw[<-jn];refine aE λ i m=>?_;have k:w i*p F i<=1/2:=by
  rcases je m with t|t
  ·rw[show w i=1 by unfold w;rw[LF,aZ (jc (ja t).1).2],Wc];exact pHalf (v i t)
  have j:=(jc t).2;have r:w i<=1/2:=by
   unfold w;rw[LF,bA (by omega),bA (by omega)]
   linarith only[u,fg (-(1*q))]
  have y:p F i<=1:=by
   unfold p cI Lw;apply(bW (by positivity)).mpr
   rw[Wc];exact po (by norm_num)
  linarith only[y,aW r (p0 F i)]
 exact logLower k
lemma VD{S:Lf n}(hb:4<=b){h q t:Ml}(v:d5 b H P)(a:h<=0)
 (l:0<=q)(r:0<=t)(s:S⊆Vz b H):
 let w:=LF (n:=n) b h q t;let F:=aA (H∪P)
 Vs w F S<=-VB w F S 0:=by
 intro w F;unfold Vs VB;rw[<-jn];refine aE λ i m=>?_;have k:w i*p F i<1:=(wh a l r v hb).2 i ((VA hb s).2 (dG _ m));unfold cost;rw[eL,hO];linarith only[cX (ZJ k)]
lemma Cm(A:Lf n)(v:Fin n):nbr A v⊆h6 A v:=by
 intro y t;obtain⟨e,g,h⟩:=b7.mp t;obtain⟨U,u,o⟩:=Za g;exact b7.mpr ⟨U,u,(jc o).1 h.1,(jc o).1 h.2⟩
lemma blocksAt(a:Ll n b H)(v:Fin n):#(H.filter (v∈·))<=1100:=by
 let T:=H.filter (v∈·)
 rcases T.eq_empty_or_nonempty with e|⟨U,m⟩
 ·change #T<=_;simp[e]
 obtain⟨i,j⟩:=jb m;refine(aC ?_).trans (a.2.1 U i).2;intro V t;obtain⟨k,l⟩:=jb t;exact kb ⟨k,Relation.ReflTransGen.single
  ⟨i,k,ZB ⟨_,j,l⟩⟩⟩
lemma nearAt(a:Ll n b H)(v:Fin n):(#(h6 H v):Ml)<=1100*b:=
 (ZS a (aJ _ _)).trans (aW (by exact_mod_cast blocksAt a v) (YN _))
lemma h6_union(H P:Lf n)(v:Fin n):h6 (H∪P) v=h6 H v∪h6 P v:=by
 ext;simp[b7];grind
lemma VG(a:Ll n b H)(d:ev P)(s:∀i∈P,#i<=b):
 Gd (H∪P) (1101*b):=by
 intro v;refine (Zh (aC (Cm _ _))).trans ?_;rw[h6_union]
 refine (Zh (dK ..)).trans ?_;rw[dI];linarith only[nearAt a v,Zh (α:=Ml) (oO d s v)]
end
section
variable {n b k j c t:Mm}{x:Ml}{H P G S:Lf n}{U V R:aG n}
def VH(G:Lf n):=∀v,#(G.filter (v∈·))<=1101
lemma VI(a:Ll n b H)(g:ev P)(m:gR H P):
 VH (H∪P)∧Separate (H∪P):=by
 have i U (u:U∈P) V (v:V∈H):#(U∩V)<=1:=by
  have r:V∈kY H V:=kb ⟨v,Relation.ReflTransGen.refl⟩;exact(aC (eR (Subset.refl U)
   (show V⊆fz (kY H V) from gQ id r))).trans ((m U u).2 V v)
 constructor
 ·intro v
  rw[filter_union];refine(dK _ _).trans (kD (blocksAt a v) (show _<=1 from ?_))
  refine iQ.mpr λ U u V v'=>?_;by_contra ne;obtain⟨w,q⟩:=jb u;obtain⟨r,l⟩:=jb v';exact Zc (g w r ne) q l
 intro U u V v ne;rcases je u with u|u<;>rcases je v with v|v
 ·exact a.2.2 U u V v ne
 ·rw[cU];exact i V v U u
 ·exact i U u V v
 simp[Zk (g u v ne)]
lemma VJ(G:Lf n)(s:#U=k):
 (#(LA (aA G) U):Ml)=d k-hit G U:=by
 have y:=bO (aI U) (aA G);rw[show #(aI U)=k.choose 2 by rw[aI,aP,s]] at y
 rw[eq_sub_iff_add_eq];unfold LA d hit;exact_mod_cast y
lemma VK(G:Lf n)(s:#U=k):
 p (aA G) U=cx k*2^hit G U:=by
 rw[p,cI,Lw,eZ,<-fH,<-kz Hd1,
  VJ G s,neg_sub,sub_eq_neg_add,hN Hd0]
 rfl
lemma VL(a:VH G)(l:Separate G)(v:V∈G)(s:#U=k):
 ((k:Ml)-#(U∩V))*(#(U∩V)-1101:Ml)<=#(LA (aA G) U):=by
 let X:=U\V;let A:=U∩V;let T:=λ w:Fin n=>A\h6 G w;have e (w) (u:w∈X): (#A:Ml)-1101<=#(T w):=by
  have y:h6 G w∩A⊆(G.filter (w∈·)).biUnion (λ B=>B∩V):=by
   intro z h;obtain⟨h,h'⟩:=jd h;obtain⟨B,q,r,t⟩:=b7.mp h;exact Zb ⟨B,kb ⟨q,r⟩,kd ⟨t,(jd h').2⟩⟩
  have z:#(h6 G w∩A)<=1101:=by
   apply((aC y).trans ek).trans;refine lt (aE (g:=λ _=>1) ?_) (by simpa using a w)
   intro B i;obtain⟨q,r⟩:=jb i;exact l B q V v (by rintro rfl;exact(ja u).2 r)
  have o: #A<=#(T w)+1101:=by unfold T;rw[kH];omega
  linarith only[show(#A:Ml)<=#(T w)+1101 by exact_mod_cast o]
 let D:=λ w:Fin n=>(T w).image (λ z=>({w,z}:aG n));have r:X.biUnion D⊆LA (aA G) U:=by
  intro B i;obtain⟨w,q,m⟩:=Za i;obtain⟨z,h,rfl⟩:=ji m;obtain⟨u,j⟩:=ja q;obtain⟨h,y⟩:=ja h;obtain⟨g,k'⟩:=jd h;refine ka ⟨kc ⟨iH u
   (Zz g),kZ (by rintro rfl;contradiction)⟩,?_⟩
  intro m;obtain⟨B,l,p⟩:=Za m;have d:=(jc p).1;exact y (b7.mpr ⟨_,l,d (by simp),d (by simp)⟩)
 have d:(X:Set (Fin n)).PairwiseDisjoint D:=by
  intro w i z j ne;refine Zd λ B u v=>?_;obtain⟨y,_,rfl⟩:=ji u;obtain⟨t,o,h⟩:=ji v;have hw:w∈({z,t}:aG n):=h.symm ▸ iZ ..;have ht:=(jd (ja o).1).2;simp[ne] at hw;exact(ja i).2 (hw.symm ▸ ht)
 have y:(#(X.biUnion D):Ml)<=#(LA (aA G) U):=Zh (aC r);rw[iC d,fu] at y;have m:((#X:Ml))=k-#(U∩V):=by
  rw[show X=U\V from rfl,kH,cU,gX (aC aN),s]
 rw[<-m,<-aD,<-qS];refine lt (aE λ w i=>(e w i).trans (Zh ?_)) y;unfold D;apply gN
 symm
 apply eY;intro z h t u g;have z':=(jd (ja h).1).2;change ({w,z}:aG n)={w,t} at g;have l:z∈({w,t}:aG n):=g ▸ (by simp:z∈({w,z}:aG n))
 simpa[show z≠w by rintro rfl;exact(ja i).2 z'] using l
set_option maxHeartbeats 700000 in
lemma VM(a:VH G)(l:Separate G)(h:bs n b x)
 (s:#U=k)(q:k<=b)(z:∀V∈G,5*#(U∩V)<=4*k):
 hit G U<=9998/20000*(b:Ml)^2:=by
 have bp:10^15<=(b:Ml):=by linarith only[h.bL.1,(dN h.big).1]
 have y:(k:Ml)<=b:=Zh q;by_cases m:∀V∈G,(#(U∩V):Ml)<=b/1500
 ·have f:aI U∩aA G⊆G.biUnion λ V=>aI (U∩V):=by
   intro e u;obtain⟨i,j⟩:=jd u;obtain⟨V,v,t⟩:=Za j;exact Zb ⟨V,v,kc ⟨WH (jc i).1
    (jc t).1,(jc i).2⟩⟩
  have r:(∑V∈G,(#(U∩V):Ml))<=b*1101:=by
   have e V:(#(U∩V):Ml)=∑w∈U,if w∈V then (1:Ml) else 0:=by
    rw[jM,eH]
   simp_rw[e];rw[fE];simp_rw[jM];refine(aE λ w (_:w∈U)=>show(#(G.filter (w∈·)):Ml)<=1101 by
    exact_mod_cast a w).trans ?_
   rw[qS,aD,s];gcongr
  unfold hit;refine(Zh ((aC f).trans ek)).trans ?_;rw[fu];refine lt (aE (g:=λ V=>b/3000*(#(U∩V):Ml)) ?_) ?_
  ·intro V v
   rw[aI,aP,cG];linarith only[aW (m V v) (YN #(U∩V)),YN (α:=Ml) #(U∩V)]
  rw[<-XV];linarith only[bj r (YN b),bH (b:Ml)]
 push Not at m
 obtain⟨V,v,u⟩:=m;have g:=VL a l v s;rw[VJ G s,d,cG] at g;have j:5*(#(U∩V):Ml)<=4*k:=by exact_mod_cast z V v
 have o:(b:Ml)/1600<=#(U∩V)-1101:=by linarith
 have e:0<=(k:Ml)-#(U∩V):=by linarith[YN (α:=Ml) k]
 linarith only[g,bj o e,aW j (YN b),aW y (YN k),
  aW y (YN b),YN (α:=Ml) k,bH (b:Ml)]
lemma VN(h:bs n b x):
 log b<=log n/1000000∧(b:Ml)*log 2<=2*log n∧1999/1000*log n<=(b:Ml)*log 2:=by
 obtain⟨p,_,_,_,e⟩:=(dN h.big);have q:0<(b:Ml):=by linarith[h.bL.1]
 have a:=Xv (show(0:Ml)<=b/10000000 by positivity)
 rw[ko q.ne' (by norm_num)] at a
 have z:0<=log 2:=by linarith only[gG]
 have f:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g;rw[nI,nI,bI _ (by linarith only[gG]),aT,<-e]
 refine⟨by linarith only[a,(bw h).2.2.2.1,h.big,Xv Hd5],?_,?_⟩
 ·linarith only[f,aW h.gap.2 z,gL (by norm_num:0<(2:Ml)) (by linarith:2<=L n),z]
 linarith only[aW h.bL.1 z,e,h.big]
lemma VOon(h:bs n b x)(hr:85*n<=100*#R)(g:Gd G (1101*b))(k1:k<=b)(i:1<=t):
 (#(d8 G R k (t.choose 2+1)):Ml)<=
 (R.card.choose k:Ml)*bE n (-99998/100000)^t:=by
 let Z:=bE n (-99998/100000);obtain⟨nn,bb,bn,_⟩:=bw h;have np:0<(n:Ml):=by linarith
 have zp:0<Z:=by unfold Z bE;positivity
 have bp:0<(b:Ml):=by exact_mod_cast (show 0<b by omega)
 have m:4404*(b:Ml)^3<=Z*n:=by
  apply(fD (by positivity) (by positivity)).mp
  unfold Z bE;rw[fj (by norm_num) (by positivity),hL,fj (by positivity) np.ne',eX np]
  push_cast;linarith only[(VN h).1,h.big,Xv (by norm_num:(0:Ml)<=4404)]
 have r0:85*(n:Ml)<=100*#R:=by exact_mod_cast hr
 have a:=oR (R:=R) g (by positivity) t k1 (by
   have e:1000*b<=n:=by exact_mod_cast bn
   omega) (by linarith only[m,aW r0 zp.le,ak zp.le np.le]) zp.le
 simpa only[edgeFloor,bA (show t≠0 by omega)] using a
lemma VO(h:bs n b x)(g:Gd G (1101*b))(k1:k<=b)(i:1<=t):
 (#(d8 G univ k (t.choose 2+1)):Ml)<=
 (n.choose k:Ml)*bE n (-99998/100000)^t:=by
 have r:=VOon h (R:=univ) (by rw[bB];omega) g k1 i
 rw[bB] at r;exact r
lemma VP(h:bs n b x)(i:2<=t):
 bE n (-99998/100000)^t*(2:Ml)^(min (d (t+1)) (9998/20000*(b:Ml)^2))<=
 bE n (-199/100):=by
 have np:=g5 h;have lp:0<=log 2:=by linarith only[gG]
 have m:=h.big;have y:(2:Ml)<=t:=by exact_mod_cast i
 have bp:10^15<=(b:Ml):=by linarith only[h.bL.1,(dN h.big).1]
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,eX np,eX np,
  eX Hd0]
 have r:=(VN h).2.1;have z:0<=log n:=by linarith
 rcases jC (9999/10000*(b:Ml)) (t:Ml) with a|a
 ·linarith only[aW (eK (d (t+1)) (9998/20000*(b:Ml)^2)) lp,
   aW r (YN b),aW a z,aW bp z,z]
 have p:=aW (gC (d (t+1)) (9998/20000*(b:Ml)^2)) lp;unfold d at p ⊢;rw[cG] at p ⊢;push_cast at p ⊢;by_cases e:(t:Ml)<=10^5
 ·have j:((t:Ml)+1)*log 2<=log n/10000:=by linarith only[aW e lp,m,hI]
  linarith only[p,aW j (YN t),aW y z,z]
 have j:((t:Ml)+1)*log 2<=19999/10000*log n:=by linarith only[aW a lp,r,m,hI]
 linarith only[p,aW j (YN t),aW (iV e) z,z]
lemma VQ{α β:Type}{T:Mn α}{S:Mn β}{f:β->Ml}{C:α->Mn β}
 (u:∀i∈S,∃y∈T,i∈C y)(a:∀i,0<=f i):
 (∑i∈S,f i)<=∑y∈T,∑i∈C y,f i:=by
 have l:(∑i∈S,f i)<=∑i∈S,∑y∈T,if i∈C y then f i else 0:=by
  refine aE λ i m=>?_;obtain⟨y,p,q⟩:=u i m;refine lt ?_ (gD (f:=λ y=>if i∈C y then f i else 0)
   (λ y _=>by split;exact a i;exact lf) p)
  rw[aZ q]
 rw[fE] at l;refine l.trans (aE λ y m=>?_);rw[<-bv];exact ao (λ i j=>(jb j).2) (λ i _ _=>a i)
lemma VR(h:bs n b x)(hr:85*n<=100*#R)(sub:S⊆R.powersetCard k)(a:VH G)(l:Separate G)
 (g:Gd G (1101*b))(q:k<=b)
 (e:∀U∈S,#U=k∧1<hit G U∧∀V∈G,5*#(U∩V)<=4*k):
 (∑U∈S,p (aA G) U)<=b*(nu #R k*bE n (-199/100)):=by
 let C:=λ t:Mm=>(d8 G R k (t.choose 2+1)).filter λ U=>
  hit G U<=min (d (t+1)) (9998/20000*(b:Ml)^2)
 have y (U) (u:U∈S):∃t∈Ico 2 k,U∈C t:=by
  obtain⟨s,w,r⟩:=e U u;let m:=#(aI U∩aA G);have f:1< m:=by exact_mod_cast (show(1:Ml)<(m:Ml) from w)
  have t:m<=k.choose 2:=(aC aN).trans_eq (by rw[aI,aP,s])
  have z:∃j:Mm,m<=j.choose 2:=⟨_,t⟩;let j:=Nat.find z;have p:j<=k:=Nat.find_min' z t;have b1:m<=j.choose 2:=Nat.find_spec z;have v:3<=j:=by
   by_contra! a;have l:=cH 2 (show j<=2 by omega)
   rw[Nat.choose_self] at l;omega
  have b2:¬m<=(j-1).choose 2:=Nat.find_min z (show j-1<j by omega)
  refine⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,kb ⟨kb
   ⟨sub u,show(j-1).choose 2+1<=m by omega⟩,
   N7 ?_ (VM a l h s q r)⟩⟩
  rw[Yh (by omega)]
  exact Zh b1
 refine(VQ y (p0 _)).trans ?_;refine lt (aE (g:=λ _=>nu #R k*bE n (-199/100)) ?_) ?_
 ·intro t m
  obtain⟨i,j⟩:=mem_Ico.mp m;let v:=min (d (t+1)) (9998/20000*(b:Ml)^2);refine lt (aE (g:=λ _=>cx k*2^v) ?_) ?_
  ·intro U u
   obtain⟨r,w⟩:=jb u;rw[VK G (jc (jb r).1).2];exact bj (Wp (by norm_num) w) (cE k).le
  rw[qS,aD];have y:=(Zh (aC (show C t⊆d8 G R k (t.choose 2+1)
   from aJ _ _))).trans (VOon h hr g q (by omega))
  refine(aW y (show 0<=cx k*2^v by unfold cx;positivity)).trans ?_
  rw[mul_mul_mul_comm];exact bj (VP h i) (show 0<=nu #R k by unfold nu;positivity)
 rw[qS,aD,mC];exact aW (Zh (by omega)) (by unfold nu bE;positivity)
lemma UB{A:aG n}(y:0<b)(v:#A<=b)(l:b<=k+1)
 (e:∀U∈S,#U=k∧#(U∩A)=t):
 (#S:Ml)<=b*((b:Ml)*n)^(k-t):=by
 have h:#S<=#(A.powersetCard (#A-t)×ˢ(univ:aG n).powersetCard (k-t)):=by
  apply lI (λ U=>(A\U,U\A))
  ·intro U u
   obtain⟨g,j⟩:=e U u;exact Zp ⟨kc ⟨ss,by rw[kH,j]⟩,
    kc ⟨bT _,by rw[kH,cU,j,g]⟩⟩
  intro U u W w h;obtain⟨a,c⟩:=Prod.mk.inj h;ext v;have g:=S9 a v;have y:=S9 c v;simp only[ag] at g y;tauto
 rw[iT,aP,aP,bB] at h;rw[mX,<-aT,<-pow_succ'];have o:A.card.choose (#A-t)<=b^(k-t+1):=(fd _ _).trans
  ((gv v _).trans (lN y (by omega)))
 exact_mod_cast h.trans (ig o (fd _ _))
lemma decay(a:bs n b x){s y:Ml}(r:(t:Ml)-1101<=s)
 (z:72/100*(b:Ml)-1102<=s)(w:b<=k+1)(u:t+j<=k)(m:j<=2)
 (p:3/1000-(j:Ml)<=y):
 b*((b:Ml)*n)^(k-t)*2^(-(((k:Ml)-t)*s))<=bE n y:=by
 have np:=g5 a;have bp:0<(b:Ml):=by linarith[a.bL.1,(dN a.big).1]
 have l:0<=log 2:=by linarith[gG]
 have nn:0<=log n:=by linarith[a.big]
 have i:(j:Ml)<=(k:Ml)-t:=by linarith only[show (t:Ml)+j<=k by exact_mod_cast u]
 have j2:(j:Ml)<=2:=by exact_mod_cast m
 have g:0<=(k:Ml)-t:=(YN j).trans i
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),hL,fj bp.ne' np.ne',
  eX Hd0,eX np,gX (by omega:t<=k)]
 obtain⟨h,_,v⟩:=VN a
 by_cases c:(k:Ml)-t<=5
 ·have y:(b:Ml)<=t+6:=by linarith only[c,show (b:Ml)<=k+1 by exact_mod_cast w]
  have q:log b+log n-s*log 2<=-9988/10000*log n:=by
    linarith only[h,v,aW y l,aW r l,hI,a.big]
  linarith only[h,bj q g,aW i nn,aW p nn,aW j2 nn,nn]
 have q:log b+log n-s*log 2<=-43/100*log n:=by
   linarith only[h,v,aW z l,hI,a.big]
 linarith only[h,bj q g,aW (iV c) nn,aW p nn,aW j2 nn,nn]
lemma VT(h:bs n b x)(a:VH G)(l:Separate G)
 (q:k<=b)(w:b<=k+1)(v:V∈G)(r:#V<=k)
 (e:∀U∈S,#U=k∧4*k<5*#(U∩V)∧#(U∩V)<k)
 {y:Ml}(o:-997/1000<=y∨-199/100<=y∧∀U∈S,#(U∩V)+1<k):
 (∑U∈S,p (aA G) U)<=b*bE n y:=by
 have i U (m:U∈S):#(U∩V)∈range k:=S4 (e U m).2.2;rw[<-hH (g:=λ U=>#(U∩V)) i];refine lt (aE (g:=λ _=>bE n y) ?_) ?_
 ·intro t m
  let T:=S.filter λ U=>#(U∩V)=t;rcases T.eq_empty_or_nonempty with z|⟨U,p'⟩
  ·rw[show S.filter (λ U=>#(U∩V)=t)=∅ from z,WM];unfold bE;positivity
  obtain⟨j,f⟩:=jb p';obtain⟨s,y1,y2⟩:=e U j;rw[f] at y1 y2;let W:=(2:Ml)^(-(((k:Ml)-t)*(t-1101:Ml)));refine lt (b:=(∑_∈T,W)) (aE ?_) ?_
  ·intro A m
   obtain⟨z,b0⟩:=jb m;have d:=VL a l v (e A z).1;rw[b0] at d;rw[p,cI,Lw,eZ,<-fH,<-kz Hd1];exact Wp (by norm_num) (neg_le_neg d)
  rw[qS,aD];have p:=UB (S:=T) (t:=t) (by have:=(bw h).2.1;omega:0<b)
   (r.trans q) w (λ A m=>⟨(e _ (jb m).1).1,(jb m).2⟩)
  refine(aW p (show 0<=W by unfold W;positivity)).trans ?_
  have g:72/100*(b:Ml)-1102<=(t:Ml)-1101:=by
    linarith only[show 4*(b:Ml)<=5*t+4 by exact_mod_cast (show 4*b<=5*t+4 by omega),YN (α:=Ml) b]
  rcases o with o|⟨o,d⟩
  ·exact decay h lf g w (show t+1<=k by omega) (by decide) (by norm_num;linarith)
  exact decay h lf g w (show t+2<=k by have:=d U j;omega) (by decide) (by norm_num;linarith)
 rw[qS,aD,YJ];exact aW (Zh q) (by unfold bE;positivity)
lemma VUon(h:bs n b x)(hr:85*n<=100*#R)(sub:S⊆R.powersetCard k)(a:VH G)(l:Separate G)(g:Gd G (1101*b))
 (q:k<=b)(w:b<=k+1)(r:∀V∈G,#V<=k)(y:aG n->Ml)
 (e:∀U∈S,#U=k∧1<hit G U∧U∉G)
 (o:∀V∈G,-997/1000<=y V∨-199/100<=y V∧∀U∈S,#(U∩V)+1<k):
 (∑U∈S,p (aA G) U)<=b*(nu #R k*bE n (-199/100))+∑V∈G,b*bE n (y V):=by
 let M:=λ U:aG n=>∀V∈G,5*#(U∩V)<=4*k;rw[<-gi S M];refine aa (VR h hr ((aJ ..).trans sub) a l g q λ U m=>?_) ?_
 ·obtain⟨s,t⟩:=jb m
  exact⟨(e U s).1,(e U s).2.1,t⟩
 let T:=λ V:aG n=>S.filter λ U=>4*k<5*#(U∩V);have f U (m:U∈S.filter (λ U=>¬M U)):∃V∈G,U∈T V:=by
  obtain⟨s,t⟩:=jb m;unfold M at t
  push Not at t
  obtain⟨V,v,u⟩:=t;exact⟨V,v,kb ⟨s,u⟩⟩
 refine(VQ f (p0 _)).trans (aE λ V v=>VT h a l q w v (r V v) ?_ ?_)
 ·intro U u
  obtain⟨s,t⟩:=jb u;obtain⟨d,_,j⟩:=e U s;refine⟨d,t,jI λ m=>j ?_⟩;have z:U∩V=V:=aL cO ((r V v).trans m);have p:U∩V=U:=aL aN (d.le.trans m);rwa[<-p,z]
 exact(o V v).imp_right λ p=>⟨p.1,λ U u=>p.2 U (jb u).1⟩
lemma VU(h:bs n b x)(a:VH G)(l:Separate G)(g:Gd G (1101*b))
 (q:k<=b)(w:b<=k+1)(r:∀V∈G,#V<=k)(y:aG n->Ml)
 (e:∀U∈S,#U=k∧1<hit G U∧U∉G)
 (o:∀V∈G,-997/1000<=y V∨-199/100<=y V∧∀U∈S,#(U∩V)+1<k):
 (∑U∈S,p (aA G) U)<=b*(nu n k*bE n (-199/100))+∑V∈G,b*bE n (y V):=by
 have s:S⊆(univ:aG n).powersetCard k:=λ _ i=>kc ⟨bT _,(e _ i).1⟩
 have m:=VUon h (R:=univ) (by rw[bB];omega) s a l g q w r y e o
 rw[bB] at m;exact m
lemma VV(h:bs n b x)(u:x<=996/1000):
 nu n b*Ln n b<=1/100000000∧(n:Ml)*b*bE n (-11/10)<=1/100000000:=by
 exact⟨((Bp h u).mul (tailRate h)).tiny h (by norm_num),
  (((Be h).mul (Dg h)).mul (monomial h (-11/10))).tiny h (by norm_num)⟩
def VW(b:Mm)(P:Lf n):=P.filter λ V=>#V=b-1
set_option maxHeartbeats 800000 in
lemma VX(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (d:ev P)(m:gR H P)(w:∀V∈P,#V<=b-1)(p1:#P<=n)
 (e:∀U∈S,U∈gY b H∧0<hit (H∪P) U∧∀V∈VW b P,¬V⊆U):
 (∑U∈S,p (aA (H∪P)) U)<=1/1000000:=by
 let G:=H∪P;have f U (i:U∈S):#U=b:=(jc (ja (e U i).1).1).2;obtain⟨t,l⟩:=VI a d m;have g:=VG a d (λ V v=>(w V v).trans (cJ _ _));obtain⟨nn,hb,_⟩:=bw h;obtain⟨j,j'⟩:=VV h u;have z:0<=nu n b:=by unfold nu;positivity
 have r:0<=Ln n b:=by unfold Ln bE;positivity
 rw[<-gi S (λ U=>hit G U<=1)];refine lt (b:=2*(nu n b*Ln n b)+4/100000000) (aa ?_ ?_) (by linarith)
 ·let T:=S.filter λ U=>hit G U<=1
  have s:T⊆d8 G univ b (cS 1 2+1):=by
   intro U i;obtain⟨y,o⟩:=jb i;refine kb ⟨(ja (e U y).1).1,?_⟩;have v:0<#(aI U∩aA G):=by exact_mod_cast
    (show(0:Ml)<(#(aI U∩aA G):Ml) from(e U y).2.1)
   simpa using v
  refine lt (b:=∑_∈T,cx b*2) (aE ?_) ?_
  ·intro U i
   obtain⟨y,o⟩:=jb i;rw[VK G (f U y)];exact bj (by simpa using jv Hd2 o) (cE b).le
  rw[qS,aD];have v:=(Zh (aC s)).trans (VO h g lf lf)
  rw[jO] at v;refine(aW v (by unfold cx;positivity)).trans ?_
  have y:bE n (-99998/100000)<=Ln n b:=
   (jv (show(1:Ml)<=n by linarith) (by norm_num:-99998/100000<=(-997/1000:Ml))).trans
   (Xo (by positivity) (by exact_mod_cast (show 1<=b by omega)))
  unfold nu at z ⊢;unfold cx;linarith only[bj y z]
 let y:=λ V=>if V∈H then (-997/1000:Ml) else -11/10;have k:=(show b*(nu n b*bE n (-199/100))<=nu n b*Ln n b by
  unfold Ln;rw[dZ];exact bj (bj (jv (by linarith:(1:Ml)<=n) (by norm_num)) (YN _)) z)
 refine lt (VU h t l g lf (mQ b) ?_ y ?_ ?_) ?_
 ·intro V v
  rcases je v with a'|a'
  ·exact(a.2.1 V a').1.le
  exact(w V a').trans (cJ _ _)
 ·intro U i
  obtain⟨s,c⟩:=jb i;refine⟨f U s,jI c,λ z=>?_⟩;have j:=w U ((je z).resolve_left (ja (e U s).1).2);rw[f U s] at j;omega
 ·intro V v
  unfold y;split
  ·exact Or.inl lf
  next m'=>
   have l:=(je v).resolve_left m';refine Or.inr ⟨by norm_num,λ U i=>jI λ g=>?_⟩;have b':=w V l;have d':=aC (show U∩V⊆V from cO);have q:U∩V=V:=aL cO (by omega)
   exact(e U (jb i).1).2.2 V (kb ⟨l,by omega⟩)
    (by rw[<-q];exact aN)
 have r':0<=(b:Ml)*bE n (-11/10):=by unfold bE;positivity
 have x':(∑V∈G,b*bE n (y V))<=(∑_∈H,Ln n b)+∑_∈P,b*bE n (-11/10):=by
  rw[<-io (show H⊆G from fK),kV];refine aa (aE λ V v=>by simp[y,v,Ln]) ?_
  refine lt (b:=∑_∈G\H,b*bE n (-11/10)) (aE λ V v=>?_) ?_
  ·simp[y,(ja v).2]
  exact ao (λ V v=>(je (ja v).1).resolve_left
   (ja v).2) (λ _ _ _=>r')
 simp only[qS,aD] at x';linarith only[x',k,j,j',aW a.1 r,aW (show(#P:Ml)<=n by exact_mod_cast p1) r']
lemma tL(h:bs n b x)(u:x<=996/1000)(a:Ll n b H):
 (∑U∈gY b H,(p (aA H) U-cx b))<=1/10000:=by
 let S:=(gY b H).filter λ U=>0<hit H U;have v:=VX (P:=∅) (S:=S) h u a (by simp[ev]) (by simp[gR,fz]) (by simp) (by simp)
  (λ U i=>by simpa[VW] using jb i)
 rw[Vb] at v;rw[<-gi (gY b H) (λ U=>0<hit H U)];have r:(∑U∈S,(p (aA H) U-cx b))<=1/1000000:=
  (aE λ U (_:U∈S)=>eD (p (aA H) U) (cE b).le).trans v
 refine(aa r (WV ?_)).trans (by norm_num)
 intro U i;obtain⟨s,t⟩:=jb i;rw[VK H (jc (ja s).1).2,le_antisymm (Xr t) (oY H U)];simp
variable {A:aG n}
lemma piercing (hn:0<n)(dj:ev P)(L:Lf n)(M:aG n)(sub:L⊆P)
 (p:∀U∈L,∃v∈M,v∈U):#L<=#M:=by
  let _:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  choose! v u o using p
  refine lI v (λ _ h=>u _ h) λ U a V b h=>?_;by_contra ne;exact Zc (dj (sub a) (sub b) ne) (o U a) (by rw[h];exact o V b)
def VZ(b:Mm)(H P:Lf n):=(VW b P).filter λ V=>V⊆cC H
def Ua(b:Mm)(V:aG n):=(gU n b).filter λ U=>V⊆U
def Ub(b:Mm)(H P:Lf n):=(VZ b H P).biUnion (Ua b)
lemma Uc(hb:4<=b)(g:ev P)(v:V∈VZ b H P)(u:U∈Ua b V):
 U∈gY b H∧U∉O5 b (H∪P) univ∧p (aA (H∪P)) U=1/Lw (b-1):=by
 obtain⟨w,r⟩:=jb v;obtain⟨m,c⟩:=jb w;obtain⟨i,s⟩:=jb u;have e:#U=b:=(jc i).2;have f W (h:W∈H):M8 V W:=Zd λ a x y=>
  (ja (r x)).2 (Zb ⟨_,h,y⟩)
 have b':b-1>=2:=by omega
 obtain⟨D,t⟩:=Ze (show 0<#(aI V) by rw[aI,aP,c];exact fF b')
 have y:aI V⊆aA (H∪P):=gQ aI (cF _ m);refine⟨ka ⟨i,λ j=>?_⟩,λ j=>Zc (jb j).2
  (pm s t) (y t),?_⟩
 ·obtain⟨a,l⟩:=Ze (show 0<#V by omega)
  exact Zc (f _ j) l (s l)
 have d:aA (H∪P)∩aI U=aI V:=by
  refine Yi ?_ (WH y (pm s));intro E k;obtain⟨o,p⟩:=jd k;obtain⟨B,q,l⟩:=Za o;have r:¬M8 V B:=by
   intro a;have z:=aC (show V∪E⊆U from mN s (jc p).1);rw[cQ (a.mono_right (jc l).1),
    (jc p).2] at z
   omega
  rcases je q with j|j
  ·exact(r (f _ j)).elim
  rwa[show V=B from by by_contra ne;exact r (g m j ne)]
 have o:(LA (aA (H∪P)) U).card=b-1:=by
  rw[LA,kH,d,aI,aI,aP,aP,e,c]
  have y:=Nat.choose_succ_succ (b-1) 1;rw[show(b-1).succ=b by omega,Nat.choose_one_right,show Nat.succ 1=2 by rfl] at y
  omega
 rw[p,cI,o]
lemma starCount(hb:4<=b)(g:ev P)(a:∀V∈P,#V=b-1):
 (P.biUnion (Ua b)).card=#P*(n-(b-1)):=by
 have e:(P:Set (aG n)).PairwiseDisjoint (Ua b):=by
  intro V v W w ne;have d:=g v w ne;refine Zd λ U u m=>?_;have z:=aC (mN (jb u).2 (jb m).2);rw[cQ d,a V v,a W w,(jc (jb u).1).2] at z;omega
 rw[iC e];have q V (v:V∈P):#(Ua b V)=n-(b-1):=by
  unfold Ua gU;rw[i9 (bT V) (by rw[a V v];omega),a V v,bB,
   show b-(b-1)=1 by omega];simp
 rw[aX rfl q,qS,smul_eq_mul]
lemma Ue(h:bs n b x)(u:x<=996/1000):
 (b:Ml)*nu n b*Ln n b<=1/100000000∧
 (n:Ml)*(1/Lw (b-1))<=Ln n b∧(n:Ml)*Ln n b^2<=1/100000000:=by
 refine⟨(((Dg h).mul (Bp h u)).mul (tailRate h)).tiny h (by norm_num),?_,
   ((Be h).mul (tailRate h).sq).tiny h (by norm_num)⟩
 have f:sc n (-9970)<=Ln n b:=by
   rw[Ln,show sc n (-9970)=bE n (-997/1000) by unfold sc bE;norm_num]
   exact le_mul_of_one_le_left (by unfold bE;positivity) (by linarith[Ba h])
 exact (((Be h).mul (Ak h)).to (by norm_num : (10000:Ml)+ -19998<=-9970)).ub.trans f
def Uf(b:Mm)(H P:Lf n):=O5 b (H∪P) univ∪Ub b H P
lemma missed(h:bs n b x)(a:Ll n b H)(g:ev P):
 (#((VW b P).filter λ V=>¬V⊆cC H):Ml)<=2*b*nu n b:=by
 have t:=piercing (by exact_mod_cast g5 h) g ((VW b P).filter λ V=>¬V⊆cC H) (fz H)
   ((aJ ..).trans (aJ ..)) (by
     intro U u;obtain⟨v,i,l⟩:=Finset.not_subset.mp (jb u).2
     exact⟨v,by_contra λ s=>l (ka ⟨hR _,s⟩),i⟩)
 exact (Zh t).trans ((ZS a (Subset.refl H)).trans (by linarith only[aW a.1 (YN b)]))
lemma Ug(h:bs n b x)(u:x<=996/1000)(g:ev P)
 (a:Ll n b H)(w:∀V∈P,#V<=b-1)(m:gR H P)(j:#P<=n):
 Uf b H P⊆gY b H∧
 (∑U∈gY b H\Uf b H P,p (aA (H∪P)) U)<=1/100000:=by
 let G:=H∪P;have hb:=g4 h;have s U (i:U∈Ub b H P):U∈gY b H:=by
  obtain⟨V,v,t⟩:=Za i;exact(Uc hb g v t).1
 constructor
 ·refine mN (λ U i=>?_) (λ U i=>s U i)
  obtain⟨r,d⟩:=jb i;refine ka ⟨r,λ m=>?_⟩;have x:aI U⊆aA G:=gQ aI (dG _ m);obtain⟨E,e⟩:=Ze (show 0<#(aI U) by
   rw[aI,aP,(jc r).2];exact fF (by omega))
  exact Zc d e (x e)
 let S:=gY b H\Uf b H P;let D:=λ U:aG n=>∀V∈VW b P,¬V⊆U;rw[<-gi S D];refine lt (b:=1/1000000+2/100000000) (aa (VX h u a g m w j ?_) ?_) (by norm_num)
 ·intro U i
  obtain⟨i,k⟩:=jb i;obtain⟨t,p⟩:=ja i;refine⟨t,?_,k⟩;have l:¬M8 (aI U) (aA G):=λ d=>p (dG _
   (kb ⟨(ja t).1,d⟩))
  exact Zj (Zf (show(aI U∩aA G).Nonempty by obtain⟨E,m,n⟩:=ZA l;exact⟨_,kd ⟨m,n⟩⟩))
 let B:=(VW b P).filter λ V=>¬V⊆cC H;let T:=λ V=>(gY b H).filter λ U=>V⊆U;have f U (i:U∈S.filter (λ U=>¬D U)):∃V∈B,U∈T V:=by
  obtain⟨i,l⟩:=jb i;obtain⟨t,k⟩:=ja i;unfold D at l
  push Not at l
  obtain⟨V,v,e⟩:=l;exact⟨V,kb ⟨v,λ x=>k (cF _ (Zb
   ⟨V,kb ⟨v,x⟩,kb ⟨(ja t).1,e⟩⟩))⟩,
   kb ⟨t,e⟩⟩
 have l:(#B:Ml)<=2*b*nu n b:=missed h a g
 obtain⟨i,r⟩:=VI a g m;refine(VQ f (p0 _)).trans (lt (aE (g:=λ _=>Ln n b) ?_) ?_)
 ·intro V v
  obtain⟨p,c⟩:=jb (jb v).1;refine VT h i r lf (mQ b) (cF _ p) (by omega) ?_ (Or.inl lf)
  intro U u;obtain⟨t,x⟩:=jb u;rw[ZN x,c];have y:=(jc (ja t).1).2;have b1:6<=b:=by exact_mod_cast (show(6:Ml)<=b by linarith[h.bL.1,(dN h.big).1])
  omega
 rw[qS,aD];linarith only[aW l (show 0<=Ln n b by unfold Ln bE;positivity),(Ue h u).1]
lemma Uh(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)(g:ev P)
 (w:∀V∈P,#V<=b-1):
 nu n b-1/100000000<=#(O5 b (H∪P) univ)*cx b:=by
 let G:=H∪P;have f:gU n b\O5 b G univ⊆d8 G univ b (cS 1 2+1):=by
  intro U i;obtain⟨s,j⟩:=ja i;have l:¬M8 (aI U) (aA G):=λ d=>j (kb ⟨s,d⟩);exact kb ⟨s,by simpa using Zf (show(aI U∩aA G).Nonempty by obtain⟨E,m,n⟩:=ZA l;exact⟨_,kd ⟨m,n⟩⟩)⟩
 have e:=(Zh (aC f)).trans (VO h
  (VG a g (λ V v=>(w V v).trans (cJ _ _))) lf lf
   )
 rw[dV (show O5 b G univ⊆gU n b from aJ _ _),
  gX (aC (show O5 b G univ⊆gU n b from aJ _ _)),jO] at e
 have y:bE n (-99998/100000)<=Ln n b:=
  (jv (show(1:Ml)<=n by linarith[(bw h).1]) (by norm_num:-99998/100000<=(-997/1000:Ml))).trans
  (Xo (by positivity) (by linarith[h.bL.1,(dN h.big).1]))
 have r:=aW e (cE b).le;rw[nI,μeq,ik] at r;change nu n b-_<=nu n b*_ at r;linarith only[r,(VV h u).1,bj y (show 0<=nu n b by unfold nu;positivity)]
set_option maxHeartbeats 1200000 in
lemma Ui(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)(g:ev P)
 (w:∀V∈P,#V<=b-1)(m:gR H P)(j:#P<=n)
 {W:aG n->Ml}(l:∀U∈gY b H,W U=1):
 let E:=nu n b+#(VW b P)*(n:Ml)/Lw (b-1);let F:=aA (H∪P)
 Uf b H P⊆gY b H∧E-1/10000<=VB W F (Uf b H P) 0∧
 VB W F (gY b H) 2<=E+1/10000:=by
 intro E F;let S:=O5 b (H∪P) univ;let T:=Ub b H P;let U:=Uf b H P;let c:=b-1;let y:=1/Lw c;let μ:=nu n b;let δ:=Ln n b;have hb:=g4 h;obtain⟨s,r⟩:=Ug h u g a w m j;have k:M8 S T:=by
  refine Zd λ i a b=>?_;obtain⟨V,v,t⟩:=Za b;exact(Uc hb g v t).2.1 a
 have v (i) (t:i∈S):p F i=cx b:=by
  obtain⟨x,z⟩:=jb t;rw[p,fS (jc x).2,LA,cj z]
 have z (i) (t:i∈T):p F i=y:=by
  obtain⟨V,v,t⟩:=Za t;exact(Uc hb g v t).2.2
 have o (t:Ml):VB W F U t=#S*(cx b+t*cx b^2)+#T*(y+t*y^2):=by
  unfold VB U Uf;rw[kX k,aX (s₁:=S) (g:=λ _=>cx b+t*cx b^2) rfl
   (λ i h=>by rw[l i (s (dG _ h)),Wc,v i h]),
   aX (s₁:=T) (g:=λ _=>y+t*y^2) rfl
   (λ i h=>by rw[l i (s (cF _ h)),Wc,z i h]),
   qS,qS,aD,aD]
 have f:(#S:Ml)*cx b<=μ:=by
  unfold μ;rw[<-μeq];exact aW (Zh (jG ..)) (cE b).le
 have f':(#S:Ml)*cx b^2<=1/100000000:=by
  linarith only[aW f (cE b).le,bj (p7 h u).1
   (show 0<=μ by unfold μ nu;positivity),(VV h u).1]
 let M:=#(VW b P);let R:=#(VZ b H P);have le:R<=M:=jG ..;have mn:M<=n:=(jG ..).trans j;have yp:0<=y:=by unfold y Lw;positivity
 have t:(#T:Ml)=R*((n:Ml)-c):=by
  rw[show T=(VZ b H P).biUnion (Ua b) from rfl,
   starCount (P:=VZ b H P) hb (λ _ i _ j=>g (jb (jb i).1).1 (jb (jb j).1).1) (λ _ i=>(jb (jb i).1).2),ku,gX (by
   have: b<=n:=by exact_mod_cast (show(b:Ml)<=n by linarith[(bw h).2.2.1,YN (α:=Ml) b])
   omega)]
 have j':(#T:Ml)<=M*(n:Ml):=by
  rw[t];linarith only[aW (show(R:Ml)<=M from Zh le) (YN n),
   ak (YN (α:=Ml) R) (YN c)]
 obtain⟨i,ty,y'⟩:=Ue h u;have t2:(#T:Ml)*y^2<=1/100000000:=by
  have q:(n:Ml)*y<=δ:=ty;have e:1<=(n:Ml):=by linarith[(bw h).1]
  linarith only[y',kI (show 0<=(n:Ml)*y by positivity) q 2,aW e (bH δ),
   aW j' (bH y),aW (show(M:Ml)<=n from Zh mn)
    (show 0<=(n:Ml)*y^2 by positivity)]
 have p2:(M:Ml)-R<=2*b*μ:=by
  have l:=bZ (Nat.cast:Mm->Ml) (jJ (s:=VW b P) (λ V=>V⊆cC H));rw[dI] at l
  unfold M R VZ μ;linarith only[l,missed h a g]
 have t1: (M:Ml)*n*y-#T*y<=3/100000000:=by
  rw[t];have d:0<=δ:=by unfold δ Ln bE;positivity
  have n1:1<=μ:=(bw h).2.2.2.2.1;have q:(n:Ml)*y<=δ:=ty;linarith only[i,aW p2 d,bj q (ZH (show(R:Ml)<=M from Zh le)),
   aW (show(R:Ml)<=n from Zh (le.trans mn)) (show 0<=(c:Ml)*y by positivity),
   bj q (YN c),aW (show(c:Ml)<=b from Zh (cJ _ _)) d,
   aW n1 (show 0<=(b:Ml)*δ by positivity)]
 change U⊆_∧_<=VB W F U 0∧_;unfold E;rw[div_eq_mul_one_div,o];refine⟨s,by linarith only[t1,Uh h u a g w],?_⟩
 have b':VB W F (gY b H\U) 2<=3*(1/100000:Ml):=by
  refine lt ?_ (bj r (by norm_num))
  rw[XV];refine aE λ i v=>?_;have q:p F i<=1:=by unfold p cI Lw;exact div_le_one_of_le₀ (po (by norm_num)) (by positivity)
  rw[l _ (ja v).1,Wc];linarith only[bj q (p0 F i)]
 have h':VB W F (gY b H) 2=VB W F (gY b H\U) 2+VB W F U 2:=(io s).symm;rw[h',o];linarith only[b',t2,f',f,aW j' yp]
variable {r:fB}
lemma Uk(s:U⊆cC H)(P:Lf n):p (aA (H∪P)) U=p (aA P) U:=by
 have e:M8 (aI U) (aA H):=by
  refine Zd λ E y z=>?_;obtain⟨V,v,h⟩:=Za z;obtain⟨a,i⟩:=Ze (show 0<#E by rw[(jc y).2];decide)
  exact(ja (s ((jc y).1 i))).2 (Zb
   ⟨V,v,(jc h).1 i⟩)
 have k:LA (aA (H∪P)) U=LA (aA P) U:=by
  unfold LA aA;rw[bX,show aI U\(H.biUnion aI∪P.biUnion aI)=(aI U\aA H)\aA P by
   ext;simp only[aA,ag,bF];tauto,cj e]
  rfl
 rw[p,k,p]
lemma Ul(h:bs n b x):
 (b:Ml)^6*bE n (-1/750)<=1/100000000∧(n:Ml)*(b:Ml)^2*cx (b-1)<=1/100000000:=by
 have y:cx (b-1)<=1/Lw (b-1):=by
  rw[cx,rpow_neg Hd1,<-eZ]
  apply bV (by unfold Lw;positivity);unfold Lw;rw[<-fH];apply jv Hd2
  unfold d;rw[cG,gX (by have:=(bw h).2.1;omega),no];nlinarith[Ba h]
 exact⟨sixSmall h,(((Be h).mul (Dg h).sq).mul ((Ak h).sub (cE _).le y)).tiny h (by norm_num)⟩
def Um(b:Mm)(H P:Lf n):=(B b H\P).filter λ U=>1<hit P U
lemma Un(h:bs n b x)(g:ev P)(w:∀V∈P,#V<=b-1)(j:#P<=n)
 {β:Ml}(a:0<=β)(m:β*nu n (b-1)<=4*n)(q:β*nu n b<=8*b^2):
 β*(∑U∈Um b H P,p (aA P) U)<=1/1000000:=by
 have d:Ll n b (∅:Lf n):=by simp[Ll];unfold nu;positivity
 obtain⟨i,l⟩:=VI d g (by simp[gR,fz])
 have s:=VG d g (λ V v=>(w V v).trans (cJ _ _));rw[empty_union] at i l s;have z:=(bw h).2.1;have t:=VU (S:=Um b H P) h i l s (cJ b 1) (by omega) w
  (λ _=>-997/1000) (λ U u=>by
   obtain⟨x,y⟩:=jb u;obtain⟨r,p⟩:=ja x;exact⟨(jc r).2,y,p⟩) (λ _ _=>Or.inl lf)
 rw[qS,aD] at t;refine(bj t a).trans ?_;rw[eV,dZ β (b:Ml),<-aT β,<-aT β]
 have y:Bd n (β*nu n b) 3:=
  (((cn h (a:=8) (by norm_num) (by norm_num)).mul (Dg h).sq).to (by norm_num)).sub
   (by unfold nu;positivity) q
 have v:Bd n (β*nu n (b-1)) (1+10000):=
  ((cn h (a:=4) (by norm_num) (by norm_num)).mul (Be h)).sub (by unfold nu;positivity) m
 refine lt (b:=1/100000000+1/100000000) (aa ?_ ?_) (by norm_num)
 ·exact ((Dg h).mul (v.mul (monomial h (-199/100)))).tiny h (by norm_num)
 exact (((extractRate h a y).mul ((Be h).sub (YN _) (Zh j))).mul (tailRate h)).tiny h (by norm_num)
def Uo(b:Mm)(H P:Lf n):=(B b H\P).filter λ U=>hit P U<=1
def Uq(b:Mm)(H P:Lf n):=Uo b H P∪VZ b H P
set_option maxHeartbeats 1400000 in
lemma Ur(h:bs n b x)(g:ev P)(w:∀V∈P,#V<=b-1)(j:#P<=n)
 {β:Ml}(a:0<=β)(z:β<=1)(m:β*nu n (b-1)<=4*n)(q:β*nu n b<=8*b^2)
 (l:β^2*#(VW b P)<=4/100000)
 {W:aG n->Ml}(v:∀U∈B b H,W U=β)
 (p':0<d #(cC H)):
 let c:=b-1;let R:=cC H;let Z:=β*nu #R c*(1+d c*(hit P R/d #R));let F:=aA (H∪P);let Y:=Z+β*#(VZ b H P)
 Z<=4*n -> Uq b H P⊆B b H∧Y-1/10000<=VB W F (Uq b H P) 0∧
 VB W F (B b H) 2<=Y+1/10000:=by
 intro c R Z F Y b';let J:=VZ b H P;let D:=Um b H P;let T:=Uo b H P;have k:J=B b H∩P:=by
  ext U;simp only[J,VZ,VW,B,aR,ac,ah];tauto
 have jt:J⊆P:=k.symm ▸ cO;have jt':J⊆B b H:=k.symm ▸ aN;have ts:T⊆B b H:=(aJ _ _).trans ss;have ds:D⊆B b H:=(aJ _ _).trans ss;have e:T∪D=B b H\P:=by
  ext U;simp only[T,D,Uo,Um,bF,ac];grind
 have f:M8 T D:=Zd λ U i m=>
  (not_lt_of_ge (jb i).2) (jb m).2
 have o:M8 (T∪D) J:=by rw[e];exact Zd λ U i m=>(ja i).2 (jt m)
 have pz:T∪D∪J=B b H:=by rw[e,k,sdiff_union_inter]
 have hb:(1:Ml)<=b:=by linarith[h.bL.1,(dN h.big).1]
 let A:=cx c;have ap:0<=A:=(cE c).le;let X:=λ U=>β*(A*pay P 1 U);have y:(∑U∈T,X U)+(∑U∈D,X U)+(∑U∈J,X U)=Z:=by
  rw[<-kX f,<-kX o,pz];unfold X pay;simp only[<-XV,aH,Wc,qS,aD,XQ,B];rw[oG P _ _ p',aP];unfold Z R nu c A cx;ring
 have e1 U (i:U∈B b H):X U<=β*p (aA P) U:=by
  rw[VK P (jc i).2];apply bj _ a;apply bj _ ap;unfold pay hit;rw[fH];simpa[kV,cY,show(1:Ml)+1=2 by norm_num] using XZ (by norm_num:(-2:Ml)<=1) #(aI U∩aA P)
 have e2 U (i:U∈T):β*p F U=X U∧X U<=2*A:=by
  obtain⟨s,b0⟩:=jc (ts i);rw[show F=aA (H∪P) from rfl,Uk s,VK P b0];have r:hit P U=0∨hit P U=1:=by
   have y:#(aI U∩aA P)<=1:=by exact_mod_cast
    (show(#(aI U∩aA P):Ml)<=1 from(jb i).2)
   unfold hit;exact_mod_cast (show #(aI U∩aA P)=0∨#(aI U∩aA P)=1 by omega)
  change β*(A*_)=_∧_;unfold X pay;rcases r with r|r<;>rw[r]<;>norm_num<;>linarith only[ap,aW z ap]
 have dj:(∑U∈D,X U)+(∑U∈J,X U)<=1/100000:=by
  refine lt (b:=1/1000000+2/100000000) (aa ?_ ?_) (by norm_num)
  ·refine lt (aE λ U i=>e1 U (ds i)) ?_
   rw[<-XV];exact Un h g w j a m q
  have q':(#J:Ml)<=n:=Zh ((aC jt).trans j);refine lt (aE (g:=λ _=>A*(2*(b:Ml)^2)) ?_) ?_
  ·intro U i
   have y:hit P U<=(b:Ml)^2:=by
    refine lt (Zh (aC aN)) ?_;rw[aI,aP];exact d6 (Zh ((w U (jt i)).trans (cJ _ _)))
   have o:=tE P U (show(0:Ml)<=1 by norm_num)
   refine(dQ (ak ap o) z).trans (bj ?_ ap);unfold pay;linarith only[y,show(1:Ml)<=(b:Ml)^2 from po hb]
  rw[qS,aD];linarith only[(Ul h).2,aW q' (ak ap (bH (b:Ml)))]
 have ti:(∑U∈T,X U)<=Z:=by
  have nn (U):0<=X U:=ak a (ak ap (tE _ _ zo));linarith only[y,WU (s:=J) (λ U _=>nn U),WU (s:=D) (λ U _=>nn U)]
 have jx t:VB W F J t=#J*(β+t*β^2):=by
  unfold VB;refine(aX rfl (g:=λ _=>β+t*β^2) ?_).trans (by rw[qS,aD])
  intro U i;have l:p F U=1:=by
   have e:LA F U=∅:=Zx (gQ aI
    (cF H (jt i)))
   simp[p,e,cI,Lw]
  rw[v U (jt' i),l,XQ]
 have ty (t:Ml):VB W F T t=∑U∈T,(X U+t*X U^2):=by
  apply aX rfl;intro U i;rw[v U (ts i),(e2 U i).1]
 refine⟨mN ts jt',?_,?_⟩
 ·rw[Uq,VB,kX (o.mono_left fK)]
  change _<=VB W F T 0+VB W F J 0;rw[ty,jx];simp only[eL,hO];unfold Y;linarith only[y,dj]
 have dt:VB W F D 2<=3/1000000:=by
  refine lt (b:=3*(β*(∑U∈D,p (aA P) U))) ?_
   (by linarith only[Un (H:=H) h g w j a m q])
  rw[XV,XV];refine aE λ U i=>?_;rw[v U (ds i),show F=aA (H∪P) from rfl,Uk (jc (ds i)).1];have y:p (aA P) U<=1:=by unfold p cI Lw;exact div_le_one_of_le₀ (po (by norm_num)) (by positivity)
  linarith only[bj (mul_le_one₀ z (p0 (aA P) U) y) (ak a (p0 (aA P) U))]
 have tt:VB W F T 2<=Z+16/100000000:=by
  rw[ty];refine(aE (g:=λ U=>X U+4*A*X U) ?_).trans ?_
  ·intro U i
   have q:=ak a (ak ap (tE P U zo));linarith only[bj (e2 U i).2 (show 0<=X U from q)]
  rw[aH,show(∑U∈T,4*A*X U)=4*A*(∑U∈T,X U) by rw[XV]]
  linarith only[ti,bj (ti.trans b') ap,(Ul h).2,
   aW (show(1:Ml)<=(b:Ml)^2 from po hb)
    (ak (YN n) ap)]
 have jj:(#J:Ml)<=#(VW b P):=Zh (jG ..);have pa:VB W F (B b H) 2=VB W F T 2+VB W F D 2+VB W F J 2:=by
  unfold VB;rw[<-pz,kX o,kX f]
 rw[pa,jx];unfold Y;linarith only[dt,tt,l,bj jj (bH β)]
set_option maxHeartbeats 1600000 in
lemma Us{m f F A t:Ml}{s:Mm}(h:bs n b x)
 (v:s<=n)(j:(n:Ml)-s<=2*b*n*bE n (-1/750))
 (p:0<=F)(r:F<=f)(w:f<=(n:Ml)*b)(i:f<=F+2*b^3*n*bE n (-1/750))
 (l:0<=A)(a:A<=t*m)(k:t*m<=2*n)
 (o:t*m<=A+16*b^2*n*bE n (-1/750)):
 let c:=b-1;let Y:=A*(1+d c*(F/d s))
 0<d s∧Y<=4*n∧|Y-(A+t*m*d c*f/d n)|<=1/10000:=by
 intro c Y;let z:=bE n (-1/750);let D:=d c;change (n:Ml)-s<=2*b*n*z at j;change t*m<=A+16*b^2*n*z at o;change f<=F+2*b^3*n*z at i;have z1:0<=z:=by unfold z bE;positivity
 have np:=g5 h;have bp:(1:Ml)<=b:=by linarith[h.bL.1,(dN h.big).1]
 have q:0<=D:=YN _;have u:D<=(b:Ml)^2:=d6 (Zh (cJ _ _));have s1 (k:Mm) (l:k<=6):(b:Ml)^k*z<=1/100000000:=(aW (fT bp l) z1).trans (Ul h).1;have s2:((n:Ml)^2)<=4*d n:=by rw[d,cG];nlinarith[(bw h).1]
 have nd:0<d n:=by nlinarith
 have sd:d s<=d n:=Zh (cH _ v);have g:d n-d s<=2*b*z*(n:Ml)^2:=by
  rw[d,d,cG,cG];have y:0<=(n:Ml)-s:=ZH (Zh v);linarith only[bH ((n:Ml)-s),aW j np.le,y]
 have sr:(n:Ml)^2<=8*d s:=by linarith only[s2,g,aW (s1 1 (by decide)) (bH (n:Ml)),bH (n:Ml)]
 have sp:0<d s:=by nlinarith
 let E:=t*m*D*f/d n;let X:=A*D*F/d s;have x0:0<=X:=by unfold X;positivity
 have xe:X*d s=A*D*F:=bI _ sp.ne';have ee:E*d n=t*m*D*f:=bI _ nd.ne';have te:0<=t*m:=l.trans a;have e0:E<=8*(b:Ml)^3:=by
  apply eG _ nd;linarith only[ee,aW s2 (show 0<=(b:Ml)^3 by positivity),bk
   (bk k u q (by positivity)) w (p.trans r) (by positivity)]
 have y1:X-E<=1/10000:=by
  apply eG _ sp;linarith only[xe,ee,aW sr (show(0:Ml)<=1 by norm_num),bk e0 g (ZH sd)
   (by positivity),aW (s1 4 (by decide)) (bH (n:Ml)),bH (n:Ml),
   bk (aW a q) r p (ak te q)]
 have y2:E-X<=1/10000:=by
  apply eG _ nd;have a1:t*m-A<=16*b^2*n*z:=by linarith only[o]
  have i1:f-F<=2*b^3*n*z:=by linarith only[i]
  linarith only[ee,xe,bj sd x0,s2,aW (s1 5 (by decide)) (bH (n:Ml)),
   bH (n:Ml),bk (bk a1 u q (by positivity)) w (p.trans r) (by positivity),
   bk (bk (a.trans k) u q (by positivity)) i1 (ZH r) (by positivity)]
 have zz:1<=(n:Ml)*z:=by
  unfold z bE;rw[cY,<-Wo np.ne'];exact He5 (by linarith[(bw h).1]) (by norm_num)
 have y:Y=A+X:=by unfold Y X D;ring
 refine⟨sp,?_,?_⟩
 ·linarith only[y,k,a,y1,e0,bj zz (show 0<=(b:Ml)^3 by positivity),
   aW (s1 3 (by decide)) np.le,(bw h).1]
 change |Y-(A+E)|<=_;exact He3.mpr ⟨by linarith only[y,y2],by linarith only[y,y1]⟩
def Ut(b:Mm)(H P:Lf n):=Uf b H P∪Uq b H P
end
section
variable {n b k j c t:Mm}{x w:Ml}{H P G S F:Lf n}{U V A B R:aG n}
def zZ(n:Mm):=bE n (-1/750)
lemma z0Z(n:Mm):0<=zZ n:=by unfold zZ bE;positivity
lemma Uu(U A B:aG n)(i:#(A∩B)<=2): #(U∩A)+#(U∩B)<=#(U∩(A∪B))+2:=by
 rw[Xl,<-cA];have:=(aC (eR (show U∩A⊆A from cO)
  (show U∩B⊆B from cO))).trans i
 omega
lemma Uv(U V:aG n):aI U∩aI V=aI (U∩V):=by
 ext;simp only[aI,ah,aR,gK];tauto
lemma Uw(U A B:aG n)(e:#U=k):
 p (aI A∪aI B) U<=cx k*2^(d #(U∩A)+d #(U∩B)):=by
 have h:=bZ (Nat.cast (R:=Ml)) (bO (aI U) (aI A∪aI B));rw[dI,Xl,Uv,Uv] at h;have a:(#(aI (U∩A)∪aI (U∩B)):Ml)<=d #(U∩A)+d #(U∩B):=by
  simpa[d,aI] using (aB (α:=Ml)).mpr (dK (aI (U∩A)) (aI (U∩B)))
 rw[show(#(aI U):Ml)=d k by simp[aI,d,e]] at h
 rw[p,cI,Lw,eZ,<-fH,<-kz Hd1,cx,
  <-hN Hd0]
 exact jv (by norm_num) (by unfold LA;linarith only[a,h])
lemma Ux(a:bs n b x)(hr:85*n<=100*#R)(s:#V<=2*b)(l:k<=b)(r:t<=b):
 (∑U∈R.powersetCard k,if t<=#(U∩V) then (1:Ml) else 0)<=
 ((R.powersetCard k).card:Ml)*bE n (-999/1000)^t:=by
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have zp:0<=bE n (-999/1000):=by unfold bE;positivity
 have w:((n+1-t:Mm):Ml)<=2*((R.card+1-t:Mm):Ml):=by
   exact_mod_cast (by omega:n+1-t<=2*(R.card+1-t))
 refine lL (R:=R) (t:=k) V (l:=t) (by omega) zp ?_
 have h:(#V:Ml)<=2*b:=by exact_mod_cast s
 linarith only[boundD a r,bj w zp,bH (b:Ml),bk h (Zh l) (YN _) (by positivity)]
def Uy(b t:Mm):=min ((t:Ml)^2*2) (4/10*(b:Ml)*(t+2))
lemma Uz(a:bs n b x){C y v z:Ml}
 (cp:0<C)(hC:log C<=log 4+v*log n)(k:z<=Uy b t)
 (r:v-3<=y)(e:v-999/1000*t+1/2000<=y):
 C*bE n (-999/1000)^t*2^z<=bE n y:=by
 have np:=g5 a;have p:0<=log 2:=by linarith only[gG]
 have h:=a.big;have nn:0<=log n:=by linarith
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
  hL,eX np,eX Hd0,eX np]
 have q:=Xv Hd6;by_cases g:(t:Ml)<=40
 ·have s:z<=3200:=k.trans ((gC _ _).trans (by nlinarith[YN (α:=Ml) t]))
  linarith only[h,hC,q,hI,aW s p,aW e nn]
 have s:z<=4/10*(b:Ml)*(t+2):=k.trans (eK _ _)
 linarith only[h,hC,q,aW s p,aW (VN a).2.1 (show 0<=(t:Ml)+2 by positivity),
  aW (iV g) nn,aW r nn]
set_option maxHeartbeats 900000 in
lemma UA(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)
 (y:#A<=b)(z:#B<=b)(p0:0<=w)(m:w*nu n k<=4*n)
 {d0:Ml}(h:-997/1000<=d0∨-199/100<=d0∧∀U∈S,3<=#(U∩(A∪B)))
 (e:∀U∈S,#U=k∧2<=#(U∩(A∪B))∧
  5*#(U∩A)<=4*k∧5*#(U∩B)<=4*k):
 (∑U∈S,w*p (aI A∪aI B) U)<=((b:Ml)+1)*bE n d0:=by
 let D:=A∪B;have v:#D<=2*b:=(dK _ _).trans (by omega)
 have f U (h:U∈S):#(U∩D)∈range (k+1):=S4 (mJ
  ((aC aN).trans_eq (e U h).1))
 rw[<-hH (g:=λ U=>#(U∩D)) f];refine lt (aE (g:=λ _=>bE n d0) ?_) ?_
 ·intro t ht
  have r:t<=k:=mL (S3 ht);let T:=S.filter λ U=>#(U∩D)=t;rcases T.eq_empty_or_nonempty with h0|⟨U,u⟩
  ·rw[show S.filter (λ U=>#(U∩D)=t)=∅ from h0,WM];unfold bE;positivity
  have zt:-997/1000<=d0∨-199/100<=d0∧3<=t:=h.imp_right λ p=>
   ⟨p.1,(p.2 _ (jb u).1).trans_eq (jb u).2⟩
  have g:2<=t:=((e _ (jb u).1).2.1.trans_eq (jb u).2);refine lt (b:=∑_∈T,w*(cx k*2^Uy b t)) (aE ?_) ?_
  ·intro X h
   obtain⟨o,j⟩:=jb h;obtain⟨s,_,a1,a2⟩:=e X o;apply bj _ p0;refine(Uw X A B s).trans (bj (jv (by norm_num) ?_) (cE _).le)
   have c:#(X∩A)+#(X∩B)<=t+2:=(Uu X A B i).trans (by rw[<-j])
   apply N7
   ·have d (Y:aG n) (hy:Y⊆D):d #(X∩Y)<=(t:Ml)^2:=
     d6 (Zh ((aC (eR Subset.rfl hy)).trans_eq j))
    linarith only[d A fK,d B gP]
   have h1:5*(#(X∩A):Ml)<=4*b:=by exact_mod_cast (show 5*#(X∩A)<=4*b by omega)
   have h2:5*(#(X∩B):Ml)<=4*b:=by exact_mod_cast (show 5*#(X∩B)<=4*b by omega)
   have h3:(#(X∩A):Ml)+#(X∩B)<=t+2:=by exact_mod_cast c
   rw[d,d,cG,cG];linarith only[aW h1 (YN #(X∩A)),aW h2 (YN #(X∩B)),
    aW h3 (YN b),YN (α:=Ml) #(X∩A),YN (α:=Ml) #(X∩B)]
  have s:T⊆(gU n k).filter λ U=>t<=#(U∩D):=λ U h=>
   kb ⟨kc ⟨bT _,(e _ (jb h).1).1⟩,(jb h).2.ge⟩
  have z:=Ux (R:=univ) a (by rw[bB];omega) v l (r.trans l);rw[jM,aP,bB] at z;have o:=(Zh (aC s)).trans z;rw[qS,aD];apply(aW o (by unfold cx;positivity)).trans
  have d:=Uz (t:=t) (C:=4*n) (v:=1) (y:=d0) (z:=Uy b t) a
   (by have:=g5 a;positivity) (by rw[fj (by norm_num) (g5 a).ne',Wc]) lf
   (by rcases zt with z|⟨z,_⟩ <;> linarith) (by
    rcases zt with z|⟨z,q⟩
    ·linarith[show (2:Ml)<=t by exact_mod_cast g]
    linarith[show (3:Ml)<=t by exact_mod_cast q])
  unfold nu at m;unfold cx;linarith only[aW m (show 0<=bE n (-999/1000)^t*2^Uy b t by unfold bE;positivity),d]
 rw[qS,aD,YJ,dI,no];exact aW (by gcongr) (by unfold bE;positivity)
lemma UC(a:bs n b x)(l:b<=k+1)(s:t<k)(v:4*k<5*t):
 ((b:Ml)*n)^(k-t)*(cx k*2^(d t+d (k-t+2)))<=bE n (-997/1000):=by
 have n0:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by have:=(bw a).2.1;omega)
 have g:72/100*(b:Ml)-1102<=(t:Ml)-1101:=by
   linarith only[show 4*(b:Ml)<=5*t+4 by exact_mod_cast (show 4*b<=5*t+4 by omega),n0]
 refine (bk (show ((b:Ml)*n)^(k-t)<=b*((b:Ml)*n)^(k-t) by
    simpa using aW n0 (show 0<=((b:Ml)*n)^(k-t) by positivity))
   ?_ (by unfold cx;positivity) (by positivity)).trans
    (decay a lf g l (show t+1<=k from s) (by decide) (by norm_num))
 rw[cx,<-hN Hd0]
 apply jv (by norm_num)
 rw[d,d,d,cG,cG,cG,dI,gX s.le];push_cast
 linarith only[show(t:Ml)+1<=k by exact_mod_cast s]
set_option maxHeartbeats 700000 in
lemma UD(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)(l':b<=k+1)
 (y:#A<=b)(p0:0<=w){δ:Ml}(m:w*bE n (-997/1000)<=δ)
 (e:∀U∈S,#U=k∧4*k<5*#(U∩A)∧(U⊆A->w<=δ)):
 (∑U∈S,w*p (aI A∪aI B) U)<=((b:Ml)+1)*((b:Ml)*δ):=by
 have f U (h:U∈S):#(U∩A)∈range (k+1):=S4 (mJ
  ((aC aN).trans_eq (e U h).1))
 have tz:0<=δ:=(ak p0 (by unfold bE;positivity)).trans m
 have bp:(1:Ml)<=b:=by linarith[a.bL.1,(dN a.big).1]
 rw[<-hH (g:=λ U=>#(U∩A)) f];refine lt (aE (g:=λ _=>(b:Ml)*δ) ?_) ?_
 ·intro t ht
  have r:t<=k:=mL (S3 ht);let T:=S.filter λ U=>#(U∩A)=t;rcases T.eq_empty_or_nonempty with h|⟨U,u⟩
  ·rw[show S.filter (λ U=>#(U∩A)=t)=∅ from h,WM];positivity
  obtain⟨o,j⟩:=jb u;obtain⟨s,v,d'⟩:=e U o;have c:=UB (S:=T) (show 0<b by have:=(bw a).2.1;omega) y l'
   (λ X h=>⟨(e _ (jb h).1).1,(jb h).2⟩)
  rcases r.eq_or_lt with r|r
  ·have h:U⊆A:=by
    have f:U∩A=U:=aL aN (by omega)
    rw[<-f];exact cO
   refine lt (b:=∑_∈T,w) (aE λ X _=>eT p0 ?_) ?_
   ·unfold p cI Lw
    exact(bV Vh (po (by norm_num))).trans (by norm_num)
   rw[r,nG,fY,XQ] at c;rw[qS,aD];exact(bk c (d' h) p0 (YN _)).trans_eq (by ring)
  rw[j] at v;have z:=cE k;refine lt (b:=∑_∈T,w*(cx k*2^(d t+d (k-t+2)))) (aE ?_) ?_
  ·intro X h
   obtain⟨u,f⟩:=jb h;have j:=(e X u).1;have q:=(Uu X A B i).trans (Nat.add_le_add_right
    ((aC aN).trans_eq j) 2)
   refine bj ((Uw X A B j).trans ?_) p0;rw[f];exact bj (jv (by norm_num) (add_le_add_right
    (Zh (cH 2 (show #(X∩B)<=k-t+2 by omega))) _)) z.le
  rw[qS,aD];refine(aW c (by positivity)).trans ?_
  linarith only[bj (UC a l' r v) (ak (YN b) p0),bj m (YN b)]
 rw[qS,aD,YJ,dI,no];exact aW (by gcongr) (by positivity)
variable {W:aG n->Ml}{h q:Ml}
lemma UE(F X:Lf n)(i:aG n)(u:0<=W i):0<=LD W F X i:=by
 unfold LD;split
 ·exact lf
 exact ak u (p0 ..)
lemma UF{X:Lf n}(u:LA (F∪X) U≠LA F U):
 ∃E∈aI U,E∈X:=by
 by_contra! v;apply u;ext E;simp only[LA,ag,bF];specialize v E;tauto
lemma UG(e:U∈O5 k G R):LA (aA G) U=aI U:=
 cj (jb e).2
lemma UH(e:U∈O5 k G R):#U=k:=(jc (jb e).1).2
lemma UI(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)(l':b<=k+1)
 (y:#A<=b)(z:#B<=b)(p0:0<=w)(m:w<=1)(v:w*nu n k<=4*n)
 (e:∀U∈S,U∈O5 k G R∧W U=w∧(U⊆A∨U⊆B->w<=4*b^2*zZ n)):
 bill W (aA G) (aI A∪aI B) S<=20*b^4*zZ n:=by
 let X:=aI A∪aI B;let F:=aA G;let T:=S.filter λ U=>LA (F∪X) U≠LA F U;have d:bill W F X S=∑U∈T,w*p X U:=by
  unfold bill T;rw[bv];refine aX rfl λ U u=>?_;have g:=UG (e U u).1;have h:LA (F∪X) U=LA F U\X:=by ext;simp[LA];tauto
  rw[g] at h;by_cases j:LA (F∪X) U=LA F U
  ·simp[LD,j]
  rw[LD,bA j,aZ j,(e U u).2.1,p,h];rfl
 have s U (u:U∈T):#U=k:=
  UH (e U (jb u).1).1
 have f U (u:U∈T):2<=#(U∩(A∪B)):=by
  obtain⟨E,j,o⟩:=UF (jb u).2;obtain⟨r,h⟩:=jc j;rw[<-h];apply aC (WH r _);rcases je o with g|g
  ·exact(jc g).1.trans fK
  exact(jc g).1.trans gP
 let L:=λ V:aG n=>λ U:aG n=>4*k<5*#(U∩V);let D:=T.filter λ U=>¬L A U;rw[d,<-gi T (L A),<-gi D (L B)];have t:=z0Z n;have p:(1:Ml)<=b:=by linarith[a.bL.1,(dN a.big).1]
 have m1:w*bE n (-997/1000)<=4*b^2*zZ n:=by
  have g:bE n (-997/1000)<=zZ n:=jv (by linarith[(bw a).1]) (by norm_num)
  linarith only[aW m (show 0<=bE n (-997/1000) by unfold bE;positivity),g,t,aW (po p (n:=2)) t]
 refine lt (aa (UD a i l l' y p0 m1 ?_)
  (aa (b:=((b:Ml)+1)*(b*(4*b^2*zZ n))) ?_ (UA a i l y z p0 v (d0:=-1/750) (Or.inl (by norm_num)) ?_))) ?_
 ·intro U u
  obtain⟨r,j⟩:=jb u;exact⟨s U r,j,λ h=>(e _ (jb r).1).2.2 (Or.inl h)⟩
 ·unfold X;rw[union_comm (aI A)]
  refine UD a (A:=B) (B:=A) (by rw[cU];exact i) l l' z p0 m1 ?_
  intro U u;obtain⟨r,j⟩:=jb u;have h:U∈T:=(jb r).1;exact⟨s U h,j,λ g=>(e _ (jb h).1).2.2 (Or.inr g)⟩
 ·intro U u
  obtain⟨r,j⟩:=jb u;obtain⟨h,v⟩:=jb r;exact⟨s U h,f U h,Xr v,Xr j⟩
 change _+(_+((b:Ml)+1)*zZ n)<=_;linarith only[aW (fT p (show 3<=4 by decide)) t,aW (fT p (show 1<=4 by decide)) t,
  aW (po p (n:=4)) t,t]
def UJ(b:Mm)(G:Lf n)(R:aG n):=
 O5 b G R∪O5 (b-1) G R∪aI univ
def UK(n b:Mm):=64*b^4*zZ n
lemma UM(a:h<=0)(u:0<=q)(b:Mm)(U:aG n):0<=LF b h q 1 U:=by
 unfold LF;simp only[Wc];split_ifs
 ·exact zo
 ·exact ZH (ZL a)
 exact ZH (ZL (ZF u))
structure UN(n b:Mm)(x h q:Ml):Prop where
 a:bs n b x
 u:x<=996/1000
 q0:0<=q
 q1:q<=4*b^2*zZ n
 q2:q*nu n (b-1)<=2*n
 h0:h<=0
 h1:-h<=8*b*zZ n
lemma UO(a:bs n b x):5<=b:=by
 exact_mod_cast (show(5:Ml)<=b by linarith[a.bL.1,(dN a.big).1])
set_option maxHeartbeats 1000000 in
lemma UP(a:UN n b x h q)(i:#(A∩B)<=2)
 (y:#A<=b)(z:#B<=b)
 (l:S⊆UJ b G R)(j:∀U∈S,#U=b->¬(U⊆A∨U⊆B)):
 bill (LF b h q 1) (aA G) (aI A∪aI B) S<=UK n b:=by
 let W:=LF (n:=n) b h q 1;let X:=aI A∪aI B;let F:=aA G;let D:=λ U:aG n=>#U=b;let T:=S.filter λ U=>¬D U;let L:=λ U:aG n=>#U=b-1;have hb:=UO a.a;have bp:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by omega)
 have cl U (u:U∈S):U∈O5 b G R∨U∈O5 (b-1) G R∨#U=2:=by
  rcases je (l u) with g|g
  ·exact(je g).imp_right Or.inl
  exact Or.inr (Or.inr (jc g).2)
 have p:=z0Z n;have l1:bill W F X (S.filter D)<=20*b^4*zZ n:=by
  refine UI (G:=G) (R:=R) (k:=b) (w:=1) a.a i lf (by omega) y z
   zo lf ?_ ?_
  ·have u:=jv (show(1:Ml)<=n by linarith[(bw a.a).1]) (show x<=1 by linarith[a.u])
   rw[Ws] at u;rw[a.a.mean,bE];linarith
  intro U u;obtain⟨g,d⟩:=jb u;change #U=b at d;refine⟨?_,by simp[W,LF,d],λ t=>(j _ g d t).elim⟩
  rcases cl U g with r|r|r
  ·exact r
  ·have:=UH r;omega
  omega
 let β:=1-exp (-q);have r:β<=q:=by unfold β;linarith only[fg (-q)]
 have l2:bill W F X (T.filter L)<=20*b^4*zZ n:=by
  refine UI (G:=G) (R:=R) (k:=b-1) (w:=β) a.a i (by omega) (by omega) y z
   (ZH (ZL (ZF a.q0)))
   (eD _ (iB _).le) ?_ ?_
  ·linarith only[aW r (show 0<=nu n (b-1) by unfold nu;positivity),a.q2,YN (α:=Ml) n]
  intro U u;obtain⟨g,d⟩:=jb u;change #U=b-1 at d;refine⟨?_,by simp[W,LF,d,show b-1≠b by omega,show b-1≠2 by omega,β],λ _=>r.trans a.q1⟩
  rcases cl U (jb g).1 with t|t|t
  ·have:=UH t;omega
  ·exact t
  omega
 have l3:bill W F X (T.filter λ U=>¬L U)<=16*b^3*zZ n:=by
  let α:=1-exp h;have v:0<=α:=ZH (ZL a.h0);have u:α<=8*b*zZ n:=by unfold α;linarith only[a.h1,fg h]
  refine lt (b:=∑U∈T with ¬L U,if U∈X then α else 0) (aE ?_) ?_
  ·intro U t
   obtain⟨g,d⟩:=jb t;obtain⟨f,o⟩:=jb g;have s:#U=2:=by
    rcases cl U f with j|j|j
    ·exact(o (UH j)).elim
    ·exact(d (UH j)).elim
    exact j
   unfold LD;split
   ·split<;>simp[v]
   next c=>
    obtain⟨E,e,b'⟩:=UF c;obtain⟨r,l⟩:=jc e;have j:U∈X:=(aL r (by omega)) ▸ b'
    rw[aZ j,show W U=α by simp[W,LF,s,show 2≠b by omega,α]]
    exact eT v ((bV Vh
     (po (by norm_num))).trans (by norm_num))
  rw[<-bv,qS,aD];have y':(#X:Ml)<=2*b^2:=by
   have e:=(aB (α:=Ml)).mpr (dK (aI A) (aI B));rw[dI,aI,aI,aP,aP] at e;unfold X aI;exact e.trans ((aa (d6 (x:=b) (Zh y)) (d6 (x:=b) (Zh z))).trans_eq (lE _).symm)
  exact(bk ((Zh (aC (show
   ((T.filter λ U=>¬L U).filter (·∈X))⊆X from λ _ m=>(jb m).2))).trans y')
   u v (by positivity)).trans_eq (by ring)
 have s:bill W F X S=bill W F X (S.filter D)+
  (bill W F X (T.filter L)+bill W F X (T.filter λ U=>¬L U)):=by
  unfold bill;rw[gi T L,gi S D]
 rw[s,UK];linarith only[l1,l2,l3,aW (fT bp (show 3<=4 by decide)) p,show 0<=(b:Ml)^4*zZ n by positivity]
def UQ(W:aG n->Ml)(F S:Lf n)(U V:aG n):=
 if U=V then (0:Ml) else tJ W F S U V
lemma UR(W:aG n->Ml)(F S:Lf n)(U V:aG n):
 UQ W F S U V=UQ W F S V U:=by simp[UQ,tJ,eq_comm,min_comm]
lemma US(a:h<=0)(p:0<=q)(b:Mm)(F S:Lf n)(U V:aG n):
 0<=UQ (LF b h q 1) F S U V:=by
 have v (U V:aG n):0<=lo (LF b h q 1) F S U V:=
  ak (ak (UM a p b U) (p0 ..)) (ak
   (ak (UM a p b V) (ZH (pd ..))) (fO ..))
 unfold UQ tJ;split
 ·exact lf
 exact N7 (v U V) (v V U)
lemma UT(a:UN n b x h q)(r:LA F U=aI U)(s:LA F V=aI V)
 (ne:U≠V)
 (l:bill (LF b h q 1) F (aI U∪aI V) ((S.erase U).erase V)<=UK n b):
 let W:=LF (n:=n) b h q 1
 (1-UK n b)*(W U*cx #U)*(W V*cx #V)*(2^d #(U∩V)-1)<=UQ W F S U V:=by
 intro W;have g (X Y:aG n) (r:LA F X=aI X) (s:LA F Y=aI Y)
  (l:bill W F (aI X∪aI Y) ((S.erase X).erase Y)<=UK n b):
  (1-UK n b)*(W X*cx #X)*(W Y*cx #Y)*(2^d #(X∩Y)-1)<=lo W F S X Y:=by
  have v:=bj ((iG l 1).trans (fy 0 _))
   (ak (ak (UM a.h0 a.q0 b X) (p0 F X))
    (ak (UM a.h0 a.q0 b Y) (ZH (pd F (aI X) Y))))
  change W X*p F X*(W Y*(p (F∪aI X) Y-p F Y))*_<=_ at v;rw[lo,bot,<-aT (W X*p F X)];apply lt _ v;rw[H0 s rfl,eo,cU Y,p,p,r,s,<-fS rfl,<-fS rfl];exact gN (by ring)
 rw[UQ,bA ne,tJ];refine N7 (g U V r s l) ?_;rw[ik _ (W U*cx #U),cU U];apply g V U s r;rwa[union_comm,erase_right_comm]
lemma UU(a:UN n b x h q)(u:#U<=b)(v:V⊆U):
 let S:=UJ b G R
 bill (LF b h q 1) (aA G) (aI U∪aI V) ((S.erase U).erase V)<=UK n b:=by
 intro S;have e:aI U∪aI V=aI U∪aI ∅:=by
  unfold aI;rw[ZP (pm v),ZP (pm (kq _))]
 rw[e];apply UP a (by simp) u (by simp) ((fV _ _).trans (fV _ _))
 intro X m h;have f:=((jg (jg m).2).1);rintro (g|g)
 ·exact f (aL g (h ▸ u))
 have:=aC g;have:=UO a.a;simp only[dY] at *;omega
lemma UV(a:UN n b x h q)(u:#U<=b)(v:V⊆U)(ne:U≠V)
 (r:LA (aA G) U=aI U)(s:LA (aA G) V=aI V):
 let W:=LF (n:=n) b h q 1
 (1-UK n b)*(W U*cx #U)*W V*(1-cx #V)<=
  UQ W (aA G) (UJ b G R) U V:=by
 intro W;apply lt _ (UT a r s ne (UU a u v));rw[ZN v];have z:cx #V*2^d #V=1:=by
  rw[cx,<-hN Hd0,XX,rpow_zero]
 exact gN (by linear_combination -(1-UK n b)*(W U*cx #U)*W V*z)
lemma UW{D C E:Lf n}{f:aG n->aG n->Ml}
 (v:∀U V,0<=f U V)(s:∀U V,f U V=f V U)
 (d:M8 D C)(e:M8 (D∪C) E):
 (∑U∈D,∑V∈C,f U V)+(∑U∈C,∑V∈E,f U V)+(∑U∈C,∑V∈C,f U V)/2<=
 (∑U∈D∪C∪E,∑V∈D∪C∪E,f U V)/2:=by
 have t (X Y:Lf n):(∑U∈X,∑V∈Y,f U V)=(∑U∈Y,∑V∈X,f U V):=by
  rw[fE];exact aX rfl λ _ _=>aX rfl λ _ _=>s ..
 have g (X Y:Lf n):0<=∑U∈X,∑V∈Y,f U V:=WU λ _ _=>WU λ _ _=>v ..;simp only[kX e,kX d,aH];linarith only[t D C,t C E,g D D,g D E,g E D,g E E]
lemma UX(a:bs n b x)(s:∀U∈S,#U=c)(l:c<=b)(np:0<d n):
 let Z:=bE n (-999/1000)
 ((#S:Ml)*d c)^2/d n-#S*((n.choose c:Ml)*Z^3*b^2)<=
  ∑U∈S,∑V∈S,if #(U∩V)=2 then (1:Ml) else 0:=by
 intro Z;let E:=aI (univ:aG n);let r:=λ e U:aG n=>if e∈aI U then (1:Ml) else 0;let Y:=λ U V:aG n=>d #(U∩V);have h (U V:aG n):∑e∈E,r e U*r e V=Y U V:=by
  have eq:(E.filter λ e=>e∈aI U∧e∈aI V)=aI U∩aI V:=by
   ext e;simp only[ac,aR,Yp];exact λ h=>pm (bT _) h.1
  simp only[r,ite_mul,Wc,eL];rw[<-bv,<-bv,filter_filter,eq,Uv,qS,aD,XQ,aI,aP]
  rfl
 have g:(∑e∈E,∑U∈S,r e U)=#S*d c:=by
  rw[fE];refine Eq.trans (aX rfl (g:=λ _=>d c) ?_) (by rw[qS,aD])
  intro U u;have eq:(E.filter λ e=>e∈aI U)=aI U:=by
   ext e;simp only[ac,Yp];exact λ j=>pm (bT _) j
  unfold r;rw[<-bv,eq,qS,aD,XQ,aI,aP,s U u,d]
 have f:(∑e∈E,(∑U∈S,r e U)^2)=∑U∈S,∑V∈S,Y U V:=by
  simp only[sq,sum_mul_sum];rw[fE];refine aX rfl λ U u=>?_;rw[fE];exact aX rfl λ V _=>h U V
 have m:=sum_mul_sq_le_sq_mul_sq E (λ _=>(1:Ml)) (λ e=>∑U∈S,r e U);have e:(#E:Ml)=d n:=by simp[E,aI,d]
 simp only[Wc,g,one_pow,qS,aD,e,XQ,f] at m;have j:=(bW np).mpr (m.trans_eq (cY _ _));rw[WA]
 conv_rhs=>rhs;rw[<-aD,<-qS]
 rw[<-aH];refine j.trans (aE λ U u=>?_);have v:=Ux (V:=U) (R:=univ) a (by rw[bB];omega) (by rw[s U u];omega) l (show 3<=b by have:=UO a;omega);rw[aP,bB] at v
 rw[kV,<-WA,<-bC];refine lt ?_ (aW v (bH (b:Ml)));rw[WS];refine lt ?_ (ao (f:=λ V=>(if 3<=#(V∩U) then (1:Ml) else 0)*b^2)
  (show S⊆(univ:aG n).powersetCard c from λ V m=>kc ⟨bT _,s V m⟩)
  (λ V _ _=>by split<;>positivity))
 refine aE λ V v=>?_;rw[cU V];by_cases t:3<=#(U∩V)
 ·rw[aZ t,Wc,bA (by omega),N6]
  exact d6 (Zh ((aC aN).trans ((s U u).le.trans l)))
 rw[bA t,eL];unfold Y d
 interval_cases #(U∩V)<;>norm_num[cS]
def UY(h:Ml):=1-exp h
def UZ(q:Ml):=1-exp (-q)
set_option maxHeartbeats 1800000 in
lemma Ta(a:UN n b x h q)(np:0<d n)(ep:UK n b<=1)(G:Lf n)(R:aG n):
 let c:=b-1;let D:=O5 b G R;let C:=O5 c G R;let S:=UJ b G R;let Y:=UZ q*cx c;let Z:=bE n (-999/1000)
 (1-UK n b)*((#D*cx b)*b*UZ q*(1-cx c)+ #C*Y*d c*UY h/2+Y^2*((#C*d c)^2/d n-#C*((n.choose c:Ml)*Z^3*b^2))/2)<=
 LB (tJ (LF b h q 1) (aA G) S) S:=by
 intro c D C S Y Z;let W:=LF (n:=n) b h q 1;let F:=aA G;let f:=UQ W F S;let e:=1-UK n b;have hb:=UO a.a;have v:2<c:=by unfold c;omega
 have r:c+1=b:=Yh (by omega)
 have o (U) (u:U∈C):#U=c:=UH u;have w (U) (u:U∈C):W U=UZ q:=by simp[W,LF,o U u,show c≠b by omega,show c≠2 by omega,UZ]
 have z:=US a.h0 a.q0 b F S;have l:M8 D C:=Zd λ U u j=>by
  have d:#U=b:=UH u;have:=o U j;omega
 have m:M8 (D∪C) (aI univ):=by
  refine Zd λ U u j=>?_;have:=(jc j).2;rcases je u with d|d
  ·have:=UH d;omega
  have:=o U d;omega
 have g:(#D:Ml)*(b*(e*(1*cx b)*UZ q*(1-cx c)))<=∑U∈D,∑V∈C,f U V:=by
  rw[<-aD,<-qS];refine aE λ U u=>?_;have d:#U=b:=UH u;have s:U.powersetCard c⊆C:=by
   intro V j;obtain⟨t,y⟩:=jc j;exact kb ⟨kc ⟨t.trans
    (jc (jb u).1).1,y⟩,(jb u).2.mono_left (pm t)⟩
  have j:#(U.powersetCard c)=b:=by
   rw[aP,d,<-jV (show c<=b by omega),show b-c=1 by omega,jT]
  refine lt ?_ (ao s (λ V _ _=>z U V))
  nth_rw 1[<-j]
  rw[<-aD,<-qS];refine aE λ V t=>?_;have i:=s t;have h:=o V i;have j:=UV (R:=R) a d.le (jc t).1 (by rintro rfl;omega) (UG u) (UG i)
  change e*(W U*cx #U)*W V*(1-cx #V)<=_ at j;rwa[w V i,show W U=1 by simp[W,LF,d],d,h] at j
 have k:(#C:Ml)*(d c*(e*Y*UY h*(1-cx 2)))<=∑U∈C,∑V∈aI univ,f U V:=by
  rw[<-aD,<-qS];refine aE λ U u=>?_;have d1:=o U u;have s:aI U⊆aI univ:=pm (bT _);refine lt ?_ (ao s (λ V _ _=>z U V));rw[show d c=(#(aI U):Ml) by simp[d1,aI,d],<-aD,<-qS]
  refine aE λ V t=>?_;obtain⟨i,y⟩:=jc t;have h':LA F V=aI V:=cj
   ((jb u).2.mono_left (pm i))
  have j:=UV (R:=R) a (by omega:#U<=b) i (by rintro rfl;omega) (UG u) h'
  change e*(W U*cx #U)*W V*(1-cx #V)<=_ at j;rw[w U u,show W V=UY h by simp[W,LF,y,show 2≠b by omega,UY],d1,y] at j
  exact j
 have t:e*Y^2*((#C*d c)^2/d n-#C*((n.choose c:Ml)*Z^3*b^2))<=∑U∈C,∑V∈C,f U V:=by
  refine(bj (UX a.a o (by omega) np) (ak (ZH ep) (bH Y))).trans ?_
  simp only[XV];refine aE λ U u=>aE λ V j=>?_;by_cases i:#(U∩V)=2
  ·have l:=o U u
   have m:=o V j;have v':bill W F (aI U∪aI V) ((S.erase U).erase V)<=UK n b:=by
    refine UP a i.le (by omega) (by omega) ((fV _ _).trans (fV _ _)) ?_
    intro X _ h;rintro (s|s)<;>have:=aC s<;>omega
   have z:=UT a (UG u) (UG j) (by rintro rfl;rw[inter_self] at i;omega) v'
   change e*(W U*cx #U)*(W V*cx #V)*(2^d #(U∩V)-1)<=f U V at z;rw[w _ u,w _ j,l,m,i,show d 2=1 by norm_num[d,cS],Ws] at z
   rw[aZ i];unfold Y;linarith only[z]
  rw[bA i,ei];exact z U V
 have p:=UW (f:=f) z (UR W F S) l m;rw[show cx 2=1/2 by norm_num[cx,d,cS]] at k
 change _<=(∑U∈D∪C∪aI univ,∑V∈D∪C∪aI univ,f U V)/2;change e*_<=_;exact lt (by linarith only[g,k,t]) p
lemma Tb(a:bs n b x):
 UK n b<=1∧UK n b*(b:Ml)^4<=1/10^8∧
 (n:Ml)^2*bE n (-999/1000)^3*b^2<=1/10^8:=by
 have y:Bd n ((b:Ml)^4) 4:=by
  rw[show (b:Ml)^4=(b^2)^2 by ring];exact (Dg a).sq.sq.to (by norm_num)
 have v:=((cn a (a:=64) (by norm_num) (by norm_num)).mul y).mul (monomial a (-1/750))
 have z:=monomial a (-999/1000)
 rw[show (10:Ml)^8=100000000 by norm_num,pow_succ (bE n (-999/1000)) 2]
 exact⟨(v.tiny a (by norm_num)).trans (by norm_num),(v.mul y).tiny a (by norm_num),
  (((Be a).sq.mul (z.sq.mul z)).mul (Dg a).sq).tiny a (by norm_num)⟩
lemma Tc(a:bs n b x)(u:x<=996/1000)(d:Ll n b H)
 (g:Gd G (1101*b))(l:1<=k)(s:k<=b):
 (1-UK n b)*nu n k<=#(O5 k G (cC H))*cx k:=by
 let R:=cC H;let z:=zZ n;have p:z>=0:=z0Z _;have bp:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by omega)
 have np:=g5 a;have cb:(k:Ml)<=b:=Zh s;have v:=(Vj a u).2.2.1;have t:(n:Ml)-#R<=2*b*n*z:=by
  unfold z zZ;linarith only[excluded d,bj v (YN b)]
 have j:3*b^2*z+z<=UK n b:=by
  unfold UK;linarith only[aW (fT bp (show 2<=4 by decide)) p,aW (po bp (n:=4)) p,p]
 have m:3*b*z<=1:=by
  linarith only[j,(Tb a).1,p,aW (fT bp (show 1<=2 by decide)) p]
 have r:(1-3*b^2*z)*nu n k<=nu #R k:=by
  refine lt (aW ?_ (show 0<=nu n k by unfold nu;positivity))
   (ratioNu (a:=1-3*b*z) (ZH m) ?_)
  ·have f:=XZ (show -2<=-(3*b*z) by linarith) k
   rw[Wz 1 (3*b*z)];linarith only[f,aW cb (show 0<=(b:Ml)*z by positivity)]
  have h:1<=n*z:=(bw a).2.2.2.2.1.trans v
  linarith only[t,bj h (YN b),cb]
 let T:=R.powersetCard k;let C:=O5 k G R;have f:T\C⊆d8 G univ k (cS 1 2+1):=by
  intro U i;obtain⟨y,j⟩:=ja i;have l:¬M8 (aI U) (aA G):=λ d=>j (kb ⟨y,d⟩);obtain⟨E,m,n⟩:=ZA l;exact kb ⟨kc ⟨bT _,(jc y).2⟩,
   by simpa using Zf (show(aI U∩aA G).Nonempty from⟨_,kd ⟨m,n⟩⟩)⟩
 have e:=(Zh (aC f)).trans (VO a g s lf);rw[dV (show C⊆T from aJ _ _),gX
  (aC (show C⊆T from aJ _ _)),jO] at e
 have y:bE n (-99998/100000)<=z:=
  jv (by linarith[(bw a).1]) (by norm_num)
 have o:=(aW (e.trans (bj y (YN _))) (cE k).le);have l:(#T:Ml)*cx k=nu #R k:=by rw[show T=R.powersetCard k from rfl,aP];rfl
 rw[nI,l,ik] at o;change nu #R k-#C*cx k<=nu n k*z at o;change _<=#C*cx k;linarith only[r,o,aW j (show 0<=nu n k by unfold nu;positivity)]
lemma Td{v e:Ml}(r:0<=v)(l:v<=e):
 (1-e)*v<=1-exp (-v):=by
 linarith only[(rJ r).1,bH v,aW l r]
set_option maxHeartbeats 2200000 in
lemma Te{D C m:Ml}(a:UN n b x h q)(d0:0<=D)(c0:0<=C)
 (np:0<d n)(hp:-h*n<=8*b)(qm:q*nu n b<=4*b^2)
 (mp:0<=m)(mn:m<=n)(mq:m<=q*nu n (b-1))
 (d1:(1-UK n b)*nu n b<=D*cx b)
 (c1:(1-UK n b)*nu n (b-1)<=C*cx (b-1))(c2:C<=n.choose (b-1)):
 let c:=b-1;let Y:=UZ q*cx c;let Z:=bE n (-999/1000)
 Vv (d n) m (d c) (b*nu n b) h q 1-1/1000<=
 (1-UK n b)*((D*cx b)*b*UZ q*(1-cx c)+
  C*Y*d c*UY h/2+Y^2*((C*d c)^2/d n-C*((n.choose c:Ml)*Z^3*b^2))/2):=by
 intro c Y Z;let e:=1-UK n b;let μ:=nu n b;let X:=q*(b*μ);let U:=-h*m*d c/2;let V:=(m*d c)^2/(2*d n);have bp:(1:Ml)<=b:=by linarith[a.a.bL.1,(dN a.a.big).1]
 have z:=z0Z n;obtain⟨p,l,t⟩:=Tb a.a;have ep:0<=e:=ZH p;have eu:e<=1:=eD _ (by unfold UK;positivity)
 have nn:=(bw a.a).1;have n0:0<(n:Ml):=by linarith
 have h₀:0<=-h:=ZD a.h0;have q₀:=a.q0;have r:0<=d c:=YN _;have s:d c<=(b:Ml)^2:=d6 (Zh (cJ _ _));have hl:e*(-h)<=UY h:=by
  have j:-h<=UK n b:=by
   unfold UK;linarith only[a.h1,aW (fT bp (show 1<=4 by decide)) z,show 0<=(b:Ml)^4*zZ n by positivity]
  simpa[UY,e] using Td h₀ j
 have ql:e*q<=UZ q:=by
  refine Td q₀ ?_;unfold UK;linarith only[a.q1,aW (fT bp (show 2<=4 by decide)) z,show 0<=(b:Ml)^4*zZ n by positivity]
 have cb:=cE c;have c3:e<=1-cx c:=by
  suffices cx c<=UK n b from iG this _;have j:cx c<=1/n:=by
   rw[dC n0];linarith only[(Ul a.a).2,aW (po bp (n:=2))
    (ak n0.le cb.le)]
  refine j.trans (lt ?_ (show zZ n<=UK n b by
   unfold UK;linarith only[z,aW (po bp (n:=4)) z]))
  unfold zZ bE;rw[eZ,<-rpow_neg_one];exact jv (by linarith) (by norm_num)
 have o:0<=μ:=by unfold μ nu;positivity
 have g0:0<=UZ q:=(ak ep q₀).trans ql;have k:e^2*m<=C*Y:=by
  unfold Y;linarith only[bk ql c1 (show 0<=(1-UK n b)*nu n c by
   exact ak ep (by unfold nu;positivity)) g0,bj mq (bH e)]
 have j1:e^4*X<=e*(D*cx b*b*UZ q*(1-cx c)):=by
  have f:=bk (bk (aW d1 (YN b)) ql (ak ep q₀)
   (ak (ak d0 (cE b).le) (YN b))) c3 ep
    (ak (ak (ak d0 (cE b).le) (YN b)) g0)
  unfold X μ;linarith only[bj f ep]
 have j2:e^4*U<=e*(C*Y*d c*UY h/2):=by
  have f:=bk (aW k r) hl (ak ep h₀)
   (ak ((ak (bH _) mp).trans k) r)
  unfold U;linarith only[bj f ep]
 have j3:e^5*V<=e*(Y^2*((C*d c)^2/d n)/2):=by
  unfold V;field_simp;linarith only[bj (kI (by positivity) k 2) (show 0<=e*d c^2 by positivity)]
 have y2:(n.choose c:Ml)*Y<=2*n:=by
  have qb:UZ q<=q:=by unfold UZ;linarith only[fg (-q)]
  rw[show(n.choose c:Ml)*Y=UZ q*nu n c by unfold Y;rw[show nu n c=(n.choose c:Ml)*cx c from rfl];ring]
  exact(aW qb (by unfold nu;positivity)).trans a.q2
 have y0:0<=Y:=ak g0 cb.le;have y1:C*Y<=2*n:=(aW c2 y0).trans y2;have j4:e*(Y^2*(C*((n.choose c:Ml)*Z^3*b^2))/2)<=2/10^8:=by
  have z:0<=Z:=by unfold Z bE;positivity
  have u:=bk y1 y2 (by positivity) (by positivity)
  refine lt (dQ (by positivity) eu) ?_
  have y:=aW u (show 0<=Z^3*(b:Ml)^2 by positivity)
  linear_combination y/2+2*t
 have nn':(n:Ml)^2<=4*d n:=by rw[d,cG];nlinarith
 have X1:X<=4*(b:Ml)^4:=by
  unfold X μ;linarith only[bj qm (YN b),fT bp (show 3<=4 by decide)]
 have U1:U<=4*(b:Ml)^4:=by
  unfold U;linarith only[bk ((bj mn h₀).trans hp) s r (by positivity),
   fT bp (show 3<=4 by decide)]
 have V1:V<=2*(b:Ml)^4:=by
  unfold V;rw[bW (by positivity)]
  linarith only[kI (ak mp r) (bk mn s r n0.le) 2,
   aW nn' (show 0<=(b:Ml)^4 by positivity)]
 have ee (k:Mm):1-(k:Ml)*UK n b<=e^k:=by
  unfold e;rw[Wz 1 (UK n b)];simpa only[mH,Wz] using XZ (by linarith:-2<=-UK n b) k
 have v4:=ee 4;have v5:=ee 5;push_cast at v4 v5;have g:0<=UK n b:=by unfold UK;positivity
 have xx:X+U+V-1/1000<=e^4*X+e^4*U+e^5*V-2/10^8:=by
  linarith only[aW v4 (show 0<=X by unfold X;positivity),
   aW v4 (show 0<=U by unfold U;positivity),aW v5 (show 0<=V by unfold V;positivity),
   bj X1 g,bj U1 g,bj V1 g,l]
 have e1:Vv (d n) m (d c) (b*nu n b) h q 1=X+U+V:=by unfold Vv X U V μ;ring
 rw[e1];linarith only[xx,j1,j2,j3,j4]
variable {r:fB}
lemma Tf(hb:5<=b)(H P:Lf n):UJ b (H∪P) (cC H)⊆all b H:=by
 unfold UJ all;rw[Vc (gY b H)];refine Ve (mN (λ U u=>dG _ ?_)
  (λ _ u=>cF _ (jb u).1)) Subset.rfl
 have v:=UH u;refine ka ⟨kc ⟨bT _,v⟩,λ t=>?_⟩;obtain⟨e,j⟩:=Ze (show 0<#(aI U) by
  rw[aI,aP,v];exact fF (by omega))
 exact Zc (jb u).2 j (Zb ⟨U,dG _ t,j⟩)
set_option maxHeartbeats 1200000 in
lemma zX(a:bs n b x)(u:x<=996/1000)(l:mI b k H j r)
 {i:gS n}(m0:i∈(Lu b k H j r).C):
 let c:=b-1;let m:=(r c:Ml);let V:=nu #(cC H) c;let f:=dD c r;let q:=m/V;let h:=2*(q*V*d c-f)/d n;let F:=aA (H∪i.2)
 UN n b x h q∧-h*n<=8*b∧ev i.2∧
 ∃S⊆all b H,Vv (d n) m (d c) (b*nu n b) h q 1-1/1000<=
  LB (tJ (LF b h q 1) F S) S:=by
 intro c m V f q h F;let R:=cC H;let G:=H∪i.2;let μ:=nu n b;let z:=zZ n;have hb:=UO a;have cc:1<=c:=by unfold c;omega
 have cb:c<=b:=cJ _ _;change i∈lZ (Lr H j) (k-j) c r (gR H) at m0;obtain⟨ma,sh,ad⟩:=(jb m0).2;simp only[dF,kJ,ac] at sh;obtain⟨⟨_,g,_,_,sz⟩,_⟩:=sh;have reg:=l.2.2.1.1;have gd:=VG reg g (λ U t=>((sz U t).2).trans cb)
 obtain⟨_,_,_,v,o⟩:=Vk a u l ma;have m0:0<=m:=YN _;have np:=g5 a
 obtain⟨nd,eq,_,_,_,_,_,_,m2,f2,q0,q1,q2⟩:=Vm a u l ma
 have j1:q*nu n c<=2*n:=by linarith only[bj o q0,eq,m2]
 have j2:m<=q*nu n c:=eq.ge.trans (bj (aW
  (Zh (cH c (show #R<=n by simpa using gA R)))
   (by positivity)) q0)
 have dn:(n:Ml)^2<=4*d n:=by rw[d,cG];nlinarith[(bw a).1]
 have h0:h<=0:=(oF cc r v.le (Or.inl rfl) n).1;have h1:-h*n<=8*b:=by
  have e:-h*d n<=2*f:=by
   unfold h;rw[jP,bI _ nd.ne'];linarith only[eq,show 0<=q*V*d c by exact ak (ak q0 v.le) (YN _)]
  apply eG _ np;linarith only[e,f2,bj dn (ZD h0)]
 have h2:-h<=8*b*z:=by
  have zz:1<=z*n:=by
   unfold z zZ bE;rw[<-Wo np.ne'];exact He5 (by linarith[(bw a).1]) (by norm_num)
  apply eG _ np;linarith only[h1,bj zz (YN b)]
 have t:UN n b x h q:=⟨a,u,q0,q2,j1,h0,h2⟩;refine⟨t,h1,g,UJ b G R,Tf hb H i.2,lt ?_ (Ta t nd (Tb a).1 G R)⟩;refine Te t (YN _) (YN _) nd h1 q1 m0 m2 j2
  (Tc a u reg gd (by omega) lf) (Tc a u reg gd cc cb) ?_
 have s:O5 c G R⊆(univ:aG n).powersetCard c:=
  (aJ _ _).trans (pm (bT _))
 simpa[aP] using (aB (α:=Ml)).mpr (aC s)
def Tg(W:aG n->Ml)(F:Lf n)(U:aG n):=W U*p F U
lemma Tw{y:Ml}(a:bs n b x)(v:#A<=b)(l:k<=b)(r:b<=k+1)
 (p0:0<=w)(m:w*nu n k<=4*n)
 (o:-997/1000<=y∨-199/100<=y∧∀U∈S,3<=#(U∩A))
 (g:∀U∈S,#U=k∧2<=#(U∩A)∧¬U⊆A∧#(aI U∩F)<=1):
 (∑U∈S,w*p (F∪aI A) U)<=
 2*(((b:Ml)+1)*bE n y+((b:Ml)+1)*(b*(w*bE n (-997/1000)))):=by
 let D:=λ U:aG n=>5*#(U∩A)<=4*k;refine lt (b:=2*∑U∈S,w*p (aI A∪aI ∅) U) ?_ (bj ?_ (by norm_num))
 ·rw[XV]
  refine aE λ U u=>?_;rw[show aI (∅:aG n)=∅ by simp[aI],Vb,dZ]
  apply bj _ p0;have t:LA (F∪aI A) U=LA (aI A) U\F:=by ext;simp[LA];tauto
  have h:=(aC (eR
   (show LA (aI A) U⊆aI U from ss) (Subset.refl F))).trans (g U u).2.2.2
  have j:=bO (LA (aI A) U) F;have z:#(LA (aI A) U)<=#(LA (F∪aI A) U)+1:=by rw[t];omega
  have f:=bV (by positivity) (fT Hd2 z)
  rw[iK,<-div_div] at f;unfold p cI Lw;linarith only[f]
 rw[<-gi S D];refine aa (UA a (by simp) l v (by simp) p0 m ?_ ?_)
  (UD a (by simp) l r v p0 lf ?_)
 ·exact o.imp_right λ h=>⟨h.1,λ U u=>by simpa using h.2 U (jb u).1⟩
 ·intro U u
  obtain⟨s,j⟩:=jb u;simpa using And.intro (g U s).1 (And.intro (g U s).2.1 j)
 intro U u;obtain⟨s,j⟩:=jb u;exact⟨(g U s).1,jI j,λ h=>((g U s).2.2.1 h).elim⟩
end
section
variable {n b k l j:Mm}{H A:Lf n}{U W:aG n}{x:Ml}
def Su(H:Lf n)(W:aG n):=(2:Ml)^hit H W
lemma Sv(H:Lf n)(a:#W=b):p (aA H) W=cx b*Su H W:=VK H a
lemma Sw(H:Lf n)(W:aG n):hit H W<=d #W:=by
 simpa[aI,d,hit] using (aB (α:=Ml)).mpr (aC
  (show aI W∩aA H⊆aI W from aN))
lemma yG(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (hf:(dE b H).Nonempty)(l q:Ml):
 -nu n b-26/10000<=low (LF b l q 0) (aA H) (all b H) ∅:=by
 exact lt (by linarith only[tL h u a]) (tK h u hf l q)
variable {r:fB}{i j':gS n}
lemma Sx(a:Ll n b H)(i0:i∈(Lu b k H j r).C):
 (#(aA i.2):Ml)=dD (b-1) r∧M8 (aA H) (aA i.2)∧ #(cC H)<=n-b*j:=by
 change i∈lZ (Lr H j) (k-j) (b-1) r (gR H) at i0;obtain⟨_,m,p,o⟩:=jb i0;obtain⟨s,e,g⟩:=jb m;have l:=Zm s;obtain⟨t,d⟩:=Vn p o;refine⟨t,d,?_⟩;have v:#(fz i.1)=b*j:=by
  rw[fz,iC (show(i.1:Set (aG n)).PairwiseDisjoint id from g)];rw[aX (f:=λ U:aG n=>#(id U)) (g:=λ _=>b) rfl (λ U u=>(a.2.1 U (l u)).1)];simp[e,cY]
 rw[cC,dV (bT _),bB,<-v];apply Nat.sub_le_sub_left;apply aC;intro v w;obtain⟨U,h,y⟩:=Za w;exact Zb ⟨U,l h,y⟩
lemma Sy(A:Lf n)(y:4<=b){h:Ml}(q:Ml):
 (∑i∈aI univ,cost (LF b h q 2) (aA A) i)<=
 d n*(h+h^2/2)+h*#(aA A):=by
 have c:(#(aA A):Ml)<=d n:=by simpa[aI,d] using (aB (α:=Ml)).mpr (aC (cR A))
 have e:(1+exp (2*h))/2=exp h*cosh h:=by
  rw[cosh_eq,<-hJ (exp h),eV,<-lB,<-lB,Yk,nL,lE];ring
 have r:=gL (lQ (iB _) (cosh_pos h)) (bj (cosh_le_exp_half_sq h) (iB h).le);rw[<-lB,nj] at r;change Vs (LF b h q 2) (aA A) (aI univ)<=_;rw[ed (b:=b) _ (cR A) (by omega),e]
 linarith only[bj r (ZH c),ak (YN #(aA A)) (bH h)]
lemma Sz(A:Lf n)(R:aG n)(k l:Mm)(u:l<=1)(h:0<d #R):
 nu #R k*(1+l*(d k*(hit A R/d #R)))<=
 (∑W∈R.powersetCard k with #(aI W∩aA A)<=l,p (aA A) W)+ #(d8 A R k (l+1))*(cx k*(1+l*d k)):=by
 have e:=oG A R k h
 conv_rhs=>rhs;rw[d8,<-aD,<-qS]
 rw[bv,bv,<-aH];refine lt (b:=∑W∈R.powersetCard k,cx k*(1+l*hit A W)) ?_ (aE ?_)
 ·rw[<-XV,aH,<-XV,e,qS,aD,aP,nu]
  unfold cx;exact gN (by ring)
 intro W w;have t:=(jc w).2;have r:=Sw A W;rw[t] at r;rw[Sv A t];unfold Su hit;unfold hit at r
 generalize #(aI W∩aA A)=j at *
 by_cases y:j<=l
 ·have f:j<=1:=by omega
  interval_cases l<;>interval_cases j<;>norm_num at *
 rw[aZ (show l+1<=j by omega),bA y,ir]
 exact bj (aa lf (bj r (YN _))) (cE _).le
def yH(b:Mm)(H P:Lf n)(m f q h I J:Ml):=
 let F:=aA (H∪P)
 let c:=b-1
 let w:=LF (n:=n) b h q 2
 ∃X⊆gY b H,∃Y⊆B b H,
 let S:=X∪Y∪aI univ
 nu n b+(2*m-2*J)*n/Lw c<=(∑i∈X,p F i)+2/1000∧
 2*m-2*q*m+2*m*d c*(2*f-I)/d n+2*q*(2*m-J)<=
 (1-exp (-(2*q)))*(∑i∈Y,p F i)+2/1000∧
 LB (up w F S) S<=2*q*b*nu n b-2*h*m*d c+2*m^2*d c^2/d n+3/1000
lemma SA{m f q N V W D I h:Ml}(p:0<N)(v:0<V)(w:V<=W)
 (e:q=m/V)(a:h=2*(q*V*D-f)/N):
 2*q*V-2*m+2*q*m-2*m*D*(2*f-I)/N-4*q*m+N*(h^2/2)+h*(2*f-I)
 -2*h*m*D+2*m^2*D^2/N<=-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W:=by
 have r:=YQ (show 0<=2*m^2 by positivity) v w
 have k:q*V=m:=by rw[e,bI _ v.ne']
 rw[k] at a;rw[a,e];apply lt (b:=-2*f/N*(2*f-I)+2*f^2/N-2*m^2/V)
 ·apply gN
  field_simp;ring
 linarith only[r]
end
section
alias⟨_,kn⟩:=nonempty_iff_ne_empty
abbrev K:=aG
variable {n b c k j:Mm}{H P Q A S:Lf n}{R U W:K n}{i i':gS n}
 {x D m f q J I:Ml}{r:fB}
structure Aa(P:Lf n)(R:K n)(c:Mm)(D m f:Ml):Prop where
 dj:ev P
 size:∀U∈P,#U<=c
 tot:(#(aA P):Ml)=f
 count:(#(P.filter (λ U=>#U=c)):Ml)=m
 lost:(#(P.filter (λ U=>¬U⊆R)):Ml)<=D
 num:#P<=n
lemma By(hn:0<n)(hb:2<=b)(a:Ll n b H)(h:i∈(Lu b k H j r).C):
 Aa i.2 (cC H) (b-1) (↑(#H-j:Mm)*(b:Ml)) (r (b-1)) (dD (b-1) r):=by
 have z:=(Sx a h).1;change i∈lZ (Lr H j) (k-j) (b-1) r (gR H) at h;obtain⟨_,l,y,_⟩:=jb h;obtain⟨s,e,_⟩:=jb l;simp only[dF,kJ,ac] at y;obtain⟨⟨_,dj,w,_,g⟩,t⟩:=y
 refine⟨dj,λ U u=>(g U u).2,z,bZ _ (t _ (fo.mpr
  ⟨by omega,lf⟩)),?_,?_⟩
 ·have h:=ZS a (show H\i.1⊆H from ss)
  rw[dV (Zm s),e] at h;refine lt (kk (piercing hn dj _ _ (aJ _ _) ?_)) h;intro U l;obtain⟨u,d⟩:=jb l;obtain⟨v,m,r⟩:=Finset.not_subset.mp d;have l:v∈cC i.1:=by rw[<-w];exact Zb ⟨U,u,m⟩
  have p:v∈fz H:=by_contra λ k=>r (ka ⟨hR _,k⟩);obtain⟨V,y,z⟩:=Za p;exact⟨v,Zb ⟨V,ka ⟨y,λ q=>
   (ja l).2 (Zb ⟨V,q,z⟩)⟩,z⟩,m⟩
 conv_rhs=>rw[<-bB n]
 refine piercing hn dj _ _ (Subset.refl _) λ U u=>?_;obtain⟨v,hv⟩:=Ze (g U u).1;exact⟨v,hR _,hv⟩
lemma Aa.mass(a:Aa P R c D m f):m<=n∧f<=(n:Ml)*d c:=by
 constructor
 ·rw[<-a.count]
  exact kk ((aC (aJ _ _)).trans a.num)
 rw[<-a.tot];refine lt (kk ek) ?_;rw[fu];refine lt (b:=∑_∈P,d c) (aE ?_) ?_
 ·intro U u
  rw[aI,aP];exact kk (cH _ (a.size U u))
 rw[qS,aD];exact aW (kk a.num) (nz _)
lemma Aa.loss(a:Aa P R c D m f):
 (#(aA P\aI R):Ml)<=D*d c:=by
 let L:=P.filter (λ U=>¬U⊆R);have s:aA P\aI R⊆aA L:=by
  intro e v;obtain⟨g,h⟩:=ja v;obtain⟨U,u,y⟩:=Za g;exact Zb ⟨U,kb ⟨u,λ s=>h (pm s y)⟩,y⟩
 refine lt (kk ((aC s).trans ek)) ?_;rw[fu];refine lt (b:=∑_∈L,d c) (aE ?_) ?_
 ·intro U u
  rw[aI,aP];exact kk (cH _ (a.size U (jb u).1))
 rw[qS,aD];exact aW a.lost (nz _)
set_option maxHeartbeats 3500000 in
lemma JC(a:bs n b x)(u:x<=996/1000)(h:mI b k H j r)
 {Q:Lf n}(w:Q∈Lr H j)(p:Aa P (cC H) (b-1) (↑(#H-j:Mm)*(b:Ml)) (r (b-1)) (dD (b-1) r))
 (ad:gR H P)(l:Ml){t:Ml}(tp:0<=t)(tu:t<=2):
 let c:=b-1;let m:=(r c:Ml);let V:=nu #(cC H) c;let f:=dD c r;let q:=m/V;let F:=aA (H∪P);let W:=LF (n:=n) b l q t;let D:=nu n b+m*n/Lw c+(1-exp (-(t*q)))*V+t*m*d c*f/d n+t*q*m
 Ut b H P⊆Vz b H∧D-1/1000<=VB W F (Ut b H P) 0∧
 VB W F (Vz b H) 2<=D+1/1000:=by
 intro c m V f q F W D;let R:=cC H;let μ:=nu n b;let z:=bE n (-1/750);let β:=1-exp (-(t*q));let J:=#(VZ b H P);have reg:=h.2.2.1.1;have hb:=g4 a;have cc:1<=c:=by unfold c;omega
 have bp:(1:Ml)<=b:=by exact_mod_cast (show 1<=b by omega)
 have np:=g5 a;obtain⟨_,_,z3,_⟩:=Vj a u;obtain⟨_,_,_,v,o⟩:=Vk a u h w
 have m0:0<=m:=YN _;have zp:0<=z:=by unfold z bE;positivity
 obtain⟨_,eq,_,_,_,_,_,q3,m2,f2,q0,q1,q2⟩:=Vm a u h w
 change μ<=n*z at z3;change q<=4*b^2*z at q2
 change m<=n at m2;change q*V=m at eq
 have t0:0<=t*q:=ak tp q0;have be:β<=t*q:=by unfold β;linarith only[fg (-(t*q))]
 have b0:0<=β:=ZH (ZL (ZF t0));have b1:β<=1:=eD _ (iB _).le;have b2:β<=2*q:=be.trans (aW tu q0);have b3:t*q<=β+4*q^2:=by
  unfold β;linarith only[(rJ t0).1,kI t0 (aW tu q0) 2,bH q]
 have e:β*V<=t*m:=by linarith only[aW be v.le,bZ (t*·) eq]
 have e':t*m<=2*n:=bk tu m2 m0 (by norm_num)
 have o':t*m<=β*V+16*b^2*n*z:=by
  linarith only[aW b3 v.le,bZ (t*·) eq,bZ (q*·) eq,
   bk q2 m2 m0 (by positivity)]
 have g:=p.dj;have fs:=p.size;have pc:=p.num
 have m':#(VW b P)=r c:=by exact_mod_cast p.count
 have rn:#R<=n:=by simpa using gA R
 have i:hit P R<=f:=(kk (aC cO)).trans_eq p.tot
 have rs:(n:Ml)-#R<=2*b*n*z:=by linarith only[excluded reg,aW z3 (YN b)]
 let L:=P.filter λ U=>¬U⊆R
 have dl:(#L:Ml)<=2*b*μ*z:=p.lost.trans (by
   have l:=h.2.2.2.2.2.1;change ((#H-j:Mm):Ml)<=2*μ*z at l
   linarith only[aW l (nz b)])
 have mc:m-J<=2*b*μ*z:=by
   have v:VW b P\L=VZ b H P:=by ext;simp[VW,L,VZ,R];tauto
   have y:=YF (s:=VW b P) (t:=L);rw[v,m'] at y
   have k:m<=J+(#L:Ml):=by unfold m;exact_mod_cast y
   linarith only[k,dl]
 have mc':(J:Ml)<=m:=Zh ((jG ..).trans_eq m');have b4:t*q*m-1/10000<=β*J:=by
  have i:(b:Ml)^3*z<=1/100000000:=(aW (fT bp (by decide:3<=6)) zp).trans (Ul a).1
  linarith only[aW b3 m0,q3,i,bj mc b0,aW (bk b2 (le_refl μ)
   (show 0<=μ by unfold μ nu;positivity) (by positivity))
   (show 0<=(b:Ml)*z by positivity),aW q1 (show 0<=(b:Ml)*z by positivity)]
 have t':f<=hit P R+2*b^3*n*z:=by
  have d:((↑(#H-j:Mm):Ml)*b)<=2*(n*z)*b:=aW (((kk (cJ _ _)).trans reg.1).trans (bj z3 (by norm_num))) (nz b)
  have k:=bZ (Nat.cast:Mm->Ml) (bO (aA P) (aI R))
  rw[dI,p.tot,cU] at k
  have d':=bk d (d6 (kk (show c<=b by omega))) (nz _) (by positivity)
  unfold hit;linarith only[k,p.loss,d']
 obtain⟨dp,z',j'⟩:=Us a rn rs (oY P R) i f2 t' (ak b0 v.le) e e' o';have q':β*nu n b<=8*b^2:=by linarith only[q1,aW b2 (show 0<=μ by unfold μ nu;positivity)]
 have f':β*nu n (b-1)<=4*n:=by linarith only[bj o b0,e,e']
 have b':β^2*#(VW b P)<=4/100000:=by
  rw[m'];linarith only[aW (kI b0 b2 2) m0,q3]
 obtain⟨c',c0,c1⟩:=Ur (W:=W) a g fs pc b0 b1 f' q' b' (by
  intro U t;have y:=(jc t).2;unfold W;rw[LF,bA (by omega),bA (by omega)]) dp z'
 obtain⟨s',s0,s1⟩:=Ui (W:=W) a u reg g fs ad pc (λ U t=>by
  unfold W;rw[LF,aZ (jc (ja t).1).2])
 rw[m'] at s0 s1;have d:M8 (gY b H) (B b H):=by
  refine Zd λ U i j=>?_;have:=(jc (ja i).1).2;have:=(jc j).2;omega
 have split (S T:Lf n) (e:M8 S T) (z:Ml):
  VB W F (S∪T) z=VB W F S z+VB W F T z:=kX e
 obtain⟨l1,l2⟩:=He3.mp j';refine⟨Ve s' c',?_,?_⟩
 ·rw[Ut,split _ _ (d.mono s' c')]
  unfold D;linarith only[s0,c0,l1,b4]
 rw[Vz,split _ _ d];unfold D;linarith only[s1,c1,l2,bk be mc' (YN _) t0]
lemma Cc(a:Aa P R c D m f)(b':Aa Q R c D m f)(H:Lf n):
 2*f-dS P Q<=hit (H∪(P∪Q)) R+2*D*d c∧0<=2*f-dS P Q∧2*f-dS P Q<=2*f:=by
 let T:=aA P∪aA Q;have e:(#T:Ml)=2*f-dS P Q:=by
  have z:=bZ (Nat.cast:Mm->Ml) (cA (aA P) (aA Q));rw[dI,dI,a.tot,b'.tot] at z;unfold T dS;linarith
 refine⟨?_,e ▸ nz #T,eD _ (nz _)⟩;rw[<-e];have s:T⊆aI R∩aA (H∪(P∪Q))∪((aA P\aI R)∪(aA Q\aI R)):=by
  simp only[T,aA,bX,jB,aR,bF,ag];tauto
 have v:=kk ((aC s).trans ((dK _ _).trans
  (jZ (dK ..) _)))
 push_cast at v;unfold hit;linarith only[a.loss,b'.loss,v]
def sep(c:Mm)(S:Lf n):=∀U∈S,∀V∈S,U≠V->4*#(U∩V)<=3*c
lemma Bx(a:Aa P R c D m f)(q':Aa Q R c D m f)(hc:0<c):
 ∃S⊆P∪Q,S⊆R.powersetCard c∧sep c S∧
 2*m-bigJ c P Q<=(#S:Ml)+2*D∧(#S:Ml)<=2*m:=by
 let L:=(P×ˢQ).filter λ z=>3*c<4*#(z.1∩z.2);let T:=λ A:Lf n=>(A.filter (λ U=>#U=c))\(A.filter λ U=>¬U⊆R);let Z:=T Q\L.image Prod.snd;have h (A:Lf n) (U)(u:U∈T A):U∈A∧U∈R.powersetCard c:=by
  obtain⟨v,t⟩:=ja u;obtain⟨y,g⟩:=jb v;exact⟨y,kc ⟨by_contra (λ p=>t (kb ⟨y,p⟩)),g⟩⟩
 have z U (u:U∈Z):=h Q U (ja u).1;have k U (u:U∈T P) V (v:V∈Z):4*#(U∩V)<=3*c:=by
  by_contra! e;exact(ja v).2 (ki ⟨(U,V),kb
   ⟨Zp ⟨(h P U u).1,(z V v).1⟩,e⟩,rfl⟩)
 have s:M8 (T P) Z:=by
  apply Zd;intro U u v;have l:=k U u U v;rw[inter_self,(jc (z U v).2).2] at l;omega
 refine⟨T P∪Z,mN (λ _ u=>dG _ (h P _ u).1)
  (λ _ u=>cF _ (z _ u).1),mN (λ _ u=>(h P _ u).2)
  (λ _ u=>(z _ u).2),?_,?_⟩
 ·intro U u V v ne
  rcases je u with u|u<;>rcases je v with v|v
  ·simp[R5 (a.dj (h P _ u).1 (h P _ v).1 ne)]
  ·exact k _ u _ v
  ·rw[cU];exact k _ v _ u
  simp[R5 (q'.dj (z _ u).1 (z _ v).1 ne)]
 have l (A:Lf n)(p:Aa A R c D m f):m<=#(T A)+D∧(#(T A):Ml)<=m:=by
  rw[<-p.count];refine⟨?_,kk (aC ss)⟩;refine lt ?_ (aa lf p.lost);exact_mod_cast (YF (s:=A.filter λ U=>#U=c) (t:=A.filter λ U=>¬U⊆R))
 have r:(#(T Q):Ml)<=#Z+bigJ c P Q:=by
  rw[show bigJ c P Q=(#L:Ml) by unfold bigJ num L;congr 2;ext;simp]
  exact_mod_cast (YF (s:=T Q) (t:=L.image Prod.snd)).trans (jZ iX _)
 have t:(#Z:Ml)<=#(T Q):=kk (aC ss);rw[cQ s,dI];constructor<;>linarith only[(l P a).1,(l P a).2,(l Q q').1,(l Q q').2,r,t]
lemma Bz(a:Ll n b H)(p:Aa P R (b-1) D m f)(q':Aa Q R (b-1) D m f)(v:Fin n):
 ((h6 (H∪(P∪Q)) v).card:Ml)<=1102*b:=by
 have z:=nearAt a v
 rw[h6_union,h6_union];refine lt (kk ((dK ..).trans (jZ
  ((dK ..).trans (kD (oO p.dj p.size v)
   (oO q'.dj q'.size v))) _))) ?_
 push_cast;linarith only[z,kk (cJ b 1)]
def Av(A:Lf n)(U:K n):=(univ:K n)\U.biUnion (h6 A)
def Aw(A S:Lf n):=S.biUnion λ U=>(Av A U).image (λ v=>insert v U)
def few(A:Lf n)(R:K n)(k l:Mm):=
 (R.powersetCard k).filter λ W=>#(aI W∩aA A)<=l
lemma Al{v:Fin n}(u:U∈A)(m:v∈Av A U):
 v∉U∧aI (insert v U)∩aA A=aI U∧LA (aA A) (insert v U)=jN U v:=by
 have r x (xU:x∈U):v∉h6 A x:=λ l=>(ja m).2 (Zb ⟨x,xU,l⟩);have j:v∉U:=λ k=>r v k (b7.mpr ⟨U,u,k,k⟩);have e:aI (insert v U)∩aA A=aI U:=by
  apply Yi
  ·intro E h
   obtain⟨w,y⟩:=jd h;obtain⟨l,g⟩:=jc w;refine kc ⟨?_,g⟩;intro a ha;rcases jf (l ha) with h|h
   ·subst a
    obtain⟨x,xE⟩:=Ze (show 0<#(E.erase v) by
     rw[eB ha,g];decide)
    obtain⟨ne,p⟩:=jg xE;exact(r x ((jf (l p)).resolve_left ne) (Cm A x
     (b7.mpr ⟨E,y,p,ha⟩))).elim
   exact h
  exact WH (pm (fC ..)) (gQ _ u)
 refine⟨j,e,?_⟩;unfold LA jN;rw[<-e];ext;simp
lemma CS{v:Fin n}(h:v∉U):#(jN U v)=#U:=by
 rw[jN,aI,aI,dV (pm (fC ..)),
  aP,aP,dR h,cS,
  jT,show 1+1=2 by rfl];simp
lemma Ap(u:U∈A)(t:#U=c){v:Fin n}(m:v∈Av A U):#(insert v U)=c+1∧p (aA A) (insert v U)=1/Lw c∧ #(aI (insert v U)∩aA A)=c.choose 2:=by
 obtain⟨j,e,r⟩:=Al u m;have w:#(insert v U)=c+1:=by rw[dR j,t]
 refine⟨w,?_,by rw[e,aI,aP,t]⟩
 rw[p,cI,r,CS j,t]
lemma Ar(hc:5<=c)(s:S⊆A)(k:S⊆R.powersetCard c)(h:sep c S):#(Aw A S)=∑U∈S,#(Av A U):=by
 have g U (u:U∈S):#U=c:=(jc (k u)).2;unfold Aw;rw[iC]
 ·refine aX rfl λ U u=>eY ?_
  intro v l w r e;change insert v U=insert w U at e;have z:v∈insert w U:=by rw[<-e];simp
  exact(jf z).resolve_right (Al (s u) l).1
 intro U u V v ne;apply Zd;intro W m l;obtain⟨a,t,rfl⟩:=ji m;obtain⟨e,y,z⟩:=ji l;have w:U∪V⊆insert a U:=mN (fC ..) (by rw[<-z];exact fC ..)
 have:=aC w;have:=(Ap (s u) (g U u) t).1;have:=h U u V v ne;have:=cA U V;have:=g U u;have:=g V v;omega
lemma Cb{G δ:Ml}(hd:Gd A G)(hD:0<=G)
 (tc:k<=b)(hr:2*(b+1)<=#R)
 (z:2*(b:Ml)^2*G<=#R*δ)(u:0<=δ):
 (#(d8 A R k 1):Ml)<=(R.card.choose k:Ml)*δ∧
 (#(d8 A R k 2):Ml)<=(R.card.choose k:Ml)*δ^2:=by
 exact⟨by simpa only[jO,show edgeFloor 1=1 by decide] using oR hd hD 1 tc hr z u,oR hd hD 2 tc hr z u⟩
variable {a a' t t' u:Ml}
lemma Bq(g:Rg n b x)(hx:x<=996/1000)(v:(n:Ml)-#R<=2*aV n*nu n b)
 (h:Bd n m 10000)(eq:q=m/nu #R (b-1)):
 q*nu #R (b-1)=m∧Bd n (q*nu n b) 3∧Bd n q (-5037):=by
 obtain⟨_,p,l,_⟩:=Wx g hx v;have e:q*nu #R (b-1)=m:=by rw[eq,bI _ p.ne']
 have z:0<=q:=by rw[eq];exact YU h.nn p.le
 have y:Bd n (q*nu n b) 3:=by
  have mn:m<=n:=h.ub.trans_eq (scN _)
  obtain⟨_,_,_,_,r⟩:=Vj g hx
  have f:Bd n 4 1:=(Dg g).sub (by norm_num) (by linarith[Ba g])
  refine ((f.mul (Dg g).sq).to (by norm_num)).sub (ak z (Bp g hx).nn) ?_
  apply gs _ (g5 g);linarith only[bj r z,bj l (show 0<=q*b^2 by positivity),
   bj (e.le.trans mn) (bH (b:Ml))]
 exact⟨e,y,extractRate g z y⟩
lemma As(g:Rg n b x)(k:S⊆R.powersetCard (b-1))(s:S⊆A)
 (h:sep (b-1) S)(d':∀v,(#(h6 A v):Ml)<=1102*b):
 let V:=Aw A S
 (∑W∈V,p (aA A) W)=(#V:Ml)*(1/Lw (b-1))∧
 (#S:Ml)*n<=#V+(#S:Ml)*(1102*(b:Ml)^2)∧#V<=#S*n:=by
 intro V;have hb:5<=b-1:=by
  have:=B0 g;omega
 constructor
 ·rw[<-aD,<-qS]
  refine aX rfl λ W m=>?_;obtain⟨U,u,l⟩:=Za m;obtain⟨v,e,rfl⟩:=ji l;exact(Ap (s u) (jc (k u)).2 e).2.1
 unfold V;rw[Ar hb s k h];constructor
 ·rw[fu,<-aD,<-qS,<-aD,<-qS,<-aH]
  refine aE λ U u=>?_;have r:=(YF (s:=(univ:K n)) (t:=U.biUnion (h6 A))).trans
   (jZ ek _)
  rw[bB] at r;apply(kk r).trans;rw[dI,fu];refine aa lf ((aE (λ v (_:v∈U)=>d' v)).trans ?_);rw[qS,aD,(jc (k u)).2];linarith only[aW (kk (cJ b 1)) (nz b)]
 simpa using aE (s:=S) (f:=λ U=>#(Av A U)) (g:=λ _=>n)
  λ U _=>by simpa using gA (Av A U)
lemma Ce(hc:5<=c)(s:S⊆A)(k:S⊆R.powersetCard c):
 (∑W∈few A R c 1∪S,p (aA A) W)=(∑W∈few A R c 1,p (aA A) W)+#S:=by
 have r U (u:U∈S):aI U⊆aA A:=gQ _ (s u);have d:M8 (few A R c 1) S:=by
  apply Zd;intro U y u;have z:=(jb y).2;rw[Zv (r U u),aI,aP,(jc (k u)).2] at z;exact((show 1<cS 5 2 by decide).trans_le (cH 2 hc)).not_ge z
 rw[kX d,aX (f:=p (aA A)) (g:=λ _=>1) (show S=S from rfl)
  (λ U u=>by simp[p,LA,cI,Lw,Zx (r U u)])]
 simp
set_option maxHeartbeats 1800000 in
lemma Bc{V T L X N M Y Z E δ:Ml}
 (p:0<N)(p':0<M)(l:M<=N)(w:0<=V)(e:q*V=m)(u:0<=q)(v:0<=T)(d':0<=L)
 (s:V*(1+L*(T/M))<=Y+V*δ^2*(1+L))(a:X<=T+2*D*L)(a':0<=X)
 (d0:0<=D)(z0:0<=Z)(z:2*m-J<=Z+2*D)(r:Z<=2*m)
 (b1:m*δ^2*E<=1/100000)(be:1+L<=E)
 (b2:q*m*L*X*(1/N)<=1/100000)
 (b3:m*L^2*D*(1/N)<=1/100000)(b4:q*D<=1/100000)
 (b5:q^2*m<=1/100000):
 2*m-2*q*m+2*m*L*X/N+2*q*(2*m-J)<=(1-exp (-(2*q)))*(Y+Z)+2/1000:=by
 let B:=1-exp (-(2*q));have j:B<=2*q:=by unfold B;linarith only[fg (-(2*q))]
 have i:2*q-2*q^2<=B:=by unfold B;linarith only[(rJ (show 0<=2*q by positivity)).1]
 have h:0<=B:=ZH (ZL (by linarith))
 have g:=bj s h;have m0:0<=m:=e ▸ ak u w;have f0:2*m-2*q*m<=B*V:=by
  rw[<-e];linarith only[aW i w]
 have f1:B*V<=2*m:=by rw[<-e];linarith only[aW j w]
 have g1:B*V*L*(T/N)<=B*V*L*(T/M):=bj (YQ v p' l) (by positivity)
 have g2:B*V*δ^2*(1+L)<=2/100000:=by
  linarith only[b1,bj be (show 0<=m*δ^2 by positivity),
   aW f1 (show 0<=δ^2*(1+L) by positivity)]
 have g3:2*m*L*X/N<=B*V*L*(T/M)+6/100000:=by
  have z1:=(aW f0 (show 0<=L*X/N by positivity))
  have z2:=bj (qY a p.le) (show 0<=B*V*L by positivity)
  have z3:=aW f1 (show 0<=D*L^2/N by positivity)
  simp only[es] at *;linarith only[g1,z1,z2,z3,b2,b3]
 have g4:2*q*(2*m-J)<=B*Z+8/100000:=by
  linarith only[bj z u,aW i (show 0<=Z by positivity),bj r (bH q),b4,b5]
 change _<=B*(Y+Z)+2/1000;linarith only[g3,g4,g,g2,f0]
lemma Bo(g:Rg n b x):0<d n∧Bd n (1/d n) (-19999):=by
 have l:=(bw g).1;have s:(n:Ml)*n<=4*d n:=by rw[d,cG];nlinarith
 have h:0<d n:=by nlinarith
 refine⟨h,Ae g h ?_⟩;have p:=(Be g).np;have z:4<=sc n 1:=by linarith[(Dg g).ub,Ba g]
 have r:sc n 1=(n:Ml)*n*sc n (-19999):=by
  conv_rhs=>rw[<-scN n,Br p,Br p]
  norm_num
 rw[r] at z;linarith only[z,aW s (show 0<=sc n (-19999) by unfold sc;positivity)]
lemma Bn(g:Rg n b x)(l:n<=2*#R):
 2*(b+1)<=#R∧0<d #R∧2*(b:Ml)^2*(1102*b)<=#R*sc n (-9990):=by
 have e:1000*b<=n:=by exact_mod_cast (bw g).2.2.1
 have y:=(bw g).2.1;have v:(n:Ml)<=2*#R:=by exact_mod_cast l
 have p:=(Be g).np;refine⟨by omega,by rw[d,cG];nlinarith[(bw g).1],?_⟩
 have z:=(Dg g).sq.mul (Dg g);have t:=((Dg g).sub (a':=4408) (by norm_num) (by linarith[Ba g])).mul z
 have w:sc n 10=(n:Ml)*sc n (-9990):=by
  conv_rhs=>rw[<-scN n,Br p]
  norm_num
 have k:=(t.to (u:=10) (by norm_num)).ub
 rw[w] at k;linarith only[k,aW v (show 0<=sc n (-9990) by unfold sc;positivity)]
lemma Cg(g:Rg n b x)(hx:x<=996/1000)(a:mI b k H j r)
 (h:Bd n (q*nu n b) 3)(u:0<=q):
 let D:=(↑(#H-j:Mm)*(b:Ml))
 Bd n D 9950∧q*D<=1/100000:=by
 intro D;have p:Bd n (bE n (-1/750)) (-13):=
  ⟨by unfold bE;positivity,jv h.np (by norm_num:(-1:Ml)/750<=-13/10000),h.np⟩
 have z:=aW a.2.2.2.2.2.1 (nz b);refine⟨(((((Z2 g).mul (Bp g hx)).mul p).mul (Dg g)).sub (by positivity) z).to (by norm_num),?_⟩
 unfold D;linarith only[bj z u,(((((Z2 g).mul h).mul p).mul (Dg g))).sm g (by norm_num)]
variable {l:Mm}{F T:Lf n}{w:K n->Ml}{z:Ml}
def Az(F:Lf n)(U W:K n):=LA F U∩LA F W
lemma Bk(F:Lf n)(U W:K n):
 (LA (F∪aI U) W=LA F W↔Az F U W=∅)∧
 p (F∪aI U) W=p F W*Lw #(Az F U W)∧
 Az F U W⊆aI (W∩U):=by
 have e:LA (F∪aI U) W=LA F W\Az F U W:=by ext;simp[LA,Az];tauto
 have h:Az F U W⊆LA F W:=cO;have d:=card_sdiff_add_card_eq_card h;rw[e];refine⟨⟨λ i=>?_,λ y=>by rw[y];simp⟩,?_,?_⟩
 ·rw[i] at d
  exact Zq (by omega)
 ·rw[p,e,p,cI,cI]
  conv_rhs=>lhs;rw[<-d,Lw,cr]
  unfold Lw;field_simp
 intro E i;obtain⟨a,b⟩:=jd i;obtain⟨s,t⟩:=jc (ja a).1;exact kc ⟨WH (jc (ja b).1).1 s,t⟩
lemma Ai(w:K n->Ml)(F:Lf n)(U W:K n):
 LD w F (aI U) W=if Az F U W=∅ then 0 else Tg w F W*Lw #(Az F U W):=by
 simp only[LD,(Bk F U W).1,(Bk F U W).2.1,Tg,aT]
lemma Cl(h:Az F U W≠∅):2<=#(W∩U):=by
 obtain⟨e,y⟩:=kn h;obtain⟨s,t⟩:=jc ((Bk F U W).2.2 y);exact t.ge.trans (aC s)
lemma Ay(e:W∈few A R k l)(a:l<=1)(b:w W=z)(p:0<=z):
 Tg w (aA A) W<=2*z*cx k:=by
 rw[Tg,b,Sv A (jc (jb e).1).2];have r:Su A W<=2:=by
  simpa[Su] using jv Hd2
   (show hit A W<=1 by unfold hit;exact_mod_cast (jb e).2.trans a)
 linarith only[bj r (ak p (cE k).le)]
set_option maxHeartbeats 1200000 in
lemma Af(g:Rg n b x)(u:#U<=b)(a:b<=k+1)(h:k<=b)
 (m:2<=j)(r:l<=1)(i:t<=4000)(y:j=2->t=0)
 (p:Bd n z (-t))(v:Bd n (z*nu n k) 10001)
 (e:S⊆few A R k l)(f:∀W∈S,w W=z)
 (o:∀W∈S,Az (aA A) U W≠∅->j<=#(W∩U)∧#(W∩U)<k):
 bill w (aA A) (aI U) S<=sc n (-9967-t):=by
 let T:=S.filter λ W=>Az (aA A) U W≠∅;have np:=(Be g).np;let d:=sc n 1;have dp:0<d:=by unfold d sc;exact jX (by linarith) _
 have q:=p.nn;have b0:=Ba g;have zz:0<=z/d:=YU q dp.le;have c:z/d*nu n k<=4*n:=by
  rw[du,bW dp];have e:(n:Ml)*d=sc n 10001:=by
   change (n:Ml)*sc n 1=_;rw[<-scN n,Br np];norm_num
  linarith only[e,v.ub,show 0<=sc n 10001 by unfold sc;positivity]
 have b1:=Tw (S:=T) (F:=aA A) (y:=(-9970-t)/10000) g u h a zz c;have y1:-997/1000<=(-9970-t)/10000∨-199/100<=(-9970-t)/10000∧∀W∈T,3<=#(W∩U):=by
  by_cases d:j=2
  ·left;rw[y d];norm_num
  exact Or.inr ⟨by linarith,λ W w=>(show 3<=j by omega).trans (o W (jb w).1 (jb w).2).1⟩
 have h1:=b1 y1 (by
  intro W w;obtain⟨s,l⟩:=jb w;have t:=(jc (jb (e s)).1).2;obtain⟨i,v⟩:=o W s l;refine⟨t,m.trans i,λ e=>?_,(jb (e s)).2.trans r⟩;rw[Zv e,t] at v;omega)
 have e1:bE n (-997/1000)=sc n (-9970):=by norm_num[sc,bE]
 have B:=(Dg g).mul p;have j:(b:Ml)*z*sc n (-9970)<=d*sc n (-9970-t):=by
  refine(aW B.ub (by unfold sc;positivity)).trans_eq ?_
  unfold d;rw[Br np,Br np];congr 1;ring
 have b2:Bd n (4*((b:Ml)+1)) 2:=((Dg g).sq.to (u:=2) (by norm_num)).sub (by positivity) (by nlinarith)
 have b3:4*((b:Ml)+1)*(d*sc n (-9970-t))<=sc n (-9967-t):=by
  refine(aW b2.ub (by unfold d sc;positivity)).trans_eq ?_
  unfold d;rw[Br np,Br np];congr 1;ring
 unfold bill;rw[<-dT (show T⊆S from aJ _ _) (by
  intro W h i;rw[Ai,aZ (by by_contra k;exact i (kb ⟨h,k⟩))])]
 refine lt (b:=d*∑W∈T,z/d*ThinCalc.p (aA A∪aI U) W) ?_ ?_
 ·rw[XV]
  refine aE λ W h=>gN ?_;rw[LD,bA (mt (Bk ..).1.mp (jb h).2),f W (jb h).1,<-aT,gZ _ dp.ne']
 rw[e1] at h1;change _<=2*(((b:Ml)+1)*sc n (-9970-t)+_) at h1;have H:=bj h1 dp.le;have v1:=bj j (show 0<=(b:Ml)+1 by positivity)
 have de:d*(z/d)=z:=gZ _ dp.ne'
 linear_combination H+2*v1+b3+2*((b:Ml)+1)*b*sc n (-9970)*de
lemma At(a:Aa P R c D m f)(d':Aa Q R c D m f)(s:S⊆P∪Q)
 (sa:S⊆A)(W:K n): #((Aw A S).filter λ U=>Az (aA A) W U≠∅)<=#W*(#W*2):=by
 let Y:=λ x=>S.filter λ V=>x∈V;have j x:#(Y x)<=2:=by
  have i (P:Lf n)(d:ev P):#(P.filter λ V=>x∈V)<=1:=by
   refine iQ.mpr λ U u V v=>by_contra λ h=>?_;exact Zc (d (jb u).1 (jb v).1 h)
    (jb u).2 (jb v).2
  unfold Y;refine(aC (jS _ s)).trans ?_;rw[filter_union];exact(dK ..).trans (kD (i P a.dj) (i Q d'.dj))
 refine lt (b:=#(W.biUnion λ v=>W.biUnion λ x=>(Y x).image (insert v)))
  (aC ?_) ?_
 ·intro U l
  obtain⟨u,n⟩:=jb l;obtain⟨V,g,m⟩:=Za u;obtain⟨v,h,rfl⟩:=ji m;obtain⟨E,z⟩:=kn n;obtain⟨r,t⟩:=jd z;obtain⟨l,p⟩:=jc (ja r).1;rw[(Al (sa g) h).2.2] at t;obtain⟨y,q⟩:=ja t;have o:v∈E:=by
   by_contra m;exact q (kc ⟨λ x u=>(jf ((jc y).1 u)).resolve_left
    (by rintro rfl;contradiction),p⟩)
  obtain⟨x,r⟩:=Ze (show 0<#(E.erase v) by rw[eB o,p];decide)
  obtain⟨e,u⟩:=jg r;exact Zb ⟨v,l o,Zb ⟨x,l u,ki ⟨V,kb
   ⟨g,(jf ((jc y).1 u)).resolve_left e⟩,rfl⟩⟩⟩
 refine ek.trans ?_;simpa using aE (s:=W) (g:=λ _=>#W*2) (f:=λ v=>(W.biUnion
  λ x=>(Y x).image (insert v)).card) λ v _=>ek.trans
  (by simpa using aE (s:=W) (f:=λ x=>#((Y x).image (insert v))) (g:=λ _=>2) λ x _=>iX.trans (j x))
def Ah(A:Lf n)(W:K n):=#(aI W∩aA A)<=1
lemma Au(g:Rg n b x)(s:S⊆A)(k:S⊆R.powersetCard (b-1))
 (h:sep (b-1) S)(w:Ah A W∨W∈Aw A S)(u:U∈Aw A S)(ne:U≠W):
 p (aA A∪aI W) U<=sc n (-4900):=by
 let c:=b-1;obtain⟨V,m,l⟩:=Za u;obtain⟨v,t,rfl⟩:=ji l;have e:#V=c:=(jc (k m)).2;have i:=(Al (s m) t).1;let C:=Az (aA A) W (insert v V);have d:4*#C<=3*c+4:=by
  by_cases z:C=∅
  ·simp[z]
  have q:C⊆jN (W∩V) v:=by
   intro E l;obtain⟨r,j⟩:=jd l;rw[(Al (s m) t).2.2] at j;obtain⟨a,n⟩:=ja j;obtain⟨y,o⟩:=jc a;have b:=(jc (ja r).1).1;exact ka ⟨kc ⟨λ x p=>kf
    ((jf (y p)).imp_right λ t=>kd ⟨b p,t⟩),o⟩,
    λ h=>n (pm cO h)⟩
  have r:=aC q;rw[CS (λ l=>i (jd l).2)] at r;rcases w with w|w
  ·have l:=(aC (show aI (W∩V)⊆aI W∩aA A from WH
    (pm aN) ((pm cO).trans
    (gQ _ (s m))))).trans w
   rw[aI,aP] at l;have y:#(W∩V)<3:=jI λ p=>
    ((show 1<cS 3 2 by decide).trans_le (cH _ p)).not_ge l
   have:=B0 g;unfold c;omega
  obtain⟨B,r',y⟩:=Za w;obtain⟨x,m',rfl⟩:=ji y;by_cases e':B=V
  ·subst B
   obtain⟨E,l⟩:=kn z;have a:=(Bk (aA A) (insert x V) (insert v V)).2.2 l;have b:(insert v V)∩(insert x V)⊆V:=by
    intro z i;rcases jd i with⟨j,k⟩
    simp only[gM] at j k;grind
   exact((ja (jd l).1).2
    (Zb ⟨V,s m,pm b a⟩)).elim
  have l:=(aC (show(insert x B)∩V⊆insert x (B∩V) by
   intro z i;simp only[aR,gM] at *;tauto)).trans (YB ..)
  have:=h B r' V m e';omega
 rw[(Bk ..).2.1,(Ap (s m) e t).2.1];have bp:1<=b:=by have:=(bw g).2.1;omega
 have y:4*(#C:Ml)<=3*c+4:=by exact_mod_cast d
 have np:=g5 g;change 1/Lw c*Lw #C<=_;unfold Lw sc;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),ko (by norm_num) (by positivity),mY,
  hL,hL,eX (show(0:Ml)<n by linarith[(bw g).1])]
 have r:(c:Ml)=(b:Ml)-1:=by unfold c;rw[gX bp,no]
 have lp:=show 0<=log 2 by linarith[gG]
 rw[r] at y ⊢;linarith only[g.big,(dN g.big).2.2.2.2,aW g.bL.1 lp,aW y lp,hI]
lemma Bd.rel(h:Bd n a t)(g:Rg n b x)(k:t+1<=u):1000*a<=sc n u:=
 (((cn g (by norm_num) (by norm_num:(1000:Ml)<=100000)).mul h).to
  (show 1+t<=u by linarith)).ub
lemma Aq(g:Rg n b x)(a:Aa P R (b-1) D m f)(d':Aa Q R (b-1) D m f)
 (s:S⊆P∪Q)(sa:S⊆A)(k:S⊆R.powersetCard (b-1))(h:sep (b-1) S)
 (r:Ah A W∨W∈Aw A S)(i:#W<=b)(y:∀U,w U<=1):
 bill w (aA A) (aI W) ((Aw A S).erase W)<=sc n (-4800):=by
 let Z:=λ U=>Az (aA A) W U≠∅;unfold bill;rw[<-dT (aJ Z _) (by
  intro U u l;rw[Ai,aZ (by by_contra j;exact l (kb ⟨u,j⟩))])]
 refine lt (b:=∑_∈((Aw A S).erase W).filter Z,sc n (-4900)) (aE ?_) ?_
 ·intro U u
  obtain⟨e,m⟩:=jg (jb u).1;rw[LD,bA (mt (Bk ..).1.mp (jb u).2)];exact(dQ (p0 ..) (y U)).trans (Au g sa k h r m e)
 rw[qS,aD];have j:=(aC (jS Z (fV W _))).trans (At a d' s sa W);have v:=(Dg g).sub (nz _) (kk i);have t:=(v.mul (v.mul (Z2 g))).sub
  (a':=((((Aw A S).erase W).filter Z).card:Ml)) (nz _) (by exact_mod_cast j)
 exact((t.mul (Aj g _)).to (by norm_num)).ub
lemma Ad(g:Rg n b x)(i:#W<=b)
 (e:S⊆few A R (b-1) 1)(f:∀U∈S,w U=z)
 (l:Bd n z (-4000))(h:Bd n (z*nu n (b-1)) 10001):
 bill w (aA A) (aI W) (S.erase W)<=sc n (-9967)+
  if #W=b then b*z else 0:=by
 let c:=b-1;let L:=λ U:K n=>#(U∩W)<c;let V:=(S.erase W).filter λ U=>¬L U;have r U (u:U∈V):U⊆W∧#U=c:=by
  obtain⟨t,d⟩:=jb u;have y:#U=c:=(jc (jb (e (jg t).2)).1).2;have j:U∩W=U:=aL aN (by rw[y];exact Xr d)
  exact⟨Zu j,y⟩
 have p:bill w (aA A) (aI W) V<=if #W=b then b*z else 0:=by
  split
  next m=>
   have g0:V⊆W.powersetCard c:=λ U u=>kc (r U u);have v:=aC g0;unfold c at v;rw[aP,m,jV (show 1<=b by have:=B0 g;omega),jT] at v
   refine lt (b:=∑_∈V,z) (aE ?_) ?_
   ·intro U u
    rw[LD,f U (jg (jb u).1).2];split
    ·exact l.nn
    exact eT l.nn (by
     unfold p cI Lw;exact YR zo (po (by norm_num)))
   rw[qS,aD];exact aW (kk v) l.nn
  next m=>
   have v:V=∅:=by
    apply kK;intro U u;obtain⟨x,a⟩:=r U u;exact(jg (jb u).1).1 (aL x (by unfold c at a;omega))
   simp[v,bill]
 have j:=Af (j:=2) (t:=0) g i (by omega:b<=b-1+1) (cJ b 1) lf lf
  (by norm_num) (λ _=>rfl) (l.to (by norm_num)) h
  (((aJ L (S.erase W)).trans (fV _ _)).trans e)
  (λ U u=>f U (jg (jb u).1).2) (λ U u a=>⟨Cl a,(jb u).2⟩)
 rw[N6] at j;unfold bill;rw[<-gi _ L];exact aa j p
def kr(w:K n->Ml)(F S:Lf n)(U W:K n):=
 if U=W then 0 else up w F S U W
def Bv(w:K n->Ml)(F S:Lf n)(U:K n)(A:Lf n):=∑W∈A,kr w F S U W
lemma Bs(w:K n->Ml)(F S:Lf n)(U W:K n):kr w F S U W=kr w F S W U:=by
 simp only[kr,up,eq_comm (a:=U),max_comm (hi w F S U W)]
lemma Ci(p:∀U,0<=w U)(F:Lf n)(U W:K n):0<=LD w F (aI U) W:=UE _ _ _ (p _)
lemma Bt(p:∀U,0<=w U)(l:Tg w F U<=1):0<=kr w F S U W:=by
 unfold kr;split;exact lf;apply le_max_of_le_left;refine YU (ak (ak (p _) (p0 ..)) ?_) (ZH l);unfold top;split;exact lf;exact ak (p _) (dX (ZH (pd ..)) (ak (p0 ..)
  (WU λ j _=>Ci p _ _ _)))
lemma KB(p:∀U,0<=w U)(e:0<=a)(s:a<=1/10)
 (l:Tg w F U<=a)(r:Tg w F W<=a)
 (h:bill w F (aI U) S<=1+a)(j:bill w F (aI W) S<=1+a)
 (d:1<=t)(y:t<=2)
 (m:t=1∨#(Az F U W)<=1∧bill w F (aI U) S<=a∧bill w F (aI W) S<=a):
 t*kr w F S U W<=(1+10*a)*Tg w F U*LD w F (aI U) W:=by
 have i x:0<=Tg w F x:=ak (p x) (p0 ..);by_cases v:U=W
 ·rw[kr,aZ v,ei]
  exact ak (ak (by positivity) (i U)) (Ci p ..)
 rw[kr,bA v,up,Ai];have c:Az F W U=Az F U W:=cU ..;by_cases b:Az F U W=∅
 ·simp[hi,top,(Bk F U W).1,(Bk F W U).1,c,b]
 rw[bA b,mul_max_of_nonneg _ _ (by linarith:0<=t)]
 have z:1<=Lw #(Az F U W):=po (by norm_num)
 have k {X Y:K n}(q:Az F X Y=Az F U W)
  (l:Tg w F X<=a)(h:bill w F (aI Y) S<=1+a)
  (o:t=1∨#(Az F U W)<=1∧bill w F (aI Y) S<=a):
  t*hi w F S X Y<=(1+10*a)*Tg w F X*(Tg w F Y*Lw #(Az F U W)):=by
  let P:=Lw #(Az F U W);have g:t*(P-1+bill w F (aI Y) S)<=(1+10*a)*P*(1-Tg w F X):=by
   have z':0<=P:=lt zo z;have u:=bj l (show 0<=(1+10*a)*P by positivity)
   have y':=(aW s (show 0<=a*P by positivity))
   rcases o with rfl|⟨i1,i2⟩
   ·change 1<=P at z
    linarith only[u,y',h,bj z e,e]
   have i1:#(Az F U W)=1:=le_antisymm i1 (Zf (kn b));have r:P=2:=by simp[P,Lw,i1]
   rw[r] at u y' ⊢;linarith only[u,y',bj i2 (show 0<=t by linarith),s,e,y,aW y e]
  have j:=bj g (ak (i X) (i Y));have d:0<1-Tg w F X:=by linarith
  unfold Tg at d;rw[hi,top,bA (mt (Bk ..).1.mp (by rwa[q])),(Bk ..).2.1,q,<-hJ,
   bW d]
  unfold Tg P at j;unfold Tg;linarith only[j]
 apply max_le
 ·exact k rfl l j (m.imp_right λ y=>⟨y.1,y.2.2⟩)
 refine(k c r h (m.imp_right λ y=>⟨y.1,y.2.1⟩)).trans_eq ?_;ring
lemma An{V:Lf n}:
 LB (up w F S) (T∪V)=LB (up w F S) T+
  (∑U∈V\T,(Bv w F S U T+Bv w F S U (V\T)/2)):=by
 have l:M8 T (V\T):=Zd λ _ u v=>(ja v).2 u;have k:(∑U∈T,Bv w F S U (V\T))=∑U∈V\T,Bv w F S U T:=by
  unfold Bv;rw[fE];exact aX rfl λ _ _=>aX rfl λ _ _=>Bs ..
 conv_lhs=>rw[show T∪V=T∪(V\T) by ext;simp]
 change (∑U∈T∪(V\T),Bv w F S U (T∪(V\T)))/2=(∑U∈T,Bv w F S U T)/2+_;have e U:Bv w F S U (T∪(V\T))=Bv w F S U T+Bv w F S U (V\T):=kX l;simp only[e,kX l,aH,<-lS,k];ring
lemma Ao{V:Lf n}(p:∀U∈V,∀W,0<=kr w F S U W)
 (h:∀U∈V,Bv w F S U (T∪V)<=Tg w F U*t)(d:0<=t)(u:∀U,0<=w U):
 LB (up w F S) (T∪V)<=LB (up w F S) T+(∑U∈V,Tg w F U)*t:=by
 rw[An,WS];apply aa lf;refine lt ?_ (ao (show V\T⊆V from ss)
  (λ U _ _=>ak (ak (u _) (p0 ..)) d))
 refine aE λ U l=>lt ?_ (h U (ja l).1);have z:0<=Bv w F S U (V\T):=WU λ W _=>p U (ja l).1 W;rw[show T∪V=T∪(V\T) by ext;simp]
 unfold Bv at *;rw[kX (Zd λ _ u v=>(ja v).2 u:M8 T (V\T))];linarith only[z]
lemma Bi(g:Rg n b x)(i:#U=c)
 (p:0<=z)(s:T⊆few A R c 0)(e:∀W∈T,w W=z):
 bill w (aA A) (aI U) (T.filter λ W=>#(W∩U)<=2)<=2*z*nu n c*(d c*(d c/d n)):=by
 let L:=T.filter λ W=>#(W∩U)<=2;have h:L⊆gU n c:=by
  intro W l;exact kc ⟨bT _,
   (jc (jb (s (jb l).1)).1).2⟩
 refine lt (b:=∑W∈L,2*z*cx c*hit {U} W) (aE ?_) ?_
 ·intro W l
  obtain⟨t,r⟩:=jb l;rw[Ai];split
  ·exact ak (ak (by positivity) (cE c).le) (oY ..)
  next n=>
   have k:=aC (Bk (aA A) U W).2.2;rw[aI,aP] at k;have a:=(jb (s t)).2;have y:1<=hit {U} W:=by
    obtain⟨E,j⟩:=kn n;obtain⟨v,u⟩:=jd j;have p:E∈aI W∩aA {U}:=kd
     ⟨(ja u).1,Zb ⟨U,jy _,(ja v).1⟩⟩
    unfold hit;exact_mod_cast Zf ⟨E,p⟩
   have d:=(k.trans (cH 2 r)).antisymm
    ((by decide:cS 2 2<=1).trans (Zf (kn n)))
   rw[Tg,e W t,Sv A (jc (jb (s t)).1).2,d];norm_num[Lw,Su,hit,Yd a,cS];unfold hit at y;linarith only[bj y (ak p (cE c).le)]
 have u:=ao (f:=λ W=>2*z*cx c*hit {U} W) h
  λ W _ _=>ak (ak (by positivity) (cE c).le) (oY ..)
 refine u.trans_eq ?_;have v:hit {U} univ=d c:=by
  rw[hit,ZN (cR _)];simp[aA,aI,d,i]
 have l:=oG {U} univ c (by rw[bB];exact(Bo g).1)
 rw[v,bB] at l;rw[<-XV,gU,l,<-μeq];unfold gU;ring
lemma Bj(p:0<=z)(e:∀W∈aI (univ:K n),w W=z)(T:Lf n)
 (h:T⊆aI univ)(U:K n)(F:Lf n):
 bill w F (aI U) T<=z*d #U:=by
 unfold bill;rw[<-dT (aJ (λ W=>W∈aI U) T) (by
  intro W l i;rw[Ai,aZ];apply kK;intro E t;obtain⟨a,b⟩:=jd t;have s:=(jc (ja b).1);have r:E=W:=aL s.1 (by rw[s.2,(jc (h l)).2])
  exact i (kb ⟨l,r ▸ (ja a).1⟩))]
 refine lt (b:=∑_∈T.filter (λ W=>W∈aI U),z) (aE ?_) ?_
 ·intro W i
  rw[LD,e _ (h (jb i).1)];split
  ·exact p
  exact eT p (YR zo (po (by norm_num)))
 rw[qS,aD,cY z];apply aW _ p;simpa[aI,d] using kk (aC
  (show T.filter (λ W=>W∈aI U)⊆aI U from λ _ m=>(jb m).2))
structure Ac(w:K n->Ml)(F S:Lf n)(b:Mm)(a:Ml):Prop where
 nn:∀U,0<=w U
 pos:0<=a
 sm:a<=1/10
 v:∀U∈S,Tg w F U<=a
 cost:∀U∈S,bill w F (aI U) S<=(if #U=b then 1 else 0)+a
lemma Ac.row(h:Ac w F S b a)(i:U∈S)(s:T⊆S)
 (e:1<=t)(y:t<=2)(o:t=1∨#U≠b∧∀W∈T,#W≠b∧#(Az F U W)<=1):
 t*Bv w F S U T<=(1+10*a)*Tg w F U*bill w F (aI U) (T.erase U):=by
 unfold Bv bill;have l:(∑W∈T.erase U,kr w F S U W)=(∑W∈T,kr w F S U W):=by
  refine dT (fV ..) ?_;intro W w h;by_cases r:W=U
  ·simp[kr,r]
  exact(h (kg ⟨r,w⟩)).elim
 rw[<-l,XV,XV];refine aE λ W m=>?_;have r:=(jg m).2;have j V (v:V∈S):bill w F (aI V) S<=1+a:=by
  refine(h.cost V v).trans ?_;split<;>norm_num
 refine KB h.nn h.pos h.sm (h.v U i) (h.v W (s r)) (j U i) (j W (s r)) e y ?_;rcases o with d|⟨d,l⟩
 ·exact Or.inl d
 exact Or.inr ⟨(l W r).2,by simpa[d] using h.cost U i,by simpa[(l W r).1] using h.cost W (s r)⟩
lemma Ac.simple(h:Ac w F S b a)(i:U∈S)(s:T⊆S)
 (l:bill w F (aI U) (T.erase U)<=t):
 Bv w F S U T<=Tg w F U*((1+10*a)*t):=by
 have r:=h.row i s lf (by norm_num) (Or.inl rfl)
 rw[Wc] at r;have p:=h.pos;refine r.trans ?_;rw[dZ,<-aT];exact bj l (ak (by positivity) (ak (h.nn _) (p0 ..)))
lemma Ac.nnK(h:Ac w F S b a)(s:T⊆S):
 ∀U∈T,∀W,0<=kr w F S U W:=λ U u W=>Bt h.nn ((h.v U (s u)).trans (h.sm.trans (by norm_num)))
lemma Cj(u:∀U,0<=w U)(F:Lf n)(U:K n)(S T:Lf n):
 bill w F (aI U) ((S∪T).erase U)<=bill w F (aI U) (S.erase U)+bill w F (aI U) (T.erase U):=by
 unfold bill;rw[erase_union_distrib,<-fP];exact bJ (WU λ _ _=>Ci u ..)
set_option maxHeartbeats 1800000 in
lemma Bw(g:Rg n b x)(hx:x<=996/1000)(mb:Bd n m 10000)(bq:Bd n (q*nu n b) 3)
 (hd:Bd n t (-9995))(db:Bd n a 2):
 let d:=sc n (-3000);let y:=1+10*d;let l:=sc n (-9964)
 2*m*(y*(t*a+(2*m+sc n 9982)*(a*(a/OMA.S_erdos_1156.d n))/2+sc n (-13967)/2))+
 sc n 15*(y*l)+nu n b*(y*(b*(2*q)+l))+sc n 4*(y*sc n (-4500))
 <=2*q*b*nu n b+2*t*m*a+2*m^2*a^2/OMA.S_erdos_1156.d n+69/100000:=by
 intro d y l;have u:=Aj g (-3000);have r:=Aj g (-9964);have z:=Bp g hx;have i:=(Bo g).2;have k1:=((mb.mul (Aj g 9982)).mul (db.sq.mul i)).sm g (by norm_num)
 have k2:=(mb.mul (Aj g (-13967))).sm g (by norm_num)
 have k3:=((Aj g 15).mul r).sm g (by norm_num)
 have k4:=(z.mul r).sm g (by norm_num)
 have k5:=((Aj g 4).mul (Aj g (-4500))).sm g (by norm_num)
 have k6:=((bq.mul (Dg g)).mul u).sm g (by norm_num)
 have k7:=(((hd.mul mb).mul db).mul u).sm g (by norm_num)
 have k8:=(((mb.sq.mul db.sq).mul i).mul u).sm g (by norm_num)
 have y0:0<=y:=by unfold y d sc;positivity
 have s:y<=11/10:=by unfold y d;linarith only[u.sm g (by norm_num)]
 have h1:=bj k1 y0;have h2:=bj k2 y0;have h3:=bj k3 y0;have h4:=bj k4 y0;have h5:=bj k5 y0;simp only[l,y,d,es] at h1 h2 h3 h4 h5 k6 k7 k8 s ⊢;linarith only[h1,h2,h3,h4,h5,k6,k7,k8,s]
lemma Ax(i:U∈few A R c 0)(h:w U=z):Tg w (aA A) U=z*cx c:=by
 have a:=(jb i).2;rw[Tg,h,Sv A (jc (jb i).1).2];simp[Su,hit,Yd a]
lemma Bm(h:∀U∈few A R c 0,w U=z)(l:0<=z):
 (∑U∈few A R c 0,Tg w (aA A) U)<=z*nu #R c:=by
 rw[aX rfl (λ U i=>Ax i (h U i)),qS,aD,dZ];apply bj _ l;refine(aW (kk (aC (show few A R c 0⊆R.powersetCard c from
  aJ ..))) (cE c).le).trans_eq ?_
 rw[aP];rfl
lemma Ck(A:Lf n)(R:K n)(c:Mm):few A R c 0⊆few A R c 1:=
 λ U h=>kb ⟨(jb h).1,lt (jb h).2 (by decide)⟩
set_option maxHeartbeats 1400000 in
lemma Bl(g:Rg n b x)(hb:c+1=b)(p:Ac w (aA A) S b (sc n (-3000)))
 (wb:∀W∈aI (univ:K n),w W=t)(wc:∀W∈few A R c 0,w W=z)
 (i:aI univ∪few A R c 0⊆S)
 (a:Bd n z (-4000))(y:Bd n (z*nu n c) 10001)(hn:0<=u)
 (de:t<=2*u)(te:0<=t)(mn:0<=m)(j:z*nu #R c<=2*m)(l:z*nu n c<=2*m+sc n 9982):
 let d':=sc n (-3000)
 LB (up w (aA A) S) (aI univ∪few A R c 0)<=
 2*m*((1+10*d')*(u*d c+(2*m+sc n 9982)*(d c*(d c/d n))/2+sc n (-13967)/2)):=by
 intro d';let F:=aA A;let E:=aI (univ:K n);let C:=few A R c 0;let Y:=1+10*d';let L:=u*d c+(2*m+sc n 9982)*(d c*(d c/d n))/2+sc n (-13967)/2;have b0:=B0 g;have y0:0<=Y:=by unfold Y d' sc;positivity
 have t0:0<=L:=by unfold L d sc;positivity
 have be U (h:U∈E):#U=2:=(jc h).2;have bc U (h:U∈C):#U=c:=(jc (jb h).1).2;have e0:LB (up w F S) E<=0:=by
  apply YV _ (by norm_num)
  refine WV λ U v=>?_;have z:bill w F (aI U) (E.erase U)<=0:=by
   refine WV λ W m=>?_;obtain⟨j,l⟩:=jg m;rw[Ai,aZ];by_contra k;have h:=Cl k;have s:W∩U=W:=aL aN (by rw[be W l];exact h)
   exact j (aL (Zu s) (by rw[be W l,be U v]))
  simpa[Bv,kr,F] using p.simple (i (dG _ v)) (fK.trans i) z
 have dis:M8 E C:=Zd λ U h y=>by have:=be U h;have:=bc U y;omega
 rw[An,cj dis.symm];refine(aa e0 (show(∑U∈C,(Bv w F S U E+Bv w F S U C/2))<=2*m*(Y*L) from ?_)).trans_eq (ir _);refine lt (b:=(∑U∈C,Tg w F U)*(Y*L)) ?_ (aW ((Bm wc a.nn).trans j) (ak y0 t0));rw[WS];refine aE λ U v=>?_;have uc:=bc U v;have us:=i (cF _ v);have zp:=a.nn;have d0:0<=d c:=nz _;let B:=Y*Tg w F U;have b1:0<=B:=ak y0 (ak (p.nn _) (p0 ..));have two (T:Lf n)(s:T⊆S)(h:∀W∈T,#W≠b∧#(W∩U)<=2):
  2*Bv w F S U T<=B*bill w F (aI U) T:=by
  refine(p.row us s (by norm_num) lf (Or.inr ⟨by omega,?_⟩)).trans
   (bj (ao (fV ..) λ W _ _=>Ci p.nn ..) b1)
  intro W m;have k:=aC (Bk F U W).2.2;rw[aI,aP] at k;exact⟨(h W m).1,(k.trans (cH 2 (h W m).2)).trans (by decide)⟩
 have he:=two E (fK.trans i) λ W m=>by
  have:=be W m;exact⟨by omega,(aC aN).trans_eq this⟩
 have e:=Bj te wb E (Subset.refl _) U F;rw[uc] at e;let r:=λ W:K n=>#(W∩U)<=2;have cs:C⊆S:=gP.trans i;have le:=(two (C.filter r) ((aJ ..).trans cs) λ W m=>
  ⟨by have:=bc W (jb m).1;omega,(jb m).2⟩).trans
   (bj (Bi g uc zp (Subset.refl C) wc) b1)
 let T:=C.filter λ W=>¬r W;have sub:T⊆C:=aJ ..;have z:=Af (j:=3) g (U:=U) (by omega) (by omega:b<=c+1) (by omega:c<=b)
  (by decide) (by decide:0<=1) lf (by omega) a y ((fV U T).trans sub)
  (λ W i=>wc W (sub (jg i).2)) (by
   intro W w _;obtain⟨ne,k⟩:=jg w;have l:=jb k |>.2;have q:=bc W (sub k);unfold r at l;refine⟨by omega,jI λ h=>ne ?_⟩
   exact aL (Zu (aL
    aN (by omega))) (by omega))
 rw[show(-9967:Ml)-4000=-13967 by norm_num] at z
 have zw:=p.row us (sub.trans cs) lf (by norm_num) (Or.inl rfl)
 rw[Wc] at zw;have ww:=zw.trans (bj z b1);have Zc:=bj (aW l (show 0<=d c*(d c/d n) by unfold d;positivity)) b1
 have ne:=bj (e.trans (aW de d0)) b1;have rr:Bv w F S U C=Bv w F S U (C.filter r)+Bv w F S U T:=
  (gi ..).symm
 simp only[F,B,Y,L,d'] at *;linarith only[rr,ww,le,he,ne,Zc]
lemma Bh(g:Rg n b x)(hx:x<=996/1000)(l:(n:Ml)-#R<=2*aV n*nu n b)
 (h:Bd n m 10000)(p:0<=t)(w:q=m/nu #R (b-1))(u:t<=2*f/d n)(j:f<=(n:Ml)*d (b-1)):
 let z:=1-exp (-(2*q))
 Bd n (q*nu n b) 3∧0<=q∧Bd n t (-9995)∧Bd n z (-5000)∧
 Bd n (z*nu n (b-1)) 10001∧z*nu #R (b-1)<=2*m∧
 z*nu n (b-1)<=2*m+sc n 9982∧z<=2*q:=by
 intro z;obtain⟨eq,a,r⟩:=Bq (R:=R) g hx l h w;have nn:=Be g;have nt:=(Bo g).2;have gX:=Bp g hx;have t0:Bd n t (-9995):=by
  refine((((Z2 g).mul (nn.mul (Bb g (cJ b 1)))).mul nt).to (by norm_num)).sub p ?_
  rw[<-hJ,XQ];exact u.trans (qY (bj j (by norm_num)) (nz _))
 have zp:0<=z:=ZH (ZL (by linarith[r.nn]))
 have ze:z<=2*q:=by unfold z;linarith only[fg (-(2*q))]
 obtain⟨p8,v,y,s⟩:=Wx g hx l;have de:z*nu #R (b-1)<=2*m:=by linarith only[aW ze v.le,eq]
 have d:=bj y zp;have me:z*nu n (b-1)<=4*m:=by linarith only[d,de]
 have c:=((cn g (by norm_num) (by norm_num:(4:Ml)<=100000)).mul h).sub (ak zp p8.le) me
 refine⟨a,r.nn,t0,(((Z2 g).mul r).sub zp ze).to (by norm_num),c.to (by norm_num),de,?_,ze⟩
 have b':Bd n (aV n) 10:=by convert Aj g 10 using 1;norm_num[aV,bE,sc]
 have i:=(((cn g (by norm_num) (by norm_num:(12:Ml)<=100000)).mul b'.sq).mul gX).to (u:=9982) (by norm_num)
 have k:=h.ub;rw[scN] at k;apply eG _ (show(0:Ml)<n by linarith[nn.np])
 linarith only[bj s zp,aW de nn.nn,aW i.ub nn.nn,aW (me.trans (bj k (by norm_num)))
  (show 0<=aV n^2*nu n b from ak (bH _) gX.nn)]
set_option maxHeartbeats 8000000 in
lemma commonRows (g:Rg n b x)(hx:x<=996/1000)(a:Ll n b H)
 {M h:Ml}(u:Aa P (cC H) (b-1) D M f)(v:Aa Q (cC H) (b-1) D M f)
 (s:S⊆P∪Q)(y:S⊆(cC H).powersetCard (b-1))(o:sep (b-1) S)
 (su:(#S:Ml)<=2*M)(mb:Bd n m 10000)
 (eq:q=m/nu #(cC H) (b-1))(hs:h<=0)(he:-h<=2*f/d n):
 let c:=b-1
 let A:=H∪(P∪Q)
 let T:=(few A univ b 0∪Aw A S)∪(few A (cC H) c 1∪S)∪aI univ
 LB (up (LF b h q 2) (aA A) T) T<=
 2*q*b*nu n b-2*h*m*d c+2*m^2*d c^2/d n+69/100000:=by
 intro c A T
 let R:=cC H;let F:=aA A
 have big:=B0 g;have hc:5<=c:=by unfold c;omega
 have hb:c+1=b:=by unfold c;omega
 have gn:=Be g;obtain⟨ls,ln⟩:=Cf g hx a
 have sa:S⊆A:=s.trans gP;have deg:=Bz a u v
 have hd:Gd A (1102*b):=λ v=>(kk (aC (Cm A v))).trans (deg v)
 have vp U (r:U∈Aw A S):#U=b∧p F U=1/Lw c∧#(aI U∩F)=c.choose 2:=by
  obtain⟨W,v,l⟩:=Za r;obtain⟨x,m,rfl⟩:=ji l;have d:=Ap (sa v) (jc (y v)).2 m;exact⟨d.1.trans hb,d.2⟩
 have hp:=ZD hs;have k:=y;let w:=LF (n:=n) b h q 2;let z:=1-exp (-(2*q));let α:=1-exp (2*h);let l:=sc n (-9964);let e:=sc n (-3000);let y:=1+10*e;let E:=aI (univ:K n);let C:=few A R c 0;let G:=few A R c 1;let L:=G\C;let X:=few A univ b 0;let V:=Aw A S;let T1:=E∪C;let T2:=T1∪L;let T3:=T2∪X;let T4:=T3∪V;have te:T=T4∪S:=by
  have j:C⊆G:=Ck ..;change X∪V∪(G∪S)∪E=E∪C∪(G\C)∪X∪V∪S;ext U;have:U∈C->U∈G:=λ u=>j u;simp only[bF,ag];tauto
 change LB (up w F T) T<=_;rw[te];have μ:=Bp g hx;obtain⟨qμ,qp,h0,z0,z1,z2,z3,z4⟩:=Bh (R:=R) g hx ls mb hp eq he u.mass.2;change Bd n z (-5000) at z0;have zp:=z0.nn;have ap:0<=α:=ZH (ZL (by linarith))
 have at':α<=2*(-h):=by unfold α;linarith only[fg (2*h)]
 have ab:=((Z2 g).mul h0).sub ap at';have we U (r:U∈E):w U=α:=by
  simp[w,LF,(jc r).2,show 2≠b by omega,α]
 have wc U (r:U∈G):w U=z:=by
  simp[w,LF,(jc (jb r).1).2,show c≠b by omega,show c≠2 by omega,z]
 have wb U (r:U∈X):w U=1:=by simp[w,LF,(jc (jb r).1).2]
 have wp U:0<=w U:=by unfold w LF;split;exact zo;split;exact ap;exact zp
 have wu U:w U<=1:=by unfold w LF;split;exact lf;split<;>linarith[iB (2*h),iB (-(2*q))]
 have ep:=Aj g (-3000);have lp:=Aj g (-9964);have yp:0<=y:=by unfold y e sc;positivity
 have sb U (r:U∈T2):#U<b∧Ah A U:=by
  have rg U (r:U∈G):#U<b∧Ah A U:=
   ⟨by rw[(jc (jb r).1).2];omega,(jb r).2⟩
  rcases je r with y|y
  ·rcases je y with y|y
   ·have m:#U=2:=(jc y).2
    exact⟨by omega,(aC aN).trans (by rw[aI,aP,m];decide)⟩
   exact rg _ (Ck A R c y)
  exact rg _ (ja y).1
 have ex U (r:U∈T4):#U<=b∧(Ah A U∨U∈V):=by
  rcases je r with t|t
  ·rcases je t with m|m
   ·exact⟨(sb U m).1.le,Or.inl (sb U m).2⟩
   exact⟨(jc (jb m).1).2.le,Or.inl
    ((jb m).2.trans (by decide))⟩
  exact⟨(vp U t).1.le,Or.inr t⟩
 have r6 U (i:#U<=b):bill w F (aI U) (T2.erase U)<=
  2*sc n (-9967)+(if #U=b then b*z else 0):=by
  have q:T2=E∪G:=by
   change E∪C∪(G\C)=_;ext Z;have j:Z∈C->Z∈G:=λ m=>Ck A R c m;simp only[bF,ag];tauto
  rw[q];refine(Cj wp ..).trans ?_;have d:=Bj ap we _ (fV U E) U F;have d':=d.trans ((ab.mul (Bb g i)).to (u:=-9967) (by norm_num)).ub
  have k:=Ad g i (Subset.refl G) wc (z0.to (by norm_num)) z1
  change bill w F (aI U) (G.erase U)<=_ at k;linarith only[d',k]
 have r1:1000*sc n (-9967)<=l:=(Aj g (-9967)).rel g (by norm_num)
 have r2:1000*(b*z)<=e:=((Dg g).mul z0).rel g (by norm_num)
 have r3:1000*l<=sc n (-4500):=lp.rel g (by norm_num)
 have r4:1000*sc n (-4500)<=e:=(Aj g _).rel g (by norm_num)
 have r5:1000*sc n (-4800)<=sc n (-4500):=(Aj g _).rel g (by norm_num)
 have pos:=(Aj g (-9967)).nn;have r7 U (i:#U<=b):bill w F (aI U) (T3.erase U)<=b*z+l:=by
  have t:Bd n (1*nu n b) 10001:=by rw[Wc];exact μ.to (by norm_num)
  have p:=Af (U:=U) (j:=2) (t:=0) g i (by omega:b<=b+1) lf
   (by decide) (by decide:0<=1) (by norm_num) (λ _=>rfl)
   (show Bd n 1 (-0) by simpa[sc0] using Aj g 0) t (fV U X)
   (λ _ m=>wb _ (jg m).2) (by
    intro W l y;obtain⟨ne,o⟩:=jg l;have k:#W=b:=(jc (jb o).1).2;refine⟨Cl y,jI λ h=>ne ?_⟩;exact aL (Zu (aL
     aN (by omega))) (by omega))
  rw[N6] at p;refine(Cj wp ..).trans ?_;have j:=r6 U i;change bill w F (aI U) (X.erase U)<=_ at p;split at j<;>linarith only[r1,j,p,pos,ak (nz b) zp]
 have r8 U (i:U∈T4):bill w F (aI U) (T4.erase U)<=sc n (-4500):=by
  obtain⟨t,l⟩:=ex U i;have j:=Aq g u v s sa k o l t wu;refine(Cj wp ..).trans ?_;have w':1000*(b*z)<=sc n (-4500):=((Dg g).mul z0).rel g (by norm_num)
  change bill w F (aI U) (V.erase U)<=_ at j;linarith only[j,r3,r5,r7 U t,w',(Aj g (-4500)).nn]
 have seed U (i:U∈S):LA F U=∅:=Zx (gQ _ (sa i));have sz U (i:U∈S):bill w F (aI U) ((T4∪S).erase U)<=0:=by
  refine WV λ W _=>?_;simp[Ai,Az,seed U i]
 have wz U (i:#U≠b):1000*w U<=e:=by
  unfold w LF;rw[bA i]
  split
  ·exact ab.rel g (by norm_num)
  exact z0.rel g (by norm_num)
 have z0':0<=e:=ep.nn;have r:Ac w F (T4∪S) b e:=by
  refine⟨wp,z0',by linarith only[ep.sm g (by norm_num),show e=sc n (-3000) from rfl],?_,?_⟩
  ·intro U i
   by_cases h:#U=b
   ·rcases je i with t|t
    ·rcases je t with t|t
     ·rcases je t with j|j
      ·exact((sb U j).1.ne h).elim
      rw[Ax j (wb U j),Wc];refine(p7 g hx).1.trans ?_;exact((Dg g).mul (show Bd n (bE n (-997/1000)) (-9970) by
       convert Aj g (-9970) using 1;norm_num[bE,sc])).to (u:=-3000) (by norm_num) |>.ub
     rw[Tg,(vp U t).2.1,show w U=1 by simp[w,LF,h],Wc]
     exact((Ak g).to (by norm_num)).ub
    have:=(jc (k t)).2;omega
   exact(eT (wp U) (show ThinCalc.p F U<=1 from
    YR zo (po (by norm_num)))).trans (by linarith only[wz U h,z0'])
  intro U i;have ext':bill w F (aI U) ((T4∪S).erase U)<=sc n (-4500):=by
   rcases je i with m|m
   ·refine(Cj wp ..).trans ((aa (r8 U m) (show bill w F (aI U) (S.erase U)<=0 from
     WV λ W l=>by simp[Ai,Az,seed W (jg l).2])).trans_eq (hO _))
   exact(sz U m).trans (Aj g _).nn
  have j:LD w F (aI U) U<=w U:=by
   rw[LD];split
   ·exact wp U
   exact eT (wp _) (YR zo (po (by norm_num)))
  unfold bill at ext' ⊢;rw[<-Yn _ _ i];split
  ·linarith only[wu U,j,ext',r4,z0']
  next h=>linarith only[wz U h,j,ext',r4,z0']
 have s4:T4⊆T4∪S:=fK;have s3:T3⊆T4∪S:=fK.trans s4;have s2:T2⊆T4∪S:=fK.trans s3;have s1:T1⊆T4∪S:=fK.trans s2;have p8:=Bl g hb r we (λ U i=>wc U (Ck A R c i)) s1 (z0.to (by norm_num))
  z1 hp at' ap mb.nn z2 z3
 have p1:=Ao (T:=T1) (t:=y*l) (r.nnK (show L⊆_ from gP.trans s2)) (by
  intro U i;refine r.simple (s2 (cF _ i)) s2 ?_;have d:=(sb U (cF _ i)).1;have t:=r6 U d.le;rw[bA d.ne] at t;linarith only[r1,pos,t]) (ak yp lp.nn) wp
 have p2:=Ao (T:=T2) (t:=y*(b*(2*q)+l)) (r.nnK (show X⊆_ from gP.trans s3))
  (λ U i=>r.simple (s3 (cF _ i)) s3 ((r7 U (ex U
   (dG _ (cF _ i))).1).trans (aa (bj z4 (nz _)) lf)))
  (ak yp (dX (by positivity) lp.nn)) wp
 have p3:=Ao (T:=T3) (t:=y*sc n (-4500)) (r.nnK (show V⊆_ from gP.trans s4))
  (λ U i=>r.simple (s4 (cF _ i)) s4 (r8 U (cF _ i)))
  (ak yp (Aj g _).nn) wp
 have p4:=Ao (T:=T4) (t:=y*0) (r.nnK (show S⊆_ from gP))
  (λ U i=>r.simple (cF _ i) (Subset.refl _) (sz U i)) (by simp) wp
 have v1:(∑U∈L,Tg w F U)<=sc n 15:=by
  have s:L⊆d8 A R c 1:=by
   intro U v;obtain⟨u,k⟩:=ja v;have l:=(jb u).1;exact kb ⟨l,by_contra λ r=>k (kb ⟨l,by omega⟩)⟩
  obtain⟨l,_,zz⟩:=Bn g ln;have t:=(Cb hd (by positivity) (show c<=b by omega) l zz (Aj g _).nn).1
  refine lt (b:=∑_∈L,2*(1-exp (-(2*q)))*cx c) (aE λ U u=>
   Ay (ja u).1 lf (wc U (ja u).1) zp) ?_
  rw[qS,aD];have z':=(kk (aC s)).trans t;have l':=aW z' (ak (ak Hd1 zp) (cE c).le);have mn':=aW z2 (Aj g (-9990)).nn;have y':=(((cn g (by norm_num) (by norm_num:(4:Ml)<=100000)).mul mb).mul
   (Aj g (-9990))).to (u:=15) (by norm_num)
  simp only[z,nu,cx,c] at l' mn' ⊢;linarith only[l',mn',y'.ub]
 have v2:=(Bm wb zo);rw[bB,Wc] at v2;have v3:(∑U∈V,Tg w F U)<=sc n 4:=by
  have j:#V<=#S*n:=(As g k sa o deg).2.2;have mm:0<=M:=(nz _).trans_eq u.count;have u:=((gn.sub mm u.mass.1).mul (Z2 g)).sub
   (nz #S) (by rw[cY];exact su)
  rw[aX rfl (g:=λ _=>1/Lw c) (λ U h=>by
   rw[Tg,(vp U h).2.1,show w U=1 by simp[w,LF,(vp U h).1],Wc]),qS,aD]
  exact((((u.mul gn).sub (a':=(#V:Ml)) (nz _) (by exact_mod_cast j)).mul
   (Ak g)).to (by norm_num)).ub
 have i1:=aW v1 (ak yp lp.nn);have i2:=aW v2 (ak yp (dX (show 0<=(b:Ml)*(2*q) by positivity) lp.nn))
 have i3:=aW v3 (ak yp (Aj g (-4500)).nn);have o:=Bw g hx mb qμ h0 (Bb g (show c<=b by omega))
 simp only[T1,T2,T3,T4,E,X,V,L,C,G,y,e,l,c,F] at p8 p1 p2 p3 p4 o i1 i2 i3 ⊢;linarith only[p8,p1,p2,p3,p4,o,i1,i2,i3]
set_option maxHeartbeats 8000000 in
lemma outstanding_holds (g:bs n b x)(hx:x<=996/1000)(th:mI b k H j r):
 let c:=b-1
 let m:=(r c:Ml)
 let V:=nu #(cC H) c
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/d n
 let T:=Lu b k H j r
 ∀i∈T.C,∀j∈T.C,
 yH b H (i.2∪j.2) m f q h (dS i.2 j.2) (bigJ c i.2 j.2):=by
 intro c m V f q h _ i hi i' hi';let P:=i.2∪i'.2;let A:=H∪P;let F:=aA A;let J:=bigJ c i.2 i'.2;let R:=cC H
 let D:=(↑(#H-j:Mm)*(b:Ml));let δ:=sc n (-9990);have big:=B0 g;have hc:5<=c:=by unfold c;omega
 have hb:c+1=b:=by unfold c;omega
 have gn:=Be g;have hn:0<n:=by exact_mod_cast (show(0:Ml)<n by linarith[gn.np])
 have a:=th.2.2.1.1;have u:=By hn (by omega) a hi
 have v:=By hn (by omega) a hi'
 obtain⟨S,s,y,o,sd,su⟩:=Bx u v (by omega)
 have sa:S⊆A:=s.trans gP;have deg:=Bz a u v;have hd:Gd A (1102*b):=λ v=>(kk (aC (Cm A v))).trans (deg v);have dδ:=Aj g (-9990);have mb:Bd n m 10000:=gn.sub (nz _) u.mass.1;obtain⟨ls,ln⟩:=Cf g hx a;obtain⟨eq,qμ,qb⟩:=Bq (R:=R) g hx ls mb (show q=m/V from rfl);obtain⟨db,qd⟩:=Cg g hx th qμ qb.nn;obtain⟨np,ni⟩:=Bo g;have vp U (r:U∈Aw A S):#U=b∧p F U=1/Lw c∧#(aI U∩F)=c.choose 2:=by
  obtain⟨W,v,l⟩:=Za r;obtain⟨x,m,rfl⟩:=ji l;have d:=Ap (sa v) (jc (y v)).2 m;exact⟨d.1.trans hb,d.2⟩
 have pp:=(show 0<cS 5 2 by decide).trans_le (cH 2 hc)
 have dis:M8 (few A univ b 0) (Aw A S):=by
  apply Zd;intro U v t;have l:=(jb v).2;rw[(vp U t).2.2] at l;omega
 refine⟨few A univ b 0∪Aw A S,?_,few A R c 1∪S,mN (aJ _ _) y,?_,?_,?_⟩
 ·intro W w
  have z:#W=b∧#(aI W∩F)<=c.choose 2:=by
   rcases je w with l|l
   ·exact⟨(jc (jb l).1).2,(jb l).2.trans pp.le⟩
   exact⟨(vp W l).1,(vp W l).2.2.le⟩
  refine ka ⟨kc ⟨bT _,z.1⟩,λ r=>?_⟩;have p:aI W⊆F:=gQ _ (dG _ r);have l:=z.2;rw[Zv p,aI,aP,z.1,<-hb,cS,jT,show 1+1=2 by rfl] at l;omega
 ·obtain⟨l,p,z⟩:=Bn (R:=(univ:K n)) g (by rw[bB];omega)
  have r:=(Cb hd (by positivity) (le_refl b) l z dδ.nn).1
  have w:=Sz A univ b 0 (by decide) p
  simp only[bB,gE,eL,hO,XQ,ir] at w r;have e:nu n b<=(∑i∈few A univ b 0,ThinCalc.p F i)+1/100000:=by
   have h:=((Bp g hx).mul dδ).sm g (by norm_num)
   unfold nu at h;have t:=aW r (cE b).le;simp only[F,few,cx] at *;linarith only[w,h,t]
  obtain⟨w,t,_⟩:=As g y sa o deg;rw[kX dis,w];have sb:=(mb.mul (Z2 g)).sub
   (a':=(#S:Ml)) (nz _) (by rw[cY];exact su)
  have g1:=((db.mul gn).mul (Ak g)).sm g (by norm_num)
  have g2:=((sb.mul (((Dg g).sub (a':=1102) (by norm_num)
   (by linarith[Ba g])).mul (Dg g).sq)).mul (Ak g)).sm g (by norm_num)
  have r:(2*m-2*J)*n<=#(Aw A S)+#S*(1102*(b:Ml)^2)+2*D*n:=by
   change 2*m-J<=(#S:Ml)+2*D at sd;linarith only[aW sd gn.nn,t,ak (show 0<=J from nz _) gn.nn]
  have rr:=aW r (Ak g).nn;change _<=_+(#(Aw A S):Ml)*(1/Lw c)+_;simp only[c,D] at *;simp only[es] at *;linarith only[e,g1,g2,rr]
 ·obtain⟨l,p,z⟩:=Bn (R:=R) g ln
  have r:=(Cb hd (by positivity) (show c<=b by omega) l z dδ.nn).2
  have w:=Sz A R c 1 (by decide) p
  have h:V*(1+d c*(hit A R/d #R))<=(∑i∈few A R c 1,ThinCalc.p F i)+V*δ^2*(1+d c):=by
   simp only[no,Wc] at w;refine w.trans (aa lf ((aW r (ak (cE c).le
    (show 0<=1+d c by unfold d;positivity))).trans_eq ?_))
   unfold V nu R cx δ;ring
  have dc:=Bb g (show c<=b by omega)
  obtain⟨el,ez,eu⟩:=Cc u v H;have fb:=(gn.mul dc).sub (a':=f) ((nz _).trans_eq u.tot) u.mass.2;have xb:=((Z2 g).mul fb).sub ez eu;rw[Ce hc sa y];have sm:d #R<=d n:=kk (cH _ (by simpa using gA R))
  refine Bc (E:=(b:Ml)^2) np p sm (by unfold nu;positivity) eq qb.nn (oY ..) dc.nn h el ez db.nn
   (nz _) sd su ?_ ?_ ?_ ?_ qd ((qb.sq.mul mb).sm g (by norm_num))
  ·exact((mb.mul dδ.sq).mul (Dg g).sq).sm g (by norm_num)
  ·rw[d,cG]
   have:(c:Ml)+1=b:=by exact_mod_cast hb
   nlinarith
  ·exact((((qb.mul mb).mul dc).mul xb).mul ni).sm g (by norm_num)
  exact(((mb.mul dc.sq).mul db).mul ni).sm g (by norm_num)
 have v0:0<V:=(Wx g hx ls).2.1;obtain⟨hs,q0⟩:=oF (c:=c) (by unfold c;omega) r v0.le (Or.inl rfl) n
 have he:-h<=2*f/d n:=by
  unfold h;rw[<-neg_div];exact qY (by linarith only[ak (ak q0 v0.le) (show 0<=d c from nz _)]) (nz _)
 exact (commonRows g hx a u v s y o su mb rfl hs he).trans (by linarith)
lemma sparsePool (hc:5<=b)(d:ev P)(H:Lf n):
 let S:=VZ b H P
 let A:=H∪P
 Ut b H P=(few A univ b 0∪Aw A S)∪(few A (cC H) (b-1) 1∪S):=by
 intro S A
 have clean:O5 b A univ=few A univ b 0:=by
   ext U;simp only[O5,few,ac,aQ,Nat.le_zero,gx]
 have stars:Ub b H P=Aw A S:=by
   unfold Ub Aw
   refine biUnion_congr rfl λ U i=>?_
   obtain⟨j,r⟩:=jb i;obtain⟨p,l⟩:=jb j
   have e:Av A U=univ\U:=by
     ext v;rw[Av,ag,ag];refine and_congr_right λ _=>not_congr ⟨?_,?_⟩
     · intro z;obtain⟨x,t,h⟩:=Za z
       obtain⟨V,w,u,q⟩:=b7.mp h
       rcases je w with f|f
       · exact ((ja (r t)).2 (Zb ⟨V,f,u⟩)).elim
       by_cases y:U=V
       · exact y.symm ▸ q
       exact (Zc (d p f y) t u).elim
     intro z;exact Zb ⟨v,z,b7.mpr ⟨U,cF _ p,z,z⟩⟩
   rw[e];ext W
   constructor
   · intro m
     obtain⟨j,h⟩:=jb m;have k:=(jc j).2
     obtain⟨v,y,z⟩:=not_subset.mp (show ¬W⊆U from λ f=>by have:=aC f;omega)
     exact ki ⟨v,ka ⟨hR _,z⟩,aL (iH y h) (by rw[dR z];omega)⟩
   intro m;obtain⟨v,y,rfl⟩:=ji m
   exact kb ⟨kc ⟨bT _,by rw[dR (ja y).2];omega⟩,subset_insert ..⟩
 have middle:Uq b H P=few A (cC H) (b-1) 1∪S:=by
   ext U;by_cases v:U∈B b H
   · obtain⟨l,t⟩:=jc v
     have e:aI U∩aA A=aI U∩aA P:=by
       ext f;refine⟨λ i=>kd ⟨(jd i).1,?_⟩,λ i=>kd ⟨(jd i).1,(show aA P⊆aA A by unfold A aA;rw[bX];exact gP) (jd i).2⟩⟩
       have w:=(jd i).2;rw[show aA A=aA H∪aA P by unfold A aA;rw[bX]] at w
       refine (je w).resolve_left ?_
       intro h;obtain⟨W,u,q⟩:=Za h
       obtain⟨x,z⟩:=Ze (show 0<#f by rw[(jc (jd i).1).2];decide)
       exact (ja (l ((jc (jd i).1).1 z))).2 (Zb ⟨W,u,(jc q).1 z⟩)
     have ht:hit P U<=1↔#(aI U∩aA A)<=1:=by rw[e,hit];norm_cast
     change U∈(B b H\P).filter (λ U=>hit P U<=1)∪S↔
       U∈(B b H).filter (λ W=>#(aI W∩aA A)<=1)∪S
     simp only[S,VZ,VW,bF,ac,ag,l,t,v,ht];tauto
   change U∈(B b H\P).filter (λ U=>hit P U<=1)∪S↔
     U∈(B b H).filter (λ W=>#(aI W∩aA A)<=1)∪S
   simp only[bF,ac,ag,v];tauto
 exact congrArg₂ (·∪·) (show Uf b H P=_ from congrArg₂ (·∪·) clean stars) middle
set_option maxHeartbeats 1200000 in
lemma wo(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (l q:Ml):
 ∃T⊆all b H,high (LF b l q 0) (aA H) T<=-nu n b+7/10000:=by
 let S:=O5 b H univ;let T:=Ut b H ∅∪aI univ
 have d:ev (∅:Lf n):=by simp[ev]
 have w:∀V∈(∅:Lf n),#V<=b-1:=by simp
 have big:=B0 h
 have p0:Aa ∅ (cC H) (b-1) 0 0 0:=by
   refine⟨d,w,?_,?_,?_,?_⟩ <;> simp[aA]
 have s:Uf b H ∅⊆gY b H:=(Ug h u d a w (by simp[gR]) (by simp)).1
 have y:Uq b H ∅⊆B b H:=by
   simp only[Uq,Uo,VZ,VW,filter_empty,union_empty,sdiff_empty]
   exact aJ ..
 refine⟨T,(VA (by omega) (Ve s y)).2,?_⟩
 let W:=LF (n:=n) b l q 0
 have i:S⊆T:=by
   unfold T Ut Uf;rw[union_empty];exact fK.trans (fK.trans fK)
 have c:(∑U∈T,cost W (aA H) U)<=∑_∈S,-cx b:=by
   have m:∀U∈S,cost W (aA H) U<= -cx b:=by
     intro U v;have z:#U=b:=(jc (jb v).1).2
     have f:p (aA H) U=cx b:=by rw[p,fS z,LA,cj (jb v).2]
     rw[cost,show W U=1 by simp[W,LF,z],Wc,f]
     linarith only[cX (show 0<1-cx b by have r:=p7 h u;linarith[r.1,r.2])]
   refine (le_of_eq (dT i ?_).symm).trans (aE m)
   intro U v e;have z:#U≠b:=by
     intro z;rcases je v with t|t
     · rcases je t with j|j
       · simp[Uf,Ub,VZ,VW] at j
         exact e j
       have:=(jc (y j)).2;omega
     have:=(jc t).2;omega
   simp[cost,W,LF,z]
 have eq:LF (n:=n) b 0 0 2=W:=by funext U;simp[W,LF]
 have r:=commonRows (S:=∅) (q:=0) (h:=0) (m:=0) h u a p0 p0 (by simp) (by simp)
   (by simp[sep]) (by simp) ((Be h).sub lf (nz _)) (by simp) lf (by simp)
 dsimp only at r
 have t:=sparsePool (by omega:5<=b) d H;simp only[union_empty,VZ,VW,filter_empty] at t
 simp only[union_empty,eq] at r;rw[←t] at r
 have e:=Uh h u a d w;rw[union_empty] at e
 rw[qS,aD] at c
 change LB (up W (aA H) T) T<=_ at r
 change (∑U∈T,cost W (aA H) U)+LB (up W (aA H) T) T<=_
 unfold S at c;simp only[zero_mul, mul_zero, zero_div, zero_pow (by decide:2≠0)] at r;linarith only[c,e,r]
set_option maxHeartbeats 7500000 in
lemma sparseEst: neededThin:=by
 filter_upwards with n
 intro b x z k H hk hf u j r th
 have hb:=g4 z
 unfold rC;intro c m R V W N f q h L tiltX
 unfold estimate;simp only[mY,hO]
 constructor
 ·intro i hi vi
  obtain⟨ma,sh,ad⟩:=(show i.1∈Lr H j∧i.2∈dF (cC i.1) (k-j) c r∧gR H i.2 by
   change i∈lZ (Lr H j) (k-j) c r (gR H) at hi;simp only[lZ,ac] at hi;exact hi.2)
  let t:=1+10/bE n (249/1000);let F:=aA (H∪i.2);let w:=LF (n:=n) b h q;have vr:0<=V:=by unfold V nu;positivity
  have cz:1<=c:=by unfold c;omega
  have qi:0<=q:=YU (YN _) vr;have hs:h<=0:=(oF cz r vr (Or.inl rfl) n).1;have e:(#F:Ml)=#(aA H)+f:=Vo sh ad;obtain⟨np,eq,vl,vu,tt,st,qs,qm,_,ft,_⟩:=Vm z u th ma;obtain⟨tp,tu,te,lo,up'⟩:=Vx tt st;have rg:=th.2.2.1.1
  have hp:-h*d n<=2*f:=by
   unfold h N;rw[jP,bI _ np.ne'];linarith only[show 0<=q*V*d c by unfold d;positivity]
  have edge {t:Ml}:=Vt (t:=t) z u rg q (P:=i.2) e ft hs hp;have tay {t:Ml}:=Vy (t:=t) vr eq qi qs;have cn (s:Ml):=Vw (h:=h) f (d c) (b*nu n b) s np eq rfl
  have hb₀:=B0 z;have p:=By (show 0<n by exact_mod_cast g5 z) (by omega) rg hi
  have z0:=tL z u rg
  have d0:=(JC z u th ma p ad h (by norm_num:0<=(1:Ml)) (by norm_num)).2.2
  obtain⟨_,_,_,S,s,cc⟩:=zX z u th hi
  obtain⟨pU,d1,_⟩:=JC z u th ma p ad h tp tu
  let U:=Ut b H i.2
  have cu:LB (up (w t) F (U∪aI univ)) (U∪aI univ)<=
     Vv (d n) m (d c) (b*nu n b) h q t+1/1000:=by
   let S:=VZ b H i.2
   have sub:S⊆i.2:= (aJ ..).trans (aJ ..)
   have size:S⊆(cC H).powersetCard c:=λ _ j=>kc ⟨(jb j).2,(jb (jb j).1).2⟩
   have sep':sep c S:=by
     intro U r V s ne;simp[R5 (p.dj (sub r) (sub s) ne)]
   have mn:0<=m:=nz _
   have sm:(#S:Ml)<=2*m:=by
     have d:(#S:Ml)<=m:=(kk (aC (show S⊆VW b i.2 from aJ ..))).trans_eq p.count
     linarith only[d,mn]
   have bd:Bd n (t*m/2) 10000:=(Be z).sub (by positivity) (by linarith only[p.mass.1,aW tu mn])
   have eq:t*q/2=t*m/2/V:=by unfold q;ring
   have he:-h<=2*dD c r/d n:=by
     exact (dC np).mpr hp
   have h':-(t*h/2)<=2*dD c r/d n:=by linarith only[he,aW tu (ZD hs)]
   have g:=commonRows z u rg p p (sub.trans fK) size sep' sm bd eq (show t*h/2<=0 from div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp hs) (by norm_num)) h'
   have eqw:LF (n:=n) b (t*h/2) (t*q/2) 2=LF b h q t:=by
     funext U;unfold LF;rw[show 2*(t*h/2)=t*h by ring,show 2*(t*q/2)=t*q by ring]
   dsimp only at g
   rw[union_idempotent,eqw] at g
   unfold U;rw[sparsePool (by omega) p.dj]
   exact g.trans (le_trans (b:=Vv (d n) m (d c) (b*nu n b) h q t+69/100000)
     (le_of_eq (by unfold Vv;ring)) (N1 M9 (by norm_num)))
  constructor
  ·obtain⟨P,pP,z⟩:=wo z u rg h q
   obtain⟨y,z',eq',⟨yl,_⟩,_,zu⟩:=KI hf hb _ h q L 1 hs qi N9 vi s pP
   rw[show tiltX=tilt b H h q L 1 from funext λ G=>(Wc _).symm,eq',Wc];have dg:=VC (h:=h) hb vi qs;have ea:all b H=Vz b H∪aI univ:=by unfold all Vz;rw[Vc]
   rw[low,ea,kX (VA hb (Subset.refl (Vz b H))).1] at yl;change Vs (w 1) F (Vz b H)+Vs (w 1) F (aI univ)+_<=y at yl;have k:=(He3.mp (edge (t:=1) (by norm_num) (by norm_num))).1
   have j:=(He3.mp (tay (t:=1) (by norm_num) (by norm_num) qm)).2
   have b1:=cn 1;unfold Vu at b1;unfold L;linarith only[yl,zu,z,dg,d0,cc,aW e.le Hd8,
    k,j,b1,vu,lo]
  obtain⟨dt,r⟩:=VA hb pU;obtain⟨y,z',eq',⟨_,yu⟩,zl,_⟩:=KI hf hb _ h q L t hs qi tp vi r (kq _)
  erw[eq'];have z:=tK z u hf h q;have dg:=VD hb vi hs qi tp pU;rw[high,kX dt] at yu;change y<=Vs (w t) F U+Vs (w t) F (aI univ)+_ at yu;have k:=(He3.mp (edge tp tu)).2;have j:=(He3.mp (tay tp tu qm)).1;have b1:=cn t;unfold Vu at b1;unfold L;linarith only[yu,zl,z,dg,d1,cu,aW e.ge Hd8,
   k,j,b1,z0,vl,te,up']
 have a:=th.2.2.1.1;have nn:=(bw z).1;have np:0<d n:=by rw[d,cG];nlinarith
 have m0:=(Cf z u a).1
 have vp:=(Wx z u m0).2.1;intro i i0 j' j0 v;let I:=dS i.2 j'.2;let P:=i.2∪j'.2;let F:=aA (H∪P);let w:=LF (n:=n) b h q 2;obtain⟨i1,i2,i3⟩:=Sx a i0;obtain⟨j1,j2,_⟩:=Sx a j0;have ef:(#F:Ml)=#(aA H)+(2*f-I):=by
  have e:F=aA H∪(aA i.2∪aA j'.2):=by simp[F,P,aA,bX]
  rw[e,cQ (eQ.mpr ⟨i2,j2⟩),dI];have r:=bZ (Nat.cast:Mm->Ml) (cA (aA i.2) (aA j'.2));rw[dI,dI,i1,j1] at r;unfold f c I dS;linarith only[r]
 obtain⟨p1,p2⟩:=oF (c:=c) (by unfold c;omega) r vp.le (Or.inl rfl) n
 change h<=0 at p1;have g:w9 w F (all b H):=wh p1 p2 (by norm_num) v hb
 obtain⟨X,x0,Y,y0,r1,r2,r3⟩:=outstanding_holds z u th i i0 j' j0;let S:=X∪Y∪aI (univ:aG n);have r0:S⊆all b H:=mN (mN (x0.trans (fK.trans
  fK)) (y0.trans gP)) (gP.trans fK)
 have d1 i (e:i∈X):#i=b:=(jc (ja (x0 e)).1).2;have d2 i (e:i∈Y):#i=b-1:=(jc (y0 e)).2;have a1:M8 X Y:=Zd λ i e r=>by have:=d1 i e;have:=d2 i r;omega
 have a2:M8 (X∪Y) (aI univ):=by
  apply Zd;intro i e m;have:=(jc m).2;rcases je e with e|e
  ·have:=d1 i e;omega
  have:=d2 i e;omega
 have c0 (A:Lf n) (r:A⊆all b H) (t:Ml) (e:∀i∈A,w i=t):
  (∑i∈A,cost w F i)<=-(t*∑i∈A,p F i):=by
  rw[XV,<-jn];refine aE λ i m=>?_;rw[cost,<-e i m];linarith only[cX (ZJ (g.2 i (r m)))]
 have k1:=c0 X (fK.trans (fK.trans r0)) 1 λ i m=>by
  simp[w,LF,d1 i m]
 have k2:=c0 Y (y0.trans gP) (1-exp (-(2*q))) λ i m=>by
  simp[w,LF,d2 i m,show b-1≠b by omega,show b-1≠2 by omega]
 have e:=Sy (H∪P) hb (h:=h) q;change (∑i∈aI univ,cost w F i)<=N*(h+h^2/2)+h*#F at e;rw[ef] at e;have vw:V<=W:=aW (Zh (cH c i3)) (cE c).le;have y:=SA (m:=m) (q:=q) (D:=d c) (f:=f) (I:=I) (h:=h) np vp vw rfl rfl;have b0:=yG z u a hf h q;have slack:96/10000<=log (1+ε):=by
  have z:=pO (show 0<1+ε by unfold ε;norm_num) Vh
  rw[mY] at z;unfold ε at *;linarith
 obtain⟨y',z',eq',⟨_,up'⟩,low',_⟩:=KI hf hb _ h q L 2 p1 p2 (by norm_num) v r0 (kq _)
 rw[show (λ G=>tiltX G+tiltX G)=tilt b H h q L 2 from funext λ G=>(lE _).symm,eq'];change y'<=high w F S at up';unfold high S at up';rw[kX a2,kX a1] at up';change 2*L-(#F:Ml)*log 2+(#(aA H):Ml)*log 2+y'-z'<=_;rw[ef];have o:=fU p1 (YN (α:=Ml) #(aA H));simp only[L,w,F,P,h,q,N,V,W,m,f,I,c] at low' up' k1 k2 e o r1 r2 r3 y b0 ⊢
 linear_combination slack+low'+up'+k1+k2+e+o+r1+r2+r3+y+b0
end
end ThinCalc
end
end OMA.S_erdos_1156.PlantCalc
end

namespace OMA.S_erdos_1156
open Filter Classical Finset
open OMA.R_erdos_1156_R4

variable {n b k : ℕ} {x : ℝ} {H : Fam n}

def recordData (T : Trial n) :=
  (T.C, T.source, T.raw, T.norm, T.near, T.farCost, T.loss, T.cap)

lemma recordData_injective : Function.Injective (@recordData n) := by
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩
  simp [recordData]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma trial_mem (T : Trial n) :
    recordData T ∈ (trialSets n).exists.choose b x k H ↔
      RangeOK n b x ∧ route n b x k H T := by
  refine ((trialSets n).exists.choose_spec.1 b x k H (recordData T)).trans ?_
  change ((nu n b = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 151/100 ∧
    (2378/1000 ≤ (b:ℝ)-g n ∧ (b:ℝ)-g n ≤ 3378/1000) ∧ 10^16 ≤ Real.log n ∧
    (19999/10000*L n ≤ b ∧ (b:ℝ) ≤ 20001/10000*L n) ∧
    (L n ≤ tiny n ∧ (b:ℝ) ≤ tiny n ∧ Real.log n ≤ tiny n ∧ 1000 ≤ tiny n)) ∧ 2 ≤ b ∧ Base n k ∧ (fibers b H).Nonempty ∧
    ((x ≤ 996/1000 ∧ ∃ j r, Thin b k H j r ∧ recordData T = recordData (sparseTrial b k H j r)) ∨
    (996/1000 < x ∧ ∃ M K r, Thick b k (x-1) H M K r ∧ recordData T = recordData (denseTrial b k (x-1) H M K r)))) ↔ _
  constructor
  · rintro ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,⟨hx,j,r,p,t⟩|⟨hx,M,K,r,p,t⟩⟩
    · exact ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,Or.inl ⟨hx,j,r,p,recordData_injective t⟩⟩
    · exact ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,Or.inr ⟨hx,M,K,r,p,recordData_injective t⟩⟩
  · rintro ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,⟨hx,j,r,p,t⟩|⟨hx,M,K,r,p,t⟩⟩
    · exact ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,Or.inl ⟨hx,j,r,p,congrArg recordData t⟩⟩
    · exact ⟨⟨a,c,d,e,f,g,i⟩,hb,hk,hf,Or.inr ⟨hx,M,K,r,p,congrArg recordData t⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma sparse_iff : H3 ↔
    Reg fun n b x => ∀ k H T, route n b x k H T →
      x ≤ 996/1000 → Single b H T ∧ Pair b H T := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    intro b x a k H T t hx
    exact (hn b x k H (recordData T) ((trial_mem T).mpr ⟨a,t⟩) hx).2
  intro h
  filter_upwards [h] with n hn
  rintro b x k H ⟨C,w,r,m,N,c,u,v⟩ ht
  let T : Trial n := ⟨C,w,r,m,N,c,u,v⟩
  obtain ⟨h,hT⟩ := (trial_mem T).mp ht
  intro hx
  exact ⟨fun P w => planting b H P w hT.2.2.1, hn b x h k H T hT hx⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
open PlantCalc in
lemma sparse_step : H3 := by
  apply sparse_iff.mpr
  filter_upwards [ThinCalc.sparseEst] with n l
  intro b x h k H T hT hx
  rcases hT with ⟨_,hk,hf,⟨_,j,p,t,e⟩|⟨h',_⟩⟩
  · rw [e]
    exact yC h hx hf t (l b x h k H hk hf hx j p t)
  exact (not_lt_of_ge hx h').elim

end OMA.S_erdos_1156

theorem OMA.solution : OMA.R_erdos_1156_R4.H3 := OMA.S_erdos_1156.sparse_step
