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
lemma p0(F:Lf n)(i:aG n):0<=p F i:=by unfold p cI Lw;positivity
lemma pO{x y:Ml}(a:0<x)(b:0<y):x*(log y-log x)<=y-x:=by
 have v:=cX (kL b a);rw[ko b.ne' a.ne'] at v;have t:=aW v a.le;rw[nI (y/x),bI _ a.ne'] at t;linarith
lemma logLower{x:Ml}(k:x<=1/2):-(x+2*x^2)<=log (1-x):=by
 have g:0<1-x:=by linarith
 apply gs _ g;have r:=pO g Vh;rw[mY] at r;linarith only[r,bj k (bH x)]
lemma g4{x:Ml}(h:bs n b x):4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith[h.bL.1,(dN h.big).1])
lemma g5{x:Ml}(h:bs n b x):0<(n:Ml):=by linarith[(bw h).1]
end
open OMA.S_erdos_1156.PlantCalc.ThinCalc renaming f4->LA
section
variable {n b k j c M R:Mm}{x:Ml}{r:fB}{H P:Lf n}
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
def Ua(b:Mm)(V:aG n):=(gU n b).filter λ U=>V⊆U
lemma starCount(hb:4<=b)(g:ev P)(a:∀V∈P,#V=b-1):
 (P.biUnion (Ua b)).card=#P*(n-(b-1)):=by
 have e:(P:Set (aG n)).PairwiseDisjoint (Ua b):=by
  intro V v W w ne;have d:=g v w ne;refine Zd λ U u m=>?_;have z:=aC (mN (jb u).2 (jb m).2);rw[cQ d,a V v,a W w,(jc (jb u).1).2] at z;omega
 rw[iC e];have q V (v:V∈P):#(Ua b V)=n-(b-1):=by
  unfold Ua gU;rw[i9 (bT V) (by rw[a V v];omega),a V v,bB,
   show b-(b-1)=1 by omega];simp
 rw[aX rfl q,qS,smul_eq_mul]
end
section
variable {n b k j c t:Mm}{x w:Ml}{H P G S F:Lf n}{U V A B R:aG n}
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
end
end ThinCalc
end
end OMA.S_erdos_1156.PlantCalc
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
namespace Avoid
variable {n b k M K:Mm}{A B H P R S:Mo n}{x:Ml}{r:fB}
structure Test (n:Mm) where
 U : aG n
 a : Ml
 lo : 0<=a
 hi : a<=1
abbrev Word (n:Mm):=List (Test n)
variable {t u v:Word n}{i:Test n}
def cut (i:Test n)(G:eN n):=if jU G i.U then 1-i.a else 1
def wtG (t:Word n)(G:eN n):=(t.map λ i=>cut i G).prod
lemma wq (G:eN n):wtG [] G=1:=by simp[wtG]
lemma xg (i:Test n)(t:Word n)(G:eN n):wtG (i::t) G=cut i G*wtG t G:=by
 simp[wtG]
lemma tN (t u:Word n)(G:eN n):wtG (t++u) G=wtG t G*wtG u G:=by
 simp[wtG]
lemma inc (t:Word n)(G:eN n):0<=wtG t G∧∀ D,G<=D->wtG t G<=wtG t D:=by
 induction t with
 | nil=>simp[wq]
 | cons i t ih=>
   have a:0<=cut i G:=by unfold cut;split;exact sub_nonneg.mpr i.hi;norm_num
   simp only[xg];refine⟨ak a ih.1,λ D h=>bk ?_ (ih.2 D h) ih.1 ?_⟩
   · have j:jU D i.U->jU G i.U:=λ p _ u _ v e=>p _ u _ v (h e)
     unfold cut;split_ifs <;> first | exact M9 | linarith[i.lo] | tauto
   unfold cut;split;exact sub_nonneg.mpr i.hi;norm_num
def Z (A S:Mo n)(t:Word n) :=
 ∑ G∈allG n with gB G (A∪S),wtG t G
def D (A S:Mo n):=aA S\aA A
def p (A S:Mo n):=cI (D A S)
def C (A S:Mo n)(t:Word n):=Z A S t/Z A ∅ t
def f8 (A:Mo n)(t:Word n):=∀ i∈t,i.a*p A {i.U}<1
def c6 (A S:Mo n)(i:Test n):=M8 (D A S) (D A {i.U})
def yI (A S:Mo n)(t:Word n):=∀ i∈t,c6 A S i
lemma pp (A S:Mo n):0<p A S:=by unfold p cI pwr;positivity
lemma wr (A S:Mo n)(i:Test n)(t:Word n):
 Z A S (i::t)=Z A S t-i.a*Z A (S∪{i.U}) t:=by
 simp only[Z,bv,proper_union,M4,<-bC];refine aX rfl λ G _=>?_;simp only[xg,cut,show gB G {i.U}↔jU G i.U by simp[gB]]
 split_ifs <;> first | ring1 | tauto
lemma KL (A S:Mo n)(t:Word n):Z A S t<=p A S*Z A ∅ t:=by
 have z:=flipBound ((allG n).filter λ G=>gB G A)
    ((allG n).filter λ G=>gB G (A∪S)) (D A S) (wtG t) (by
      intro G h;obtain⟨ha,hs⟩:=(proper_union ..).mp (O6 h).2;refine⟨aO.trans ((gO ..).mp hs),λ V v=>
       O7 ⟨hR _,(gO ..).mpr ?_⟩⟩
      change aA A⊆off _;rw[off_addBack];exact λ e he=>P1 ⟨(gO ..).mp ha he,
        λ h=>(P0 (v h)).2 he⟩)
    (λ G _=>(inc t G).1) (λ G _ h=>(inc t G).2 _ h)
 rw[Z,Z,union_empty,p,cI,eZ,jD];exact(dC (by unfold pwr;positivity)).mpr z
lemma vb (a:f8 A t):0<Z A ∅ t:=by
 induction t with
 | nil=>
   simp only[Z,wq,M3,aD,N5,countProper];positivity
 | cons i t ih=>
   have h:=ih (λ j hj=>a j (cB _ hj));rw[wr,empty_union];linarith only[bj (KL A {i.U} t) i.lo,
     mul_lt_mul_of_pos_right (a i dP) h]
lemma vc (S:Mo n)(a:f8 A t):0<=C A S t∧C A S t<=p A S:=
 ⟨N8 (M6 λ G _=>(inc t G).1) (vb a).le,
  (bW (vb a)).mpr (KL ..)⟩
lemma i4 (a:f8 A (i::t)):f8 A t:=
 λ j hj=>a j (cB _ hj)
lemma ratio (a:f8 A (i::t)):Z A ∅ (i::t)=Z A ∅ t*(1-i.a*C A {i.U} t):=by
 rw[wr,empty_union,C];have h:=vb (i4 a);field_simp
lemma JE (S:Mo n)(a:f8 A (i::t)):
 C A S (i::t)=C A S t-i.a*(C A (S∪{i.U}) t-C A S (i::t)*C A {i.U} t):=by
 have e:=bI (Z A S (i::t)) (vb a).ne';change C A S (i::t)*_= _ at e;rw[ratio a,wr] at e;apply mul_right_cancel₀ (vb (i4 a)).ne';have h (V:Mo n):C A V t*Z A ∅ t=Z A V t:=bI _ (vb (i4 a)).ne';linarith only[e,h S,bZ (λ y=>i.a*y) (h (S∪{i.U}))]
lemma e3 (A S R:Mo n):D A (S∪R)=D A S∪D A R:=by
 ext;simp only[D,aA,bX,bF,ag];tauto
lemma z6 (a:yI A S t)(d:M8 (D A S) (D A R)):
 Z A (S∪R) t=p A S*Z A R t:=by
 induction t generalizing R with
 | nil=>
   have h:aA (A∪(S∪R))=D A S∪aA (A∪R):=by
     ext;simp only[D,aA,bX,bF,ag];tauto
   have j:M8 (D A S) (aA (A∪R)):=by
     rw[aA,bX];intro V v w e he;obtain⟨_,q⟩:=P0 (v he);exact(Q6 d (v he)
       (P1 ⟨(S1 (w he)).resolve_left q,q⟩)).elim
   simp only[Z,wq,M3,aD,N5,forcedCard,h,cQ j,p,cI,pwr,cr];ring
 | cons i t ih=>
   have w:yI A S t:=λ j hj=>a j (cB _ hj);rw[wr,wr A R,union_assoc,ih w d,ih w (by
      rw[e3];exact eQ.mpr ⟨d,a _ dP⟩)]
   ring
lemma JU (a:yI A S t)(s:f8 A t):C A S t=p A S:=by
 have d:D A (∅:Mo n)=∅:=by simp[D,aA]
 have j:=z6 (R:=∅) a (by rw[d];simp)
 rw[union_empty] at j;rw[C,j,mul_div_cancel_right₀ _ (vb s).ne']
abbrev Fn (n:Mm):=Mo n->Word n->Ml
def a7 (A S:Mo n)(t:Word n):=t.filter (λ i=>decide (¬c6 A S i))
def f5 (A S:Mo n)(t:Word n):=t.filter (λ i=>decide (c6 A S i))
lemma vk (A S:Mo n)(t:Word n)(G:eN n):
 wtG (a7 A S t++f5 A S t) G=wtG t G:=by
 rw[tN]
 induction t with
 | nil=>simp[a7,f5,wq]
 | cons i t ih=>
   by_cases d:c6 A S i <;>
     simp[a7,f5,d,xg] at ih ⊢ <;> rw[<-ih] <;> ring
lemma uM (A S:Mo n)(t:Word n):
 C A S (a7 A S t++f5 A S t)=C A S t:=by simp only[C,Z,vk]
lemma nQ (S:Mo n)(s:f8 A t):f8 A (a7 A S t++f5 A S t):=by
 intro j hj;apply s;rcases P4 hj with q|q <;> exact(Q4 q).1
lemma ou (A S:Mo n)(t:Word n):yI A S (f5 A S t):=
 λ _ hj=>of_decide_eq_true (Q4 hj).2
def d3 (f:Fn n)(u:Word n):Word n->Ml
 | []=>0
 | i::t=>log (1-i.a*f {i.U} (t++u))+d3 f u t
def oy (A:Mo n)(v:Word n):=d3 (λ S _=>p A S) [] v
lemma xV (s:f8 A (t++u)):
 log (Z A ∅ (t++u))-log (Z A ∅ u)=d3 (C A) u t∧
 oy A t<=log (Z A ∅ (t++u))-log (Z A ∅ u)∧log (Z A ∅ (t++u))-log (Z A ∅ u)<=0:=by
 induction t with
 | nil=>simp[oy,d3]
 | cons i t ih=>
   rw[fA] at s ⊢
   have f:=i4 s
   obtain⟨b,c,d⟩:=ih f
   obtain⟨l,r⟩:=vc {i.U} f
   have o:=iG (bj r i.lo) 1
   have a:=sub_pos.mpr (s i dP)
   have z:=cX (a.trans_le o)
   rw[ratio s,fj (vb f).ne' (a.trans_le o).ne',d3,oy,d3]
   unfold oy at c
   exact⟨by linarith only[b],by linarith only[c,gL a o],by linarith only[z,d,ak i.lo l]⟩
lemma JV (a:yI A S t):
 Z (A∪S) ∅ t=p A S*Z A ∅ t:=by
 have h:=z6 (R:=∅) a (by simp[D,aA])
 simpa only[Z,union_empty] using h
abbrev Plan (n:Mm):=Test n->Bool
lemma z9 (s:f8 A (t++u))(k:Plan n):
 d3 (C A) u (t.filter k)+oy A (t.filter λ i=> !k i)
     <=log (Z A ∅ (t++u))-log (Z A ∅ u)∧
 log (Z A ∅ (t++u))-log (Z A ∅ u)<= d3 (C A) u (t.filter k):=by
 let y:=t.filter k;let z:=t.filter λ i=> !k i;have a:f8 A (y++u):=by
   intro i hi;apply s;exact P5 ((P4 hi).imp (λ h=>(Q4 h).1) id)
 have b:f8 A (z++(y++u)):=by
   intro i hi;rcases P4 hi with h|h
   · exact s _ (P5 (.inl (Q4 h).1))
   exact a _ h
 have e:Z A ∅ (z++(y++u))=Z A ∅ (t++u):=by
   apply aX rfl;intro G _;have j:wtG (y++z) G=wtG t G:=
     ((List.filter_append_perm k t).map (λ i=>cut i G)).prod_eq
   simp only[tN] at j ⊢;rw[<-j];ring
 have c:=(xV a).1;have g:=(xV b).2;rw[e] at g
 change d3 (C A) u y+oy A z<=_∧_<=d3 (C A) u y
 constructor <;> linarith only[c,g.1,g.2]
def rG (A S:Mo n)(t u:Word n)(k:Plan n)(up:Bool):=
 let d:=f5 A S t
 let j:=a7 A S t
 log (p A S)+d3 (C (A∪S)) d ((u++j).filter k)+
 (if up then 0 else oy (A∪S) ((u++j).filter λ i=> !k i))-d3 (C A) d j
lemma L2 (s:f8 A t)(w:f8 (A∪S) (u++t))(k:Plan n):
 rG A S t u k false<=log (Z (A∪S) ∅ (u++t))-log (Z A ∅ t)∧
 log (Z (A∪S) ∅ (u++t))-log (Z A ∅ t)<=rG A S t u k true:=by
 let j:=a7 A S t;let d:=f5 A S t;have a:f8 (A∪S) ((u++j)++d):=by
   intro i hi;apply w;rw[kO] at hi;rcases P4 hi with h|h
   · exact P5 (.inl h)
   apply P5;right;rcases P4 h with h|h <;> exact(Q4 h).1
 have z:f8 A d:=λ _ h=>s _ (Q4 h).1;have b:=(xV (nQ S s)).1;have c:=z9 a k;have h:Z (A∪S) ∅ ((u++j)++d)=Z (A∪S) ∅ (u++t):=by
   simp only[Z,kO,tN u,j,d,vk]
 rw[h,JV (ou A S t),fj (pp ..).ne' (vb z).ne'] at c;rw[show Z A ∅ (a7 A S t++f5 A S t)=Z A ∅ t by simp only[Z,vk]] at b
 dsimp only[j,d] at c;simp only[rG,Bool.false_eq_true,↓reduceIte];constructor <;> linarith only[b,c.1,c.2]
def JW (b:Mm)(H:Mo n):Word n:=
 (gY b H).toList.map λ U=>⟨U,1,N9,M9⟩
def i5 (S:Mo n)(t:aG n->Ml):Word n:=
 S.toList.map λ U=>⟨U,1-exp (min (t U) 0),
   sub_nonneg.mpr (jH.mpr (eK ..)),eD _ (iB _).le⟩
def sP (t:Word n):=∀ i∈t,i.a<1
def base (b:Mm)(H:Mo n)(t:aG n->Ml):=
 i5 (aY H univ) t++JW b H
lemma pQ (S:Mo n)(t:aG n->Ml):sP (i5 S t):=by
 intro i hi;obtain⟨V,_,rfl⟩:=R0 hi;exact sub_lt_self _ (iB _)
lemma lu (a:sP t)(h:sP u):sP (t++u):=by
 intro i hi;exact(P4 hi).elim (a i) (h i)
lemma vq (a:sP t)(s:f8 A u):f8 A (t++u):=by
 intro i hi;rcases P4 hi with j|j
 · have e:p A {i.U}<=1:=by
     unfold p cI pwr;exact div_le_self (by norm_num) (fW (by norm_num))
   exact(eT i.lo e).trans_lt (a _ j)
 exact s _ j
lemma rH (v:d5 b H P)(t:aG n->Ml):f8 (H∪P) (base b H t):=by
 apply vq (pQ _ _);intro i hi;obtain⟨V,m,rfl⟩:=R0 hi;have e:0<(D (H∪P) {V}).card:=by
   obtain⟨j,r,a⟩:=not_subset.mp (v _ (mem_toList.mp m));exact P9 ⟨j,P1 ⟨by simpa[aA] using r,a⟩⟩
 change 1*p (H∪P) {V}<1;rw[N2,p,cI,pwr];exact(div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) e.ne')
lemma Ab (G:eN n)(t:aG n->Ml)(m:∀ e∈S,t e<=0):
 wtG (i5 S t) G=exp (∑ e∈S,if jU G e then t e else 0):=by
 rw[wtG,i5,kx,<-kG _ (nodup_toList _),
    toList_toFinset,my]
 refine prod_congr rfl λ e he=>?_;simp[Function.comp,cut,eO (m e he)]
 split <;> simp_all
lemma AH (hf:(dE b H).Nonempty){G:eN n}(g:gB G H):
 wtG (JW b H) G=if G∈dE b H then 1 else 0:=by
 rw[wtG,JW,kx,<-kG _ (nodup_toList _),toList_toFinset];by_cases h:G∈dE b H
 · rw[aZ h]
   have y:dW b G=H:=(O6 h).2;refine prod_eq_one λ V m=>?_;obtain⟨r,a⟩:=P0 m;have j:¬jU G V:=λ z=>a (y ▸ (show V∈dW b G from
     O7 ⟨hR _,(O8 r).2,z⟩))
   simp[Function.comp,cut,j]
 rw[bA h];obtain⟨F,f⟩:=hf;have y:dW b F=H:=(O6 f).2;have a:¬dW b G⊆H:=by
   intro s;apply h;refine O7 ⟨hR _,Subset.antisymm s ?_⟩;intro V i;exact O7 ⟨hR _,(O6 (y.symm ▸ i:V∈dW b F)).2.1,g _ i⟩
 obtain⟨V,i,z⟩:=not_subset.mp a;obtain⟨_,r,j⟩:=O6 i;exact prod_eq_zero (P1
   ⟨O9 ⟨bT _,r⟩,z⟩) (by simp[Function.comp,cut,j])
def mu (b:Mm)(H:Mo n)(t:aG n->Ml):=
 ∑ e∈aY H univ,t e*(1+ny b H e)/2
lemma xW (hf:(dE b H).Nonempty){t:aG n->Ml}
 (a:∀ e∈aY H univ,t e<=0) {X:eN n->Ml} {l:Ml}
 (e:∀ G,exp (X G)=exp (j5 b H t G+l)*wtG u G) (P:Mo n):
 Z (H∪P) ∅ (u++base b H t)=mg b H P X*(dE b H).card*exp (mu b H t-l):=by
 have f:(0:Ml)<(dE b H).card:=P7 (P9 hf);rw[mg,av,bI _ f.ne',M5];simp only[Z,union_empty,proper_union,allG,bv,gated,dE,fiber];refine aX rfl λ G _=>?_;by_cases h:G∈dE b H
 · have y:dW b G=H:=(O6 h).2
   have z:gB G H:=by rw[<-y];exact λ U i=>(O6 i).2.2
   simp only[y,z,jF,ite_true,base,tN,AH hf z,h,Ab G t a,N5];by_cases m:gB G P
   · rw[aZ m,aZ m,e,ik,<-lB,j5,bC,mu]
     ring_nf
   simp[m]
 have y:dW b G≠H:=λ z=>h (O7 ⟨hR _,z⟩);simp only[y,ite_false]
 split
 · rename_i r
   simp[base,tN,AH hf r.1,h]
 rfl
structure Data (n:Mm) where
 w : aG n->Ml
 ts : Word n
 l : Ml
def pw (U V:Data n):Data n:=⟨λ e=>U.w e+V.w e,U.ts++V.ts,U.l+V.l⟩
def H3 (U:Data n)(s:Ml):=∀ e,0<=U.w e∧U.w e<= s
def yJ (b:Mm)(H:Mo n)(h:Ml)(X:eN n->Ml)(U:Data n)(s:Ml):=
 H3 U s∧sP U.ts∧
 ∀ G,exp (X G)=exp (j5 b H (λ e=>h*U.w e) G+U.l)*wtG U.ts G
lemma H4 {h:Ml}{X Y:eN n->Ml}{U V:Data n}
 (a:yJ b H h X U 1) (d:yJ b H h Y V 1):
 yJ b H h (λ G=>X G+Y G) (pw U V) 2:=by
 refine⟨λ e=>⟨dX (a.1 e).1 (d.1 e).1,?_⟩,lu a.2.1 d.2.1,λ G=>?_⟩
 · dsimp[pw];linarith[(a.1 e).2,(d.1 e).2]
 have z:j5 b H (λ e=>h*(pw U V).w e) G=
   j5 b H (λ e=>h*U.w e) G+j5 b H (λ e=>h*V.w e) G:=by
   unfold j5;rw[<-aH];refine aX rfl λ e _=>?_;dsimp[pw];split <;> ring
 rw[lB,a.2.2,d.2.2,z];simp only[pw,tN,lB];ring
def c7 (b:Mm)(H:Mo n)(q s:Ml)(i:gS n):Data n:=
 let R:=cC i.1
 let B:=O5 (b-1) H R
 ⟨λ e=>if e∈aY H R then s else 0,i5 B (λ _=>-(s*q)),
 s*(q*(B.card/pwr (cS (b-1) 2))-q*centerB b H R)⟩
def Xb (b:Mm)(H:Mo n)(h q:Ml)(i:gS n):eN n->Ml:=
 let R:=cC i.1
 let l:=h*(∑ e∈aY H R,(1+ny b H e)/2) -
       q*((O5 (b-1) H R).card/pwr (cS (b-1) 2))+q*centerB b H R
 tD (aY H R) (O5 (b-1) H R) h q (-l)
lemma KM {A:Mo n}(a:A⊆aY H univ)(b:Mm)(s h:Ml)(G:eN n):
 j5 b H (λ e=>h*(if e∈A then s else 0)) G=
   h*s*(num A (jU G)-∑ e∈A,(1+ny b H e)/2):=by
 rw[j5,<-dT a (by
   intro e _ he;simp[he]),L7,<-bC,M4]
 exact aX rfl λ e he=>by simp only[he,ite_true];split <;> ring
lemma AI (b:Mm)(H:Mo n)(h:Ml){q s:Ml}(z:0<=q)(m:0<= s)(i:gS n):
 yJ b H h (λ G=>s*Xb b H h q i G) (c7 b H q s i) s:=by
 let R:=cC i.1;let B:=O5 (b-1) H R;refine⟨λ e=>?_,pQ _ _,λ G=>?_⟩
 · dsimp[c7];split <;> simp[m]
 have j:aY H R⊆aY H univ:=λ e he=>P1
   ⟨bD (bT _) (P0 he).1,(P0 he).2⟩
 have w:wtG (i5 B (λ _=>-(s*q))) G=exp (-(s*q)*num B (jU G)):=by
   rw[Ab G _ (λ _ _=>neg_nonpos.mpr (ak m z)),L7,M4];congr 1;exact aX rfl λ e _=>by simp
 dsimp only[c7,Xb,tD];rw[KM j,w,<-lB];congr 1;dsimp only[B,R];ring
def exc (b:Mm)(H P:Mo n):=
 (iA b H).filter λ U=>¬ M8 (aY H U) (D H P)
def bill (A Y:Mo n):=∑ U∈Y,p A {U}
def tax (n:Mm):=bE n (-1/10)
lemma fee (g:iU b H P):bill (H∪P) (exc b H P)<=tax n:=by
 have y (U:aG n):D (H∪P) {U}=aY H U\(aA P\aA H):=by
   have :aA {U}=aI U:=by simp[aA]
   rw[D,this];ext;simp only[aY,aA,bX,bF,ag];tauto
 simp only[bill,p,y];exact g.2.2.1
lemma JX (g:iU b H P):bill H (exc b H P)<=tax n:=by
 refine aM (aE (λ i _=>?_)) (fee g);apply bV (by unfold pwr;positivity)
 refine fT (by norm_num) (aC ?_)
 intro e he;obtain⟨a,u⟩:=P0 he;exact P1 ⟨a,λ x=>u (by
   rw[aA,bX];exact dG _ x)⟩
lemma L5 (g:iU b H P)(h:iU b H S):bill H (exc b H (P∪S))<=2*tax n:=by
 have e:exc b H (P∪S)=exc b H P∪exc b H S:=by
   ext;simp only[exc,ac,e3,eQ,bF];tauto
 rw[e,lE];refine aM ?_ (N1 (JX g) (JX h));unfold bill;rw[<-fP];exact bJ (M6 λ _ _=>(pp ..).le)
def ban (V:aG n):Test n:=⟨V,1,N9,le_refl _⟩
def j6 (Y:Mo n):Word n:=Y.toList.map ban
lemma KN (Y:Mo n)(G:eN n):wtG (j6 Y) G=∏ V∈Y,cut (ban V) G:=by
 rw[wtG,j6,kx,<-kG _ (nodup_toList _),toList_toFinset]
 rfl
def a9 (A:Mo n)(i:Test n):=i.a*p A {i.U}
def g8 (A:Mo n)(t:Word n):=∀ i∈t,a9 A i<=1/2
def d4 (A:Mo n)(t:Word n):=(t.map (a9 A)).sum
lemma Jf {x y:Ml}(a:0<= x)(b:x<= y)(c:y<=1/2): |log (1-x)+x|≤2*y^2:=by
 have e:0<1-x:=by linarith
 exact abs_le.mpr ⟨by linarith only[ThinCalc.logLower (b.trans c),kI a b 2],by linarith only[cX e,bH y]⟩
lemma xX {z:Ml}(h:0<=z)(a:z<=1/2): -2*z<=log (1-z):=by
 linarith only[(abs_le.mp (Jf h M9 a)).1,aW a h]
lemma D2 (s:g8 A t): -2*d4 A t<= oy A t:=by
 induction t with
 | nil=>simp[oy,d3,d4]
 | cons i t ih=>
   have a:=xX (ak i.lo (pp A {i.U}).le) (s i dP);have b:=ih λ j h=>s j (cB _ h);simp only[oy,d3,d4,gH,gI,a9] at b ⊢;rw[eV];exact N1 a b
lemma KO {Y:Mo n}(a:f8 A (j6 Y++u)):
 -2*bill A Y<=log (Z A ∅ (j6 Y++u))-log (Z A ∅ u)∧
 log (Z A ∅ (j6 Y++u))-log (Z A ∅ u)<=0:=by
 have h:=(xV a).2;let f:=λ i:Test n=>i.a*p A {i.U}
 have b:-2*(nO f (j6 Y)).sum<=oy A (j6 Y):=by
   apply D2
   intro i m
   have j:=a i (P5 (.inl m))
   obtain⟨V,_,rfl⟩:=R0 m
   change 1*p A {V}<1 at j
   change 1*p A {V}<=1/2
   rw[N2] at j ⊢
   by_cases m:(D A {V}).card=0
   · simp[p,cI,m,pwr] at j
   exact bV (by norm_num) (ix (by norm_num) m)
 rw[show(nO f (j6 Y)).sum=bill A Y by
     rw[j6,kx,<-dL _ (nodup_toList _),toList_toFinset];exact aX rfl λ V _=>by simp[f,ban]] at b
 exact⟨b.trans h.1,h.2⟩
def b9 (b:Mm)(H P:Mo n)(t:aG n->Ml):=
 i5 (aY H univ) t++j6 (gY b H\exc b H P)
lemma vt {t:aG n->Ml}(a:f8 A (u++base b H t))(P:Mo n):
 f8 A (u++b9 b H P t)∧
 -2*bill A (exc b H P)<=log (Z A ∅ (u++base b H t))-log (Z A ∅ (u++b9 b H P t))∧
 log (Z A ∅ (u++base b H t))-log (Z A ∅ (u++b9 b H P t))<=0:=by
 have sub:exc b H P⊆gY b H:=(aJ ..).trans (aJ ..);have j:f8 A (j6 (exc b H P)++(u++b9 b H P t)):=by
   intro i hi;apply a;have k:∀ Y⊆gY b H,i∈j6 Y->i∈u++base b H t:=by
     intro Y y m;obtain⟨V,h,rfl⟩:=R0 m;exact P5 (.inr (P5 (.inr
       (ck.mpr ⟨V,mem_toList.mpr (y (mem_toList.mp h)),rfl⟩))))
   rcases P4 hi with h|h
   · exact k _ sub h
   rcases P4 h with h|h
   · exact P5 (.inl h)
   rcases P4 h with h|h
   · exact P5 (.inr (P5 (.inl h)))
   exact k _ aO h
 refine⟨λ i hi=>j _ (P5 (.inr hi)),?_⟩;have e:Z A ∅ (u++base b H t)=Z A ∅ (j6 (exc b H P)++(u++b9 b H P t)):=by
   apply aX rfl;intro G _;change wtG (u++(i5 (aY H univ) t++j6 (gY b H))) G=_;simp only[b9,tN,KN];rw[<-prod_sdiff sub];ring
 rw[e];exact KO j
lemma H5 {t:aG n->Ml}(s:f8 H (base b H t))
 (w:f8 (H∪P) (u++base b H t)) (k:Plan n):
 let y:=log (Z (H∪P) ∅ (u++base b H t))-log (Z H ∅ (base b H t))
 rG H P (b9 b H P t) u k false-2*bill (H∪P) (exc b H P)<=y∧
 y<=rG H P (b9 b H P t) u k true+2*bill H (exc b H P):=by
 have a:=vt (u:=[]) (show f8 H ([]++base b H t) from s) P;simp only[jY] at a;obtain⟨i,j,l⟩:=vt w P;obtain⟨r,q⟩:=L2 a.1 i k;intro y;dsimp only[y];constructor <;> linarith only[j,l,r,q,a.2.1,a.2.2]
def bound (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Plan n)(up:Bool):=
 let t:=λ e=>h*U.w e
 U.l+(∑ e∈aY H univ,(t e)^2/8)+rG H P (b9 b H P t) U.ts j up
def H6 (b:Mm)(H:Mo n)(h:Ml):=
 ∀ w:aG n->Ml,(∀ e∈aY H univ,|w e|≤2) ->
   let t:=λ e=>h*w e
   |log (av (dE b H) (λ G=>exp (j5 b H t G))) -
    ∑ e∈aY H univ,((t e)^2/8)|≤err n/10000
set_option maxHeartbeats 600000 in
lemma tO (hf:(dE b H).Nonempty)(v:d5 b H P){h s:Ml}
 {U:Data n} {X:eN n->Ml} (y:h<=0) (a:H6 b H h) (e:yJ b H h X U s) (q:s<=2) (j:Plan n):
 bound b H P h U j false-2*bill (H∪P) (exc b H P)-err n/10000<=log (mg b H P X)∧
 log (mg b H P X)<=bound b H P h U j true+2*bill H (exc b H P)+err n/10000:=by
 let t:=λ i=>h*U.w i;have w:∀ i∈aY H univ,t i<=0:=λ i _=>fU y (e.1 i).1;have z:=a U.w λ i _=>by rw[cK (e.1 i).1];exact(e.1 i).2.trans q
 have s:=rH (oH hf) t;rw[union_empty] at s;have z':=H5 s (vq e.2.1 (rH v t)) j;dsimp only at z';have t':=xW hf w (u:=[]) (l:=0) (X:=j5 b H t) (by intro G;simp[wq]) ∅
 have m:mg b H ∅ (j5 b H t)=av (dE b H) (λ G=>exp (j5 b H t G)):=by
   simp[mg,av,gated,gB]
 have p:=uI hf (oH hf) (j5 b H t);rw[m] at p;rw[union_empty,jY,N6,m] at t';have f:(0:Ml)<(dE b H).card:=P7 (P9 hf);rw[xW hf w e.2.2 P,t',fj (lQ (uI hf v X) f).ne' (iB _).ne',
   fj (uI hf v X).ne' f.ne',fj (lQ p f).ne' (iB _).ne',
   fj p.ne' f.ne',nj,nj] at z'
 dsimp only[t] at z';unfold bound;constructor <;> linarith only[z'.1,z'.2,(abs_le.mp z).1,(abs_le.mp z).2]
def cost (b:Mm)(H P:Mo n):=∑ e∈D H P,jQ b H e
lemma KP (H P:Mo n):
 log (p H P)=(dS H P-(aA P).card)*log 2:=by
 have e:(D H P).card+(aA H∩aA P).card=(aA P).card:=by
   rw[D,cU,bO]
 have e':((D H P).card:Ml)+dS H P=(aA P).card:=by unfold dS;exact_mod_cast e
 rw[p,cI,pwr,eZ,lF,hL,<-e'];ring
lemma logWeight (g:nN H P) :
 log (iF b H P)=dS H P*log 2-∑ e∈aA P\aA H,jQ b H e:=by
 rw[iF,aZ g,prod_ite,kB,<-my,jn,
   eH,filter_notMem_eq_sdiff,fj (by positivity) (iB _).ne',
   hL,nj,dS,cU (aA P) (aA H)]
 ring
lemma centeredTilt (hf:(dE b H).Nonempty)(a:bitTilt b H){h:Ml}
 (z:|h| *2<=(L n)^6/n):H6 b H h:=by
 intro w hw;let t:=λ e=>h*w e;let X:=λ G:eN n=>∑ e∈aY H univ,if jU G e then t e else 0;have ht:∀ e∈aY H univ,|t e|≤(L n)^6/n:=by
   intro e he;rw[show t e=h*w e from rfl,lG];exact(bj (hw e he) (fI h)).trans z
 have v:=a.2 t ht;rw[aH] at v;have p:0<av (dE b H) (λ G=>exp (X G)):=
   kL (mh (λ _ _=>iB _) hf) (P7 (P9 hf))
 have e:av (dE b H) (λ G=>exp (j5 b H t G))=
   av (dE b H) (λ G=>exp (X G))*exp (-mu b H t):=by
   unfold av;rw[du,M5];simp only[<-lB,j5,aH,jn,sub_eq_add_neg,X,mu]
 change |log (av (dE b H) (λ G=>exp (j5 b H t G))) -
    ∑ e∈aY H univ,(t e)^2/8|≤err n/10000
 have shift (i j k:Ml):i+ -j-k=i-(j+k):=by ring
 rw[e,fj p.ne' (iB _).ne',nj,shift];exact v
lemma L6 {U:aG n}(a:P∈dF U K (b-1) r)(g:iU b H P):
 log (p H P)= -dD (b-1) r*log 2+log (iF b H P)+cost b H P:=by
 rw[KP,p9 a,logWeight g.1];unfold cost D;ring
lemma L8 {U V:aG n}(a:P∈dF U K (b-1) r)(g:iU b H P)
 (a':S∈dF V K (b-1) r) (g':iU b H S):
 log (p H (P∪S))<=(-(2*dD (b-1) r-dS P S))*log 2+
   (log (iF b H P)+log (iF b H S))+(cost b H P+cost b H S):=by
 have e:aA (P∪S)=aA P∪aA S:=bX ..;have m:dS H (P∪S)<=dS H P+dS H S:=by
   unfold dS;rw[e,inter_union_distrib_left];exact_mod_cast dK (aA H∩aA P) (aA H∩aA S)
 have t:((aA (P∪S)).card:Ml)+dS P S=((aA P).card:Ml)+(aA S).card:=by
   rw[e,dS];exact_mod_cast cA (aA P) (aA S)
 rw[p9 a,p9 a'] at t;rw[KP,logWeight g.1,logWeight g'.1];unfold cost D;linarith only[aW m (lA (by norm_num:(1:Ml)<=2)),bZ (λ x=>x*log 2) t]
lemma H7 (a:bs n b x):
 log (1-ε/2)+2*tax n+err n/10000<= -1/250∧
 (4:Ml)+2*tax n+err n/10000<=log (ε/2)+10∧
 (1:Ml)/125+4*tax n+err n/10000<=log (1+ε):=by
 have l:tax n<=1/1000000:=by
   have np:(0:Ml)<n:=by linarith[(bw a).1]
   rw[tax,bE,neg_div,kz np.le,inv_eq_one_div];apply bV (by norm_num)
   rw[mU np];linarith only[fg (log (n:Ml)*(1/10)),a.big]
 have u:err n<=1/100:=gC ..;have b:=cX (show 0<1-ε/2 by norm_num[ε])
 have c:=cX (show 0<(1+ε)⁻¹ by norm_num[ε])
 rw[lF] at c;have d:=gL (show(0:Ml)<200 by norm_num) (show(200:Ml)<=2^8 by norm_num)
 rw[hL] at d;rw[show ε/2=(200:Ml)⁻¹ by norm_num[ε],lF]
 norm_num[ε] at b c d;norm_num[ε];constructor
 · linarith
 constructor <;> linarith[hI]
def net (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Plan n)(up:Bool):=
 bound b H P h U j up-log (p H P)
lemma D3 (p:fQ b k (x-1) H M K r):(n:Ml)-M<= iy (x-1)*n:=by
 obtain⟨P,u⟩:=p.2.2.1;obtain⟨v,j,_⟩:=O6 u;have a:=(O6 (O6 v).1).2.2;rw[cC,dV (bT _),bB] at j;have z:(fz P).card<= n:=by simpa using gA (fz P)
 rw[<-j,gX z];linarith only[a]
def c4 (A S:Mo n)(t:Word n):=
 ((a7 A S t).map λ i=>i.a*p A (S∪{i.U})).sum
lemma lowerC (S:Mo n)(s:f8 A t):p A S-c4 A S t<=C A S t:=by
 have aux (v u:Word n) (h:yI A S u) (a:f8 A (v++u)):
    p A S-(v.map λ i=>i.a*p A (S∪{i.U})).sum<=C A S (v++u):=by
   induction v with
   | nil=>rw[jY] at a ⊢;simp[JU h a]
   | cons i v ih=>
     rw[fA] at a ⊢
     have hi:=i4 a
     have r:=ak (vc S a).1 (vc {i.U} hi).1
     simp only[gH,gI]
     linarith only[JE S a,ih hi,bj r i.lo,bj (vc (S∪{i.U}) hi).2 i.lo]
 have e:=aux _ _ (ou A S t) (nQ S s);rw[uM] at e;exact e
end Avoid
end
end OMA.S_erdos_1156.PlantCalc
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Mm}{A H P:Mo n}{x:Ml}{r:fB}
namespace Duo
variable {g t u v:Word n}{i j:Test n}
def tot (t:Word n)(f:Test n->Ml):=(t.map f).sum
lemma add (t u:Word n)(f:Test n->Ml):tot (t++u) f=tot t f+tot u f:=by
 simp[tot]
lemma cons (t:Word n)(i:Test n)(f:Test n->Ml):tot (i::t) f=f i+tot t f:=by
 simp[tot]
lemma JZ (A S:Mo n)(t u:Word n):c4 A S (t++u)=c4 A S t+c4 A S u:=by
 simp[c4,a7]
lemma ol (A S:Mo n)(t:Word n)(i:Test n):
 c4 A S (i::t)=c4 A S [i]+c4 A S t:=by
 rw[<-JZ,List.singleton_append]
lemma dom (A S:Mo n)(t:Word n)(i:Test n):c4 A S t<=c4 A S (i::t):=by
 rw[ol];apply ej;exact gW λ z hz=>by
   obtain⟨j,_,rfl⟩:=R0 hz;exact ak j.lo (pp ..).le
def rem (A:Mo n)(g:Word n)(i:Test n):=
 c4 A {i.U} g-c4 A {i.U} [i]
def low (A:Mo n)(g:Word n)(i:Test n):=max 0 (p A {i.U}-rem A g i)
def two (A:Mo n)(g:Word n)(i j:Test n):=
 let S:={i.U}∪({j.U}:Mo n)
 max 0 (p A S-(c4 A S g-c4 A S [i]-c4 A S [j]))
def row (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=
 if c6 A {i.U} j then 0 else
 j.a*(if up then p A ({i.U}∪{j.U})-low A g i*low A g j
     else two A g i j-p A {i.U}*p A {j.U})
def Kt (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=i.a*row A g up i j
lemma KQ (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):
 Kt A g up i j=Kt A g up j i:=by
 have e:c6 A {i.U} j↔c6 A {j.U} i:=disjoint_comm;have m:two A g i j=two A g j i:=by
   unfold two;dsimp only;rw[union_comm,sub_right_comm (c4 _ _ g)]
 unfold Kt row;rw[e,m,union_comm];split_ifs <;> ring
def oL (A:Mo n)(g t:Word n):=∀ S,c4 A S t<=c4 A S g
lemma xY (h:oL A g (i::t)):oL A g t:=λ S=>(dom ..).trans (h S)
lemma cov (A S R:Mo n):p A S*p A R<=p A (S∪R):=by
 rw[p,p,p,e3];unfold cI pwr;rw[eZ,eZ,eZ,<-mul_inv,<-cr];exact inv_anti₀ (by positivity) (fT (by norm_num) (dK ..))
lemma A0 (h:oL A g (i::t))(s:f8 A t):low A g i<=C A {i.U} t:=by
 refine max_le (vc _ s).1 (aM ?_ (lowerC _ s));apply iG;unfold rem;rw[le_sub_iff_add_le',<-ol];exact h _
lemma A1 (h:oL A g (i::j::t))(s:f8 A t):
 two A g i j<=C A ({i.U}∪{j.U}) t:=by
 refine max_le (vc _ s).1 (aM ?_ (lowerC _ s));apply iG;rw[le_sub_iff_add_le',le_sub_iff_add_le',<-ol,<-ol];exact h _
set_option maxHeartbeats 900000 in
lemma KR (h:oL A g (i::(t++u)))(s:f8 A (t++u))
 (y:yI A {i.U} u)(e:∀ j∈t,¬c6 A {i.U} j):
 p A {i.U}-tot t (row A g true i)<=C A {i.U} (t++u)∧
 C A {i.U} (t++u)<=p A {i.U}-tot t (row A g false i):=by
 induction t with
 | nil=>rw[jY] at s ⊢;simp[tot,JU y s]
 | cons j t ih=>
   rw[fA] at h s;have h':oL A g (i::(t++u)):=by
     intro R;apply aM _ (h R);rw[ol,ol A R (j::_)];exact N1 M9 (dom ..)
   have ne:=e j dP
   obtain⟨a,c⟩:=ih h' (i4 s) λ k m=>e k (cB _ m)
   have l:=vc {i.U} s;have r:=vc {j.U} (i4 s)
   have lo:=bk (A0 h s) (A0 (xY h) (i4 s)) (fO 0 _) l.1
   have hi:=bk l.2 r.2 r.1 (pp ..).le
   have v:=vc ({i.U}∪{j.U}) (i4 s)
   rw[fA,cons,cons]
   simp only[row,ne,if_false,if_true,Bool.false_eq_true]
   constructor
   · linarith only[a,JE {i.U} s,bj lo j.lo,bj v.2 j.lo]
   linarith only[c,JE {i.U} s,bj hi j.lo,bj (A1 h (i4 s)) j.lo]
lemma KS (A R S:Mo n)(t:Word n):
 c4 A R (a7 A S t++f5 A S t)=c4 A R t:=by
 rw[JZ]
 induction t with
 | nil=>simp[a7,f5,c4]
 | cons j t ih=>
   rw[ol,<-ih];by_cases e:c6 A S j <;>
     simp[a7,f5,e] <;> rw[ol] <;> ring
lemma KT (A:Mo n)(g t:Word n)(up:Bool)(i:Test n):
 tot (a7 A {i.U} t) (row A g up i)=tot t (row A g up i):=by
 induction t with
 | nil=>rfl
 | cons j t ih=>
   rw[cons,<-ih];by_cases e:c6 A {i.U} j
   · simp[a7,row,e]
   simp[a7,e,cons]
lemma KU (h:oL A g (i::t))(s:f8 A t):
 let S:Mo n:={i.U}
 p A S-tot t (row A g true i)<=(C A) S t∧
 (C A) S t<=p A S-tot t (row A g false i):=by
 let S:Mo n:={i.U};have d:oL A g (i::(a7 A S t++f5 A S t)):=by
   intro R;rw[ol,KS,<-ol];exact h R
 have r:=KR d (nQ S s) (ou A S t) (λ j m=>of_decide_eq_true (Q4 m).2)
 rw[uM,KT,KT] at r
 exact r
lemma J1 {z w:Ml}(a:0<=z)(c:z<=w)(d:w<=1/2):
 -z-2*w^2<=log (1-z):=by
 linarith only[(abs_le.mp (Jf a c d)).1]
def J2 (A:Mo n)(up:Bool)(i:Test n):=
 let m:=i.a*p A {i.U}
 0-m-(if up then 0 else 2*m^2)
def tQ (A:Mo n)(g:Word n)(up:Bool)(i:Test n)(t:Word n):=
 J2 A up i+tot t (Kt A g up i)
lemma J3 (A:Mo n)(g t:Word n)(up:Bool)(i:Test n):
 tot t (Kt A g up i)=i.a*tot t (row A g up i):=by
 induction t with
 | nil=>simp[tot]
 | cons j t ih=>rw[cons,cons,ih,eV];rfl
lemma L9 (h:oL A g (i::t))(s:f8 A (i::t)):
 log (1-i.a*(C A) {i.U} t)<=tQ A g true i t ∧
 (i.a*p A {i.U}<=1/2->tQ A g false i t<=log (1-i.a*(C A) {i.U} t)):=by
 obtain⟨a,b⟩:=KU h (i4 s);obtain⟨o,z⟩:=vc {i.U} (i4 s);have m:=bj z i.lo;have p:=sub_pos.mpr (m.trans_lt (s i dP));simp only[tQ,J2,J3,if_true,Bool.false_eq_true,if_false];constructor
 · linarith only[cX p,bj a i.lo]
 intro e;linarith only[bj b i.lo,J1 (ak i.lo o) m e]
def uC (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):=
 tQ A g up i u+(tot t (Kt A g up i)-Kt A g up i i)/2
def xj (A:Mo n)(g u t:Word n)(up:Bool):=tot t (uC A g u t up)
lemma KV (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):
 xj A g u (i::t) up=tQ A g up i (t++u)+xj A g u t up:=by
 have e (v:Word n):
   tot v (uC A g u (i::t) up)=tot v (uC A g u t up)+tot v (Kt A g up i)/2:=by
   induction v with
   | nil=>simp[tot]
   | cons j v ih=>
     rw[cons,cons,cons,ih];have y:uC A g u (i::t) up j=uC A g u t up j+Kt A g up i j/2:=by
       unfold uC;rw[cons,KQ A g up j i];ring
     rw[y];ring
 unfold xj;rw[cons,e];simp only[uC,tQ,cons,add];ring
def small (A:Mo n)(t:Word n):=∀ i∈t,i.a*p A {i.U}<=1/2
lemma J4 (h:oL A g (t++u))(s:f8 A (t++u)):
 d3 (C A) u t<=xj A g u t true∧
 (small A t->xj A g u t false<= d3 (C A) u t):=by
 induction t with
 | nil=>simp[d3,xj,tot]
 | cons i t ih=>
   rw[fA] at h s;obtain⟨a,b⟩:=ih (xY h) (i4 s);obtain⟨c,d⟩:=L9 h s;rw[KV,KV,d3];exact⟨N1 c a,λ m=>N1 (d (m i dP))
    (b λ j hj=>m j (cB _ hj))⟩
def Q (A:Mo n)(u t:Word n)(up:Bool):=xj A (t++u) u t up
lemma sandwich (s:f8 A (t++u)):
 d3 (C A) u t<=Q A u t true∧
 (small A t->Q A u t false<= d3 (C A) u t):=J4 (λ _=>M9) s
lemma yK (A P:Mo n)(t:Word n):small A (a7 A P t):=by
 intro i hi;have h:¬c6 A P i:=of_decide_eq_true (Q4 hi).2;have z:(D A {i.U}).card≠0:=by
   intro e;apply h;simp[c6,gx.mp e]
 apply aM (dQ (pp ..).le i.hi);exact bV (by norm_num) (ix (by norm_num) z)
def J5 (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(w5:Test n->Bool):=
 let t:=λ e=>h*U.w e
 let a:=b9 b H P t
 let u:=f5 H P a
 let v:=a7 H P a
 U.l+(∑ e∈aY H univ,(t e)^2/8)+Q (H∪P) u ((U.ts++v).filter w5) true-Q H u v false
lemma upper (hf:(dE b H).Nonempty)(v:d5 b H P)(h:Ml)
 (U:Data n) (a:sP U.ts) (w5:Test n->Bool):
 net b H P h U w5 true<=J5 b H P h U w5:=by
 let t:=λ e=>h*U.w e;let w:=b9 b H P t;let u:=f5 H P w;let y:=a7 H P w;have l:=rH (oH hf) t;rw[union_empty] at l;have s:f8 H w:=(vt (u:=[]) (show f8 H ([]++base b H t) from l) P).1;have d:=(sandwich (nQ P s)).2 (yK H P w);have f:=(vt (vq a (rH v t)) P).1;have x:f8 (H∪P) ((U.ts++y).filter w5++u):=by
   intro i hi;apply f;rcases P4 hi with r|r
   · exact P5 ((P4 (Q4 r).1).imp
       id λ e=>(Q4 e).1)
   exact P5 (.inr (Q4 r).1)
 have m:=(sandwich x).1;dsimp only[t,u,y,w] at m d;simp only[net,bound,rG,J5,if_true];linarith only[m,d]
set_option maxHeartbeats 1500000 in
lemma frac_nu_lower (a:bs n b x)(hx:996/1000<x)
 (m:(n:Ml)-M<=iy (x-1)*n):
 bE n (if x-1<=46/100 then 182/100 else 201/100)<=nu M (b-1):=by
 let u:=1-iy (x-1)-1/1000
 let y:Ml:=if x-1<=46/100 then 182/100 else 201/100
 have nn:=(bw a).1;have np:(0:Ml)<n:=by linarith
 obtain⟨up,ul,_⟩:=fracBound (x-1) (by linarith)
 change 0<u at up
 have e:∃ i j:Mm,0<j∧1<=(2:Ml)^i*u^j∧
   20001/10000*(i:Ml)<=(j:Ml)*(1+x-y-3/1000):=by
   unfold u y iy;split_ifs <;> try (exfalso;linarith)
   ·exact ⟨3,35,by norm_num,by norm_num,by norm_num;linarith⟩
   ·exact ⟨1,8,by norm_num,by norm_num,by norm_num;linarith⟩
   ·exact ⟨1,7,by norm_num,by norm_num,by norm_num;linarith⟩
   ·exact ⟨1,6,by norm_num,by norm_num,by norm_num;linarith⟩
   ·exact ⟨1,5,by norm_num,by norm_num,by norm_num;linarith⟩
   ·exact ⟨2,9,by norm_num,by norm_num,by norm_num;linarith⟩
   exact ⟨21,94,by norm_num,by norm_num,by norm_num;linarith⟩
 obtain⟨i,j,jp,r,t⟩:=e;have z:=lA r
 rw[fj (by positivity) (by positivity),hL,hL] at z
 have h:=a.bL.2;unfold L at h;rw[<-hJ,dC (by linarith[gG])] at h
 have cb:((b-1:Mm):Ml)<=b:=P3 (cJ ..)
 have v:bE n (y+3/1000-(1+x))<=u^(b-1):=by
   unfold bE;apply(fD (jX np _) (by positivity)).mp;rw[eX np,hL]
   apply gs _ (P7 jp:(0:Ml)<j)
   linarith only[bj z (O4 (b-1)),bj (aW cb (lA (by norm_num:(1:Ml)<=2))) (O4 i),
    bj h (O4 i),aW t (lA (by linarith:(1:Ml)<=n))]
 have f:=ratioNu up.le (show u*n+((b-1:Mm):Ml)<=M by unfold u;linarith[(bw a).2.2.1])
 have g:=(bw a).2.2.2.2.2.2;rw[a.mean] at g
 have t:=a.small.2.2.2
 apply gs _ (show 0<2*aV n^2 by positivity)
 refine aM (aW (show 2*aV n^2<=aV n^3 by linarith only[bj (show 2<=aV n by linarith) (bH (aV n))])
    (show 0<=bE n y by unfold bE;positivity)) ?_
 have r:aV n^3*bE n y=bE n (y+3/1000-(1+x))*(n*bE n x):=by
   rw[cW];unfold bE;conv_rhs=>arg 2;arg 1;rw[<-rpow_one (n:Ml)]
   rw[<-hN np,<-hN np,<-hN np];push_cast;congr 1;ring
 rw[r];refine (bj g (show 0<=bE n (y+3/1000-(1+x)) by unfold bE;positivity)).trans ?_
 linarith only[bj ((aW v (show 0<=nu n (b-1) by unfold nu;positivity)).trans f)
    (show 0<=2*aV n^2 by positivity)]
def rate (n:Mm):=bE n (-45/100)
lemma oA (a:bs n b x):
 0<=rate n∧rate n*aV n^450=1∧aV n^540/(n:Ml)<=rate n/1000:=by
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have s:0<=rate n:=by unfold rate bE;positivity
 have e:rate n*aV n^450=1:=by
   rw[cW];unfold rate bE;rw[<-hN np];norm_num
 refine⟨s,e,?_⟩;have f:rate n*n=aV n^550:=by
   rw[show(n:Ml)=aV n^450*aV n^550 by rw[<-cr,cW];norm_num[bE],
     <-aT,e,N2]
 rw[bW np,du,f,dC (by norm_num:(0:Ml)<1000),cY]
 exact a8 a.small.2.2.2 (by decide)
def nX (H P:Mo n)(R:aG n):Ml:=(D H P∩aI R).card
lemma wv {R:aG n}{S:Mo n}(t:P∈dF R K (b-1) r)
 (a:iU b H P) (s:iU b H S):
 dD (b-1) r+((aA S∩aI R).card:Ml)<=
 nX H (P∪S) R+dS P S+2*bE n (55/100):=by
 have sub:aA P⊆aI R:=by
   intro e h;obtain⟨U,m,i⟩:=Q8 h;refine bD (show U⊆R from ?_) i;have j:fz P=R:=by simp only[dF,kJ,ac] at t;exact t.1.2.2.1
   rw[<-j];exact gQ id m
 have v:aA P∪(aA S∩aI R)⊆D H (P∪S)∩aI R∪
     ((aA H∩aA P)∪(aA H∩aA S)):=by
   rw[e3];intro e he;simp only[D,bF,aR,ag] at he ⊢;have:=@sub e;tauto
 have l:aA P∩(aA S∩aI R)⊆aA P∩aA S:=
   eR (Subset.refl _) aN
 have z:=(aC v).trans ((dK ..).trans
   (jZ (dK ..) _))
 have y:=(kD z (aC l));rw[cA] at y;have e:=(aB (α:=Ml)).mpr y;push_cast at e;rw[<-p9 t];unfold nX dS;have m:=a.2.1;have j:=s.2.1;unfold dS at m j;linarith only[e,m,j]
set_option maxHeartbeats 900000 in
lemma xZ (a:bs n b x)(t:fQ b k (x-1) H M K r):
 let F:=dD (b-1) r/d M
 0<d M∧0<=F∧2*F<=rate n/4∧4*bE n (55/100)*F<=1/1000∧F*n<=10*b∧(r (b-1):Ml)<=n∧dD (b-1) r<=n*aV n:=by
 intro F;let A:=aV n;have j:1000<=A:=a.small.2.2.2;have np:(0:Ml)<n:=by linarith[(bw a).1]
 have m:85*(n:Ml)<=100*M:=by exact_mod_cast t.2.2.2.1.1
 have d':(n:Ml)^2<=10*d M:=by rw[d,cG];nlinarith[(bw a).1]
 have dp:0<d M:=by nlinarith
 have cb:((b-1:Mm):Ml)<=b:=P3 (cJ ..);obtain⟨w,_,z,f⟩:=fR t.2.2.2.2.2.1 (by have:=(bw a).2.1;omega)
 have m:(M:Ml)<=n:=P3 t.2.2.2.1.2.1
 have u:=f.trans (bk m cb (O4 _) np.le);have bnd:F*n<=10*b:=by
   unfold F;rw[du,bW dp];linarith only[aW u np.le,bj d' (O4 b)]
 have e:=bnd;have bnd:F*n<=10*A:=e.trans (bj a.small.2.1 (by norm_num))
 refine⟨dp,N8 z dp.le,?_,?_,e,w.trans m,u.trans (bj a.small.2.1 np.le)⟩
 · have y:F<=A^540/n:=by
     rw[dC np];have p:=a8 j (by decide:1<540)
     rw[jO] at p;linarith
   linarith only[y,(oA a).2.2,(oA a).1]
 have e:(n:Ml)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 rw[show bE n (55/100)=A^550 by unfold A;rw[cW];norm_num]
 apply eG _ np;have y:=a8 j (by decide:551<552)
 have w:=a8 j (by decide:552<1000)
 linarith only[bj bnd (show 0<=A^550 by positivity),y,w,e,
      show 0<=A^551 by positivity]
lemma yL (b:Mm)(H:Mo n)(h q:Ml)(i u:gS n)
 (e:(cC i.1).card=M) (f:(cC u.1).card=M):
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 (∑ v∈aY H univ,(h*U.w v)^2/8)<=
   (h/2)^2*(d M+d (cC i.1∩cC u.1).card):=by
 intro U;let R:=cC i.1;let S:=cC u.1;let B:=aY H univ;let z:=(h/2)^2/2;let w:=λ(V v:aG n)=>if v∈aI V then z else 0;have p:0<=z:=by unfold z;positivity
 have l (V:aG n):(∑ v∈B,w V v)<=d V.card*z:=by
   unfold w;rw[<-bv,M3,aD];exact aW (P3 ((aC (show B.filter (·∈aI V)⊆aI V from
      λ _ hv=>(O6 hv).2)).trans_eq (aP 2 V))) p
 have y:(∑ v∈B,(h*U.w v)^2/8)=∑ v∈B,(w R v+w S v+2*w (R∩S) v):=by
   apply aX rfl;intro v hv;have m:v∉aA H:=(P0 hv).2;have j:v∈aI (R∩S)↔v∈aI R∧v∈aI S:=by
     simp only[aI,ah,gK];tauto
   change (h*((if v∈aY H R then 1 else 0)+(if v∈aY H S then 1 else 0)))^2/8=_;simp only[w,z,j,aY,ag,m,not_false_eq_true,and_true];split_ifs <;> first | ring1 | tauto
 rw[y,aH,aH,<-M4];have c:=l R;have a:=l S;rw[show R.card=M from e] at c;rw[show S.card=M from f] at a;change _<=(h/2)^2*(d M+d (R∩S).card);have d':=l (R∩S);unfold z at c a d';linarith only[c,a,d']
def py (c:Mm)(H P S:Mo n)(U:aG n):Prop:=
 ∃ F∈P,F.card=c∧M8 (aI F) (aA H∪aA S)∧
 (U=F∨∃ v:Fin n,v∉F∧U=insert v F∧M8 (jN F v) (aA H∪aA (P∪S)))
def c5 (c:Mm)(H P S:Mo n)(i:Test n):Bool:=
 decide ((aI i.U∩D H (P∪S)).card<=1∨py c H P S i.U∨py c H S P i.U)
def e4 (A:Mo n)(t:Word n):=tot t λ i=>i.a*p A {i.U}
def A2 (A:Mo n)(u t:Word n)(up:Bool):=Q A u t up+e4 A t
def e5 (c:Mm)(H:Mo n)(R:aG n):=(O5 c H R).card/pwr (c.choose 2)
def uD (b:Mm)(H P:Mo n):=∑ e∈D H P,dU b H e
def slack (P S:Mo n):=1/500+dS P S*rate n/4
def edge (A:Mo n)(i:Test n)(e:aG n):=
 if e∈D A {i.U} then i.a*p A {i.U} else 0
def load (A:Mo n)(t:Word n)(e:aG n):=tot t λ i=>edge A i e
def pB (A:Mo n)(u t:Word n):=
 ∑ e∈aI univ,load A t e*(load A u e+load A t e/2)
def pY (A:Mo n)(i j:Test n):=∑ e∈aI univ,edge A i e*edge A j e
lemma rf (A:Mo n)(i j:Test n):
 pY A i j=(D A {i.U}∩D A {j.U}).card*(i.a*p A {i.U}*(j.a*p A {j.U})):=by
 let Z:=D A {i.U}∩D A {j.U};have s:Z⊆aI univ:=aN.trans (aO.trans (cR _));rw[pY,<-dT s]
 · rw[<-aD,<-M3]
   exact aX rfl λ e he=>by simp[edge,(Q2 he).1,(Q2 he).2]
 intro e _ ne;simp only[Z,aR] at ne;unfold edge;split_ifs <;> first | tauto | simp
lemma wy (A S R:Mo n):
 ((D A S∩D A R).card+1:Ml)*(p A S*p A R)<=p A (S∪R):=by
 let k:=(D A S∩D A R).card;have h:(k:Ml)+1<=(2:Ml)^k:=by
   induction k with
   | zero=>simp
   | succ m ih=>rw[nB,iK];linarith[O4 (α:=Ml) m]
 refine aM (aW h (ak (pp ..).le (pp ..).le)) ?_;exact gN (by
   rw[p,p,p,e3];unfold cI pwr k;rw[eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp)
lemma xk (A:Mo n)(g:Word n)(i j:Test n)(h:¬c6 A {i.U} j):
 let S:Mo n:={i.U}∪{j.U}
 pY A i j-Kt A g false i j<= i.a*j.a*(p A S-two A g i j):=by
 simp only[rf,Kt,row,h,if_false,Bool.false_eq_true];linarith only[bj (wy A {i.U} {j.U}) (ak i.lo j.lo)]
lemma yM (A:Mo n)(g:Word n)(i j:Test n)(h:¬c6 A {i.U} j)
 (r:0<=rem A g i) (t:0<=rem A g j):
 Kt A g true i j<= i.a*j.a*(p A ({i.U}∪{j.U})-p A {i.U}*p A {j.U}+
 p A {i.U}*rem A g j+p A {j.U}*rem A g i):=by
 have a:0<=low A g j:=fO ..;have z:p A {i.U}-rem A g i<=low A g i:=fy ..;have y:p A {j.U}-rem A g j<=low A g j:=fy ..;simp only[Kt,row,h,if_false,if_true];rw[<-aT];apply bj _ (ak i.lo j.lo);have m:=bj y (pp A {i.U}).le;linarith only[m,aW z a,bj (show low A g j<=p A {j.U} from
    max_le (pp ..).le (eD _ t)) r]
def extra (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):=
 let E:=λ j=>Kt A g up i j-pY A i j
 tot u E+tot t E/2-Kt A g up i i/2-
  (if up then 0 else 2*(i.a*p A {i.U})^2)
def rh (A:Mo n)(u t:Word n)(up:Bool):=tot t (extra A (t++u) u t up)
lemma xm (A:Mo n)(i:Test n)(f:Test n->Ml)(t:Word n):
 tot t (λ j=>f j-pY A i j)=tot t f-∑ e∈aI univ,edge A i e*load A t e:=by
 induction t with
 | nil=>simp[tot,load]
 | cons j t ih=>
   rw[cons,cons,ih];simp only[pY,load,cons,eV,aH];ring
lemma x1 (A:Mo n)(u t:Word n)(up:Bool):
 A2 A u t up=pB A u t+rh A u t up:=by
 suffices ∀ v:Word n,
   tot v (uC A (t++u) u t up)+e4 A v=
   (∑ e∈aI univ,load A v e*(load A u e+load A t e/2))+
     tot v (extra A (t++u) u t up) from this t
 intro v
 induction v with
 | nil=>simp[load,e4,tot]
 | cons i v ih=>
   have w:e4 A (i::v)=i.a*p A {i.U}+e4 A v:=cons ..;have l:uC A (t++u) u t up i+i.a*p A {i.U}=
      (∑ e∈aI univ,edge A i e*(load A u e+load A t e/2))+extra A (t++u) u t up i:=by
     simp only[uC,tQ,J2,extra,xm,eV,aH,
       <-hJ,<-lS]
     ring
   rw[cons,w,cons];simp only[load,cons,jq,aH] at ih l ⊢;linarith only[ih,l]
def A3 (b M:Mm)(H:Mo n)(r:fB)(q:Ml)(i u:gS n):=
 let c:=b-1
 let m:=(r c:Ml)
 let V:=nu M c
 let N:=d M
 let F:=dD c r/N
 let G:=q*V*d c/N
 let h:=2*(q*V*d c-dD c r)/N
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 let R:=cC i.1
 let W:=cC u.1
 let P:=i.2
 let S:=u.2
 let z:=P∪S
 let a:=b9 b H z (λ e=>h*U.w e)
 let v:=a7 H z a
 let y:=f5 H z a
 let t:=(U.ts++v).filter (c5 c H P S)
 let L:=uD b H z
 let θ:=bS n b
 L+2*m*n/pwr c+q*(e5 c H R+e5 c H W)+
   F*(nX H z R+nX H z W)+q*(2*m+ey c P W+ey c S R)-q^2*V
   <=e4 (H∪z) t-e4 H v+slack P S ∧
 pB (H∪z) y t-pB H y v<=
   (d b-1)*θ*L-(D H z).card*θ^2/2+2*G*θ*N+
   (G^2-2*G*(h/2))*(N+d (R∩W).card)+slack P S/2 ∧
 rh (H∪z) y t true-rh H y v false<=
   q*(centerB b H R+centerB b H W)-2*G*θ*N+q^2*nu (R∩W).card c+slack P S/2
lemma KX (b:Mm)(H P:Mo n):
 cost b H P=uD b H P-(d b-1)*bS n b*uD b H P+
 (D H P).card*bS n b^2/2:=by
 unfold cost jQ;rw[aH,<-M5,M3,aD];unfold uD;ring
lemma A4 {F G N h l:Ml}(h₀:h/2=G-F):
 (G^2-2*G*(h/2))*(N+l)+(h/2)^2*(N+l)=F^2*N+F^2*l:=by
 rw[h₀];ring
set_option maxHeartbeats 2000000 in
lemma uE {i u:gS n}{q:Ml}(a:A3 b M H r q i u)
 (hf:(dE b H).Nonempty) (v:d5 b H (i.2∪u.2)) (dp:0<d M)
 (e:(cC i.1).card=M) (f:(cC u.1).card=M):
 let c:=b-1;let m:=(r c:Ml);let V:=nu M c;let N:=d M;let F:=dD c r/N;let h:=2*(q*V*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let z:=i.2∪u.2;let l:=(R∩W).card
 net b H z h U (c5 c H i.2 u.2) true+cost b H z<=
  0-2*m*n/pwr c-F*(nX H z R+nX H z W)-q*(2*m+ey c i.2 W+ey c u.2 R)+
   q^2*V+dD c r^2/N+F^2*d l+q^2*nu l c+2*slack i.2 u.2:=by
 intro c m V N F h U R W z l;have e₁:sP U.ts:=lu (pQ _ _) (pQ _ _);refine aM (N1 (upper hf v h U e₁ _) M9) ?_;have w:=yL b H h q i u e f;have y:=A4 (N:=N) (l:=d l) (F:=F) (G:=q*V*d c/N) (h:=h)
    (by unfold F h;ring)
 have t:F^2*N=dD c r^2/N:=by
   have j:0<N:=dp;unfold F;field_simp
 rw[t] at y;have j:U.l=q*(e5 c H R+e5 c H W)-
   q*(centerB b H R+centerB b H W):=by
   dsimp only[U,pw,c7,c,e5,R,W];ring
 obtain⟨a₁,a₂,a₃⟩:=a;let Y:=b9 b H z (λ e=>h*U.w e);let B:=f5 H z Y;let J:=a7 H z Y;let T:=(U.ts++J).filter (c5 c H i.2 u.2);have b₁:=x1 (H∪z) B T true;have b₂:=x1 H B J false;unfold A2 at b₁ b₂;dsimp only[J5];rw[j,KX];dsimp only[B,J,T,Y,F,U,h,m,V,N,z,R,W,l,c] at w y a₁ a₂ a₃ b₁ b₂ ⊢;linarith only[a₁,a₂,a₃,w,y,b₁,b₂]
end Duo
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Real Finset Filter Classical
noncomputable section
variable {n b c k M K t:Mm}{H P S Z A:Mo n}{R W U V e:aG n}{r:fB}{x q B:Ml}
lemma iu (A Z:Mo n):aA (A∪Z)=aA A∪aA Z:=by simp[aA,bX]
lemma c8 (A:Mo n)(U:aG n):D A {U}=aY A U:=by simp[D,aA,aY]
lemma Ma (H Z:Mo n):aA (D H Z)=D H Z:=by
 ext e;constructor
 · intro h
   obtain⟨f,i,j⟩:=Q8 h;have g:=(O8 (cR Z (P0 i).1)).2;obtain⟨a,d⟩:=O8 j
   rwa[aL a (by omega)]
 intro h;exact Q9 ⟨e,h,O9 ⟨Subset.refl _,
   (O8 (cR Z (P0 h).1)).2⟩⟩
lemma h7 (h:P∈dF R K c r):
 ev P∧(∀ U∈P,U.card<=c)∧(∀ U∈P,U⊆R):=by
 simp only[dF,kJ,ac] at h;obtain⟨⟨_,a,e,_,m⟩,_⟩:=h;exact⟨a,λ U i=>(m U i).2,λ U i=>e ▸ gQ id i⟩
lemma vx (h:P∈dF R K c r)(hc:1<=c):
 (P.filter (·.card=c)).card=r c:=by
 simp only[dF,ac] at h;exact h.2 c (fo.mpr ⟨hc,M9⟩)
lemma oS (h:P∈dF R K c r)(hc:1<=c)(l:R⊆W):
 ey c P W=r c:=by
 unfold ey num;rw[<-vx h hc];apply bZ (Nat.cast:Mm->Ml);apply bZ mP;ext U;simp only[ac];exact⟨λ m=>⟨m.1,m.2.1⟩,λ m=>⟨m.1,m.2,((h7 h).2.2 U m.1).trans l⟩⟩
def sj (c:Mm)(H P S:Mo n):=
 P.filter λ F=>F.card=c∧M8 (aI F) (aA H∪aA S)
def pool (c:Mm)(H P S:Mo n):=sj c H P S∪sj c H S P
lemma wA (i:U∈P):aI U⊆aA P:=gQ aI i
lemma pC (d:ev P)(i:U∈P)(j:V∈P)(ne:U≠V):
 M8 (aI U) (aI V):=by
 apply Q7;intro e a b;obtain⟨l,m⟩:=O8 a;obtain⟨v,w⟩:=P8 (show 0<e.card by omega)
 exact Q6 (d i j ne) (l w) ((O8 b).1 w)
lemma JF (d:ev P)(a:iU b H P)(c:Mm)(W:aG n)(S:Mo n):
 ey c P W<=((sj c H P S).filter (·⊆W)).card+bE n (55/100)+dS P S:=by
 let m:=λ F:aG n=>F.card=c∧F⊆W;let Y:=sj c H P S;let T:=P.filter λ F=>¬ M8 (aI F) (aA H∪aA S);have f:P.filter m⊆Y.filter (·⊆W)∪T:=by
   intro F h;obtain⟨i,e,w⟩:=O6 h;by_cases j:M8 (aI F) (aA H∪aA S)
   · exact dG _ (O7 ⟨O7 ⟨i,e,j⟩,w⟩)
   exact cF _ (O7 ⟨i,j⟩)
 let L:=λ F=>aI F∩(aA H∪aA S);have z:(T:Set (aG n)).PairwiseDisjoint L:=by
   intro F i G j ne;exact(pC d (O6 i).1 (O6 j).1 ne).mono aN aN
 have l:T.biUnion L⊆(aA H∩aA P)∪(aA P∩aA S):=by
   intro e i;obtain⟨F,j,u⟩:=Q8 i;obtain⟨v,w⟩:=Q2 u;have t:=wA (O6 j).1 v;simp only[bF,aR] at w ⊢;tauto
 have y:T.card<=(T.biUnion L).card:=by
   rw[iC z];simpa using (aE (s:=T) (f:=λ _=>1) (g:=λ F=>(L F).card)
     λ F h=>P9 (eM.mp (O6 h).2))
 have u:=(aC f).trans ((dK ..).trans
   (jZ (y.trans ((aC l).trans (dK ..))) _))
 have o:=aB (α:=Ml) |>.mpr u;push_cast at o;have hm:ey c P W=((P.filter m).card:Ml):=by
   unfold ey num;apply bZ (Nat.cast:Mm->Ml);apply bZ mP;ext;simp[m]
 rw[hm];have p:=a.2.1;unfold dS at p ⊢;linarith only[p,o]
lemma e6 (h:U.card=c): (aI U).card=c.choose 2:=by rw[aI,aP,h]
lemma many (h:U.card=c)(hc:3<=c):1<(aI U).card:=by
 rw[e6 h];exact lt_of_lt_of_le (by decide:1<cS 3 2) (cH 2 hc)
lemma pD (i:U∈sj c H P S)(j:V∈sj c H S P):
 M8 (aI U) (aI V):=
 ((eQ.mp (O6 i).2.2).2).mono_right (wA (O6 j).1)
lemma uN (a:iU b H P)(s:iU b H S)(dp:ev P)(ds:ev S)
 (hc:3<=c) (W:aG n):
 ey c P W+ey c S W<=
 ((pool c H P S).filter (·⊆W)).card+2*(bE n (55/100)+dS P S):=by
 have h:M8 (sj c H P S) (sj c H S P):=by
   apply Q7;intro U i j;have d:=disjoint_self.mp (pD i j);have p:=many (O6 i).2.1 hc;simp[d] at p
 have m:=JF dp a c W S;have l:=JF ds s c W P;rw[pool,filter_union,cQ (h.mono (aJ ..) (aJ ..)),dI];rw[dS,cU] at l;unfold dS at m ⊢;linarith only[m,l]
lemma poolInfo (i:U∈pool c H P S):
 U.card=c∧M8 (aI U) (aA H)∧aI U⊆aA (P∪S)∧
 (∀ V:aG n,V=U∨(∃ v:Fin n,v∉U∧V=insert v U∧
    M8 (jN U v) (aA H∪aA (P∪S)))->
    py c H P S V∨py c H S P V):=by
 rcases S1 i with i|i
 · obtain⟨j,e,f⟩:=O6 i
   rw[iu];exact⟨e,(eQ.mp f).1,(wA j).trans fK,
     λ V t=>.inl ⟨U,j,e,f,by rw[iu];exact t⟩⟩
 obtain⟨j,e,f⟩:=O6 i;rw[iu];exact⟨e,(eQ.mp f).1,(wA j).trans gP,
    λ V t=>.inr ⟨U,j,e,f,by rw[iu,union_comm (aA S)];exact t⟩⟩
lemma wB (a:Gd H x)(l:Gd P B):Gd (H∪P) (x+B):=by
 intro v;have s:nbr (H∪P) v⊆nbr H v∪nbr P v:=by
   intro u h;obtain⟨e,i,j,m⟩:=b7.mp h;rw[iu] at i;exact(S1 i).elim
    (λ r=>dG _ (b7.mpr ⟨_,r,j,m⟩))
    λ r=>cF _ (b7.mpr ⟨_,r,j,m⟩)
 apply aM (P3 ((aC s).trans (dK ..)));rw[dI];exact N1 (a v) (l v)
lemma x2 (h:P∈dF R K c r):Gd P c:=by
 intro v;refine P3 ((aC ?_).trans
   (oO (h7 h).1 (h7 h).2.1 v))
 intro u i;obtain⟨e,m,t,z⟩:=b7.mp i;obtain⟨F,j,s⟩:=Q8 m;exact b7.mpr ⟨F,j,(O8 s).1 t,(O8 s).1 z⟩
def x3 (A:Mo n)(U:aG n):=
 (univ:aG n).filter λ v=>v∉U∧M8 (jN U v) (aA A)
lemma pE {v:Fin n}(_h:v∉U)(j:e∈jN U v):v∈e∧(e.erase v).Nonempty:=by
 obtain⟨i,m⟩:=P0 j;obtain⟨l,f⟩:=O8 i;have a:v∈e:=by
   by_contra t;exact m (O9 ⟨λ w g=>(T6 (l g)).resolve_left (by grind),f⟩)
 exact⟨a,P8 (by rw[eB a,f];decide)⟩
lemma yN (a:Gd A B)(U:aG n):
 (n:Ml)<=(x3 A U).card+U.card*(1+B):=by
 have s:(univ:aG n)⊆x3 A U∪(U∪U.biUnion (nbr A)):=by
   intro v i;by_cases h:v∈U
   · exact cF _ (dG _ h)
   by_cases j:M8 (jN U v) (aA A)
   · exact dG _ (O7 ⟨i,h,j⟩)
   obtain⟨e,f,m⟩:=S5 j;obtain⟨l,u,z⟩:=pE h f;obtain⟨ne,g⟩:=T0 z;have w:=(O8 (P0 f).1).1 g;exact cF _ (cF _ (Q9
    ⟨u,(T6 w).resolve_left ne,b7.mpr ⟨e,m,g,l⟩⟩))
 have y:((U.biUnion (nbr A)).card:Ml)<=U.card*B:=by
   apply aM (P3 ek);rw[fu];simpa using aE (s:=U) λ v _=>a v
 have z:=aB (α:=Ml) |>.mpr ((aC s).trans
   ((dK ..).trans (jZ (dK ..) _)))
 rw[bB,dI,dI] at z;linarith only[z,y]
def bad (Z A:Mo n)(U:aG n):Prop:=
 1<=(aI U∩aA Z).card∧2<=(aI U∩aA A).card
lemma A5 (i:U∈R.powersetCard (t+1))(h:bad Z A U):
 ∃ V∈d8 Z R t 1,∃ a∈V,∃ v∈nbr A a,insert v V=U:=by
 obtain⟨s,u⟩:=O8 i;obtain⟨e,he⟩:=P8 h.1;obtain⟨l,o⟩:=Q2 he;obtain⟨eU,e2⟩:=O8 l;have m:¬aI U∩aA A⊆{e}:=by
   intro f;have y:=h.2.trans (aC f);simp at y
 obtain⟨p,hp,ne⟩:=not_subset.mp m;obtain⟨b,a⟩:=Q2 hp;obtain⟨pU,p2⟩:=O8 b;obtain⟨v,vp,ve⟩:=not_subset.mp (show ¬p⊆e from λ g=>ne
    (eg.mpr (aL g (by omega))))
 obtain⟨w,z⟩:=P8 (show 0<(p.erase v).card by rw[eB vp,p2];decide)
 have j:=pU vp;refine⟨U.erase v,O7 ⟨O9
   ⟨(fV ..).trans s,by rw[eB j,u];omega⟩,P9
   ⟨e,Q3 ⟨O9 ⟨λ y g=>T5 ⟨by grind,eU g⟩,e2⟩,o⟩⟩⟩,
   w,erase_subset_erase _ pU z,v,b7.mpr ⟨_,a,(T0 z).2,vp⟩,kv j⟩
lemma A6 (hd:(n:Ml)^2<=10*d R.card)(np:0<(n:Ml))
 (z:((aA Z).card:Ml)<=2*n*aV n) (tc:(t:Ml)<=aV n) (p:1000<=aV n):
 ((d8 Z R t 1).card:Ml)*n<=R.card.choose t*aV n^4:=by
 let T:=aV n;have tp:0<=T:=by unfold T;linarith
 have dp:0<d R.card:=by nlinarith
 have y:((d8 Z R t 1).card:Ml)<=∑ U∈R.powersetCard t,hit Z U:=by
   unfold d8;rw[<-N5 (((_ :Mo n).card):Ml),<-aD,<-M3,bv];apply aE;intro U _
   split
   · unfold hit;exact_mod_cast ‹1<=_›
   exact oY ..
 rw[oG Z R t dp,aP] at y;apply(aW y np.le).trans;rw[aT];apply bj _ (O4 _);rw[<-hJ,du,bW dp];have g:hit Z R<=2*n*T:=(P3 (aC cO)).trans z;apply aM (b:=T^2*(2*n*T)*n)
 · exact aW (bk (d6 tc) g (oY ..) (by positivity)) np.le
 have e:=a8 p (by decide:3<4)
 change 1000*T^3<=T^4 at e;linarith only[bj hd (show 0<=T^3 by positivity),aW e dp.le,
   show 0<=T^3*d R.card by positivity]
def rI (t:Mm)(Z A:Mo n)(U:aG n):=if bad Z A U then 4*aV n^2*cx t else 0
lemma xq (Z A:Mo n)(t:Mm)(U:aG n):0<=rI t Z A U:=by
 unfold rI cx;split <;> positivity
set_option maxHeartbeats 1000000 in
lemma wC (a:bs n b x)(hd:(n:Ml)^2<=10*d R.card)
 (hr:85*n<=100*R.card) (z:((aA Z).card:Ml)<=2*n*aV n)
 (gt:Gd A B) (bp:0<=B) (ht:1<=t) (tc:t<=b):
 (∑ U∈R.powersetCard t,rI t Z A U)*n^2<=nu R.card t*aV n^12*B:=by
 cases t with
 | zero=>omega
 | succ t=>
   let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
   have np:(0:Ml)<n:=by linarith[(bw a).1]
   have te:((t+1:Mm):Ml)<=T:=(P3 tc).trans a.small.2.1;have tl:(t:Ml)<=T:=by push_cast at te;linarith
   have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   let E:=(R.powersetCard (t+1)).filter (bad Z A);have z':E⊆(d8 Z R t 1).biUnion λ V=>
       V.biUnion λ u=>(nbr A u).image λ v=>insert v V:=by
     intro U i;obtain⟨V,l,u,m,v,h,e⟩:=A5 (O6 i).1 (O6 i).2;exact Q9 ⟨V,l,Q9 ⟨u,m,Q1 ⟨v,h,e⟩⟩⟩
   have c':(E.card:Ml)<=(d8 Z R t 1).card*(T*B):=by
     refine aM (P3 ((aC z').trans ek)) ?_;rw[fu,<-aD,<-M3];apply aE;intro V h;apply aM (P3 ek);rw[fu];refine aM (aE λ u (_:u∈V)=>(P3 iX).trans (gt u)) ?_;rw[M3,aD,(O8 (O6 h).1).2];exact aW tl bp
   have w:(R.card.choose t:Ml)*n<=R.card.choose (t+1)*(2*T):=by
     have g:=fX R.card t;have e:R.card.choose t*n<=R.card.choose (t+1)*(2*(t+1)):=by
       rw[dZ,g];have j:=eI (R.card.choose t) (show n<=2*(R.card-t) by omega)
       rwa[dZ _ 2] at j
     apply aM (b:=(R.card.choose (t+1):Ml)*(2*↑(t+1:Mm))) (by exact_mod_cast e)
     gcongr
   have l:=A6 hd np z tl p;unfold rI;rw[<-bv,M3,aD];change (E.card:Ml)*(4*T^2*cx (t+1))*n^2<=
     (R.card.choose (t+1):Ml)*cx (t+1)*T^12*B
   have cp:0<=cx (t+1):=(cE _).le;have e:=a8 p (by decide:8<12)
   linarith only[aW c' (show 0<=4*T^2*cx (t+1)*n^2 by positivity),
      aW l (show 0<=4*T^3*B*cx (t+1)*n by positivity),
      aW w (show 0<=4*T^7*B*cx (t+1) by positivity),
      aW e (show 0<=(R.card.choose (t+1):Ml)*B*cx (t+1) by positivity),
      show 0<=(R.card.choose (t+1):Ml)*B*cx (t+1)*T^8 by positivity]
def hits (H Z:Mo n)(U:aG n):=(aI U∩D H Z).card
def kept (c:Mm)(H P S:Mo n)(U:aG n):=
 if c5 c H P S (ban U) then p (H∪(P∪S)) {U} else 0
lemma tf (c:Mm)(H P S:Mo n)(U:aG n):0<=kept c H P S U:=by
 unfold kept;split;exact(pp ..).le;exact M9
lemma rj (H Z:Mo n)(U:aG n):aY H U∩D H Z=aI U∩D H Z:=by
 ext;simp only[aY,aR,D,ag];tauto
lemma hot (H Z:Mo n)(i:Test n):¬c6 H Z i↔0<hits H Z i.U:=by
 rw[c6,disjoint_comm,c8,eM,<-cZ,rj];rfl
lemma n9 (H Z:Mo n)(U:aG n):D (H∪Z) {U}=aY H U\D H Z:=by
 rw[c8];ext;simp only[aY,D,iu,bF,ag];tauto
lemma ow (h:hits H (P∪S) U<=1)(c:Mm):
 kept c H P S U=(1+(hits H (P∪S) U:Ml))*cI (aY H U):=by
 have g:c5 c H P S (ban U)=true:=decide_eq_true (Or.inl h);rw[kept,aZ g,p,n9];have e:=bO (aY H U) (D H (P∪S));rw[rj] at e
 generalize eq:hits H (P∪S) U=k at *
 unfold hits at eq;rw[eq] at e;unfold cI pwr
 interval_cases k
 · rw[show(aY H U\D H (P∪S)).card=(aY H U).card by omega];norm_num
 rw[<-e,iK];push_cast;field_simp;ring
lemma topHit (i:U∈pool c H P S)(hc:3<=c):
 1<hits H (P∪S) U∧kept c H P S U=1:=by
 obtain⟨f,d,s,j⟩:=poolInfo i;have y:aI U⊆D H (P∪S):=λ _ m=>P1 ⟨s m,Q6 d m⟩;have g:c5 c H P S (ban U)=true:=decide_eq_true (Or.inr (j U (.inl rfl)));rw[hits,inter_eq_left.mpr y,kept,aZ g,p,n9,
    eE.mpr (show aY H U⊆D H (P∪S) from aO.trans y)]
 exact⟨many f hc,by simp[cI,pwr]⟩
lemma oT (A:Mo n)(v w:Word n):e4 A (v++w)=e4 A v+e4 A w:=add ..
lemma via (A:Mo n)(Y:Mo n)(f:aG n->Test n)(s:Test n->Bool):
 e4 A ((Y.toList.map f).filter s)=∑ U∈Y,if s (f U) then (f U).a*p A {(f U).U} else 0:=by
 unfold e4 tot;have e (g:aG n->Ml):(Y.toList.map g).sum=∑ i∈Y,g i:=by rw[<-dL _ (nodup_toList _),toList_toFinset]
 rw[<-e]
 generalize Y.toList=l
 induction l with
 | nil=>simp
 | cons i l ih=>cases h:s (f i) <;> simp[h,ih]
lemma KY (c:Mm)(H P S Y:Mo n)(t:aG n->Ml):
 e4 (H∪(P∪S)) ((i5 Y t).filter (c5 c H P S))=
 ∑ U∈Y,(1-exp (min (t U) 0))*kept c H P S U:=by
 rw[i5,via];apply aX rfl;intro U _;change (if c5 c H P S (ban U) then (1-exp (min (t U) 0))*p (H∪(P∪S)) {U} else 0)=_;unfold kept
 split <;> simp
lemma KZ (c:Mm)(H P S Y:Mo n):
 let Z:=P∪S;let V:=a7 H Z (j6 Y)
 e4 (H∪Z) (V.filter (c5 c H P S))-e4 H V=
 ∑ U∈Y with 0<hits H Z U,(kept c H P S U-cI (aY H U)):=by
 intro Z V;have w (A:Mo n) (s:Test n->Bool):
    e4 A (V.filter s)=
     ∑ U∈Y with 0<hits H Z U,if s (ban U) then p A {U} else 0:=by
   rw[show V=(Y.toList.map ban).filter (λ i=>decide (¬c6 H Z i)) from rfl,
       jz,via,bv]
   apply aX rfl;intro U _;simp only[Bool.and_eq_true,decide_eq_true_eq,hot,ban,N2];split_ifs <;> first | rfl | tauto | simp_all
 have h:=w H (λ _=>true);simp only[lh,if_true,p,c8] at h;rw[w,h,<-bC];rfl
def fans (c:Mm)(H P S:Mo n):=
 (pool c H P S).biUnion λ U=>(x3 (H∪(P∪S)) U).image λ v=>insert v U
lemma fanSize (a:Gd (H∪(P∪S)) B)(dp:ev P)(ds:ev S)(hc:3<=c):
 ((pool c H P S).card:Ml)*(n-c*(1+B))<=(fans c H P S).card:=by
 let E:=λ U:aG n=>(x3 (H∪(P∪S)) U).image λ v=>insert v U;have d:(pool c H P S:Set (aG n)).PairwiseDisjoint E:=by
   intro U i V j ne;have f:M8 (aI U) (aI V):=by
     rcases S1 i with i|i <;> rcases S1 j with j|j
     · exact pC dp (O6 i).1 (O6 j).1 ne
     · exact pD i j
     · exact(pD j i).symm
     exact pC ds (O6 i).1 (O6 j).1 ne
   apply Q7;intro W l y;obtain⟨u,_,rfl⟩:=Q0 l;obtain⟨v,_,e⟩:=Q0 y;have h:=aC (mN (fC u U)
     (show V⊆insert u U by rw[<-e];exact fC ..))
   have h':=card_insert_le u U;have g:=cA U V;have s:=(poolInfo i).1;have t:=(poolInfo j).1;have k:0<(aI (U∩V)).card:=by
     rw[aI,aP];exact fF (by omega)
   obtain⟨z,hz⟩:=P8 k;exact Q6 f (bD (show U∩V⊆U from aN) hz)
     (bD cO hz)
 rw[fans,iC d,fu,<-aD,<-M3];refine aE λ U i=>?_;dsimp only[E];rw[eY]
 · have w:=yN a U
   rw[(poolInfo i).1] at w;linarith
 intro v j u l e;change insert v U=insert u U at e;have h:v∈insert u U:=by rw[<-e];simp
 exact(T6 h).resolve_right (O6 j).2.1
lemma rK (h:U.card=b)(hb:3<=b)(d:M8 (aI U) (aA H)):
 U∈eF b H:=by
 have m:U∉H:=by
   intro i;obtain⟨e,l⟩:=P8 (lt_trans Nat.zero_lt_one (many h hb));exact Q6 d l (wA i l)
 exact P1 ⟨P1
   ⟨O9 ⟨bT _,h⟩,m⟩,λ i=>by
     have y:=(O6 i).2;rw[R5 d,dY] at y;omega⟩
lemma pR (h:V∈fans c H P S)(hc:3<=c)(e:c+1=b):
 V∈eF b H∧1<hits H (P∪S) V∧kept c H P S V=1/pwr c:=by
 obtain⟨U,i,w⟩:=Q8 h;obtain⟨v,j,rfl⟩:=Q0 w;obtain⟨_,m,d⟩:=O6 j;rw[iu] at d;obtain⟨f,g,l,y⟩:=poolInfo i;have a:aI U⊆aI (insert v U):=bD (fC ..);have t:aI (insert v U)=aI U∪jN U v:=(union_sdiff_of_subset a).symm;have k:(insert v U).card=b:=by rw[dR m,f,e]
 have s:aI U⊆D H (P∪S):=λ _ u=>P1 ⟨l u,Q6 g u⟩;have o:c5 c H P S (ban (insert v U))=true:=decide_eq_true
   (Or.inr (y _ (.inr ⟨v,m,rfl,d⟩)))
 refine⟨rK k (by omega) (by rw[t];exact disjoint_union_left.mpr ⟨g,(eQ.mp d).1⟩),
   (many f hc).trans_le (aC (subset_inter a s)),?_⟩
 have r:D (H∪(P∪S)) {insert v U}=jN U v:=by
   rw[c8,aY,iu,t];ext z;have w:=@l z;have q: z∈jN U v->z∉aA H∪aA (P∪S):=λ h=>Q6 d h;simp only[ag,bF] at q ⊢;tauto
 rw[kept,aZ o,p,r,cI,jN,dV a,e6 f,e6 k,<-e,
   fZ]
 simp
def touched (b:Mm)(H Z:Mo n):=(eF b H).filter λ U=>0<hits H Z U
lemma tg (b:Mm)(H Z:Mo n):
 ((gY b H\exc b H Z).filter λ U=>0<hits H Z U)=touched b H Z:=by
 ext U;have m:¬M8 (aY H U) (D H Z)↔0<hits H Z U:=by
   rw[eM,<-cZ,rj];rfl
 simp only[touched,eF,exc,ac,ag,m];tauto
lemma A7 (b:Mm)(H Z:Mo n):
 uD b H Z=∑ U∈touched b H Z,hits H Z U*cI (aY H U):=by
 unfold uD dU touched;simp only[bv];rw[fE];apply aX rfl;intro U _;have e:(D H Z).filter (·∈aY H U)=aI U∩D H Z:=by
   rw[<-rj];ext;simp[nr]
 rw[<-bv,e,M3,aD];unfold hits
 split
 · rfl
 next h=>rw[fN h,gE,eL]
lemma ob (h:U∈eF b H):
 U∈(univ:aG n).powersetCard b∧cI (aY H U)<=2*cx b:=by
 obtain⟨i,j⟩:=P0 h;have a:=(P0 i).1;refine⟨a,?_⟩;have t:(aI U∩aA H).card<2:=jI λ s=>j (O7 ⟨i,s⟩);have z:=(bO (aI U) (aA H));rw[fS (O8 a).2];unfold aY cI pwr;rw[<-z,cr];have e:=fT (show(1:Ml)<=2 by norm_num) (show(aI U∩aA H).card<=1 by omega)
 field_simp
 all_goals simpa using e
lemma A8 (a:bs n b x)(hc:3<=c)(e:c+1=b)(H P S:Mo n):
 let Z:=P∪S;let v:=a7 H Z (j6 (gY b H\exc b H Z))
 uD b H Z+(fans c H P S).card*(1/pwr c)<=
   e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v+
   ∑ U∈(univ:aG n).powersetCard b,rI b Z Z U:=by
 intro Z v;let T:=touched b H Z;have sub:T⊆(univ:aG n).powersetCard b:=λ _ i=>(ob (O6 i).1).1;have m:fans c H P S⊆T:=by
   intro U h;obtain⟨i,l,_⟩:=pR h hc e;exact O7 ⟨i,by unfold Z;omega⟩
 have f:(fans c H P S).card*(1/pwr c)=∑ U∈T,if U∈fans c H P S then 1/pwr c else 0:=by
   rw[<-bv,eH,T8 m,M3,aD]
 unfold v;rw[KZ,tg,A7,f];refine aM ?_ (N1 M9
   (ao sub (λ U _ _=>xq ..) (f:=rI b Z Z)))
 rw[<-aH,<-aH];apply aE;intro U h;obtain⟨i,l⟩:=O6 h;obtain⟨j,w⟩:=ob i;by_cases u:hits H Z U<=1
 · have y:U∉fans c H P S:=λ z=>not_lt_of_ge u (pR z hc e).2.1
   rw[bA y,ow u];linarith only[xq Z Z b U]
 have y:2<=(aI U∩aA Z).card:=aM (show 2<=hits H Z U by omega)
    (aC (eR (Subset.refl _) aO))
 have g:(if U∈fans c H P S then 1/pwr c else 0)<=kept c H P S U:=by
   split
   next y=>exact(pR y hc e).2.2.ge
   exact tf ..
 have l':(hits H Z U:Ml)<=aV n^2:=by
   refine(P3 (aC aN)).trans ?_;rw[e6 (O8 j).2];exact d6 a.small.2.1
 have p:1<=aV n^2:=fW (by linarith[a.small.2.2.2])
 have h':bad Z Z U:=⟨by omega,y⟩
 rw[rI,aZ h'];linarith only[g,bk (show(hits H Z U:Ml)+1<=2*aV n^2 by linarith) w
    (show 0<=cI (aY H U) by unfold cI pwr;positivity) (by positivity)]
lemma wD {Y X:Mo n}(h:Y⊆X)(f:aG n->Ml):
 (∑ U∈Y,f U)=∑ U∈X,if U∈Y then f U else 0:=by
 rw[<-bv,eH,T8 h]
lemma uO (c:Mm):cx c=1/pwr (c.choose 2):=by
 rw[cx,d,kz (by norm_num),fH,eZ,pwr]
lemma uP (c:Mm)(H:Mo n)(R:aG n):
 e5 c H R=((O5 c H R).card:Ml)*cx c:=by rw[e5,uO,mul_one_div]
lemma xr (H Z:Mo n)(R:aG n)(c:Mm)(dp:0<d R.card):
 nu R.card c*d c/d R.card*nX H Z R=
   ∑ U∈R.powersetCard c,(hits H Z U:Ml)*cx c:=by
 have w:=oG (D H Z) R c dp;simp only[hit,Ma,aP] at w;unfold hits nX;rw[<-M5,w,cU (D H Z)];unfold nu cx;ring
lemma H8 (g:0<hits H Z U)(h:¬M8 (aI U) (aA H)):
 2<=(aI U∩aA (H∪Z)).card:=by
 obtain⟨e,k,l⟩:=S5 h;obtain⟨f,i⟩:=P8 g;obtain⟨j,a⟩:=Q2 i;obtain⟨v,w⟩:=P0 a;have t:e≠f:=by grind
 rw[<-kZ t,iu];exact aC (iH (Q3 ⟨k,dG _ l⟩)
   (S6 (Q3 ⟨j,cF _ v⟩)))
lemma A9 (a:bs n b x)(hc:3<=c)(bc:c<=b)(H P S:Mo n)
 (dp:0<d R.card):
 let Z:=P∪S
 e5 c H R+nu R.card c*d c/d R.card*nX H Z R+
   ((pool c H P S).filter (·⊆R)).card<=
 (∑ U∈O5 c H R,kept c H P S U)+∑ U∈R.powersetCard c,rI c Z (H∪Z) U:=by
 intro Z;have h:O5 c H R⊆R.powersetCard c:=aJ ..;have l:(pool c H P S).filter (·⊆R)⊆R.powersetCard c:=by
   intro U i;obtain⟨j,m⟩:=O6 i;exact O9 ⟨m,(poolInfo j).1⟩
 have e (X:Mo n) (g:X⊆R.powersetCard c) (u:Ml):
    (X.card:Ml)*u=∑ U∈R.powersetCard c,if U∈X then u else 0:=by
   rw[<-wD g,M3,aD]
 have f:=e _ l 1;rw[N5] at f;rw[uP,e _ h,xr H Z R c dp,f,wD h,<-aH,<-aH,
     <-aH]
 refine aE λ U j=>?_;have u:=(O8 j);have v:0<=cx c:=(cE _).le;have m:(if U∈(pool c H P S).filter (·⊆R) then (1:Ml) else 0)<=
     if U∈O5 c H R then kept c H P S U else 0:=by
   split
   next y=>
     have t:=(O6 y).1;rw[aZ (show U∈O5 c H R from O7 ⟨j,(poolInfo t).2.1⟩),(topHit t hc).2]
   split;exact tf ..;exact M9
 by_cases z:bad Z (H∪Z) U
 · rw[rI,aZ z]
   have t:(hits H Z U:Ml)<=aV n^2:=by
     refine(P3 (aC aN)).trans ?_;rw[e6 u.2];exact d6 ((P3 bc).trans a.small.2.1)
   have k:1<=aV n^2:=fW (by linarith[a.small.2.2.2])
   have y:(if U∈O5 c H R then cx c else 0)<=cx c:=by split;exact M9;exact v
   linarith only[m,y,aW (show 1+(hits H Z U:Ml)<=4*aV n^2 by linarith) v]
 have t:hits H Z U<=1:=by
   by_contra! o;exact z ⟨aM (show 1<=hits H Z U by omega) (aC
     (eR (Subset.refl _) aO)),aM o (aC
     (eR (Subset.refl _) (show D H Z⊆aA (H∪Z) by
       rw[iu];exact aO.trans gP)))⟩
 have s:U∉(pool c H P S).filter (·⊆R):=λ w=>not_lt_of_ge t
    (topHit (O6 w).1 hc).1
 rw[bA s,rI,bA z];by_cases d:M8 (aI U) (aA H)
 · have y:U∈O5 c H R:=O7 ⟨j,d⟩
   rw[aZ y,aZ y,ow t,aY,cj d,<-fS u.2];exact gN (by ring)
 have r:U∉O5 c H R:=λ w=>d (O6 w).2;have g:hits H Z U=0:=fN λ j=>z
   ⟨aM j (aC (eR (Subset.refl _) aO)),H8 j d⟩
 rw[bA r,bA r,g];simp
def oU (c:Mm)(H P S:Mo n)(R:aG n)(q:Ml):=
 e4 (H∪(P∪S)) ((i5 (O5 c H R) (λ _=> -q)).filter (c5 c H P S))
set_option maxHeartbeats 1000000 in
lemma H9 (a:bs n b x)(hc:3<=c)(bc:c<=b)(qp:0<=q)(dp:0<d R.card)
 (ap:iU b H P) (as':iU b H S) (dp':ev P) (ds:ev S)
 (z:ey c P R+ey c S R<=2*n):
 let Z:=P∪S;let V:=nu R.card c;let G:=q*V*d c/d R.card
 q*e5 c H R+G*nX H Z R+q*(ey c P R+ey c S R)-q^2*V/2<=
 oU c H P S R q+q*(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+
 2*q*(bE n (55/100)+dS P S)+q/2*(G*nX H Z R)+q^2*n:=by
 intro Z V G;let L:=∑ U∈O5 c H R,kept c H P S U;have p:0<=L:=M6 λ _ _=>tf ..;have o:e5 c H R<=V:=by
   rw[uP];have l:=(aC (show O5 c H R⊆R.powersetCard c from aJ ..));rw[aP] at l;exact aW (P3 l) (cE c).le
 have t:oU c H P S R q=(1-exp (-q))*L:=by
   rw[oU,KY];simp only[eO (neg_nonpos.mpr qp),L,M4]
 have e:=A9 a hc bc H P S dp;have m:=uN ap as' dp' ds hc R;have y:=rJ qp;have l:0<=1-exp (-q):=sub_nonneg.mpr (jH.mpr (neg_nonpos.mpr qp));let T:=e5 c H R+V*d c/d R.card*nX H Z R+(ey c P R+ey c S R);let E:=(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+2*(bE n (55/100)+dS P S);have ep:0<=E:=dX (M6 λ _ _=>xq ..)
    (by unfold bE dS;positivity)
 have tp:0<=T:=by unfold T e5 pwr V nu d nX ey num;positivity
 have r:T<=L+E:=by unfold T L E V Z;linarith only[e,m]
 have w:=(bk y.1 r tp l).trans
   (show(1-exp (-q))*(L+E)<= oU c H P S R q+q*E by
     rw[eV,t];exact N1 M9 (aW y.2 ep))
 unfold T E at w;unfold G;simp only[es _ (d R.card)] at w ⊢;linarith only[w,bj o (bH q),bj z (bH q)]
lemma tR (a:P∈dF R K c r)(hc:1<=c)(W:aG n):
 ey c P W<=r c:=by
 rw[<-oS a hc (bT _)];apply P3;apply aC;intro U i;simp only[ac] at i ⊢;exact⟨i.1,i.2.1,bT _⟩
lemma nU (h:e∈aY H univ):aY H e={e}:=by
 obtain⟨m,i⟩:=P0 h;have f:=(O8 m).2;ext p;rw[aY,ag,aI,ah,eg];constructor
 · intro a
   exact aL a.1.1 (by rw[a.1.2,f])
 rintro rfl;exact⟨⟨Subset.refl _,f⟩,i⟩
lemma uQ (H Z:Mo n)(e:aG n)(m:e∈aY H univ):
 (¬c6 H Z (ban e)↔e∈D H Z)∧p H {e}=1/2:=by
 rw[c6,c8,show(ban e).U=e from rfl,nU m,p,c8,nU m];simp[cI,pwr]
lemma yO (c:Mm)(H P S:Mo n)(t:aG n->Ml):
 let Z:=P∪S;let v:=a7 H Z (i5 (aY H univ) t)
 e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v=
 ∑ e∈D H Z,(1-exp (min (t e) 0))/2:=by
 intro Z v;have w (A:Mo n) (s:aG n->Bool):
    e4 A (v.filter λ i=>s i.U)=
     ∑ e∈D H Z,if s e then (1-exp (min (t e) 0))*p A {e} else 0
     :=by
   have j:D H Z⊆aY H univ:=dk (cR _) (Subset.refl _);rw[wD j,show v=a7 H Z (i5 (aY H univ) t) from rfl];unfold a7 i5;rw[jz,via];apply aX rfl;intro e i;have d:=(uQ H Z e i).1;simp only[Bool.and_eq_true,decide_eq_true_eq];simp only[c6,ban] at d ⊢;by_cases z:s e=true <;> simp[d,z]
 have l:=w H (λ _=>true);simp only[lh,if_true] at l;have z:=w (H∪Z) (λ e=>c5 c H P S (ban e));change e4 (H∪Z) (v.filter (c5 c H P S))=_ at z;rw[z,l,<-bC];apply aX rfl;intro e h;have i:=(dk (cR Z) (Subset.refl (aA H))) h;have y:aY H e={e}:=nU i;have g:hits H Z e=1:=by
   rw[hits,<-rj,y,inter_eq_left.mpr (S6 h),gj]
 have f:c5 c H P S (ban e)=true:=decide_eq_true (Or.inl g.le);rw[aZ f,(uQ H Z e i).2,p,n9,y,eE.mpr
    (S6 h)]
 simp[cI,pwr];ring
lemma B1 (H Z:Mo n)(R:aG n):
 nX H Z R=∑ e∈D H Z,if e∈aY H R then (1:Ml) else 0:=by
 have y:(D H Z).filter (·∈aY H R)=D H Z∩aI R:=by
   ext;simp only[aY,D,ag,ac,aR];tauto
 rw[<-bv,y,M3,aD,N5];rfl
lemma J8 {F G:Ml}(l:G<=F)(gp:0<=G)(c:Mm)(H P S:Mo n)(R W:aG n):
 let Z:=P∪S;let t:=λ e=>2*(G-F)*((if e∈aY H R then 1 else 0)+(if e∈aY H W then 1 else 0));let v:=a7 H Z (i5 (aY H univ) t)
 (F-G)*(nX H Z R+nX H Z W)<=
 e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v+(D H Z).card*(4*F^2):=by
 intro Z t v;unfold v;rw[yO,B1,B1,<-aH,M4,<-aD,<-M3,
     <-aH]
 apply aE;intro e _;have a:0<= -t e∧ -t e<=4*F:=by unfold t;split_ifs <;> constructor <;> linarith
 have y:=(rJ a.1).1;rw[neg_neg] at y;rw[eO (show t e<=0 by linarith)]
 have z:=kI a.1 a.2 2;unfold t at *;linarith only[z,y]
def loss (n:Mm)(I:Ml):=1/2000+I*rate n/16
lemma m7 (n:Mm):(n:Ml)=aV n^1000:=by rw[cW];norm_num[bE]
lemma charge (a:bs n b x){y:Ml}(u:0<=y)(v:y*aV n^800<=1)(I:Ml)(ip:0<=I):
 2*y*(bE n (55/100)+I)<=1/10000+I*rate n/16:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have e:bE n (55/100)=T^550:=by unfold T;rw[cW];norm_num
 change y*T^800<=1 at v;have l:2*y*T^550<=1/10000:=by
   linarith only[bj (a8 p (by decide:550<551)) u,
     bj (a8 p (by decide:551<800)) u,v,show 0<=y*T^550 by positivity]
 have h:2*y<=rate n/16:=by
   apply eG _ (jE tp 450);have m:rate n*T^450=1:=(oA a).2.1;linarith only[m,bj (a8 p (by decide:450<800)) u,v,show 0<=y*T^450 by positivity]
 rw[e];linarith only[l,bj h ip]
lemma tS (a:bs n b x){z y:Ml}(h:z*n^2<=y)(u:y<=aV n^1600):
 z<=1/10000:=by
 have p:=a.small.2.2.2;apply eG _ (jE (show(0:Ml)<n by linarith[(bw a).1]) 2)
 refine aM h (u.trans ?_);rw[m7 n,<-lC];linarith only[a8 p (by decide:1600<1601),a8 p (by decide:1601<2000),
   show 0<=aV n^1600 by positivity]
lemma It (a:bs n b x)(hc:3<=b-1)(ap:iU b H P)(as':iU b H S)
 (h:P∈dF R K (b-1) r) (j:S∈dF W K (b-1) r)
 (d:Gd (H∪(P∪S)) (aV n^515)) (m:(r (b-1):Ml)<=n):
 2*(r (b-1):Ml)*n/pwr (b-1)<=(fans (b-1) H P S).card*(1/pwr (b-1))+
 loss n (dS P S):=by
 let T:=aV n;let c:=b-1;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 have cn:(c:Ml)<=T:=(P3 (cJ ..)).trans a.small.2.1;have np:(0:Ml)<n:=by linarith[(bw a).1]
 have pp:0<pwr c:=by unfold pwr;positivity
 have t:(n:Ml)/pwr c*T^800<=1:=by
   rw[du,bW pp,N2];apply gs _ (show 0<2*T^2 by have :0<T:=(by linarith);positivity)
   refine aM ?_ (bw a).2.2.2.2.2.1;have o:(n:Ml)=T^1000:=m7 n;rw[o];linarith only[a8 p (by decide:1802<2000),show 0<=T^1802 by positivity]
 have y:2*n*(c*(1+T^515))*(1/pwr c)<=1/10000:=by
   have e:(c:Ml)*(1+T^515)<=T^517:=by
     apply aM (aW cn (by positivity))
     linarith only[a8 p (by decide:516<517),
       fT (show 1<=T by linarith) (by decide:1<=516),show 0<=T^516 by positivity]
   have k:0<=(n:Ml)/pwr c:=by positivity
   rw[show 2*n*(c*(1+T^515))*(1/pwr c)=2*((n:Ml)/pwr c)*(c*(1+T^515)) by ring]
   linarith only[bj e k,bj (a8 p (by decide:517<518)) k,
     bj (a8 p (by decide:518<800)) k,t,show 0<=(n:Ml)/pwr c*T^517 by positivity]
 have w:=uN ap as' (h7 h).1 (h7 j).1 hc univ;rw[oS h (by omega) (bT _),oS j (by omega) (bT _),
   filter_true_of_mem (λ _ _=>bT _)] at w
 have l:=fanSize d (h7 h).1 (h7 j).1 hc;have z:((pool c H P S).card:Ml)<=2*n:=by
   have u:=(dK (sj c H P S) (sj c H S P)).trans
    (kD (aC (show sj c H P S⊆P.filter (·.card=c)
        from λ _ i=>O7 ⟨(O6 i).1,(O6 i).2.1⟩))
     (aC (show sj c H S P⊆S.filter (·.card=c)
        from λ _ i=>O7 ⟨(O6 i).1,(O6 i).2.1⟩)))
   rw[vx h (by omega),vx j (by omega)] at u
   apply aM (P3 u);rw[dI];linarith only[m]
 have v:=charge a (by positivity) t (dS P S) (O4 _)
 have e:=aW z (show 0<=(c:Ml)*(1+T^515) by positivity)
 have k:=N1 (aW w np.le) (N1 l e);unfold loss;simp only[c,T,es _ (pwr (b-1))] at k v y ⊢;linarith only[v,y,aW k (show 0<=(pwr (b-1))⁻¹ by positivity)]
lemma rL (a:bs n b x)(t:fQ b k (x-1) H M K r):
 0<=dD (b-1) r/d M∧dD (b-1) r/d M*n<=10*aV n:=by
 obtain⟨_,p,_,_,w,_⟩:=xZ a t;exact⟨p,w.trans (bj a.small.2.1 (by norm_num))⟩
lemma rateSpan (a:bs n b x)(t:fQ b k (x-1) H M K r)
 (e:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 let c:=b-1;let F:=dD c r/d M;let G:=q*nu M c*d c/d M
 let h:=2*(q*nu M c*d c-dD c r)/d M
 G=q*bS M c∧h=2*(G-F)∧0<=G∧G<=F∧h<=0∧G*n<=10*aV n∧-h*n<=20*b:=by
 intro c F G h;obtain⟨hp,qp⟩:=oF (by have:=(bw a).2.1;omega:1<=b-1) r
   (by unfold nu;positivity) e M
 change h<=0 at hp
 have g:0<=G:=by unfold G nu d;positivity
 have z:h=2*(G-F):=by unfold h G F;ring
 have l:G<=F:=by linarith only[z,hp]
 refine⟨by unfold G bS;ring,z,g,l,hp,(aW l (O4 _)).trans (rL a t).2,?_⟩
 rw[z];linarith only[(xZ a t).2.2.2.2.1,ak g (O4 n)]
lemma qSmall (a:bs n b x)(hx:996/1000<x)(t:fQ b k (x-1) H M K r)
 (e:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 0<nu M (b-1)∧0<=q∧q*nu M (b-1)<=n∧q*n<=aV n^200:=by
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have tp:0<aV n:=by linarith[a.small.2.2.2]
 have hi:=denseNu a hx (D3 t)
 have vp:0<nu M (b-1):=pos_of_mul_pos_right ((by positivity:(0:Ml)<(n:Ml)^2).trans_le hi) (by positivity)
 refine⟨vp,?_⟩
 rcases e with rfl|rfl
 · have w:=(xZ a t).2.2.2.2.2.1
   refine⟨by positivity,by rw[bI _ vp.ne'];exact w,?_⟩
   rw[du,bW vp];exact(aW w np.le).trans (by rw[<-sq];exact hi)
 simp;positivity
lemma qScale (a:bs n b x)(hx:996/1000<x)(t:fQ b k (x-1) H M K r)
 (e:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 0<=q∧q*nu M (b-1)<=n∧q*aV n^800<=1:=by
 obtain⟨_,l,m,h⟩:=qSmall a hx t e
 have hp:0<aV n:=by linarith[a.small.2.2.2]
 refine⟨l,m,?_⟩
 rw[show (n:Ml)=aV n^800*aV n^200 by rw[←cr];exact m7 n,←aT] at h
 exact le_of_mul_le_mul_right (h.trans_eq (N2 _).symm) (by positivity)
lemma I0 (a:bs n b x){F:Ml}(p:0<=F)(l:F*n<=10*aV n)
 (h:((aA Z).card:Ml)<=2*n*aV n) (H:Mo n):
 ((D H Z).card:Ml)*(4*F^2)<=1/10000:=by
 have z:((D H Z).card:Ml)<=2*n*aV n:=(P3 (aC aO)).trans h;have k:=aW z (show 0<=4*F^2 by positivity)
 have e:=kI (show 0<=F*n by positivity) l 2
 have w:((D H Z).card:Ml)*(4*F^2)*n^2<=800*aV n^3*n:=by
   linarith only[aW k (show 0<=(n:Ml)^2 by positivity),
     aW e (show 0<=8*(n:Ml)*aV n by unfold aV bE;positivity)]
 apply tS a w;rw[m7 n];linarith only[a8 a.small.2.2.2 (by decide:1003<1600),show 0<=aV n^1003 by unfold aV bE;positivity]
lemma B2 (a:bs n b x)(hd:(n:Ml)^2<=10*d n)
 (h:((aA Z).card:Ml)<=2*n*aV n) (g:Gd Z (aV n^2)):
 (∑ U∈(univ:aG n).powersetCard b,rI b Z Z U)<=1/10000:=by
 have w:=wC (R:=univ) a (by rwa[bB]) (by rw[bB];omega)
     h g (by positivity) (by have:=(bw a).2.1;omega) M9
 rw[bB] at w;have tp:0<=aV n:=by linarith[a.small.2.2.2]
 have t:nu n b<=aV n^1510:=by
   rw[a.mean,cW];apply jv (by linarith[(bw a).1]);push_cast;linarith[a.hi]
 apply tS a w;apply aM (aW (aW t (by positivity)) (by positivity))
 rw[<-cr,<-cr];exact fT (by linarith[a.small.2.2.2]) (by decide)
set_option maxHeartbeats 1000000 in
lemma B3 (a:bs n b x)(hc:1<=c)(bc:c<=b)(qp:0<=q)
 (qm:q*nu R.card c<=n) (qs:q*aV n^800<=1)
 (h:((aA Z).card:Ml)<=2*n*aV n) (g:Gd (H∪Z) (aV n^515))
 (hd:(n:Ml)^2<=10*d R.card) (hr:85*n<=100*R.card)
 {G:Ml} (gp:0<=G) (l:G*n<=10*aV n) (I:Ml) (ip:0<=I):
 q*(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+
 2*q*(bE n (55/100)+I)+q/2*(G*nX H Z R)+q^2*n<=loss n I:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 have w:=bj (wC a hd hr h g (by positivity) hc bc) qp
 rw[<-aT] at w;have u:=tS a w (by
   rw[<-aT,<-aT];apply aM (aW (aW qm (by positivity)) (by positivity))
   rw[m7 n,<-cr,<-cr];exact fT (by linarith[a.small.2.2.2]) (by decide))
 have z:nX H Z R<=2*n*T:=(P3 (aC
    (show D H Z∩aI R⊆aA Z from aN.trans aO))).trans h
 have y:G*nX H Z R<=20*T^2:=by linarith only[bj z gp,aW l tp]
 have m:q*n<=T^200:=by
   rw[m7 n,show(1000:Mm)=800+200 by decide,cr,<-aT]
   exact(aW qs (by positivity)).trans_eq (N2 _)
 have e:=charge a qp qs I ip;have j:10*T^2+T^200<=T^201:=by
   linarith only[a8 p (by decide:200<201),fT (show 1<=T by linarith)
     (by decide:2<=200),show 0<=T^2 by positivity]
 unfold loss;change q*T^800<=1 at qs;linarith only[u,e,bj y qp,bj m qp,bj j qp,bj (a8 p (by decide:201<202)) qp,
   bj (a8 p (by decide:202<800)) qp,qs,show 0<=q*T^201 by positivity]
lemma pF (a:bs n b x)(t:fQ b k (x-1) H M K r)
 (h:P∈dF R K (b-1) r) (j:S∈dF W K (b-1) r):
 let Z:=P∪S;let T:=aV n
 ((aA Z).card:Ml)<=2*n*T∧Gd Z (T^2)∧Gd (H∪Z) (T^515)∧(n:Ml)^2<=10*d n:=by
 intro Z T;have p:1000<=T:=a.small.2.2.2;have y:((b-1:Mm):Ml)<=T:=(P3 (cJ ..)).trans a.small.2.1;have w:=(xZ a t).2.2.2.2.2.2;have d:Gd Z (T^2):=by
   intro v;have l:=(wB (x2 h) (x2 j)) v;exact l.trans (by nlinarith)
 obtain⟨l,_,_,_,e⟩:=i6 a t.1.1 (R:=univ) (by rw[bB];omega)
 rw[bB] at e;refine⟨?_,d,?_,e⟩
 · rw[show aA Z=aA P∪aA S from iu ..]
   apply aM (P3 (dK ..));rw[dI,p9 h,p9 j];linarith only[w]
 intro v;apply((wB l.deg d) v).trans;change T^514+T^2<=T^515;linarith only[a8 p (by decide:514<515),fT (show 1<=T by linarith)
   (by decide:2<=514),bH T]
lemma denseInfo {i:gS n} (w:i∈(dA b k x H M K r).C):
 (cC i.1).card=M∧i.2∈dF (cC i.1) K (b-1) r∧iU b H i.2:=
 ⟨(O6 (O6 w).2.1).2.1,(O6 w).2.2⟩
set_option maxHeartbeats 2500000 in
lemma mass_holds (a:bs n b x)(hx:996/1000<x)
 (t:fQ b k (x-1) H M K r) (i u:gS n)
 (mi:i∈(dA b k (x-1) H M K r).C) (mu:u∈(dA b k (x-1) H M K r).C)
 (eq:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 let c:=b-1;let m:=(r c:Ml);let V:=nu M c;let N:=d M;let F:=dD c r/N;let h:=2*(q*V*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let P:=i.2;let S:=u.2;let Z:=P∪S;let v:=a7 H Z (b9 b H Z (λ e=>h*U.w e))
 uD b H Z+2*m*n/pwr c+q*(e5 c H R+e5 c H W)+
   F*(nX H Z R+nX H Z W)+q*(2*m+ey c P W+ey c S R)-q^2*V
   <=e4 (H∪Z) ((U.ts++v).filter (c5 c H P S))-e4 H v+slack P S:=by
 intro c m V N F h U R W P S Z v
 obtain⟨er,j,ap⟩:=denseInfo mi;obtain⟨ew,l,as'⟩:=denseInfo mu;change R.card=M at er;change W.card=M at ew;have hb:4<=b:=by
   exact_mod_cast (show(4:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have hc:3<=c:=by unfold c;omega
 have ce:c+1=b:=by unfold c;omega
 have hl:1<=c:=by omega
 have m':m<=n:=(xZ a t).2.2.2.2.2.1;obtain⟨z,g,d',nn⟩:=pF a t j l;obtain⟨qp,qm,qs⟩:=qScale a hx t eq;obtain⟨fp,fl⟩:=rL a t;have dp:0<N:=(xZ a t).1;let G:=q*V*d c/N
 obtain⟨_,eh,gp,gf,_,gl,_⟩:=rateSpan a t eq;change h=2*(G-F) at eh
 have aux (X:aG n) (e:X.card=M):
   q*e5 c H X+G*nX H Z X+q*(ey c P X+ey c S X)-q^2*V/2<=
   oU c H P S X q+loss n (dS P S):=by
   have km:ey c P X+ey c S X<=2*n:=by
     rw[lE];exact N1 ((tR j hl X).trans m') ((tR l hl X).trans m')
   have y:=H9 a hc (by omega) qp (R:=X) (by rw[e];exact dp) ap as'
     (h7 j).1 (h7 l).1 km
   have v':85*n<=100*X.card:=by rw[e];exact t.2.2.2.1.1
   have y':(n:Ml)^2<=10*d X.card:=(i6 a t.1.1 v').2.2.2.2;have w:=B3 a hl (by omega) qp (R:=X) (by rw[e];exact qm) qs z d' y' v'
      gp gl (dS P S) (O4 _)
   rw[e] at y;dsimp only[G,V,N,P,S,Z] at y w ⊢;linarith only[y,w]
 have o:=aux R er;have u':=aux W ew;rw[oS j hl (Subset.refl _)] at o;rw[oS l hl (Subset.refl _)] at u';have s:=It a hc ap as' j l d' m';have w:=A8 a hc ce H P S;have w':=B2 a nn z g;have y:=J8 gf gp c H P S R W;have y':=I0 a fp fl z H;have ip:0<=dS P S:=O4 _;have f:3*loss n (dS P S)+2*(1/10000)<= slack P S:=by
   unfold slack loss;linarith only[ak ip (oA a).1]
 rw[show v=a7 H Z (i5 (aY H univ) (λ e=>h*U.w e))++
    a7 H Z (j6 (gY b H\exc b H Z)) by simp only[v,a7,b9,dB]]
 rw[eh];simp only[U,pw,c7,N2,dB,oT];dsimp only[oU,c,m,V,N,F,R,W,P,S,Z] at o u' s w w' y y' f ⊢;linarith only[o,u',s,w,w',y,y',f]
def through (R e:aG n)(t:Mm):=(R.powersetCard t).filter λ U=>e⊆U
def nV (A:Mo n)(R e:aG n)(t:Mm):=
 (through R e t).filter λ U=>M8 (aI U) (aA A)
set_option maxHeartbeats 1000000 in
lemma o4 (h:e∈aY A R)(l:3<=t)(r:2*t<=R.card)
 (g:Gd A B) (bp:0<=B) {δ:Ml} (m:2*(t:Ml)^2*B<=R.card*δ):
 bS R.card t<=(nV A R e t).card*cx t+bS R.card t*δ:=by
 let C:=through R e;let E:=C t\nV A R e t
 have y:=wY h l r bp m g (show E⊆n8 R e t from aO) (by
    intro U j;obtain⟨w,y⟩:=P0 j;exact eM.mp λ v=>y (O7 ⟨w,v⟩))
 have z:E.card+(nV A R e t).card=(C t).card:=
   card_sdiff_add_card_eq_card (aJ ..)
 have w:=bZ (Nat.cast (R:=Ml)) z;rw[dI] at w
 have d:((C t).card:Ml)*cx t=bS R.card t:=pW (P0 h).1 (by omega)
 change (E.card:Ml)*cx t<=bS R.card t*δ at y
 linarith only[y,d,aW w.ge (cE t).le]
lemma i7 (A:Mo n)(i:Test n)(e:aG n):0<=edge A i e:=by
 unfold edge;split;exact ak i.lo (pp ..).le;exact M9
lemma pS (A:Mo n)(v:Word n)(e:aG n):0<=load A v e:=by
 apply gW;intro x i;obtain⟨u,_,rfl⟩:=R0 i;exact i7 ..
lemma B4 (j:e∈D H Z)(v:Word n):load (H∪Z) v e=0:=by
 have w:e∈aA (H∪Z):=by rw[iu];exact cF _ (P0 j).1
 induction v with
 | nil=>simp[load,tot]
 | cons i v ih=>
   rw[load,cons,show edge (H∪Z) i e=0 by simp[edge,D,w],ir]
   exact ih
lemma xt (j:e∈D H Z)(hb:3<=b)(a:aG n->Ml):
 let v:=a7 H Z (b9 b H Z a)
 ((nV H univ e b).card:Ml)*cx b<=load H v e:=by
 let Y:=gY b H\exc b H Z;let f:=λ U:aG n=>if ¬c6 H Z (ban U) then edge H (ban U) e else 0;have h:nV H univ e b⊆Y:=by
   intro U i;obtain⟨r,d⟩:=O6 i;have o:=rK (O8 (O6 r).1).2 hb d;exact P1 ⟨(P0 o).1,
     λ h=>(P0 o).2 (O6 h).1⟩
 have y:(∑ U∈nV H univ e b,f U)=((nV H univ e b).card:Ml)*cx b:=by
   rw[<-aD,<-M3];apply aX rfl;intro U i;obtain⟨r,d⟩:=O6 i;obtain⟨l,w⟩:=O6 r;have v:e∈D H {(ban U).U}:=by
     rw[c8];exact P1 ⟨O9 ⟨w,
        (O8 (cR Z (P0 j).1)).2⟩,
        (P0 j).2⟩
   have z:¬c6 H Z (ban U):=cD.mpr ⟨e,j,v⟩;rw[show f U=_ from aZ z,edge,aZ v,ban,p,c8,aY,cj d,
       fS (O8 l).2,N2]
 have u:load H (a7 H Z (j6 Y)) e=∑ U∈Y,f U:=by
   have w (g:aG n->Ml):(Y.toList.map g).sum=∑ i∈Y,g i:=by
     rw[<-dL _ (nodup_toList _),toList_toFinset]
   rw[<-w];unfold load tot a7 j6
   generalize Y.toList=L
   induction L with
   | nil=>simp
   | cons i L ih=>by_cases h:c6 H Z (ban i) <;> simp[h,f] at ih ⊢ <;> exact ih
 intro v;rw[<-y];apply aM (ao h (f:=f)
   (λ U _ _=>by unfold f;split;exact i7 ..;exact M9))
 rw[<-u];have b':v=a7 H Z (i5 (aY H univ) a)++a7 H Z (j6 Y):=by
   simp only[v,b9,a7,dB,Y]
 rw[b',load,load,add];exact ej (pS ..)
def onD (A H Z:Mo n)(u t:Word n):=
 ∑ e∈D H Z,load A t e*(load A u e+load A t e/2)
lemma wE (A H Z:Mo n)(u v:Word n):
 pB A u v=onD A H Z u v+
 ∑ e∈aI univ\D H Z,load A v e*(load A u e+load A v e/2):=by
 unfold pB onD;rw[kV,io (show D H Z⊆aI univ from aO.trans (cR Z))]
set_option maxHeartbeats 1200000 in
lemma I1 (a:bs n b x)
 (t:fQ b k (x-1) H M K r) (h:P∈dF R K (b-1) r)
 (j:S∈dF W K (b-1) r) (f:aG n->Ml) (u w:Word n):
 let Z:=P∪S;let v:=a7 H Z (b9 b H Z f)
 onD (H∪Z) H Z u w-onD H H Z u v<=0-(D H Z).card*bS n b^2/2+1/10000:=by
 intro Z v;let T:=aV n;let δ:=T^540/(n:Ml);have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 obtain⟨l,m,o,_,_⟩:=i6 a t.1.1 (R:=univ) (by rw[bB];omega)
 have hb:3<=b:=by
   exact_mod_cast (show(3:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have th:0<=bS n b:=by unfold bS nu d;positivity
 have dp:0<=δ:=l.dp';have e (z) (i:z∈D H Z):
    bS n b^2/2-δ^3<=load H v z*(load H u z+load H v z/2):=by
   have e':z∈aY H univ:=(dk (cR Z) (Subset.refl _)) i;have y:=o4 e' hb (by rw[bB];omega) l.deg l.dp (δ:=δ)
     (by rw[bB];exact o)
   rw[bB] at y;have g:bS n b-load H v z<=bS n b*δ:=by linarith only[y,xt i hb f]
   have b':=aW (kI th m 2) dp;linarith only[aW g th,b',bH (bS n b-load H v z),
      ak (pS H v z) (pS H u z)]
 have q:onD (H∪Z) H Z u w=0:=gF λ z i=>by rw[B4 i,eL]
 have k:(D H Z).card*δ^3<=(1:Ml)/10000:=by
   have z:((D H Z).card:Ml)<=2*n*T:=(P3 (aC aO)).trans
     (pF a t h j).1
   apply aM (aW z (by positivity))
   unfold δ;rw[mA,<-hJ,bW (by positivity)]
   rw[show(n:Ml)=T^1000 from m7 n];linarith only[a8 p (by decide:2621<2622),a8 p (by decide:2622<3000),
     show 0<=T^2621 by positivity]
 have y:=aE e;rw[M3,aD] at y;rw[q,onD];linarith only[k,y]
def l7 (H:Mo n)(R e:aG n)(b:Mm):=
 ((nV H R e b).card:Ml)*cx b
def oB (b:Mm)(H:Mo n)(R:aG n)(q:Ml):=
 ∑ e∈aY H R,q*l7 H R e (b-1)*l7 H univ e b
lemma K0 (a:bs n b x)(y:x-1<=46/100):bS n b*n<=aV n^465:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have h:nu n b<=T^1460:=by
   unfold T;rw[a.mean,cW];apply jv (by linarith[(bw a).1]);push_cast;linarith
 have l:(n:Ml)^2<=10*d n:=by rw[d,cG];nlinarith[(bw a).1]
 have dp:0<d n:=by nlinarith[(bw a).1]
 have g:=bk h (d6 a.small.2.1) (O4 _) (by positivity)
 rw[bS,du,bW dp];have z:(n:Ml)=T^1000:=m7 n;have e:=bj l (show 0<=T^465 by positivity)
 have r:=aW g (O4 n);rw[z] at e r ⊢;change nu n b*d b*T^1000<=T^465*d n;change nu n b*d b*T^1000<=T^1460*T^2*T^1000 at r;linarith only[r,e,a8 p (by decide:2462<2465),show 0<=T^2462 by positivity]
lemma rM (a:bs n b x)(h:e∈aY H R)
 (hr:85*n<=100*R.card) (hc:3<=c) (bc:c<=b) (g:Gd H (aV n^514)):
 bS R.card c*(1-aV n^520/n)<=l7 H R e c:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have y:85*(n:Ml)<=100*R.card:=by exact_mod_cast hr
 have z:2*(c:Ml)^2*T^514<=R.card*(T^520/n):=by
   have m:(c:Ml)<=T:=(P3 bc).trans a.small.2.1;apply aM (b:=2*T^2*T^514) (by gcongr)
   have u:(n:Ml)*(T^520/n)=T^520:=gZ _ np.ne';linarith only[aW y (show 0<=T^520/n by positivity),u,a8 p (by decide:516<520),
     show 0<=T^516 by positivity]
 have w:=o4 h hc (by omega) g (by positivity) z
 dsimp only[l7,T] at w ⊢;linarith only[w]
set_option maxHeartbeats 1400000 in
lemma yP (a:bs n b x)
 (t:fQ b k (x-1) H M K r) (e:R.card=M):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Ml)/nu M c else 0;let G:=q*nu M c*d c/d M
 G*bS n b*d M<=oB b H R q+1/10000:=by
 intro c q G;by_cases y:x-1<=46/100
 swap
 · simp[G,q,y,oB]
 let T:=aV n;let δ:=T^520/(n:Ml);have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have hr:85*n<=100*R.card:=by rw[e];exact t.2.2.2.1.1
 obtain⟨l,_,_,m,_⟩:=i6 a t.1.1 hr;have hc:3<=c:=by
   have k:4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
   unfold c;omega
 have bc:c<=b:=cJ ..;have qp:0<=q:=by unfold q;rw[aZ y];unfold nu;positivity
 have gp:0<=G:=by unfold G nu d;positivity
 have th:0<=bS n b:=by unfold bS nu d;positivity
 have dp:0<=δ:=by unfold δ;positivity
 have s:0<=1-δ:=sub_nonneg.mpr ((bW np).mpr (by
   rw[N2,m7 n];exact fT (by linarith) (by decide)))
 let X:=G*bS n b;have xp:0<=X:=ak gp th;have u:X*(1-δ)^2*(aY H R).card<=oB b H R q:=by
   rw[cY,<-aD,<-M3];apply aE;intro z i;have w:=(rM a i hr hc bc l.deg);have v:=rM (R:=univ) (H:=H) (e:=z) a
     ((dk (bD (bT R)) (Subset.refl _)) i)
     (by rw[bB];omega) (show 3<=b by omega) M9 l.deg
   rw[bB] at v;rw[e] at w;have k:=bk (bj w qp) v (ak th s)
      (show 0<=q*l7 H R z c by unfold l7 cx;positivity)
   refine aM (gN ?_) k;unfold X G δ T bS;ring
 have z:((aY H R).card:Ml)+hit H R=d M:=by
   unfold aY hit;rw[<-dI,bO,e6 e];rfl
 have k:(d M)<=(n:Ml)^2:=d6 (P3 t.2.2.2.1.2.1);have o:δ*(aY H R).card<=T^1520:=by
   have g:((aY H R).card:Ml)<=(n:Ml)^2:=by linarith only[k,z,oY H R]
   refine(bj g dp).trans (gN ?_);unfold δ;rw[sq,<-aT,bI _ np.ne',show(n:Ml)=T^1000 from m7 n,<-cr]
 have bnd:G*n<=10*T:=(rateSpan (q:=q) a t (.inl (aZ y))).2.2.2.2.2.1
 have g:3*T^1520*X<=1/10000:=by
   apply eG _ (jE np 2);have w:=bk bnd (K0 a y) (ak th np.le) (by positivity)
   change G*n*(bS n b*n)<=10*T*T^465 at w;unfold X;have k':(n:Ml)^2=T^2000:=by rw[show(n:Ml)=T^1000 from m7 n,<-lC]
   linarith only[k',bj w (show 0<=3*T^1520 by positivity),
     a8 p (by decide:1986<1987),a8 p (by decide:1987<2000),
     show 0<=T^1986 by positivity]
 change X*d M<=_;have m':hit H R<=T^1520:=m.trans (fT (by linarith) (by decide))
 linarith only[u,bj z.le xp,bj z.ge xp,bj m' xp,bj o xp,g,
   ak (ak xp (bH δ)) (O4 (aY H R).card)]
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Real Finset Filter Classical
noncomputable section
variable {n b c k M K t:Mm}{H P S Z A:Mo n}{R W U V e:aG n}{r:fB}{x q B:Ml}
lemma B5 (A:Mo n)(u v:Word n)(e:aG n):
 load A (u++v) e=load A u e+load A v e:=add ..
lemma o5 (Y:Mo n)(f:aG n->Test n)(s:Test n->Bool)(g:Test n->Ml):
 tot ((Y.toList.map f).filter s) g=∑ U∈Y,if s (f U) then g (f U) else 0:=by
 unfold tot;have w (g:aG n->Ml):(Y.toList.map g).sum=∑ i∈Y,g i:=by
   rw[<-dL _ (nodup_toList _),toList_toFinset]
 rw[<-w]
 generalize Y.toList=l
 induction l with
 | nil=>simp
 | cons i l ih=>cases h:s (f i) <;> simp[h,ih]
lemma K1 (b:Mm)(H Z:Mo n)(e:aG n):
 load H (a7 H Z (j6 (gY b H\exc b H Z))) e=
 ∑ U∈touched b H Z,edge H (ban U) e:=by
 rw[load,a7,j6,o5,<-tg,bv];simp only[decide_eq_true_eq,hot,ban]
lemma K2 (b c:Mm)(H P S:Mo n)(e:aG n):
 let Z:=P∪S
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter (c5 c H P S)) e=
 ∑ U∈touched b H Z,if e∈D (H∪Z) {U} then kept c H P S U else 0:=by
 intro Z;rw[load,a7,j6,jz,o5,<-tg,bv];refine aX rfl λ U _=>?_;simp only[Bool.and_eq_true,decide_eq_true_eq,hot,edge,kept,ban,N2];split_ifs <;> first | rfl | tauto | simp_all[Z]
def i8 (b:Mm)(H Z:Mo n)(e:aG n):=∑ U∈touched b H Z,edge H (ban U) e
lemma I2 (he:e∈aY (H∪Z) univ)(b:Mm)(f:aG n->Ml)(s:Test n->Bool):
 let v:=a7 H Z (b9 b H Z f)
 load H v e=i8 b H Z e∧
 load (H∪Z) (v.filter s) e=
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter s) e:=by
 intro v;let y:=a7 H Z (i5 (aY H univ) f);have ne:e∉D H Z:=λ i=>(P0 he).2 (by
   rw[iu];exact cF _ (P0 i).1)
 have l (i) (hi:i∈y):e∉aY H i.U:=by
   obtain⟨g,h⟩:=Q4 hi;have o:¬c6 H Z i:=of_decide_eq_true h;obtain⟨U,j,rfl⟩:=R0 g;have w:=mem_toList.mp j;change e∉aY H U;rw[nU w,eg];exact λ r=>ne (r.symm ▸ ((uQ H Z U w).1.mp o))
 have t:load H y e=0:=by
   apply li;intro a i;obtain⟨u,h,rfl⟩:=R0 i;simp[edge,c8,l u h]
 have z:load (H∪Z) (y.filter s) e=0:=by
   apply li;intro a i;obtain⟨u,h,rfl⟩:=R0 i;simp[edge,n9,l u (Q4 h).1]
 rw[show v=y++a7 H Z (j6 (gY b H\exc b H Z)) by
   simp only[v,y,b9,a7,dB]]
 rw[dB,B5,B5,t,z,ir,ir,K1];exact⟨rfl,rfl⟩
lemma vy (he:e∈aY (H∪Z) univ):e∈aY H univ∧e∈aY Z univ:=by
 simp only[aY,ag,iu,bF] at he ⊢;tauto
lemma wF (dp:ev P)(ds:ev S)(he:e∈aY (H∪(P∪S)) univ)(c:Mm):
 ((fans c H P S).filter λ U=>e⊆U).card<=4:=by
 let F (Y:Mo n) (v:Fin n):=(Y.filter (λ U=>e.erase v⊆U)).image (insert v);have a:e.card=2:=(O8 (P0 he).1).2;have small (Y:Mo n) (d:ev Y) (v:Fin n) (hv:v∈e):(F Y v).card<=1:=by
   obtain⟨w,i⟩:=P8 (show 0<(e.erase v).card by rw[eB hv,a];decide)
   apply iX.trans;apply iQ.mpr;intro U j V l;by_contra ne;exact Q6 (d (O6 j).1 (O6 l).1 ne)
      ((O6 j).2 i) ((O6 l).2 i)
 have s:((fans c H P S).filter λ U=>e⊆U)⊆e.biUnion (λ v=>F P v∪F S v):=by
   intro U j;obtain⟨h,l⟩:=O6 j;obtain⟨V,i,m⟩:=Q8 h;obtain⟨v,_,rfl⟩:=Q0 m;have t:v∈e:=by
     by_contra nv;have k:e⊆V:=λ x y=>(T6 (l y)).resolve_left (by grind)
     exact(P0 (vy he).2).2 ((poolInfo i).2.2.1
       (O9 ⟨k,a⟩))
   have u:e.erase v⊆V:=λ x y=>(T6 (l (T0 y).2)).resolve_left (T0 y).1;refine Q9 ⟨v,t,S2 ?_⟩;rcases S1 i with i|i
   · exact .inl (Q1 ⟨V,O7 ⟨(O6 i).1,u⟩,rfl⟩)
   exact .inr (Q1 ⟨V,O7 ⟨(O6 i).1,u⟩,rfl⟩)
 refine(aC s).trans (ek.trans ?_);refine aM (b:=∑ _∈e,2) (aE λ v i=>(dK ..).trans
   (kD (small P dp v i) (small S ds v i))) ?_
 simp[a]
lemma uS (i:py c H P S V):
 (V.card=c∧V∈pool c H P S)∨(V.card=c+1∧V∈fans c H P S):=by
 obtain⟨U,m,h,d,g⟩:=i;have y:U∈pool c H P S:=dG _ (O7 ⟨m,h,d⟩);rcases g with rfl|⟨v,j,rfl,l⟩
 · exact .inl ⟨h,y⟩
 exact .inr ⟨by rw[dR j,h],Q9 ⟨_,y,Q1
   ⟨v,O7 ⟨hR _,j,by rwa[iu]⟩,rfl⟩⟩⟩
lemma rN (h:c5 c H P S (ban V)=true):
 hits H (P∪S) V<=1∨(V.card=c∧V∈pool c H P S)∨(V.card=c+1∧V∈fans c H P S):=by
 rcases of_decide_eq_true h with h|h|h
 · exact .inl h
 · exact .inr (uS h)
 have w:=uS h;rw[show pool c H S P=pool c H P S by unfold pool;rw[union_comm],
   show fans c H S P=fans c H P S by unfold fans pool;rw[union_comm (sj ..),union_comm S P]] at w
 exact .inr w
lemma B6 (dp:ev P)(ds:ev S)(he:e∈aY (H∪(P∪S)) univ)
 (hc:3<=c) (bc:c+1=b):
 let Z:=P∪S
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter (c5 c H P S)) e<=
  2*i8 b H Z e+4*(1/pwr c):=by
 intro Z;let Y:=(fans c H P S).filter λ U=>e⊆U;let f:=λ U:aG n=>if U∈Y then 1/pwr c else 0;have w:(∑ U∈touched b H Z,f U)<=4*(1/pwr c):=by
   unfold f;rw[<-bv,M3,aD];apply aW _ (by unfold pwr;positivity)
   exact_mod_cast (aC (show((touched b H Z).filter λ U=>U∈Y)⊆Y from
      λ U i=>(O6 i).2)).trans (wF dp ds he c)
 rw[K2,i8,M4];refine aM ?_ (N1 M9 w);rw[<-aH];apply aE;intro U i;have fp:0<=f U:=by unfold f pwr;split <;> positivity
 split
 next j=>
   have l:e∈aY H U:=aO (n9 H Z U ▸ j : e∈aY H U\D H Z);have a:U.card=b:=(O8 (ob (O6 i).1).1).2;by_cases k:c5 c H P S (ban U)=true
   · rcases rN k with g|g|g
     · rw[ow g,edge,c8,aZ (show e∈aY H (ban U).U from l)]
       simp only[ban,p,c8,N2];have y:(hits H Z U:Ml)<=1:=by exact_mod_cast g
       change (1+(hits H Z U:Ml))*_<=_;linarith only[fp,aW y (show 0<=cI (aY H U) by unfold cI pwr;positivity)]
     · omega
     have m:U∈Y:=O7 ⟨g.2,(O8 (P0 l).1).1⟩;rw[(pR g.2 hc bc).2.2,show f U=1/pwr c from aZ m];exact ej (ak (by norm_num) (i7 ..))
   rw[kept,bA k];exact dX (ak (by norm_num) (i7 ..)) fp
 all_goals exact dX (ak (by norm_num) (i7 ..)) fp
lemma JG (j:M8 (aI U) (aA Z))(H:Mo n):hits H Z U=0:=by
 rw[hits,R5 (j.mono_right (show D H Z⊆aA Z from aO)),dY]
lemma uT {δ:Ml}{f:aG n->Ml}(h:e∈aY A R)(l:3<=t)(r:2*t<=R.card)
 (g:Gd A B) (bp:0<=B) (m:2*(t:Ml)^2*B<=R.card*δ) (a:Ml) (ap:0<=a)
 (z:∀ U∈through R e t,f U<=2*a*cx t)
 (w:∀ U∈nV A R e t,f U<=a*cx t):
 (∑ U∈through R e t,f U)<=a*bS R.card t*(1+δ):=by
 let Y:=through R e t;have d:=o4 h l r g bp m;have y:=(show ((through R e t).card:Ml)*cx t=bS R.card t from pW (P0 h).1 (by omega))
 have v:(∑ U∈Y,f U)<=∑ U∈Y,(2*a*cx t-(if U∈nV A R e t then a*cx t else 0)):=by
   apply aE;intro U i
   split
   next j=>linarith only[w U j]
   rw[N6];exact z U i
 refine v.trans ?_;rw[bC,M3,aD,<-wD (show nV A R e t⊆Y from aJ ..) (λ _=>a*cx t),M3,aD];unfold Y;linarith only[bj d ap,bj y.le ap,bj y.ge ap]
lemma rq {Y:Mo n}{f:aG n->Ml}(h:Y⊆R.powersetCard t)(_he:e.card=2)
 (hf:∀ U∈Y,f U≠0->e∈aI U):
 (∑ U∈Y,f U)=∑ U∈through R e t,if U∈Y then f U else 0:=by
 rw[wD h];unfold through;rw[bv];refine aX rfl λ U _=>?_;split_ifs with i j <;> try rfl
 exact by_contra λ z=>j (O8 (hf U i z)).1
lemma x4 (A:Mo n)(U e:aG n)(h:e∉aI U):edge A (ban U) e=0:=by
 simp[edge,c8,aY,ban,h]
lemma wG (he:e∈aY Z univ)(hb:3<=b)(r:2*b<=n)(g:Gd Z B)
 (bp:0<=B) {δ:Ml} (m:2*(b:Ml)^2*B<=(n:Ml)*δ) (H:Mo n):
 i8 b H Z e<=2*bS n b*δ:=by
 let Y:=(touched b H Z).filter λ U=>e∈aY H U
 have y:=wY (Y:=Y) (y:=δ) he hb (by rw[bB];omega) bp (by rwa[bB]) g
   (λ U j=>O7 ⟨(ob (O6 (O6 j).1).1).1,(O8 (P0 (O6 j).2).1).1⟩) (by
     intro U j;apply eM.mp;intro v;have p:=(O6 (O6 j).1).2;rw[JG v] at p;omega)
 rw[bB] at y;change (Y.card:Ml)*cx b<=bS n b*δ at y
 simp only[i8,edge,ban,p,c8,N2,<-bv]
 refine aM (b:=∑ _∈Y,2*cx b) (aE λ U j=>(ob (O6 (O6 j).1).1).2) ?_
 rw[M3,aD];linarith only[y]
lemma vV {k:Mm}{e R:aG n}{H:Mo n}{x y Q:Ml}(he:e∈aY H R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Ml)^2*x<=(R.card:Ml)*y) (g:Gd H x)
 (f:aG n->Ml) (a:0<=Q)
 (d:∀ U∈n8 R e k,0<=f U∧f U<=2*Q*cx k∧
   (M8 (aI U) (aA H)->f U=Q*cx k)):
 |(∑ U∈n8 R e k,f U)-Q*ray R.card k|≤Q*(ray R.card k*y):=by
 have u:=uT (f:=f) he hk hr g l w Q a (λ U i=>(d U i).2.1)
   (λ U i=>((d U (O6 i).1).2.2 (O6 i).2).le)
 have v:=o4 he hk hr g l w
 have t:=ao (show nV H R e k⊆n8 R e k from aJ ..) (f:=f) (λ U i _=>(d U i).1)
 rw[aX (s₁:=nV H R e k) (f:=f) (g:=λ _=>Q*cx k) rfl (λ U i=>(d U (O6 i).1).2.2 (O6 i).2),M3,aD] at t
 change |_-Q*bS R.card k|<=Q*(bS R.card k*y)
 change (∑ U∈n8 R e k,f U)<=_ at u
 exact abs_le.mpr ⟨by linarith only[t,bj v a],by linarith only[u]⟩
lemma coneEstimate {Y:Mo n}{δ:Ml}(he:e∈aY A univ)(hb:3<=b)(r:2*b<=n)
 (g:Gd A B)(bp:0<=B)(m:2*(b:Ml)^2*B<=(n:Ml)*δ)
 (s:Y⊆eF b H)(j:aA H⊆aA A)
 (k:∀U:aG n,U.card=b->M8 (aI U) (aA A)->U∈Y):
 |(∑ U∈Y,edge H (ban U) e)-bS n b|<=bS n b*δ:=by
 rw[rq (λ U i=>(ob (s i)).1) (O8 (P0 he).1).2
   (λ U _ l=>by_contra λ w=>l (x4 _ _ _ w))]
 let f:=λ U=>if U∈Y then edge H (ban U) e else 0
 have v:=vV (y:=δ) (Q:=1) he hb (by rw[bB];exact r) bp (by rw[bB];exact m) g f N9 (by
   intro U i
   have h:=(O8 (O6 i).1).2
   have a:e∈aY H U:=P1 ⟨O9 ⟨(O6 i).2,(O8 (P0 he).1).2⟩,λ u=>(P0 he).2 (j u)⟩
   have z:edge H (ban U) e=cI (aY H U):=by simp only[edge,ban,N2,c8,p,a,if_true]
   unfold f;rw[z,N2,N5]
   refine⟨by split;unfold cI pwr;positivity;exact M9,?_,?_⟩
   · split
     next y=>exact(ob (s y)).2
     have:=cE b;positivity
   intro y;rw[aZ (k U h y),aY,cj (y.mono_right j),fS h])
 rw[bB,N2,N2] at v;exact v
lemma B7 (he:e∈aY H univ)(hb:3<=b)(r:2*b<=n)(g:Gd H B)
 (bp:0<=B) {δ:Ml} (m:2*(b:Ml)^2*B<=(n:Ml)*δ):
 (∑ U∈eF b H,edge H (ban U) e)<=bS n b*(1+δ):=by
 have v:=coneEstimate he hb r g bp m (Subset.refl (eF b H)) (Subset.refl _)
   (λ _ l=>rK l hb)
 linarith only[(abs_le.mp v).2]
def n5 (R e:aG n):Ml:=if e∈aI R then 1 else 0
lemma B8 (he:e∈aY (H∪(P∪S)) univ)(hc:3<=c)(r:2*c<=R.card)
 (g:Gd (P∪S) B) (bp:0<=B) {δ:Ml} (m:2*(c:Ml)^2*B<=R.card*δ) (qp:0<=q):
 let Z:=P∪S
 load (H∪Z) ((i5 (O5 c H R) (λ _=>-q)).filter (c5 c H P S)) e<=
 q*bS R.card c*(1+δ)*n5 R e:=by
 intro Z;let A:=H∪Z;let f:=λ U:aG n=>if e∈D A {U} then (1-exp (-q))*kept c H P S U else 0;have u:load A ((i5 (O5 c H R) (λ _=>-q)).filter (c5 c H P S)) e=
     ∑ U∈O5 c H R,f U:=by
   rw[load,i5,o5];refine aX rfl λ U _=>?_;change (if c5 c H P S (ban U) then
    (if e∈D A {U} then (1-exp (min (-q) 0))*p A {U} else 0) else 0)=_
   rw[eO (by linarith)]
   unfold f kept;split_ifs <;> simp[A,Z]
 rw[u,n5];have z (U) (h:f U≠0):e∈aI U:=by
   have i:e∈D A {U}:=by by_contra w;exact h (bA w)
   rw[c8] at i;exact aO i
 split
 next i=>
   rw[N5,rq (show O5 c H R⊆R.powersetCard c from aJ ..)
     (O8 i).2 (λ U _=>z U)]
   have l:e∈aY Z R:=P1 ⟨i,(P0 (vy he).2).2⟩;have a (U:aG n) (j:U∈O5 c H R) (v:f U≠0):
      hits H Z U<=1∧f U<=q*((1+(hits H Z U:Ml))*cx c):=by
     have d:=(O6 j).2;have t:=(O8 (O6 j).1).2;have y:e∈D A {U}:=by by_contra w;exact v (bA w)
     rw[show f U=_ from aZ y] at v ⊢;have s:c5 c H P S (ban U)=true:=by
       by_contra w;simp[kept,w] at v
     have l:hits H Z U<=1:=by
       rcases rN s with l|l|l
       · exact l
       · exact False.elim ((P0 (vy he).2).2 ((poolInfo l.2).2.2.1 (z U (by
            unfold f;rw[aZ y];exact v))))
       omega
     refine⟨l,(aW (rJ qp).2 (tf ..)).trans_eq ?_⟩;rw[ow l,aY,cj d,fS t]
   apply uT l hc r g bp m q qp
   · intro U j
     have:=cE c
     split
     next w=>
       by_cases v:f U=0
       · rw[v];positivity
       obtain⟨k,m⟩:=a U w v;have l:(hits H Z U:Ml)<=1:=by exact_mod_cast k
       linarith only[m,aW l (show 0<=q*cx c by positivity)]
     positivity
   intro U j;have:=cE c
   split
   next w=>
     by_cases v:f U=0
     · rw[v];positivity
     have y:=(a U w v).2;simpa[JG (O6 j).2] using y
   positivity
 next i=>
   rw[ei];exact gN (gF λ U j=>by_contra λ v=>i (bD
      (O8 (O6 j).1).1 (z U v)))
lemma B9 (A:Mo n)(v:Word n)(s:Test n->Bool)(e:aG n):
 load A (v.filter s) e<=load A v e:=by
 induction v with
 | nil=>exact M9
 | cons i v ih=>
   cases h:s i
   · simpa only[load,mO,h,Bool.false_eq_true,if_false,cons] using
       ih.trans (ej (i7 A i e))
   simpa only[load,mO,h,if_true,cons] using add_le_add_right ih (edge A i e)
lemma Cv (A Z:Mo n)(v:Word n)(e:aG n):
 load (A∪Z) (f5 A Z v) e=load A (f5 A Z v) e:=by
 unfold load tot;apply bZ List.sum;apply lV;intro i hi;have h:=ou A Z v i hi;rw[c6,c8,disjoint_comm] at h;simp only[edge,p,n9,cj h,c8 A]
lemma CM (he:e∈aY H univ)(f:aG n->Ml)(l:f e<=0):
 load H (i5 (aY H univ) f) e<= -f e/2:=by
 have t (A:Mo n) (a:aG n->Test n):
    load H (A.toList.map a) e=∑ U∈A,edge H (a U) e:=by
   simpa only[lh,if_true,load] using
    o5 A a (λ _=>true) (λ i=>edge H i e)
 rw[i5,t,iO e he]
 · simp only[edge,c8,nU he,eg,if_true,(uQ H H e he).2,eO l]
   linarith only[fg (f e)]
 intro U i ne;simp[edge,c8,nU i,Ne.symm ne]
def od (b:Mm)(H:Mo n)(e:aG n):=
 ∑ U∈iA b H,edge H (ban U) e
lemma J9 (b:Mm)(H:Mo n)(e:aG n):0<=od b H e:=
 M6 λ _ _=>i7 ..
lemma C2 (he:e∈aY H univ)(hb:3<=b)(r:2*b<=n)(g:Gd H B)
 (bp:0<=B) {δ:Ml} (m:2*(b:Ml)^2*B<=(n:Ml)*δ) (Z:Mo n) (f:aG n->Ml) (l:f e<=0):
 load H (f5 H Z (b9 b H Z f)) e<=bS n b*(1+δ)+(-f e/2)+od b H e:=by
 refine(B9 ..).trans ?_;rw[b9,B5];have w:load H (j6 (gY b H\exc b H Z)) e<=
    (∑ U∈eF b H,edge H (ban U) e)+od b H e:=by
   have i:iA b H⊆gY b H:=aJ ..;rw[od,eF,io i,j6,load,tot,kx,
       <-dL _ (nodup_toList _),toList_toFinset]
   exact ao aO λ _ _ _=>i7 ..
 linarith only[w,B7 he hb r g bp m,CM he f l]
lemma Ka (a:bs n b x)(h:LocalB b (x-1) H)(Y:Mo n):
 (∑ e∈Y,od b H e)<=aV n^562:=by
 unfold od;rw[fE];have z:bE n (56/100)=aV n^560:=by rw[cW];norm_num
 have v:=bj h.2 (bH (aV n));rw[z,<-cr,M4] at v;refine aM (aE ?_) v;intro U i;have j:=(O8 (P0 (O6 i).1).1).2;simp only[edge,ban,p,c8,N2,<-bv,M3,aD];apply aW _ (by unfold cI pwr;positivity)
 have l:(Y.filter (·∈aY H U))⊆aI U:=λ _ w=>aO (O6 w).2;refine(P3 (aC l)).trans ?_;rw[e6 j];exact d6 a.small.2.1
lemma C3 (H Z:Mo n)(hb:3<=b)(Y:Mo n)(s:M8 Y (D H Z)):
 (∑ e∈Y,i8 b H Z e)<=(d b-1)*uD b H Z:=by
 unfold i8;rw[fE,A7,M4];apply aE;intro U i;obtain⟨m,h⟩:=O6 i;obtain⟨e,j⟩:=P8 h;obtain⟨k,l⟩:=Q2 j;have t:=(O8 (ob m).1).2;have z:(Y.filter (·∈aY H U))⊆(aI U).erase e:=by
   intro p hp;obtain⟨u,v⟩:=O6 hp;exact T5 ⟨λ a=>Q6 s u (a.symm ▸ l),aO v⟩
 have w:=aC z;rw[eB k,e6 t] at w;have db:1<=b.choose 2:=fF (by omega)
 have y:((Y.filter (·∈aY H U)).card:Ml)<=d b-1:=by
   have o:=(aB (α:=Ml)).mpr w
   rwa[gX db,kj] at o
 simp only[edge,p,c8,ban,N2,<-bv,M3,aD];rw[<-aT];apply aW _ (by unfold cI pwr;positivity)
 exact y.trans (gy ((O4 _).trans y) (by exact_mod_cast h))
lemma C4 (R W e:aG n):
 0<=n5 R e+n5 W e∧n5 R e+n5 W e<=2:=by
 unfold n5;split_ifs <;> norm_num
lemma yQ (r:R.card=M)(w:W.card=M)(Y:Mo n)(_s:Y⊆aI univ):
 (∑ e∈Y,(n5 R e+n5 W e))<=2*d M∧
 (∑ e∈Y,(n5 R e+n5 W e)^2)<=2*(d M+d (R∩W).card):=by
 have a (U:aG n):(∑ e∈Y,n5 U e)<=d U.card:=by
   unfold n5;rw[<-bv,M3,aD,N5];exact P3 ((aC (show Y.filter (·∈aI U)⊆aI U from
     λ _ i=>(O6 i).2)).trans_eq (e6 rfl))
 have z (e:aG n):(n5 R e+n5 W e)^2=
    n5 R e+n5 W e+2*n5 (R∩W) e:=by
   have t:e∈aI (R∩W)↔e∈aI R∧e∈aI W:=by
     simp only[aI,ah,gK];tauto
   simp only[n5,t];split_ifs <;> first | norm_num1;done | tauto
 have i:=a R;have j:=a W;rw[r] at i;rw[w] at j;simp only[z,aH,<-M4];constructor <;> linarith only[i,j,a (R∩W)]
lemma sQ (H Z A:Mo n)(u v:Word n)(s:aA H⊆aA A):
 pB A u v=onD A H Z u v+
 ∑ e∈aY (H∪Z) univ,load A v e*(load A u e+load A v e/2):=by
 rw[wE];congr 1
 symm
 apply dT
 · intro e i
   simp only[aY,iu,D,ag,bF] at i ⊢;tauto
 intro e i j;have h:e∈aA H:=by
   simp only[aY,iu,D,ag,bF] at i j;tauto
 have l:load A v e=0:=by
   apply li;intro x m;obtain⟨a,_,rfl⟩:=R0 m;simp[edge,D,s h]
 rw[l,eL]
set_option maxHeartbeats 1600000 in
lemma C5 {T N X Y U G J E θ a s:Ml}
 (p:1000<=T) (np:0<N) (nn:N=T^1000)
 (xp:0<=X) (yp:0<=Y) (up:0<=U) (gp:0<=G) (jp:0<=J) (ep:0<=E) (tp:0<=θ)
 (ap:0<=a) (ab:a<=2)
 (gb:G*N<=10*T) (jb:J*N<=10*T) (tb:θ*N<=T^540) (cut:G=0∨θ*N<=T^465)
 (xb:X<=2*θ*(T^8/N)) (sb:s*N^2<=8*T^2) (sp:0<= s)
 (yb:Y<=2*X+s+G*(1+T^8/N)*a) (ub:U<=θ*(1+T^520/N)+J*a+E):
 Y*(U+Y/2)-X*(U+X/2)<=
 θ*X+G*θ*a+(G^2/2+G*J)*a^2+T^990/N^3+T^2/N*E:=by
 let z:=s+G*a*(T^8/N);let v:=2*X+z;let w:=v+G*a;let C:=θ*(T^520/N);have l:1<=T:=by linarith
 have zp:0<=z:=by unfold z;positivity
 have vp:0<=v:=by unfold v;positivity
 have wp:0<=w:=by unfold w;positivity
 have cp:0<=C:=by unfold C;positivity
 have ga:G*a*N<=20*T:=by linarith only[bj ab (ak gp np.le),gb]
 have ja:J*a*N<=20*T:=by linarith only[bj ab (ak jp np.le),jb]
 have z1:z*N^2<=T^10:=by
   have y:=aW ga (show 0<=T^8 by positivity)
   unfold z;rw[jq,aT (G*a),sq N,<-aT (T^8/N),bI _ np.ne'];linarith only[sb,y,a8 p (by decide:9<10),fT l (by decide:2<=9),show 0<=T^9 by positivity]
 have v1:v*N^2<=T^550:=by
   have y:=aW xb (bH N);rw[aT (2*θ),sq N,<-aT (T^8/N),bI _ np.ne'] at y;unfold v;linarith only[y,z1,aW tb (show 0<=T^8 by positivity),
     a8 p (by decide:548<550),fT l (by decide:10<=548),show 0<=T^548 by positivity]
 have w1:w<=T^2/N:=by
   rw[dC np];apply eG _ np;unfold w;have j:=aW ga np.le;rw[nn] at v1 j ⊢;linarith only[v1,j,a8 p (by decide:1001<1002),fT l (by decide:550<=1001),show 0<=T^1001 by positivity]
 have w2:w*N<=T^2:=(dC np).mp w1;have c1:C*N<=T^60:=by
   unfold C;rw[aT,bI _ np.ne'];apply eG _ np;have j:=aW tb (show 0<=T^520 by positivity)
   rw[nn] at j ⊢;linarith only[j]
 have u1:(C+J*a+w)*N<=T^61:=by
   linarith only[c1,ja,w2,fT l (by decide:2<=60),fT l (by decide:1<=60),
     a8 p (by decide:60<61),show 0<=T^60 by positivity]
 have g1:G*a*C*N^3<=20*T^986:=by
   rcases cut with rfl|h
   · simp;positivity
   unfold C;rw[aT (G*a),aT θ,iK N 2,cY (N^2),<-aT (T^520/N),
     bI _ np.ne']
   linarith only[aW (bk ga h (by positivity) (by positivity))
     (show 0<=T^520 by positivity)]
 have sm:z*θ+v*(C+J*a+w)+G*a*C<=T^990/N^3:=by
   rw[dC (by positivity)]
   linarith only[bk z1 tb (by positivity) (by positivity),
     bk v1 u1 (by positivity) (by positivity),g1,
     a8 p (by decide:986<990),fT l (by decide:611<=986),fT l (by decide:550<=986),show 0<=T^986 by positivity]
 have yu:Y<=w:=by unfold w v z;linarith only[yb]
 have wu:0<=w-X:=by unfold w v;linarith only[xp,zp,ak gp ap]
 have i:=bj ub wu;have j:=aW w1 ep;have o:=kI yp yu 2;have y:=aW yu up;have o' :=bH v;have x' :=ak xp (dX (dX cp (ak jp ap)) ep);dsimp only[C,w,v,z] at sm i j y o o' x';linarith only[sm,i,j,y,o,bH X,o',x']
lemma vz (a:bs n b x)(hc:c<=b)(hr:85*n<=100*R.card)(t:Mm):
 2*(c:Ml)^2*aV n^t<=R.card*(aV n^(t+6)/n):=by
 have m:(c:Ml)<=aV n:=(P3 hc).trans a.small.2.1;have w:85*(n:Ml)<=100*R.card:=by exact_mod_cast hr
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have tp:0<aV n:=by linarith[a.small.2.2.2]
 apply aM (b:=2*aV n^2*aV n^t) (by gcongr)
 have u:(n:Ml)*(aV n^(t+6)/n)=aV n^(t+6):=gZ _ np.ne';rw[aT,cY (aV n^2),<-cr];linarith only[aW w (show 0<=aV n^(t+6)/n by positivity),u,
   a8 a.small.2.2.2 (show t+2<t+6 by omega),show 0<=aV n^(t+2) by positivity]
lemma I3 (a:bs n b x)(h:LocalB b (x-1) H)(Y:Mo n)(s:Y⊆aI univ):
 let T:=aV n
 (∑ e∈Y,(T^990/(n:Ml)^3+T^2/n*od b H e))<=1/10000:=by
 intro T;have np:(0:Ml)<n:=by linarith[(bw a).1]
 have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have c:(Y.card:Ml)<=(n:Ml)^2:=(P3 (aC s)).trans (by
   rw[e6 (bB n)];exact d6 M9)
 rw[aH,M3,aD,<-M4];refine(N1 (aW c (by positivity)) (bj (Ka a h Y) (by positivity))).trans ?_
 change _+T^2/n*T^562<=_;rw[show(n:Ml)^2*(T^990/(n:Ml)^3)=T^990/n by field_simp,
   du,<-mG,bW np,show(n:Ml)=T^1000 from m7 n]
 linarith only[a8 p (by decide:990<991),a8 p (by decide:991<1000),
   fT (show 1<=T by linarith) (by decide:564<=990),show 0<=T^990 by positivity]
def mark (H:Mo n)(R W e:aG n):Ml:=
 (if e∈aY H R then 1 else 0)+(if e∈aY H W then 1 else 0)
def pT (c:Mm)(H:Mo n)(R W:aG n)(q:Ml):=
 i5 (O5 c H R) (λ _=>-q)++i5 (O5 c H W) (λ _=>-q)
set_option maxHeartbeats 1700000 in
lemma I4 (a:bs n b x)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M) (ew:W.card=M)
 (qp:0<=q) (cut:q=0∨x-1<=46/100)
 {G J:Ml} (gg:G=q*bS M (b-1)) (gp:0<=G) (jp:0<=J)
 (gb:G*n<=10*aV n) (jb:J*n<=10*aV n)
 (he:e∈aY (H∪(P∪S)) univ):
 let c:=b-1;let Z:=P∪S;let v:=b9 b H Z (λ e=>-2*J*mark H R W e);let u:=f5 H Z v;let m:=a7 H Z v;let w:=(pT c H R W q++m).filter (c5 c H P S);let θ:=bS n b;let A:=n5 R e+n5 W e;let T:=aV n
 load (H∪Z) w e*(load (H∪Z) u e+load (H∪Z) w e/2)-
 load H m e*(load H u e+load H m e/2)<=
 θ*i8 b H Z e+G*θ*A+(G^2/2+G*J)*A^2+
 (T^990/(n:Ml)^3+T^2/n*od b H e):=by
 intro c Z v u m w θ A T;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have hb:4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have hc:3<=c:=by unfold c;omega
 have cb:c+1=b:=by unfold c;omega
 have un:85*n<=100*(univ:aG n).card:=by rw[bB];omega
 obtain⟨d,th,_⟩:=i6 a t.1.1 un;have gz:= (pF a t j l).2.1;have fr:=(vy he).1;have me:mark H R W e=A:=by
   simp only[mark,A,n5,aY,ag,(P0 fr).2,
      not_false_eq_true,and_true]
 obtain⟨ap,ab⟩:=C4 R W e;have ut:load H u e<=θ*(1+T^520/n)+J*A+od b H e:=by
   have h:=vz a (le_refl b) un 514;rw[bB] at h;have y:=C2 fr (by omega:3<=b) (by omega) d.deg d.dp h Z
     (λ f=>-2*J*mark H R W f) (by rw[me];linarith only[ak jp ap])
   rw[me] at y;dsimp only[θ,T,u,v];linarith only[y]
 have hu:=I2 he b (λ e=>-2*J*mark H R W e) (c5 c H P S);have mm:load H m e=i8 b H Z e:=hu.1;have ex:load (H∪Z) u e=load H u e:=Cv ..;have xb:i8 b H Z e<=2*θ*(T^8/n):=by
   have h:=vz a (le_refl b) un 2;rw[bB] at h;exact wG (vy he).2 (by omega) (by omega) gz (bH _) h H
 let s:=4*(1/pwr c);have se:s*(n:Ml)^2<=8*T^2:=by
   have z:=(bw a).2.2.2.2.2.1;unfold s c;have w:=bj z (show 0<=4*(1/pwr (b-1)) by unfold pwr;positivity)
   refine w.trans_eq ?_;unfold T pwr;field_simp;ring
 have sm (U:aG n) (f:U.card=M):
    load (H∪Z) ((i5 (O5 c H U) (λ _=>-q)).filter (c5 c H P S)) e<=
      G*(1+T^8/n)*n5 U e:=by
   have hr:85*n<=100*U.card:=by rw[f];exact t.2.2.2.1.1
   have z:=B8 he hc (by omega) gz (bH _) (vz a (by omega:c<=b) hr 2) qp
   rw[f] at z;rw[gg];exact z
 have yb:load (H∪Z) w e<=2*i8 b H Z e+s+G*(1+T^8/n)*A:=by
   have z:=B6 (h7 j).1 (h7 l).1 he hc cb;unfold w;rw[dB,pT,dB,B5,B5,
     show load (H∪Z) (m.filter (c5 c H P S)) e=_ from hu.2]
   dsimp only[s,Z,A] at *;linarith only[z,sm R er,sm W ew]
 rw[ex,mm,<-add_assoc _ (T^990/_)];refine C5 p np (m7 n) (mm ▸ pS H m e) (pS ..) (pS ..) gp jp
    (J9 ..) (by unfold θ bS nu OMA.S_erdos_1156.d;positivity) ap ab gb jb
    ((dC np).mp th) ?_ xb se (by unfold s pwr;positivity) yb ut
 rcases cut with rfl|h
 · exact .inl (by rw[gg,eL])
 exact .inr (K0 a h)
set_option maxHeartbeats 2500000 in
lemma linear_holds (a:bs n b x)(hx:996/1000<x)
 (t:fQ b k (x-1) H M K r) (i u:gS n)
 (mi:i∈(dA b k (x-1) H M K r).C) (mu:u∈(dA b k (x-1) H M K r).C):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Ml)/nu M c else 0;let N:=d M;let G:=q*nu M c*d c/N;let h:=2*(q*nu M c*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let P:=i.2;let S:=u.2;let Z:=P∪S;let v:=b9 b H Z (λ e=>h*U.w e);let m:=a7 H Z v;let y:=f5 H Z v;let w:=(U.ts++m).filter (c5 c H P S);let θ:=bS n b
 pB (H∪Z) y w-pB H y m<=
   (d b-1)*θ*uD b H Z-(D H Z).card*θ^2/2+2*G*θ*N+
   (G^2-2*G*(h/2))*(N+d (R∩W).card)+slack P S/2:=by
 intro c q N G h U R W P S Z v m y w θ
 obtain⟨er,j,_⟩:=denseInfo mi;obtain⟨ew,l,_⟩:=denseInfo mu;have eq:q=(r c:Ml)/nu M c∨q=0:=by unfold q;split <;> simp
 have cut:q=0∨x-1<=46/100:=by unfold q;split;exact .inr (by assumption);exact .inl rfl
 have qp:=(qScale a hx t eq).1
 obtain⟨gg,_,gp,_,hp,gl,hl⟩:=rateSpan a t eq
 change h<=0 at hp;let J:=-(h/2)
 have jp:0<=J:=by unfold J;linarith only[hp]
 have gb:G*n<=10*aV n∧J*n<=10*aV n:=⟨gl,by change -h*n<=_ at hl;unfold J;linarith only[hl,a.small.2.1]⟩
 let Y:=aY (H∪Z) univ;have sub:Y⊆aI univ:=aO;have dj:M8 Y (D H Z):=Q7 λ e he m=>
   (P0 (vy he).2).2 (P0 m).1
 have hb:3<=b:=by exact_mod_cast (show(3:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have th:0<=θ:=by unfold θ bS nu d;positivity
 have e (z) (hz:z∈Y):
   load (H∪Z) w z*(load (H∪Z) y z+load (H∪Z) w z/2)-
   load H m z*(load H y z+load H m z/2)<=
   θ*i8 b H Z z+G*θ*(n5 R z+n5 W z)+(G^2/2+G*J)*(n5 R z+n5 W z)^2+
   (aV n^990/(n:Ml)^3+aV n^2/n*od b H z):=by
   have z':=I4 a t j l er ew qp cut gg gp jp gb.1 gb.2 hz;have E:-2*J=h:=by unfold J;ring
   simp only[w,m,y,v,U,pw,c7,N2,pT,mark,E] at z' ⊢;exact z'
 have w':=aE e;rw[bC,aH,aH,aH,
    <-M4,<-M4,<-M4] at w'
 have d':=I1 a t j l (λ e=>h*U.w e) y w;obtain⟨f,g⟩:=yQ er ew Y sub;have s:1/1000<= slack P S/2:=by
   unfold slack;linarith only[ak (show 0<=dS P S from O4 _) (oA a).1]
 have u₁:=bj (C3 H Z hb Y dj) th;have u₂:=bj f (ak gp th);have u₃:=bj g (show 0<=G^2/2+G*J by positivity)
 have u₄:=I3 a t.1.1.2 Y sub;rw[sQ H Z _ _ _ (by rw[iu];exact fK),
     sQ H Z H _ _ (Subset.refl _)]
 dsimp only[θ,J,N,R,W,P,S,Z,Y,v,m,c] at w' d' u₁ u₂ u₃ u₄ s ⊢;linarith only[w',d',u₁,u₂,u₃,u₄,s]
def residual (A:Mo n)(U V:aG n):=
 p A ({U}∪{V})-p A {U}*p A {V}-pY A (ban U) (ban V)
lemma wH (A:Mo n)(U V:aG n):0<=residual A U V:=by
 simp only[residual,rf,ban,N2];linarith only[wy A {U} {V}]
lemma xu (A:Mo n)(i j:Test n):0<=pY A i j:=
 M6 λ _ _=>ak (i7 ..) (i7 ..)
lemma tj (A:Mo n)(U V:aG n)(h:(D A {U}∩D A {V}).card<=1):
 residual A U V=0:=by
 have y:p A ({U}∪{V})=2^(D A {U}∩D A {V}).card*(p A {U}*p A {V}):=by
   rw[p,p,p,e3];unfold cI pwr;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
 simp only[residual,y,rf,ban,N2]
 generalize (D A {U}∩D A {V}).card=k at *
 interval_cases k <;> push_cast <;> ring
lemma sR {F:Mo n}(h:e∈aY H R)
 (f:∀ U∈nV H R e t,U∈F):
 l7 H R e t<=∑ U∈F,edge H (ban U) e:=by
 have j:nV H R e t⊆F:=λ U=>f U;refine aM ?_ (ao j
   (f:=λ U=>edge H (ban U) e) (λ _ _ _=>i7 ..))
 rw[l7,<-aD,<-M3];apply aE;intro U i;obtain⟨k,d⟩:=O6 i;obtain⟨z,s⟩:=O6 k;have u:e∈aI U:=O9 ⟨s,(O8 (P0 h).1).2⟩;simp only[edge,ban,p,c8,aY,cj d,u,if_true,N2,
    fS (O8 z).2,le_refl]
lemma yR (H:Mo n)(R:aG n)(hb:3<=b)(qp:0<=q):
 oB b H R q<=q*∑ V∈O5 (b-1) H R,∑ U∈eF b H,pY H (ban V) (ban U):=by
 let f (F:Mo n) (e:aG n):=∑ U∈F,edge H (ban U) e;have fp (F:Mo n) (e:aG n):0<=f F e:=M6 λ _ _=>i7 ..;have y (X Y:Mo n):
    q*(∑ V∈X,∑ U∈Y,pY H (ban V) (ban U))=
    ∑ e∈aI univ,q*f X e*f Y e:=by
   unfold f pY
   conv_lhs => arg 2;arg 2;ext;rw[fE]
   rw[fE,M4];refine aX rfl λ e _=>?_;rw[aT,M5];simp only[M4]
 rw[y];have z:aY H R⊆aI univ:=aO.trans (bD (bT _));refine aM ?_ (ao z
   (f:=λ e=>q*f (O5 (b-1) H R) e*f (eF b H) e)
   (λ _ _ _=>ak (ak qp (fp ..)) (fp ..)))
 apply aE;intro e i;have v:e∈aY H univ:=(dk (bD (bT R))
     (Subset.refl _)) i
 refine bk (bj (sR i ?_) qp) (sR v ?_)
     (by unfold l7;have:=cE b;positivity) (ak qp (fp ..))
 · exact λ U j=>O7 ⟨(O6 (O6 j).1).1,(O6 j).2⟩
 exact λ U j=>rK (O8 (O6 (O6 j).1).1).2
   hb (O6 j).2
def cold (H Z F:Mo n):=F.filter λ U=>hits H Z U=0
def n6 (b:Mm)(H Z:Mo n)(R:aG n):=
 ∑ V∈cold H Z (O5 (b-1) H R),∑ U∈cold H Z (eF b H),residual H V U
lemma C6 (hb:3<=b)(qp:0<=q)(H Z:Mo n)(R:aG n):
 q*n6 b H Z R+oB b H R q<=q*centerB b H R:=by
 have a:n6 b H Z R<=∑ V∈O5 (b-1) H R,∑ U∈eF b H,residual H V U:=by
   unfold n6 cold;exact(aE λ V _=>ao (aJ ..)
     (λ _ _ _=>wH H V _)).trans (ao (aJ ..)
       (λ _ _ _=>M6 λ _ _=>wH ..))
 refine(N1 (bj a qp) (yR H R hb qp)).trans_eq ?_;rw[<-eV,<-aH];congr 1;refine aX rfl λ V j=>?_;rw[<-aH];refine aX rfl λ U _=>?_;rw[residual,sub_add_cancel,p,p,p,e3,c8,c8,
    show aY H V=aI V from cj (O6 j).2]
def pV (c:Mm)(H Z:Mo n)(R W:aG n):=
 ∑ V∈O5 c H (R∩W) with hits H Z V<=1,p (H∪Z) {V}
lemma Kb (H P S:Mo n)(R W:aG n)(c:Mm)(dp:0<d R.card):
 pV c H (P∪S) R W<=nu (R∩W).card c+bS R.card c*nX H (P∪S) R:=by
 let Z:=P∪S;let X:=(O5 c H (R∩W)).filter (λ U=>hits H Z U<=1);have sub:X⊆(R∩W).powersetCard c:=(aJ ..).trans (aJ ..);have y:(∑ _∈X,cx c)<=nu (R∩W).card c:=by
   rw[M3,aD];exact aW (P3 ((aC sub).trans_eq (aP ..))) (cE c).le
 have w:(∑ V∈X,(hits H Z V:Ml)*cx c)<=bS R.card c*nX H Z R:=by
   rw[bS,xr H Z R c dp];exact ao (sub.trans (bD aN))
     (λ _ _ _=>ak (O4 _) (cE c).le)
 refine aM ?_ (N1 y w);rw[<-aH];apply aE;intro V i;obtain⟨j,l⟩:=O6 i;obtain⟨m,d⟩:=O6 j;have k:=ow (P:=P) (S:=S) l c;rw[kept,aZ (show c5 c H P S (ban V)=true from decide_eq_true (.inl l)),
   aY,cj d,<-fS (O8 m).2,jq,N2] at k
 exact k.le
lemma Ke (a:bs n b x)(hx:996/1000<x)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M)
 (eq:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 q^2*pV (b-1) H (P∪S) R W<=q^2*nu (R∩W).card (b-1)+1/10000:=by
 let c:=b-1;let T:=aV n;let Z:=P∪S;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 obtain⟨qp,_,qs⟩:=qScale a hx t eq;have y:=Kb H P S R W c (by rw[er];exact(xZ a t).1)
 rw[er] at y;refine(bj y (bH q)).trans ?_;rw[eV];apply N1 M9;have m:nX H Z R<=2*n*T:=(P3 (aC
   (show D H Z∩aI R⊆aA Z from aN.trans aO))).trans
   (pF a t j l).1
 obtain⟨gg,_,_,_,_,g,_⟩:=rateSpan a t eq;rw[gg] at g
 have h:q*bS M c*nX H Z R<=20*T^2:=by
   linarith only[bj m (show 0<=q*bS M c by unfold bS nu d;positivity),aW g tp]
 change q*T^800<=1 at qs;change q^2*(bS M c*nX H Z R)<=_;linarith only[bj h qp,qs,bj (a8 p (by decide:2<3)) qp,
   bj (a8 p (by decide:3<800)) qp,ak qp (bH T)]
def vA (b:Mm)(H Z:Mo n)(R W:aG n)(q:Ml):=
 q*(n6 b H Z R+n6 b H Z W)+q^2*pV (b-1) H Z R W
set_option maxHeartbeats 1600000 in
lemma vB (a:bs n b x)(hx:996/1000<x)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M) (ew:W.card=M):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Ml)/nu M c else 0;let G:=q*nu M c*d c/d M
 vA b H (P∪S) R W q+1/2000<=
 q*(centerB b H R+centerB b H W)-2*G*bS n b*d M+q^2*nu (R∩W).card c+slack P S/2:=by
 intro c q G;have eq:q=(r c:Ml)/nu M c∨q=0:=by unfold q;split <;> simp
 have qp:=(qScale a hx t eq).1;have hb:3<=b:=by exact_mod_cast (show(3:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have one (X:aG n) (y:X.card=M):
     q*n6 b H (P∪S) X+G*bS n b*d M<=q*centerB b H X+1/10000:=by
   have k:=C6 hb qp H (P∪S) X;have u:=yP a t y;dsimp only[G,q,c] at k u ⊢;linarith only[k,u]
 have s:1/1000<= slack P S/2:=by
   unfold slack;linarith only[ak (show 0<=dS P S from O4 _) (oA a).1]
 unfold vA;linarith only[s,one R er,one W ew,Ke a hx t j l er eq]
variable {j:Mm}
def tT (R U:aG n)(t j:Mm):=(R.powersetCard t).filter λ V=>(V∩U).card=j
lemma wI (hu:U.card<=b)(bt:b<=t+1)(bp:1<=b)(R:aG n)(j:Mm):
 ((tT R U t j).card:Ml)<=b*((b:Ml)*n)^(t-j):=by
 exact ThinCalc.UB bp hu bt λ _ i=>⟨(O8 (O6 i).1).2,(O6 i).2⟩
lemma tU (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (jt:j<=t):
 ((tT R U t j).card:Ml)<=(R.powersetCard t).card*bE n (-999/1000)^j:=by
 have s:=ThinCalc.Ux (V:=U) h hr (by omega) tb (jt.trans tb)
 rw[jM] at s;exact aM (P3 (aC λ V i=>O7
   ⟨(O6 i).1,(O6 i).2.ge⟩)) s
section
variable {l a:Mm}
lemma wM (h:bs n b x)(lo:a<= l)(hi:2*l<= b)(u:a<=3):
 bE n (-999/1000)^l*2^d l<= bE n (1/100-a):=by
 have z:d l<=ThinCalc.Uy b l:=by
   have w:2*(l:Ml)<=b:=by exact_mod_cast hi
   rw[d,cG];apply N7 <;> linarith only[O4 (α:=Ml) l,O4 (α:=Ml) b,aW w (O4 l),bH (l:Ml)]
 have e:=ThinCalc.Uz (C:=1) (v:=0) (y:=1/100-a) (t:=l) h Vh
   (by rw[mY,eL,hO];exact lA (by norm_num)) z
   (by linarith[show(a:Ml)<=3 by exact_mod_cast u])
   (by linarith[show (a:Ml)<=l from P3 lo,show(a:Ml)<=3 by exact_mod_cast u])
 rwa[N2] at e
lemma yc (h:bs n b x){η:Ml}(fee:3/1000<=η)(lo:b<=2*l)(hi:b<= k+1)(v:l+j<= k)(w:j<=2):
 b*((b:Ml)*n)^(k-l)*eo k l<= bE n (η-j):=by
 have s:(l:Ml)<=k:=P3 (by omega)
 have p:(b:Ml)<=k+1:=by exact_mod_cast hi
 have t:(b:Ml)<=2*l:=by exact_mod_cast lo
 have r:eo k l=2^(-(((k:Ml)-l)*(((k:Ml)+l-1)/2))):=by
   rw[eo,cx,<-hN Hd0,d,d,cG,cG];congr 1;ring
 rw[r]
 exact ThinCalc.decay h (by linarith) (by linarith[O4 (α:=Ml) b]) hi v w (by linarith)
set_option maxHeartbeats 800000 in
lemma D5 (h:bs n b x){η:Ml}(fee:3/1000<=η)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2) (lo:a<= l) (hi:l+j<= k):
 ((tT R U k l).card:Ml)*eo k l<= nu R.card k*bE n (1/100-a)+bE n (η-j):=by
 have y:0<= eo k l:=by unfold eo cx;positivity
 rcases jC (2*l) b with e|e
 · refine(aW (tU h hr hu hk (by omega:l<= k)) y).trans ?_
   rw[aP,eo,
     show ∀ r z q t:Ml,r*z*(q*t)=r*q*(z*t) by intros;ring]
   exact(bj (wM h lo e aa) (show 0<= nu R.card k by unfold nu;positivity)).trans
      (bJ (by unfold bE;positivity))
 exact((aW (wI hu hw (by have:=(bw h).2.1;omega) R l) y).trans (yc h fee e hw hi jj)).trans
   (ej (by unfold nu bE;positivity))
end
def oC (n b m t:Mm):=nu m t*bE n (-299/100)+b*bE n (-997/1000)
lemma xv (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (lo:3<=j) (hi:j<t):
 (tT R U t j).card*eo t j<=oC n b R.card t:=by
 have bp:(1:Ml)<=b:=by exact_mod_cast (by omega:1<=b)
 have p:=D5 h (by norm_num:3/1000<=(3:Ml)/1000) hr hu tb bt
   (by decide:3<=3) (by decide:1<=2) lo (by omega)
 rw[show 1/100-((3:Mm):Ml)= -299/100 by norm_num,show 3/1000-((1:Mm):Ml)= -997/1000 by norm_num] at p
 unfold oC;exact p.trans (N1 M9 (by simpa using aW bp (show 0<=bE n (-997/1000) by unfold bE;positivity)))
lemma vC (A:Mo n)(U V:aG n)(a:p A {V}<=4*cx t):
 p A ({U}∪{V})<=4*p A {U}*eo t (V∩U).card:=by
 let j:=(V∩U).card;let k:=(D A {U}∩D A {V}).card;have h:p A ({U}∪{V})=2^k*(p A {U}*p A {V}):=by
   rw[p,p,p,e3];unfold cI pwr k;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
 have e:k<=j.choose 2:=by
   have w:D A {U}∩D A {V}⊆aI (V∩U):=by
     simp only[c8];intro z i;simp only[aY,ag,aR,aI,ah,gK] at i ⊢;tauto
   exact(aC w).trans_eq (e6 rfl)
 rw[h];have z:(2:Ml)^k<=2^d j:=by rw[d,fH];exact fT (by norm_num) e
 refine(bk z (bj a (pp ..).le) (ak (pp ..).le (pp ..).le) (by positivity)).trans_eq ?_
 unfold eo j;ring
set_option maxHeartbeats 1000000 in
lemma I5 {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t):
 (∑ V∈Y with 3<=(V∩U).card∧(V∩U).card<t,p A ({U}∪{V}))<=
 (b:Ml)*(4*p A {U}*oC n b R.card t):=by
 let L:=Y.filter (λ V=>3<=(V∩U).card∧(V∩U).card<t);have f (V) (hv:V∈L):(V∩U).card∈Ico 3 t:=mem_Ico.mpr (O6 hv).2;rw[<-hH (g:=λ V=>(V∩U).card) f];refine aM (b:=∑ _∈Ico 3 t,4*p A {U}*oC n b R.card t)
   (aE λ j hj=>?_) ?_
 · obtain⟨a,d⟩:=mem_Ico.mp hj
   have z:=bj (xv h hr hu tb bt a d) (ak (by norm_num: (0:Ml)<=4) (pp A {U}).le)
   let X:=L.filter (λ V=>(V∩U).card=j);have m:X⊆tT R U t j:=λ V i=>O7
     ⟨s (O6 (O6 i).1).1,(O6 i).2⟩
   refine aM (b:=∑ _∈X,4*p A {U}*eo t j) (aE ?_) ?_
   · intro V i
     have o:=vC A U V (hp V (O6 (O6 i).1).1)
     rwa[(O6 i).2] at o
   rw[M3,aD];have:=pp A {U};refine(aW (P3 (aC m)) (by unfold eo cx;positivity)).trans ?_
   linarith only[z]
 rw[M3,aD,mC];have:=pp A {U};exact aW (P3 (by omega)) (by unfold oC nu bE;positivity)
def rP (m t n:Mm):=8*nu m t*bE n (-999/1000)^2
lemma Kk {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (ht:2<=t) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t):
 (∑ V∈Y with (V∩U).card=2,p A ({U}∪{V}))<=p A {U}*rP R.card t n:=by
 let X:=Y.filter λ V=>(V∩U).card=2;have m:X⊆tT R U t 2:=λ V i=>O7 ⟨s (O6 i).1,(O6 i).2⟩;have v:=(P3 (aC m)).trans (tU h hr hu tb ht);rw[aP] at v;refine aM (b:=∑ _∈X,4*p A {U}*eo t 2) (aE ?_) ?_
 · intro V i
   have o:=vC A U V (hp V (O6 i).1)
   rwa[(O6 i).2] at o
 rw[M3,aD];have:=pp A {U};refine(aW v (by unfold eo cx;positivity)).trans_eq ?_
 rw[eo,show d 2=1 by norm_num[d],rpow_one]
 unfold rP nu cx;ring
lemma I6 {Y:Mo n}(hu:U.card<=b)(bt:b<=t+1)(bp:1<=b)
 (s:Y⊆R.powersetCard t) (A:Mo n):
 (∑ V∈Y with (V∩U).card=t,p A ({U}∪{V}))<=b*p A {U}:=by
 let X:=Y.filter λ V=>(V∩U).card=t;have m:X⊆tT R U t t:=λ V i=>O7 ⟨s (O6 i).1,(O6 i).2⟩;have v:=(P3 (aC m)).trans (wI hu bt bp R t);simp only[tsub_self,fY,N5] at v;refine aM (b:=∑ _∈X,p A {U}) (aE ?_) ?_
 · intro V _
   rw[p,p,e3];exact bV (by unfold pwr;positivity)
      (fT (by norm_num) (aC fK))
 rw[M3,aD];exact aW v (pp ..).le
variable {g u v:Word n}{i:Test n}
lemma oI (hi:i∈v)(f:Test n->Ml):
 tot v f=f i+tot (v.erase i) f:=by
 induction v with
 | nil=>simp at hi
 | cons j v ih=>
   by_cases h:j=i
   · subst j;simp[cons]
   rw[cons,lO (by simp[h]),cons,ih ((nD.mp hi).resolve_left (Ne.symm h))]
   ring
lemma x5 (hi:i∈v)(A S:Mo n):
 c4 A S v=c4 A S [i]+c4 A S (v.erase i):=by
 induction v with
 | nil=>simp at hi
 | cons j v ih=>
   by_cases h:j=i
   · subst j;rw[ol];simp
   rw[ol,lO (by simp[h]),ol A S (v.erase i) j,
     ih ((nD.mp hi).resolve_left (Ne.symm h))]
   ring
lemma tV (hi:i∈g)(A:Mo n):0<=rem A g i:=by
 rw[rem,x5 hi,add_sub_cancel_left];exact gW λ a h=>by
   obtain⟨j,_,rfl⟩:=R0 h;exact ak j.lo (pp ..).le
def m6 (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=
 let S:Mo n:={i.U}∪{j.U}
 if c6 A {i.U} j then 0 else
 i.a*j.a*min (p A S) (if up then residual A i.U j.U+
   p A {i.U}*rem A g j+p A {j.U}*rem A g i
   else c4 A S g-c4 A S [i]-c4 A S [j])
lemma Km (A:Mo n)(up:Bool){j:Test n}(hi:i∈g)(hj:j∈g):
 (if up then Kt A g up i j-pY A i j else -(Kt A g up i j-pY A i j))<=
 m6 A g up i j:=by
 by_cases h:c6 A {i.U} j
 · have y:=R5 h
   simp[m6,h,Kt,row,rf,y]
 have ap:=ak i.lo j.lo;cases up
 · simp only[m6,h,if_false,Bool.false_eq_true,neg_sub]
   refine(xk A g i j h).trans (bj (N7 ?_ ?_) ap)
   · exact eD _ (fO ..)
   unfold two;dsimp only;exact sub_le_comm.mp (fy ..)
 simp only[m6,h,if_false,if_true,mul_min_of_nonneg _ _ ap];apply N7
 · simp only[Kt,row,h,if_false,if_true]
   linarith only[xu A i j,bj (ak (show 0<=low A g i from fO ..)
       (show 0<=low A g j from fO ..)) ap]
 have e:=yM A g i j h (tV hi A) (tV hj A);simp only[residual,rf,ban,N2];linarith only[e]
def x6 (A:Mo n)(g u v:Word n)(up:Bool)(i:Test n):=
 let B:=m6 A g up i
 tot u B+tot (v.erase i) B/2+
   (if up then 0 else pY A i i/2+2*(i.a*p A {i.U})^2)
def og (A:Mo n)(u v:Word n)(up:Bool):=tot v (x6 A (v++u) u v up)
lemma sA (up:Bool)(v:Word n)(f h:Test n->Ml)
 (a:∀ i∈v,(if up then f i else -f i)<=h i):
 (if up then tot v f else -tot v f)<=tot v h:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>
   have y:=ih λ j m=>a j (cB _ m);have z:=a i dP;rw[cons,cons];cases up <;> simp at y z ⊢ <;> linarith only[y,z]
lemma sS (A:Mo n)(u v:Word n)(up:Bool):
 (if up then rh A u v up else -rh A u v up)<=og A u v up:=by
 let g:=v++u;apply sA;intro i hi;have mi:i∈g:=P5 (.inl hi);let E:=λ j=>Kt A g up i j-pY A i j;have w (t:Word n) (s:∀ j∈t,j∈g):
     (if up then tot t E else -tot t E)<=tot t (m6 A g up i):=
   sA up t _ _ λ j h=>Km A up mi (s j h)
 have x:=w u λ j m=>P5 (.inr m);have y:=w (v.erase i) λ j m=>P5 (.inl (iI m));have z:=oI hi E;cases up <;> simp only[extra,x6,g,E,Bool.false_eq_true,if_false,if_true] at x y z ⊢ <;>
    linarith only[x,y,z,xu A i i]
lemma xw (A B F L:Mo n){r:Mm}(h:(D A B∩D A F).card<=r):
 p A ((B∪F)∪L)*p A L<=2^r*p A (B∪L)*p A (F∪L):=by
 let X:=D A B;let Y:=D A F;let Z:=D A L;have s:(X∪Z)∩(Y∪Z)⊆(X∩Y)∪Z:=by intro e;simp;tauto
 have m:=cA (X∪Z) (Y∪Z);rw[show(X∪Z)∪(Y∪Z)=(X∪Y)∪Z by ext;simp;tauto] at m
 have z:=(aC s).trans (dK ..);change (X∩Y).card<=r at h;have k:(X∪Z).card+(Y∪Z).card<=(X∪Y∪Z).card+Z.card+r:=by omega
 simp only[p,cI,e3,pwr,eZ];rw[<-mul_inv,aT,<-mul_inv,<-cr,<-cr];have y:=fT (by norm_num:(1:Ml)<=2) k
 rw[cr _ _ r] at y;rw[<-es,<-eZ,iJ (by positivity) (by positivity)]
 simpa[cY] using y
lemma tq (a:bs n b x)(j:Mm):
 bE n (-(j:Ml)/1000)*aV n^j=1:=by
 have np:(0:Ml)<n:=by linarith[(bw a).1]
 rw[cW];unfold bE;rw[<-hN np]
 ring_nf
 norm_num
lemma K4 (a:bs n b x){w:Ml}{m e:Mm}
 (wp:0<=w) (ws:w*aV n^e<=1) (_e8:e<=800)
 (mw:w*nu M t<=aV n^(1000+m)) (em:m+e<=900):
 w*(b*4*oC n b M t)*aV n^(990+e)<=1 ∧
 w*rP M t n*aV n^(990-m)<=1:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have y:1<=T:=by linarith
 have z:(b:Ml)<=T:=a.small.2.1;have v:0<=nu M t:=by unfold nu;positivity
 have n1:bE n (-299/100)*T^2990=1:=by
   have h:=tq a 2990;norm_num at h ⊢;exact h
 have n2:bE n (-997/1000)*T^997=1:=by simpa using tq a 997
 have n3:bE n (-999/1000)*T^999=1:=by simpa using tq a 999
 change w*T^e<=1 at ws;change w*nu M t<=T^(1000+m) at mw;constructor
 · have r:4*b*(w*nu M t)*T^(990+e)*bE n (-299/100)<=1/2:=by
     rw[<-n1,cY (bE ..),O3];apply aW _ (by unfold bE;positivity)
     refine(aW (bk (bj z (by norm_num:(0:Ml)<=4)) mw
       (by positivity) (by positivity)) (by positivity)).trans ?_
     rw[aT 4,<-pow_succ',aT 4,<-cr];linarith only[a8 p (show 1000+m+1+(990+e)<2990 by omega),
       show 0<=T^(1000+m+1+(990+e)) by positivity]
   have s:4*(b:Ml)^2*(w*T^e)*T^990*bE n (-997/1000)<=1/2:=by
     rw[<-n2,cY (bE ..),O3];apply aW _ (by unfold bE;positivity)
     refine(aW (bk (bj (kI (O4 b) z 2) (by norm_num:(0:Ml)<=4)) ws
       (by positivity) (by positivity)) (by positivity)).trans ?_
     linarith only[a8 p (by decide:992<997),show 0<=T^992 by positivity]
   rw[oC,cr];rw[cr] at r;unfold T at r s;linarith only[r,s]
 have r:8*(w*nu M t)*T^(990-m)*bE n (-999/1000)^2<=1:=by
   rw[<-one_pow 2,<-n3,mX,cY (bE .. ^ 2)];apply aW _ (bH _);refine(aW (bj mw (by norm_num:(0:Ml)<=8)) (by positivity)).trans ?_
   rw[aT,<-cr,<-lC];linarith only[a8 p (show 1000+m+(990-m)<999*2 by omega),
     show 0<=T^(1000+m+(990-m)) by positivity]
 unfold rP;unfold T at r;linarith only[r]
lemma C7 {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (ht:2<=t) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t) {w:Ml} {m d:Mm}
 (wp:0<=w) (ws:w*aV n^d<=1) (e8:d<=800)
 (mw:w*nu R.card t<=aV n^(1000+m)) (em:m+d<=900):
 let j:=λ V:aG n=>(V∩U).card
 w*(∑ V∈Y with 3<=j V∧j V<t,p A ({U}∪{V}))*aV n^(990+d)<=p A {U}∧
 w*(∑ V∈Y with j V=2,p A ({U}∪{V}))*aV n^(990-m)<=p A {U}:=by
 intro j;obtain⟨y,z⟩:=K4 h wp ws e8 mw em;have pp':=(pp A {U}).le;have tp:0<=aV n:=by linarith[h.small.2.2.2]
 constructor
 · refine(aW (bj (I5 h hr hu tb bt s hp) wp) (by positivity)).trans ?_
   linarith only[bj y pp']
 refine(aW (bj (Kk h hr hu tb ht s hp) wp) (by positivity)).trans ?_
 linarith only[bj z pp']
lemma wJ {j:Test n}(hi:i∈g)(hj:j∈g.erase i)(a:¬c6 A {i.U} j):
 let S:Mo n:={i.U}∪{j.U}
 m6 A g false i j=i.a*j.a*min (p A S) (c4 A S ((g.erase i).erase j)):=by
 intro S;have e:c4 A S g-c4 A S [i]-c4 A S [j]=c4 A S ((g.erase i).erase j):=by
   rw[x5 hi,x5 hj];ring
 simp only[m6,a,if_false,Bool.false_eq_true];unfold S at e;rw[e]
lemma yS (A H:Mo n)(u v w:Word n):
 rh A u w true-rh H u v false<=og A u w true+og H u v false:=by
 have y:=sS A u w true;have z:=sS H u v false;simp only[Bool.false_eq_true,if_true,if_false] at y z;linarith only[y,z]
lemma Kn {Y:Mo n}(a:bs n b x)(hb:3<=b)(g:Gd Z (aV n^2))
 (fr:aY A U⊆aY (H∪Z) univ) (s:Y⊆touched b H Z)
 (hp:∀ V∈Y,p A {V}<=4*cx b):
 (∑ V∈Y with ¬c6 A {U} (ban V)∧(V∩U).card=2,p A ({U}∪{V}))<=
  8*p A {U}*((aY A U).card*(2*bS n b*(aV n^8/n))):=by
 have y:(∑ e∈aY A U,i8 b H Z e)<=(aY A U).card*(2*bS n b*(aV n^8/n)):=by
   rw[<-aD,<-M3];apply aE;intro e i;have k:=vz (R:=univ) a (le_refl b) (by rw[bB];omega) 2
   rw[bB] at k;have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   exact wG (vy (fr i)).2 hb (by omega) g (bH _) k H
 have u:=pp A {U};refine aM ?_ (bj y (by positivity))
 unfold i8;rw[fE,M4];refine aM ?_ (ao ((show Y.filter (λ V=>¬c6 A {U} (ban V)∧(V∩U).card=2)⊆Y from aJ ..).trans s)
   (λ _ _ _=>ak (by positivity) (M6 λ _ _=>i7 ..)))
 apply aE;intro V i;obtain⟨m,h,l⟩:=O6 i;obtain⟨e,r,t⟩:=S5 h;rw[c8] at r t;have j:e∈aY H V:=P1
   ⟨(P0 t).1,(P0 (vy (fr r)).1).2⟩
 have w:=vC A U V (hp V m);rw[l,eo,show d 2=1 by norm_num[d],rpow_one] at w
 refine w.trans (aM ?_ (bj (gD
    (f:=λ e=>edge H (ban V) e) (λ _ _=>i7 ..) r) (by positivity)))
 simp only[edge,c8,ban,show p H {V}=cI (aY H V) by rw[p,c8],j,if_true,N2]
 have o:cx b<=cI (aY H V):=by
   rw[fS (O8 (ob (O6 (s m)).1).1).2];exact bV (by unfold pwr;positivity)
      (fT (by norm_num) (aC aO))
 linarith only[bj o u.le]
lemma K5 {j:Test n}(A:Mo n)(up:Bool)(hi:i∈g)(hj:j∈g.erase i):
 0<=m6 A g up i j:=by
 by_cases a:c6 A {i.U} j
 · simp[m6,a]
 cases up
 · rw[wJ hi hj a]
   refine ak (ak i.lo j.lo) (N7 (pp ..).le ?_);exact gW λ z h=>by
     obtain⟨t,_,rfl⟩:=R0 h;exact ak t.lo (pp ..).le
 simp only[m6,a,if_false,if_true];exact ak (ak i.lo j.lo) (N7 (pp ..).le
   (dX (dX (wH ..) (ak (pp ..).le
     (tV (iI hj) A))) (ak (pp ..).le (tV hi A))))
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Finset Real Filter Classical
open OMA.S_erdos_1156 renaming Fam->Fa
open OMA.S_erdos_1156.PlantCalc.Avoid renaming Test->Te,Word->WoDu,c6->ap0,c4->de
open OMA.S_erdos_1156.PlantCalc.Avoid.Duo renaming c8->sg,e4->wt0,n6->cr0,ob->oi0,m6->fe,touched->to0
noncomputable section
variable{n b c k M K:Mm}{H P S Z A:Fa n}{R W U V:aG n}{r:fB}{x q z:Ml}
 {v u g X Y I E:WoDu n} {i j t:Te n} {up:Bool}
lemma lt0{a b c:Ml}:a<=b->b<=c->a<=c:=aM
lemma mu0{a b:Ml}:0<=a->0<=b->0<=a*b:=ak
lemma fm {α:Type}{F:Mn α}{P:α->Prop}[kS P]{i:α}(h:i∈F.filter P):i∈F∧P i:=O6 h
lemma pm{U V:aG n}(h:U∈V.powersetCard b):U⊆V∧U.card=b:=O8 h
lemma dm{F G:Fa n}(h:U∈F\G):U∈F∧U∉G:=P0 h
lemma tz0{f:Te n->Ml}(h:∀ i∈v,f i=0):tot v f=0:=li λ _ t=>by obtain⟨i,j,rfl⟩:=R0 t;exact h i j
lemma tm{f h:Te n->Ml}(a:∀ i∈v,f i<=h i):tot v f<=tot v h:=sA true v f h a
lemma tz{f:Te n->Ml}(a:∀ i∈v,0<=f i):0<=tot v f:=gW λ z m=>by obtain⟨j,h,rfl⟩:=R0 m;exact a j h
lemma ta(v:WoDu n)(f h:Te n->Ml):
 tot v (λ i=>f i+h i)=tot v f+tot v h:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>rw[cons,cons,cons,ih];ring
lemma tl(v:WoDu n)(x:Ml)(f:Te n->Ml):
 tot v (λ i=>x*f i)=x*tot v f:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>rw[cons,cons,ih];ring
lemma trt(v:WoDu n)(f:Te n->Ml)(x:Ml):
 tot v (λ i=>f i*x)=tot v f*x:=by simp only[cY _ x,tl]
lemma tc(v u:WoDu n)(f:Te n->Te n->Ml):
 tot v (λ i=>tot u (f i))=tot u (λ j=>tot v (λ i=>f i j)):=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>simp only[cons,ta,ih]
section
variable(A:Fa n)(b:Mm)(i j:Te n)
def m:=i.a*p A {i.U}
def sp:=
 if (i.U=j.U ∧ i.U.card=b) ∨ ap0 A {i.U} j then 0 else j.a*p A ({i.U}∪{j.U})/p A {i.U}
def jt:=m A i*sp A b i j
lemma mx:0<=m A i:=mu0 i.lo (pp ..).le
lemma sx:0<=sp A b i j:=by
 unfold sp;split;exact M9;exact N8 (mu0 j.lo (pp ..).le) (pp ..).le
lemma jx:0<=jt A b i j:=mu0 (mx ..) (sx ..)
lemma je:
 jt A b i j=if (i.U=j.U ∧ i.U.card=b) ∨ ap0 A {i.U} j then 0
 else i.a*j.a*p A ({i.U}∪{j.U}):=by
 unfold jt m sp;split;ring;have:=pp A {i.U};field_simp
lemma js:jt A b i j=jt A b j i:=by
 rw[je,je,union_comm,cY i.a];unfold ap0;grind
end
lemma K6(A S:Fa n)(g:WoDu n):de A S g=tot g (λ i=>de A S [i]):=by
 induction g with
 | nil=>rfl
 | cons i v ih=>rw[cons,ol,ih]
lemma ds(A S:Fa n)(i:Te n):de A S [i]=if ap0 A S i then 0 else i.a*p A (S∪{i.U}):=by
 by_cases h:ap0 A S i<;>simp[de,a7,h]
def uF(b:Mm)(g:WoDu n):=∀ i∈g,∀ j∈g.erase i,i.U=j.U->i.U.card=b-1
lemma st(d:¬(i.U=j.U∧i.U.card=b))(h:¬ap0 A {i.U} j):
 sp A b i j=j.a*p A ({i.U}∪{j.U})/p A {i.U}:=bA (not_or.mpr ⟨d,h⟩)
lemma K7(hb:1<=b)(a:uF b g)(hi:i∈g)(A:Fa n):
 i.a*rem A g i<=tot g (jt A b i):=by
 rw[rem,x5 hi,add_sub_cancel_left,K6,<-tl,oI hi (jt A b i)];refine eS (jx ..) (tm λ j h=>?_ );have w:¬(i.U=j.U∧i.U.card=b):=λ k=>by have:=a i hi j h k.1;omega
 simp[ds,je,w,aT,mul_ite]
lemma trB(d:¬(i.U=j.U∧i.U.card=b))(u:¬(i.U=t.U∧i.U.card=b))
 (v:¬(j.U=t.U∧j.U.card=b)) (h:¬ap0 A {i.U} j)
 (s:(D A {i.U}∩D A {j.U}).card<=1):
 i.a*j.a*de A ({i.U}∪{j.U}) [t]<=
 2*(sp A b i j*jt A b i t+sp A b j i*jt A b j t+jt A b i t*sp A b t j):=by
 have p1:=mu0 (sx A b i j) (jx A b i t);have p2:=mu0 (sx A b j i) (jx A b j t);have p3:=mu0 (jx A b i t) (sx A b t j);rw[ds];split
 · linarith
 next o=>
  rw[ap0,e3,disjoint_union_left] at o;have pi:=pp A {i.U};have pj:=pp A {j.U};have pt:=pp A {t.U};have ap:=mu0 (mu0 i.lo j.lo) t.lo;by_cases l:ap0 A {i.U} t
  · have f:¬ap0 A {j.U} t:=λ e=>o ⟨l,e⟩
    have w:=xw A {i.U} {t.U} {j.U} (r:=0) (by rw[R5 l,dY])
    rw[union_right_comm,union_comm ({t.U}:Fa n),fY,N2] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=sp A b j i*jt A b j t by
      linarith
    rw[jt,m,st (by grind) (mt disjoint_comm.mp h),st v f,
      union_comm ({j.U}:Fa n) {i.U}]
    field_simp;linarith[bj w ap]
  by_cases r:ap0 A {j.U} t
  · have w:=xw A {j.U} {t.U} {i.U} (r:=0) (by rw[R5 r,dY])
    rw[union_right_comm,union_comm ({j.U}:Fa n),union_comm ({t.U}:Fa n),fY,N2] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=sp A b i j*jt A b i t by
      linarith
    rw[jt,m,st d h,st u l];field_simp;linarith[bj w ap]
  have w:=xw A {i.U} {j.U} {t.U} s;rw[jO] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=2*(jt A b i t*sp A b t j) by
    linarith
  rw[jt,m,st u l,st (by grind) (mt disjoint_comm.mp r),
    union_comm ({t.U}:Fa n) {j.U}]
  field_simp;linarith[bj w ap]
def mF(A:Fa n)(b:Mm)(up:Bool)(i j:Te n):=
 if i.U=j.U then 0 else if up then i.a*j.a*residual A i.U j.U
 else if (D A {i.U}∩D A {j.U}).card<=1 then 0 else jt A b i j
def off(A:Fa n)(g:WoDu n)(up:Bool)(i j:Te n):=
 if i.U=j.U then 0 else fe A g up i j
lemma cf0(A:Fa n)(g:WoDu n)(up:Bool)(b:Mm)(i j:Te n):
 off A g up i j<=jt A b i j:=by
 by_cases w:i.U=j.U
 · rw[off,aZ w];exact jx ..
 simp[off,fe,je,w];split
 · exact M9
 exact bj (gC ..) (mu0 i.lo j.lo)
def rr(A:Fa n)(b:Mm)(g:WoDu n)(i:Te n):=tot g (jt A b i)
def c3(A:Fa n)(b:Mm)(i j t:Te n):=
 2*(sp A b i j*jt A b i t+sp A b j i*jt A b j t+jt A b i t*sp A b t j)
lemma c3p(A:Fa n)(b:Mm)(i j t:Te n):0<=c3 A b i j t:=
 mu0 (by norm_num) (dX (dX (mu0 (sx ..) (jx ..)) (mu0 (sx ..) (jx ..))) (mu0 (jx ..) (sx ..)))
lemma K8{f:Te n->Ml}(hi:i∈g)(h:0<=f i):tot (g.erase i) f<=tot g f:=by
 rw[oI hi f];exact ej h
lemma Mb(hb:1<=b)(a:uF b g)(hi:i∈g)(hj:j∈g)(A:Fa n)(up:Bool):
 off A g up i j<= mF A b up i j+tot g (c3 A b i j):=by
 have cp:0<=tot g (c3 A b i j):=tz λ _ _=>c3p ..;by_cases w:i.U=j.U
 · simpa[off,mF,w] using cp
 have d:¬(i.U=j.U∧i.U.card=b):=by tauto
 by_cases h:ap0 A {i.U} j
 · have e:=tj A i.U j.U (by rw[R5 h,dY];decide)
   simpa[off,fe,h,mF,e,jt,sp] using cp
 cases up
 · by_cases s:(D A {i.U}∩D A {j.U}).card<=1
   · have r:j∈g.erase i:=(List.mem_erase_of_ne (by grind:j≠i)).mpr hj
     simp[off,w,wJ hi r h,mF,s];refine(bj (eK ..) (mu0 i.lo j.lo)).trans ?_;rw[K6,<-tl];refine lt0 (tm ?_) ((K8 r (c3p ..)).trans (K8 hi (c3p ..)));intro t ht;have l:=a i hi t (iI ht);rw[List.erase_comm] at ht;have y:=a j hj t (iI ht);exact trB d (λ k=>by have:=l k.1;omega) (λ k=>by have:=y k.1;omega) h s
   simp[mF,w,s];exact(cf0 ..).trans (bJ cp)
 have wk(i j:Te n)(di:¬(i.U=j.U∧i.U.card=b))(l:¬ap0 A {i.U} j):
     m A j<=sp A b i j:=by
   rw[st di l,dC (pp ..),m,aT,cY (p A {j.U})];exact bj (cov ..) j.lo
 have e(i j:Te n)(a':i∈g)(z:m A j<=sp A b i j):
     m A j*(i.a*rem A g i)<=sp A b i j*tot g (jt A b i):=
   bk z (K7 hb a a' A) (mu0 i.lo (tV a' A)) (sx ..)
 have y:=e i j hi (wk i j d h);have z:=e j i hj (wk j i (by grind) (mt disjoint_comm.mp h))
 have o:0<=tot g (λ t=>jt A b i t*sp A b t j):=tz λ _ _=>mu0 (jx ..) (sx ..);simp[off,fe,w,h,mF];refine(bj (eK ..) (mu0 i.lo j.lo)).trans ?_;unfold c3 at cp ⊢;simp only[ta,tl] at cp ⊢;unfold m at y z;linarith
def rt(v u:WoDu n)(f:Te n->Te n->Ml):=tot v λ i=>tot u (f i)
lemma rev(v u:WoDu n)(A:Fa n)(b:Mm):rt v u (jt A b)=rt u v (jt A b):=by
 rw[rt,tc];exact bZ (tot u) (funext λ j=>bZ (tot v) (funext λ i=>js ..))
def sw(A:Fa n)(b:Mm)(Y:WoDu n)(z:Ml):=∀ i:Te n,i.U.card<=b->tot Y (sp A b i)<=z
def sh(b:Mm)(Y:WoDu n):=∀ i∈Y,i.U.card<=b
lemma spd(h:sw A b Y z)(l:sh b X):rt X Y (jt A b)<=wt0 A X*z:=by
 change _<=tot X (m A)*z;rw[<-trt];apply tm;intro i hi;unfold jt;rw[tl];exact bj (h i (l i hi)) (mx ..)
def rep(A:Fa n)(v w:WoDu n):=
 ∀ f:Te n->Ml,(∀ i,D A {i.U}=∅->f i=0)->tot v f=tot w f
lemma rrg(e:rep A g (Y++E))(b:Mm)(i:Te n):
 rr A b g i=rr A b Y i+rr A b E i:=by
 rw[rr,e,add];rfl;intro j h;simp[je,ap0,h]
lemma rp(A:Fa n)(b:Mm)(g:WoDu n)(i:Te n):0<=rr A b g i:=tz λ _ _=>jx ..
lemma Md(e:rep A g (Y++E))(h:sw A b Y z)(l:sh b X)(u:sh b E)
 (s:sw A b X z) (w:sh b Y) (p:0<=z):
 rt X Y (λ i j=>tot g (c3 A b i j))<=
 6*((wt0 A X*z+wt0 A E*z)*z):=by
 have o:tot X (rr A b g)<=wt0 A X*z+wt0 A E*z:=by
   simp only[funext (rrg e b),ta];exact N1 (spd h l) ((rev ..).trans_le (spd s u))
 have o1:tot X (λ i=>tot Y (λ j=>sp A b i j*rr A b g i))<= (wt0 A X*z+wt0 A E*z)*z:=by
   simp only[trt];rw[cY _ z];refine lt0 ?_ (bj o p);rw[<-tl];exact tm λ i a=>aW (h i (l i a)) (rp ..)
 have o2:tot X (λ i=>tot Y (λ j=>sp A b j i*rr A b g j))<= (wt0 A X*z+wt0 A E*z)*z:=by
   simp only[funext (rrg e b),eV,ta,jq];apply N1
   · refine lt0 ?_ (aW (spd h l) p)
     rw[rt,<-trt];apply tm;intro i _;rw[<-trt];apply tm;intro j a;rw[js,jt,ik];have d:rr A b Y j<=m A j*z:=by unfold rr jt;rw[tl];exact bj (h j (w j a)) (mx ..)
     linarith only[bj d (sx A b j i)]
   rw[tc X Y (λ i j=>sp A b j i*rr A b E j)];simp only[trt];have d:tot Y (rr A b E)<=wt0 A E*z:=(rev ..).trans_le (spd h u);rw[cY _ z];refine lt0 ?_ (bj d p);rw[<-tl];exact tm λ j a=>aW (s j (w j a)) (rp ..)
 have o3:tot X (λ i=>tot Y (λ j=>tot g (λ t=>jt A b i t*sp A b t j)))<= (wt0 A X*z+wt0 A E*z)*z:=by
   refine lt0 ?_ (aW o p);rw[<-trt];apply tm;intro i _;rw[tc Y g (λ j t=>jt A b i t*sp A b t j)];simp only[tl,rr,<-trt];rw[e,e (λ t=>jt A b i t*z)]
   · apply tm
     intro t a;exact bj (h t ((P4 a).elim (w t) (u t))) (jx ..)
   all_goals intro j a;simp[je,ap0,a]
 unfold rt c3;simp only[tl,ta];unfold rr at o1 o2;linarith
lemma vD(e:rep A v X)(a:i∈X)(h:D A {i.U}≠∅):i∈v:=by
 by_contra t;let f:=λ j=>if i=j then (1:Ml) else 0;have z:tot v f=0:=tz0 λ j l=>bA λ(b:i=j)=>t (b.symm ▸ l);rw[e f (by intro j l;exact bA λ(b:i=j)=>h (b.symm ▸ l)),oI a] at z
 have k:0<=tot (X.erase i) f:=tz λ _ _=>by unfold f;split<;>norm_num
 simp only[f,if_true] at z;unfold f at k;linarith
lemma Ko(hb:1<=b)(a:uF b g)(iv:∀ i∈v,i∈g)
 (d:rep A v (X++I)) (e:rep A g (Y++E)) (h:sw A b Y z) (l:sh b X)
 (r:sh b I) (u:sh b E) (s:sw A b X z) (w:sh b Y) (p:0<=z) (up:Bool):
 rt v g (off A g up)<=rt X Y (mF A b up)+
 6*((wt0 A X*z+wt0 A E*z)*z)+rt X E (jt A b)+ (wt0 A I*z+rt I E (jt A b)):=by
 have zz (i):tot g (off A g up i)=tot (Y++E) (off A g up i):=by
   apply e;intro j f;simp[off,fe,ap0,f]
 rw[rt,d]
 · rw[add];simp only[zz,add,ta]
   have o(v u:WoDu n):rt v u (off A g up)<=rt v u (jt A b):=tm λ _ _=>tm λ _ _=>cf0 ..;refine N1 (N1 ?_ (o X E)) (N1 ((o I Y).trans (spd h r)) (o I E));refine lt0 ?_ (N1 M9 (Md e h l u s w p));unfold rt;rw[<-ta];apply tm;intro i hi;rw[<-ta];apply tm;intro j hj;by_cases f:D A {i.U}=∅∨D A {j.U}=∅
   · have k:ap0 A {i.U} j:=by rcases f with f|f<;>simp[ap0,f]
     have y:=tj A i.U j.U (by rw[R5 k,dY];decide)
     simpa[off,fe,k,mF,y,jt,sp] using (show 0<=tot g (c3 A b i j) from tz λ _ _=>c3p ..)
   exact Mb hb a (iv _ (vD d (P5 (.inl hi)) (not_or.mp f).1)) (vD e (P5 (.inl hj)) (not_or.mp f).2) A up
 intro i f;exact tz0 λ j _=>by simp[off,fe,ap0,f]
def sa0(U:aG n)(i:Te n):Ml:=if i.U=U then 1 else 0
lemma sm(U:aG n)(i:Te n):0<= sa0 U i:=by unfold sa0;split<;>norm_num
lemma tst{F:Fa n}{f:aG n->Te n}(h:∀ U,(f U).U=U)(V:aG n):
 tot (F.toList.map f) (sa0 V)=if V∈F then 1 else 0:=by
 simpa[sa0,h] using o5 F f (λ _=>true) (sa0 V)
lemma uq(l:∀ U:aG n,U.card≠b-1->tot g (sa0 U)<=1):uF b g:=by
 intro i a j h e;by_contra d;have r:=l i.U d;rw[oI a,oI h,show sa0 i.U i=1 from aZ rfl,show sa0 i.U j=1 from aZ e.symm] at r;linarith only[r,show 0<=tot ((g.erase i).erase j) (sa0 i.U) from tz λ _ _=>sm ..]
def dgC(A:Fa n)(c:Mm)(i j:Te n):=
 if i.U=j.U∧i.U.card=c∧D A {i.U}≠∅ then i.a*j.a*p A {i.U} else 0
def si(A:Fa n)(up:Bool)(i:Te n):=
 if up then 0 else pY A i i/2+2*(i.a*p A {i.U})^2
lemma K9(a:uF b (v++u))(o:∀ i∈u,i.U.card≠b-1)(A:Fa n)(up:Bool):
 let g:=v++u;let f:=dgC A (b-1)
 og A u v up<=rt v g (off A g up)+(rt v v f-tot v (λ i=>f i i))/2+
 tot v (si A up):=by
 intro g f;rw[rt,rt,sub_eq_add_neg,<-neg_one_mul,<-tl,<-ta,es,<-trt,<-ta,<-ta];apply tm;intro i hi;have m:i∈g:=P5 (.inl hi);have e:g.erase i=v.erase i++u:=List.erase_append_left _ hi;have r:tot u (fe A g up i)=tot u (off A g up i):=by
   apply bZ List.sum;apply lV;intro j h;exact(bA (show i.U≠j.U from λ d=>o j h (d ▸ a i m j (by rw[show v++u=g from rfl,e];exact P5 (.inr h)) d))).symm
 have y:tot (v.erase i) (fe A g up i)<=
     tot (v.erase i) (off A g up i)+tot (v.erase i) (f i):=by
   rw[<-ta];apply tm;intro j w;have l:j∈g.erase i:=by rw[e];exact P5 (.inl w)
   by_cases d:i.U=j.U
   · have c:=a i m j l d
     by_cases t:D A {i.U}=∅
     · simp[off,fe,ap0,t,f,dgC,d ▸ t]
     simp[off,f,dgC,fe,<-d,c,t];split
     · exact mu0 (mu0 i.lo j.lo) (pp ..).le
     exact bj (gC ..) (mu0 i.lo j.lo)
   simp[off,d,f,dgC]
 have z:0<=tot (v.erase i) (off A g up i):=by
   apply tz;intro j w;unfold off;split
   · exact M9
   exact K5 A up m (by rw[e];exact P5 (.inl w))
 rw[add v u,
   oI hi (off A g up i),oI hi (f i),show off A g up i i=0 by simp[off]]
 change tot u (fe A g up i)+tot (v.erase i) (fe A g up i)/2+si A up i<=_;linarith only[z,y,r]
def sb(f:aG n->Ml)(U:aG n):Te n:=⟨U,1-exp (min (f U) 0),
 sub_nonneg.mpr (jH.mpr (eK ..)),eD _ (iB _).le⟩
def cb(q:Ml)(U:aG n):=sb (λ _=>-q) U
def wd(F:Fa n)(f:aG n->Te n):WoDu n:=F.toList.map f
lemma wt(F:Fa n)(f:aG n->Te n)(g:Te n->Ml):
 tot (wd F f) g=∑ U∈F,g (f U):=by simpa[wd] using o5 F f (λ _=>true) g
lemma wm{F:Fa n}{f:aG n->Te n}(a:i∈wd F f):∃ U∈F,f U=i:=by
 simpa[wd] using a
lemma wtF(F:Fa n)(f:aG n->Te n)(g:Te n->Ml)(t:Te n->Bool):
 tot ((wd F f).filter t) g=∑ U∈F with t (f U),g (f U):=by rw[bv];exact o5 ..
lemma cq(h:0<=q)(U:aG n):(cb q U).a<=q:=by
 simp only[cb,sb,eO (neg_nonpos.mpr h)];exact(rJ h).2
def cl(c:Mm)(H Z:Fa n)(R:aG n):=(O5 c H R).filter λ U=>hits H Z U<=1
lemma ci(i:U∈cl c H Z R):U.card=c:=(pm (fm (fm i).1).1).2
lemma LC(d:rep A v ((wd (cl c H Z R) (cb q)++wd (cl c H Z W) (cb q))++X))
 (nl:∀ i∈X,i.U.card≠c) (a:0<=q) (e:A=H∪Z):
 let f:=dgC A c;(rt v v f-tot v (λ i=>f i i))/2<=q^2*pV c H Z R W:=by
 intro f;have y(i):=d (f i) (λ j h=>bA λ w=>w.2.2 (w.1.symm ▸ h));have l(i):tot X (f i)=0:=tz0 λ j k=>by
   unfold f dgC;split;next w=>exact(nl j k (w.1 ▸ w.2.1)).elim
   rfl
 have m(U V:aG n):tot (wd (cl c H Z U) (cb q)) (f (cb q V))=
     if V∈cl c H Z U then f (cb q V) (cb q V) else 0:=by
   rw[wt];split
   next h=>exact iO V h λ i _ ne=>bA λ w=>ne w.1.symm
   next h=>exact gF λ i k=>by simp[f,dgC,show(cb q V).U≠(cb q i).U from(show V≠i by grind)]
 have z(U V:aG n):cl c H Z U∩cl c H Z V=cl c H Z (U∩V):=by
   ext;simp only[cl,O5,aR,ac,ah,gK];tauto
 have r:tot X (λ i=>tot v (f i))=0:=tz0 λ i k=>tz0 λ j _=>bA λ w=>nl i k w.2.1;have t:tot X (λ i=>f i i)=0:=tz0 λ i k=>bA λ w=>nl i k w.2.1;have one(U:aG n):
     ∑ V∈cl c H Z U,f (cb q V) (cb q V)<=q^2*∑ V∈cl c H Z U,p A {V}:=by
   rw[M4];apply aE;intro V _;unfold f dgC;split
   · rw[sq];exact aW (bk (cq a V) (cq a V) (cb q V).lo a) (pp ..).le
   exact mu0 (bH _) (pp ..).le
 rw[rt,d,d (λ i=>f i i)]
 · simp only[add,r,t,wt,hO]
   simp only[y,add,l,m,hO,aH,<-bv,eH,
     inter_self,z,cU W R]
   change _<=q^2*∑ V∈cl c H Z (R∩W),p (H∪Z) {V};rw[<-e];linarith only[one (R∩W)]
 · intro i hi;simp[f,dgC,hi]
 intro i hi;exact tz0 λ j _=>by simp[f,dgC,hi]
def N(n:Mm)(l:ℤ):=aV n^l
variable{a d e:ℤ}{y:Ml}
lemma np(h:bs n b x)(a:ℤ):0<N n a:=zpow_pos (by linarith[h.small.2.2.2]) _
lemma nm(h:bs n b x)(a d:ℤ):N n a*N n d=N n (a+d):=(zpow_add₀ (show aV n≠0 by linarith[h.small.2.2.2]) ..).symm
lemma nl(h:bs n b x)(l:a<=d):N n a<=N n d:=
 zpow_le_zpow_right₀ (by linarith[h.small.2.2.2]) l
lemma ng(h:bs n b x)(a d:ℤ)(l:a<d:=by omega):1000*N n a<=N n d:=by
 refine(aW h.small.2.2.2 (np h a).le).trans ?_;rw[<-show N n 1=aV n from zpow_one _];rw[nm h];exact nl h (by omega)
lemma na(h:bs n b x)(f:z<=N n a)(g:y<=N n d)(l:a<e:=by omega)(u:d<e:=by omega):
 z+y<=N n e:=by linarith only[f,g,ng h _ _ l,ng h _ _ u,np h e]
lemma nb(h:bs n b x)(f:z<=N n a)(g:y<=N n d)(p:0<=y)(l:a+d<=e:=by omega):
 z*y<=N n e:=(bk f g p (np h a).le).trans ((nm h a d).trans_le (nl h l))
lemma nt(h:bs n b x)(f:z<=N n a)(l:a+d<=e:=by omega):
 z*N n d<=N n e:=nb h f M9 (np h _).le l
lemma nn(n:Mm)(d:Mm):N n d=aV n^d:=zpow_natCast ..
lemma no(n:Mm):N n 0=1:=zpow_zero _
lemma n1(n:Mm):N n 1=aV n:=zpow_one _
lemma nM(n:Mm):N n 1000=n:=by rw[show(1000:ℤ)=↑(1000:Mm) by norm_num,nn,<-m7]
lemma ni(h:bs n b x)(d:Mm)(r:z*aV n^d<=y):
 z<=y*N n (-↑d):=by
 rw[N,zpow_neg,zpow_natCast,<-es,dC (jE (show 0<aV n by linarith[h.small.2.2.2]) _)]
 exact r
lemma nf(h:bs n b x)(l:z<=N n (-3)):z<=1/1000000:=by
 linarith only[l,ng h (-3) (-2),ng h (-2) (0),no n]
lemma kC(A:Fa n)(b:Mm)(i j:Te n):
 mF A b up i j<=jt A b i j:=by
 unfold mF;split
 · exact jx ..
 next ne=>
  cases up
  · simp only[Bool.false_eq_true,if_false];split;exact jx ..;exact M9
  simp only[if_true];by_cases a:ap0 A {i.U} j
  · rw[tj A _ _ (by rw[R5 a,dY];decide),ei]
    exact jx ..
  simp only[je,ne,a,false_and,false_or,if_false];apply bj _ (mu0 i.lo j.lo);exact(eD _ (xu ..)).trans (eD _ (mu0 (pp ..).le (pp ..).le))
lemma rc0(A:Fa n)(b:Mm)(h:(D A {i.U}∩D A {j.U}).card<=1):
 mF A b up i j=0:=by simp[mF,h,tj A _ _ h]
lemma ivc(A:Fa n)(U V:aG n): (D A {U}∩D A {V}).card<=(V∩U).card.choose 2:=by
 refine aM (aC (t:=aI (V∩U)) ?_) (e6 rfl).le;intro z i;simp only[sg,aY,ag,aR,aI,ah,gK] at i ⊢;tauto
variable{F:Fa n}{f:aG n->Te n}{t':Mm}
structure SO(A:Fa n)(b t:Mm)(F:Fa n)(f:aG n->Te n)
 (R:aG n) (q:Ml) (k M:Mm):Prop where
 hr:85*n<=100*R.card
 tb:t<=b
 bt:b<=t+1
 ht:2<=t
 sub:F⊆R.powersetCard t
 hp:∀ V∈F,p A {V}<=4*cx t
 qp:0<=q
 qs:q*aV n^k<=1
 kl:k<=800
 mw:q*nu R.card t<=aV n^(1000+M)
 em:M+k<=900
 eq:∀ V,(f V).U=V
 le:∀ V∈F,(f V).a<=q
lemma tailB(h:bs n b x)(a:SO A b t' F f R q k M)(l:i.U.card<=b):
 let J:=λ V:aG n=>(V∩i.U).card;let G:=F.filter λ V=>3<=J V∧J V<t'
 (∑ V∈G,sp A b i (f V))<=N n (-↑(990+k:Mm))∧
 (∑ V∈F with J V=2,sp A b i (f V))<=N n (-↑(990-M:Mm))∧
 (i.U.card<=t'->tot (wd F f) (mF A b up i)<=m A i*N n (-↑(990+k:Mm))):=by
 intro J G;have sub{B:Fa n}(s:B⊆F){d:Mm}
    (u:q*(∑ V∈B,p A ({i.U}∪{V}))*aV n^d<=p A {i.U}):
    (∑ V∈B,sp A b i (f V))<=N n (-↑d):=by
   apply eG _ (pp A {i.U});rw[M5,cY (N ..)];refine lt0 ?_ (ni h d u);rw[M4];apply aE;intro V t;unfold sp;rw[a.eq];split
   · rw[eL];exact mu0 a.qp (pp ..).le
   rw[bI _ (pp ..).ne'];exact aW (a.le V (s t)) (pp ..).le
 obtain⟨r,w⟩:=C7 h a.hr l a.tb a.bt a.ht a.sub a.hp a.qp a.qs a.kl a.mw a.em;have y:=sub (B:=G) (aJ ..) r;refine⟨y,sub (aJ ..) w,λ j=>?_⟩;rw[wt];refine lt0 ?_ (bj y (mx ..));rw[M4,bv];apply aE;intro V t;split
 · exact kC ..
 next e=>
  have v:V.card=t':=(pm (a.sub t)).2;unfold J at e;by_cases g:(V∩i.U).card<=2
  · apply gN;apply rc0
    rw[a.eq];exact(ivc ..).trans ((cH 2 g).trans (by decide))
  have d:V∩i.U=V:=aL aN (by omega)
  have o:V=i.U:=aL (inter_eq_left.mp d) (by omega)
  simp[mF,a.eq,o]
lemma LL(h:bs n b x)(a:SO A b t' F f R q k M)(l:i.U.card<=b)
 (y:-989<d) (u:t'≠b->2-(k:ℤ)<d)
 (s:(∑ V∈F with ¬ap0 A {i.U} (ban V)∧(V∩i.U).card=2,sp A b i (f V))<=N n e)
 (r:e<d):tot (wd F f) (sp A b i)<=N n d:=by
 let J:=λ V:aG n=>(V∩i.U).card;let L:=F.filter λ V=>3<=J V∧J V<t';let G:=F.filter λ V=>J V=t';have J4:(∑ V∈G,sp A b i (f V))<=N n (d-1):=by
   by_cases g:t'=b
   · refine lt0 (gN (gF ?_)) (np h _).le
     intro V j;obtain⟨m,v⟩:=fm j;have w:V.card=t':=(pm (a.sub m)).2;have t:V⊆i.U:=inter_eq_left.mp (aL aN (by unfold J at v;omega))
     have z:=aL t (by omega)
     exact aZ (.inl ⟨by rw[a.eq,z],by rw[<-z,w,g]⟩)
   have e:q<=N n (-↑k):=by simpa using ni h k a.qs
   have o:((b:Ml)*q)<=N n (d-1):=nb h (show(b:Ml)<=N n 1 by rw[n1];exact h.small.2.1)
      e a.qp (by have:=u g;omega)
   apply eG _ (pp A {i.U});refine lt0 ?_ (aW o (pp ..).le);rw[cY (b:Ml),aT,M5];refine lt0 ?_ (bj (I6 l a.bt (by have:=a.ht;have:=a.tb;omega) a.sub A) a.qp)
   rw[M4];apply aE;intro V j;unfold sp;rw[a.eq];split
   · rw[eL];exact mu0 a.qp (pp ..).le
   rw[bI _ (pp ..).ne'];exact aW (a.le V (fm j).1) (pp ..).le
 have w:=(tailB (up:=true) h a l).1;rw[wt];have z:=ng h (d-1) d;have k':=ng h (-↑(990+k:Mm)) d;refine lt0 ?_ (N1 (N1 w J4) s |>.trans (by linarith only[z,k',ng h _ _ r,np h d]))
 simp only[G,J,bv,<-aH];apply aE;intro V m;have v:V.card=t':=(pm (a.sub m)).2;have c:=(aC (show V∩i.U⊆V from aN));have p:=sx A b i (f V);by_cases t:ap0 A {i.U} (ban V)
 · have j:ap0 A {i.U} (f V):=by unfold ap0;rw[a.eq];exact t
   simp[sp,j]
 have t2:2<=(V∩i.U).card:=by
   obtain⟨e,l,u⟩:=S5 t;rw[sg] at l u;obtain⟨l,g⟩:=pm (aO l);rw[<-g];exact aC (subset_inter (pm (aO u)).1 l)
 simp only[t,not_false_eq_true,jF];split_ifs<;>first | omega | linarith only[p]
lemma sB(h:bs n b x)(a:SO A b t' F f R q k M)
 (y:-989<d:=by omega) (u:t'≠b->2-(k:ℤ)<d:=by omega) (r:-↑(990-M:Mm)<d:=by omega):sw A b (wd F f) (N n d):=by
 intro i l;refine LL h a l y u (lt0 (ao ?_ (λ _ _ _=>sx ..)) (tailB (up:=true) h a l).2.1) r;exact λ V m=>O7 ⟨(fm m).1,(fm m).2.2⟩
lemma dsB(h:bs n b x)(l:i.U.card<=b)(A:Fa n):
 ((D A {i.U}).card:Ml)<=N n 2:=by
 rw[sg];refine(P3 (aC (show aY A i.U⊆aI i.U from aO))).trans ?_;rw[e6 rfl];exact(d6 ((P3 l).trans h.small.2.1)).trans_eq (nn n 2).symm
lemma epB(h:bs n b x)(hb:3<=b)(g:Gd Z (aV n^2))
 (th:bS n b<=aV n^540/n) (s:F⊆to0 b H Z)
 (a:SO A b b F ban univ 1 0 M)
 (l:i.U.card<=b) (fr:D A {i.U}⊆aY (H∪Z) univ):
 tot (wd F ban) (sp A b i)<=N n (-900):=by
 rw[sg] at fr;have c:=dsB h l A;rw[sg,show N n 2=aV n^2 from nn n 2] at c;have np':(0:Ml)<n:=by linarith[(bw h).1]
 have tp:0<aV n:=by linarith[h.small.2.2.2]
 have e:8*((aY A i.U).card*(2*bS n b*(aV n^8/n)))<=N n (-910):=by
   have t:0<=bS n b:=by unfold bS nu d;positivity
   have a:=bk c (aW (bj th (by norm_num:(0:Ml)<=2)) (show 0<=aV n^8/n by positivity)) (by positivity) (by positivity)
   refine(bj a (by norm_num:(0:Ml)<=8)).trans ?_
   rw[<-nM n,<-show N n 2=aV n^2 from nn n 2,<-show N n 8=aV n^8 from nn n 8,<-show N n 540=aV n^540 from nn n 540,es,es,
     show(N n 1000)⁻¹=N n (-1000) from(zpow_neg ..).symm]
   linarith only[ng h (-1450) (-910),np h (-910),
    show N n 2*(N n 540*N n (-1000)*(N n 8*N n (-1000)))=N n (-1450) by
     simp only[nm h];rfl]
 refine LL (e:=-910) h a l (by decide) (by simp) ?_ (by decide)
 apply eG _ (pp A {i.U});rw[M5];refine lt0 (b:=∑ V∈F with ¬ap0 A {i.U} (ban V)∧(V∩i.U).card=2,p A ({i.U}∪{V})) (aE ?_) ((Kn h hb g fr s a.hp).trans ?_)
 · intro V m
   unfold sp;split
   · rw[eL];exact(pp ..).le
   rw[bI _ (pp ..).ne'];simp[ban]
 linarith only[aW e (pp A {i.U}).le]
lemma p1B(A S:Fa n):p A S<=1:=by unfold p cI pwr;exact div_le_self N9 (fW (by norm_num))
lemma LN(A:Fa n)(U V:aG n):p A ({U}∪{V})<=p A {U}:=by
 rw[p,p,e3];exact bV (by unfold pwr;positivity) (fT (by norm_num) (aC fK))
lemma jr(A:Fa n)(b:Mm)(i j:Te n):sp A b i j<=j.a:=by
 unfold sp;split;exact j.lo;exact(bW (pp ..)).mpr (bj (LN ..) j.lo)
variable{f':aG n->Ml}
lemma LO(h:bs n b x)(s:F⊆aY H univ)(e:H=A∨A=H∪Z)
 (l:∀ U,(sb f' U).a<=N n (-990)):
 sw A b (wd F (sb f')) (N n (-980)):=by
 intro i w;rw[wt];have y:∑ V∈F,sp A b i (sb f' V)<=∑ V∈D A {i.U},N n (-990):=by
   rw[<-sum_filter_of_ne (p:=λ V=>V∈D A {i.U})]
   · refine(aE (λ V _=>(jr ..).trans (l V))).trans (ao (λ V a=>(fm a).2) (λ _ _ _=>(np h _).le))
   intro V j u;have o:¬ap0 A {i.U} (sb f' V):=λ a=>u (by simp[sp,a])
   obtain⟨p,k,r⟩:=S5 o;have v:D A {V}⊆aY H V:=by rcases e with rfl|rfl;rw[sg];rw[n9];exact aO
   rw[<-eg.mp (nU (s j) ▸ v r : p∈({V}:Fa n))];exact k
 rw[M3,aD] at y;exact y.trans (nt h (dsB h w A))
lemma LP(h:bs n b x)(a:0<=q)(r:85*n<=100*R.card)(s:F⊆R.powersetCard c)
 (dz:((aA Z).card:Ml)<=2*n*aV n)(l:q*bS R.card c*n<=z):
 (∑ U∈F,q*cx c*hits H Z U)<=2*z*aV n:=by
 have w:4<=n:=by exact_mod_cast (bw h).1
 have dp:0<d R.card:=P7 (fF (by omega))
 have u:nX H Z R<=2*n*aV n:=(P3 (aC (aN.trans aO))).trans dz;refine lt0 (b:=q*∑ U∈R.powersetCard c,(hits H Z U:Ml)*cx c) ?_ ?_
 · rw[M4]
   exact(aE λ U _=>gN ((ik ..).trans (aT ..))).trans (ao s λ _ _ _=>by unfold cx;positivity)
 rw[<-xr _ _ _ _ dp];have g:=bj u (show 0<=q*bS R.card c by unfold bS nu d;positivity)
 unfold bS at g l;linarith only[g,aW l (show 0<=aV n by linarith[h.small.2.2.2])]
lemma LQ(h:bs n b x)(s:F⊆to0 b H Z)
 (th:bS n b<=aV n^540/n) (dz:((aA Z).card:Ml)<=2*n*aV n)
 (a:∀ V∈F,p A {V}<=4*cx b):
 wt0 A (wd F ban)<=N n 550:=by
 have u:F⊆(univ:aG n).powersetCard b:=λ V i=>(oi0 (fm (s i)).1).1;have z:=LP h (H:=H) (R:=univ) (q:=4) (z:=4*aV n^540) (by norm_num) (by rw[bB];omega) u dz (by
   rw[bB,aT];exact bj ((dC (by linarith[(bw h).1])).mp th) (by norm_num))
 simp only[wt0,wt,ban,N2];refine lt0 (aE ?_) (z.trans ?_)
 · intro V i
   exact(a V i).trans (gy (by have:=cE b;positivity) (by exact_mod_cast (fm (s i)).2))
 rw[show N n 550=aV n^550 from nn n 550];linarith only[a8 h.small.2.2.2 (by decide:541<550),show 0<=aV n^541 from iL (by linarith[h.small.2.2.2]) _]
lemma tW(a:hits H Z U=0):D (H∪Z) {U}=D H {U}:=by
 rw[n9,sg,cj];rw[aQ,rj,<-gx];exact a
lemma LR(a:hits H (P∪S) U<=1):p (H∪(P∪S)) {U}<=2*p H {U}:=by
 have l:=ow a 0;rw[kept,aZ (show c5 0 H P S (ban U)=true from decide_eq_true (.inl a))] at l;rw[l,p,sg];exact aW (by linarith[show(hits H (P∪S) U:Ml)<=1 by exact_mod_cast a]) (by unfold cI pwr;positivity)
lemma pCl(a:U∈cl c H (P∪S) R):p (H∪(P∪S)) {U}<=2*cx c:=by
 refine(LR (fm a).2).trans_eq ?_;rw[p,sg,aY,cj (fm (fm a).1).2,
    fS (ci a)]
lemma x7(h:bs n b x)(a:SO A b t' F f R q k M)
 (l:sh t' X):
 rt X (wd F f) (mF A b up)<=wt0 A X*N n (-↑(990+k:Mm)):=by
 change _<=tot X (m A)*_;rw[<-trt];exact tm λ i j=>(tailB h a ((l i j).trans a.tb)).2.2 (l i j)
lemma sW(a:SO A b t' F f R q k M):sh t' (wd F f):=by
 intro i l;obtain⟨U,m,rfl⟩:=wm l;rw[a.eq,(pm (a.sub m)).2]
lemma sa(l:sh b X)(r:sh b Y):sh b (X++Y):=λ i m=>(P4 m).elim (l i) (r i)
lemma sl(h:bs n b x)(l:sw A b X (N n a))(r:sw A b Y (N n d))
 (s:a<e:=by omega) (t:d<e:=by omega):sw A b (X++Y) (N n e):=by
 intro i m;rw[add];exact na h (l i m) (r i m) s t
lemma ra(v u g:WoDu n)(f:Te n->Te n->Ml):
 rt v (u++g) f=rt v u f+rt v g f:=by simp only[rt,add,ta]
lemma rb(v u g:WoDu n)(f:Te n->Te n->Ml):
 rt (v++u) g f=rt v g f+rt u g f:=add ..
lemma LS(X Y:WoDu n)(A:Fa n)(b:Mm)(up:Bool):
 rt X Y (mF A b up)<=rt X Y (jt A b):=tm λ _ _=>tm λ _ _=>kC ..
lemma cf(hb:4<=b)(e:Z=P∪S)
 (r:85*n<=100*R.card) (a:0<=q) (v:q*nu R.card (b-1)<=n) (s:q*aV n^800<=1):
 SO (H∪Z) b (b-1) (cl (b-1) H Z R) (cb q) R q 800 0:=by
 subst Z;refine⟨r,by omega,by omega,by omega,λ U i=>(fm (fm i).1).1,
   λ V m=>?_,a,s,by decide,v.trans_eq (m7 n),by decide,λ _=>rfl,λ V _=>cq a V⟩
 linarith only[pCl m,cE (b-1)]
def cw(b:Mm)(H Z:Fa n)(R:aG n)(q:Ml):=wd (cl (b-1) H Z R) (cb q)
def co(b:Mm)(H Z:Fa n):=cold H Z (eF b H)
lemma Kq(h:bs n b x)(hb:4<=b)(e:Z=P∪S)(r:85*n<=100*R.card)
 (a:0<=q)
 (z:q*bS R.card (b-1)*n<=10*aV n)
 (dz:((aA Z).card:Ml)<=2*n*aV n)
 (o:sw (H∪Z) b (wd (co b H Z) ban) (N n (-460))):
 let A:=H∪Z;let C:=cw b H Z R q
 wt0 A C<=2*q*nu R.card (b-1)∧
 rt C (wd (co b H Z) ban) (mF A b true)<=q*cr0 b H Z R+N n (-100):=by
 subst Z;intro A C;let Z:=P∪S;let c:=b-1;let F:=cl c H Z R;have l:F⊆R.powersetCard c:=λ _ j=>(fm (fm j).1).1;have cm (U)(i:U∈F):m A (cb q U)<=2*q*cx c:=by
   have t:=bk (cq a U) (pCl i) (pp ..).le a;exact t.trans_eq (by ring)
 constructor
 · unfold C;rw[wt0,cw,wt]
   refine(aE λ U j=>cm U j).trans ?_;rw[M3,aD];refine(aW (P3 ((aC l).trans_eq (aP ..))) (by have:=cE c;positivity)).trans_eq ?_
   unfold nu cx c;ring
 let O:=wd (co b H Z) ban;have coldB (U)(i:U∈F)(t:hits H Z U=0):
    tot O (mF A b true (cb q U))<=q*∑ V∈co b H Z,residual H U V:=by
   rw[M4,wt];apply aE;intro V j;have f:residual A U V=residual H U V:=by
     simp only[A,residual,rf,p,e3,ban];rw[tW (show hits H (P∪S) U=0 from t),tW (show hits H (P∪S) V=0 from(fm j).2)]
   simp only[mF,if_true,ban,N5,show(cb q U).U=U from rfl,f];split
   · exact mu0 a (wH ..)
   exact aW (cq a U) (wH ..)
 have w:∑ U∈F,(2*q*cx c*hits H Z U)*N n (-460)<=N n (-100):=by
   rw[<-M5];refine nt h (a:=4) ?_;have u:=LP h (H:=H) (q:=2*q) (z:=20*aV n) (by positivity) r l dz (by unfold c;linarith only[z])
   rw[show N n 4=aV n^4 from nn n 4];linarith only[u,a8 h.small.2.2.2 (by decide:2<4),bH (aV n)]
 unfold C;rw[rt,cw,wt,cr0];have y:F.filter (λ U=>hits H Z U=0)=cold H Z (O5 c H R):=by
   ext;simp[F,cl,cold];omega
 refine lt0 ?_ (N1 M9 w);change _<=q*(∑ U∈cold H Z (O5 c H R),∑ V∈co b H Z,residual H U V)+_;rw[<-y,M4,bv,<-aH];apply aE;intro U i;split
 next t=>simpa[t] using coldB U i t
 next t=>
   rw[ir];have k:tot O (mF A b true (cb q U))<=m A (cb q U)*N n (-460):=by
     refine lt0 (tm λ j _=>kC ..) ?_;unfold jt;rw[tl];exact bj (o _ (by change U.card<=b;rw[ci i];omega)) (mx ..)
   refine k.trans (aW ?_ (np h _).le);have y:(1:Ml)<=hits H Z U:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr t
   exact(cm U i).trans (gy (by have:=cE c;positivity) y)
def ex(b:Mm)(H Z:Fa n):=cold H Z (iA b H)
lemma fw(m:V∈fans c H P S):
 ∃ U∈pool c H P S,∃ v:Fin n,v∉U∧V=insert v U∧
   M8 (aI V) (aA H)∧D (H∪(P∪S)) {V}=jN U v:=by
 obtain⟨U,i,w⟩:=Q8 m;obtain⟨v,j,rfl⟩:=Q0 w;obtain⟨_,l,d⟩:=fm j;rw[iu] at d;obtain⟨_,g,s,_⟩:=poolInfo i;have t:aI (insert v U)=aI U∪jN U v:=(union_sdiff_of_subset (bD (fC ..))).symm;refine⟨_,i,_,l,rfl,by rw[t];exact disjoint_union_left.mpr ⟨g,(eQ.mp d).1⟩,?_⟩
 rw[sg,aY,iu,t];ext z;have w:=@s z;have q:z∈jN U v->z∉aA H∪aA (P∪S):=λ h=>Q6 d h;simp only[ag,bF] at q ⊢;tauto
lemma fv(m:V∈fans (b-1) H P S)(hb:4<=b):
 V.card=b∧p (H∪(P∪S)) {V}=1/pwr (b-1):=by
 obtain⟨U,i,v,l,rfl,_,d⟩:=fw m;have a:=(poolInfo i).1;have e:(insert v U).card=b:=by rw[dR l];omega
 refine⟨e,?_⟩;rw[p,d,cI,jN,dV (show aI U⊆aI (insert v U) from bD (fC ..)),
    e6 a,e6 e,show b.choose 2=((b-1)+1).choose 2 by congr 1;omega]
 simp[fZ]
lemma fs(u:U∈fans c H P S)(v:V∈fans c H P S)(d:U≠V)
 (p:ev P) (s:ev S):
 let A:=H∪(P∪S);(D A {U}∩D A {V}).card<=3:=by
 intro A;obtain⟨B,i,w,hw,rfl,_,y⟩:=fw u;obtain⟨C,j,z,hz,rfl,_,x⟩:=fw v;by_cases l:B=C
 · subst C
   have r:w≠z:=by grind
   rw[y,x];refine aM (b:=1) (iQ.mpr ?_) (by decide)
   intro e a f g;have k(e:aG n)(a:e∈jN B w∩jN B z):{w,z}=e:=by
     obtain⟨a,t⟩:=Q2 a;have m:=(pm (dm a).1).2;apply aL _ (by rw[m,kZ r])
     exact iH (pE hw a).1 (S6 (pE hz t).1)
   exact(k e a).symm.trans (k f g)
 have f:M8 (aI B) (aI C):=by
   rcases S1 i with i|i<;>rcases S1 j with j|j
   · exact pC p (fm i).1 (fm j).1 l
   · exact pD i j
   · exact(pD j i).symm
   exact pC s (fm i).1 (fm j).1 l
 have t:(C∩B).card<=1:=by
   by_contra! e;obtain⟨z,h⟩:=P8 (show 0<(aI (C∩B)).card by
      rw[aI,aP];exact fF e)
   exact Q6 f (bD cO h) (bD aN h)
 have g:insert z C∩insert w B⊆insert z (insert w (C∩B)):=by intro e;simp;tauto
 exact(ivc ..).trans ((cH 2 ((aC g).trans (show(insert z (insert w (C∩B))).card<=3 by
     have:=card_insert_le z (insert w (C∩B));have:=card_insert_le w (C∩B);omega))).trans (by decide))
lemma I7(h:bs n b x)(ap:iU b H P)(as':iU b H S):
 let Z:=P∪S;let A:=H∪Z
 rt (wd (fans (b-1) H P S) ban) (wd (ex b H Z) ban) (jt A b)<=2*bE n (-1/10):=by
 intro Z A;let B:=stars (b-1) H P∪stars (b-1) H S;let g:=λ t:aG n×Fin n=>insert t.2 t.1;let y:=λ t:aG n×Fin n=>∑ U∈iA b H with ¬M8 (aY H U) (jN t.1 t.2),
    cI (aY H U∪jN t.1 t.2)
 have yp (t):0<=y t:=M6 λ _ _=>by unfold cI pwr;positivity
 have z:∑ t∈B,y t<=2*bE n (-1/10):=by
   rw[lE];refine lt0 ?_ (N1 ap.2.2.2 as'.2.2.2);exact(bJ (M6 λ _ _=>yp _)).trans_eq fP
 rw[rt,wt];have u:∀ V∈fans (b-1) H P S,∃ t∈B,g t=V∧D A {V}=jN t.1 t.2:=by
   intro V v;obtain⟨U,i,w,m,rfl,j,r⟩:=fw v;refine⟨(U,w),S2 ?_,rfl,r⟩;rcases S1 i with i|i
   · exact .inl (O7 ⟨S8 ⟨(fm i).1,hR _⟩,(fm i).2.1,m,j⟩)
   exact .inr (O7 ⟨S8 ⟨(fm i).1,hR _⟩,(fm i).2.1,m,j⟩)
 have : Nonempty (Fin n):=⟨⟨0,by exact_mod_cast (show(0:Ml)<n by linarith[(bw h).1])⟩⟩
 choose! t ht he hd using u
 refine lt0 ?_ ((ao (show(fans (b-1) H P S).image t⊆B from image_subset_iff.mpr ht) (λ _ _ _=>yp _)).trans z);rw[gV (by intro V a W b e;exact(he V a).symm.trans ((bZ g e).trans (he W b)))]
 apply aE;intro V a;rw[wt];dsimp only[y];rw[bv];refine lt0 ?_ (ao (show ex b H Z⊆iA b H from aJ ..) (λ _ _ _=>by unfold cI pwr;split<;>positivity))
 apply aE;intro U i;have m:D A {U}=aY H U:=(tW (fm i).2).trans (sg ..);simp only[je,ban,ap0,p,e3,hd V a,m,N2];rw[union_comm];split_ifs<;>first | exact M9 | (unfold cI pwr;positivity) | (exfalso;grind)
lemma I8(h:bs n b x):1/pwr (b-1)<=N n (-1990):=by
 have w:=(bw h).2.2.2.2.2.1;have r:(0:Ml)<n:=by linarith[(bw h).1]
 apply eG _ (jE r 2);refine(bj w (by unfold pwr;positivity)).trans ?_
 rw[show 1/pwr (b-1)*(2*aV n^2*pwr (b-1))=2*aV n^2 by unfold pwr;field_simp,
    <-nM n,sq (N ..),nm h,nm h,<-show N n 2=aV n^2 from nn n 2]
 linarith only[ng h _ _ (by decide:(2:ℤ)< -1990+(1000+1000)),np h 2]
lemma Mi(h:bs n b x)(hb:4<=b)(dp:ev P)(ds:ev S)
 (ap:iU b H P) (as':iU b H S):
 let Z:=P∪S;let A:=H∪Z;let I:=wd (fans (b-1) H P S) ban
 wt0 A I<=N n 20∧rt I (I++wd (ex b H Z) ban) (jt A b)<=N n (-5):=by
 intro Z A I;let F:=fans (b-1) H P S;have o(e:aG n):((F.filter λ U=>e∈D A {U}).card:Ml)<=4:=by
   by_cases k:e∈aY A univ
   · exact_mod_cast (aC (show F.filter (λ U=>e∈D A {U})⊆F.filter (λ U=>e⊆U) from
       λ _ l=>O7 ⟨(fm l).1,(pm (dm (sg .. ▸ (fm l).2 : e∈aY A _)).1).1⟩)).trans (wF dp ds k (b-1))
   have y:F.filter (λ U=>e∈D A {U})=∅:=by
     apply eq_empty_iff_forall_notMem.mpr;intro U j;have m:=(fm j).2;rw[sg] at m;exact k (P1 ⟨bD (bT _) (dm m).1,(dm m).2⟩)
   simp[y]
 have d(Y:Fa n):∑ V∈F,((Y∩D A {V}).card:Ml)<=Y.card*4:=by
   simp only[<-eH,<-jM];rw[fE,<-aD,<-M3];exact aE λ e _=>by simpa using o e
 have g:wt0 A I<=N n 20:=by
   have k:((F.card):Ml)<=4*(n:Ml)^2:=by
     refine lt0 (b:=∑ _∈F,(1:Ml)) (by simp) ?_
     refine lt0 (aE ?_) ((d (aI univ)).trans ?_)
     · intro V l
       have j:(D A {V}).Nonempty:=by
         by_contra! t;have e:=(fv l hb).2;have y:=I8 h;change p A {V}=_ at e;rw[<-e,p,t] at y;norm_num[cI,pwr] at y;linarith only[ng h (-1990) (0),no n,y]
       have s:D A {V}⊆aI univ:=aO.trans (cR _);rw[T8 s];exact_mod_cast P9 j
     rw[aI,aP,bB,cY];exact bj (by exact_mod_cast fd n 2) (by norm_num)
   rw[wt0,wt];refine lt0 (b:=∑ _∈F,N n (-1990)) (aE λ V l=>?_) ?_
   · simp only[ban,N2];exact(fv l hb).2.trans_le (I8 h)
   rw[M3,aD];refine(aW k (np h _).le).trans ?_;rw[<-nM n,sq,aT,nm h,nm h];linarith only[ng h (1000+1000+ -1990) (20),np h (1000+1000+ -1990)]
 refine⟨g,?_⟩;have r:rt I I (jt A b)<=wt0 A I*N n (-1900):=by
   change _<=tot I (m A)*_;rw[<-trt];apply tm;intro i m';obtain⟨U,l,rfl⟩:=wm m';unfold jt;rw[tl];apply bj _ (mx ..);rw[wt];refine lt0 (b:=∑ V∈F,(8*N n (-1990))*((D A {U}∩D A {V}).card:Ml)) (aE ?_) ?_
   · intro V w
     have t:=np h (-1990);unfold sp;split
     · positivity
     next a=>
      let j:=(D A {U}∩D A {V}).card;have pj:1<=(j:Ml):=by exact_mod_cast P9 (eM.mp (not_or.mp a).2)
      have y:=fs l w (λ e=>a (.inl ⟨e,(fv l hb).1⟩)) dp ds;have z:p A ({U}∪{V})=2^j*(p A {U}*p A {V}):=by
        rw[p,p,p,e3];unfold cI pwr j;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
      simp only[ban,N2,z];rw[dZ,mul_div_cancel_left₀ _ (pp ..).ne'];exact(bk (show(2:Ml)^j<=8 from(fT (by norm_num) y).trans (by norm_num))
         ((fv w hb).2.trans_le (I8 h)) (pp ..).le (by norm_num)).trans (gy (by positivity) pj)
   rw[<-M4];have t:=dsB h (show(ban U).U.card<=b from(fv l hb).1.le) A;have u:=bj ((d (D A {U})).trans (aW t (by norm_num))) (show 0<=8*N n (-1990) from mu0 (by norm_num) (np h _).le)
   refine u.trans ?_;linarith only[ng h (-1990+2) (-1900),nm h (-1990) 2,np h (-1900)]
 rw[ra];have y:=I7 h ap as';have t:bE n (-1/10)<=N n (-100):=by
   have f:=tq h 100;norm_num at f;norm_num;simpa using ni h 100 f.le
 exact na h (r.trans (nt (e:=-10) h g))
   (y.trans (show 2*bE n (-1/10)<=N n (-10) by linarith only[t,ng h (-100) (-10),np h (-10)]))
def fb(b:Mm)(H Z:Fa n):=(to0 b H Z).filter λ U=>hits H Z U<=1
def bi(H Z:Fa n):=aY H univ\D H Z
lemma br(H Z:Fa n):D H Z⊆aY H univ:=λ _ i=>
 P1 ⟨cR _ (dm i).1,(dm i).2⟩
lemma vE(b:Mm)(H Z:Fa n)(f:aG n->Ml)(l:Te n->Ml):
 tot (a7 H Z (b9 b H Z f)) l=tot (wd (D H Z) (sb f)++wd (to0 b H Z) ban) l:=by
 have r:(aY H univ).filter (λ e=>decide (¬ap0 H Z (sb f e)))=D H Z:=by
   ext e;simp only[ac,decide_eq_true_eq];exact⟨λ m=>(uQ H Z e m.1).1.mp m.2,λ i=>⟨br H Z i,(uQ H Z e (br H Z i)).1.mpr i⟩⟩
 change tot (a7 H Z (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban)) l=_;simp only[a7,dB,add,wtF,r,wt];rw[<-tg,bv,bv];simp only[decide_eq_true_eq,hot,ban]
lemma C8(H Z:Fa n)(v:WoDu n)(l:Te n->Ml):
 tot (a7 H Z v++f5 H Z v) l=tot v l:=by
 induction v with
 | nil=>rfl
 | cons i v ih=>by_cases d:ap0 H Z i<;>simp[a7,f5,d,cons,add] at ih ⊢<;>linarith
lemma LU(b:Mm)(H Z:Fa n)(f:aG n->Ml)(l:Te n->Ml):
 tot (f5 H Z (b9 b H Z f)) l=
 tot (wd (bi H Z) (sb f)++wd (co b H Z) ban++wd (ex b H Z) ban) l:=by
 have y:=C8 H Z (b9 b H Z f) l;rw[add,vE,b9] at y;have z:ex b H Z=iA b H\exc b H Z:=by
   ext U;simp only[ex,cold,exc,ac,ag,hits,<-rj,gx,
    <-aQ];tauto
 have t:co b H Z=eF b H\to0 b H Z:=by ext;simp only[co,cold,to0,ac,ag,not_and];grind
 change _=tot (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban) l at y;simp only[add,wt,bi,z,t] at y ⊢;unfold b9;let F:=λ U=>l (ban U);have h:iA b H⊆gY b H:=aJ ..;have i:exc b H Z⊆iA b H:=aJ ..;have k:to0 b H Z⊆eF b H:=aJ ..;have j:=io (f:=F) h;have w:=io (f:=F) k;unfold eF at w;unfold eF;linarith only[y,j,w,io (f:=F) i,io (f:=F) (i.trans h),
    io (f:=λ U=>l (sb f U)) (br H Z)]
lemma Kr(hb:4<=b)(R W:aG n)(q:Ml)(H P S:Fa n)(f:aG n->Ml):
 let Z:=P∪S;let c:=b-1;let C:=cw b H Z R q++cw b H Z W q
 rep (H∪Z) ((pT c H R W q++a7 H Z (b9 b H Z f)).filter (c5 c H P S))
   (C++(wd (fb b H Z) ban++wd (fans c H P S) ban)):=by
 intro Z c C l p;let F:=λ i=>if c5 c H P S i then l i else 0;have y(v:WoDu n):tot (v.filter (c5 c H P S)) l=tot v F:=by
   induction v with
   | nil=>rfl
   | cons i v ih=>cases e:c5 c H P S i<;>simp[cons,e,F] at ih ⊢<;>assumption
 have u(V:aG n):tot (wd (O5 c H V) (cb q)) F=tot (cw b H Z V q) l:=by
   rw[wt,cw,wt,cl,bv];apply aX rfl;intro U i;have w:U.card=c:=(pm (fm i).1).2;change (if c5 c H P S (ban U) then l (cb q U) else 0)=_;split
   next t=>
     rcases rN t with h|h|h
     · rw[aZ h]
     · have e:D (H∪Z) {U}=∅:=by
         rw[sg,aY,eE,iu];exact(poolInfo h.2).2.2.1.trans gP
       simp[p (cb q U) e]
     · omega
   next t=>rw[bA λ(a:hits H Z U<=1)=>t (decide_eq_true (.inl a))]
 have z:tot (wd (D H Z) (sb f)) F=0:=by
   rw[wt];apply gF;intro U i;have e:D (H∪Z) {U}=∅:=by
     rw[n9,nU (br H Z i),eE];exact S6 i
   simp[F,p (sb f U) e]
 let T:=to0 b H Z;have w:fans c H P S⊆T:=by
   intro V m;have j:=pR m (by unfold c;omega) (by unfold c;omega:c+1=b)
   exact O7 ⟨j.1,by exact Nat.zero_lt_of_lt j.2.1⟩
 have a:tot (wd T ban) F=tot (wd (fb b H Z) ban) l+tot (wd (fans c H P S) ban) l:=by
   have zz:T.filter (λ V=>V∈fans c H P S)=fans c H P S:=by rw[eH,T8 w]
   rw[wt,wt,wt,fb,bv,<-zz,bv,<-aH];apply aX rfl;intro U i;have v:U.card=b:=(pm (oi0 (fm i).1).1).2;by_cases h:U∈fans c H P S
   · have j:=pR h (by unfold c;omega) (by unfold c;omega:c+1=b)
     have k:c5 c H P S (ban U)=true:=by
       by_contra d;have t:=j.2.2;rw[kept,bA d] at t;exact(by unfold pwr;positivity:0<1/pwr c).ne t
     simp[F,h,k,not_le.mpr j.2.1,Z]
   have iff:c5 c H P S (ban U)=true↔hits H Z U<=1:=by
     refine⟨λ a=>?_,λ a=>decide_eq_true (.inl a)⟩;rcases rN a with t|t|t
     · exact t
     · unfold c at t;omega
     exact(h t.2).elim
   simp[F,iff,h]
 rw[y,add,vE,add,z,ir];change tot (wd (O5 c H R) (cb q)++wd (O5 c H W) (cb q)) F+tot (wd T ban) F=_;rw[add,u,u,a,add,add,add]
lemma pc(hb:4<=b)(H Z:Fa n)(f:aG n->Ml)(q:Ml)(R W:aG n)
 (s:Te n->Bool):
 let v:=b9 b H Z f;let u:=f5 H Z v;let m:=a7 H Z v;let C:=pT (b-1) H R W q
 (∀ i∈v,i.U.card≠b-1)∧uF b (m++u)∧uF b ((C++m).filter s++u):=by
 intro v u m C;have l(U:aG n):tot (m++u) (sa0 U)<=1:=by
   rw[C8];change tot (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban) _<=_;rw[add,wd,wd,tst (f:=sb f) (λ _=>rfl),tst (f:=ban) (λ _=>rfl)];split_ifs<;>try norm_num
   next h j=>
     have:=(pm (dm h).1).2;have:=(pm (dm (dm j).1).1).2;omega
 refine⟨λ i h=>?_,uq λ U _=>l U,uq λ U d=>?_⟩
 · rcases P4 h with j|j
   · obtain⟨V,l,rfl⟩:=wm (show i∈wd (aY H univ) (sb f) from j)
     exact ne_of_lt ((pm (dm l).1).2.trans_lt (by omega))
   obtain⟨V,l,rfl⟩:=wm (show i∈wd (gY b H\exc b H Z) ban from j);exact ne_of_gt ((show b-1<b by omega).trans_eq (pm (dm (dm l).1).1).2.symm)
 have y:tot C (sa0 U)=0:=by
   have w(V:aG n):tot (wd (O5 (b-1) H V) (cb q)) (sa0 U)=0:=by
     rw[wd,tst (f:=cb q) (λ _=>rfl)];exact bA λ j=>d (pm (fm j).1).2
   exact(add (wd (O5 (b-1) H R) (cb q)) (wd (O5 (b-1) H W) (cb q)) (sa0 U)).trans (by rw[w R,w W,hO])
 refine lt0 ?_ (l U);rw[add,add];apply O2;have t(v:WoDu n):tot (v.filter s) (sa0 U)<=tot v (sa0 U):=by
   induction v with
   | nil=>exact M9
   | cons i v ih=>cases e:s i<;>simp[e,cons]<;>linarith only[ih,sm U i]
 simpa only[add,y,ir] using t (C++m)
lemma Mj(h:bs n b x)(l:sh b X)
 (c:∀ i∈X,m A i<=N n (-900)):
 tot X (si A false)<=wt0 A X*N n (-890):=by
 change _<=tot X (m A)*_;rw[<-trt];apply tm;intro i j
 have k:((D A {i.U}).card:Ml)*m A i<=N n (-890):=
    nb h (dsB h (l i j) A) (c i j) (mx ..)
 have d:=ng h (-900) (-890);have w:=c i j;have m0:=mx A i;simp only[si,Bool.false_eq_true,if_false,rf,inter_self];unfold m at k w m0 ⊢;linarith only[aW k m0,aW d m0,aW w m0,mu0 m0 (np h (-890)).le]
lemma C9(hb:4<=b)(q:nu n b<=aV n^(1000+M))(r:M<=510)
 (a:F⊆eF b H) (s:∀ V∈F,p A {V}<=4*cx b):
 SO A b b F ban univ 1 0 M:=
 ⟨by rw[bB];omega,M9,by omega,by omega,λ V i=>(oi0 (a i)).1,s,
 N9,by simp,by decide,by rwa[bB,N2],by omega,λ _=>rfl,λ _ _=>M9⟩
lemma bz(b:Mm)(s:F⊆aY H univ)(X:WoDu n)(A:Fa n)
 (up:Bool) (f:aG n->Ml):
 rt X (wd F (sb f)) (mF A b up)=0:=by
 apply tz0;intro i _;rw[wt];apply gF;intro V j;apply rc0;have w:=(pm (dm (s j)).1).2;exact(ivc ..).trans ((cH 2 ((aC aN).trans w.le)).trans (by decide))
lemma D0{F:Fa n}(h:F⊆aY H univ)(hb:4<=b):sh b (wd F (sb f')):=by
 intro i t;obtain⟨V,j,rfl⟩:=wm t;exact(pm (dm (h j)).1).2.trans_le (by omega)
set_option maxHeartbeats 2800000 in
lemma LV(h:bs n b x)(hb:4<=b)(mo:M<=510)(mn:460<=M)
 (nu':nu n b<=aV n^(1000+M)) (loc:LocalB b (x-1) H)
 (th:bS n b<=aV n^540/n) (dz:((aA Z).card:Ml)<=2*n*aV n) (gz:Gd Z (aV n^2))
 (l:∀ U,(sb f' U).a<=N n (-990))
 (eu:∀ i∈u,i.U.card≠b-1)
 (ur:∀ f,tot u f=tot (wd (bi H Z) (sb f')++wd (co b H Z) ban++wd (ex b H Z) ban) f)
 (ae:H=A∨A=H∪Z)
 (un:uF b (v++u))
 (su:F⊆to0 b H Z) (hp:∀ V∈F,p A {V}<=4*cx b)
 {B:Fa n} (db:B⊆D H Z)
 {C:WoDu n} (sc:sh (b-1) C) (zc:sw A b C (N n (-780)))
 (wc:wt0 A C<=N n (1940-2*M)) (cc:rt C C (mF A b up)<=N n (-4))
 {x':Ml} (oc:rt C (wd (co b H Z) ban) (mF A b up)<=x' + N n (-4))
 (ic:sh b I) (wi:wt0 A I<=N n 20)
 (ie:rt I (I++wd (ex b H Z) ban) (jt A b)<=N n (-5))
 (pl:up=false->C=[]∧I=[]∧∀ f,tot v f=tot (wd B (sb f')++wd F ban) f)
 (d:rep A v ((C++(wd B (sb f')++wd F ban))++I))
 (dg:(rt v v (dgC A (b-1))-tot v (λ i=>dgC A (b-1) i i))/2<=y):
 og A u v up<=x'+y+1/4000:=by
 let D':=wd B (sb f');let L:=D'++wd F ban;let X:=C++L;let O:=wd (co b H Z) ban;let T:=wd (bi H Z) (sb f');let Y:=X++(T++O);let J:=wd (ex b H Z) ban;let E:=I++J;let g:=v++u;let z:=(M:ℤ)-980;have e:rep A g (Y++E):=by
   intro f a;rw[add,d f a,ur];simp only[Y,X,E,L,D',O,T,J,add];ring
 have old(V:aG n)(j:hits H Z V=0):p A {V}=cI (aY H V):=by
   unfold p;rcases ae with rfl|rfl
   · rw[sg]
   rw[tW j,sg]
 have o:=C9 hb nu' mo (H:=H) (A:=A) (F:=co b H Z) (aJ ..) (by
    intro V i;rw[old _ (fm i).2];linarith only[(oi0 (fm i).1).2,cE b])
 have a:=C9 hb nu' mo (H:=H) (λ V j=>(fm (su j)).1) hp;have w:=db.trans (br H Z);have ll:sh b L:=sa (D0 w hb) (sW a);have lx:sh b X:=sa (λ i j=>(sc i j).trans (cJ ..)) ll;have ly:sh b Y:=sa lx (sa (D0 (aO (s:=aY H univ)) hb) (sW o));have jj:sh b J:=by
   intro i j;obtain⟨V,m,rfl⟩:=wm j;exact(pm (dm (fm (fm m).1).1).1).2.le
 have lj:sh b E:=sa ic jj;have ls:sw A b L (N n (z-2)):=sl h (LO h w ae l) (sB (d:=z-4) h a);have xs:sw A b X (N n (z-1)):=sl h zc ls;have ys:sw A b Y (N n z):=sl h xs (sl (e:=z-1) h (LO h aO ae l) (sB (d:=z-4) h o));have xz:sw A b X (N n z):=λ i j=>(xs i j).trans (nl h (by omega))
 have wn:wt0 A D'<=N n 20:=by
   rw[wt0,wt];refine lt0 (b:=∑ _∈B,N n (-990)) (aE ?_) ?_
   · intro V _
     exact(eT (sb f' V).lo (p1B ..)).trans (l V)
   rw[M3,aD];have r:=(P3 (aC (db.trans (show D H Z⊆aA Z from aO)))).trans dz;rw[<-nM n,<-n1 n,aT,nm h] at r;exact nt h (r.trans (show 2*N n (1000+1)<=N n 1002 by
     linarith only[ng h (1000+1) (1002),np h (1000+1)]))
 have wl:wt0 A L<=N n 551:=by rw[oT];exact na h wn (LQ h su th dz hp)
 have wx:wt0 A X<=N n (-2*z-10):=by rw[oT];exact na h wc wl
 have wj:wt0 A J<=N n 560:=by
   rw[wt0,wt];refine lt0 (b:=∑ U∈iA b H,cI (aY H U)) ?_ (loc.2.trans_eq ?_)
   · refine lt0 ?_ (ao (show ex b H Z⊆iA b H from aJ ..)
       λ _ _ _=>by unfold cI pwr;positivity)
     apply aE;intro V j;simp only[ban,N2,old V (fm j).2,le_refl]
   rw[show N n 560=aV n^560 from nn n 560,cW];norm_num
 have we:wt0 A E<=N n 561:=by rw[oT];exact na h wi wj
 have xe:rt X E (jt A b)<=N n (-10):=by
   rw[rev,rb];refine na h ((spd xz ic).trans (nt (e:=-100) h wi)) (lt0 (b:=wt0 A J*N n (-700)) ?_ (nt (e:=-100) h wj));change _<=tot J (m A)*_;rw[<-trt];apply tm;intro i t;have k:=jj i t;obtain⟨V,j,rfl⟩:=wm t;have f:D A {V}=aY H V:=by
     rcases ae with rfl|rfl
     · rw[sg]
     rw[tW (fm j).2,sg]
   have fr:aY H V⊆aY (H∪Z) univ:=by
     rw[<-sg,<-tW (fm j).2,sg];exact dk (bD (bT _)) (Subset.refl _)
   have g:tot D' (sp A b (ban V))=0:=by
     rw[wt];apply gF;intro U l;have r:D A {U}⊆D H Z:=by
       have w':D A {U}⊆aY H U:=by rcases ae with rfl|rfl;rw[sg];rw[n9];exact aO
       rw[nU (w l)] at w';exact w'.trans (S6 (db l))
     have t:ap0 A {V} (sb f' U):=by
       rw[ap0,f];exact Q7 λ e h t=>(dm (vy (fr h)).2).2 (dm (r t)).1
     simp[sp,ban,t]
   unfold jt;rw[tl];apply bj _ (mx ..);rw[add,add,g,ir];exact na h (zc _ k) (epB h (by omega) gz th su a k (by change D A {V}⊆_;rwa[f]))
 have mf:rt X Y (mF A b up)<=x'+6/1000000:=by
   have a1:=nf h ((x7 (up:=up) h a ll).trans (nt h wl));have a2:=nf h ((x7 (up:=up) h o ll).trans (nt h wl));have a3:=nf h ((spd zc ll).trans (nt h wl));have a4:=nf h (cc.trans (nl h (by decide)))
   have c1:rt L C (mF A b up)<=1/1000000:=(LS ..).trans a3;have c2:rt C L (mF A b up)<=1/1000000:=(LS ..).trans ((rev ..).trans_le a3);have a5:=nf h (nl h (by decide:(-4:ℤ)<= -3))
   rw[show Y=X++(T++O) from rfl,ra,ra X T,
     show rt X T (mF A b up)=0 from bz b aO X A up f']
   have k:rt L L (mF A b up)=rt L (wd F ban) (mF A b up):=by
     rw[ra L D',show rt L D' (mF A b up)=0 from bz b w L A up f',ir]
   rw[show X=C++L from rfl,rb,rb C L O,ra C,ra L,k];unfold O;linarith only[a1,a2,a4,a5,c1,c2,oc]
 have sb':tot v (si A up)<=2/1000000:=by
   cases up
   · obtain⟨rfl,rfl,vr⟩:=pl rfl
     have mu (i)(m':i∈X):m A i<=N n (-900):=by
       rcases P4 (show i∈L from m') with t|t
       · obtain⟨V,j,rfl⟩:=wm t
         exact(eT (sb f' V).lo (p1B ..)).trans ((l V).trans (nl h (by decide)))
       obtain⟨V,j,rfl⟩:=wm t;simp only[m,ban,N2];have w:cx b<=1/pwr (b-1):=by
         rw[uO];exact bV (by unfold pwr;positivity) (fT (by norm_num) (by
            have e:=fZ (b-1) 1;rw[jT,show(b-1).succ=b by omega] at e;exact(Nat.le_add_right ..).trans e.ge))
       linarith only[w,hp V j,I8 h,ng h (-1990) (-900),np h (-900)]
     have o:=Mj h lx mu;rw[vr];change wt0 A X<=_ at wl;exact o.trans (by linarith only[nf h (nt (d:=-890) h wl)])
   have z0:tot v (si A true)=0:=tz0 λ i _=>by rfl
   rw[z0];norm_num
 have r:=Ko (by omega) un (λ i t=>P5 (.inl t)) d e ys lx ic lj xz ly (np h z).le up
 have aa:=nf h (nt (d:=z) h (nt (d:=z) h wx M9));have bb:=nf h (nt (d:=z) h (nt (d:=z) h we M9));have dd:=nf h (nt (d:=z) h wi);have m':=K9 un eu A up;dsimp only[g,E] at *;linarith only[m',r,mf,dg,aa,bb,dd,sb',nf h (xe.trans (nl h (by decide))),
   nf h (ie.trans (nl h (by decide)))]
set_option maxHeartbeats 5000000 in
lemma want_holds (h:bs n b x)(hx:996/1000<x)(t:fQ b k (x-1) H M K r):
 let c:=b-1
 let q:=if x-1<=46/100 then (r c:Ml)/nu M c else 0
 let T:=dA b k (x-1) H M K r
 ∀ i∈T.C,∀ u∈T.C,A3 b M H r q i u:=by
 intro c q T i mi u mu
 let h':=2*(q*nu M c*d c-dD c r)/d M
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 let Z:=i.2∪u.2
 let v:=b9 b H Z (λ e=>h'*U.w e)
 let m':=a7 H Z v
 let y:=f5 H Z v
 let w:=(U.ts++m').filter (c5 c H i.2 u.2)
 let R:=cC i.1;let W:=cC u.1;let A:=H∪Z;let f:=λ e=>h'*U.w e
 obtain⟨er,j,ap⟩:=denseInfo mi;obtain⟨ew,l,as'⟩:=denseInfo mu;have hb:4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith[(dN h.big).1,h.bL.1])
 have eq:q=(r c:Ml)/nu M c∨q=0:=by unfold q;split<;>simp
 refine⟨mass_holds h hx t i u mi mu eq,linear_holds h hx t i u mi mu,
   (yS A H y m' w).trans (lt ?_ (vB h hx t j l er ew))⟩
 obtain⟨a,qm,qs⟩:=qScale h hx t eq
 obtain⟨gg,_,_,_,hp,gb⟩:=rateSpan h t eq
 rw[gg] at gb;change h'<=0 at hp
 have bit (V):(sb f V).a<=N n (-990):=by
   have g:0<=U.w V∧U.w V<=2:=by
     simp only[U,pw,c7];split_ifs<;>norm_num
   have r:f V<=0:=fU hp g.1;simp only[sb,eO r];apply eG _ (show(0:Ml)<n by linarith[(bw h).1])
   rw[show N n (-990)*n=N n 10 by rw[<-nM n,nm h];rfl]
   have t:=aW (bj g.2 (neg_nonneg.mpr hp)) (O4 n);have u:=aW (fg (h'*U.w V)) (O4 n);unfold f;linarith only[t,u,gb.2,h.small.2.1,ng h (1) (10),n1 n,np h 10]
 obtain⟨dz,gz,_⟩:=pF h t j l;have th:=(i6 h t.1.1 (R:=univ) (by rw[bB];omega)).2.1
 have loc:LocalB b (x-1) H:=t.1.1.2;have cut:∃ d:Mm,d<=510∧460<=d∧nu n b<=aV n^(1000+d)∧(q=0∨d=460):=by
   by_cases g:x-1<=46/100
   · refine⟨460,by decide,M9,?_,Or.inr rfl⟩
     rw[h.mean,cW];apply jv (by linarith[(bw h).1]);push_cast;linarith
   refine⟨510,M9,by decide,?_,Or.inl (bA g)⟩
   rw[h.mean,cW];apply jv (by linarith[(bw h).1]);push_cast;linarith[h.hi]
 obtain⟨d,mo,mn,nu',ct⟩:=cut;have ueq:U.ts=pT c H R W q:=by simp only[U,pw,c7,N2];rfl
 obtain⟨no,un,up⟩:=pc hb H Z f q R W (c5 c H i.2 u.2);have yu:∀ i∈y,i.U.card≠c:=λ i k=>no i (Q4 k).1;have o (V)(w:V∈eF b H):p H {V}<=2*cx b:=by rw[p,sg];exact(oi0 w).2
 have mn':og H y m' false<=0+0+1/4000:=by
   have ov (V)(k:V∈to0 b H Z):p H {V}<=4*cx b:=by
     linarith only[o V (fm k).1,cE b]
   refine LV (C:=[]) (I:=[]) h hb mo mn nu' loc th dz gz bit yu (LU b H Z f) (.inl rfl) un (Subset.refl _) ov (Subset.refl _) (by simp[sh]) (λ _ _=>(np h _).le) (np h _).le (np h _).le (by rw[ir];exact(np h _).le) (by simp[sh]) (np h _).le (np h _).le (λ _=>⟨rfl,rfl,vE b H Z f⟩) (by intro f _;rw[vE];simp[Z]) ?_
   have g (j)(r:j∈m') (i):dgC H c j i=0:=bA λ a=>no j (Q4 r).1 a.2.1;have z:=@tz0 n m';rw[rt,z (λ i j=>z λ t _=>g i j t),z (λ i j=>g i j i)];norm_num
 let C:=cw b H Z R q++cw b H Z W q;let I:=wd (fans c H i.2 u.2) ban;let F:=fb b H Z;have fw(V:aG n)(e:V.card=M):SO A b c (cl c H Z V) (cb q) V q 800 0:=
   cf hb rfl (by rw[e];exact t.2.2.2.1.1) a (by rwa[e]) qs
 have so:sw A b (wd (co b H Z) ban) (N n (-460)):=by
   refine sB h (C9 hb nu' mo (H:=H) (aJ ..) ?_);intro V r;rw[p,tW (fm r).2];exact(o V (fm r).1).trans (by linarith[cE b])
 have g(V:aG n)(e:V.card=M):wt0 A (cw b H Z V q)<=2*q*nu M c∧
    rt (cw b H Z V q) (wd (co b H Z) ban) (mF A b true)<=
    q*cr0 b H Z V+N n (-100):=by
   rw[<-e];exact Kq h hb rfl (by rw[e];exact t.2.2.2.1.1) a (by rw[e];exact gb.1) dz so
 obtain⟨r1,r2⟩:=g R er;obtain⟨w1,w2⟩:=g W ew;have z:wt0 A C<=4*(q*nu M c):=by rw[oT];linarith only[r1,w1]
 have y':wt0 A C<=N n 1002:=by
   linarith only[z,qm,ng h (1000) (1002),nM n,np h 1002]
 have wc:wt0 A C<=N n (1940-2*d):=by
   rcases ct with t|t
   · rw[t,eL,ei] at z;exact z.trans (np h _).le
   exact y'.trans (nl h (by omega))
 have s:=sa (sW (fw R er)) (sW (fw W ew));have cc:rt C C (mF A b true)<=N n (-4):=by rw[ra];exact na h ((x7 h (fw R er) s).trans (nt (e:=-10) h y')) ((x7 h (fw W ew) s).trans (nt (e:=-10) h y'))
 have zc:sw A b C (N n (-780)):=sl h (sB (d:=-790) h (fw R er)) (sB (d:=-790) h (fw W ew));have ic:∀ i∈I,i.U.card=b:=by
   intro i j;obtain⟨U,l,rfl⟩:=wm j;exact(fv l hb).1
 have fv':∀ V∈F,p A {V}<=4*cx b:=by
   intro V i;refine(LR (fm i).2).trans ?_;linarith only[o V (fm (fm i).1).1]
 obtain⟨wi,ie⟩:=Mi h hb (h7 j).1 (h7 l).1 ap as';have ww:rep A w (C++(wd F ban++I)):=by
   unfold w;rw[ueq];exact Kr hb R W q H i.2 u.2 f
 have dg:=LC ww (by
   intro i h;rcases P4 h with k|k
   · obtain⟨V,l,rfl⟩:=wm k
     have e:V.card=b:=(pm (oi0 (fm (fm l).1).1).1).2;change V.card≠b-1;omega
   rw[ic _ k];omega) a rfl
 have plus':og A y w true<=q*(cr0 b H Z R+cr0 b H Z W)+
     q^2*pV c H Z R W+1/4000:=by
   have up':uF b (w++y):=by unfold w;rw[ueq];exact up
   refine LV (C:=C) (A:=A) (Z:=Z) h hb mo mn nu' loc th dz gz bit yu (LU b H Z f) (.inr rfl) up' (aJ ..) fv' (kq _) s zc wc cc ?_ (λ i j=>(ic i j).le)
     wi ie (by simp) ?_ dg
   · rw[rb]
     linarith only[r2,w2,ng h (-100) (-4),np h (-4)]
   change rep A w ((C++(wd ∅ (sb f)++wd F ban))++I);simpa[wd] using ww
 unfold vA;change og A y w true+_<=q*(cr0 b H Z R+cr0 b H Z W)+q^2*pV c H Z R W+_;linarith only[plus',mn']
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Mm}{A H P S:Mo n}{t u v:Word n}{x:Ml}{r:fB}
def oi (A S:Mo n)(i:Test n):=i.a*(p A (S∪{i.U})-p A S*p A {i.U})
def row (A S:Mo n)(t:Word n):=(t.map (oi A S)).sum
lemma I9 (A S:Mo n)(t:Word n):row A S (a7 A S t)=row A S t:=by
 induction t with
 | nil=>rfl
 | cons i t ih=>
   by_cases e:c6 A S i
   · have h:p A (S∪{i.U})=p A S*p A {i.U}:=by
       rw[p,p,p,e3];unfold cI pwr;rw[cQ e,cr];field_simp
     have j:oi A S i=0:=by rw[oi,h,O1,ei]
     simpa[row,a7,e,j] using ih
   simpa[row,a7,e] using bZ (oi A S i+·) ih
def sT (A S:Mo n)(u:Word n):Word n->Ml
 | []=>0
 | i::t=>
   let Y:Mo n:={i.U}
   let w:=t++u
   sT A S u t+i.a*min (p A (S∪Y)+p A S*p A Y)
     (c4 A (S∪Y) w+p A S*c4 A Y w+p A Y*c4 A S (i::w))
set_option maxHeartbeats 600000 in
lemma D1 (S:Mo n)(h:yI A S u)(s:f8 A (v++u)):
 |C A S (v++u)-(p A S-row A S v)|<=sT A S u v:=by
 induction v with
 | nil=>rw[jY] at s ⊢;simp[row,sT,JU h s]
 | cons i v ih=>
   rw[fA] at s ⊢
   have a:=i4 s;let Y:Mo n:={i.U};let w:=v++u
   have b:=vc S s;have c:=vc Y a;have d:=vc (S∪Y) a
   have k:=ak b.1 c.1;have j:=bk b.2 c.2 c.1 (pp ..).le
   have r:=lowerC S s;have l:=lowerC Y a;have m:=lowerC (S∪Y) a
   have q:=aW r c.1;have t:=bj l (pp A S).le
   have f:=bj c.2 (show 0<=c4 A S (i::w) by linarith only[r,b.2])
   have e:|C A (S∪Y) w-C A S (i::w)*C A Y w-(p A (S∪Y)-p A S*p A Y)|<=
       min (p A (S∪Y)+p A S*p A Y)
        (c4 A (S∪Y) w+p A S*c4 A Y w+p A Y*c4 A S (i::w)):=by
     apply N7 <;> apply abs_le.mpr <;> constructor <;>
       linarith only[k,j,d.1,d.2,m,q,t,f]
   have z:=ih a
   have g:=bj e i.lo;rw[←abs_of_nonneg i.lo,←abs_mul,abs_of_nonneg i.lo] at g
   dsimp only[Y,w] at g
   simp only[row,gH,gI,oi,sT] at z ⊢
   apply abs_le.mpr;constructor <;>
     linarith only[JE S s,(abs_le.mp z).1,(abs_le.mp z).2,(abs_le.mp g).1,(abs_le.mp g).2]
def rad (A S:Mo n)(t:Word n):=sT A S (f5 A S t) (a7 A S t)
lemma LW (S:Mo n)(s:f8 A t):
 |C A S t-(p A S-row A S t)|≤rad A S t:=by
 have e:=D1 S (ou A S t) (nQ S s);rw[uM,I9] at e;exact e
lemma Jd (s:g8 A t):f8 A t:=λ i j=>(s i j).trans_lt (by norm_num)
lemma Ji {i:Test n}(s:f8 A t)(m:a9 A i<=1/2):
 |log (1-i.a*C A {i.U} t)-(-a9 A i+i.a*row A {i.U} t)|≤
 2*(a9 A i)^2+i.a*rad A {i.U} t:=by
 have j:=vc {i.U} s
 have e:=Jf (ak i.lo j.1) (bj j.2 i.lo) m;have h: |i.a*(C A {i.U} t-(p A {i.U}-row A {i.U} t))|≤ i.a*rad A {i.U} t:=by
   rw[lG,cK i.lo];exact bj (LW {i.U} s) i.lo
 unfold a9 at *;exact abs_le.mpr ⟨by linarith only[(abs_le.mp e).1,(abs_le.mp h).2],
   by linarith only[(abs_le.mp e).2,(abs_le.mp h).1]⟩
def bil (A:Mo n)(t u:Word n):=(t.map (λ i=>i.a*row A {i.U} u)).sum
def oM (A:Mo n)(u t:Word n):=
 -d4 A t+bil A t u+
 (bil A t t-(t.map λ i=>i.a*oi A {i.U} i).sum)/2
lemma Jj (A:Mo n)(t u:Word n)(i:Test n):
 bil A t (i::u)=i.a*row A {i.U} t+bil A t u:=by
 induction t with
 | nil=>simp[bil,row]
 | cons j t ih=>
   simp only[bil,row,gH,gI] at ih ⊢;have h:j.a*oi A {j.U} i=i.a*oi A {i.U} j:=by
     unfold oi;rw[union_comm];ring
   linarith only[ih,h]
lemma Jl (A:Mo n)(t u:Word n)(i:Test n):
 oM A u (i::t)=(-a9 A i+i.a*row A {i.U} (t++u))+oM A u t:=by
 have a (z:Word n):bil A (i::t) z=i.a*row A {i.U} z+bil A t z:=by simp[bil]
 rw[oM,oM,a,a,Jj];simp only[row,mV,mW,gH,gI,d4];ring
def sD (A:Mo n)(u:Word n):Word n->Ml
 | []=>0
 | i::t=>2*a9 A i^2+i.a*rad A {i.U} (t++u)+sD A u t
lemma sE (s:g8 A (t++u)):
 |d3 (C A) u t-oM A u t|≤ sD A u t:=by
 induction t with
 | nil=>simp[d3,oM,d4,bil,sD]
 | cons i t ih=>
   rw[fA] at s;have a:g8 A (t++u):=λ j h=>s j (cB _ h);rw[d3,Jl,add_sub_add_comm,sD];exact(abs_add_le ..).trans (N1
     (Ji (Jd a) (s i dP)) (ih a))
def vF (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Test n->Bool):=
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let d:=f5 H P t
 let v:=a7 H P t
 let a:=(U.ts++v).filter j
 U.l+(∑ e∈aY H univ,(w e)^2/8)+oM (H∪P) d a-oM H d v+cost b H P
def kept (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Test n->Bool):=
 let t:=b9 b H P (λ e=>h*U.w e)
 let d:=f5 H P t
 let v:=a7 H P t
 sD (H∪P) d ((U.ts++v).filter j)+sD H d v
def yg (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Test n->Bool):=
 let t:=b9 b H P (λ e=>h*U.w e)
 d4 (H∪P) ((U.ts++a7 H P t).filter λ i=> !j i)
def vH (b:Mm)(H P:Mo n)(h:Ml)(U:Data n)(j:Test n->Bool):=
 kept b H P h U j+2*yg b H P h U j
set_option maxHeartbeats 1200000 in
lemma yT {h:Ml}{U:Data n}(j:Test n->Bool)
 (a:g8 H (b9 b H P (λ e=>h*U.w e)))
 (g:g8 (H∪P) (U.ts++b9 b H P (λ e=>h*U.w e))):
 vF b H P h U j-vH b H P h U j<= net b H P h U j false+cost b H P∧
 net b H P h U j true+cost b H P<= vF b H P h U j+kept b H P h U j:=by
 let t:=b9 b H P (λ e=>h*U.w e);let d:=f5 H P t;let v:=a7 H P t;let y:=U.ts++v;let z:=y.filter λ i=> !j i;have dv:g8 H (v++d):=by
   intro i hi;apply a;rcases P4 hi with e|e <;> exact(Q4 e).1
 have m:g8 (H∪P) y:=by
   intro i hi;apply g;exact P5 ((P4 hi).imp id λ e=>(Q4 e).1)
 have ds:g8 (H∪P) z:=λ i hi=>m i (Q4 hi).1;have num:g8 (H∪P) (y.filter j++d):=by
   intro i hi;rcases P4 hi with e|e
   · exact m i (Q4 e).1
   exact g i (P5 (.inr (Q4 e).1))
 have p:=(abs_le.mp (sE num)).1;have q:=(abs_le.mp (sE num)).2;have r:=(abs_le.mp (sE dv)).1;have s:=(abs_le.mp (sE dv)).2;have w:=D2 ds;simp only[vF,vH,kept,yg,net,bound,rG,Bool.false_eq_true,↓reduceIte] at p q r s ⊢;constructor
 · linarith only[p,s,w]
 linarith only[q,r]
lemma uU (v:g8 A t)(w:g8 A u):g8 A (t++u):=
 λ i hi=>(P4 hi).elim (v i) (w i)
lemma x8 (A S:Mo n){w:aG n->Ml}(hw:∀ e,-1/2<= w e):
 g8 A (i5 S w):=by
 intro i hi;obtain⟨e,_,rfl⟩:=R0 hi;have p1:p A {e}<=1:=div_le_self (by norm_num) (fW (by norm_num))
 have p2:1-exp (min (w e) 0)<=1/2:=by
   linarith[fg (min (w e) 0),N7 (hw e) (by norm_num:-1/2<=(0:Ml))]
 exact(aW p2 (pp ..).le).trans (by linarith)
lemma wK {w:aG n->Ml}(hw:∀ e,-1/2<= w e)
 (v:d5 b H P) (S:Mo n):g8 (H∪P) (b9 b H S w):=by
 apply uU (x8 _ _ hw);intro i hi;obtain⟨U,j,rfl⟩:=R0 hi;have z:0<(D (H∪P) {U}).card:=by
   obtain⟨e,m,h⟩:=not_subset.mp (v _ (P0 (mem_toList.mp j)).1);exact P9 ⟨e,P1 ⟨by simpa[aA] using m,h⟩⟩
 rw[a9,ban];change 1*p (H∪P) {U}<=_;rw[N2];exact bV (by norm_num) (ix (by norm_num) z.ne')
lemma wL {q h s:Ml}(hf:(dE b H).Nonempty)(v:d5 b H P)
 (l:0<= s) (u:s<=2) (a:q<=1/4) (c:-1/4<= h) (i:gS n):
 let U:=c7 b H q s i;let t:=b9 b H P (λ e=>h*U.w e)
 g8 H t∧g8 (H∪P) (U.ts++t):=by
 intro U t;have w:∀ e,-1/2<= h*U.w e:=by
   intro e;dsimp[U,c7];split
   · linarith[aW c l]
   norm_num
 have j:=wK w (oH hf) P;rw[union_empty] at j;exact⟨j,uU (x8 _ _ (λ _=>by linarith[bj a l])) (wK w v P)⟩
set_option maxHeartbeats 900000 in
lemma denseBits (hf:(dE b H).Nonempty)(a:bs n b x)
 (t:fQ b k (x-1) H M K r):
 1+10/bE n (1/5)<=2 ∧
 H6 b H (2*((if x-1<=46/100 then (r (b-1):Ml)/nu M (b-1) else 0)*
   nu M (b-1)*d (b-1)-dD (b-1) r)/d M):=by
 constructor
 · have y:10<=bE n (1/5):=by
     have j:=a.small.2.2.2;have e:aV n^200=bE n (1/5):=by rw[cW];norm_num
     rw[<-e];have f:=fT (show 1<=aV n by linarith) (by decide:1<=200)
     rw[jO] at f;linarith
   linarith only[(div_le_one (show 0<bE n (1/5) by linarith)).mpr y]
 apply centeredTilt hf t.2.1;let c:=b-1;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Ml)/V else 0;change |2*(q*V*d c-dD c r)/d M| *2<=(L n)^6/n
 obtain⟨_,_,_,_,hs,_,h⟩:=Duo.rateSpan (q:=q) a t (by unfold q;split;exact .inl rfl;exact .inr rfl)
 change 2*(q*V*d c-dD c r)/d M<=0 at hs
 rw[abs_of_nonpos hs,dC (show (0:Ml)<n by linarith[(bw a).1])]
 have l:120<=L n:=by linarith only[(dN a.big).1]
 have u:=fT (show 1<=L n by linarith) (by decide:2<=6)
 nlinarith only[h,u,a.bL.2,l]
set_option maxHeartbeats 1400000 in
lemma x9 (a:bs n b x)(p:fQ b k (x-1) H M K r)(hx:996/1000 < x):
 let c:=b-1;let V:=nu M c;let m:=(r c:Ml);let f:=dD c r;let q:=if x-1<=46/100 then m/V else 0;let s:=1+10/bE n (1/5)
 q<=1/4∧ -1/4<=2*(q*V*d c-f)/d M∧
 q^2*V=q*m∧q*m<= m^2/V∧m^2/V<= q*m+1/1000∧
 (s-1)^2*(f^2/d M+q*m)<=1:=by
 intro c V m f q s;have nn:=(bw a).1;have np:0<(n:Ml):=by linarith
 obtain⟨dp,fp,_,_,F,mn,fn⟩:=Duo.xZ a p
 have mm:=kI (show 0<= m from O4 _) mn 2;have t:=a.small.2.2.2;have tp:1<= aV n:=by linarith
 have ht:aV n^200=bE n (1/5):=by rw[cW];norm_num
 obtain⟨vp,qp,_,qn⟩:=Duo.qSmall (q:=q) a hx p (by unfold q;split;exact .inl rfl;exact .inr rfl)
 change 0<V at vp
 have nq:q<=1/4:=by
   apply eG _ np;linarith only[qn,(a8 t (by decide:200<1000)).trans_eq (Duo.m7 n).symm,np]
 have e:q^2*V=q*m∧q*m<=m^2/V∧m^2/V<=q*m+1/1000:=by
   unfold q;split
   · have l:m/V*m=m^2/V:=by ring
     rw[l];exact⟨by field_simp,M9,by linarith⟩
   next h=>
     have z:=Duo.frac_nu_lower a hx (D3 p);rw[bA h] at z
     have l:1000*(n:Ml)^2<=bE n (201/100):=by
       refine lt (aW (show 1000<=aV n^10 from t.trans (ix tp (by decide))) (bH (n:Ml))) ?_
       rw[cW];unfold bE;rw[show (201:Ml)/100=(↑(10:Mm):Ml)/1000+2 by norm_num,hN np];norm_num
     have o:m^2/V<=1/1000:=(bW vp).mpr (by linarith only[mm,l.trans z])
     rw[eL];exact⟨by simp,by positivity,by linarith⟩
 refine⟨nq,?_,e.1,e.2.1,e.2.2,?_⟩
 · apply eG _ np
   have d:=Duo.rateSpan (q:=q) a p (by unfold q;split;exact .inl rfl;exact .inr rfl)
   linarith only[d.2.2.2.2.2.2,(bw a).2.2.1,np]
 have g:f^2/d M<=10*aV n^2:=by
   rw[show f^2/d M=f/d M*f by ring]
   linarith only[bj fn fp,aW (Duo.rL a p).2 (show 0<=aV n by linarith)]
 have l:1000<= aV n^200:=t.trans (ix tp (by decide))
 have y:10*aV n^2<= aV n^200:=by
   linarith only[a8 t (by decide:2<200),bH (aV n)]
 unfold s;rw[add_sub_cancel_left,<-ht,mA,du];apply(bW (by positivity)).mpr
 linarith only[bj mn qp,qn,g,y,aW l (show 0<= aV n^200 by positivity),l]
variable {l j a:Mm}{R U:aG n}
def rQ (R U:aG n)(k a j:Mm):=
 (R.powersetCard k).filter λ V=>a<=(V∩U).card∧(V∩U).card+j<= k
lemma yU (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2):
 (∑ V∈rQ R U k a j,eo k (V∩U).card)<=
   ((k:Ml)+1)*(nu R.card k*bE n (1/100-a)+bE n (1/100-j)):=by
 let B:=Icc a (k-j);by_cases m:j<= k
 · have f (V) (hv:V∈rQ R U k a j):(V∩U).card∈B:=by
     obtain⟨_,l,u⟩:=O6 hv;exact fo.mpr ⟨l,by omega⟩
   rw[<-hH (g:=λ V=>(V∩U).card) f];refine(aE (s:=B) (g:=λ _=>nu R.card k*bE n (1/100-a)+bE n (1/100-j)) ?_).trans ?_
   · intro l hl
     obtain⟨v,w⟩:=fo.mp hl;refine aM ?_ (Duo.D5 h (by norm_num:3/1000<=(1:Ml)/100) hr hu hk hw aa jj v (by omega))
     have e:(rQ R U k a j).filter (λ V=>(V∩U).card=l)=Duo.tT R U k l:=by
       ext V;simp only[rQ,Duo.tT,ac];exact⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,by rw[h.2];omega⟩,h.2⟩⟩
     rw[e,<-aD,<-M3];exact gN (aX rfl λ V hv=>by rw[(O6 hv).2])
   rw[M3,aD];have z:B.card<= k+1:=by rw[show B=Icc a (k-j) by rfl,lq];omega
   exact aW (by exact_mod_cast z) (by unfold nu bE;positivity)
 have e:rQ R U k a j=∅:=by
   apply kK;intro V hv;have:=(O6 hv).2.2;omega
 rw[e,sum_empty];unfold nu bE;positivity
set_option maxHeartbeats 600000 in
lemma Jn {V:aG n}(v:V.card=k)(hs:D A S⊆aI U)
 (q:(aI V∩aA A).card<=2):
 p A (S∪{V})<=4*p A S*eo k (V∩U).card:=by
 have y:D A {V}=aI V\aA A:=by simp[D,aA]
 have u:D A {V}∩D A S⊆aI (V∩U):=by
   intro e he;obtain⟨a,b⟩:=Q2 he;rw[y] at a;obtain⟨j,c⟩:=O8 (P0 a).1;exact O9 ⟨subset_inter j (O8 (hs b)).1,c⟩
 have w:(D A S).card+(aI V).card<=2+(D A (S∪{V})).card+(V∩U).card.choose 2:=by
   have j:=aC u;rw[aI,aP,cU] at j;have z:=bO (aI V) (aA A);rw[<-y] at z;rw[e3];have t:=cA (D A S) (D A {V});omega
 have g:=fT (by norm_num:(1:Ml)<=2) w
 rw[cr,cr,cr] at g;rw[eo,fS v,d,fH];unfold p cI pwr;field_simp;linarith only[g]
lemma xA (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2)
 (hs:D A S⊆aI U) (f:P⊆rQ R U k a j)
 (g:∀ V∈P,(aI V∩aA A).card<=2):
 (∑ V∈P,p A (S∪{V}))<=
   4*p A S*(((k:Ml)+1)*(nu R.card k*bE n (1/100-a)+bE n (1/100-j))):=by
 have z:0<=4*p A S:=ak (by norm_num) (pp ..).le
 refine aM ?_ (bj (yU h hr hu hk hw aa jj) z);rw[M4];refine aM ?_ (ao f (λ _ _ _=>
   ak z (by unfold eo cx;positivity)))
 exact aE λ V hv=>
   Jn (O8 (O6 (f hv)).1).2 hs (g V hv)
lemma o6 (a:P∈dF R K (b-1) r)(l:1<= b-1)(H:Mo n):
 D H P⊆aY H R∧((D H P).card:Ml)=dD (b-1) r-dS H P∧
 ey (b-1) P R=r (b-1):=by
 have aa:=a;simp only[dF,kJ,ac] at aa;obtain⟨v,w⟩:=aa;have m (F) (h:F∈P):F⊆R:=by
   rw[<-v.2.2.1];exact λ _ i=>Q9 ⟨F,h,i⟩
 constructor
 · refine dk ?_ (Subset.refl _)
   intro e he;obtain⟨U,j,u⟩:=Q8 he;exact bD (m U j) u
 constructor
 · rw[<-p9 a,eq_sub_iff_add_eq,D,dS,cU,<-dI,
       bO]
 rw[ey,num,<-w _ (fo.mpr ⟨l,M9⟩)];congr 2;ext U;simp only[ac];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,m U h.1⟩⟩
set_option maxHeartbeats 400000 in
lemma yV (T C f m D s:Ml){N V q:Ml}(a:0<N)(e:0<V)(g:q=m/V∨q=0):
 let Q:=s*q;let G:=Q*V*D/N;let J:=s*(2*(q*V*D-f)/N)/2
 s*(q*T-q*C)+N*J^2/2+J*f-Q*T-G*f+Q^2*V/2-Q*m+
 Q*C+G^2*N/2-G*J*N=(s^2/2-s)*(f^2/N+q*m):=by
 dsimp only;rcases g with rfl|rfl <;> field_simp <;> ring
def c9 (b:Mm)(H P:Mo n)(i:Test n):=decide (
 (aI i.U∩D H P).card<=1∨
 (M8 (aI i.U) (aA H)∧∃ F∈P,F.card=b-1∧F⊆i.U))
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K l a j:Mm}{A H P S:Mo n}{U R F:aG n}{x:Ml}{r:fB}
def boost (P:Mo n)(U:aG n):=(2:Ml)^hit P U
def occ (P:Mo n)(U:aG n):=(aI U∩aA P).card
lemma tY (dp:ev P)(f:F∈P)(U:aG n):
 occ P U=(U∩F).card.choose 2+occ P (U\F):=by
 have m:aI U∩aA P=aI (U∩F)∪(aI (U\F)∩aA P):=by
   ext e;constructor
   · intro i
     obtain⟨z,y⟩:=Q2 i;obtain⟨s,o⟩:=O8 z;obtain⟨G,w,q⟩:=Q8 y;have t: e⊆G:=(O8 q).1;by_cases h:G=F
     · subst G
       exact dG _ (O9 ⟨subset_inter s t,o⟩)
     exact cF _ (Q3 ⟨O9
       ⟨λ _ j=>P1 ⟨s j,Q6 (dp w f h) (t j)⟩,o⟩,y⟩)
   intro i;rcases S1 i with u|u
   · exact Q3 ⟨bD aN u,
       Q9 ⟨F,f,bD cO u⟩⟩
   exact Q3 ⟨bD aO (Q2 u).1,(Q2 u).2⟩
 have z:M8 (aI (U∩F)) (aI (U\F)∩aA P):=by
   refine Q7 λ e he ie=>?_;obtain⟨s,o⟩:=O8 he;obtain⟨v,hv⟩:=P8 (by omega:0<e.card)
   exact(P0 ((O8 (Q2 ie).1).1 hv)).2
     (Q2 (s hv)).2
 unfold occ;rw[m,cQ z,aI,aP]
lemma tZ (dp:ev P)(f:F∈P)(U:aG n):
 boost P U=(2:Ml)^d (U∩F).card*boost P (U\F):=by
 change (2:Ml)^(occ P U:Ml)=_;rw[tY dp f,dI,hN (by norm_num:(0:Ml)<2)]
 rfl
def rate (n a:Mm):=bE n (-97/100*a)
lemma D9 (u:0<occ P U):∃ F∈P,2<=(U∩F).card:=by
 obtain⟨e,i⟩:=P8 u;obtain⟨z,y⟩:=Q2 i;obtain⟨F,f,t⟩:=Q8 y;obtain⟨s,w⟩:=O8 z;exact⟨F,f,w.ge.trans (aC (subset_inter s (O8 t).1))⟩
def e7 (n b D k j:Mm):=
 2*nu D k*rate n 2+n*((b:Ml)+1)*(2*bE n (1/100-j))
set_option maxHeartbeats 700000 in
lemma uV (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)(hw:b<=k+1)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=k) (jl:1<=j) (jj:j<=2)
 {Y:Mo n} (m:Y⊆R.powersetCard k) (o:∀ U∈Y,2<=occ P U)
 (w:∀ U∈Y,∀ F∈P,(U∩F).card+j<=k):
 cx k*(∑ U∈Y,boost P U)<=e7 n b R.card k j:=by
 have d:regular n b (∅:Mo n):=by simp[regular];unfold nu;positivity
 obtain⟨i,l⟩:=ThinCalc.VI d dp (by simp[gR,fz])
 have s:=ThinCalc.VG d dp (λ V v=>(fb V v).trans hk)
 rw[empty_union] at i l s
 have t:=ThinCalc.VUon h hr m i l s hk hw fb (λ _=>1/100-(j:Ml)) (by
   intro U u
   have a:U.card=k:=(O8 (m u)).2
   have p:(2:Ml)<=hit P U:=by unfold hit;exact_mod_cast (show 2<=(aI U∩aA P).card from o U u)
   refine⟨a,by linarith,λ v=>?_⟩
   have y:=w U u U v;rw[inter_self,a] at y;omega) (by
   intro F v
   by_cases q:j=1
   · left;norm_num[q]
   right;refine⟨by norm_num[show j=2 by omega],λ U u=>by have:=w U u F v;omega⟩)
 rw[M4]
 refine aM (aE (λ U u=>(ThinCalc.VK P (O8 (m u)).2).ge)) (t.trans ?_)
 rw[M3,aD,e7];apply N1
 · have z:(1:Ml)<=n:=by linarith[(bw h).1]
   have e:(b:Ml)*bE n (-199/100)<=rate n 2:=by
     refine (aW h.small.2.1 (show 0<=bE n (-199/100) by unfold bE;positivity)).trans ?_
     unfold rate aV bE;rw[←hN (show (0:Ml)<n by linarith)];exact jv z (by norm_num)
   have p:0<=nu R.card k:=by unfold nu;positivity
   linarith only[bj e p,ak p (show 0<=rate n 2 by unfold rate bE;positivity)]
 have k₁:=aW (P3 (α:=Ml) hp) (show 0<=(b:Ml) by positivity)
 have k₂:=bj k₁ (show 0<=bE n (1/100-j) by unfold bE;positivity)
 linarith only[k₂,ak (show 0<=(n:Ml)*b by positivity) (show 0<=bE n (1/100-j) by unfold bE;positivity),
   ak (O4 n) (show 0<=bE n (1/100-j) by unfold bE;positivity)]
def topHit (b:Mm)(P:Mo n)(U:aG n):=∃ F∈P,F.card=b-1∧F⊆U
def pJ (b:Mm)(H P:Mo n)(U:aG n):=
 ¬((aI U∩D H P).card<=1∨(M8 (aI U) (aA H)∧topHit b P U))
lemma t5 {e:aG n}(i:e∈D H P):aI e={e}:=by
 have g: e.card=2:=(O8 (cR P (P0 i).1)).2;ext t;rw[aI,ah,eg];exact⟨λ a=>aL a.1 (by rw[a.2,g]),by rintro rfl;exact⟨Subset.refl _,g⟩⟩
lemma l8 (P H:Mo n)(U:aG n):
 D (H∪P) {U}=aI U\(aA H∪aA P):=by
 simp[D,aA,bX]
lemma t6 (e:U.card=k)(H P:Mo n)(s:occ H U<=a):
 p (H∪P) {U}<=2^a*(cx k*boost P U):=by
 have q:(aI U).card<=a+occ P U+(D (H∪P) {U}).card:=by
   rw[l8];have z:=bO (aI U) (aA H∪aA P);rw[inter_union_distrib_left] at z;have y:=dK (aI U∩aA H) (aI U∩aA P);unfold occ at *;omega
 rw[fS e,boost,hit,fH];have z:=fT (by norm_num:(1:Ml)<=2) q
 unfold occ at z;rw[cr,cr] at z;unfold p cI pwr;field_simp;linarith only[z]
lemma JI (fb:∀ F∈P,F.card<=b-1)(w:¬topHit b P U)(F)(f:F∈P):
 (U∩F).card<b-1:=by
 by_contra! z;have t:=aC (cO (s₁:=U) (s₂:=F));exact w ⟨F,f,(fb F f).antisymm (z.trans t),by
   rw[<-aL (cO (s₁:=U)) ((fb F f).trans z)];exact aN⟩
lemma yi (hb:2<=b)(dp:ev P)(u:U.card=b)(g:topHit b P U):
 cx b*boost P U=1/pwr (b-1):=by
 obtain⟨F,f,l,i⟩:=g;have a:(U\F).card=1:=by rw[dV i,l,u];omega
 have y:occ P (U\F)=0:=by
   by_contra! m;obtain⟨V,v,z⟩:=D9 (jA m);have j:((U\F)∩V).card<=1:=(aC aN).trans_eq a;omega
 rw[tZ dp f,T8 i,l];have w:boost P (U\F)=1:=by
   change (2:Ml)^(occ P (U\F):Ml)=1;rw[y,gE,rpow_zero]
 rw[w,N5,cx,<-hN (by norm_num:(0:Ml)<2)]
 have t:-d b+d (b-1)= -((b-1:Mm):Ml):=by
   rw[d,d,cG,cG,gX (by omega:1<=b),kj];ring
 rw[t,kz (by norm_num:(0:Ml)<=2),fH,eZ];rfl
lemma E1 (dp:ev P)(H:Mo n):
 (∑ F∈P,(occ H F:Ml))=dS H P:=by
 unfold occ dS;rw[<-fu,countHit dp,cU]
lemma E2 (i:F⊆U)(j:F.card+1=U.card)(s:M8 (aI F) (aA H))
 (t:¬ M8 (aI U) (aA H)):
 ∃ v∈F.biUnion (nbr H),insert v F=U:=by
 obtain⟨v,z⟩:=card_eq_one.mp (show(U\F).card=1 by rw[dV i];omega)
 have y:insert v F=U:=by rw[<-singleton_union,<-z,jL i]
 obtain⟨e,q,p⟩:=S5 t;obtain⟨a,c⟩:=O8 q;have vp:v∈e:=by
   by_contra m;refine Q6 s (O9 ⟨?_,c⟩) p;intro u h;by_contra f;have g:u∈U\F:=P1 ⟨a h,f⟩;rw[z,eg] at g;exact m (g ▸ h)
 obtain⟨u,h⟩:=P8 (show 0<(e.erase v).card by rw[eB vp,c];decide)
 obtain⟨ne,up⟩:=T0 h;have w:u∈insert v F:=by rw[y];exact a up
 exact⟨v,Q9 ⟨u,(T6 w).resolve_left ne,b7.mpr ⟨e,p,up,vp⟩⟩,y⟩
lemma wO {Y:Mo n}{D₀:Ml}(hd:Gd H D₀)(d0:0<=D₀)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b)
 (u:∀ U∈Y,U.card=b) (g:∀ U∈Y,topHit b P U)
 (t:∀ U∈Y,¬ M8 (aI U) (aA H)) :
 (Y.card:Ml)<=n*(b:Ml)*D₀+dS H P*n:=by
 let supV:=λ F:aG n=>if M8 (aI F) (aA H) then F.biUnion (nbr H) else univ;have z:Y⊆P.biUnion (λ F=>(supV F).image (λ v=>insert v F)):=by
   intro U i;obtain⟨F,f,l,s⟩:=g U i;refine Q9 ⟨F,f,Q1 ?_⟩;have hb:1<=b:=by
     by_contra! m;have e:(aI U).card=0:=by rw[aI,aP,u U i,iW (by omega)]
     exact t U i (by rw[gx.mp e];simp)
   have j:F.card+1=U.card:=by rw[u U i,l,Nat.sub_add_cancel hb]
   unfold supV
   split
   next h=>exact E2 s j h (t U i)
   obtain⟨v,e⟩:=card_eq_one.mp (show(U\F).card=1 by rw[dV s];omega)
   exact⟨v,hR _,by rw[<-singleton_union,<-e,jL s]⟩
 apply aM (P3 ((aC z).trans ek));rw[fu];refine(aE (g:=λ F=>(b:Ml)*D₀+(occ H F:Ml)*n) ?_).trans ?_
 · intro F f
   refine(P3 iX).trans ?_;unfold supV
   split
   · apply fG _ (by positivity)
     apply aM (P3 ek);rw[fu];refine(aE λ v (_:v∈F)=>hd v).trans ?_;rw[M3,aD];exact aW (P3 (fb F f)) d0
   next m=>
     obtain⟨e,i,j⟩:=S5 m;have q:(1:Ml)<=occ H F:=by
       exact_mod_cast (show 1<=occ H F from P9 ⟨e,Q3 ⟨i,j⟩⟩)
     rw[bB];linarith only[aW q (O4 n),ak (O4 b) d0]
 rw[aH,M3,aD,<-M5,E1 dp];linarith only[aW (P3 hp:(P.card:Ml)<=n) (show 0<=(b:Ml)*D₀ by positivity)]
def sV (n b:Mm):=2*((n:Ml)*b*aV n^514+bE n (55/100)*n)*(1/pwr (b-1))
lemma yj (m:pJ b H P U):2<=occ P U:=by
 have e:(aI U∩D H P).card<=occ P U:=
   aC (eR (Subset.refl _) aO)
 have z:¬(aI U∩D H P).card<=1:=λ i=>m (.inl i);omega
lemma E3 (h:bs n b x)(hd:Gd H (aV n^514))
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) (a:iU b H P)
 {Y:Mo n} (m:∀ U∈Y,pJ b H P U)
 (o:Y⊆eF b H):
 (∑ U∈Y,p (H∪P) {U})<=2*e7 n b n b 2+sV n b:=by
 have f:∀ F∈P,F.card<=b:=λ F v=>(fb F v).trans (cJ ..);have sub:Y⊆(univ:aG n).powersetCard b:=o.trans (aO.trans aO);have u:∀ U∈Y,U.card=b:=λ U i=>(O8 (sub i)).2;have t (U) (i:U∈Y):p (H∪P) {U}<=2*(cx b*boost P U):=by
   obtain⟨w,z⟩:=P0 (o i);have g:occ H U<=1:=by
     by_contra! g;exact z (O7 ⟨w,g⟩)
   simpa only[jO] using t6 (u U i) H P g
 rw[<-gi Y (topHit b P),kV];refine N1 ?_ ?_
 · let T:=Y.filter λ U=>¬topHit b P U
   have e:=uV h (R:=univ) (by rw[bB];omega) (k:=b) M9 (by omega)
     dp hp f (by decide) (le_refl 2) (show T⊆_ from(aJ _ _).trans sub)
     (λ U i=>yj (m U (O6 i).1)) (by
       intro U i F v;have z:=JI fb (O6 i).2 F v;omega)
   rw[bB] at e;refine(aE λ U (i:U∈T)=>t U (O6 i).1).trans ?_;rw[<-M4,<-M4];exact bj e (by norm_num)
 let T:=Y.filter (topHit b P);have y (U) (i:U∈T):p (H∪P) {U}<=2*(1/pwr (b-1)):=by
   obtain⟨w,l⟩:=O6 i;simpa only[yi (bw h).2.1 dp (u U w) l] using t U w
 have e:=wO (Y:=T) hd (by positivity) dp hp f
   (λ U i=>u U (O6 i).1) (λ U i=>(O6 i).2)
   (λ U i w=>m U (O6 i).1 (.inr ⟨w,(O6 i).2⟩))
 refine(aE y).trans ?_;rw[M3,aD,sV];have v:=e.trans (N1 M9 (aW a.2.1 (O4 n)));linarith only[aW v (show 0<=1/pwr (b-1) by unfold pwr;positivity)]
lemma cleanLoss (h:bs n b x)(hr:85*n<=100*R.card)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1)
 {Y:Mo n} (m:∀ U∈Y,pJ b H P U)
 (o:Y⊆O5 (b-1) H R):
 (∑ U∈Y,p (H∪P) {U})<=e7 n b R.card (b-1) 1:=by
 have f:∀ F∈P,F.card<=b:=λ F v=>(fb F v).trans (cJ ..);have sub:Y⊆R.powersetCard (b-1):=o.trans (aJ _ _);have d (U) (i:U∈Y):M8 (aI U) (aA H):=(O6 (o i)).2;have y:=uV h hr (cJ b 1) (by omega) dp hp fb (by decide) (by decide:1<=2)
   sub (λ U i=>yj (m U i)) (by
     intro U i F v;exact JI fb (λ w=>m U i (.inr ⟨d U i,w⟩)) F v)
 rw[M4] at y;refine aM (aE ?_) y;intro U i;have z:occ H U<=0:=by rw[occ,R5 (d U i),dY]
 simpa only[fY,N2] using t6 (O8 (sub i)).2 H P z
lemma rR (A Y:Mo n)(f:aG n->Test n)(l:Test n->Bool):
 d4 A ((Y.toList.map f).filter l)=∑ U∈Y with l (f U),a9 A (f U):=by
 let z:=λ U=>if l (f U) then a9 A (f U) else 0;have y (v:List (aG n)):d4 A ((v.map f).filter l)=(v.map z).sum:=by
   induction v with
   | nil=>simp[d4]
   | cons U v ih=>
     cases hl:l (f U) <;> simp[d4,hl,z] at ih ⊢ <;> exact ih
 rw[y,<-dL _ (nodup_toList _),toList_toFinset,bv]
lemma uW {i:Test n}(m:c9 b H P i=false):pJ b H P i.U:=by
 simpa[pJ,topHit,c9] using m
def a6 (H P:Mo n)(U:aG n):=(aI U∩D H P).card
def touched (b:Mm)(H P:Mo n):=(eF b H).filter λ U=>0<a6 H P U
def t7 (b:Mm)(H P:Mo n):=a7 H P (j6 (gY b H\exc b H P))
lemma o7 (H P:Mo n)(U:aG n):
 ¬c6 H P (ban U)↔0<a6 H P U:=by
 have e:aY H U∩D H P=aI U∩D H P:=by
   ext;simp only[aY,D,aR,ag];tauto
 rw[a6,<-e,cZ,nonempty_iff_ne_empty,Ne,<-aQ];rw[c6,disjoint_comm];simp[ban,aY,D,aA]
lemma rS (A:Mo n)(b:Mm)(H P:Mo n)(j:Test n->Bool):
 d4 A ((t7 b H P).filter j)=∑ U∈touched b H P with j (ban U),p A {U}:=by
 rw[t7,a7,j6,jz,rR];simp only[a9,ban,N2];refine aX ?_ (λ _ _=>rfl);ext U;have m:¬c6 H P (ban U)↔¬M8 (aY H U) (D H P):=by
   rw[c6,disjoint_comm];simp[ban,D,aY,aA]
 simp only[ac,ag,exc,touched,eF,Bool.and_eq_true,
    <-o7]
 change (U∈gY b H∧¬(U∈iA b H∧¬M8 (aY H U) (D H P)))∧
      (j (ban U)=true∧decide (¬c6 H P (ban U))=true) ↔ _
 rw[show(decide (¬c6 H P (ban U))=true)↔¬c6 H P (ban U) from ⟨of_decide_eq_true,decide_eq_true⟩,m];tauto
def sX (H P:Mo n)(w:aG n->Ml):=a7 H P (i5 (aY H univ) w)
lemma yk (w:aG n->Ml)(b:Mm):
 (sX H P w).filter (c9 b H P)=sX H P w:=by
 apply lW.mpr;intro i hi;obtain⟨e,m,rfl⟩:=R0 (Q4 hi).1;have j:e.card=2:=(O8 (P0 (mem_toList.mp m)).1).2;have g:(aI e∩D H P).card<=1:=by
   refine(aC aN).trans ?_;rw[aI,aP,j];decide
 exact decide_eq_true (.inl g)
def uX (b:Mm)(H P:Mo n):=
 d4 (H∪P) ((t7 b H P).filter λ i=> !c9 b H P i)
lemma wP (h:bs n b x)(hd:Gd H (aV n^514))
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) (a:iU b H P):
 uX b H P<=2*e7 n b n b 2+sV n b:=by
 rw[uX,rS];have g:(touched b H P).filter (λ U=> (!c9 b H P (ban U))=true) ⊆ eF b H:=
   (aJ _ _).trans (aJ _ _)
 exact(E3 (Y:=(touched b H P).filter (λ U=> (!c9 b H P (ban U))=true)) h hd dp hp fb a (λ U i=>
   uW (i:=ban U) (by simpa only[Bool.not_eq_true'] using (O6 i).2)) g)
lemma Ks (b:Mm)(H P:Mo n)(w:aG n->Ml):
 d4 (H∪P) ((a7 H P (b9 b H P w)).filter λ i=> !c9 b H P i)=uX b H P:=by
 have y:((sX H P w).filter λ i=> !c9 b H P i)=[]:=by
   apply List.eq_nil_iff_forall_not_mem.mpr;intro i hi;obtain⟨z,u⟩:=Q4 hi;simp[lW.mp (yk w b) i z] at u
 unfold sX a7 at y;rw[b9,a7,dB,dB,y,jY];rfl
lemma E4 (h:bs n b x)(hr:85*n<=100*R.card)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) {q:Ml} (q0:0<=q):
 d4 (H∪P) ((i5 (O5 (b-1) H R) (λ _=> -q)).filter λ i=> !c9 b H P i)<=
 q*e7 n b R.card (b-1) 1:=by
 unfold i5;rw[rR];simp only[a9,<-M4];have c:1-exp (min (-q) 0)<=q:=by rw[eO (by linarith)];linarith[fg (-q)]
 refine bk c ?_ (M6 λ _ _=>(pp ..).le) q0;apply cleanLoss h hr dp hp fb _ (aJ _ _);intro U i;have g:=(O6 i).2;rw[Bool.not_eq_true'] at g;exact uW g
lemma JJ (h:bs n b x)(j M k:Mm):
 e7 n b M k j=
 2*nu M k*(aV n^60/(n:Ml)^2)+n*((b:Ml)+1)*(2*(aV n^10/(n:Ml)^j)):=by
 have np:0<(n:Ml):=by linarith only[(bw h).1]
 rw[e7,cW,cW,<-fH (n:Ml) j,<-fH (n:Ml) 2];unfold rate bE;rw[<-rpow_sub np,<-rpow_sub np];norm_num
set_option maxHeartbeats 1200000 in
lemma uY (h:bs n b x){q:Ml}(_q0:0<=q)
 (qv:q*nu M (b-1)<=n) (qn:q*n<=aV n^200):
 q*e7 n b M (b-1) 1+(2*e7 n b n b 2+sV n b)<=1/10000:=by
 let T:=aV n;have t:1000<=T:=h.small.2.2.2;have tp:0<T:=by linarith
 have np:0<(n:Ml):=by linarith only[(bw h).1]
 have eq:(n:Ml)=T^1000:=by unfold T;rw[cW];norm_num[bE]
 have mu:nu n b<=T^1510:=by
   rw[h.mean,show T^1510=bE n (1510/1000) by unfold T;rw[cW];norm_num]
   exact jv (by linarith only[(bw h).1]) (by linarith[h.hi])
 have y:bE n (55/100)=T^550:=by unfold T;rw[cW];norm_num
 have bp:(b:Ml)<=T:=h.small.2.1;have d:(b:Ml)+1<=2*T:=by linarith
 have w:1/pwr (b-1)<=2*T^2/(n:Ml)^2:=(iJ
     (by unfold pwr;positivity) (by positivity)).mpr
     (by rw[N2];exact(bw h).2.2.2.2.2.1)
 have a:q*e7 n b M (b-1) 1<=
     2*n*(T^60/(n:Ml)^2)+T^200*(2*T)*(2*(T^10/n)):=by
   rw[JJ h,jO,eV];apply N1
   · linarith only[aW qv (show 0<=T^60/(n:Ml)^2 by positivity)]
   rw[<-aT q,<-aT q (n:Ml)];exact aW (bk qn d (by positivity) (by positivity)) (by positivity)
 have e:e7 n b n b 2<=
     2*T^1510*(T^60/(n:Ml)^2)+n*(2*T)*(2*(T^10/(n:Ml)^2)):=by
   rw[JJ h];exact N1 (aW (bj mu (by norm_num)) (by positivity))
     (aW (bj d np.le) (by positivity))
 have c:sV n b<=2*(n*T*T^514+T^550*n)*(2*T^2/(n:Ml)^2):=by
   rw[sV,y];exact bk (bj (N1 (aW (bj bp np.le) (by positivity)) M9)
     (by norm_num)) w (by unfold pwr;positivity) (by positivity)
 apply aM (N1 a (N1 (bj e (by norm_num:(0:Ml)<=2)) c))
 field_simp;rw[eq];have g (i:Mm) (z:i<=1900):1000000*T^i<=T^2000:=by
   linarith only[a8 t (by omega:i<1901),a8 t (by decide:1901<2000)]
 linarith only[g 1060 (by decide),g 1211 (by decide),g 1570 (by decide),
   g 1011 (by decide),g 1517 (by decide),g 1552 (by decide),show 0<=T^2000 by positivity]
lemma pu {c:Mm}(p:P∈dF R K c r):
 ev P∧P.card<=n∧∀ F∈P,F.card<=c:=by
 simp only[dF,kJ,ac] at p;have g:=p.1.2.1;refine⟨g,?_,λ F f=>(p.1.2.2.2.2 F f).2⟩
 calc
   _=∑ _∈P,1:=by simp
   _<=∑ F∈P,F.card:=aE λ F f=>(p.1.2.2.2.2 F f).1
   _=(fz P).card:=(iC (show(P:Set (aG n)).PairwiseDisjoint id from g)).symm
   _<=n:=by simpa using gA (fz P)
lemma qScale (a:bs n b x)(p:fQ b k (x-1) H M K r)(hx:996/1000<x):
 let V:=nu M (b-1);let q:=if x-1<=46/100 then (r (b-1):Ml)/V else 0
 0<V∧0<=q∧q*V<=n∧q*n<=aV n^200:=by
 intro V q;exact Duo.qSmall a hx p (by unfold q V;split <;> simp)
set_option maxHeartbeats 800000 in
lemma vI (a:bs n b x)(hx:996/1000<x)
 (p:fQ b k (x-1) H M K r) {i:gS n}
 (hi:i∈(dA b k (x-1) H M K r).C) (z:Ml):
 let q:=if x-1<=46/100 then (r (b-1):Ml)/nu M (b-1) else 0
 yg b H i.2 z (c7 b H q 1 i) (c9 b H i.2)<=1/10000:=by
 intro q;obtain⟨_,v,s,m⟩:=O6 hi;obtain⟨dp,hp,fb⟩:=pu s;have u:(cC i.1).card=M:=(O6 v).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[u];exact p.2.2.2.1.1
 have hd:=(i6 a p.1.1 hr).1.deg;obtain⟨_,q0,qv,qn⟩:=qScale a p hx;let t:=c7 b H q 1 i;have c:d4 (H∪i.2) (t.ts.filter λ j=> !c9 b H i.2 j)<=
     q*e7 n b M (b-1) 1:=by
   dsimp only[t,c7];rw[N2,<-u];exact E4 a hr dp hp fb q0
 have w:=(Ks b H i.2 (λ e=>z*t.w e)).le.trans (wP a hd dp hp fb m);simp only[yg,dB,d4,mV,mW];exact(N1 c w).trans (uY a q0 qv qn)
lemma pZ (b:Mm)(H P:Mo n):
 (∑ U∈touched b H P,(a6 H P U:Ml)*p H {U})=∑ e∈D H P,dU b H e:=by
 simp only[dU,touched,bv];rw[fE (s:=D H P)];refine aX rfl λ U _=>?_;have g:(D H P).filter (λ e=>e∈aY H U)=aI U∩D H P:=by
   ext;simp only[ac,aY,D,ag,aR];tauto
 rw[<-bv,g,M3,aD];have e:p H {U}=cI (aY H U):=by simp[p,D,aA,aY]
 rw[e]
 split
 · rfl
 next m=>rw[show(aI U∩D H P).card=0 from fN m,gE,eL]
lemma f9 (H P:Mo n)(U:aG n):
 p (H∪P) {U}=pwr (a6 H P U)*p H {U}:=by
 have e:aY H U∩D H P=aI U∩D H P:=by
   ext;simp only[aR,D,aY,ag];tauto
 have g:aY H U\D H P=D (H∪P) {U}:=by
   rw[l8];ext;simp only[aY,D,ag,bF];tauto
 have u:=bO (aY H U) (D H P);rw[e,g] at u;have y:D H {U}=aY H U:=by simp[D,aY,aA]
 unfold p cI pwr a6;rw[y,<-u,cr];field_simp
def fans (b:Mm)(P:Mo n):=((univ:aG n).powersetCard b).filter (topHit b P)
lemma fanSize (s:P∈dF R K (b-1) r)(hb:4<=b)(_hn:b<=n):
 (fans b P).card=r (b-1)*(n-(b-1)):=by
 let T:=P.filter λ F=>F.card=b-1;let g:=λ F:aG n=>((univ:aG n).powersetCard b).filter λ U=>F⊆U;have d:= (pu s).1;have q:fans b P=T.biUnion g:=by
   ext U;simp only[fans,T,g,bN,ac,topHit];grind
 have st:=s;simp only[dF,ac] at st;have z:T.card=r (b-1):=st.2 _ (fo.mpr ⟨by omega,M9⟩)
 rw[q];exact(ThinCalc.starCount hb (P:=T) (λ _ i _ j=>d (O6 i).1 (O6 j).1)
   (λ _ i=>(O6 i).2)).trans (by rw[z])
lemma t8 (dp:ev P)(i:U∈fans b P)(g:M8 (aI U) (aA H)):
 a6 H P U=(b-1).choose 2:=by
 obtain⟨m,F,f,l,s⟩:=O6 i;have e:aI U∩D H P=aI U∩aA P:=by
   ext t;simp only[D,aR,ag];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,Q6 g h.1⟩⟩
 rw[a6,e];change occ P U=_;rw[tY dp f,T8 s,l];have a:(U\F).card<=1:=by rw[dV s,l,(O8 m).2];omega
 have t:occ P (U\F)=0:=by
   by_contra! z;obtain⟨V,_,v⟩:=D9 (jA z);have u:((U\F)∩V).card<=1:=(aC aN).trans a;omega
 rw[t,hO]
lemma t9 (hb:2<=b)(dp:ev P)(i:U∈fans b P)(g:M8 (aI U) (aA H)):
 p (H∪P) {U}=1/pwr (b-1):=by
 obtain⟨t,w⟩:=O6 i;have m:=(O8 t).2;have y:boost P U=pwr (a6 H P U):=by
   have e:aI U∩D H P=aI U∩aA P:=by
     ext t;simp only[D,aR,ag];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,Q6 g h.1⟩⟩
   rw[boost,hit,fH,a6,e,pwr]
 have h:p H {U}=cx b:=by
   rw[fS m,p,D];rw[show aA ({U}:Mo n)=aI U by simp[aA],cj g]
 rw[f9,h,<-y,cY,yi hb dp m w]
lemma rT (j:Mm): (j:Ml)+1<=pwr j:=by
 induction j with
 | zero=>norm_num[pwr]
 | succ j ih=>unfold pwr at *;rw[iK,nB];linarith[O4 (α:=Ml) j]
lemma E5 {c:Mm}(hc:7<=c):
 ((c.choose 2:Ml)+1)*pwr c<=pwr (c.choose 2):=by
 have y:(c.choose 2:Ml)+1<=((c:Ml)+1)^2:=by
   have a:(c.choose 2:Ml)<=(c:Ml)^2:=by exact_mod_cast fd c 2
   linarith[O4 (α:=Ml) c]
 have u:3*c<=c.choose 2:=by
   have h:(7:Ml)<=c:=by exact_mod_cast hc
   suffices 3*(c:Ml)<=(c.choose 2:Ml) by exact_mod_cast this
   rw[cG];nlinarith
 refine(aW (y.trans (kI (by positivity) (rT c) 2))
   (show 0<=pwr c by unfold pwr;positivity)).trans ?_
 unfold pwr;rw[<-lC,<-cr,show c*2+c=3*c by omega]
 exact fT (by norm_num) u
def n7 (b:Mm)(H P:Mo n):=(fans b P).filter λ U=>M8 (aI U) (aA H)
lemma JK (hb:8<=b)(dp:ev P)(i:U∈n7 b H P):
 U∈touched b H P ∧ c9 b H P (ban U)=true ∧ 2<=a6 H P U:=by
 obtain⟨v,g⟩:=O6 i;have z:2<=a6 H P U:=by
   rw[t8 dp v g];exact Nat.le_trans (by decide:2<=cS 3 2) (cH _ (by omega))
 obtain⟨m,y⟩:=O6 v;refine⟨O7 ⟨Duo.rK (O8 m).2 (by omega) g,by omega⟩,?_,z⟩
 exact decide_eq_true (.inr ⟨g,y⟩)
lemma LY (i:U∈touched b H P)(j:c9 b H P (ban U)=true)
 (m:1<a6 H P U):U∈n7 b H P:=by
 have y:=of_decide_eq_true j;have q:=y.resolve_left (not_le.mpr m);exact O7 ⟨O7 ⟨(P0
   (P0 (O6 i).1).1).1,q.2⟩,q.1⟩
def j7 (H P:Mo n)(U:aG n):=((a6 H P U:Ml)+1)*p H {U}
lemma yY (U:aG n)(H P:Mo n):
 j7 H P U<=p (H∪P) {U}:=by
 rw[f9,j7];exact aW (rT _) (pp ..).le
lemma E6 (hb:8<=b)(dp:ev P)(i:U∈n7 b H P):
 j7 H P U<=1/pwr (b-1)^2:=by
 obtain⟨v,g⟩:=O6 i;have t:=t9 (by omega:2<=b) dp v g
 have e:=t8 dp v g;rw[f9,e] at t;have d:0<pwr (b-1):=by unfold pwr;positivity
 apply eG _ d;rw[j7,e,aT,show 1/pwr (b-1)^2*pwr (b-1)=1/pwr (b-1) by field_simp,<-t]
 linarith only[aW (E5 (by omega:7<=b-1)) (pp H {U}).le]
lemma ua (hb:8<=b)(dp:ev P)(i:U∈touched b H P):
 let w:=c9 b H P (ban U);let z:=p (H∪P) {U};let t:=1/pwr (b-1);let g:=j7 H P U+(if U∈n7 b H P then t else 0)-(if w then z else 0)
 0<=g∧g<=(if !w then z else 0)+(if U∈n7 b H P then 1/pwr (b-1)^2 else 0):=by
 intro w z t g;have a:0<=j7 H P U:=ak (by positivity) (pp ..).le
 unfold g;by_cases e:U∈n7 b H P
 · have f:=JK hb dp e
   obtain⟨v,y⟩:=O6 e;have m:z=t:=t9 (by omega) dp v y
   have u:w=true:=f.2.1;simpa[e,u,m] using And.intro a (E6 hb dp e)
 by_cases v:w=true
 · have y:a6 H P U=1:=by
     have h:= (O6 i).2;have u:¬1<a6 H P U:=λ m=>e (LY i v m);omega
   have f:j7 H P U=z:=by
     unfold j7 z;rw[f9,y];norm_num[pwr]
   simp[e,v,f]
 have m:w=false:=Bool.eq_false_iff.mpr v;simpa[e,m] using And.intro a (yY U H P)
def ud (b:Mm)(H P:Mo n):=
 let v:=t7 b H P
 d4 H v-d4 (H∪P) (v.filter (c9 b H P))+
   ∑ e∈D H P,dU b H e
set_option maxHeartbeats 800000 in
lemma Jp (hb:8<=b)(dp:ev P)(H:Mo n):
 let c:=b-1;let m:=((n7 b H P).card:Ml)
 0<=ud b H P+m*(1/pwr c) ∧
 ud b H P+m*(1/pwr c)<=uX b H P+m*(1/pwr c^2):=by
 intro c m;let T:=touched b H P;let B:=n7 b H P;let j:=c9 b H P;let f:=λ U=>j7 H P U+(if U∈B then 1/pwr c else 0)-
     (if j (ban U) then p (H∪P) {U} else 0)
 have a:0<=∑ U∈T,f U:=M6 λ U i=>(ua hb dp i).1;have d:(∑ U∈T,f U)<=∑ U∈T,((if !j (ban U) then p (H∪P) {U} else 0)+
      (if U∈B then 1/pwr c^2 else 0)):=aE λ U i=>(ua hb dp i).2
 have t:T.filter (·∈B)=B:=by
   ext U;rw[ac];exact⟨λ h=>h.2,λ h=>⟨(JK hb dp h).1,h⟩⟩
 have w:d4 H (t7 b H P)=∑ U∈T,p H {U}:=by
   simpa[T] using rS H b H P (λ _=>true)
 have l:(∑ U∈T,j7 H P U)=(∑ e∈D H P,dU b H e)+d4 H (t7 b H P):=by
   simp only[j7,jq,N2,aH,w,<-pZ,T]
 have m1: (∑ U∈T,f U)=ud b H P+m*(1/pwr c):=by
   unfold f;rw[bC,aH,<-bv,<-bv,t,M3,aD,
     l,ud]
   rw[rS];unfold m B T j;ring
 rw[m1] at a d;rw[aH,<-bv,<-bv,t,M3,aD] at d;rw[uX,rS];exact⟨a,d⟩
lemma rU (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P) (hb:8<=b) :
 let c:=b-1;let m:=(r c:Ml);let w:=((n7 b H P).card:Ml)
 w<= m*n∧m*n<=w+n*(b:Ml)+(n*(b:Ml)*aV n^514+bE n (55/100)*n) ∧ m<=n:=by
 intro c m w;obtain⟨dp,hp,fb⟩:=pu s;have hn:b<=n:=by
   have z:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   omega
 have st:=s;simp only[dF,ac] at st;have mn:m<=n:=P3 ((st.2 c
   (fo.mpr ⟨by unfold c;omega,M9⟩)).symm.le.trans ((jG ..).trans hp))
 let Y:=(fans b P).filter λ U=>¬ M8 (aI U) (aA H);have g:=wO (Y:=Y) hd (by positivity) dp hp
   (λ F f=>(fb F f).trans (cJ ..))
   (λ U i=>(O8 (O6 (O6 i).1).1).2)
   (λ U i=>(O6 (O6 i).1).2)
   (λ U i=>(O6 i).2)
 have z: w+(Y.card:Ml)=m*(n-(c:Ml)):=by
   have y:(n7 b H P).card+Y.card=r c*(n-c):=by
     rw[<-fanSize s (by omega) hn]
     exact jJ ..
   rw[<-dI,y,ku,gX (by unfold c;omega)]
 have cb:(c:Ml)<=b:=P3 (cJ ..);refine⟨by linarith only[z,O4 (α:=Ml) Y.card,ak (show 0<= m from O4 _) (O4 c)],
   ?_,mn⟩
 linarith only[z,g,aW v.2.1 (O4 n),bk mn cb (O4 c) (O4 n)]
lemma vK (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P):
 uX b H P+sV n b<=2/10000:=by
 obtain⟨dp,hp,fb⟩:=pu s;have t:=uY (M:=n) a (le_refl (0:Ml))
   (by rw[eL];positivity) (by rw[eL];exact bH (aV n^100) |>.trans_eq (by ring))
 rw[eL,ir] at t;have y:=wP a hd dp hp fb v;have u:0<=e7 n b n b 2:=by unfold e7 nu rate bE;positivity
 linarith only[y,t,u]
lemma yZ (a:bs n b x):
 (n:Ml)*b*(1/pwr (b-1))+(n:Ml)^2*(1/pwr (b-1)^2)<=1/10000:=by
 let T:=aV n;have t:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:0<(n:Ml):=by linarith only[(bw a).1]
 have eq:(n:Ml)=T^1000:=by unfold T;rw[cW];norm_num[bE]
 have w:1/pwr (b-1)<=2*T^2/(n:Ml)^2:=(iJ
     (by unfold pwr;positivity) (by positivity)).mpr
     (by rw[N2];exact(bw a).2.2.2.2.2.1)
 have v:=kI (by unfold pwr;positivity) w 2
 rw[mA,one_pow] at v;refine aM (N1 (bk (bj a.small.2.1 np.le) w
   (by unfold pwr;positivity) (by positivity)) (bj v (bH (n:Ml)))) ?_
 change (n:Ml)*T*(2*T^2/n^2)+n^2*(2*T^2/n^2)^2<=_;field_simp;rw[eq];linarith only[a8 t (by decide:4<1500),a8 t (by decide:1003<1500),
   a8 t (by decide:1500<2000),show 0<=T^1500 by positivity]
set_option maxHeartbeats 800000 in
lemma xG (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P):
 let c:=b-1;let z:=ud b H P+(r c:Ml)*n/pwr c
 0<=z∧z<=3/10000:=by
 intro c z;have hb:8<=b:=by
   exact_mod_cast (show(8:Ml)<=b by linarith[a.bL.1,(dN a.big).1])
 obtain⟨l,u⟩:=Jp hb (pu s).1 H;obtain⟨y,w,m⟩:=rU a hd s v hb;have d:=vK a hd s v;have g:=yZ a;have j:0<1/pwr (b-1):=by unfold pwr;positivity
 have r':((n7 b H P).card:Ml)<=(n:Ml)^2:=
   y.trans ((aW m (O4 n)).trans_eq (sq _).symm)
 unfold sV at d;have t:0<=(n*(b:Ml)*aV n^514+bE n (55/100)*n)*(1/pwr (b-1)):=
   ak (by unfold bE;positivity) j.le
 unfold z c;rw[show(r (b-1):Ml)*n/pwr (b-1)=(r (b-1):Ml)*n*(1/pwr (b-1)) by ring]
 constructor
 · linarith only[l,aW y j.le]
 linarith only[u,aW w j.le,d,g,t,aW r' (show 0<=1/pwr (b-1)^2 by unfold pwr;positivity)]
lemma E7 (H P:Mo n)(w:aG n->Ml):
 d4 H (sX H P w)-d4 (H∪P) (sX H P w)=
   ∑ e∈D H P,(exp (min (w e) 0)-1)/2:=by
 unfold sX a7 i5;rw[rR,rR,<-bC];refine aX ?_ ?_
 · ext e
   rw[ac];constructor
   · rintro⟨h,q⟩
     have g:e.card=2:=(O8 (P0 h).1).2;have v:¬M8 (D H P) (aI e\aA H):=by
       simpa[c6,D,aA] using of_decide_eq_true q
     obtain⟨a,m,u⟩:=S5 v;obtain⟨s,l⟩:=O8 (P0 u).1;exact aL s (by rw[l,g]) ▸ m
   intro i;obtain⟨j,t⟩:=P0 i;refine⟨P1 ⟨cR P j,t⟩,decide_eq_true ?_⟩;intro d;apply Q6 d i;change e∈D H {e};rw[D,show aA ({e}:Mo n)=aI e by simp[aA],t5 i]
   exact P1 ⟨jy _,t⟩
 intro e i;obtain⟨j,t⟩:=P0 i;have l:D H {e}={e}:=by
   rw[D,show aA ({e}:Mo n)=aI e by simp[aA],t5 i]
   ext;simp;grind
 have g:D (H∪P) {e}=∅:=by
   rw[l8,t5 i];exact eE.mpr (S6 (cF _ j))
 simp only[a9,p,l,g,cI,pwr,dY,gj,jO,fY];ring
def links (A:Mo n)(u v:Word n):=
 bil A v u+(bil A v v-(v.map λ i=>i.a*oi A {i.U} i).sum)/2
def h8 (b:Mm)(H P:Mo n):=
 ∑ e∈D H P,((bS n b)^2/2-(d b-1)*bS n b*dU b H e)
def oj (b:Mm)(H P:Mo n)(h:Ml)(U:Data n):=
 let j:=c9 b H P
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let f:=f5 H P t
 let v:=a7 H P t
 U.l+(∑ e∈aY H univ,(w e)^2/8)+(∑ e∈D H P,(exp (min (w e) 0)-1)/2)-
   d4 (H∪P) (U.ts.filter j)+
   (links (H∪P) f ((U.ts++v).filter j)-links H f v+h8 b H P)
lemma xH (A:Mo n)(t u:Word n):
 d4 A (t++u)=d4 A t+d4 A u:=by simp[d4]
set_option maxHeartbeats 800000 in
lemma E8 (b:Mm)(H P:Mo n)(h:Ml)(U:Data n):
 vF b H P h U (c9 b H P)=oj b H P h U+ud b H P:=by
 let w:=λ e=>h*U.w e;have s:a7 H P (b9 b H P w)=sX H P w++t7 b H P:=by
   rw[b9,a7,dB];rfl
 have c:cost b H P=h8 b H P+∑ e∈D H P,dU b H e:=by
   rw[h8,cost,<-aH];exact aX rfl λ e _=>by rw[jQ];ring
 have v (A:Mo n) (u t:Word n):oM A u t= -d4 A t+links A u t:=by
   unfold oM links;ring
 simp only[vF,oj,ud,v,c];dsimp only[w] at s;rw[s,dB,dB,yk,xH,xH,xH,<-E7];ring
def bump (b:Mm)(H P:Mo n)(U:aG n):=
 let c:=b-1
 let t:=a6 H P U
 if topHit b P U then 1-cx c else if t<=1 then t*cx c else -cx c
lemma xJ (i:U∈O5 (b-1) H R)(P:Mo n):
 (if c9 b H P (ban U) then p (H∪P) {U} else 0)=cx (b-1)+bump b H P U:=by
 obtain⟨u,g⟩:=O6 i;have m:=(O8 u).2;have h:p H {U}=cx (b-1):=by
   rw[fS m,p,D,show aA ({U}:Mo n)=aI U by simp[aA],cj g]
 by_cases y:topHit b P U
 · have z:c9 b H P (ban U)=true:=decide_eq_true (.inr ⟨g,y⟩)
   have l:D (H∪P) {U}=∅:=by
     obtain⟨F,f,q,t⟩:=y;have v:=aL t (by rw[m,q])
     rw[l8,eE];exact λ _ j=>cF _ (Q9 ⟨F,f,v.symm ▸ j⟩)
   simp[z,p,l,cI,pwr,bump,y]
 have z:(c9 b H P (ban U)=true)↔a6 H P U<=1:=by
   refine⟨λ v=>(of_decide_eq_true v).resolve_right (λ w=>y w.2),λ v=>decide_eq_true (.inl v)⟩
 rw[f9,h,bump];simp only[bA y,z]
 split
 next t=>interval_cases a6 H P U <;> norm_num[pwr];ring
 ring
def ry (b:Mm)(H P:Mo n)(R:aG n)(Q:Ml):=
 let c:=b-1
 let B:=O5 c H R
 let α:=1-exp (-Q)
 (Q-α)*((B.card:Ml)/pwr (c.choose 2))-Q*centerB b H R-
    α*∑ V∈B,bump b H P V
lemma uG (b:Mm)(H:Mo n)(i:gS n){q s:Ml}(a:0<= s*q):
 let U:=c7 b H q s i
 U.l-d4 (H∪i.2) (U.ts.filter (c9 b H i.2))=
   ry b H i.2 (cC i.1) (s*q):=by
 let R:=cC i.1;let B:=O5 (b-1) H R;let P:=i.2;have y:(∑ V∈B with c9 b H P (ban V),p (H∪P) {V})=
     (B.card:Ml)/pwr ((b-1).choose 2)+∑ V∈B,bump b H P V:=by
   rw[bv,aX rfl (λ V h=>xJ h P),aH,M3,aD];rw[cx,d,kz (by norm_num:(0:Ml)<=2),fH,es,pwr]
 dsimp only[c7,i5];rw[rR];simp only[a9,eO (neg_nonpos.mpr a),<-M4];change s*(q*((B.card:Ml)/pwr ((b-1).choose 2))-q*centerB b H R)-
   (1-exp (-(s*q)))*(∑ V∈B with c9 b H P (ban V),p (H∪P) {V})=_
 rw[y];unfold ry B R P;ring
def oV (b:Mm)(H P:Mo n)(h:Ml)(U:Data n):=
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let f:=f5 H P t
 let v:=a7 H P t
 links (H∪P) f ((U.ts++v).filter (c9 b H P))-links H f v+h8 b H P
set_option maxHeartbeats 600000 in
lemma Ky {i:gS n}(s₀:i.2∈dF (cC i.1) K (b-1) r)(hc:1<=b-1)
 (H:Mo n) (h:Ml) {s q:Ml} (a:0<= s*q):
 let R:=cC i.1;let U:=c7 b H q s i
 oj b H i.2 h U=ry b H i.2 R (s*q)+
   (aY H R).card*((h*s)^2/8)+(D H i.2).card*((exp (min (h*s) 0)-1)/2)+
   oV b H i.2 h U:=by
 intro R U;have z:= (o6 s₀ hc H).1;have m:aY H R⊆aY H univ:=dk (bD (bT R)) (Subset.refl _);have t: (∑ e∈aY H univ,(h*U.w e)^2/8)=(aY H R).card*((h*s)^2/8):=by
   rw[<-dT m (f:=λ e=>(h*U.w e)^2/8)
     (λ e _ j=>by simp[U,c7,show e∉aY H (cC i.1) from j])]
   rw[<-aD,<-M3];exact aX rfl λ e j=>by simp[U,c7,show e∈aY H (cC i.1) from j]
 have y: (∑ e∈D H i.2,(exp (min (h*U.w e) 0)-1)/2)=
     (D H i.2).card*((exp (min (h*s) 0)-1)/2):=by
   rw[<-aD,<-M3];exact aX rfl λ e j=>by simp[U,c7,z j]
 have f:U.l-d4 (H∪i.2) (U.ts.filter (c9 b H i.2))=ry b H i.2 R (s*q):=
   uG b H i a
 simp only[oj,oV,t,y,<-f];ring
set_option maxHeartbeats 900000 in
lemma vL {i:gS n}(u:i.2∈dF (cC i.1) K (b-1) r)
 (hc:1<=b-1) (H:Mo n) {s q:Ml} (a:0<= s*q)
 (hn:0<d M) (v:0<nu M (b-1)) (eq:q=(r (b-1):Ml)/nu M (b-1)∨q=0):
 let c:=b-1;let R:=cC i.1;let V:=nu M c;let m:=(r c:Ml);let N:=d M;let f:=dD c r;let h:=2*(q*V*d c-f)/N;let U:=c7 b H q s i;let Q:=s*q;let J:=s*h/2;let G:=Q*V*d c/N;let C:=centerB b H R
 oj b H i.2 h U-(s^2/2-s)*(f^2/N+q*m)=
   (ry b H i.2 R Q-(-Q*C-G*f+Q^2*V/2-Q*m))+
   ((aY H R).card*((h*s)^2/8)+(D H i.2).card*((exp (min (h*s) 0)-1)/2)-(N*J^2/2+J*f))+
   (oV b H i.2 h U-(Q*C+G^2*N/2-G*J*N)):=by
 intro c R V m N f h U Q J G C;have t:=yV 0 C f m (d c) s hn v eq;have p:=Ky u hc H h a;dsimp only at p t;dsimp only[c,R,V,m,N,f,h,U,Q,J,G,C] at *;linarith only[p,t]
lemma LZ (a:bs n b x){Q T:Ml}(u:0<=Q)(w:Q<=1)(p:0<=T)
 (l:Q*T<=2*n) (z:Q*n<=2*aV n^200):
 |(Q-(1-exp (-Q)))*T-Q^2*T/2|≤1/10000:=by
 have g:=cubic u w
 rw[show(Q-(1-exp (-Q)))*T-Q^2*T/2=(Q-(1-exp (-Q))-Q^2/2)*T by ring,
   lG,cK p]
 refine(aW g p).trans ?_;have np:0<(n:Ml):=by linarith only[(bw a).1]
 apply eG _ np;have v:=bk (kI (by positivity) z 2) l (by positivity) (by positivity)
 have y:(n:Ml)=aV n^1000:=by rw[cW];norm_num[bE]
 have t:=a.small.2.2.2;have i:80000*aV n^400<=n:=by
   rw[y];linarith only[a8 t (by decide:400<500),a8 t (by decide:500<1000),
     show 0<=aV n^400 by positivity]
 apply eG _ np;linarith only[v,aW i np.le]
set_option maxHeartbeats 700000 in
lemma E9 {T N B W F J:Ml}(t:1000<=T)(h:J<=0)(u:-J*T^1000<=T^10)
 (a:0<=W) (b:W<=T^1600) (l:B<=N) (v:N-B<=T^1600) (m:W<=F) (w:F-W<=T^600):
 |B*((2*J)^2/8)+W*((exp (2*J)-1)/2)-(N*J^2/2+J*F)|≤1/10000:=by
 have p:0<T:=by linarith
 have e:exp (2*J)<=1+2*J+(2*J)^2:=by
   have z:=(rJ (show 0<= -(2*J) by linarith)).1;rw[neg_neg] at z;linarith only[z,bH J]
 have x:T^1600*J^2<=1/100000:=by
   apply eG _ (show 0<T^2000 by positivity)
   linarith only[bj (kI (ak (neg_nonneg.mpr h) (by positivity)) u 2) (show 0<=T^1600 by positivity),
     a8 t (by decide:1620<1700),a8 t (by decide:1700<2000),show 0<=T^1700 by positivity]
 have y:T^600*(-J)<=1/100000:=by
   apply eG _ (show 0<T^1000 by positivity)
   linarith only[bj u (show 0<=T^600 by positivity),a8 t (by decide:610<700),
     a8 t (by decide:700<1000),show 0<=T^700 by positivity]
 apply abs_le.mpr;constructor
 · linarith only[bj (fg (2*J)) a,aW v (bH J),x,aW m (neg_nonneg.mpr h)]
 linarith only[bj e a,aW b (bH J),aW l (bH J),aW w (neg_nonneg.mpr h),x,y]
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K c:Mm}{A H P Y:Mo n}{U R e:aG n}{x L₀ δ:Ml}{r:fB}
def sY (A:Mo n)(U:aG n):=2<=occ A U
def oq (Y:Mo n)(H P:Mo n)(k:Mm):=∑ U∈Y,(a6 H P U:Ml)*cx k
lemma JL (s:D H P⊆aI R)(B:aG n->Prop)[kS B]:
 oq ((R.powersetCard k).filter B) H P k=
   ∑ e∈D H P,(((n8 R e k).filter B).card:Ml)*cx k:=by
 have t (U:aG n):a6 H P U=((D H P).filter λ e=>e⊆U).card:=by
   unfold a6;congr 1;ext f;simp only[ac,aR,aI,ah];exact⟨λ h=>⟨h.2,h.1.1⟩,λ h=>⟨⟨h.2,(O8 (s h.1)).2⟩,h.1⟩⟩
 have m (S:Mo n): (S.card:Ml)*cx k=∑ _∈S,cx k:=by simp
 simp only[oq,t,m]
 conv_lhs =>
   arg 2
   ext U;rw[bv]
 rw[fE];apply aX rfl;intro e he;rw[<-bv,n8,filter_filter,filter_filter];simp only[nr]
lemma xL (s:D H P⊆aI R)(hk:2<=k):
 oq (R.powersetCard k) H P k=(D H P).card*ray R.card k:=by
 simpa using (JL s (k:=k) (λ _=>True)).trans
   ((aX rfl (g:=λ _=>ray R.card k) λ e h=>by simpa using pW (s h) hk).trans
     (by rw[M3,aD]))
lemma wR (s:D H P⊆aI R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=L₀) (w:2*(k:Ml)^2*L₀<=(R.card:Ml)*δ) (g:Gd A L₀):
 oq ((R.powersetCard k).filter (sY A)) H P k<=(D H P).card*ray R.card k*δ:=by
 rw[JL s,aT,<-aD,<-M3];refine aE λ e h=>?_;rw[<-pW (s h) (by omega),ik]
 refine aW (wQ (s h) hk hr l w g (aJ ..) ?_) (cE _).le
 intro U i f;have t:=aC f;rw[gj] at t;have j:=(O6 i).2;unfold sY occ at j;omega
lemma F1 (s:P∈dF R K (b-1) r)(hc:1<=b-1)(H:Mo n):
 let B:=(O5 (b-1) H R).filter (topHit b P)
 (B.card:Ml)<=r (b-1)∧(r (b-1):Ml)<=B.card+dS H P:=by
 intro B;let T:=P.filter λ U=>U.card=b-1;have sh:=s;simp only[dF,kJ,ac] at sh;have z:T.card=r (b-1):=sh.2 _ (fo.mpr ⟨hc,M9⟩);have m:B=T.filter λ U=>M8 (aI U) (aA H):=by
   ext U;constructor
   · intro i
     obtain⟨u,F,j,g,h⟩:=O6 i;obtain⟨k,d⟩:=O6 u;have w:=aL h (by rw[g,(O8 k).2])
     exact O7 ⟨O7 ⟨w ▸ j,(O8 k).2⟩,d⟩
   intro i;obtain⟨v,d⟩:=O6 i;obtain⟨j,g⟩:=O6 v;have e:fz P=R:=sh.1.2.2.1;have u:U⊆R:=by rw[<-e];exact λ _ a=>Q9 ⟨U,j,a⟩
   exact O7 ⟨O7 ⟨O9 ⟨u,g⟩,d⟩,U,j,g,Subset.refl _⟩
 rw[<-z,m];refine⟨P3 (jG ..),?_⟩;have v:(∑ U∈T,(occ H U:Ml))<=dS H P:=by
   rw[<-E1 (pu s).1];exact ao (aJ ..) λ _ _ _=>O4 _
 apply aM _ (N1 M9 v);have w (Z:Mo n):(Z.card:Ml)=∑ _∈Z,(1:Ml):=by simp
 rw[w,w,bv (s:=T),<-aH];refine aE λ U _=>?_
 split
 · exact bJ (O4 _)
 next h=>
   obtain⟨e,i,j⟩:=S5 h;rw[ir];exact_mod_cast (show 1<=occ H U from P9 ⟨e,Q3 ⟨i,j⟩⟩)
def charge (b:Mm)(H P:Mo n)(U:aG n):=
 (a6 H P U:Ml)*cx (b-1)+
 if M8 (aI U) (aA H)∧topHit b P U then 1 else 0
set_option maxHeartbeats 700000 in
lemma sZ (hc:3<=b-1)(_hu:U.card=b-1)(H P:Mo n):
 let diff:=charge b H P U-(if M8 (aI U) (aA H) then bump b H P U else 0)
 0<=diff∧diff<=2*(if sY (H∪P) U then (a6 H P U:Ml)*cx (b-1) else 0):=by
 intro diff;have cp:0<=cx (b-1):=(cE _).le;have t:=ak (O4 (α:=Ml) (a6 H P U)) cp;have v (h:¬sY (H∪P) U) (g:0<a6 H P U):
     M8 (aI U) (aA H)∧a6 H P U<=1:=by
   obtain⟨e,i⟩:=P8 g;obtain⟨q,w⟩:=Q2 i;obtain⟨p,u⟩:=P0 w;have l:aI U∩aA (H∪P)={e}:=by
     apply Eq.symm;apply aL
     · rw[aA,bX]
       exact S6 (Q3 ⟨q,cF _ p⟩)
     rw[gj];unfold sY occ at h;omega
   rw[aA,bX] at l;change aI U∩(aA H∪aA P)={e} at l;constructor
   · refine Q7 λ f a d=>?_
     have i:f∈aI U∩(aA H∪aA P):=Q3 ⟨a,dG _ d⟩;rw[l,eg] at i;exact u (i ▸ d)
   unfold a6 D;apply aM (aC (eR (Subset.refl _) (show aA P\aA H⊆aA H∪aA P from
     aO.trans gP)))
   rw[l,gj]
 have y (g:M8 (aI U) (aA H)) (u:topHit b P U):2<=a6 H P U:=by
   obtain⟨F,i,j,k⟩:=u;have z:aI F⊆aI U∩D H P:=by
     intro e a;have f:e∈aI U:=bD k a;exact Q3 ⟨f,P1 ⟨Q9 ⟨_,i,a⟩,Q6 g f⟩⟩
   refine aM ?_ (aC z);rw[aI,aP,j];exact aM (by decide:2<=cS 3 2) (cH _ hc)
 have o (g:2<=a6 H P U):sY (H∪P) U∧cx (b-1)<=(a6 H P U:Ml)*cx (b-1):=
   ⟨by by_contra h;have:=(v h (by omega)).2;omega,
    le_mul_of_one_le_left cp (by exact_mod_cast (show 1<=a6 H P U by omega))⟩
 unfold diff charge bump;dsimp only;by_cases g:M8 (aI U) (aA H)
 · simp only[g,jF,↓reduceIte]
   by_cases e:topHit b P U
   · obtain⟨i,j⟩:=o (y g e)
     rw[aZ e,aZ e,aZ i];constructor <;> linarith
   rw[bA e,bA e];by_cases l:a6 H P U<=1
   · rw[aZ l,hO,O1]
     split <;> constructor <;> linarith
   obtain⟨i,j⟩:=o (by omega)
   rw[bA l,aZ i];constructor <;> linarith
 simp only[g,false_and,↓reduceIte,hO,N6]
 split
 · constructor <;> linarith
 next h=>
   have z:a6 H P U=0:=by by_contra! a;exact g (v h (by omega)).1
   simp[z]
lemma Js (hc:3<=b-1)(s:P∈dF R K (b-1) r)(hr:2*(b-1)<=R.card)
 (l:0<=L₀) (w:2*((b-1:Mm):Ml)^2*L₀<=(R.card:Ml)*δ) (g:Gd (H∪P) L₀):
 let B:=∑ U∈O5 (b-1) H R,bump b H P U;let W:=(D H P).card*ray R.card (b-1)
 0<=W+(r (b-1):Ml)-B∧W+(r (b-1):Ml)-B<=dS H P+2*(W*δ):=by
 intro B W;let C:=(O5 (b-1) H R).filter (topHit b P);have m:D H P⊆aI R:=(o6 s (by omega) H).1.trans aO
 have a:=xL m (k:=b-1) (by omega)
 have t:=wR m hc hr l w g;have z:(∑ U∈R.powersetCard (b-1),charge b H P U)=W+(C.card:Ml):=by
   unfold charge;rw[aH,<-bv,M3,aD,N5];unfold C O5;rw[filter_filter];exact bZ (·+_) a
 let d₀:=λ U=>charge b H P U-(if M8 (aI U) (aA H) then bump b H P U else 0);have x:(∑ U∈R.powersetCard (b-1),d₀ U)=W+C.card-B:=by
   unfold d₀;rw[bC,z,<-bv];rfl
 have y:0<=∑ U∈R.powersetCard (b-1),d₀ U:=
   M6 λ U h=>(sZ hc (O8 h).2 H P).1
 have v:(∑ U∈R.powersetCard (b-1),d₀ U)<=2*(W*δ):=by
   apply aM _ (bj t (by norm_num:(0:Ml)<=2))
   rw[oq,bv,M4];exact aE λ U h=>(sZ hc (O8 h).2 H P).2
 obtain⟨i,j⟩:=F1 s (by omega) H
 change (C.card:Ml)<=r (b-1) at i;change (r (b-1):Ml)<=C.card+dS H P at j;constructor <;> linarith only[i,j,x,y,v]
lemma y4 (h:Light H R c L₀ δ)(hd:0<d R.card):
 let T:=(O5 c H R).card/pwr (c.choose 2);let V:=nu R.card c
 T<=V∧V-T<=V*δ:=by
 intro T V;let F:=R.powersetCard c;have z:(F.card:Ml)*cx c=V:=by unfold F;rw[aP];rfl
 have y:((O5 c H R).card:Ml)*cx c=T:=by
   rw[cx,d,kz (by norm_num:(0:Ml)<=2),fH]
   exact(es ..).symm
 have a:(F.card:Ml)<=((O5 c H R).card:Ml)+F.card*δ:=by
   have w: (∑ U∈F,hit H U)<=F.card*δ:=(oG H R c hd).le.trans (bj h.mean (O4 _));apply aM _ (N1 M9 w);have q (Z:Mo n):(Z.card:Ml)=∑ _∈Z,(1:Ml):=by simp
   rw[q,q,O5,bv,<-aH];refine aE λ U _=>?_
   split
   · exact bJ (oY ..)
   next f=>
     obtain⟨e,i,j⟩:=S5 f;rw[ir,hit];exact_mod_cast (show 1<=(aI U∩aA H).card from P9 ⟨e,Q3 ⟨i,j⟩⟩)
 rw[<-y,<-z];exact⟨aW (P3 (jG ..)) (cE c).le,by linarith only[aW a (cE c).le]⟩
lemma ui {Q:Ml}(hp:0<=Q):
 let α:=1-exp (-Q)
 0<=α∧α<=Q∧Q-α<=Q^2:=by
 intro α;refine⟨sub_nonneg.mpr (jH.mpr (neg_nonpos.mpr hp)),by
   unfold α;linarith only[fg (-Q)],?_⟩
 have e:=aW (fg Q) (iB (-Q)).le;rw[<-lB,add_neg_cancel,nL] at e;apply eG _ (show 0<Q+1 by positivity)
 unfold α;linarith only[e,show 0<=Q^3 by positivity]
lemma uj {N V Q D₀ t:Ml}(s:0<(n:Ml))(a:0<N)
 (w:(n:Ml)^2<=10*N) (b:Q*V<=2*n) (d₀:0<=D₀) (u:D₀<=t^2):
 Q*(V*D₀/N)*n<=20*t^2:=by
 rw[<-hJ,du];apply(bW a).mpr;linarith only[aW (aW b d₀) s.le,
   bj u (bH (n:Ml)),aW w (bH t)]
set_option maxHeartbeats 1200000 in
lemma y5 {t V Q L W m I:Ml}
 (ht:1000<=t) (eq:(n:Ml)=t^1000) (np:0<(n:Ml))
 (qp:0<=Q) (qn:Q*n<=2*t^200) (qv:Q*V<=2*n)
 (lp:0<=L) (ql:Q*L*n<=20*t^2) (wp:0<=W) (wm:W<=n*t*L)
 (mp:0<= m) (mn:m<=n) (i:I<=t^550):
 let δ:=t^540/(n:Ml)
 Q^2*V*δ+Q^2*(W+m)+Q*L*I+Q*I+4*Q*W*δ<=1/10000:=by
 intro δ;have tp:0<t:=by linarith
 have e:δ*n=t^540:=bI _ np.ne';have qw:Q*W<=20*t^3:=by
   linarith only[bj wm qp,aW ql tp.le]
 have qz:Q*m<=2*t^200:=(bj mn qp).trans qn;have u:Q*W+Q*m<=3*t^200:=by
   linarith only[qw,qz,a8 ht (by decide:3<200),show 0<=t^3 by positivity]
 have q2:Q^2*V<=4*t^200:=by linarith only[bj qv qp,qn]
 apply eG _ np;rw[jq,jq,jq,jq,aT (Q^2*V),aT (4*Q*W),e];have a:=bk qn u (dX (ak qp wp) (ak qp mp)) (by positivity)
 have d (j:Mm) (h:j<899):1000000000*t^j<=n:=by
   rw[eq];linarith only[a8 ht h,a8 ht (by decide:899<900),a8 ht (by decide:900<1000)]
 linarith only[a,aW q2 (show 0<=t^540 by positivity),
   aW qw (show 0<=t^540 by positivity),
   bj i (show 0<=Q*L*n by positivity),bj i (show 0<=Q*n by positivity),
   aW ql (show 0<=t^550 by positivity),aW qn (show 0<=t^550 by positivity),
   d 740 (by decide),d 400 (by decide),d 552 (by decide),d 750 (by decide),
   d 543 (by decide),np]
set_option maxHeartbeats 800000 in
lemma F2 {T V Q B W L f m w I δ:Ml}
 (qp:0<=Q) (wp:0<=W) (mp:0<= m) (lp:0<=L) (ip:0<=I) (dp:0<=δ)
 (ww:W=w*L) (wi:w=f-I)
 (lo:0<=W+m-B) (hi:W+m-B<=I+2*(W*(2*δ)))
 (tu:T<=V) (tl:V-T<=V*δ)
 (j:|(Q-(1-exp (-Q)))*T-Q^2*T/2|≤1/10000)
 (k:Q^2*V*δ+Q^2*(W+m)+Q*L*I+Q*I+4*Q*W*δ<=1/10000):
 |(Q-(1-exp (-Q)))*T-(1-exp (-Q))*B+Q*L*f-Q^2*V/2+Q*m|≤2/10000:=by
 obtain⟨ap,aq,aq2⟩:=ui qp;obtain⟨jl,ju⟩:=abs_le.mp j;have e:Q*L*f=Q*W+Q*L*I:=by rw[ww,wi];ring
 have p:=ak (show 0<=Q^2 by positivity) (sub_nonneg.mpr tu)
 have g:=bj tl (bH Q);have l:=bj lo ap;have u:=(bj hi ap).trans (aW aq (by positivity))
 have a:=aW aq (dX wp mp);have b:=aW aq2 (dX wp mp);rw[e];apply abs_le.mpr;constructor
 · linarith only[jl,l,a,g,k,show 0<=Q*L*I by positivity,show 0<=Q*I by positivity,
     show 0<=Q^2*(W+m) by positivity,show 0<=4*Q*W*δ by positivity]
 linarith only[ju,u,b,p,k,g]
def g6 (b M:Mm)(H:Mo n)(R:aG n)(h q s:Ml):=
 let G:=s*q*nu M (b-1)*d (b-1)/d M
 s*q*centerB b H R+G^2*d M/2-G*(s*h/2)*d M
abbrev Clan (n:Mm):=Mn (Test n)
variable {F O I:Clan n}{i j l:Test n}{t u v:Word n}{ρ:Ml}
def touch (A:Mo n)(i j:Test n):=i≠j∧¬c6 A {i.U} j
def rel (A:Mo n)(i j:Test n):=
 if touch A i j then j.a*p A ({i.U}∪{j.U})/p A {i.U} else 0
def load (A:Mo n)(F:Clan n)(i:Test n):=∑ j∈F,rel A i j
def wT (A:Mo n)(i j:Test n):=
 (D A {i.U}∩D A {j.U}).card<=1∨D A {i.U}⊆D A {j.U}
lemma b8 (A:Mo n)(i:Test n):0<= a9 A i:=ak i.lo (pp ..).le
lemma d7 (A:Mo n)(i j:Test n):0<=rel A i j:=by
 unfold rel;split
 · exact N8 (ak j.lo (pp ..).le) (pp ..).le
 exact M9
lemma f6 (A:Mo n)(F:Clan n)(i:Test n):0<=load A F i:=
 M6 λ _ _=>d7 ..
lemma uZ:touch A i j↔touch A j i:=by
 unfold touch c6;rw[disjoint_comm,ne_comm]
lemma j8 (z:touch A i j):
 p A {i.U}*rel A i j=j.a*p A ({i.U}∪{j.U}):=by
 rw[rel,aZ z,gZ _ (pp ..).ne']
lemma KA (A:Mo n)(i j:Test n):
 a9 A i*rel A i j=a9 A j*rel A j i:=by
 by_cases z:touch A i j
 · rw[a9,a9,aT,aT j.a,j8 z,j8 (uZ.mp z),union_comm]
   ring
 simp only[rel,<-uZ (A:=A) (i:=i) (j:=j),bA z,ei]
lemma uw (A S P:Mo n):p A S*p A P<=p A (S∪P):=by
 have h:=fT (by norm_num:(1:Ml)<=2) (dK (D A S) (D A P))
 rw[cr] at h;unfold p cI pwr;rw[e3,div_mul_div_comm,N2];exact bV (by positivity) h
lemma F3 (z:touch A i j):p A {i.U}*(j.a*p A {j.U})<=p A {i.U}*rel A i j:=by
 rw[j8 z,dZ];exact bj (uw ..) j.lo
lemma o8 (a:M8 (D A {i.U}) (D A {j.U})):
 p A ({i.U}∪{j.U})=p A {i.U}*p A {j.U}:=by
 unfold p cI pwr;rw[e3,cQ a,cr];field_simp
lemma y6 (a:D A {i.U}⊆D A {j.U})(l:Test n):
 p A ({i.U}∪{j.U}∪{l.U})*p A {j.U}=
   p A ({i.U}∪{j.U})*p A ({j.U}∪{l.U}):=by
 simp only[p,e3,union_eq_right.mpr a];ring
set_option maxHeartbeats 800000 in
lemma vN (z:touch A i j)(e:wT A i j)(il:i≠l)(jl:j≠l)
 (t:¬c6 A ({i.U}∪{j.U}) l):
 j.a*l.a*p A ({i.U}∪{j.U}∪{l.U})<=p A {i.U}*
 (rel A i j*rel A j l+2*rel A i l*(rel A l j+rel A i j)):=by
 have q:=d7 A i j;have v:=d7 A i l;have w:=d7 A j l;have r:=d7 A l j;have pi:=pp A {i.U};have pj:=pp A {j.U};have pl:=pp A {l.U};rw[c6,e3,disjoint_union_left] at t;by_cases a:M8 (D A {i.U}) (D A {l.U})∨D A {i.U}⊆D A {j.U}
 · have b:touch A j l:=by
     refine⟨jl,λ f=>t ⟨?_,f⟩⟩;exact a.elim id (λ h=>Disjoint.mono_left h f)
   have y:p A ({i.U}∪{j.U}∪{l.U})*p A {j.U}≤p A ({i.U}∪{j.U})*p A ({j.U}∪{l.U}):=by
    rcases a with h|h
    · have d:=Duo.xw A {i.U} {l.U} {j.U} (r:=0) (by rw[R5 h,dY])
      rwa[union_right_comm,union_comm ({l.U}:Mo n),fY,N2] at d
    exact (y6 h l).le
   rw[eV,<-aT,j8 z];apply fG _ (by positivity)
   apply eG _ pj;rw[aT (j.a*_ ) (rel ..),cY (rel ..),j8 b];linarith only[bj y (ak j.lo l.lo)]
 rw[not_or] at a;have h:touch A i l:=⟨il,a.1⟩;have y:=Duo.xw A _ _ {l.U} (e.resolve_right a.2);rw[jO,aT] at y;rw[eV];apply eS (by positivity)
 rw[<-aT (p A {i.U}) (2*_),dZ (p A {i.U}) 2,j8 h];have u:=bj y (ak j.lo l.lo);apply eG _ pl;by_cases m:c6 A {l.U} j
 · have b:=o8 (i:=l) (j:=j) m
   rw[union_comm ({l.U}:Mo n)] at b;rw[b] at u;have f:=gs (F3 z) pi;linarith only[u,bj (f.trans (ej r))
     (ak (ak l.lo (pp A ({i.U}∪{l.U})).le) pl.le)]
 have f:=j8 (show touch A l j from ⟨Ne.symm jl,m⟩);rw[union_comm] at f;have d:=bj (bJ q : rel A l j<=rel A l j+rel A i j) pl.le;rw[f] at d;linarith only[u,bj d (ak l.lo (pp A ({i.U}∪{l.U})).le)]
lemma yq (A:Mo n)(h:t.Nodup)(s:∀ j∈t,j∈F)(m:i∉t):
 c4 A {i.U} t<=p A {i.U}*load A F i:=by
 have q:(a7 A {i.U} t).Nodup:=h.filter _;rw[c4,<-dL _ q,load,M4];have e (j) (a:j∈(a7 A {i.U} t).toFinset):j∈t∧touch A i j:=by
   obtain⟨b,c⟩:=Q4 (R6 a);exact⟨b,λ f=>m (f.symm ▸ b),of_decide_eq_true c⟩
 apply aM _ (ao
   (show(a7 A {i.U} t).toFinset⊆F from λ j a=>s j (e j a).1)
   λ _ _ _=>ak (pp ..).le (d7 ..))
 exact aE λ j a=>(j8 (e j a).2).symm.le
def rW (A:Mo n)(F:Clan n)(i j:Test n):=∑ l∈F,rel A i l*rel A l j
lemma y7 (z:touch A i j)(e:wT A i j)
 (h:t.Nodup) (s:∀ l∈t,l∈F) (m:i∉t) (o:j∉t):
 j.a*c4 A ({i.U}∪{j.U}) t<=p A {i.U}*
 (rel A i j*load A F j+2*rW A F i j+2*load A F i*rel A i j):=by
 let Y:Mo n:={i.U}∪{j.U};have q:(a7 A Y t).Nodup:=h.filter _;let f:=λ l=>rel A i j*rel A j l+2*rel A i l*(rel A l j+rel A i j);have v: (∑ l∈F,f l)=rel A i j*load A F j+2*rW A F i j+2*load A F i*rel A i j:=by
   unfold f load rW;simp only[eV,aH,M4,M5];simp only[<-aH];exact aX rfl λ _ _=>by ring
 rw[<-v,c4,<-dL _ q,M4,M4];have u:(a7 A Y t).toFinset⊆F:=λ l b=>s l (Q4 (R6 b)).1;refine aM (b:=∑ l∈(a7 A Y t).toFinset,p A {i.U}*f l)
   (aE ?_) (ao u ?_)
 · intro l b
   obtain⟨b,d⟩:=Q4 (R6 b);rw[<-aT];exact vN z e (λ h=>m (h.symm ▸ b)) (λ h=>o (h.symm ▸ b)) (of_decide_eq_true d)
 intro l _ _;unfold f;have q₁:=d7 A i j;have q₃:=d7 A j l;have q₂:=d7 A l j;have:=d7 A i l;exact ak (pp ..).le (by positivity)
def pK (A:Mo n)(F O:Clan n)(i j:Test n):=
 if i∈O∧j∈O∧wT A i j then
   2*rel A i j*load A F j+2*rW A F i j+3*load A F i*rel A i j
 else 2*rel A i j
lemma Jt (A:Mo n)(F O:Clan n)(i j:Test n):0<=pK A F O i j:=by
 have:=d7 A i j;have q₄:=f6 A F j;have:=f6 A F i;have w:0<=rW A F i j:=M6 λ _ _=>ak (d7 ..) (d7 ..);unfold pK;split <;> positivity
lemma Ju (z:touch A i j)(h:(j::t).Nodup)(s:∀ l∈j::t,l∈F)
 (m:i∉j::t) (O:Clan n):
 let X:Mo n:={i.U};let Y:Mo n:={j.U}
 j.a*min (p A (X∪Y)+p A X*p A Y)
   (c4 A (X∪Y) t+p A X*c4 A Y t+p A Y*c4 A X (j::t))
 <=p A X*pK A F O i j:=by
 intro X Y;unfold pK
 split
 next e=>
   apply aM (bj (eK ..) j.lo);obtain⟨j₀,h₀⟩:=lH.mp h;have s₀:∀ l∈t,l∈F:=λ _ a=>s _ (cB _ a);have i₀:i∉t:=λ a=>m (cB _ a);have x:=y7 z e.2.2 h₀ s₀ i₀ j₀;have y:=bj (yq A h₀ s₀ j₀) (ak j.lo (pp A X).le);have w:=bj (yq A h s m) (ak j.lo (pp A Y).le);have d:=F3 z;unfold X Y at *;linarith only[x,y,w,aW d (f6 A F i),aW d (f6 A F j)]
 refine(bj (gC ..) j.lo).trans ?_;unfold X Y;linarith only[j8 z,bj (uw A {i.U} {j.U}) j.lo]
lemma y8 (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)
 (m:i∉t++u) (z:∀ j∈t,touch A i j) (O:Clan n):
 sT A {i.U} u t<=(t.map (λ j=>p A {i.U}*pK A F O i j)).sum:=by
 induction t with
 | nil=>simp[sT]
 | cons j t ih=>
   rw[fA] at h s m;have s₀:∀ l∈t++u,l∈F:=λ _ a=>s _ (cB _ a);have m₀:i∉t++u:=λ a=>m (cB _ a);have y:=ih (lH.mp h).2 s₀ m₀ (λ _ a=>z _ (cB _ a));rw[sT,gH,gI,kV];exact N1 (Ju (z _ dP) h s m O) y
lemma F4 (h:t.Nodup)(s:∀ l∈t,l∈F)(m:i∉t)(A:Mo n)(O:Clan n):
 rad A {i.U} t<=p A {i.U}*∑ j∈F,pK A F O i j:=by
 let v:=a7 A {i.U} t;let u:=f5 A {i.U} t;have a:v.Nodup:=h.filter _;have b:u.Nodup:=h.filter _;have z (j) (y:j∈v):touch A i j:=by
   obtain⟨e,f⟩:=Q4 y;exact⟨λ g=>m (g.symm ▸ e),of_decide_eq_true f⟩
 have d:List.Disjoint v u:=by
   intro j l q;exact(z j l).2 (of_decide_eq_true (Q4 q).2)
 have p₀ (l) (q:l∈v++u):l∈t:=by
   rcases P4 q with y|y <;> exact(Q4 y).1
 have w:=y8 (hE.mpr ⟨a,b,List.disjoint_iff_ne.mp d⟩)
   (λ l q=>s l (p₀ l q)) (λ q=>m (p₀ _ q)) z O
 apply w.trans;rw[<-dL _ a,M4];refine ao ?_ (λ _ _ _=>ak (pp ..).le (Jt ..));exact λ l q=>s l (Q4 (R6 q)).1
def m8 (A:Mo n)(O:Clan n)(i j:Test n):=
 if i∈O∧j∈O∧wT A i j then 0 else rel A i j
def m9 (A:Mo n)(F O:Clan n)(i:Test n):=∑ j∈F,m8 A O i j
def tv (A:Mo n)(F O:Clan n)(i:Test n):=
 2*a9 A i^2+a9 A i*∑ j∈F,pK A F O i j
lemma y9 (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)(A:Mo n)(O:Clan n):
 sD A u t<=(t.map (tv A F O)).sum:=by
 induction t with
 | nil=>simp[sD]
 | cons i t ih=>
   rw[fA] at h s;obtain⟨m,y⟩:=lH.mp h;have w:∀ l∈t++u,l∈F:=λ _ q=>s _ (cB _ q);rw[sD,gH,gI];apply N1 _ (ih y w);apply N1 M9;exact(bj (F4 y w m A O) i.lo).trans_eq (aT ..).symm
lemma xN (a:∀ l∈F,load A O l<=ρ)(i:Test n):
 (∑ j∈O,rW A F i j)<=load A F i*ρ:=by
 unfold rW;rw[fE,load,M5];refine aE λ l h=>?_;rw[<-M4];exact bj (a l h) (d7 ..)
lemma xO (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(hi:i∈F):
 (∑ j∈F,pK A F O i j)<=
 2*m9 A F O i+7*load A F i*ρ+
 (if i∈O then 2*∑ j∈O,rel A i j*load A (F\O) j else 0):=by
 have pi:=f6 A F i;have u:=f6 A O i;have pr:=u.trans (a _ hi);by_cases p:i∈O
 · rw[aZ p]
   let g:=λ j=>2*rel A i j*(ρ+load A (F\O) j)+2*rW A F i j+3*load A F i*rel A i j;have e:(∑ j∈F,pK A F O i j)<=2*m9 A F O i+∑ j∈O,g j:=by
     have b:F.filter (·∈O)=O:=by ext;rw[ac];exact⟨And.right,λ y=>⟨s y,y⟩⟩
     conv_rhs => arg 2;rw[<-b,bv]
     rw[m9,M4,<-aH];refine aE λ j hj=>?_;have c:load A F j<=ρ+load A (F\O) j:=by
       unfold load;rw[<-io s,kV];exact N1 (a _ hj) M9
     have r:=d7 A i j;have v:0<=rW A F i j:=M6 λ _ _=>ak (d7 ..) (d7 ..);have w:=f6 A (F\O) j;unfold g pK m8
     split
     next y=>
       rw[aZ y.2.1];linarith only[bj c (ak (by norm_num:(0:Ml)<=2) r)]
     apply bJ
     split <;> positivity
   apply e.trans;have t:=aW (a i hi) pi;have v:=xN a i;have y:load A O i<=load A F i:=ao s λ _ _ _=>d7 ..;have w:=aW y pr;unfold g;simp only[eV,aT,aH,<-M4,<-M5];unfold load at *;linarith only[t,v,w]
 simp only[pK,m9,m8,p,false_and,↓reduceIte,hO,<-M4];exact bJ (by positivity)
lemma rz (A:Mo n)(I O:Clan n)(f:Test n->Ml):
 (∑ i∈I,a9 A i*∑ j∈O,rel A i j*f j)=
 ∑ j∈O,a9 A j*f j*load A I j:=by
 simp only[M4,load];rw[fE];refine aX rfl λ j _=>aX rfl λ i _=>?_;rw[<-aT,KA];ring
def l9 (A:Mo n)(F:Clan n):=∑ i∈F,a9 A i
lemma wU (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(pr:0<=ρ)(r:I⊆O):
 (∑ i∈I,a9 A i*∑ j∈O,rel A i j*load A (F\O) j)<=l9 A (F\O)*ρ^2:=by
 rw[rz A I O (load A (F\O))];have e:(∑ j∈O,a9 A j*load A (F\O) j)=∑ l∈F\O,a9 A l*load A O l:=by
   simpa[load] using rz A O (F\O) (λ _=>1)
 calc
   _<=(∑ j∈O,a9 A j*load A (F\O) j)*ρ:=by
     rw[M5];exact aE λ j h=>bj ((ao r
       (λ l _ _=>d7 A j l)).trans (a _ (s h))) (ak (b8 ..) (f6 ..))
   _<=_:=by
     rw[e,l9,sq,<-aT];apply aW _ pr;rw[M5];exact aE λ l h=>bj (a _ (P0 h).1) (b8 ..)
def o9 (A:Mo n)(I:Clan n):=∑ i∈I,a9 A i^2
def j9 (A:Mo n)(F O I:Clan n):=∑ i∈I,a9 A i*m9 A F O i
def oD (A:Mo n)(F O I:Clan n)(ρ:Ml):=
 2*o9 A I+(2+7*ρ)*j9 A F O I+(7*l9 A I+2*l9 A (F\O))*ρ^2
lemma F5 (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(hi:i∈F):
 load A F i<=ρ+m9 A F O i:=by
 apply aM _ (N1 (a i hi) M9);have b:F.filter (·∈O)=O:=by ext;rw[ac];exact⟨And.right,λ y=>⟨s y,y⟩⟩
 unfold load m9
 conv_rhs => arg 1;rw[<-b,bv]
 rw[<-aH];refine aE λ j _=>?_;have w:=d7 A i j;unfold m8;split_ifs <;> grind
set_option maxHeartbeats 800000 in
lemma vO (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(pr:0<=ρ)(r:I⊆F):
 (∑ i∈I,tv A F O i)<=oD A F O I ρ:=by
 let Z:=λ i=>a9 A i*∑ j∈O,rel A i j*load A (F\O) j;have y:(∑ i∈I,tv A F O i)<=
   ∑ i∈I,(2*a9 A i^2+(2+7*ρ)*(a9 A i*m9 A F O i)+
     7*a9 A i*ρ^2+2*(if i∈O then Z i else 0)):=by
   refine aE λ i h=>?_;have p:=bj (xO s a (r h)) (b8 A i);have q:=aW (F5 s a (r h)) (ak (b8 A i) pr);unfold tv Z;split_ifs at p ⊢ <;> linarith only[p,q]
 refine y.trans ?_;rw[aH,aH,aH,<-M4,<-M4,<-M5,<-M4,
   <-M4,<-bv]
 have u:=wU s a pr (show I.filter (·∈O)⊆O from λ i h=>(O6 h).2);change (∑ i∈I with i∈O,Z i)<=_ at u
 unfold oD o9 j9 l9;unfold l9 at u;linarith only[u]
lemma za (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)
 (o:O⊆F) (a:∀ l∈F,load A O l<=ρ) (pr:0<=ρ):
 sD A u t<=oD A F O t.toFinset ρ:=by
 refine(y9 h s A O).trans ?_;rw[<-dL _ (hE.mp h).1];exact vO o a pr λ i q=>s i (gq _ (R6 q))
lemma xP (A P:Mo n)(h:t.Nodup):
 (a7 A P t++f5 A P t).Nodup:=by
 refine hE.mpr ⟨h.filter _,h.filter _,?_⟩;intro i m j z f;subst j;exact(of_decide_eq_true (Q4 m).2) (of_decide_eq_true (Q4 z).2)
lemma yr (Y:Mo n)(w:aG n->Ml):(i5 Y w).Nodup:=by
 unfold i5;exact(nodup_toList _).map (λ U V h=>bZ Test.U h)
lemma g7 {w:aG n->Ml}(h:i∈i5 Y w):i.U∈Y:=by
 obtain⟨U,f,rfl⟩:=R0 h;exact mem_toList.mp f
lemma oW (h:i∈j6 (gY b H\Y)):i.U.card=b:=by
 obtain⟨U,f,rfl⟩:=R0 h;exact(O8 (P0 (P0 (mem_toList.mp f)).1).1).2
lemma u2 (hb:4<=b)(H P:Mo n)(w:aG n->Ml):
 let t:=b9 b H P w
 t.Nodup∧∀ i∈t,i.U.card=2∨i.U.card=b:=by
 intro t;have v:(j6 (gY b H\exc b H P)).Nodup:=by
   unfold j6;exact(nodup_toList _).map (λ U V h=>bZ Test.U h)
 have l (i) (h:i∈i5 (aY H univ) w):i.U.card=2:=
   (O8 (P0 (g7 h)).1).2
 constructor
 · refine hE.mpr ⟨yr ..,v,?_⟩
   intro i a j d y;subst j;have:=l _ a;have:=oW d;omega
 intro i h;exact(P4 h).imp (l _) oW
lemma Mk (hb:4<=b)(H P:Mo n)(w:aG n->Ml)(z q:Ml)(i:gS n):
 let t:=b9 b H P w;let v:=a7 H P t;let u:=f5 H P t
 (v++u).Nodup∧((((c7 b H q z i).ts++v).filter (c9 b H P))++u).Nodup:=by
 intro t v u;obtain⟨a,g⟩:=u2 hb H P w;have l:=(xP H P a);refine⟨l,?_⟩;apply List.Nodup.sublist (List.filter_sublist.append (List.Sublist.refl _));rw[kO];refine hE.mpr ⟨yr ..,l,?_⟩;intro j h k y e;subst k;have s:j.U.card=b-1:=(O8 (O6 (g7 h)).1).2;have m:j∈t:=by
   rcases P4 y with p|p <;> exact(Q4 p).1
 have:=g _ m;omega
def h9 (A:Mo n)(i j:Test n):=i.a*oi A {i.U} j
def k9 (A:Mo n)(i j:Test n):=
 ((D A {i.U}∩D A {j.U}).card:Ml)*a9 A i*a9 A j
def b6 (A:Mo n)(O:Clan n)(i j:Test n):=
 if i∈O∧j∈O then
   if D A {i.U}⊆D A {j.U} then h9 A i j else k9 A i j
 else 0
lemma vP (A S P:Mo n):
 p A (S∪P)=pwr (D A S∩D A P).card*p A S*p A P:=by
 have h:=cA (D A S) (D A P);have y:=bZ (λ k:Mm=>(2:Ml)^k) h;rw[cr,cr] at y;unfold p cI pwr;rw[e3];field_simp;linarith only[y]
lemma vQ (A:Mo n)(i j:Test n):
 0<=k9 A i j∧k9 A i j<=h9 A i j∧
 ((D A {i.U}∩D A {j.U}).card<=1->k9 A i j=h9 A i j):=by
 let z:=(D A {i.U}∩D A {j.U}).card;have v:h9 A i j=(pwr z-1)*a9 A i*a9 A j:=by
   unfold h9 oi a9 z;rw[vP];ring
 have m:=b8 A i;have w:=b8 A j;rw[v,k9];refine⟨by positivity,aW (aW (by linarith only[rT z] : (z:Ml)<=pwr z-1) m) w,?_⟩
 change z<=1->(z:Ml)*a9 A i*a9 A j=(pwr z-1)*a9 A i*a9 A j;intro q
 interval_cases z <;> norm_num[pwr]
set_option maxHeartbeats 900000 in
lemma vS (A:Mo n)(O:Clan n){i j:Test n}(z:i≠j):
 0<=h9 A i j-b6 A O i j∧
 h9 A i j-b6 A O i j<= a9 A i*m8 A O i j:=by
 obtain⟨a,b,c⟩:=vQ A i j;have d:=a.trans b;have u:h9 A i j<= a9 A i*rel A i j:=by
   by_cases q:c6 A {i.U} j
   · have w:=o8 (i:=i) (j:=j) q
     rw[h9,oi,w,O1,ei,ei];exact ak (b8 ..) (d7 ..)
   rw[a9,aT,j8 (show touch A i j from ⟨z,q⟩),h9,oi];exact bj (bj (eD _ (ak (pp ..).le (pp ..).le)) j.lo) i.lo
 unfold b6 m8 wT;split_ifs <;> grind
def oJ (f:Test n->Test n->Ml)(I F:Clan n)(i:Test n):=
 (∑ j∈F\I,f i j)+(∑ j∈I.erase i,f i j)/2
def nW (f:Test n->Test n->Ml)(I F:Clan n):=∑ i∈I,oJ f I F i
lemma Jv (A:Mo n)(h:(t++u).Nodup):
 links A u t=nW (h9 A) t.toFinset (t++u).toFinset:=by
 obtain⟨v,w,d⟩:=hE.mp h;have s:(t++u).toFinset\t.toFinset=u.toFinset:=by
   ext i;simp only[ag,bx,aF];exact⟨λ h=>h.1.resolve_left h.2,λ h=>⟨Or.inr h,λ g=>d i g i h rfl⟩⟩
 have z (x:Word n) (hx:x.Nodup):bil A t x=∑ i∈t.toFinset,∑ j∈x.toFinset,h9 A i j:=by
   rw[bil,<-dL _ v];refine aX rfl λ i _=>?_;rw[row,<-dL _ hx,M4];rfl
 rw[links,z _ w,z _ v,<-dL _ v,<-bC,lS,
   <-aH,nW]
 refine aX rfl λ i y=>?_;rw[oJ,s,<-sum_erase_add _ _ y];unfold h9;ring
lemma Jw (r:I⊆F)(A:Mo n)(O:Clan n):
 0<=nW (h9 A) I F-nW (b6 A O) I F∧
 nW (h9 A) I F-nW (b6 A O) I F<=j9 A F O I:=by
 unfold nW j9;rw[<-bC];suffices ∀ i∈I,0<=oJ (h9 A) I F i-oJ (b6 A O) I F i∧
     oJ (h9 A) I F i-oJ (b6 A O) I F i<= a9 A i*m9 A F O i from
   ⟨M6 λ i q=>(this i q).1,aE λ i q=>(this i q).2⟩
 intro i h;let f:=λ j=>h9 A i j-b6 A O i j;let g:=λ j=>a9 A i*m8 A O i j;have t (X:Clan n) (v:i∉X):0<=∑ j∈X,f j∧(∑ j∈X,f j)<=∑ j∈X,g j:=by
   have z (j) (q:j∈X):i≠j:=λ e=>v (e.symm ▸ q);exact⟨M6 λ j q=>(vS A O (z j q)).1,aE λ j q=>(vS A O (z j q)).2⟩
 obtain⟨a,b⟩:=t (F\I) (λ q=>(P0 q).2 h);obtain⟨c,d⟩:=t (I.erase i) (mE _ _);have w:(∑ j∈I.erase i,g j)<=∑ j∈I,g j:=by
   refine ao (fV ..) λ j _ _=>ak (b8 ..) ?_;unfold m8;split;exact M9;exact d7 ..
 unfold oJ;rw[m9,M4,<-io r];unfold f g at *;simp only[bC] at a b c d;constructor <;> linarith only[a,b,c,d,w]
def fit (A:Mo n)(u t:Word n)(X Y:Ml):=
 let F:=(t++u).toFinset
 let I:=t.toFinset
 ∃ O⊆F,∃ ρ:Ml,0<=ρ∧(∀ l∈F,load A O l<=ρ)∧
 nW (b6 A O) I F=X∧oD A F O I ρ+j9 A F O I<=Y
lemma wV {X Y:Ml}(h:(t++u).Nodup)(g:fit A u t X Y):
 |links A u t-X|+sD A u t<=Y:=by
 obtain⟨O,r,ρ,y,a,e,b⟩:=g;have s:t.toFinset⊆(t++u).toFinset:=by simp
 obtain⟨l,j⟩:=Jw s A O;have m:=za h (λ _ f=>R7 f) r a y;rw[Jv A h,<-e,cK l];exact(N1 j m).trans ((kV ..).le.trans b)
def rt (n m k l j:Mm):=4*((k:Ml)+1)*(nu m k*bE n (1/100-l)+bE n (1/100-j))
def pX (m k j:Mm)(n:Mm):=rt n m k 2 j
lemma sH (z:touch A i j):
 ∃ e∈aI i.U,e∈aI j.U:=by
 obtain⟨e,m,h⟩:=S5 z.2;have v (k:Test n) (a:e∈D A {k.U}):e∈aI k.U:=by
   have:= (P0 a).1;simpa[aA] using this
 exact⟨e,v i m,v j h⟩
lemma uA (a:bs n b x)(hr:85*n<=100*R.card)
 (hu:i.U.card<=b) (hk:k<=b) (hw:b<=k+1) {z l:Mm} (hz:z<=2)(hl:l<=3)
 (ds:gr Test.U (↑(O):Set (Test n))) (v:0<=δ)
 (act:∀ j∈O,j.U∈R.powersetCard k∧occ A j.U<=2∧j.a<=δ)
 (g:∀ j∈O,touch A i j->l<=(j.U∩i.U).card∧(j.U∩i.U).card+z<=k):
 load A O i<=δ*rt n R.card k l z:=by
 let T:=O.filter (touch A i);have m:T⊆O:=aJ ..;have e:T.image Test.U⊆rQ R i.U k l z:=by
   intro W y;obtain⟨j,h,rfl⟩:=Q0 y;obtain⟨f,t⟩:=O6 h;exact O7 ⟨(act j f).1,g j f t⟩
 have s:D A {i.U}⊆aI i.U:=by simp[D,aA]
 have l:∀ W∈T.image Test.U,(aI W∩aA A).card<=2:=by
   intro W h;obtain⟨j,q,rfl⟩:=Q0 h;exact(act _ (m q)).2.1
 have r:=xA a hr hu hk hw hl hz s e l
 rw[gV (show gr Test.U (↑T:Set (Test n)) from
   ds.mono (show(T:Set (Test n))⊆O from m))] at r
 have w:load A O i=load A T i:=by
   refine(dT m ?_).symm;intro j q f;exact bA (λ u=>f (O7 ⟨q,u⟩))
 rw[w,load];apply gs _ (pp A {i.U});rw[M4];refine aM (b:=δ*∑ j∈T,p A ({i.U}∪{j.U})) ?_ ?_
 · rw[M4]
   refine aE λ j q=>?_;rw[j8 (O6 q).2];exact aW (act _ (m q)).2.2 (pp ..).le
 unfold rt;exact(bj r v).trans_eq (by ring)
lemma shareEdge (z:touch A i j):2<=(j.U∩i.U).card:=by
 obtain⟨e,u,w⟩:=sH z;obtain⟨l,r⟩:=O8 u
 exact r.symm.le.trans (aC (subset_inter (O8 w).1 l))
lemma yt (hu:i.U.card<=b)(ds:gr Test.U (↑O:Set (Test n)))(v:0<=δ)
 (act:∀ j∈O,j.U.card=2∧j.a<=δ):load A O i<=δ*d b:=by
 let T:=O.filter (touch A i);have m:T⊆O:=aJ ..;have r:T.image Test.U⊆aI i.U:=by
   intro W y;obtain⟨j,h,rfl⟩:=Q0 y;obtain⟨f,t⟩:=O6 h;obtain⟨e,u,w⟩:=sH t;obtain⟨l,r⟩:=O8 w
   rwa[<-aL l (by rw[(act j f).1,r])]
 have c:T.card<=b.choose 2:=by
   have h:=aC r;rw[eY (ds.mono (show(T:Set (Test n))⊆O from m)),
     aI,aP] at h
   exact h.trans (cH _ hu)
 have w:load A O i=load A T i:=by
   refine(dT m ?_).symm;intro j q f;exact bA (λ u=>f (O7 ⟨q,u⟩))
 rw[w];apply aM (b:=∑ _∈T,δ) (aE ?_)
 · rw[M3,aD,cY δ]
   exact aW (P3 c) v
 intro j h;have y:p A ({i.U}∪{j.U})<=p A {i.U}:=by
   unfold p cI pwr;rw[e3];exact bV (by positivity) (fT (by norm_num)
     (aC fK))
 apply gs _ (pp A {i.U});rw[j8 (O6 h).2,cY _ δ];exact bk (act j (m h)).2 y (pp ..).le v
def rY (n b M:Mm)(Q β:Ml):=
 pX n b 1 n+Q*pX M (b-1) 0 n+β*d b
set_option maxHeartbeats 1200000 in
lemma s5 (a:bs n b x)(hr:85*n<=100*R.card)
 (hu:i.U.card<=b) {Q β:Ml} (q:0<=Q) (v:0<=β)
 (ds:gr Test.U (↑(insert i O):Set (Test n)))
 (g:∀ j∈O,occ A j.U<=2∧
   (j.U.card=b∨(j.U∈R.powersetCard (b-1)∧j.a<=Q)∨(j.U.card=2∧j.a<=β))):
 load A O i<=rY n b R.card Q β:=by
 let X:=O.filter λ j=>j.U.card=b;let Y:=O.filter λ j=>j.U∈R.powersetCard (b-1)∧j.a<=Q;let Z:=O.filter λ j=>j.U.card=2∧j.a<=β;have x₀:X⊆O:=aJ ..;have y₀:Y⊆O:=aJ ..;have z₀:Z⊆O:=aJ ..;have inj (T:Clan n) (d:T⊆O):gr Test.U (↑T:Set (Test n)):=
   ds.mono (λ _ h=>kM (d h))
 have s:O⊆X∪Y∪Z:=by
   intro j h;simp only[X,Y,Z,bF,ac,h,jF];exact or_assoc.mpr (g j h).2
 have m (B C:Clan n):load A (B∪C) i<=load A B i+load A C i:=
   (bJ (f6 A (B∩C) i)).trans_eq (fP ..)
 have u:load A O i<=load A X i+load A Y i+load A Z i:=
   (ao s (λ j _ _=>d7 A i j)).trans
     ((m _ _).trans (N1 (m _ _) M9))
 refine u.trans (N1 (N1 ?_ ?_) (yt hu (inj Z z₀) v λ _ h=>(O6 h).2))
 · have h₀:85*n<=100*(univ:aG n).card:=by rw[bB];omega
   rw[<-N2 (pX n b 1 n)];have r₁:=uA (A:=A) a h₀ hu (le_refl b) (by omega) (by decide:1<=2) (by decide:2<=3)
     (inj X x₀) N9 (λ j h=>⟨O9 ⟨bT _,(O6 h).2⟩,
       (g _ (x₀ h)).1,j.hi⟩)
   rw[bB] at r₁;apply r₁;intro j h z;refine⟨shareEdge z,?_⟩;by_contra! y;have l:=aL (show j.U∩i.U⊆j.U from aN)
     (by rw[(O6 h).2];omega)
   have f:j.U⊆i.U:=inter_eq_left.mp l;exact z.1 (ds (iZ ..) (kM (x₀ h))
     (aL f (by rw[(O6 h).2];exact hu)).symm)
 exact uA a hr hu (cJ ..) (by omega) (by decide:0<=2) (by decide:2<=3) (inj Y y₀) q
   (λ j h=>⟨(O6 h).2.1,(g _ (y₀ h)).1,(O6 h).2.2⟩)
   λ j h y=>⟨shareEdge y,(aC aN).trans (O8 (O6 h).2.1).2.le⟩
def vT (b:Mm)(H A:Mo n)(F:Clan n):=
 F.filter λ j=>occ A j.U<=2∧(j.U.card=b-> occ H j.U<=1)
def pool (b:Mm)(H:Mo n)(i:gS n)(h q s:Ml):=
 let U:=c7 b H q s i
 U.ts++b9 b H i.2 (λ e=>h*U.w e)
lemma F6 (x:Ml):1-exp (min x 0)<=|x|:=by
 have z:=fg (min x 0);rcases jC x 0 with a|a
 · rw[eO a] at z ⊢
   linarith only[z,neg_le_abs x]
 rw[mM a,nL,O1];exact fI _
lemma poolInfo {i:gS n}{h q s:Ml}(hb:4<=b)
 (d:j∈pool b H i h q s):
 let t:=λ e=>h*(c7 b H q s i).w e
 j.U.card<=b∧
 (j.U.card=b∨(j.U∈(cC i.1).powersetCard (b-1)∧j.a<=|s*q|)∨(j.U.card=2∧j.a<=|h*s|))∧
 j.a=(if j.U.card=b then 1 else
   if j.U.card=2 then 1-exp (min (t j.U) 0) else 1-exp (min (-(s*q)) 0)):=by
 intro t;rcases P4 d with v|v
 · have u:j.U∈(cC i.1).powersetCard (b-1):=(O6 (g7 v)).1
   have y: j.U.card=b-1:=(O8 u).2;have a:j.a=1-exp (min (-(s*q)) 0):=by
     obtain⟨W,_,f⟩:=R0 v;rw[<-f]
   refine⟨by omega,.inr (.inl ⟨u,?_⟩),?_⟩
   · rw[a];simpa using F6 (-(s*q))
   rw[bA (by omega),bA (by omega)];exact a
 rcases P4 v with w|w
 · have y:j.U.card=2:=(O8 (P0 (g7 w)).1).2
   have a:j.a=1-exp (min (t j.U) 0):=by
     obtain⟨W,_,f⟩:=R0 w;rw[<-f]
   refine⟨by omega,.inr (.inr ⟨y,?_⟩),?_⟩
   · rw[a]
     refine(F6 _).trans ?_;simp only[t,c7]
     split <;> simp
     positivity
   rw[bA (by omega),aZ y];exact a
 have y:=oW w;refine⟨y.le,Or.inl y,?_⟩;rw[aZ y];obtain⟨W,_,f⟩:=R0 w;rw[<-f];rfl
lemma zg (f:Test n->Test n->Ml)(I F:Clan n):
 nW f I F=(∑ i∈I,∑ j∈F\I,f i j)+
   ((∑ i∈I,∑ j∈I,f i j)-∑ i∈I,f i i)/2:=by
 rw[nW,<-bC,lS,<-aH];refine aX rfl λ i h=>?_;rw[oJ,<-sum_erase_add _ _ h,add_sub_cancel_right]
lemma KC (b:Mm)(H P:Mo n):
 h8 b H P=(D H P).card*(bS n b)^2/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Ml)*p H {U}):=by
 rw[pZ,h8,bC,M3,aD,<-M4];ring
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Mm}{A H P Y:Mo n}{U R e:aG n}{x y Q B:Ml}{r:fB}
 {i j:Test n} {F I:Clan n} {u v:ℤ}
structure Bnd (n:Mm) (x:Ml) (u:ℤ):Prop where
 t:1000<=aV n
 p:0<=x
 l:x<=aV n^u
namespace Bnd
lemma up (a:Bnd n x u)(w:ℤ)(h:u<=w):Bnd n x w:=
 ⟨a.t,a.p,a.l.trans (zpow_le_zpow_right₀ (by linarith only[a.t]) h)⟩
lemma sub (a:Bnd n x u)(p:0<=y)(h:y<=x):Bnd n y u:=⟨a.t,p,h.trans a.l⟩
lemma mul (a:Bnd n x u)(b:Bnd n y v):Bnd n (x*y) (u+v):=by
 have t:0<aV n:=by linarith only[a.t]
 exact⟨a.t,ak a.p b.p,by rw[zpow_add₀ t.ne'];exact bk a.l b.l b.p (by positivity)⟩
lemma pow (a:Bnd n x u):Bnd n (x^2) (u+u):=by rw[sq];exact a.mul a
lemma add (a:Bnd n x u)(b:Bnd n y v):Bnd n (x+y) (max u v+1):=by
 have t:0<aV n:=by linarith only[a.t]
 refine⟨a.t,dX a.p b.p,?_⟩;rw[zpow_add₀ t.ne',zpow_one];linarith only[(a.up _ (fO u v)).l,(b.up _ (fy u v)).l,
   bj (show 2<=aV n by linarith only[a.t]) (show 0<=aV n^(max u v) by positivity)]
lemma div (a:Bnd n (x*y) (u+v))(p:0<=x)(e:y=aV n^v):Bnd n x u:=by
 have t:0<aV n:=by linarith only[a.t]
 refine⟨a.t,p,eG (a.l.trans_eq ?_) (show 0<y by rw[e];positivity)⟩
 rw[e,zpow_add₀ t.ne']
lemma small (a:Bnd n x u)(h:u<= -3):x<=1/1000000:=by
 refine(a.up _ h).l.trans ?_;norm_num[zpow_neg];rw[<-eZ];exact bV (by norm_num)
   ((by norm_num : (1000000:Ml)<=1000^3).trans (kI (by norm_num) a.t 3))
lemma ofN (a:bs n b x)(i:ℤ):Bnd n (bE n (i/1000:Ml)) i:=by
 have h:0<(n:Ml):=by linarith only[(bw a).1]
 refine⟨a.small.2.2.2,by unfold bE;positivity,?_⟩
 unfold aV bE;rw[<-rpow_mul_intCast h.le];apply gN;congr 1;ring
end Bnd
structure FieldG (n:Mm) where
 b:Mm
 x:Ml
 H:Mo n
 P:Mo n
 A:Mo n
 R:aG n
 Q:Ml
 B:Ml
 F:Clan n
 I:Clan n
 h:bs n b x
 hb:8<=b
 hr:85*n<=100*R.card
 ha:A=H∨A=H∪P
 lit:Light H R (b-1) (aV n^514) (aV n^540/(n:Ml))
 slope:2*(b:Ml)^2*aV n^514<=(n:Ml)*(aV n^540/n)
 th:bS n b<=aV n^540/(n:Ml)
 ad:iU b H P
 ex:(∑ U∈iA b H,cI (aY H U))<=bE n (56/100)
 sh:∃ K r,P∈dF R K (b-1) r
 wc:((D H P).card:Ml)<=n*aV n
 q:0<=Q
 qn:Q*n<=2*aV n^200
 qv:Q*nu R.card (b-1)<=2*n
 cut:Q≠0->x<=146/100
 bp:0<=B
 bn:B*n<=2*aV n^10
 sub:I⊆F
 inj:gr Test.U (F:Set (Test n))
 info:∀ i∈F,(i.U.card=b∧i.U∈gY b H)∨
   (i.U∈O5 (b-1) H R∧i.a<=Q∧i∈I∧A=H∪P)∨(i.U.card=2∧i.a<=B)
 far:∀ i∈F,i∉I->M8 (D H P) (D H {i.U})
 near:∀ i∈I,i.U.card≠b-1->0<a6 H P i.U∧(i.U.card=b-> occ H i.U<=1)
 sel:∀ i∈I,A≠H->c9 b H P i=true
namespace FieldG
variable (g:FieldG n)
include g
def O (g:FieldG n):=vT g.b g.H g.A g.F
def E (g:FieldG n):=g.F\(g.I∪g.O)
def J (g:FieldG n):=g.I\g.O
def T (g:FieldG n):=g.I∩g.O
def ρ (g:FieldG n):=rY n g.b g.R.card g.Q g.B
lemma big:1000<=aV n:=g.h.small.2.2.2
omit g in
lemma eqn:(n:Ml)=aV n^(1000:ℤ):=by
 rw[show(1000:ℤ)=(↑(1000:Mm)) by rfl,zpow_natCast,cW];norm_num[bE]
lemma nn:Bnd n n 1000:=⟨g.big,O4 _,(eqn (n:=n)).le⟩
lemma bb:Bnd n g.b 1:=⟨g.big,O4 _,by rw[zpow_one];exact g.h.small.2.1⟩
lemma cst (p:0<=y)(l:y<=1000):Bnd n y 1:=⟨g.big,p,by rw[zpow_one];exact l.trans g.big⟩
lemma dbl:Bnd n 2 1:=g.cst (by norm_num) (by norm_num)
lemma nat (k:Mm):Bnd n (aV n^k) (k:ℤ):=by
 have t:0<=aV n:=by linarith only[g.big]
 exact⟨g.big,by positivity,by rw[zpow_natCast]⟩
lemma qm:Bnd n g.Q (-799):=
 Bnd.div (u:=-799) (v:=1000)
  ((g.dbl.mul (g.nat 200)).sub (ak g.q (O4 _)) g.qn) g.q eqn
lemma bm:Bnd n g.B (-989):=
 Bnd.div (u:=-989) (v:=1000)
  ((g.dbl.mul (g.nat 10)).sub (ak g.bp (O4 _)) g.bn) g.bp eqn
lemma tm:Bnd n (bS n g.b) (-460):=by
 have np:0<(n:Ml):=by linarith only[(bw g.h).1]
 have p:0<=bS n g.b:=by unfold bS nu d;positivity
 exact Bnd.div (u:=-460) (v:=1000)
   ((g.nat 540).sub (ak p np.le) ((dC np).mp g.th)) p eqn
lemma wm:Bnd n (D g.H g.P).card 1001:=
 (g.nn.mul (g.nat 1)).sub (O4 _) (by simpa using g.wc)
lemma vm:Bnd n (g.Q*nu g.R.card (g.b-1)) 1001:=
 (g.dbl.mul g.nn).sub (ak g.q (by unfold nu;positivity)) g.qv
lemma coinC:Bnd n (1/pwr (g.b-1)) (-1997):=by
 have w:1/pwr (g.b-1)*(n:Ml)^2<=2*aV n^2:=by
   rw[eZ,inv_mul_le_iff₀ (by unfold pwr;positivity),cY (pwr _)]
   exact(bw g.h).2.2.2.2.2.1
 exact Bnd.div (u:=-1997) (v:=2000)
   ((g.dbl.mul (g.nat 2)).sub (by unfold pwr;positivity) w)
   (by unfold pwr;positivity) (by rw[eqn (n:=n),<-zpow_natCast (aV n^(1000:ℤ)) 2,<-zpow_mul];rfl)
lemma sc {j:Mm}(w:j<=g.b):Bnd n (4*((j:Ml)+1)) 2:=by
 have t:1000<=aV n:=g.big;refine⟨t,by positivity,?_⟩
 norm_num;nlinarith only[t,(P3 w).trans g.h.small.2.1]
lemma pn (j:Mm):Bnd n (bE n (1/100-j)) (10-1000*(j:ℤ)):=by
 convert Bnd.ofN g.h (10-1000*(j:ℤ)) using 2;push_cast;ring
lemma hbnd (z:ℤ)(hz:g.x<=z/1000)(l j:Mm):
 Bnd n (rt n n g.b l j) (2+(max (z+(10-1000*(l:ℤ))) (10-1000*(j:ℤ))+1)):=by
 have v:Bnd n (nu n g.b) z:=by
   rw[g.h.mean];exact(Bnd.ofN g.h z).sub (by unfold bE;positivity)
     (jv (by linarith only[(bw g.h).1]) hz)
 exact(g.sc M9).mul ((v.mul (g.pn l)).add (g.pn j))
lemma cbnd (l j:Mm):Bnd n (g.Q*rt n g.R.card (g.b-1) l j)
 (2+(max (1001+(10-1000*(l:ℤ))) (-799+(10-1000*(j:ℤ)))+1)):=by
 unfold rt;rw[dZ,eV g.Q,<-aT g.Q];exact(g.sc (cJ ..)).mul ((g.vm.mul (g.pn l)).add (g.qm.mul (g.pn j)))
lemma rhoAux (z:ℤ)(hz:g.x<=z/1000):
 Bnd n g.ρ (max (max (2+(max (z+(10-1000*2)) (10-1000*1)+1))
   (2+(max (1001+(10-1000*2)) (-799+(10-1000*0))+1))+1) (-989+(1+1))+1):=
 ((g.hbnd z hz 2 1).add (g.cbnd 2 0)).add
   (g.bm.mul (g.bb.pow.sub (O4 _) (d6 M9)))
lemma rho:Bnd n g.ρ (-470):=
 (g.rhoAux 1510 (by norm_num;linarith only[g.h.hi])).up _ (by decide)
lemma strong (e:g.Q≠0):Bnd n g.ρ (-520):=
 (g.rhoAux 1460 (by norm_num;linarith only[g.cut e])).up _ (by decide)
lemma data (h:i∈g.F):i.U.card<=g.b∧
 (i.U.card=g.b∨(i.U∈g.R.powersetCard (g.b-1)∧i.a<=g.Q)∨(i.U.card=2∧i.a<=g.B)):=by
 have:=g.hb;rcases g.info i h with a|a|a
 · exact⟨a.1.le,Or.inl a.1⟩
 · have m:=(O6 a.1).1
   have:=(O8 m).2;exact⟨by omega,Or.inr (Or.inl ⟨m,a.2.1⟩)⟩
 exact⟨by omega,Or.inr (Or.inr a)⟩
lemma os:g.O⊆g.F:=aJ ..
lemma ts:g.T⊆g.O:=cO
lemma rateAll (h:i∈g.F):load g.A g.O i<=g.ρ:=
 s5 g.h g.hr (g.data h).1 g.q g.bp
  (g.inj.mono (show(↑(insert i g.O):Set (Test n))⊆g.F from iH h g.os))
  λ _ a=>⟨(O6 a).2.1,(g.data (g.os a)).2⟩
lemma branch (hi:i∈g.F)(s:F⊆g.O){j l:Mm}(jl:j<=2)(ll:l<=3)
 (hk:k<=g.b) (kw:g.b<=k+1) (hr:85*n<=100*R.card)
 (qp:0<=Q) (a:∀ t∈F,t.U∈R.powersetCard k∧t.a<=Q∧
   l<=(t.U∩i.U).card∧(t.U∩i.U).card+j<=k):
 load g.A F i<=Q*rt n R.card k l j:=by
 exact uA g.h hr (g.data hi).1 hk kw jl ll
  (g.inj.mono (show(F:Set (Test n))⊆g.F from s.trans g.os)) qp
  (λ t h=>⟨(a t h).1,(O6 (s h)).2.1,(a t h).2.1⟩) λ t h _=>(a t h).2.2
end FieldG
lemma de (A:Mo n)(U:aG n):D A {U}=aY A U:=by simp[D,aA,aY]
lemma ds (A:Mo n)(U:aG n):D A {U}⊆aI U:=by rw[de];exact aO
lemma pg (A:Mo n)(U:aG n):
 p A {U}=pwr (occ A U)*cx U.card:=by
 rw[fS rfl,p,de,aY,cI,cI,aI];have e:=bO (U.powersetCard 2) (aA A);unfold pwr occ aI
 conv_rhs => rw[<-e,cr]
 field_simp
lemma pq (m:occ A U<=2):p A {U}<=4*cx U.card:=by
 rw[pg];exact aW ((fT (by norm_num:(1:Ml)<=2) m).trans_eq (by norm_num)) (cE _).le
lemma tB (h:(j.U∩i.U).card<=2):
 (D A {i.U}∩D A {j.U}).card<=1:=by
 have l:D A {i.U}∩D A {j.U}⊆aI (j.U∩i.U):=by
   intro e m;obtain⟨a,b⟩:=Q2 m;obtain⟨s,t⟩:=O8 (ds _ _ a);exact O9 ⟨subset_inter (O8 (ds _ _ b)).1 s,t⟩
 refine(aC l).trans ?_;rw[aI,aP];exact(cH _ h).trans (by decide)
namespace FieldG
variable (g:FieldG n)
include g
def δ (n:Mm):=aV n^540/(n:Ml)
lemma dm:Bnd n (δ n) (-460):=by
 have s:0<(n:Ml):=by linarith only[(bw g.h).1]
 have t:0<aV n:=by linarith only[g.big]
 exact Bnd.div (u:=-460) (v:=1000)
   (by unfold δ;rw[bI _ s.ne'];exact g.nat 540)
   (by unfold δ;positivity) eqn
lemma hn:2*g.b<=n:=by
 exact_mod_cast (show 2*(g.b:Ml)<=n by linarith only[(bw g.h).2.2.1,O4 (α:=Ml) g.b])
lemma gd:
 let m:=aV n^514+↑(g.b-1)
 Gd (g.H∪g.P) m∧0<= m∧2*(g.b:Ml)^2*m<=(n:Ml)*(2*δ n)∧
 2*(↑(g.b-1):Ml)^2*m<=(g.R.card:Ml)*(2*δ n):=by
 intro m;obtain⟨K,r,s⟩:=g.sh;have w:((g.b-1:Mm):Ml)<=aV n^514:=((P3 (cJ ..)).trans
   g.h.small.2.1).trans (ix (by linarith only[g.big]) (by decide))
 have t:0<aV n:=by linarith only[g.big]
 refine⟨Duo.wB g.lit.deg (Duo.x2 s),by unfold m;positivity,?_,?_⟩
 · unfold m δ;linarith only[g.slope,bj w (bH (g.b:Ml))]
 unfold m δ;linarith only[g.lit.e',bj w (bH (↑(g.b-1):Ml))]
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
lemma capCone (he:e∈aY (g.H∪g.P) univ)(s:Y⊆n8 univ e g.b)
 (a:∀ U∈Y,0<a6 g.H g.P U):Bnd n (Y.card*cx g.b) (-910):=by
 obtain⟨d,l,r,_⟩:=g.gd
 have w:=wY (y:=2*δ n) he (by have:=g.hb;omega) (by rw[bB];exact g.hn) l
   (by rw[bB];exact r) d s (by
     intro U h;obtain⟨f,q⟩:=P8 (a U h);obtain⟨z,v⟩:=Q2 q;rw[aA,bX];exact⟨f,Q3 ⟨z,cF _ (P0 v).1⟩⟩)
 rw[bB] at w;have j:=g.dbl.mul g.dm
 exact((g.tm.mul j).sub (ak (O4 _) (cE _).le) w).up _ (by decide)
set_option maxHeartbeats 1200000 in
lemma few (hi:i∈g.F)(s:F⊆g.O)
 (a:∀ j∈F,touch g.A i j∧(j.U∩i.U).card<=2∧j.U.card=g.b∧
   M8 (D g.H g.P) (D g.H {i.U})∧0<a6 g.H g.P j.U):
 Bnd n (load g.A F i) (-900):=by
 have w (j) (m:j∈F):∃ e∈aI i.U,j∈F.filter (λ v=>e∈D g.A {i.U}∧e∈D g.A {v.U}):=by
   obtain⟨e,t,u⟩:=S5 (a _ m).1.2;exact⟨e,ds _ _ t,O7 ⟨m,t,u⟩⟩
 have r (e) (_:e∈aI i.U):
     (∑ j∈F with e∈D g.A {i.U}∧e∈D g.A {j.U},rel g.A i j)<=aV n^(-909:ℤ):=by
   let L:=F.filter λ j=>e∈D g.A {i.U}∧e∈D g.A {j.U};by_cases l:L.Nonempty
   · obtain⟨t,h⟩:=l
     obtain⟨f,o,_⟩:=O6 h;have z:e∈aY (g.H∪g.P) univ:=by
       rcases g.ha with q|q
       · rw[q] at o
         have u:=(a t f).2.2.2.1;have ne:e∉D g.H g.P:=disjoint_right.mp u o;obtain⟨d,m⟩:=P0 o;rw[aY,aA,bX];exact P1 ⟨cR _ d,λ v=>(S1 v).elim m
           λ y=>ne (P1 ⟨y,m⟩)⟩
       rw[q] at o;exact P1 ⟨cR _ (P0 o).1,(P0 o).2⟩
     have d:L⊆F:=aJ ..;have y:=g.capCone (Y:=L.image Test.U) z (by
       intro U p;obtain⟨j,m,rfl⟩:=Q0 p;exact O7 ⟨O9 ⟨bT _,(a j (d m)).2.2.1⟩,
         (O8 (ds _ _ (O6 m).2.2)).1⟩) (by
       intro U p;obtain⟨j,m,rfl⟩:=Q0 p;exact(a _ (d m)).2.2.2.2)
     rw[eY (g.inj.mono (show(L:Set (Test n))⊆g.F from
       d.trans (s.trans g.os)))] at y
     refine aM (b:=∑ _∈L,8*cx g.b) (aE ?_) ?_
     · intro j m
       obtain⟨q,v,c,_⟩:=a _ (d m);have p:=pq (O6 (s (d m))).2.1;rw[c] at p;have u:pwr (D g.A {i.U}∩D g.A {j.U}).card<=2:=
         (fT (by norm_num:(1:Ml)<=2) (tB v)).trans_eq (by norm_num)
       apply gs _ (pp g.A {i.U});rw[j8 q,vP];have b:=bk u p (pp ..).le (by norm_num)
       refine(aW j.hi (ak (ak (by unfold pwr;positivity) (pp ..).le) (pp ..).le)).trans ?_
       linarith only[bj b (pp g.A {i.U}).le]
     rw[M3,aD,dZ];exact((g.cst (y:=8) (by norm_num) (by norm_num)).mul y).l
   rw[show F.filter (λ j=>e∈D g.A {i.U}∧e∈D g.A {j.U})=∅ from T7 l,
     sum_empty]
   have t:0<aV n:=(by linarith only[g.big]);positivity
 have y:= (ThinCalc.VQ (f:=rel g.A i) w (d7 _ _)).trans (aE r);rw[M3,aD,aI,aP] at y;have t:=g.bb.pow.sub (show 0<=d i.U.card from O4 _) (d6 (P3 (g.data hi).1));have b:Bnd n (aV n^(-909:ℤ)) (-909):=⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩
 exact((t.mul b).sub (f6 ..) y).up _ (by decide)
def danger (g:FieldG n)(i j:Test n):=
 touch g.A i j∧(¬wT g.A i j∨(i.U.card=g.b∧M8 (D g.H g.P) (D g.H {i.U})∧
  (0<a6 g.H g.P j.U∨j.U.card=g.b-1)))
set_option maxHeartbeats 2000000 in
lemma rateBad (hi:i∈g.F)(s:F⊆g.O)(z:∀ j∈F,g.danger i j):
 Bnd n (load g.A F i) (if i.U.card=g.b then -750 else -1400):=by
 let L:=F.filter λ j=>j.U.card=g.b∧(j.U∩i.U).card<=2;let V:=F.filter λ j=>j.U.card=g.b∧3<=(j.U∩i.U).card;let W:=F.filter λ j=>j.U.card=g.b-1;have a:8<=g.b:=g.hb;have il:=(g.data hi).1;have m (j) (h:j∈F):j.U.card≠2:=by
   intro e;have y:=(z _ h).2.resolve_left (λ q=>q (Or.inl (tB
     ((aC aN).trans_eq e))))
   have u:¬M8 (aI j.U) (D g.H g.P):=by
     rw[aQ];exact nonempty_iff_ne_empty.mp (P8 (y.2.2.resolve_right (by omega)))
   obtain⟨f,p,t⟩:=S5 u;obtain⟨b,c⟩:=O8 p;have eq:=aL b (by rw[e,c])
   obtain⟨r,o,h⟩:=S5 (z j h).1.2;obtain⟨b,d⟩:=O8 (ds _ _ h);have ef:=aL b (by rw[e,d])
   have h₁:D g.A {i.U}⊆D g.H {i.U}:=by
     rcases g.ha with r|r
     · rw[r]
     rw[r,l8,de];exact dk (Subset.refl _) fK
   exact Q6 y.2.1 ((eq.trans ef.symm) ▸ t) (h₁ o)
 have cl (j) (h:j∈F) (ne:j.U.card≠g.b):
     j.U∈g.R.powersetCard (g.b-1)∧j.a<=g.Q:=
   ((g.data (g.os (s h))).2.resolve_left ne).resolve_right (λ r=>m _ h r.1)
 have sub:F⊆L∪V∪W:=by
   intro j h;simp only[L,V,W,bF,ac,h,jF];by_cases y:j.U.card=g.b
   · omega
   exact Or.inr (O8 (cl j h y).1).2
 have cost:load g.A F i<=load g.A L i+load g.A V i+load g.A W i:=by
   have y (X Y:Clan n):load g.A (X∪Y) i<=load g.A X i+load g.A Y i:=
     (bJ (f6 g.A (X∩Y) i)).trans_eq (fP ..)
   exact(ao sub (λ j _ _=>d7 g.A i j)).trans
     ((y _ _).trans (N1 (y _ _) M9))
 have l (j) (h:j∈L):i.U.card=g.b∧M8 (D g.H g.P) (D g.H {i.U})∧0<a6 g.H g.P j.U:=
   by
     obtain⟨u,v,w⟩:=(z _ (O6 h).1).2.resolve_left λ q=>q (Or.inl (tB (O6 h).2.2));exact⟨u,v,w.resolve_right (by have:=(O6 h).2.1;omega)⟩
 have ll:Bnd n (load g.A L i) (if i.U.card=g.b then -900 else -1500):=by
   split
   · exact g.few hi ((aJ ..).trans s) λ j h=>
       ⟨(z j (O6 h).1).1,(O6 h).2.2,(O6 h).2.1,(l j h).2⟩
   next ne=>
     rw[show L=∅ from kK (λ j h=>ne (l j h).1),load,sum_empty];exact⟨g.big,M9,by have t:0<aV n:=(by linarith only[g.big]);positivity⟩
 have diff (j) (h:j∈F) (u:j.U⊆i.U) (d:i.U.card<=j.U.card):False:=
   (z _ h).1.1 (g.inj hi (g.os (s h)) (aL u d).symm)
 have v:=g.branch (F:=V) hi ((aJ ..).trans s)
   (show(if i.U.card=g.b then 1 else 2)<=2 by split <;> decide)
   (by decide:3<=3) M9 (by omega)
   (show 85*n<=100*(univ:aG n).card by rw[bB];omega) N9 (by
     intro j h;obtain⟨r,k,q⟩:=O6 h;refine⟨O9 ⟨bT _,k⟩,j.hi,q,?_⟩;have il':=(aC (show j.U∩i.U⊆i.U from cO))
     split
     · by_contra! m
       exact diff _ r (inter_eq_left.mp (aL aN (by omega))) (by omega)
     next ne=>
       by_contra! v;have u:i.U⊆j.U:=fJ.mp (aL cO (by omega))
       have b:=((z _ r).2.resolve_right (λ p=>ne p.1));apply b
       right
       rw[de,de];exact dk (bD u) (Subset.refl _))
 rw[bB,N2] at v;have w:=g.branch (F:=W) hi ((aJ ..).trans s)
   (show(if i.U.card=g.b then 0 else 1)<=2 by split <;> decide)
   (show(if i.U.card=g.b then 2 else 3)<=3 by split <;> decide)
   (cJ g.b 1) (by omega) g.hr g.q (by
     intro j h;obtain⟨r,k⟩:=O6 h;refine⟨(cl _ r (by omega)).1,(cl _ r (by omega)).2,?_,?_⟩
     · split
       · obtain⟨e,u,y⟩:=sH (z _ r).1
         obtain⟨l,f⟩:=O8 y;exact f.symm.le.trans (aC (subset_inter l (O8 u).1))
       next ne=>
         by_contra! y;exact((z _ r).2.resolve_right (λ p=>ne p.1)) (Or.inl (tB (by omega)))
     split
     · exact(aC aN).trans_eq k
     by_contra! y;exact diff _ r (inter_eq_left.mp (aL aN (by omega))) (by omega))
 have h:g.x<=(1510:ℤ)/ (1000:Ml):=by norm_num;linarith only[g.h.hi]
 by_cases e:i.U.card=g.b
 · simp only[aZ e] at ll v w ⊢
   exact(((ll.add ((g.hbnd _ h 3 1).sub (f6 ..) v)).add
     ((g.cbnd 2 0).sub (f6 ..) w)).sub (f6 ..) cost).up _ (by decide)
 simp only[bA e] at ll v w ⊢;exact(((ll.add ((g.hbnd _ h 3 2).sub (f6 ..) v)).add
   ((g.cbnd 3 1).sub (f6 ..) w)).sub (f6 ..) cost).up _ (by decide)
lemma oadd (U:aG n):occ g.A U<=occ g.H U+a6 g.H g.P U:=by
 rcases g.ha with e|e
 · rw[e];omega
 rw[e,occ,occ,a6];refine aM (aC ?_) (dK _ _);simp only[jB,bF,aR,D,ag,aA,bX];grind
lemma eh (m:i∈g.E):i.U.card=g.b∧i.U∈iA g.b g.H∧
   M8 (D g.H g.P) (D g.H {i.U})∧D g.A {i.U}=aY g.H i.U:=by
 obtain⟨h,q⟩:=P0 m;have v:i∉g.I:=λ l=>q (dG _ l);have y:=g.far i h v;have o:¬(occ g.A i.U<=2∧(i.U.card=g.b-> occ g.H i.U<=1)):=
   λ a=>q (cF _ (O7 ⟨h,a⟩))
 have a:a6 g.H g.P i.U=0:=by
   rw[a6,gx,<-aQ];exact Q7 λ e a b=>Q6 y b
     (by rw[de];exact P1 ⟨a,(P0 b).2⟩)
 have r:=g.oadd i.U;have l:2<=occ g.H i.U:=by omega
 have f:=g.hb;rcases g.info i h with k|k|k
 · refine⟨k.1,O7 ⟨k.2,l⟩,y,?_⟩
   rcases g.ha with e|e
   · rw[e,de]
   rw[e,l8];rw[de] at y;ext t;have t':t∈D g.H g.P->t∉aY g.H i.U:=λ h=>Q6 y h;simp only[aY,D,ag,bF] at t' ⊢;tauto
 · exact(v k.2.2.1).elim
 have z:=aC (show aI i.U∩aA g.H⊆aI i.U from aN);rw[aI,aP,k.1] at z;exact False.elim (by unfold occ at l;exact(by decide:¬2<=cS 2 2) (l.trans z))
lemma jh (m:i∈g.J):g.A=g.H∪g.P∧M8 (aI i.U) (aA g.H)∧topHit g.b g.P i.U∧
 (i.U.card=g.b∨(i.U.card=g.b-1∧i.a<=g.Q∧i.U∈g.P∧D g.A {i.U}=∅)):=by
 obtain⟨h,q⟩:=P0 m;have o:¬(occ g.A i.U<=2∧(i.U.card=g.b-> occ g.H i.U<=1)):=
   λ a=>q (O7 ⟨g.sub h,a⟩)
 have b:=g.hb;have a:=g.oadd i.U;have k:occ g.H i.U<=1:=by
   rcases g.info _ (g.sub h) with z|z|z
   · exact(g.near _ h (by omega)).2 z.1
   · have y:=(O6 z.1).2
     rw[occ,R5 y,dY];decide
   unfold occ;refine(aC aN).trans ?_;rw[aI,aP,z.1];decide
 have f:g.A≠g.H:=by intro t;rw[t] at o;omega
 have r:=g.ha.resolve_left f;have d:2<=a6 g.H g.P i.U:=by omega
 obtain⟨u,F,l,v,s⟩:=(of_decide_eq_true (g.sel i h f)).resolve_left (not_le.mpr (by exact d))
 refine⟨r,u,⟨F,l,v,s⟩,?_⟩;rcases g.info _ (g.sub h) with z|z|z
 · exact Or.inl z.1
 · have y:=(O8 (O6 z.1).1).2
   have w:=aL s (by omega)
   subst F;refine Or.inr ⟨y,z.2.1,l,?_⟩;rw[r,l8,eE];exact λ e t=>cF _ (Q9 ⟨i.U,l,t⟩)
 have:=aC s;omega
lemma image (s:F⊆g.F)(f:aG n->Ml)(h:∀ i∈F,a9 g.A i<=f i.U):
 l9 g.A F<=∑ U∈F.image Test.U,f U:=by
 rw[gV (g.inj.mono (show(F:Set (Test n))⊆g.F from s))];exact aE h
lemma pos (F:Clan n):0<=l9 g.A F:=M6 λ _ _=>b8 ..
lemma eMass:Bnd n (l9 g.A g.E) 560:=by
 have m:=g.image (F:=g.E) aO (λ U=>cI (aY g.H U)) λ i h=>by
   rw[a9,p,(g.eh h).2.2.2];exact dQ (by unfold cI pwr;positivity) i.hi
 have s:g.E.image Test.U⊆iA g.b g.H:=by
   intro U a;obtain⟨i,h,rfl⟩:=Q0 a;exact(g.eh h).2.1
 refine(Bnd.ofN g.h 560).sub (g.pos _) (m.trans ?_);refine(ao s (λ _ _ _=>by unfold cI pwr;positivity)).trans
   (g.ex.trans_eq ?_)
 norm_num
def X (g:FieldG n):=g.T.filter λ i=>i.U.card=g.b
def Yc (g:FieldG n):=g.T.filter λ i=>i.U.card=g.b-1
def Z (g:FieldG n):=g.T.filter λ i=>i.U.card=2
def S (g:FieldG n):=g.J.filter λ i=>i.U.card=g.b
def C (g:FieldG n):=g.J.filter λ i=>i.U.card≠g.b
lemma it:g.I=g.T∪g.J:=by
 ext i;simp only[T,J,aR,bF,ag];tauto
lemma jc:g.J=g.S∪g.C:=by
 ext i;simp only[S,C,bF,ac];tauto
lemma xyz:g.T=g.X∪g.Yc∪g.Z:=by
 ext i;simp only[X,Yc,Z,bF,ac];refine⟨λ h=>?_,by tauto⟩
 rcases (g.data (g.os (g.ts h))).2 with v|v|v
 · exact .inl (.inl ⟨h,v⟩)
 · exact .inl (.inr ⟨h,(O8 v.1).2⟩)
 exact .inr ⟨h,v.1⟩
lemma xMass:Bnd n (l9 g.A g.X) 542:=by
 have a:=g.hb;have s:g.X⊆g.T:=aJ ..;let L:=g.X.image Test.U;have w:=g.image (s.trans (g.ts.trans g.os)) (λ U=>(a6 g.H g.P U:Ml)*cx g.b*4)
   λ i h=>by
     have c:=(O6 h).2;have v:=pq (O6 (g.ts (s h))).2.1;rw[c] at v;have j:1<=(a6 g.H g.P i.U:Ml):=by
       exact_mod_cast (g.near i (Q2 (s h)).1 (by omega)).1
     have u:=aW j (cE g.b).le;exact(dQ (pp ..).le i.hi).trans (v.trans (by linarith only[u]))
 have y:L⊆(univ:aG n).powersetCard g.b:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact O9 ⟨bT _,(O6 q).2⟩
 have l:=w.trans (ao y (λ _ _ _=>by have:=cE g.b;positivity))
 rw[<-M5,<-oq,xL (show D g.H g.P⊆aI univ from
   aO.trans (cR _)) (by omega),bB] at l
 exact((g.wm.mul g.tm).mul (g.cst (y:=4) (by norm_num) (by norm_num))).sub (g.pos _) l
lemma zInfo (h:i∈g.Z):i.U∈D g.H g.P∧a9 g.A i<=g.B:=by
 obtain⟨m,e⟩:=O6 h;have hb:=g.hb;have y:=(g.data (g.os (g.ts m))).2;have j:i.a<=g.B:=by
   rcases y with k|k|k
   · omega
   · have:=(O8 k.1).2;omega
   exact k.2
 obtain⟨u,f⟩:=P8 (g.near _ (Q2 m).1 (by omega)).1
 obtain⟨l,t⟩:=Q2 f;obtain⟨d,c⟩:=O8 l;have y:p g.A {i.U}<=1:=by
   unfold p cI;rw[eZ];exact inv_le_one_of_one_le₀ (aM (ej (O4 _)) (rT _))
 exact⟨(aL d (by omega)) ▸ t,(eT i.lo y).trans j⟩
lemma zMass:Bnd n (l9 g.A g.Z) 12:=by
 have u:=g.image ((show g.Z⊆g.T from aJ ..).trans (g.ts.trans g.os))
   (λ _=>g.B) λ _ h=>(g.zInfo h).2
 have y:g.Z.image Test.U⊆D g.H g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.zInfo q).1
 rw[M3,aD] at u;exact(g.wm.mul g.bm).sub (g.pos _) (u.trans (aW (P3 (aC y)) g.bp))
lemma yMass:l9 g.A g.Yc<=4*(g.Q*nu g.R.card (g.b-1)):=by
 have b:=g.hb;have w (i) (h:i∈g.Yc):i.U∈g.R.powersetCard (g.b-1)∧i.a<=g.Q:=by
   obtain⟨m,e⟩:=O6 h;rcases (g.data (g.os (g.ts m))).2 with l|l|l
   · omega
   · exact l
   omega
 have u:=g.image ((show g.Yc⊆g.T from aJ ..).trans (g.ts.trans g.os))
   (λ _=>g.Q*(4*cx (g.b-1))) λ i h=>by
     have v:=pq (O6 (g.ts (O6 h).1)).2.1;rw[(O6 h).2] at v;exact bk (w _ h).2 v (pp ..).le g.q
 have y:g.Yc.image Test.U⊆g.R.powersetCard (g.b-1):=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(w _ q).1
 refine(u.trans (ao y
   (λ _ _ _=>by have:=g.q;have:=cE (g.b-1);positivity))).trans_eq ?_
 rw[M3,aD,aP,nu,cx];ring
lemma ym:Bnd n (l9 g.A g.Yc) 1002:=
 ((g.cst (y:=4) (by norm_num) (by norm_num)).mul g.vm).sub (g.pos _) g.yMass
lemma scase (m:i∈g.S):
 i.U∈n7 g.b g.H g.P∧p g.A {i.U}=1/pwr (g.b-1):=by
 obtain⟨w,c⟩:=O6 m;obtain⟨a,k,l,_⟩:=g.jh w;have f:i.U∈fans g.b g.P:=O7 ⟨O9 ⟨bT _,c⟩,l⟩;obtain⟨_,_,z⟩:=g.sh;exact⟨O7 ⟨f,k⟩,by rw[a];exact t9 (by have:=g.hb;omega) (pu z).1 f k⟩
lemma sMass:Bnd n (l9 g.A g.S) 3:=by
 have u:=g.image ((show g.S⊆g.J from aJ ..).trans (aO.trans g.sub))
   (λ _=>1/pwr (g.b-1)) λ i h=>by
     rw[a9,(g.scase h).2];exact dQ (by unfold pwr;positivity) i.hi
 have y:g.S.image Test.U⊆n7 g.b g.H g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.scase q).1
 rw[M3,aD] at u;obtain⟨_,_,z⟩:=g.sh;obtain⟨l,_,k⟩:=rU g.h g.lit.deg z g.ad g.hb;exact(g.nn.pow.mul g.coinC).sub (g.pos _) (u.trans (aW
   ((P3 (aC y)).trans (l.trans ((aW k (O4 _)).trans_eq (sq _).symm)))
   g.coinC.p))
lemma cold (m:i∈g.C):i.a<=g.Q∧i.U∈g.P∧D g.A {i.U}=∅:=
 ((g.jh (O6 m).1).2.2.2.resolve_left (O6 m).2).2
lemma cMass:Bnd n (l9 g.A g.C) 201:=by
 have u:=g.image ((show g.C⊆g.J from aJ ..).trans (aO.trans g.sub))
   (λ _=>g.Q) λ i h=>by
     rw[a9,p,(g.cold h).2.2];simpa[cI,pwr] using (g.cold h).1
 have y:g.C.image Test.U⊆g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.cold q).2.1
 rw[M3,aD] at u;obtain⟨_,_,z⟩:=g.sh;exact(g.nn.mul g.qm).sub (g.pos _) (u.trans (aW
   (P3 ((aC y).trans (pu z).2.1)) g.q))
lemma reprS (a:i∈g.S):∃ w∈stars (g.b-1) g.H g.P,
 i.U=insert w.2 w.1∧D g.A {i.U}=jN w.1 w.2:=by
 obtain⟨y,r⟩:=O6 a;obtain⟨e,h,⟨F,f,c,t⟩,_⟩:=g.jh y;have hb:=g.hb;obtain⟨v,q⟩:=card_eq_one.mp (show(i.U\F).card=1 by rw[dV t,r,c];omega)
 have w:i.U=insert v F:=by rw[<-singleton_union,<-q,jL t]
 have l:v∉F:=(P0 (show v∈i.U\F by rw[q];simp)).2
 refine⟨(F,v),O7 ⟨S8 ⟨f,hR _⟩,c,l,w ▸ h⟩,w,?_⟩;change D g.A {i.U}=aI (insert v F)\aI F;rw[e,l8,<-w];have z:aI i.U∩aA g.P=aI F:=by
   obtain⟨_,_,s⟩:=g.sh;have m:occ g.P i.U=(g.b-1).choose 2:=by
     have j:=t8 (pu s).1 (O6 (g.scase a).1).1 h;have eq:aI i.U∩D g.H g.P=aI i.U∩aA g.P:=by
       ext p;simp only[aR,D,ag];exact⟨λ a=>⟨a.1,a.2.1⟩,λ a=>⟨a.1,a.2,Q6 h a.1⟩⟩
     rw[a6,eq] at j;exact j
   apply Eq.symm;exact aL (λ p a=>Q3
     ⟨bD t a,Q9 ⟨F,f,a⟩⟩)
     (by change occ g.P i.U<=_;rw[m,aI,aP,c])
 rw[<-z];ext p;simp only[aR,bF,ag];exact⟨λ y=>⟨y.1,λ t=>y.2 (Or.inr t.2)⟩,
   λ y=>⟨y.1,λ t=>t.elim (Q6 h y.1) (λ l=>y.2 ⟨y.1,l⟩)⟩⟩
def joint (A:Mo n)(L N:Clan n):=∑ i∈L,a9 A i*load A N i
omit g in
lemma zh (A:Mo n)(L N:Clan n):joint A L N=joint A N L:=by
 simpa[load,joint] using rz A L N (λ _=>1)
omit g in
lemma Jx (A:Mo n)(L N:Clan n):0<=joint A L N:=
 M6 λ _ _=>ak (b8 ..) (f6 ..)
set_option maxHeartbeats 1000000 in
lemma jEx:Bnd n (joint g.A g.S g.E) (-100):=by
 let V:=stars (g.b-1) g.H g.P;let w:=λ z:aG n×Fin n=>jN z.1 z.2;let E:=iA g.b g.H;let c:=λ L=>∑ U∈E with ¬M8 (aY g.H U) L,cI (aY g.H U∪L)
 have pc (L):0<=c L:=M6 λ _ _=>by unfold cI pwr;positivity
 have : Nonempty (Fin n):=⟨⟨0,P6 (show 0<(n:Ml) by linarith only[(bw g.h).1])⟩⟩
 choose! f m e using λ(i:Test n) (h:i∈g.S)=>g.reprS h
 have u:g.S.image f⊆V:=by
   intro z h;obtain⟨i,h1,rfl⟩:=Q0 h;exact m _ h1
 have inj:gr f (g.S:Set (Test n)):=by
   have l:g.S⊆g.F:=(aJ ..).trans (aO.trans g.sub);intro i a j b q;exact g.inj (l a) (l b) (by rw[(e _ a).1,(e _ b).1,q])
 have y:(∑ z∈g.S.image f,c (w z))<=bE n (-1/10):=
   (ao u λ _ _ _=>pc _).trans g.ad.2.2.2
 rw[gV inj] at y;refine(Bnd.ofN g.h (-100)).sub (Jx ..) (aM (aE ?_) (y.trans_eq (by norm_num)))
 intro i h;let L:=g.E.filter (touch g.A i);have l:L⊆g.E:=aJ ..;have t:load g.A g.E i=load g.A L i:=by
   refine(dT l ?_).symm;exact λ j a b=>bA λ y=>b (O7 ⟨a,y⟩)
 have s:L.image Test.U⊆E.filter (λ U=>¬M8 (aY g.H U) (w (f i))):=by
   intro U q;obtain⟨j,a,rfl⟩:=Q0 q;obtain⟨_,b,_,r⟩:=g.eh (l a);refine O7 ⟨b,?_⟩;rw[<-r,show w (f i)=D g.A {i.U} from(e i h).2.symm,disjoint_comm];exact(O6 a).2.2
 rw[t,load,M4];refine aM ?_ (ao s
   (f:=λ U=>cI (aY g.H U∪w (f i))) (λ _ _ _=>by unfold cI pwr;positivity))
 rw[gV (g.inj.mono (show(L:Set (Test n))⊆g.F from l.trans aO))];refine aE λ j a=>?_;rw[a9,aT,j8 (O6 a).2,<-aT];refine(dQ (pp ..).le (mul_le_one₀ i.hi j.lo j.hi)).trans_eq ?_;rw[p,e3,(g.eh (l a)).2.2.2,(e _ h).2,union_comm]
omit g in
lemma sJ {v:Fin n}(q:e∈jN U v):
 v∈e∧(e.erase v).Nonempty∧e.erase v⊆U:=by
 obtain⟨m,y⟩:=P0 q;obtain⟨s,c⟩:=O8 m;have a:v∈e:=by
   by_contra l;exact y (O9 ⟨λ w h=>(T6 (s h)).resolve_left
     (λ z=>l (z ▸ h)),c⟩)
 exact⟨a,P8 (by rw[eB a,c];decide),
   λ _ h=>(T6 (s (T0 h).2)).resolve_left (T0 h).1⟩
set_option maxHeartbeats 1000000 in
lemma starRow (hi:i∈g.S):Bnd n (load g.A g.S i) (-990):=by
 obtain⟨_,_,sh⟩:=g.sh;obtain⟨⟨F,v⟩,h,e,d⟩:=g.reprS hi;let L:=g.S.filter (touch g.A i);have s:L⊆g.S:=aJ ..;have x:g.S⊆g.F:=(aJ ..).trans (aO.trans g.sub);have info (j) (a:j∈L):j.U∈(g.P×ˢi.U).image (λ z=>insert z.2 z.1)∧
     (D g.A {i.U}∩D g.A {j.U}).card<=1:=by
   obtain⟨⟨G,w⟩,l,u,y⟩:=g.reprS (s a);have r:G∈g.P:=(S7 (O6 l).1).1;have q:=(O6 a).2;obtain⟨p,b,t⟩:=S5 q.2;rw[d] at b;rw[y] at t;have wi:w∈i.U:=by rw[e];exact(O8 (P0 b).1).1 (sJ t).1
   refine⟨Q1 ⟨(G,w),S8 ⟨r,wi⟩,u.symm⟩,?_⟩;have ne:v≠w:=by
     intro eq;subst w;have nt:F≠G:=λ c=>q.1 (g.inj (x hi) (x (s a)) (by rw[e,u];simp[c]))
     have z:M8 F G:=(pu sh).1 (S7 (O6 h).1).1 r nt;obtain⟨k,m⟩:=(sJ b).2.1;exact Q6 z ((sJ b).2.2 m) ((sJ t).2.2 m)
   rw[d,y];refine(aC (show jN F v∩jN G w⊆{{v,w}} from ?_)).trans_eq (gj _);intro a m;obtain⟨b,t⟩:=Q2 m;have c:({v,w}:aG n)⊆a:=iH (sJ b).1 (S6 (sJ t).1);exact eg.mpr (aL c
     (by rw[(O8 (P0 b).1).2,kZ ne])).symm
 have c:L.card<=g.P.card*i.U.card:=by
   have r:=aC (show L.image Test.U⊆(g.P×ˢi.U).image (λ z=>insert z.2 z.1) by
     intro U h;obtain⟨j,a,rfl⟩:=Q0 h;exact(info j a).1)
   rw[eY (g.inj.mono (show(L:Set (Test n))⊆g.F from s.trans x))] at r;exact r.trans (iX.trans_eq (iT ..))
 have p:Bnd n L.card 1001:=(g.nn.mul g.bb).sub (O4 _) (by
   exact_mod_cast c.trans (ig (pu sh).2.1 (g.data (x hi)).1))
 have t:load g.A g.S i=load g.A L i:=(dT s (λ j a b=>
   bA λ y=>b (O7 ⟨a,y⟩))).symm
 rw[t];refine((p.mul (g.dbl.mul g.coinC)).sub (f6 ..) ?_).up _ (by decide)
 rw[<-aD,<-M3];refine aE λ j a=>?_;apply gs _ (pp g.A {i.U});rw[j8 (O6 a).2];refine(dQ (pp ..).le j.hi).trans ?_;rw[vP,(g.scase (s a)).2,cY (pwr _),aT];exact bj (aW ((fT (by norm_num:(1:Ml)<=2) (info _ a).2).trans_eq (by norm_num))
   g.coinC.p) (pp ..).le
omit g in
lemma rZ {f:Test n->Ml}(p:∀ i,0<=f i)
 (a:Bnd n (∑ i∈F,f i) u) (b:Bnd n (∑ i∈I,f i) v):
 Bnd n (∑ i∈F∪I,f i) (max u v+1):=
 (a.add b).sub (M6 λ i _=>p i)
  ((bJ (M6 (s:=F∩I) λ i _=>p i)).trans_eq (fP ..))
lemma parts {f:Test n->Ml}(p:∀ i,0<=f i)(z:ℤ)
 (x:Bnd n (∑ i∈g.X,f i) z) (y:Bnd n (∑ i∈g.Yc,f i) z)
 (b:Bnd n (∑ i∈g.Z,f i) z) (s:Bnd n (∑ i∈g.S,f i) z)
 (c:Bnd n (∑ i∈g.C,f i) z):
 Bnd n (∑ i∈g.I,f i) (z+3):=by
 rw[g.it,g.xyz,g.jc];exact(rZ p (rZ p (rZ p x y) b) (rZ p s c)).up _ (by omega)
lemma mReg (h:i∈g.O)(c:g.b-1<= i.U.card):Bnd n (a9 g.A i) (-1996):=by
 have l:g.b-1<= i.U.card.choose 2:=by
   have v:=g.hb;have w:=cH 2 c;have e:((g.b-1:Mm):Ml)<=(cS (g.b-1) 2:Ml):=by
     rw[cG];nlinarith[(show(7:Ml)<=↑(g.b-1) by exact_mod_cast (show 7<=g.b-1 by omega))]
   exact(P2 e).trans w
 refine((g.cst (y:=4) (by norm_num) (by norm_num)).mul g.coinC).sub (b8 ..)
   ((dQ (pp ..).le i.hi).trans
     ((pq (O6 h).2.1).trans (bj ?_ (by norm_num))))
 rw[fS (U:=i.U) rfl,cI,aI,aP];exact bV (by unfold pwr;positivity) (fT (by norm_num) l)
lemma sqPart (a:Bnd n (l9 g.A F) u)(h:∀ i∈F,Bnd n (a9 g.A i) v):
 Bnd n (∑ i∈F,a9 g.A i^2) (u+v):=by
 refine(a.mul (show Bnd n (aV n^v) v from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub
   (M6 λ _ _=>bH _) ?_
 rw[l9,M5];exact aE λ i a=>by rw[sq];exact bj (h i a).l (b8 ..)
lemma squares:Bnd n (o9 g.A g.I) (-497):=by
 apply g.parts (f:=λ i=>a9 g.A i^2) (λ _=>bH _) (-500)
 · exact(g.sqPart (v:=-1996) g.xMass λ i h=>
     g.mReg (g.ts (O6 h).1) (by rw[(O6 h).2];omega)).up _ (by decide)
 · exact(g.sqPart (v:=-1996) g.ym λ i h=>
     g.mReg (g.ts (O6 h).1) (O6 h).2.ge).up _ (by decide)
 · exact(g.sqPart (v:=-989) g.zMass λ i h=>
     g.bm.sub (b8 ..) (g.zInfo h).2).up _ (by decide)
 · exact(g.sqPart (v:=-1997) g.sMass λ i h=>g.coinC.sub (b8 ..)
     ((dQ (pp ..).le i.hi).trans_eq (g.scase h).2)).up _ (by decide)
 exact(g.sqPart (v:=-799) g.cMass λ i h=>g.qm.sub (b8 ..) (by
   rw[a9,p,(g.cold h).2.2];simpa[cI,pwr] using (g.cold h).1)).up _ (by decide)
lemma pileRate:Bnd n (l9 g.A g.I*g.ρ^2) (-30):=by
 have t:=g.rho.pow;have r:Bnd n (l9 g.A g.Yc*g.ρ^2) (-38):=by
   by_cases a:g.Q=0
   · have u:=g.yMass
     rw[a,eL,ei] at u;rw[u.antisymm (g.pos _),eL];exact⟨g.big,M9,by have l:0<aV n:=(by linarith only[g.big]);positivity⟩
   exact g.ym.mul (g.strong a).pow
 rw[l9,M5];unfold l9 at r;have j:=g.xMass.mul t;have k:=g.zMass.mul t;have l:=g.sMass.mul t;have c:=g.cMass.mul t;unfold l9 at j k l c;rw[M5] at r j k l c;exact g.parts (λ i=>ak (b8 ..) (bH _)) (-33)
   (j.up _ (by decide)) (r.up _ (by decide)) (k.up _ (by decide))
   (l.up _ (by decide)) (c.up _ (by decide))
lemma jMass:Bnd n (l9 g.A g.J) 202:=by
 rw[g.jc];exact rZ (b8 _) g.sMass g.cMass
lemma outside:Bnd n (l9 g.A (g.F\g.O)*g.ρ^2) (-379):=by
 have t:g.F\g.O⊆g.J∪g.E:=by
   intro i;simp only[J,E,bF,ag];tauto
 exact((rZ (b8 g.A) g.jMass g.eMass).sub (g.pos _) (ao t
   λ _ _ _=>b8 ..)).mul g.rho.pow
lemma jCold (F:Clan n):joint g.A g.J F=joint g.A g.S F:=by
 refine(dT (aJ ..) ?_).symm;intro i h v;have w:i∈g.C:=O7 ⟨h,λ k=>v (O7 ⟨h,k⟩)⟩;have d (j:Test n):¬touch g.A i j:=λ a=>a.2 (by rw[c6,(g.cold w).2.2];simp)
 simp only[load,rel,bA (d _),sum_const_zero,ei]
lemma jo:Bnd n (joint g.A g.J g.O) (-268):=by
 refine(g.jMass.mul g.rho).sub (Jx ..) ?_;rw[l9,M5];exact aE λ _ h=>bj (g.rateAll (g.sub (P0 h).1)) (b8 ..)
lemma jj:Bnd n (joint g.A g.J g.J) (-987):=by
 rw[g.jCold,zh,g.jCold];refine(g.sMass.mul (show Bnd n (aV n^(-990:ℤ)) (-990) from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (Jx ..) ?_
 rw[l9,M5];exact aE λ _ h=>bj (g.starRow h).l (b8 ..)
lemma et:Bnd n (joint g.A g.E g.T) (-190):=by
 refine(g.eMass.mul (show Bnd n (aV n^(-750:ℤ)) (-750) from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (Jx ..) ?_
 rw[l9,M5];refine aE λ i h=>bj ?_ (b8 ..);let L:=g.T.filter (touch g.A i);have s:L⊆g.T:=aJ ..;have t:load g.A g.T i=load g.A L i:=(dT s (λ j a b=>
   bA λ y=>b (O7 ⟨a,y⟩))).symm
 rw[t];have y:=g.rateBad (P0 h).1 (s.trans g.ts) (by
   intro j a;obtain⟨m,q⟩:=O6 a;refine⟨q,Or.inr ⟨(g.eh h).1,(g.eh h).2.2.1,?_⟩⟩;have d:=(Q2 m).1;by_cases l:j.U.card=g.b-1
   · exact Or.inr l
   exact Or.inl (g.near j d l).1)
 rw[(g.eh h).1,aZ rfl] at y;exact y.l
omit g in
lemma brp (A:Mo n)(F N:Clan n)(i:Test n):0<=m9 A F N i:=by
 refine M6 λ _ _=>?_;unfold m8;split;exact M9;exact d7 ..
omit g in
lemma bsp (A:Mo n)(F N I:Clan n):0<=j9 A F N I:=
 M6 λ _ _=>ak (b8 ..) (brp ..)
lemma regularPart (s:F⊆g.T)(a:Bnd n (l9 g.A F) u)
 (d:∀ i∈F,(if i.U.card=g.b then (-750:ℤ) else -1400)<=v):
 Bnd n (j9 g.A g.O g.O F) (u+v):=by
 refine(a.mul (show Bnd n (aV n^v) v from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (bsp ..) ?_
 rw[l9,M5];refine aE λ i h=>bj ?_ (b8 ..);have m:=g.ts (s h);let L:=g.O.filter λ j=>touch g.A i j∧¬wT g.A i j;have w:=g.rateBad (g.os m) (F:=L) (aJ ..) (by
   intro j a;exact⟨(O6 a).2.1,Or.inl (O6 a).2.2⟩)
 refine aM ?_ (w.up _ (d _ h)).l;unfold load L;rw[bv];refine aE λ j a=>?_;by_cases y:wT g.A i j
 · simp[m8,m,a,y]
 by_cases z:touch g.A i j <;> simp[m8,m,a,y,z,rel]
lemma regBad:Bnd n (j9 g.A g.O g.O g.T) (-206):=by
 have hb:=g.hb;have x:=g.regularPart (aJ ..) g.xMass (v:=-750)
    (by intro i h;rw[aZ (O6 h).2])
 have y:=g.regularPart (aJ ..) g.ym (v:=-1400)
    (by intro i h;rw[bA (by have:=(O6 h).2;omega)])
 have z:=g.regularPart (aJ ..) g.zMass (v:=-750) (by intro i h;split <;> decide)
 have p (i):=ak (b8 g.A i) (brp g.A g.O g.O i);rw[g.xyz];exact rZ p (rZ p x y) z
set_option maxHeartbeats 1200000 in
lemma bad:Bnd n (j9 g.A g.F g.O g.I) (-96):=by
 have d:g.F⊆g.O∪g.E∪g.J:=by
   intro i m;simp only[J,E,bF,ag,m];tauto
 have y (i:Test n):m9 g.A g.F g.O i<=m9 g.A g.O g.O i+
     load g.A g.E i+load g.A g.J i∧m9 g.A g.O g.O i<=load g.A g.O i:=by
   let f:=m8 g.A g.O i;have t (j):0<=f j∧f j<=rel g.A i j:=by
     unfold f m8;split <;> exact⟨by first | exact M9 | exact d7 ..,by first | exact M9 | exact d7 ..⟩
   have l (M N:Clan n):(∑ j∈M∪N,f j)<=(∑ j∈M,f j)+load g.A N i:=
     ((bJ (M6 (s:=M∩N) λ j _=>(t j).1)).trans_eq
       (fP ..)).trans (N1 M9 (aE λ j _=>(t j).2))
   exact⟨(ao d (λ j _ _=>(t j).1)).trans
     ((l _ _).trans (N1 (l _ _) M9)),aE λ j _=>(t j).2⟩
 have b:j9 g.A g.F g.O g.T<=j9 g.A g.O g.O g.T+joint g.A g.E g.T+joint g.A g.J g.O:=by
   rw[zh g.A g.E];have w:joint g.A g.T g.J<=joint g.A g.J g.O:=by
     rw[zh];exact aE λ i _=>bj (ao g.ts (λ _ _ _=>d7 ..))
       (b8 ..)
   refine aM ?_ (N1 M9 w);rw[j9,j9,joint,joint,<-aH,<-aH];exact aE λ i _=>by rw[<-eV,<-eV];exact bj (y i).1 (b8 ..)
 have c:j9 g.A g.F g.O g.J<=joint g.A g.J g.O+joint g.A g.S g.E+joint g.A g.J g.J:=by
   rw[<-g.jCold g.E,j9,joint,joint,joint,<-aH,<-aH];exact aE λ i _=>by
     rw[<-eV,<-eV];exact bj ((y i).1.trans (N1 (N1 (y i).2 M9) M9)) (b8 ..)
 rw[g.it];exact rZ (λ i=>ak (b8 g.A i) (brp g.A g.F g.O i))
   ((((g.regBad.add g.et).add g.jo).sub (bsp ..) b).up (-97) (by decide))
   ((((g.jo.add g.jEx).add g.jj).sub (bsp ..) c).up (-97) (by decide))
lemma costSmall:
 oD g.A g.F g.O g.I g.ρ+j9 g.A g.F g.O g.I<=1/10000:=by
 have a:=g.bad;have b:=g.rho.small (by decide)
 have c:=g.pileRate.small (by decide)
 have d:=g.outside.small (by decide)
 unfold oD;linarith only[a.small (by decide),aW b a.p,c,d,g.squares.small (by decide)]
end FieldG
lemma wZ (hb:3<=b)(hn:2*b<=n)(e:aG n)(he:e∈aY H univ)
 (d:0<=x) (h:2*(b:Ml)^2*x<=(n:Ml)*y) (m:Gd H x):
 |dU b H e-bS n b|≤bS n b*y:=by
 have v:=Duo.coneEstimate he (by omega:3<=b) hn m d h (Subset.refl (eF b H))
   (Subset.refl _) (λ _ l=>Duo.rK l hb)
 simpa only[dU,bv,Duo.edge,ban,p,Duo.c8,N2] using v
lemma v9{D₀ δ:Ml}(h:3<=b)(hr:2*b<=n)(hd:Gd H D₀)(dp:0<=D₀)
 (s:2*(b:Ml)^2*D₀<=(n:Ml)*δ)(p:0<=δ)
 (hp:bS n b<=δ)(e:aG n)(he:e∈aY H univ):
 jQ b H e<=bS n b+2*δ^2:=by
 have tp:0<=bS n b:=by unfold bS nu d;positivity
 have y:dU b H e<=bS n b+δ^2:=by linarith only[(abs_le.mp (wZ h hr e he dp s hd)).2,aW hp p]
 have db:1<=d b:=by unfold d;exact_mod_cast fF (show 2<=b by omega)
 have lp:0<=dU b H e:=WU λ _ _=>by unfold cI pwr;positivity
 unfold jQ;linarith only[y,kI tp hp 2,ak lp (ak (ZH db) tp),bH δ]
set_option maxHeartbeats 900000 in
lemma zS(h:bs n b x)
 (t:fQ b k (x-1) H M K r)(v:P∈retained b k (x-1) H M K):
 exp (-bE n (15/100))<=lY b H K r (cC P):=by
 obtain⟨w,e,_⟩:=jb v;let R:=cC P;let A:=aV n;let δ:=A^540/(n:Ml);let f:=dD (b-1) r;have hr:85*n<=100*#R:=by rw[show #R=M from e];exact t.2.2.2.1.1
 have p:ProfileOK n #R K (b-1) r:=by rw[show #R=M from e];exact t.2.2.2.2.2
 obtain⟨l,y,u,m,d'⟩:=i6 h t.1.1 hr;have hb:3<=b:=by
  have y:(3:Ml)<=b:=by linarith[(dN h.big).1,h.bL.1]
  exact_mod_cast y
 have k':K<=#R:=by
  rw[<-p.1.1,<-p.1.2.1];exact aE λ a ha=>lD _ (fo.mp ha).1
 have b2:2*b<=n:=by
  have:1000*b<=n:=by exact_mod_cast (bw h).2.2.1
  omega
 have hp:0<=bS n b:=by unfold bS nu d;positivity
 apply zQ l k' p (dX hp (ak (by norm_num) (bH δ)))
  (v9 hb b2 l.deg l.dp u l.dp' y)
 have nn:=(bw h).1;have np:0<(n:Ml):=by linarith
 have dp:0<d #R:=by nlinarith
 have a:1000<=A:=h.small.2.2.2;have c:((b-1:Mm):Ml)<=A:=(Zh (cJ _ _)).trans h.small.2.1;have rn:(#R:Ml)<=n:=by exact_mod_cast (show #R<=n by simpa using gA R)
 have kn:=(Zh k').trans rn;obtain⟨_,_,fp,bf⟩:=fR p.1 (show 1<=b-1 by omega)
 have fn:f<=(n:Ml)*A:=bf.trans (bk rn c (YN _) np.le);have z:(n:Ml)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 have dz:(n:Ml)*δ=A^540:=gZ _ np.ne';have cost:(n:Ml)*A*δ^2=A^81:=by
  apply mul_left_cancel₀ np.ne';rw[show(n:Ml)*(n*A*δ^2)=(n*δ)^2*A by ring,dz,z]
  ring
 have r':=zR t.2.1 (jb w).2.1;have u':hit H R*bS n b<=A^1054:=by
  apply lt (bk m y hp (by positivity))
  apply gs _ np;rw[dZ,dz,z];exact gN (by ring)
 have g:d #R*bS n b-hit H R<=3*A^1090:=by
  have eq (i:Mm) (z:Ml) (h:(i:Ml)/1000=z):bE n z=A^i:=by unfold A;rw[cW,h]
  rw[eq 1090 _ (by norm_num),eq 1050 _ (by norm_num)] at r'
  linarith only[r',u',fT (show 1<=A by linarith) (by decide:1050<=1090),
   fT (show 1<=A by linarith) (by decide:1054<=1090)]
 have j:f*bS n b-f*(hit H R/d #R)<=30*A^91:=by
  apply eG _ dp;rw[nI,aT f (_ / _),bI _ dp.ne'];have q:3*A^1090*((n:Ml)*A)=3*A^91*(n:Ml)^2:=by rw[z];ring
  change 0<=f at fp;linarith only[q,aW g fp,bj fn (show 0<=3*A^1090 by positivity),
   bj d' (show 0<=A^91 by positivity)]
 have kn':=bk kn (show((b-1:Mm):Ml)+1<=2*A by linarith) (by positivity) np.le
 have t':bE n (15/100)=A^150:=by unfold A;rw[cW];norm_num
 change f*(bS n b+2*δ^2)+1<=f*(hit H R/d #R)-K*(2*(((b-1:Mm):Ml)+1)*δ^2)+_;rw[t'];linarith only[j,cost,aW fn (bH δ),aW kn' (bH δ),
  a8 a (by decide:91<150),fT (show 1<=A by linarith) (by decide:81<=91),
  po (show 1<=A by linarith) (n:=91)]
namespace Duo
lemma J7 (a:bs n b x)
 (g:RegularB b (x-1) H) (P S:Mo n):
 cost b H P+cost b H S<=cost b H (P∪S)+dS P S*rate n/4:=by
 obtain⟨l,y,u,_,_⟩:=i6 a g (R:=univ) (by rw[bB];omega)
 let v:=aV n^540/(n:Ml);have h3:3<=b:=by
   exact_mod_cast (show(3:Ml)<=b by linarith[(dN a.big).1,a.bL.1])
 have f:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 obtain⟨p,e,m⟩:=oA a;have r:rate n<=1:=by
   have z:=fW (show 1<=aV n by linarith[a.small.2.2.2]) (n:=450)
   linarith only[bj z p,e]
 have h:bS n b+2*v^2<=rate n/4:=by
   change v<=_ at m;have i:0<=v:=l.dp';linarith only[y,m,i,p,bj (show v<=1 by linarith) i]
 unfold cost;rw[e3,<-fP];apply N1 M9;apply aM (aE (g:=λ _=>rate n/4) ?_)
 · rw[M3,aD,<-hJ]
   exact div_le_div_of_nonneg_right (aW (P3 (aC
     (eR (show D H P⊆aA P from aO) (show D H S⊆aA S from aO)))) p)
     (by norm_num)
 intro e j;obtain⟨q,z⟩:=P0 (Q2 j).1;exact(v9 h3 (by omega) l.deg l.dp u l.dp' y e
    (P1 ⟨cR _ q,z⟩)).trans h
end Duo
lemma zk (hb:4<=b)(hn:2*b<=n)
 (dx:0<=x) (h:2*(b:Ml)^2*x<=(n:Ml)*y) (m:Gd H x) (ly:0<=y) (uy:y<=1) (P:Mo n):
 |h8 b H P-((∑ e∈D H P,dU b H e^2)/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Ml)*p H {U}))|≤
 (D H P).card*(bS n b)^2*y*2:=by
 rw[KC,sub_sub_sub_cancel_right,<-sub_div,abs_div,abs_of_pos (by norm_num:(0:Ml)<2)]
 refine(bW (by norm_num:(0:Ml)<2)).mpr ?_
 conv_lhs => rw[<-aD,<-M3,<-bC]
 refine(abs_sum_le_sum_abs ..).trans ?_;have eq:((D H P).card:Ml)*bS n b^2*y*2*2=
     ∑ _∈D H P,bS n b*y*(4*bS n b):=by rw[M3,aD];ring
 rw[eq];refine aE λ e i=>?_;have j:e∈aY H univ:=P1
   ⟨cR _ (P0 i).1,(P0 i).2⟩
 have a:=wZ (by omega) hn e j dx h m;have p:0<=bS n b:=by unfold bS nu OMA.S_erdos_1156.d;positivity
 have r:bS n b*y<=bS n b:=eT p uy;rw[sq_sub_sq,lG,abs_sub_comm,cY |bS n b+dU b H e|];obtain⟨y₁,y₂⟩:=abs_le.mp a;exact bk a (abs_le.mpr (by constructor <;> linarith only[y₁,y₂,r,p]))
    (fI _) (ak p ly)
set_option maxHeartbeats 1000000 in
lemma F8 (a:bs n b x)
 (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C):
 let P:=i.2
 |h8 b H P-((∑ e∈D H P,dU b H e^2)/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Ml)*Avoid.p H {U}))|≤1/1000000:=by
 intro P;obtain⟨_,l,z,_⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 l).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[e];exact p.2.2.2.1.1
 obtain⟨g,t,h,_⟩:=i6 a p.1.1 hr;have hb:4<=b:=by exact_mod_cast (show(4:Ml)<=b by linarith only[a.bL.1,(dN a.big).1])
 have hn:2*b<=n:=by
   exact_mod_cast (show 2*(b:Ml)<=n by linarith only[(bw a).2.2.1,O4 (α:=Ml) b])
 have cp:1<=b-1:=by omega
 have fn:=(Duo.xZ a p).2.2.2.2.2.2
 have wc:((D H P).card:Ml)<=n*aV n:=by
   rw[(o6 z cp H).2.1];exact(eD _ (show 0<=dS H P from O4 _)).trans fn
 have np:0<(n:Ml):=by linarith only[(bw a).1]
 have v:=a.small.2.2.2;have q:0<aV n:=by linarith only[v]
 have u:Bnd n (aV n^540/n) (-460):=by
   refine Bnd.div (u:=-460) (v:=1000) ?_ (by positivity) FieldG.eqn
   rw[bI _ np.ne'];exact⟨v,by positivity,by norm_num⟩
 have w:Bnd n (D H P).card 1001:=
   ⟨v,O4 _,wc.trans_eq (by rw[show(1001:ℤ)=1000+1 by decide,zpow_add₀ q.ne',zpow_one,FieldG.eqn (n:=n)])⟩
 have T:=u.sub (show 0<=bS n b by unfold bS nu d;positivity) t
 have b2:Bnd n 2 1:=⟨v,by norm_num,by rw[zpow_one];linarith only[v]⟩
 exact(zk hb hn g.dp h g.deg u.p (by linarith only[u.small (by decide)]) P).trans
   ((((w.mul T.pow).mul u).mul b2).small (by decide))
lemma w3 (he:e∈aY (H∪P) R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Ml)^2*x<=(R.card:Ml)*y) (g:Gd (H∪P) x)
 (a:0<=Q):
 |(∑ V∈n8 R e k with M8 (aI V) (aA H)∧a6 H P V<=1,
   Q*p (H∪P) {V})-Q*ray R.card k|≤Q*(ray R.card k*y):=by
 rw[bv];refine Duo.vV he hk hr l w g _ a ?_;intro U h;have c:=(O8 (O6 h).1).2;have d (z:M8 (aI U) (aA H)):p H {U}=cx k:=by
   rw[pg,c,occ,R5 z,dY,pwr,fY,N2]
 have v:=cE k;refine⟨?_,?_,?_⟩
 · split;exact ak a (pp ..).le;exact M9
 · split
   next i=>
     rw[f9,d i.1,cY 2,aT];exact bj (aW ((fT (by norm_num:(1:Ml)<=2) i.2).trans_eq (by norm_num)) v.le) a
   positivity
 intro m;have u:aA H⊆aA (H∪P):=by unfold aA;rw[bX];exact fK
 have t:D H P⊆aA (H∪P):=by rw[aA,bX];exact aO.trans gP
 have z:=m.mono_right u;have j:a6 H P U=0:=by rw[a6,R5 (m.mono_right t),dY]
 rw[aZ ⟨z,by omega⟩,f9,d z,j,pwr,fY,N2]
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Mm}{A H P Y:Mo n}{U V R e:aG n}{x y Q B:Ml}{r:fB}
 {i j:Test n} {F I J:Clan n} {u v:ℤ}
def oE (f:Test n->Test n->Ml)(I J:Clan n):=∑ i∈I,∑ j∈J,f i j
def pL (f:Test n->Test n->Ml)(i j:Test n):=if i=j then 0 else f i j
lemma JN (f:Test n->Test n->Ml)(I:Clan n):
 oE (pL f) I I=oE f I I-∑ i∈I,f i i:=by
 rw[oE,oE,<-bC];refine aX rfl λ i h=>?_;rw[<-sum_erase_add _ _ h,<-sum_erase_add _ (f i) h,pL,aZ rfl,hO,add_sub_cancel_right];exact aX rfl λ j m=>bA (T0 m).1.symm
lemma through (A:Mo n)(U V:aG n)(o:occ A U<=2)(h:4<=U.card)
 (s:D A {U}⊆D A {V}):U⊆V:=by
 intro z m;by_contra l;have t:(U.erase z).image (λ w=>({z,w}:aG n))⊆aI U∩aA A:=by
   intro e q;obtain⟨w,f,rfl⟩:=Q0 q;obtain⟨a,c⟩:=T0 f;have p:({z,w}:aG n)∈aI U:=O9
     ⟨iH m (S6 c),by simp[a.symm]⟩
   refine Q3 ⟨p,byContradiction λ r=>l ((O8 (ds _ _
     (s (by rw[de];exact P1 ⟨p,r⟩)))).1 (by simp))⟩
 have e:=(aC t).trans o;rw[eY,eB m] at e
 · omega
 intro x hx y hy eq;have v:x∈({z,y}:aG n):=by rw[<-show({z,x}:aG n)={z,y} from eq];simp
 exact eg.mp ((T6 v).resolve_left (T0 hx).1)
namespace FieldG
def L (g:FieldG n):=(g.O\g.I).filter λ i=>i.U.card=g.b
def N (g:FieldG n):=(g.O\g.I).filter λ i=>i.U.card=2
def pd (g:FieldG n):=oE (k9 g.A)
def rd (g:FieldG n):=oE (pL (b6 g.A g.O))
variable (g:FieldG n)
include g
lemma xo:g.X⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma yo:g.Yc⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma zo:g.Z⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma lo:g.L⊆g.O:=λ _ h=>(P0 (O6 h).1).1
lemma no:g.N⊆g.O:=λ _ h=>(P0 (O6 h).1).1
lemma divT (f:Test n->Ml):
 (∑ i∈g.T,f i)=(∑ i∈g.X,f i)+(∑ i∈g.Yc,f i)+∑ i∈g.Z,f i:=by
 have:=g.hb;rw[g.xyz,kX,kX]
 · exact Q7 λ _ h l=>by have:=(O6 h).2;have:=(O6 l).2;omega
 exact Q7 λ _ h l=>by
   have:=(O6 l).2;rcases S1 h with k|k <;> have:=(O6 k).2 <;> omega
lemma divL (f:Test n->Ml):
 (∑ i∈g.O\g.I,f i)=(∑ i∈g.L,f i)+∑ i∈g.N,f i:=by
 have:=g.hb;have w:g.O\g.I=g.L∪g.N:=by
   ext i;simp only[L,N,bF,ac];refine⟨λ a=>?_,by tauto⟩
   obtain⟨h,z⟩:=P0 a;rcases g.info i (g.os h) with m|m|m
   · exact .inl ⟨a,m.1⟩
   · exact(z m.2.2.1).elim
   exact .inr ⟨a,m.1⟩
 rw[w,kX (Q7 λ _ h l=>by
    have:=(O6 h).2;have:=(O6 l).2;omega)]
lemma splitR:
 nW (b6 g.A g.O) g.I g.F=
 g.rd g.X g.L+g.rd g.X g.N+(g.rd g.Yc g.L+g.rd g.Yc g.N)+g.rd g.Z (g.O\g.I)+
 (g.rd g.X g.X+g.rd g.X g.Yc+g.rd g.X g.Z+
 (g.rd g.Yc g.X+g.rd g.Yc g.Yc+g.rd g.Yc g.Z)+g.rd g.Z g.T)/2:=by
 let f:=b6 g.A g.O;have t:oE f g.I (g.F\g.I)=g.rd g.T (g.O\g.I):=by
   have u:g.O\g.I⊆g.F\g.I:=dk g.os (Subset.refl _);unfold oE;rw[<-dT (f:=λ i=>∑ j∈g.F\g.I,f i j) (show g.T⊆g.I from aN) (λ i h l=>gF λ j _=>
     bA (λ m=>l (Q3 ⟨h,m.1⟩)))]
   refine aX rfl λ i hi=>?_;rw[<-dT (f:=f i) u (λ j h l=>bA (λ m=>l (P1
     ⟨m.2,(P0 h).2⟩)))]
   exact aX rfl λ j h=>(bA (λ e:i=j=> (P0 h).2
     (e ▸ (Q2 hi).1))).symm
 have w:oE (pL f) g.I g.I=g.rd g.T g.T:=by
   have u:g.T⊆g.I:=aN;have z (i j) (e:¬(i∈g.O∧j∈g.O)):pL f i j=0:=by simp[pL,f,b6,e]
   unfold oE;rw[<-dT u (λ i h l=>gF λ j _=>z i j
     (λ m=>l (Q3 ⟨h,m.1⟩)))]
   exact aX rfl λ i _=>(dT u λ j h l=>z i j
     (λ m=>l (Q3 ⟨h,m.2⟩))).symm
 rw[zg];change oE f _ _+(oE f _ _-∑ i∈g.I,f i i)/2=_;rw[t,<-JN,w];unfold rd oE;simp only[g.divL,g.divT,aH]
lemma rdBound (I J:Clan n):0<=g.rd I J∧g.rd I J<=joint g.A I J:=by
 have t (i j):0<=pL (b6 g.A g.O) i j∧
   pL (b6 g.A g.O) i j<= a9 g.A i*rel g.A i j:=by
   have y:=ak (b8 g.A i) (d7 g.A i j);by_cases a:i=j
   · rw[pL,aZ a];exact⟨M9,y⟩
   have v:h9 g.A i j<= a9 g.A i*rel g.A i j:=by
     by_cases e:c6 g.A {i.U} j
     · rw[h9,oi,o8 (i:=i) e,O1,ei,ei];exact y
     rw[a9,aT,j8 (show touch g.A i j from ⟨a,e⟩),h9,oi];exact bj (bj (eD _ (ak (pp ..).le (pp ..).le)) j.lo) i.lo
   obtain⟨p,q,_⟩:=vQ g.A i j;unfold pL b6;split_ifs <;> exact⟨by first | exact M9 | exact p | exact p.trans q,
     by first | exact y | exact v | exact q.trans v⟩
 refine⟨M6 λ i _=>M6 λ j _=>(t i j).1,aE λ i _=>?_⟩;rw[load,M4];exact aE λ j _=>(t i j).2
lemma prodAt (a:i∈g.O)(d:j∈g.O)(ne:i≠j)
 (l:4<= i.U.card) (m:j.U.card<= i.U.card):
 pL (b6 g.A g.O) i j=k9 g.A i j:=by
 rw[pL,bA ne,b6,aZ ⟨a,d⟩,bA];exact λ s=>ne (g.inj (g.os a) (g.os d)
   (aL (through _ _ _ (O6 a).2.1 l s) m))
lemma diagP (s:F⊆g.T){k:Mm}(hk:4<=k)(l:∀ i∈F,i.U.card=k):
 |g.rd F F-g.pd F F|≤1/1000000:=by
 have w:g.rd F F=oE (pL (k9 g.A)) F F:=by
   refine aX rfl λ i h=>aX rfl λ j m=>?_;by_cases a:i=j
   · simp[pL,a]
   rw[g.prodAt (g.ts (s h)) (g.ts (s m)) a (by rw[l _ h];exact hk)
     (by rw[l _ h,l _ m]),pL,bA a]
 have p:0<=∑ i∈F,k9 g.A i i:=M6 λ _ _=>(vQ ..).1;rw[w,JN,pd,sub_right_comm,O1,zero_sub,abs_neg,cK p];refine aM ?_ ((g.bb.pow.mul g.squares).small (by decide))
 rw[o9,M4];refine aM (aE ?_) (ao
   (show F⊆g.I from s.trans aN) λ _ _ _=>by positivity)
 intro i h;rw[k9,inter_self,aT,<-sq];refine aW ?_ (bH _);have v:=(aB (α:=Ml)).mpr (aC (ds g.A i.U));rw[aI,aP] at v;exact v.trans (d6 (P3 (g.data (g.os (g.ts (s h)))).1))
lemma ycCross:|g.rd g.Yc g.L-oE (h9 g.A) g.Yc g.L|≤1/1000000:=by
 have r (i) (h:i∈g.Yc) (j) (q:j∈g.L):
   |pL (b6 g.A g.O) i j-h9 g.A i j|≤ a9 g.A i*m8 g.A g.O i j:=by
   have z:i≠j:=by have:=g.hb;have:=(O6 h).2;have:=(O6 q).2;grind
   obtain⟨a,b⟩:=vS g.A g.O z;rw[pL,bA z,abs_sub_comm,cK a];exact b
 refine aM ?_ (g.bad.small (by decide))
 unfold rd oE;rw[<-bC];refine(abs_sum_le_sum_abs ..).trans ((aE ?_).trans
   (ao (show g.Yc⊆g.I from(aJ ..).trans aN)
     λ _ _ _=>ak (b8 ..) (brp ..)))
 intro i h;rw[<-bC,m9,M4];refine(abs_sum_le_sum_abs ..).trans ((aE (r i h)).trans
   (ao (g.lo.trans g.os) λ _ _ _=>ak (b8 ..) ?_))
 unfold m8;split;exact M9;exact d7 ..
set_option maxHeartbeats 2000000 in
lemma reduce:
 |nW (b6 g.A g.O) g.I g.F-
  (g.pd g.X g.L+g.pd g.X g.X/2+g.pd g.Yc g.N+g.pd g.Yc g.Yc/2+
    oE (h9 g.A) g.Yc g.L)|≤10/1000000:=by
 have hb:=g.hb;have z {F:Clan n} (a:F⊆g.O):joint g.A g.Z F<=1/1000000:=by
   refine aM ?_ ((g.zMass.mul g.rho).small (by decide))
   rw[l9,M5];exact aE λ i h=>bj ((ao a
     (λ _ _ _=>d7 g.A i _)).trans (g.rateAll (g.os (g.zo h)))) (b8 ..)
 have xn:joint g.A g.X g.N<=1/1000000:=by
   refine aM ?_ ((g.xMass.mul (g.bm.mul (g.bb.pow.sub (show 0<=d g.b from O4 _)
     (d6 M9)))).small (by decide))
   rw[l9,M5];refine aE λ i h=>bj (yt (g.data (g.os (g.xo h))).1
     (g.inj.mono (show(↑g.N:Set (Test n))⊆g.F from g.no.trans g.os)) g.bp ?_) (b8 ..)
   intro j m;have t:=(O6 m).2;rcases (g.data (g.os (g.no m))).2 with a|a|a
   · omega
   · have:=(O8 a.1).2;omega
   exact a
 have xy:joint g.A g.X g.Yc<=1/1000000:=by
   refine aM ?_ ((g.xMass.mul (g.cbnd 2 0)).small (by decide))
   rw[l9,M5];refine aE λ i h=>bj (uA g.h g.hr (g.data (g.os (g.xo h))).1
     (cJ g.b 1) (by omega) (by decide:0<=2) (by decide:2<=3)
     (g.inj.mono (show(↑g.Yc:Set (Test n))⊆g.F from g.yo.trans g.os)) g.q ?_ ?_) (b8 ..)
   · intro j m
     have t:=(O6 m).2;rcases (g.data (g.os (g.yo m))).2 with a|a|a
     · omega
     · exact⟨a.1,(O6 (g.yo m)).2.1,a.2⟩
     omega
   intro j m i;refine⟨shareEdge i,?_⟩;exact(aC aN).trans_eq (O6 m).2
 have xl:g.rd g.X g.L=g.pd g.X g.L:=by
   refine aX rfl λ i h=>aX rfl λ j m=>g.prodAt (g.xo h) (g.lo m) ?_ ?_ ?_
   · exact λ e=>(P0 (O6 m).1).2 (e ▸ (Q2 (O6 h).1).1)
   · rw[(O6 h).2];omega
   rw[(O6 h).2,(O6 m).2]
 have yn:g.rd g.Yc g.N=g.pd g.Yc g.N:=by
   refine aX rfl λ i h=>aX rfl λ j m=>?_;have:=(O6 h).2;have:=(O6 m).2;exact g.prodAt (g.yo h) (g.no m) (by grind) (by omega) (by omega)
 have w (I J:Clan n) (h:joint g.A I J<=1/1000000):=And.intro
   (g.rdBound I J).1 ((g.rdBound I J).2.trans h)
 have a:=abs_le.mp (g.diagP (F:=g.X) (aJ ..) (k:=g.b) (by omega) λ _ h=>(O6 h).2)
 have l:=abs_le.mp (g.diagP (F:=g.Yc) (aJ ..) (k:=g.b-1) (by omega) λ _ h=>(O6 h).2)
 rw[g.splitR,xl,yn];apply abs_le.mpr;constructor <;> linarith only[a,l,abs_le.mp g.ycCross,w _ _ xn,w _ _ xy,
   w _ _ (z (show g.O\g.I⊆g.O from aO)),w _ _ (z g.ts),
   w g.Yc g.X (by rw[zh];exact xy),w g.X g.Z (by rw[zh];exact z g.xo),
   w g.Yc g.Z (by rw[zh];exact z g.yo)]
def act (x:Ml):=1-exp (-x)
def M0 (g:FieldG n):=(eF g.b g.H).filter λ U=>a6 g.H g.P U=0
def M1 (g:FieldG n):=(O5 (g.b-1) g.H g.R).filter λ U=>a6 g.H g.P U<=1
def G (g:FieldG n):=g.Q*ray g.R.card (g.b-1)
structure Full (g:FieldG n) (z:Bool):Prop where
 env:g.A=if z then g.H∪g.P else g.H
 cap:hit g.H g.R<=aV n^1514
 nb:(n:Ml)^2<=10*d g.R.card
 ax:∀ i∈g.F,i.a=if i.U.card=g.b then 1 else if i.U.card=2 then
     (if i.U∈aY g.H g.R then act g.B else 0) else act g.Q
 xx:g.X.image Test.U=(touched g.b g.H g.P).filter λ U=>z=false∨a6 g.H g.P U<=1
 yy:g.Yc.image Test.U=if z then g.M1 else ∅
 ll:g.L.image Test.U=g.M0
 nn:g.N.image Test.U=aY (g.H∪g.P) univ
variable {z:Bool}
lemma gm (a:g.Full z):Bnd n g.G (-997):=by
 have s:0<(n:Ml):=by linarith only[(bw g.h).1]
 have t:0<aV n:=by linarith only[g.big]
 have m:=uj s (show 0<d g.R.card by nlinarith only[s,a.nb]) a.nb
   g.qv (show 0<=d (g.b-1) from O4 _)
   (d6 ((P3 (cJ _ _)).trans g.h.small.2.1))
 have p:0<=g.G:=ak g.q (by unfold ray nu d;positivity)
 exact Bnd.div (u:=-997) (v:=1000)
   (((g.cst (y:=20) (by norm_num) (by norm_num)).mul (g.nat 2)).sub
    (ak p s.le) m) p eqn
def flux (g:FieldG n)(F:Clan n)(e:aG n):=
 ∑ i∈F with e∈D g.A {i.U},a9 g.A i
lemma fp (F:Clan n)(e:aG n):0<=g.flux F e:=M6 λ _ _=>b8 ..
lemma fluxEq (s:F⊆g.O)(e:aG n)(f:aG n->Ml)
 (w:∀ i∈F,i.a=f i.U):
 g.flux F e=∑ U∈F.image Test.U with e∈D g.A {U},f U*p g.A {U}:=by
 rw[flux,bv,bv,gV (g.inj.mono (show(↑F:Set (Test n))⊆g.F from s.trans g.os))];exact aX rfl λ i h=>by rw[a9,w _ h]
lemma flow (I J:Clan n):
 g.pd I J=∑ e∈aI univ,g.flux I e*g.flux J e:=by
 simp only[pd,oE,flux,bv,M5];simp only[M4];rw[fE (s:=aI (univ:aG n))];refine aX rfl λ i _=>?_;rw[fE];refine aX rfl λ j _=>?_;have w:(aI univ).filter (λ e=>e∈D g.A {j.U}∧e∈D g.A {i.U})=
   D g.A {i.U}∩D g.A {j.U}:=by
   ext e;rw[ac,aR];exact⟨λ h=>⟨h.2.2,h.2.1⟩,λ h=>⟨cR _ (P0 h.1).1,⟨h.2,h.1⟩⟩⟩
 simp only[ite_mul,mul_ite,eL,ei,<-ite_and,<-bv,w,
   M3,aD,k9,aT]
lemma hardF (a:g.Full z)(s:F⊆g.O)(w:∀ i∈F,i.U.card=g.b)(e:aG n):
 g.flux F e=∑ U∈F.image Test.U with e∈D g.A {U},p g.A {U}:=by
 simpa only[N2] using g.fluxEq s e (λ _=>1) (λ i h=>by
   rw[a.ax _ (g.os (s h)),aZ (w _ h)])
omit g in
lemma yw (t:a6 H P U=0):D (H∪P) {U}=D H {U}:=by
 rw[a6,gx,<-aQ] at t;rw[l8,de];ext e;have v:=show e∈aI U->e∉D H P from λ m=>Q6 t m;simp only[D,aY,bF,ag] at v ⊢;tauto
omit g in
lemma ord (m:U∈eF b H):U∈(univ:aG n).powersetCard b∧occ H U<=1∧p H {U}<=2*cx b:=by
 exact⟨(Duo.ob m).1,by by_contra! y;exact (P0 m).2 (O7 ⟨(P0 m).1,y⟩),
   by rw[p,de];exact (Duo.ob m).2⟩
lemma commonE (a:g.Full z)(e:aG n):
 g.flux g.L e=∑ U∈g.M0 with e∈D g.H {U},p g.H {U}:=by
 rw[g.hardF a g.lo (λ _ h=>(O6 h).2),a.ll,bv,bv];refine aX rfl λ U h=>?_;rw[a.env]
 split
 · rw[p,yw (O6 h).2];rfl
 rfl
set_option maxHeartbeats 800000 in
lemma commonApprox (a:g.Full z)(he:e∈aY (g.H∪g.P) univ):
 |g.flux g.L e-bS n g.b|≤bS n g.b*(2*δ n):=by
 obtain⟨d,l,r,_⟩:=g.gd
 have v:=Duo.coneEstimate (H:=g.H) he (by have:=g.hb;omega:3<=g.b) g.hn d l r
   (show g.M0⊆eF g.b g.H from aJ ..)
   (by unfold aA;rw[bX];exact fK) (by
     intro U m v;rw[aA,bX] at v
     refine O7 ⟨Duo.rK m (by have:=g.hb;omega) (v.mono_right fK),?_⟩
     rw[a6,R5 (v.mono_right (show D g.H g.P⊆aA g.H∪aA g.P from aO.trans gP)),dY])
 rw[g.commonE a,bv];simpa only[Duo.edge,ban,N2] using v
def E0 (g:FieldG n):=aY (g.H∪g.P) univ
def S0 (g:FieldG n):=∑ e∈g.E0,g.flux g.X e
def bump0 (b:Mm)(H P:Mo n):=
 (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Ml)*p H {U})
def sq0 (b:Mm)(H P:Mo n):=∑ e∈D H P,dU b H e^2
lemma sumX (a:g.Full z):
 g.S0=∑ U∈g.X.image Test.U,((aY (g.H∪g.P) U).card:Ml)*p g.A {U}:=by
 simp only[S0,g.hardF a g.xo (λ _ h=>(O6 h).2),bv];rw[fE];refine aX rfl λ U _=>?_;have t:g.E0.filter (λ e=>e∈D g.A {U})=aY (g.H∪g.P) U:=by
   ext e;have s:e∈aI U->e∈aI univ:=λ m=>bD (bT _) m;rw[ac,a.env]
   split <;> simp only[de,E0,aY,ag,aA,bX,bF] <;> tauto
 rw[<-bv,t,M3,aD]
lemma sx (a:g.Full z):Bnd n g.S0 544:=by
 refine(g.bb.pow.mul g.xMass).sub (M6 λ _ _=>g.fp ..) ?_;rw[g.sumX a,gV (g.inj.mono (show(↑g.X:Set (Test n))⊆g.F from g.xo.trans g.os)),l9,M4];refine aE λ i h=>?_;have c:=(O6 h).2;rw[a9,a.ax _ (g.os (g.xo h)),aZ c,N2];apply aW _ (pp ..).le;have v:=(aB (α:=Ml)).mpr (aC
   (show aY (g.H∪g.P) i.U⊆aI i.U from aO))
 rw[aI,aP,c] at v;exact v.trans (d6 M9)
lemma xEdge (a:g.Full z)(he:e∈g.E0):Bnd n (g.flux g.X e) (-909):=by
 let J:=g.X.filter λ i=>e∈D g.A {i.U};have s:J⊆g.X:=aJ ..;have w:=g.capCone he (Y:=J.image Test.U) (by
   intro U m;obtain⟨i,q,rfl⟩:=Q0 m;exact O7 ⟨O9 ⟨bT _,(O6 (s q)).2⟩,
     (O8 (ds _ _ (O6 q).2)).1⟩) (by
   intro U m;obtain⟨i,q,rfl⟩:=Q0 m;have r:i.U∈g.X.image Test.U:=hS _ (s q);rw[a.xx] at r;exact(O6 (O6 r).1).2)
 rw[eY (g.inj.mono (show(↑J:Set (Test n))⊆g.F from s.trans
   (g.xo.trans g.os)))] at w
 refine((g.cst (y:=4) (by norm_num) (by norm_num)).mul w).sub (g.fp ..) ?_
 rw[dZ,<-aD,<-M3];refine aE λ i m=>?_;have v:=pq (O6 (g.xo (s m))).2.1;rw[(O6 (s m)).2] at v;exact(dQ (pp ..).le i.hi).trans v
set_option maxHeartbeats 1100000 in
lemma xSquare (a:g.Full z):
 |g.pd g.X g.X-(if z then 0 else sq0 g.b g.H g.P)|≤1/1000000:=by
 let W:=D g.H g.P;let f:=λ e=>g.flux g.X e*g.flux g.X e;have su:W⊆aI univ:=aO.trans (cR _);have eq:g.pd g.X g.X=(∑ e∈g.E0,f e)+∑ e∈W,f e:=by
   have t:M8 g.E0 W:=by
     apply Q7;intro e m h;apply(P0 m).2;rw[aA,bX];exact cF _ (P0 h).1
   rw[g.flow,<-kX t];refine(dT (mN aO su) λ e h u=>?_).symm;have r:e∈aA g.H:=by
     simp only[W,D] at u;simp only[bF,ag,aA,bX] at u;unfold aA;tauto
   have y:e∈aA g.A:=by
     rw[a.env];split
     · rw[aA,bX];exact dG _ r
     exact r
   have l:g.flux g.X e=0:=gF λ i q=>
     ((P0 (O6 q).2).2 y).elim
   rw[l,eL]
 have w:(∑ e∈W,f e)=if z then 0 else sq0 g.b g.H g.P:=by
   cases z
   · simp only[Bool.false_eq_true,↓reduceIte,sq0]
     refine aX rfl λ e h=>?_;have l:g.flux g.X e=dU g.b g.H e:=by
       rw[g.hardF a g.xo (λ _ h=>(O6 h).2),a.env,a.xx,dU];simp only[Bool.false_eq_true,↓reduceIte,de,true_or,filter_true];refine aX ?_ λ _ _=>by rw[p,de]
       ext U;simp only[ac,touched];exact⟨λ y=>⟨y.1.1,y.2⟩,λ y=>⟨⟨y.1,P9
         ⟨e,Q3 ⟨(P0 y.2).1,h⟩⟩⟩,y.2⟩⟩
     rw[sq];unfold f;rw[l]
   simp only[↓reduceIte];refine gF λ e h=>?_;have m:e∈aA g.A:=by
     rw[a.env,aZ rfl,aA,bX];exact cF _ (P0 h).1
   have l:g.flux g.X e=0:=gF λ i q=>
     ((P0 (O6 q).2).2 m).elim
   unfold f;rw[l,eL]
 rw[eq,w,add_sub_cancel_right,cK (M6 λ _ _=>ak (g.fp ..) (g.fp ..))];have t:0<aV n:=by linarith only[g.big]
 refine aM ?_ (((g.sx a).mul (show Bnd n (aV n^(-909:ℤ)) (-909) from
   ⟨g.big,by positivity,M9⟩)).small (by decide))
 rw[S0,M5];exact aE λ _ m=>bj (g.xEdge a m).l (g.fp ..)
lemma hardMain (a:g.Full z):
 |g.pd g.X g.L-g.S0*bS n g.b|≤1/1000000:=by
 rw[g.flow,<-dT (show g.E0⊆aI univ from aO)
   (λ e h l=>show g.flux g.X e*g.flux g.L e=0 from by
     rw[g.commonE a];suffices (∑ U∈g.M0 with e∈D g.H {U},p g.H {U})=0 by rw[this,ei]
     refine gF λ U m=>False.elim (l (P1 ⟨h,?_⟩));obtain⟨r,t⟩:=O6 m;rw[<-yw (O6 r).2] at t;exact(P0 t).2),S0,M5,<-bC]
 refine(abs_sum_le_sum_abs ..).trans (aM ?_
   (((g.sx a).mul (g.tm.mul (g.dbl.mul g.dm))).small (by decide)))
 rw[S0,M5];exact aE λ e m=>by rw[<-mB,lG,cK (g.fp ..)];exact bj (g.commonApprox a m) (g.fp ..)
omit g in
lemma r9 (H P:Mo n)(U:aG n):occ (H∪P) U=occ H U+a6 H P U:=by
 have w:aI U∩aA (H∪P)=aI U∩aA H∪aI U∩D H P:=by
   ext;simp only[aR,bF,D,ag,aA,bX];tauto
 rw[occ,w,cQ]
 · rfl
 exact Q7 λ _ l h=>(P0 (Q2 h).2).2 (Q2 l).2
omit g in
lemma u3 (c:U.card=b)(H:Mo n):
 ((aY H U).card:Ml)+(occ H U:Ml)=d b:=by
 rw[aY,occ,<-dI,bO,aI,aP,c];rfl
def coeff (z:Bool):Ml:=if z then 2 else 1
set_option maxHeartbeats 1700000 in
lemma hardInc (a:g.Full z):
 |g.S0*bS n g.b-coeff z*bump0 g.b g.H g.P|≤1/1000000:=by
 let T:=touched g.b g.H g.P;let A:=g.H∪g.P;let B:=((univ:aG n).powersetCard g.b).filter (sY A);let w:=λ U=>if z=false∨a6 g.H g.P U<=1 then
   ((aY A U).card:Ml)*p g.A {U} else 0
 let f:=λ U=>w U-coeff z*(d g.b-1)*((a6 g.H g.P U:Ml)*p g.H {U});have hb:=g.hb;have eq:g.S0*bS n g.b-coeff z*bump0 g.b g.H g.P=
     (∑ U∈T,f U)*bS n g.b:=by
   rw[g.sumX a,a.xx,bv,bump0];unfold f w T A;rw[bC,<-M4];ring
 have o:1<=d g.b:=by
   unfold d;exact_mod_cast (fF (by omega:2<=g.b))
 have p (U) (h:U∈T):
     |f U|≤8*d g.b*((a6 g.H g.P U:Ml)*cx g.b)∧(U∉B->|f U|=0):=by
   obtain⟨m,t⟩:=O6 h;obtain⟨r,l,y⟩:=ord m;have c:=u3 (O8 r).2 A;have u:1<=(a6 g.H g.P U:Ml):=by exact_mod_cast t
   have j:0<=((aY A U).card:Ml):=O4 _;have k:((aY A U).card:Ml)<=d g.b:=by linarith only[c,O4 (α:=Ml) (occ A U)]
   have b:=cE g.b;have db:0<=d g.b:=O4 _;have h:0<=coeff z∧coeff z<=2:=by unfold coeff;split <;> norm_num
   constructor
   · have ww:0<=w U∧w U<=d g.b*(4*cx g.b):=by
       unfold w
       split
       next i=>
         refine⟨ak j (pp ..).le,bk k ?_ (pp ..).le db⟩;have v:occ g.A U<=2:=by
           rw[a.env];split
           next z1=>rw[r9];simp[z1] at i;omega
           omega
         exact(pq v).trans_eq (by rw[(O8 r).2])
       exact⟨M9,by positivity⟩
     have b1:=bk h.2 (eD (d g.b) N9)
       (sub_nonneg.mpr o) (by norm_num)
     have q:=bk b1 (bj y (O4 (a6 g.H g.P U)))
       (ak (O4 _) (pp ..).le) (by positivity)
     have p:=ak (ak h.1 (sub_nonneg.mpr o))
       (ak (O4 (a6 g.H g.P U)) (pp g.H {U}).le)
     unfold f;apply abs_le.mpr;constructor <;> linarith only[p,q,ww,aW u (ak db b.le),ak db b.le]
   intro i;have v:occ A U<=1:=by by_contra! j;exact i (O7 ⟨r,j⟩)
   have s:occ A U=occ g.H U+a6 g.H g.P U:=r9 ..;have e:a6 g.H g.P U=1:=by omega
   have d:((aY A U).card:Ml)=OMA.S_erdos_1156.d g.b-1:=by
     rw[show occ A U=1 by omega,kj] at c;linarith only[c]
   unfold f w coeff;rw[e,aZ (Or.inr M9),d,a.env];cases z <;> norm_num[f9,e,pwr];ring
 have s:T∩B⊆T:=aN;obtain⟨d,l,r,_⟩:=g.gd;have v:=wR (show D g.H g.P⊆aI univ from aO.trans (cR _))
   (by omega:3<=g.b) (by rw[bB];exact g.hn) l (by rw[bB];exact r) d
 rw[bB] at v;have m:Bnd n (oq B g.H g.P g.b) 82:=
   (((g.wm.mul g.tm).mul (g.dbl.mul g.dm)).sub
     (M6 λ _ _=>ak (O4 _) (cE _).le) v)
 rw[eq,lG,cK g.tm.p];refine aM (aW ((abs_sum_le_sum_abs ..).trans ?_) g.tm.p)
   ((((g.cst (y:=8) (by norm_num) (by norm_num)).mul
     (g.bb.pow.sub (show 0<=OMA.S_erdos_1156.d g.b from O4 _) (d6 M9))).mul m).mul g.tm
       |>.small (by decide))
 rw[<-dT s (λ U h l=>(p U h).2 (λ t=>l (Q3 ⟨h,t⟩))),oq,M4];exact(aE (λ U h=>(p U (s h)).1)).trans
   (ao cO λ _ _ _=>by have:=cE g.b;unfold OMA.S_erdos_1156.d;positivity)
def ER (g:FieldG n):=aY (g.H∪g.P) g.R
lemma bitE (a:g.Full true)(he:e∈g.ER):
 g.flux g.N e=act g.B/2:=by
 have b:=g.hb;have w:e∈g.E0:=P1
   ⟨bD (bT _) (P0 he).1,(P0 he).2⟩
 have l:e∈aY g.H g.R:=by
   refine P1 ⟨(P0 he).1,λ m=>(P0 he).2 ?_⟩;rw[aA,bX];exact dG _ m
 have f (U) (h:U∈g.E0):D g.A {U}={U}:=by
   have c:=(O8 (P0 h).1).2;have m:U∉aA g.A:=by rw[a.env,aZ rfl];exact(P0 h).2
   rw[de,aY];ext V;rw[ag,aI,ah,eg];exact⟨λ i=>aL i.1.1 (by rw[c,i.1.2]),
     by rintro rfl;exact⟨⟨Subset.refl _,c⟩,m⟩⟩
 rw[g.fluxEq g.no e (λ U=>if U∈aY g.H g.R then act g.B else 0)
   (λ i h=>by have c:=(O6 h).2;rw[a.ax _ (g.os (g.no h)),bA (by omega),aZ c]),
   a.nn,show(aY (g.H∪g.P) univ).filter (λ U=>e∈D g.A {U})={e} by
     ext U;rw[ac,eg];exact⟨λ v=>by rw[f _ v.1,eg] at v;exact v.2.symm,
       by rintro rfl;exact⟨w,by rw[f _ w];simp⟩⟩,
   sum_singleton,aZ l,p,f _ w,cI,gj,pwr,jO];ring
lemma ycE (a:g.Full true)(he:e∈g.ER):
 Bnd n |g.flux g.Yc e-g.G| (-1454):=by
 have b:=g.hb;obtain⟨u,l,r,w⟩:=g.gd;obtain⟨ap,aq,aq2⟩:=ui g.q;have h:=w3 he (by omega:3<=g.b-1)
   ((eI 2 (mQ _)).trans g.lit.big) l w u ap
 have eq:g.flux g.Yc e=∑ U∈n8 g.R e (g.b-1) with
    M8 (aI U) (aA g.H)∧a6 g.H g.P U<=1,act g.Q*p (g.H∪g.P) {U}:=by
   rw[g.fluxEq g.yo e (λ _=>act g.Q) (λ i h=>by
     have:=(O6 h).2;rw[a.ax _ (g.os (g.yo h)),bA (by omega),bA (by omega)]),
     a.yy,aZ rfl,a.env,aZ rfl]
   refine aX ?_ λ _ _=>rfl;have c:=(O8 (P0 he).1).2;have m:=(P0 he).2;ext U;rw[M1,O5,n8,ac,ac,ac,ac,ac,de,aY,ag];simp only[aI,ah,c];have h:e∉aA (g.H∪g.P):=m;tauto
 have y:=g.gm a;have p:0<=ray g.R.card (g.b-1):=by unfold ray nu d;positivity
 refine(((y.mul (g.dbl.mul g.dm)).add (g.qm.mul y)).sub (fI _) ?_).up _ (by decide)
 rw[eq,G,act];have v:=aW aq2 p;have t:=(abs_le.mp h);have j:=aW aq (ak p (ak g.dbl.p g.dm.p));apply abs_le.mpr;constructor <;> linarith only[t,v,j,aW aq p,ak (bH g.Q) p]
lemma ycProd (a:g.Full true)(he:e∈g.ER):
 Bnd n |g.flux g.Yc e*g.flux g.N e+g.flux g.Yc e*g.flux g.Yc e/2-
    g.G*(g.B+g.G)/2| (-2400):=by
 rw[g.bitE a he];let y:=g.flux g.Yc e;have v:=g.ycE a he;have d:=g.gm a;have q:Bnd n y (-996):=(d.add v).sub (g.fp ..)
   (by unfold y;linarith only[le_abs_self (g.flux g.Yc e-g.G)])
 obtain⟨ap,aq,aq2⟩:=ui g.bp;have h:Bnd n |act g.B-g.B| (-1978):=g.bm.pow.sub (fI _)
   (by rw[act,abs_sub_comm,cK (sub_nonneg.mpr aq)];exact aq2)
 refine(((q.mul h).add (v.mul ((g.bm.add q).add d))).sub (fI _) ?_).up _ (by decide)
 have w:0<=g.B+y+g.G:=dX (dX g.bp q.p) d.p;have u:=abs_add_le (y*(act g.B-g.B)) ((y-g.G)*(g.B+y+g.G));rw[lG,cK q.p,lG,cK w] at u;change |y*(act g.B/2)+y*y/2-g.G*(g.B+g.G)/2|≤y*|act g.B-g.B|+|y-g.G| *(g.B+y+g.G);rw[show y*(act g.B/2)+y*y/2-g.G*(g.B+g.G)/2=
   (y*(act g.B-g.B)+(y-g.G)*(g.B+y+g.G))/2 by ring,abs_div,abs_of_pos (by norm_num:(0:Ml)<2)]
 exact aM (div_le_self (fI _) (by norm_num)) u
set_option maxHeartbeats 1400000 in
lemma ycTotal (a:g.Full true):
 |g.pd g.Yc g.N+g.pd g.Yc g.Yc/2-g.G*(g.B+g.G)/2*d g.R.card|≤2/1000000:=by
 let v:=g.G*(g.B+g.G)/2;have db:=g.gm a;have t:0<aV n:=by linarith only[g.big]
 have su:g.ER⊆aI univ:=aO.trans (bD (bT _));have p:((g.ER.card:Ml))<=(n:Ml)^2:=by
   have m:=(aB (α:=Ml)).mpr (aC su);rw[aI,aP,bB] at m;exact m.trans (d6 M9)
 have w:|g.pd g.Yc g.N+g.pd g.Yc g.Yc/2-g.ER.card*v|≤1/1000000:=by
   rw[g.flow,g.flow,lS,<-aH];rw[<-dT su (λ e _ r=>by
     have m:g.flux g.Yc e=0:=by
       refine gF λ i h=>False.elim (r ?_);obtain⟨u,l⟩:=O6 h;have j:i.U∈g.Yc.image Test.U:=hS _ u;rw[a.yy,aZ rfl] at j;have c:=(O8 (O6 (O6 j).1).1).1;rw[a.env,aZ rfl,de] at l;exact dk (bD c) (Subset.refl _) l
     simp only[m,eL,zero_div,hO]),
     <-aD,<-M3,<-bC]
   refine(abs_sum_le_sum_abs ..).trans (aM ?_
     (((g.nn.pow.sub (O4 _) p).mul (show Bnd n (aV n^(-2400:ℤ)) (-2400) from
       ⟨g.big,by positivity,M9⟩)).small (by decide)))
   rw[<-aD,<-M3];exact aE λ e h=>(g.ycProd a h).l
 have u:((g.ER.card:Ml))+((occ (g.H∪g.P) g.R:Mm):Ml)=OMA.S_erdos_1156.d g.R.card:=
   u3 rfl _
 have o:Bnd n (occ (g.H∪g.P) g.R) 1515:=by
   rw[r9,dI];exact((g.nat 1514).sub (oY ..) a.cap).add
     (g.wm.sub (O4 _) (P3 (aC cO)))
 have b:=(o.mul (db.mul (g.bm.add db))).small (by decide)
 have j:=ak o.p (ak db.p (dX g.bp db.p));have c:=bZ (·*v) u;unfold v at w c;apply abs_le.mpr;constructor <;> linarith only[abs_le.mp w,c,b,j]
def cv (A:Mo n)(U V:aG n):=p A ({U}∪{V})-p A {U}*p A {V}
def f7 (A X Y:Mo n):=∑ U∈X,∑ V∈Y,cv A U V
omit g in
lemma s6 (A X Y:Mo n):0<=f7 A X Y:=
 M6 λ _ _=>M6 λ _ _=>sub_nonneg.mpr (uw ..)
omit g in
lemma yx (A X Y:Mo n):f7 A X Y=f7 A Y X:=by
 rw[f7,f7,fE];exact aX rfl λ _ _=>aX rfl λ _ _=>by rw[cv,cv,union_comm,cY]
omit g in
lemma F9 (A X:Mo n){J Y:Mo n}(s:J⊆Y):
 f7 A Y X-f7 A J X=f7 A (Y\J) X:=by
 rw[f7,f7,f7,<-io s,add_sub_cancel_right]
lemma cvBound {A X Y:Mo n}{l k:Mm}{R:aG n}(hr:85*n<=100*R.card)
 (hk:k<=g.b) (hw:g.b<=k+1) (hl:l<=2)
 (sx:∀ U∈X,U.card<=g.b∧(l=0∨U.card+l<=k))
 (sy:∀ V∈Y,V∈R.powersetCard k∧occ A V<=2):
 f7 A X Y<=(∑ U∈X,p A {U})*rt n R.card k 2 l:=by
 rw[f7,M5];refine aE λ U h=>?_;let T:=Y.filter λ V=>2<=(V∩U).card;have w:T⊆rQ R U k 2 l:=by
   intro V m;obtain⟨r,s⟩:=O6 m;have a:=(sy V r).1;refine O7 ⟨a,s,?_⟩;have t:=sx _ h;have i:=(aC (show V∩U⊆V from aN)).trans_eq (O8 a).2;have j:=aC (show V∩U⊆U from cO);omega
 have y:=xA g.h hr (sx _ h).1 hk hw (by decide:2<=3) hl (ds A U)
    w (λ _ m=>(sy _ (O6 m).1).2)
 rw[<-dT (show T⊆Y from aJ ..) (λ V m v=>by
   have q:M8 (D A {U}) (D A {V}):=by
     by_contra f;obtain⟨e,j,k⟩:=S5 f;obtain⟨d,c⟩:=O8 (ds _ _ j);exact v (O7 ⟨m,c.symm.le.trans
       (aC (subset_inter (O8 (ds _ _ k)).1 d))⟩)
   exact sub_eq_zero.mpr (o8 (i:=ban U) (j:=ban V) q))]
 refine(aE (λ V _=>eD (p A ({U}∪{V}))
   (ak (pp A {U}).le (pp A {V}).le))).trans (y.trans_eq ?_)
 unfold rt;ring
lemma hits {A X:Mo n}{R:aG n}{k:Mm}(s:D g.H g.P⊆aI R)
 (hk:2<=k) (sx:∀ U∈X,U∈R.powersetCard k∧occ A U<=2∧0<a6 g.H g.P U):
 (∑ U∈X,p A {U})<=4*((D g.H g.P).card*ray R.card k):=by
 rw[<-xL s hk,oq,M4];refine(aE ?_).trans (ao
   (show X⊆R.powersetCard k from λ _ h=>(sx _ h).1)
   λ _ _ _=>by have:=cE k;positivity)
 intro U h;obtain⟨m,v,q⟩:=sx _ h;have t:=(pq v);rw[(O8 m).2] at t;exact t.trans (bj (le_mul_of_one_le_left (cE _).le (by exact_mod_cast q)) (by norm_num))
def M2 (g:FieldG n):=(O5 (g.b-1) g.H g.R).filter λ U=>a6 g.H g.P U=0
def fullC (g:FieldG n):=O5 (g.b-1) g.H g.R
def fullH (g:FieldG n):=eF g.b g.H
lemma cBound {A X Y:Mo n}(s:X⊆g.fullC)
 (l:Y⊆g.fullH) (v:∀ V∈Y,occ A V<=2):
 f7 A X Y<=(∑ U∈X,p A {U})*rt n n g.b 2 1:=by
 have b:=g.hb;have t:=g.cvBound (A:=A) (X:=X) (Y:=Y)
   (show 85*n<=100*(univ:aG n).card by rw[bB];omega)
   M9 (by omega) (by decide:1<=2) (λ U m=>by
     have:=(O8 (O6 (s m)).1).2;constructor <;> omega) (λ _ h=>⟨(ord (l h)).1,v _ h⟩)
 rw[bB] at t;exact t
lemma hrs:Bnd n (rt n n g.b 2 1) (-470):=
 (g.hbnd 1510 (by norm_num;linarith only[g.h.hi]) 2 1).up _ (by decide)
lemma qHit (a:g.Full true){A X Y:Mo n}
 (s:X⊆g.fullC) (c:∀ U∈X,occ A U<=2∧0<a6 g.H g.P U)
 (l:Y⊆g.fullH) (v:∀ V∈Y,occ A V<=2):
 g.Q*f7 A X Y<=1/1000000:=by
 have b:=g.hb;obtain⟨K,r,t⟩:=g.sh;have w:=g.hits ((o6 t (by omega) g.H).1.trans aO) (by omega:2<=g.b-1)
   (λ U m=>⟨(O6 (s m)).1,c U m⟩)
 refine(bj ((g.cBound s l v).trans (aW w g.hrs.p)) g.q).trans ?_;exact aM (gN (by unfold G;ring))
   ((((g.cst (y:=4) (by norm_num) (by norm_num)).mul (g.wm.mul (g.gm a))).mul g.hrs).small (by decide))
lemma centerC:
 centerB g.b g.H g.R=f7 g.H g.fullC g.fullH:=by
 refine aX rfl λ U h=>aX rfl λ V m=>?_;have y:D g.H {U}=aI U:=by
   rw[de,aY,cj (O6 h).2]
 rw[cv,p,e3,y,de,p,p,y,de]
lemma crossC (a:g.Full true):
 oE (h9 g.A) g.Yc g.L=act g.Q*f7 g.A g.M1 g.M0:=by
 have b:=g.hb;rw[f7,<-(show g.Yc.image Test.U=g.M1 from a.yy.trans (aZ rfl)),<-a.ll,
   gV (g.inj.mono (show(↑g.Yc:Set (Test n))⊆g.F from g.yo.trans g.os)),M4]
 refine aX rfl λ i h=>?_;rw[gV (g.inj.mono (show(↑g.L:Set (Test n))⊆g.F from g.lo.trans g.os)),M4];have c:=(O6 h).2;exact aX rfl λ j m=>by
   rw[h9,oi,a.ax _ (g.os (g.lo m)),aZ (O6 m).2,N2,
     a.ax _ (g.os (g.yo h)),bA (by omega),bA (by omega)];rfl
lemma chCol:
 g.Q*f7 g.H g.M2 (g.fullH\g.M0)<=1/1000000:=by
 have b:=g.hb;let Y:=g.fullH\g.M0;have y:Y⊆g.fullH:=aO;have t:=g.hits (aO.trans (cR _)) (by omega:2<=g.b) (X:=Y) (A:=g.H) (by
   intro V m;obtain⟨j,r⟩:=P0 m;exact⟨(ord j).1,(ord j).2.1.trans (by decide),jA
     (λ t=>r (O7 ⟨j,t⟩))⟩)
 rw[bB] at t;have w:=g.cvBound (A:=g.H) (X:=Y) (Y:=g.M2) g.hr
   (cJ g.b 1) (by omega) (by decide:0<=2)
   (λ U m=>by have:=(O8 (ord (y m)).1).2;constructor <;> omega)
   (λ V m=>by
     obtain⟨h,z⟩:=O6 (O6 m).1;exact⟨h,by rw[occ,R5 z,dY];decide⟩)
 rw[yx];refine(bj w g.q).trans ?_;rw[dZ];exact(aW t (g.cbnd 2 0).p).trans
   ((((g.cst (y:=4) (by norm_num) (by norm_num)).mul (g.wm.mul g.tm)).mul (g.cbnd 2 0)).small (by decide))
lemma chAct:
 (g.Q-act g.Q)*f7 g.H g.fullC g.fullH<=1/1000000:=by
 obtain⟨_,q,r⟩:=ui g.q;have s:(∑ U∈g.fullC,p g.H {U})<=nu g.R.card (g.b-1):=by
   refine(aE (g:=λ U=>cx (g.b-1)) ?_).trans
     ((ao (show g.fullC⊆g.R.powersetCard (g.b-1) from aJ ..)
       λ _ _ _=>(cE _).le).trans_eq ?_)
   · intro U h
     obtain⟨m,t⟩:=O6 h;rw[pg,occ,R5 t,dY,(O8 m).2,pwr,fY,N2]
   rw[M3,aD,aP];rfl
 have v:=g.cBound (A:=g.H) (X:=g.fullC) (Y:=g.fullH) (Subset.refl _) (Subset.refl _)
   (λ _ h=>(ord h).2.1.trans (by decide))
 refine(bk r (v.trans (aW s g.hrs.p)) (s6 ..) (bH g.Q)).trans ?_;exact aM (gN (by ring)) (((g.qm.mul g.vm).mul g.hrs).small (by decide))
set_option maxHeartbeats 1200000 in
lemma cleanHard (a:g.Full true):
 |oE (h9 g.A) g.Yc g.L-g.Q*centerB g.b g.H g.R|≤4/1000000:=by
 have u:g.M2⊆g.M1:=by
   intro U h;obtain⟨m,e⟩:=O6 h;exact O7 ⟨m,e.le.trans (by decide)⟩
 have w:g.M1⊆g.fullC:=aJ ..;have q:g.M0⊆g.fullH:=aJ ..;have t:f7 g.A g.M2 g.M0=f7 g.H g.M2 g.M0:=by
   refine aX rfl λ U h=>aX rfl λ V m=>?_;simp only[cv,p,e3,a.env,↓reduceIte,yw (O6 h).2,yw (O6 m).2]
 have c (U) (m:U∈g.fullC):occ g.H U=0:=by
   rw[occ,R5 (O6 m).2,dY]
 have z (U) (m:U∈g.fullC) (l:U∉g.M2):0<a6 g.H g.P U:=
   jA (λ r=>l (O7 ⟨m,r⟩))
 have k:=g.qHit a (A:=g.A) (X:=g.M1\g.M2) (aO.trans w) (by
   intro U h;obtain⟨v,l⟩:=P0 h;have:=(O6 v).2;rw[a.env,aZ rfl,r9,c U (w v)];exact⟨by omega,z _ (w v) l⟩) q (by
     intro V m;rw[a.env,aZ rfl,r9,(O6 m).2,hO];exact(ord (q m)).2.1.trans (by decide))
 have j:=g.qHit a (A:=g.H) (X:=g.fullC\g.M2) aO (by
   intro U h;obtain⟨v,l⟩:=P0 h;exact⟨by rw[c _ v];decide,z _ v l⟩) (Subset.refl _) (λ _ h=>(ord h).2.1.trans (by decide))
 have m:f7 g.H g.M2 g.fullH-f7 g.H g.M2 g.M0=f7 g.H g.M2 (g.fullH\g.M0):=by
   rw[yx,yx _ _ g.M0,yx _ _ (_\_),F9 _ _ q]
 obtain⟨ap,aq,_⟩:=ui g.q;change act g.Q<=g.Q at aq;have l:=g.chCol;rw[g.centerC,g.crossC a];have d:=F9 g.A g.M0 u;rw[t] at d;have i:=F9 g.H g.fullH (u.trans w);have r:=g.chAct;have y:=aW aq (s6 g.A (g.M1\g.M2) g.M0);have o:=ak ap (s6 g.A (g.M1\g.M2) g.M0);change 0<=act g.Q*_ at o;rw[<-d] at y o k;rw[<-i] at j;rw[<-m] at l;have x:=aW aq (s6 g.H g.M2 g.M0);have y1:=bj (sub_nonneg.mp (show 0<=f7 g.H g.fullC g.fullH-f7 g.H g.M2 g.fullH by
   rw[i];exact s6 ..)) g.q
 have y2:=bj (sub_nonneg.mp (show 0<=f7 g.H g.M2 g.fullH-f7 g.H g.M2 g.M0 by
   rw[m];exact s6 ..)) g.q
 have y3:=bj (sub_nonneg.mp (show 0<=f7 g.H g.fullC g.fullH-f7 g.H g.M2 g.M0 by
   linarith only[s6 g.H (g.fullC\g.M2) g.fullH,i,m,s6 g.H g.M2 (g.fullH\g.M0)]))
   (sub_nonneg.mpr aq)
 apply abs_le.mpr;constructor <;> linarith only[l,j,k,r,y,o,x,y1,y2,y3]
def target (z:Bool)(b:Mm)(H P:Mo n)(R:aG n)(Q B:Ml):=
 let G:=Q*ray R.card (b-1)
 coeff z*bump0 b H P+(if z then 0 else sq0 b H P)/2+
   (if z then G*(B+G)/2*d R.card+Q*centerB b H R else 0)
set_option maxHeartbeats 1500000 in
lemma estimate (a:g.Full z):
 |nW (b6 g.A g.O) g.I g.F-target z g.b g.H g.P g.R g.Q g.B|≤20/1000000:=by
 have t:=abs_le.mp (g.hardInc a);have y:=abs_le.mp (g.hardMain a);have s:=abs_le.mp (g.xSquare a);have b:=abs_le.mp g.reduce;unfold target;change |_-(_+_+(if z then g.G*(g.B+g.G)/2*d g.R.card+g.Q*centerB g.b g.H g.R else 0))|≤_;cases z
 · have v:g.Yc=∅:=by
     rw[<-image_eq_empty (f:=Test.U),a.yy];rfl
   simp only[v,pd,oE,sum_empty,Bool.false_eq_true,↓reduceIte] at s b ⊢;unfold pd oE at y;apply abs_le.mpr;constructor <;> linarith only[s,b,t,y]
 have k:=abs_le.mp (g.ycTotal a);have m:=abs_le.mp (g.cleanHard a);simp only[↓reduceIte] at s ⊢;apply abs_le.mpr;constructor <;> linarith only[s,b,t,y,k,m]
lemma totalBound {v u:Word n} (h:(v++u).Nodup)
 (e:g.F=(v++u).toFinset) (f:g.I=v.toFinset) (a:g.Full z):
 |links g.A u v-target z g.b g.H g.P g.R g.Q g.B|+sD g.A u v≤12/100000:=by
 have b:fit g.A u v (nW (b6 g.A g.O) g.I g.F) (1/10000):=by
   unfold fit;rw[←e,←f]
   exact⟨g.O,g.os,g.ρ,g.rho.p,λ _ i=>g.rateAll i,rfl,g.costSmall⟩
 have d:=wV h b
 linarith only[d,g.estimate a,abs_sub_le (links g.A u v) (nW (b6 g.A g.O) g.I g.F)
   (target z g.b g.H g.P g.R g.Q g.B)]
set_option maxHeartbeats 2200000 in
lemma fullOf (az:g.A=if z then g.H∪g.P else g.H)
 (c:hit g.H g.R<=aV n^1514) (d:(n:Ml)^2<=10*d g.R.card)
 (ax:∀ i∈g.F,i.a=if i.U.card=g.b then 1 else if i.U.card=2 then
   (if i.U∈aY g.H g.R then act g.B else 0) else act g.Q)
 (pt:∀ i∈g.I,z=true->c9 g.b g.H g.P i=true)
 (bc:∀ i∈g.F,i.U.card=2 -> i.U∈aY g.H univ)
 (cy:∀ i∈g.F,i.U.card=g.b-1->z=true)
 (ha:∀ U∈g.fullH,z=false∨a6 g.H g.P U<=1 -> U∈g.F.image Test.U)
 (ya:z=true -> (g.M1 ⊆ g.F.image Test.U))
 (na:g.E0⊆g.F.image Test.U):
 g.Full z:=by
 have b:=g.hb;have ti (i) (m:i∈g.F) (r:i.U.card≠g.b-1):i∈g.I↔0<a6 g.H g.P i.U:=by
   refine⟨λ h=>(g.near i h r).1,λ v=>byContradiction λ j=>?_⟩;exact(o7 g.H g.P i.U).mpr v (g.far i m j)
 have pick (i) (h:i∈g.T):z=false∨a6 g.H g.P i.U<=1:=by
   by_cases v:z=true
   · right
     refine(of_decide_eq_true (pt i (Q2 h).1 v)).resolve_right ?_;rintro⟨_,W,j,q,s⟩;have t:aI W⊆aI i.U∩aA g.A:=by
       rw[az,aZ v,aA,bX];exact λ _ m=>Q3 ⟨bD s m,cF _
         (Q9 ⟨W,j,m⟩)⟩
     have w:=(aC t).trans (O6 (g.ts h)).2.1;rw[aI,aP,q] at w;exact(by decide:¬cS 4 2<=2) ((cH 2 (by omega:4<=g.b-1)).trans w)
   exact .inl (by cases z <;> first | rfl | contradiction)
 have hh (i) (m:i∈g.O) (q:i.U.card=g.b):i.U∈g.fullH:=by
   rcases g.info i (g.os m) with u|u|u
   · exact P1 ⟨u.2,λ j=>by
       have w:occ g.H i.U<=1:=(O6 m).2.2 q;have t:2<=occ g.H i.U:=(O6 j).2;omega⟩
   · have:=(O8 (O6 u.1).1).2;omega
   omega
 have oh (U) (h:U∈g.fullH) (v:z=false∨a6 g.H g.P U<=1):
   ∃ i∈g.O,i.U=U:=by
   obtain⟨i,m,rfl⟩:=Q0 (ha U h v);have u:=(ord h).2.1;refine⟨i,O7 ⟨m,?_,λ _=>u⟩,rfl⟩;rcases v with p|p
   · rw[az,bA (by simp[p])];omega
   have:=g.oadd i.U;omega
 have ne (U) (h:U∈aY g.H univ):
   U∈g.E0↔a6 g.H g.P U=0:=by
   obtain⟨h,m⟩:=P0 h;have u:aI U={U}:=by
     have c:=(O8 h).2;ext e;rw[aI,ah,eg];exact⟨λ a=>aL a.1 (by rw[a.2,c]),by rintro rfl;exact⟨Subset.refl _,c⟩⟩
   rw[a6,u,gx,<-aQ,disjoint_singleton_left,
     E0,aY,ag,D,ag,aA,bX,bF]
   unfold aA at m;simp only[aA];tauto
 refine⟨az,c,d,ax,?_,?_,?_,?_⟩
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;exact O7 ⟨O7 ⟨hh _ (g.ts t) r,
       (g.near _ (Q2 t).1 (by omega)).1⟩,pick _ t⟩
   intro m;obtain⟨v,y⟩:=O6 m;obtain⟨h,j⟩:=O6 v;obtain⟨i,w,rfl⟩:=oh _ h y;have q:=(O8 (ord h).1).2;exact Q1 ⟨i,O7 ⟨Q3
     ⟨(ti _ (g.os w) (by omega)).mpr j,w⟩,q⟩,rfl⟩
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;have u:=cy _ (g.os (g.ts t)) r;rw[aZ u];rcases g.info i (g.os (g.ts t)) with k|k|k
     · omega
     · exact O7 ⟨k.1,(pick _ t).resolve_left (by simp[u])⟩
     omega
   split
   next v=>
     intro m;obtain⟨i,h,rfl⟩:=Q0 (ya v m);obtain⟨w,t⟩:=O6 m;obtain⟨j,o⟩:=O6 w;have q:=(O8 j).2;have r:occ g.H i.U=0:=by rw[occ,R5 o,dY]
     have:=g.oadd i.U;have u:i∈g.I:=by
       rcases g.info _ h with k|k|k
       · omega
       · exact k.2.2.1
       omega
     exact Q1 ⟨i,O7 ⟨Q3 ⟨u,O7
       ⟨h,by omega,λ _=>by omega⟩⟩,q⟩,rfl⟩
   simp
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;obtain⟨u,v⟩:=P0 t;exact O7 ⟨hh _ u r,fN
       (mt (ti i (g.os u) (by omega)).mpr v)⟩
   intro m;obtain⟨u,v⟩:=O6 m;obtain⟨i,w,rfl⟩:=oh _ u (.inr (v.le.trans (by decide)))
   have q:=(O8 (ord u).1).2;exact Q1 ⟨i,O7 ⟨P1 ⟨w,λ h=>by
     have:=(g.near _ h (by omega)).1;omega⟩,q⟩,rfl⟩
 ext U;constructor
 · intro m
   obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;obtain⟨u,v⟩:=P0 t;exact(ne _ (bc i (g.os u) r)).mpr (fN (mt (ti i (g.os u) (by omega)).mpr v))
 intro m;obtain⟨i,w,rfl⟩:=Q0 (na m);have q:=(O8 (P0 m).1).2;have v:=(ne _ (bc _ w q)).mp m;have h:occ g.A i.U<=2:=by
   unfold occ;refine(aC aN).trans ?_;rw[aI,aP,q];decide
 exact Q1 ⟨i,O7 ⟨P1 ⟨O7
   ⟨w,h,λ _=>by omega⟩,λ j=>by have:=(g.near _ j (by omega)).1;omega⟩,q⟩,rfl⟩
end FieldG
lemma u4 (w:aG n->Ml)(m:U∈Y):∃ j∈i5 Y w,j.U=U:=by
 unfold i5;exact⟨_,ck.mpr ⟨U,mem_toList.mpr m,rfl⟩,rfl⟩
set_option maxHeartbeats 1200000 in
lemma Gt {h q s X Y V W:Ml}(b:Mm)(H P:Mo n)(R:aG n)
 (l:|X-FieldG.target true b H P R (|s*q|) (|h*s|)|+V≤12/100000)
 (m:|Y-FieldG.target false b H P R (|s*q|) (|h*s|)|+W≤12/100000)
 (q0:0<= s*q) (h0:h*s<=0)
 (e:|h8 b H P-(FieldG.sq0 b H P/2-FieldG.bump0 b H P)|≤1/1000000):
 |X-Y+h8 b H P-g6 b R.card H R h q s|+(V+W)≤1/1000:=by
 simp only[FieldG.target,FieldG.coeff,Bool.false_eq_true,↓reduceIte,
   cK q0,abs_of_nonpos h0] at l m
 have t:g6 b R.card H R h q s=
   (s*q*ray R.card (b-1))*(-(h*s)+s*q*ray R.card (b-1))/2*d R.card+s*q*centerB b H R:=by
   unfold g6 ray;ring
 rw[t];apply kP.mp;apply abs_le.mpr;constructor <;>
   linarith only[abs_le.mp e,abs_le.mp (kP.mpr l),abs_le.mp (kP.mpr m)]
set_option maxHeartbeats 11500000 in
lemma s7 (a:bs n b x)
 (hx:996/1000<x) (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C) {s:Ml} (sp:0<= s) (s2:s<=2):
 let c:=b-1;let f:=dD c r;let m:=(r c:Ml);let V:=nu M c;let q:=if x-1<=46/100 then m/V else 0;let h:=2*(q*V*d c-f)/d M;let U:=c7 b H q s i
 |oj b H i.2 h U-(s^2/2-s)*(f^2/d M+q*m)|+
   kept b H i.2 h U (c9 b H i.2)<=18/10000:=by
 obtain⟨_,l,z,w⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 l).2.1;subst M;intro c f m V q h;let R:=cC i.1;intro U;let P:=i.2;let t:=b9 b H P (λ e=>h*U.w e);let v:=a7 H P t;let u:=f5 H P t;have hr:85*n<=100*R.card:=p.2.2.2.1.1;obtain⟨g,th,sl,hc,nb⟩:=i6 a p.1.1 hr;have hb:8<=b:=by exact_mod_cast (show(8:Ml)<=b by linarith only[a.bL.1,(dN a.big).1])
 have h4:4<=b:=by omega
 have cp:1<=c:=by unfold c;omega
 have np:0<(n:Ml):=by linarith only[(bw a).1]
 have eq:(n:Ml)=aV n^1000:=by rw[cW];norm_num[bE]
 obtain⟨vp,qp,qv,qn⟩:=qScale a p hx;have fn:f<=n*aV n:=(Duo.xZ a p).2.2.2.2.2.2
 have wc:((D H P).card:Ml)<=n*aV n:=by
   rw[(o6 z cp H).2.1];exact(eD _ (show 0<=dS H P from O4 _)).trans fn
 obtain⟨_,_,_,_,hp,_,hl⟩:=Duo.rateSpan (q:=q) a p
   (by unfold q;split;exact .inl rfl;exact .inr rfl)
 change h<=0 at hp;have hb₀:-h*n<=20*aV n:=hl.trans (bj a.small.2.1 (by norm_num))
 have h0:h*s<=0:=mul_nonpos_of_nonpos_of_nonneg hp sp
 have jp:s*h/2<=0:=by linarith only[h0]
 have bn:|h*s| *n<=2*aV n^10:=by
   rw[abs_of_nonpos h0]
   linarith only[bj hb₀ sp,aW s2 (show 0<=aV n by linarith[a.small.2.2.2]),
     a8 a.small.2.2.2 (by decide:1<10),a.small.2.2.2]
 have js:-(s*h/2)*aV n^1000<=aV n^10:=by
   rw[abs_of_nonpos h0,eq] at bn;linarith only[bn]
 have q0:0<= s*q:=ak sp qp;have q2:|s*q| *V<=2*n:=by
   rw[cK q0,aT];exact bk s2 qv (ak qp vp.le) (by norm_num)
 have q3:|s*q| *n<=2*aV n^200:=by
   rw[cK q0,aT];exact bk s2 qn (ak qp np.le) (by norm_num)
 have ct:|s*q|≠0->x<=146/100:=by
   intro y;by_contra! r;exact y (by unfold q;rw[bA (by linarith only[r]),ei,abs_zero])
 have approx:|oj b H i.2 h U-(s^2/2-s)*(f^2/d R.card+q*m)-
   (oV b H i.2 h U-g6 b R.card H R h q s)|≤3/10000:=by
  let T:=aV n;let δ:=T^540/(n:Ml);let L:=ray R.card c;let N:=d R.card;let Q:=s*q;let J:=s*h/2;let w:=((D H P).card:Ml);let I:=dS H P
  have u:=z;have t:=(O6 hi).2.2.2;have hitb:=hc;have hc:3<=c:=by unfold c;omega
  have tp:1000<=T:=a.small.2.2.2;have tp':1<=T:=by linarith
  have dp:0<N:=(Duo.xZ a p).1
  have cb:(c:Ml)<=T:=(P3 (cJ ..)).trans a.small.2.1
  have mn:m<=n:=(Duo.xZ a p).2.2.2.2.2.1
  have q2:Q*V<=2*n:=by rw[cK q0] at q2;exact q2
  have q3:Q*n<=2*T^200:=by rw[cK q0] at q3;exact q3
  have q1:Q<=1:=by
    have z:q<=1/4:=(x9 a p hx).1;unfold Q;linarith only[aW s2 (show 0<=q from qp),z]
  have qeq:q=m/V∨q=0:=by unfold q;split <;> simp
  have ip:0<=I:=O4 _;have il:I<=T^550:=by
    unfold T;rw[cW];exact t.2.1.trans_eq (by norm_num)
  have wi:w=f-I:=(o6 u cp H).2.1;have wp:0<=w:=O4 _;have wf:w<=f:=by linarith only[wi,ip]
  have lp:0<=L:=N8 (ak vp.le (O4 _)) dp.le;have lc:Q*L*n<=20*T^2:=uj np dp nb q2 (O4 _) (d6 cb);have a₀:=y5 tp eq np q0 q3 q2 lp lc (ak wp lp)
    (aW (wf.trans fn) lp) (show 0<= m from O4 _) mn il
  have gg:Gd (H∪P) (T^514+c):=Duo.wB g.deg (Duo.x2 u);have cw:2*(c:Ml)^2*(T^514+c)<=R.card*(2*δ):=by
    have z:(c:Ml)<=T^514:=cb.trans (ix tp' (by decide))
    have y:2*(c:Ml)^2*T^514<=(R.card:Ml)*δ:=g.e';linarith only[y,bj z (bH (c:Ml))]
  obtain⟨lo,up⟩:=Js hc u (by change 2*(b-1)<=R.card;have:=g.big;omega) (by positivity) cw gg
  obtain⟨tu,tl⟩:=y4 g dp;have j:=LZ a q0 q1 (by unfold pwr;positivity) ((bj tu q0).trans q2) q3
  have ec:=F2 q0 (ak wp lp) (show 0<= m from O4 _) lp ip
    (show 0<=δ by unfold δ;positivity) rfl wi lo up tu tl j a₀
  have ed:|ry b H P R Q-(-Q*centerB b H R-Q*V*d c/N*f+Q^2*V/2-Q*m)|≤2/10000:=by
    change |(Q-(1-exp (-Q)))*((O5 c H R).card/pwr (c.choose 2))-
      (1-exp (-Q))*(∑ U∈O5 c H R,bump b H P U)+Q*(V*d c/N)*f-Q^2*V/2+Q*m|≤_ at ec
    unfold ry;dsimp only;convert ec using 2;unfold c;ring
  have bl:((aY H R).card:Ml)+hit H R=N:=by
    unfold hit aY N d;rw[<-dI,bO,aI,aP]
  have wu:w<=T^1600:=(wf.trans fn).trans (by rw[eq,<-iK];exact fT tp' (by decide))
  have bu:((aY H R).card:Ml)<=N:=by linarith only[bl,oY H R]
  have bm:N-((aY H R).card:Ml)<=T^1600:=by
    rw[<-bl,add_sub_cancel_left];exact hitb.trans (fT tp' (by decide))
  have fw:f-w<=T^600:=by rw[wi,sub_sub_cancel];exact il.trans (fT tp' (by decide))
  have be:=E9 tp jp js wp wu bu bm wf fw;have hs:h*s=2*J:=by unfold J;ring
  have h0:min (h*s) 0=2*J:=by rw[hs,eO (mul_nonpos_of_nonneg_of_nonpos (by norm_num) jp)]
  have id:=vL u cp H q0 dp vp qeq;dsimp only at id;rw[id,h0,hs];unfold g6;dsimp only;rw[add_sub_cancel_right];exact(abs_add_le ..).trans ((N1 ed be).trans (by norm_num))
 have chk (l6:Bool):
   let A:=if l6 then H∪P else H;let t':=if l6 then (U.ts++v).filter (c9 b H P) else v
   |links A u t'-FieldG.target l6 b H P R (|s*q|) (|h*s|)|+sD A u t'≤12/100000:=by
   intro A t';have da:A=H∨A=H∪P:=by unfold A;split <;> simp
   have ins (j) (m:j∈t'):(j∈U.ts∧A=H∪P)∨j∈v:=by
     unfold t' at m
     split at m
     next y=>exact(P4 (Q4 m).1).imp (λ i=>⟨i,aZ y⟩) id
     exact .inr m
   have pick (j) (m:j∈t') (l:l6=true):c9 b H P j=true:=by
     rw[show t'=(U.ts++v).filter (c9 b H P) from aZ l] at m;exact(Q4 m).2
   have se (j) (m:j∈t') (y:A≠H):c9 b H P j=true:=pick j m
     (by by_contra e;exact y (bA e))
   let F:=(t'++u).toFinset;let I:=t'.toFinset;have pl (j) (m:j∈F):(j∈U.ts∧j∈I∧A=H∪P)∨j∈t:=by
     rcases P4 (R6 m) with k|k
     · rcases ins j k with r|r
       · exact Or.inl ⟨r.1,R7 k,r.2⟩
       exact Or.inr (Q4 r).1
     exact Or.inr (Q4 k).1
   have pn (j) (m:j∈F):j∈pool b H i h q s:=
     P5 ((pl j m).imp And.left id)
   have ds:gr Test.U (↑F:Set (Test n)):=by
     intro l hl j hj e;have q₁:=(poolInfo h4 (pn _ hl)).2.2;have q₂:=(poolInfo h4 (pn _ hj)).2.2;rw[e,<-q₂] at q₁;cases l;cases j;simp only[Test.mk.injEq];exact⟨e,q₁⟩
   let gg:FieldG n:=by
     refine⟨b,x,H,P,A,R,|s*q|,|h*s|,F,I,a,hb,hr,da,g,sl,th,w,
       p.1.1.2.2,⟨K,r,z⟩,wc,fI _,q3,q2,ct,fI _,bn,
       λ _ m=>R7 (gq _ (R6 m)),
       ds,?_,?_,?_,λ _ m=>se _ (R6 m)⟩
     · intro j m
       have b:=(poolInfo h4 (pn _ m)).2.1;rcases pl j m with r|r
       · have v:j.U∈O5 c H R:=g7 r.1
         have e:=(O8 (O6 v).1).2;unfold c at e;refine Or.inr (Or.inl ⟨v,?_,r.2⟩);rcases b with l|l|l
         · omega
         · exact l.2
         omega
       rcases P4 r with p|p
       · have e:j.U.card=2:=(O8 (P0 (g7 p)).1).2
         rcases b with l|l|l
         · omega
         · have:=(O8 l.1).2;omega
         exact Or.inr (Or.inr l)
       refine Or.inl ⟨oW p,?_⟩;obtain⟨V,f,rfl⟩:=R0 p;exact(P0 (mem_toList.mp f)).1
     · intro j m y
       exact ou H P t j ((P4 (R6 m)).resolve_left
         λ d=>y (R7 d))
     intro j m y;have v:j∈v:=(ins j (R6 m)).resolve_left λ d=>y
       (O8 (O6 (g7 d.1)).1).2
     obtain⟨k,o⟩:=Q4 v;have t:¬c6 H P j:=of_decide_eq_true o;refine⟨(o7 H P j.U).mp t,λ e=>?_⟩;rcases P4 k with y|y
     · have l:j.U.card=2:=(O8 (P0 (g7 y)).1).2;omega
     obtain⟨V,f,rfl⟩:=R0 y;obtain⟨d,l⟩:=P0 (mem_toList.mp f);by_contra! c;apply l;refine O7 ⟨O7 ⟨d,c⟩,?_⟩;rw[c6,de,disjoint_comm] at t;exact t
   have add (j) (m:j∈t) (y:l6=false∨a6 H P j.U<=1):j.U∈F.image Test.U:=by
     refine Q1 ⟨j,R7 (P5 ?_),rfl⟩;by_cases r:c6 H P j
     · exact .inr (Q5 ⟨m,decide_eq_true r⟩)
     left
     have vj:j∈v:=Q5 ⟨m,decide_eq_true r⟩;unfold t';split
     next u=>exact Q5 ⟨P5 (.inr vj),decide_eq_true (.inl (y.resolve_left (by simp[u])))⟩
     exact vj
   have nd:(t'++u).Nodup:=by
     have e:=Mk h4 H P (λ e=>h*U.w e) s q i
     unfold t';split;exact e.2
     exact e.1
   refine gg.totalBound (z:=l6) nd rfl rfl (gg.fullOf (z:=l6) rfl hc nb ?_
     (λ _ m=>pick _ (R6 m)) ?_ ?_ ?_ ?_ ?_)
   · intro j m
     change j.a=if j.U.card=b then 1 else if j.U.card=2 then
       (if j.U∈aY H R then FieldG.act |h*s| else 0) else FieldG.act |s*q|
     rw[(poolInfo h4 (pn j m)).2.2];simp only[c7,FieldG.act,abs_of_nonpos h0,neg_neg,cK q0,
       eO (neg_nonpos.mpr q0)]
     by_cases l:j.U∈aY H R
     · simp only[R] at l ⊢
       simp[l,eO h0]
     simp only[R] at l ⊢;simp[l]
   · intro j m e
     change j.U.card=2 at e;rcases pl j m with p|p
     · have y:j.U.card=b-1:=(O8 (O6 (g7 p.1)).1).2;omega
     rcases P4 p with d|d
     · exact g7 d
     have:=oW d;omega
   · intro j m e
     change j.U.card=b-1 at e;by_contra u;have y:j∈t:=by
       rcases P4 (R6 (show j∈F from m)) with q|q
       · rw[show t'=v from bA u] at q;exact(Q4 q).1
       exact(Q4 q).1
     have r:=(u2 h4 H P (λ e=>h*U.w e)).2 j y;omega
   · intro W m h
     obtain⟨a,r⟩:=P0 (show W∈eF b H from m);exact add (ban W) (P5 (.inr (ck.mpr
       ⟨W,mem_toList.mpr (P1 ⟨a,λ d=>r (O6 d).1⟩),rfl⟩))) h
   · intro y W m
     obtain⟨a,d⟩:=O6 (show W∈(O5 c H R).filter λ V=>a6 H P V<=1 from m);obtain⟨j,p,rfl⟩:=u4 (λ _=>-(s*q)) a;have q:j∈t':=by
       rw[show t'=(U.ts++v).filter (c9 b H P) from aZ y];exact Q5 ⟨P5 (.inl p),decide_eq_true (.inl d)⟩
     exact Q1 ⟨j,R7 (gq _ q),rfl⟩
   intro W m;obtain⟨d,y⟩:=P0 (show W∈aY (H∪P) univ from m);rw[aA,bX] at y;obtain⟨j,jm,rfl⟩:=u4 (λ e=>h*U.w e) (show W∈aY H univ from
     P1 ⟨d,λ r=>y (dG _ r)⟩)
   refine add j (P5 (.inl jm)) (.inr ?_);refine(aC aN).trans ?_;rw[aI,aP,(O8 d).2];decide
 have z:|oV b H P h U-g6 b R.card H R h q s|+kept b H P h U (c9 b H P)<=1/1000:=
   Gt b H P R (chk true) (chk false) q0 h0 (F8 a p hi)
 apply kP.mp;apply abs_le.mpr;constructor <;>
   linarith only[abs_le.mp approx,abs_le.mp (kP.mpr z)]
set_option maxHeartbeats 8000000 in
lemma denseEst : Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->px b k (x-1) H M K r:=by
 filter_upwards with n
 intro b x a k H hk hf hx M K r p
 let c:=b-1;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Ml)/V else 0;let h:=2*(q*V*d c-dD c r)/d M;let s:=1+10/bE n (1/5);let T:=dA b k (x-1) H M K r;have cp:1<=c:=by unfold c;have:=(bw a).2.1;omega
 obtain⟨y,z⟩:=oF cp r (show 0<=V by unfold V nu;positivity) (q:=q)
   (by unfold q;split;exact .inl rfl;exact .inr rfl) M
 change h<=0 at y;obtain⟨w,t⟩:=denseBits hf a p;change H6 b H h at t;obtain⟨lo,hi,up⟩:=H7 a
 have e (i:gS n):yJ b H h (Xb b H h q i) (c7 b H q 1 i) 1:=by
   simpa only[N2] using AI b H h z N9 i
 constructor
 · intro i v vi
   let j:=c9 b H i.2
   obtain⟨em,m,o⟩:=Duo.denseInfo v;have d:=L6 m o;have f:=(tO hf vi y t (e i) (by norm_num) j).1
   have sp:0<=s:=by unfold s bE;positivity
   have f':=(tO hf vi y t (AI b H h z sp i) w j).2
   obtain⟨a₁,a₂,_,a₃,a₄,a₅⟩:=x9 a p hx
   have step {u:Ml}(l:0<=u)(r₀:u<=2):=kP.mpr (s7 a hx p v l r₀)
   have lo':=(abs_le.mp (step (u:=1) N9 (by norm_num))).1
   have hi':=(abs_le.mp (step sp w)).2
   have hd:=(i6 a p.1.1 (R:=cC i.1) (by rw[em];exact p.2.2.2.1.1)).1.deg
   obtain⟨l,r'⟩:=xG a hd m o;have tail:=vI a hx p v h
   obtain⟨b₁,b₂⟩:=wL hf vi N9 (by norm_num: (1:Ml)<=2) a₁ a₂ i
   obtain⟨b₃,b₄⟩:=wL hf vi sp w a₁ a₂ i
   have L:=(yT j b₁ b₂).1;have U:=(yT j b₃ b₄).2
   rw[E8,vH,net] at L;rw[E8,net] at U
   dsimp only[s,Xb,h,q,V,c,j] at f f' tail L U hi'
   constructor
   · dsimp only;linarith only[lo,fee o,d,f,L,lo',l,tail,a₃]
   dsimp only;linarith only[hi,JX o,d,f',U,hi',r',a₄,a₅]
 intro i v u w' vi
 obtain⟨em,m,o⟩:=Duo.denseInfo v;obtain⟨en,m',o'⟩:=Duo.denseInfo w'
 have d:=L8 m o m' o';have f:=(tO hf vi y t (H4 (e i) (e u)) M9 (Duo.c5 c H i.2 u.2)).2
 obtain⟨dp,fp,b₁,b₂,_⟩:=Duo.xZ a p
 have l:=Duo.uE (Duo.want_holds a hx p i v u w') hf vi dp em en
 have g:=Duo.J7 a p.1.1 i.2 u.2
 have j:=Duo.wv m o o';have j':=Duo.wv m' o' o
 rw[union_comm u.2 i.2,dS,cU (aA u.2) (aA i.2)] at j'
 have d₁:=aW j fp;have d₂:=aW j' fp
 have d₃:=aW b₁ (show 0<=dS i.2 u.2 from O4 _)
 dsimp only[Xb,h,q,V,c] at f;dsimp only;rw[hJ 2 ((r (b-1):Ml)^2) (nu M (b-1))]
 dsimp only at l;unfold net Duo.slack at l
 simp only[Duo.rate,dS,neg_div,neg_sq] at l g d d₁ d₂ d₃ ⊢
 obtain⟨_,_,eq,_,a₄,_⟩:=x9 a p hx
 linarith only[up,L5 o o',d,f,l,g,d₁,d₂,d₃,a₄,eq,b₂]
end
end OMA.S_erdos_1156.PlantCalc.Avoid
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
lemma dense_iff : H4 ↔
    Reg fun n b x => ∀ k H T, route n b x k H T →
      996/1000 < x → Single b H T ∧ Pair b H T := by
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
open PlantCalc PlantCalc.Avoid in
lemma dense_step : H4 := by
  apply dense_iff.mpr
  filter_upwards [denseEst] with n d
  intro b x h k H T hT hx
  rcases hT with ⟨_,hk,hf,⟨h',_⟩|⟨_,M,K,p,t,e⟩⟩
  · exact (not_lt_of_ge h' hx).elim
  rw [e]
  exact w7 h hx hf t (d b x h k H hk hf hx M K p t) (zS h t)

end OMA.S_erdos_1156

theorem OMA.solution : OMA.R_erdos_1156_R4.H4 := OMA.S_erdos_1156.dense_step
