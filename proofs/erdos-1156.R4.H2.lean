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
lemma missBound {α:Type} {s:Finset α} (hs:s.Nonempty)
   (P:α->Prop) (Z:α->ℝ) {e m:ℝ}
   (hz:∀ x∈s,P x->Z x=0) (hp:0 < m) (he:0<=e) (hu:e<=1)
   (h₁:(1-e)^2*m<=av s Z)
   (h₂:av s (λ x=>(Z x)^2)<=(1+e)^2*m^2+e*m*av s Z) :
   mass s P<=8*e:=by
 have hc:(0:ℝ) < s.card:=by exact_mod_cast cZ.mpr hs
 have ha:=(dC hc).mp h₁
 have hb:=(bW hc).mp h₂
 rw[add_mul,aT (e*m),av,bI _ hc.ne'] at hb
 have hi:(∑ x∈s,(if P x then (1:ℝ) else 0)*m^2) <=
     ∑ x∈s,((Z x)^2-(2*m)*Z x+m^2):=by
   apply aE
   intro x hx
   by_cases h:P x
   · simp[h,hz x hx h]
   simp only[bA h,eL]
   nlinarith[bH (Z x-m)]
 rw[<-Finset.sum_mul,<-L7,aH,bC,
   <-Finset.mul_sum,Finset.sum_const,aD] at hi
 apply(bW hc).mpr
 apply cancelR _ (by exact jE hp 2:0 < m^2)
 have h₃:=mulL ha (show 0<=(2-e)*m from
   ak (by linarith) hp.le)
 have h₄:(1+e)^2+1-(2-e)*(1-e)^2<=8*e:=by
   nlinarith[ak (bH e) (sub_nonneg.mpr hu)]
 linarith only[hi,hb,h₃,mulR h₄ (ak (bH m) hc.le)]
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
theorem colorBy {G:Graph n} {P:Fam n} (hp:proper G P)
   (h:∀ v:Fin n,∃ U∈P,v∈U):chi G<=P.card:=by
 let c:=λ v=>(⟨Classical.choose (h v),(Classical.choose_spec (h v)).1⟩:↥P)
 have hc (v):v∈(c v).val:=(Classical.choose_spec (h v)).2
 have he:G.Colorable P.card:=by
   refine⟨SimpleGraph.Coloring.mk (λ v=>P.equivFin (c v)) ?_⟩
   intro v w hv he
   have h':c v=c w:=P.equivFin.injective he
   have hm:=hc v
   rw[h'] at hm
   exact hp _ (c w).property v hm w (hc w) hv
 exact ENat.toNat_le_of_le_natCast he.chromaticNumber_le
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
def extra (H P Q:Fam n):=inside Q\(inside P∪inside H)
lemma localFlip (b:Mm)(H P Q:U2 n)(w:T9 n->Ml)
   (pos:∀ G,0<=w G) (inc:Monotone w) :
   let s:=(V5 b H).filter λ G=>V3 G P
   (∑ G∈s with V3 G Q,w G)*V6 (extra H P Q).card<=∑ G∈s,w G:=by
 intro s
 apply flipBound _ _ _ _ _ (λ G _=>pos G) inc
 intro G hG
 obtain⟨h₁,hq⟩:=O6 hG
 obtain⟨h₂,hp⟩:=O6 h₁
 refine⟨aO.trans ((proper_iff _ _).mp hq),?_⟩
 intro A ha
 have fh:U3 b G=H:=(O6 h₂).2
 have ph:V3 G H:=by
   rw[<-fh]
   exact λ U hu=>(O6 hu).2.2
 have m:U8 P∪U8 H⊆off (addBack (G,A)):=by
   rw[off_addBack]
   exact λ u hu=>P1 ⟨mN ((proper_iff _ _).mp hp)
     ((proper_iff _ _).mp ph) hu,λ h=>(P0 (ha h)).2 hu⟩
 exact O7 ⟨onFiber h₂ (off_le (by rw[off_addBack];exact aO))
   ((proper_iff _ _).mpr (gP.trans m)),
   (proper_iff _ _).mpr (fK.trans m)⟩
structure Trial (n:ℕ) where
 C:Finset (Item n)
 source:Item n->Graph n->ℝ
 raw:Item n->ℝ
 norm:ℝ
 near:Item n->Item n->Prop
 farCost:Item n->Item n->ℝ
 loss:ℝ
 cap:ℝ
def Trial.tilt (T:Trial n) (i:Item n) (G:Graph n):=min (T.source i G) T.loss
def Trial.term (T:Trial n) (i:Item n) (G:Graph n):=
 if proper G i.2 then T.tilt i G else 0
def Trial.Z (T:Trial n) (G:Graph n):=∑ i∈T.C,T.term i G
def Trial.Valid (T:Trial n) (s:Finset (Graph n)) (k:ℕ):Prop:=
 ∀ G∈s,k < chi G->T.Z G=0
def Trial.ScaleOK (T:Trial n):Prop:=
 0 < T.norm∧0<=T.loss∧0<=T.cap∧T.loss*T.cap<=ε*T.norm ∧
 (1-ε)*T.norm<=∑ i∈T.C,T.raw i
def Trial.TiltOK (T:Trial n):Prop:=
 ∀ i∈T.C,Monotone (T.tilt i)∧∀ G,0<=T.tilt i G∧T.tilt i G<=T.loss
def Trial.First (T:Trial n) (s:Finset (Graph n)):Prop:=
 ∀ i∈T.C,(1-ε)*T.raw i<=av s (T.term i)
def Trial.Far (T:Trial n) (s:Finset (Graph n)):Prop:=
 ∀ i∈T.C,∀ j∈T.C,¬ T.near i j ->
   av s (fun G=>T.term i G*T.term j G) <=
     (1+ε)*(T.raw i*T.raw j*T.farCost i j)
def Trial.FarSum (T:Trial n):Prop:=
 (∑ i∈T.C,∑ j∈T.C with ¬ T.near i j,T.raw i*T.raw j*T.farCost i j)
   <= (1+ε)*T.norm^2
def Trial.CloseSum (T:Trial n) (H:Fam n):Prop:=
 ∀ i∈T.C,(∑ j∈T.C with T.near i j,1/pwr (extra H i.2 j.2).card)<=T.cap
lemma term_pos (T:Trial n)(a:T.TiltOK){i:Item n}(hi:i∈T.C)(G:T9 n) :
   0<=T.term i G:=by
 unfold Trial.term
 split
 · exact((a i hi).2 G).1
 exact le_rfl
lemma pairBound (b:Mm)(H:U2 n)(T:Trial n)(a:T.TiltOK)
   {i j:Item n} (hi:i∈T.C) (hj:j∈T.C) :
   let s:=V5 b H
   av s (λ G=>T.term i G*T.term j G) <=
     av s (T.term i)*T.loss*(1/V6 (extra H i.2 j.2).card):=by
 intro s
 have l:=localFlip b H i.2 j.2 (T.tilt i) (λ G=>((a i hi).2 G).1) (a i hi).1
 let u:=(s.filter (λ G=>V3 G i.2)).filter λ G=>V3 G j.2
 let r:=V6 (extra H i.2 j.2).card
 have m:∑ G∈s,T.term i G*T.term j G<=(∑ G∈u,T.tilt i G)*T.loss:=by
   simp only[u,bv,sum_mul]
   apply aE
   intro G _
   by_cases h:V3 G i.2
   · by_cases h':V3 G j.2
     · simpa only[Trial.term,aZ h,aZ h'] using
         mulL ((a j hj).2 G).2 ((a i hi).2 G).1
     simp[Trial.term,h,h']
   simp[Trial.term,h]
 have ep:0 < r:=by unfold r V6;positivity
 have g:(∑ G∈u,T.tilt i G)*r<=∑ G∈s,T.term i G:=by
   unfold Trial.term
   rw[<-bv]
   exact l
 have hl:=(a j hj).2 (⊥:T9 n)
 have z:=mulR ((dC ep).mpr g) (hl.1.trans hl.2)
 exact(div_le_div_of_nonneg_right (m.trans z) (V2 s.card)).trans
   (gN (by unfold av;dsimp[r];ring))
theorem L26 (T:Trial n)(s:Mn (T9 n))(hs:T.ScaleOK)(hf:T.First s) :
   (1-ε)^2*T.norm<=av s T.Z:=by
 have he:0<=1-ε:=by norm_num[ε]
 have h:=aE hf
 unfold av at h ⊢
 rw[<-Finset.mul_sum,<-lS,fE] at h
 rw[sq,aT]
 exact(mulL hs.2.2.2.2 he).trans h
theorem L27 (T:Trial n)(s:Mn (T9 n))
   (ha:T.Far s) (hp:T.FarSum) :
   (∑ i∈T.C,∑ j∈T.C with ¬ T.near i j,
     av s (λ G=>T.term i G*T.term j G))<=(1+ε)^2*T.norm^2:=by
 have he:0<=1+ε:=by norm_num[ε]
 rw[sq,aT]
 refine aM ?_ (mulL hp he)
 rw[Finset.mul_sum]
 apply aE
 intro i hi
 rw[Finset.mul_sum]
 apply aE
 intro j hj
 exact ha i hi j (O6 hj).1 (O6 hj).2
lemma nearSum (b:Mm)(H:U2 n)(T:Trial n)(hs:T.ScaleOK)
   (ha:T.TiltOK) (hp:T.CloseSum H) :
   let s:=V5 b H
   (∑ i∈T.C,∑ j∈T.C with T.near i j,av s (λ G=>T.term i G*T.term j G)) <=
     ε*T.norm*av s T.Z:=by
 intro s
 have hpos (i) (hi:i∈T.C):0<=av s (T.term i):=
   div_nonneg (sum_nonneg λ G _=>term_pos T ha hi G) (V2 _)
 calc
   _<=∑ i∈T.C,av s (T.term i)*T.loss*T.cap:=by
     apply aE
     intro i hi
     refine aM ?_ (mulL (hp i hi) (ak (hpos i hi) hs.2.1))
     rw[mul_sum]
     exact aE λ j hj=>pairBound b H T ha hi (O6 hj).1
   _=T.loss*T.cap*∑ i∈T.C,av s (T.term i):=by
     rw[<-sum_mul,<-sum_mul,aT,cY]
   _<=ε*T.norm*∑ i∈T.C,av s (T.term i):=
     mulR hs.2.2.2.1 (sum_nonneg hpos)
   _=_:=by unfold av Trial.Z;rw[<-lS,fE]
lemma moment (b:Mm)(H:U2 n)(T:Trial n)(hs:T.ScaleOK)
   (ha:T.Far (V5 b H)) (hp:T.FarSum) (hb:T.TiltOK) (hq:T.CloseSum H) :
   let s:=V5 b H
   av s (λ G=>(T.Z G)^2)<=(1+ε)^2*T.norm^2+ε*T.norm*av s T.Z:=by
 intro s
 have h:=add_le_add (nearSum b H T hs hb hq) (L27 T (V5 b H) ha hp)
 rw[<-aH] at h
 simp only[Finset.sum_filter_add_sum_filter_not] at h
 rw[add_comm]
 refine aM (gN ?_) h
 simp only[av,Trial.Z,sq,Finset.sum_mul,Finset.mul_sum,<-lS]
 rw[fE (s:=s)]
 congr 1
 apply aX rfl
 intro i hi
 rw[fE]
 simp only[cY,s]
lemma trialMiss (b:Mm)(H:U2 n)(T:Trial n)(hne:(V5 b H).Nonempty)
   (P:T9 n->Prop) (hv:∀ G∈V5 b H,P G->T.Z G=0)
   (hs:T.ScaleOK) (hf:T.First (V5 b H)) (ha:T.Far (V5 b H)) (hp:T.FarSum)
   (hb:T.TiltOK) (hq:T.CloseSum H):mass (V5 b H) P<=8*ε:=
 missBound hne P T.Z hv hs.1 (by norm_num[ε]) (by norm_num[ε])
   (L26 T _ hs hf) (moment b H T hs ha hp hb hq)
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
lemma clipOK (A B:U2 n)(h q l z u:Ml) :
   Monotone (clip A B h q l z u)∧∀ G,0<=clip A B h q l z u G ∧
     clip A B h q l z u G<=Real.exp u:=by
 have hz:0<=max z 0:=le_max_right _ _
 constructor
 · intro G D le
   have a (F:U2 n):num F (V4 D)<=num F (V4 G):=by
     apply P3
     apply aC
     intro V hv
     obtain⟨hv',hh⟩:=O6 hv
     exact O7 ⟨hv',λ x hx y hy e=>hh x hx y hy (le e)⟩
   exact min_le_min (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
     (add_le_add (sub_le_sub
       (mul_le_mul_of_nonpos_left (a A) (min_le_right h 0))
       (mulL (a B) (le_max_right q 0))) le_rfl)) hz) le_rfl
 intro G
 exact⟨le_min (div_nonneg (iB _).le hz) (iB _).le,min_le_right _ _⟩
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
lemma availProper {b:Mm}{H:U2 n}{G:T9 n}(hb:2<=b)
   (hg:G∈V5 b H):V3 G (available b H):=by
 have h:V3 G H:=by
   have e:U3 b G=H:=(O6 hg).2
   rw[<-e]
   exact λ U hU=>(O6 hU).2.2
 intro U hu
 rcases S1 hu with t|t
 · exact h U t
 obtain⟨c,d'⟩:=(O6 t).2
 intro v hv w hw e
 have i:=iH hv (S6 hw)
 obtain⟨V,a,j,l⟩:=exists_subsuperset_card_eq i ((kZ e.ne).le.trans hb) (by omega)
 exact h V (d' (O9 ⟨j,l⟩)) v (a (by simp)) w (a (by simp)) e
lemma validOf {b k K c:Mm}{H:U2 n}{D:Mn (U2 n)}{r:Profile}
   {ok:U2 n->Prop} {T:Trial n}
   (ht:T.C=tokens D K c r ok) (hb:2<=b)
   (hd:∀ P∈D,P⊆available b H∧P.card+K<=k) :
   T.Valid (V5 b H) k:=by
 intro G hg hc
 apply sum_eq_zero
 intro i hi
 rw[ht] at hi
 obtain⟨hp,hq,_⟩:=(O6 hi).2
 obtain⟨a,j⟩:=hd i.1 hp
 simp only[shapes,bins,ac,hR,jF] at hq
 obtain⟨_,t,u,_⟩:=hq.1
 apply bA
 intro v
 have properAll:V3 G (i.1∪i.2):=by
   intro U h
   rcases S1 h with h|h
   · exact availProper hb hg U (a h)
   exact v U h
 apply hc.not_ge
 refine(colorBy properAll ?_).trans ((card_union_le _ _).trans (by rwa[u]))
 intro w
 by_cases p:w∈U9 i.1
 · obtain⟨U,hU,m⟩:=Q8 p
   exact⟨U,S2 (Or.inl hU),m⟩
 have y:w∈U9 i.2:=by rw[t];exact P1 ⟨hR _,p⟩
 obtain⟨U,hU,m⟩:=Q8 y
 exact⟨U,S2 (Or.inr hU),m⟩
lemma routeOK {b k:Mm}{x:Ml}{H:U2 n}{T:Trial n}(ht:route n b x k H T) :
   T.Valid (V5 b H) k∧T.TiltOK:=by
 rcases ht with ⟨hb,_,_,⟨_,j,r,h,rfl⟩|⟨_,M,K,r,_,rfl⟩⟩
 · refine⟨validOf (D:=matchings H j) (K:=k-j) (c:=b-1) (r:=r)
     (ok:=admissS H) rfl hb ?_,λ _ _=>clipOK _ _ _ _ _ _ _⟩
   intro P hp
   obtain⟨p,u,_⟩:=O6 hp
   exact⟨(R8 p).trans fK,by rw[u,kN h.1]⟩
 refine⟨validOf (D:=retained b k (x-1) H M K) (K:=K) (c:=b-1) (r:=r)
   (ok:=admB b H) rfl hb ?_,λ _ _=>clipOK _ _ _ _ _ _ _⟩
 intro P hp
 obtain⟨p,_,q⟩:=O6 hp
 exact⟨R8 (O6 (O6 p).1).1,q.le⟩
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
lemma truncateMean (w u t:Ml)(hw:0<=w)(hu:0 < u)(ht:0<=t) :
   w-w*(w/u)^t<=min w u:=by
 have h:=Real.rpow_nonneg (div_nonneg hw hu.le) t
 refine le_min (eD _ (ak hw h)) ?_
 rcases jC w u with l|l
 · exact(eD _ (ak hw h)).trans l
 have:=mulL (Real.one_le_rpow ((one_le_div hu).mpr l) ht) hw
 linarith
lemma useForcing {b:Mm}{H:U2 n}{T:Trial n}
   (hs:(V5 b H).Nonempty) (ht:T.TiltOK) (hu:0 < T.loss)
   (h₁:Single b H T) (h₂:Pair b H T) :
   T.First (V5 b H)∧T.Far (V5 b H):=by
 have hf:0 < frequency b H:=by
   unfold frequency
   exact kL (P7 (P9 hs)) (by positivity)
 have p (i) (hi:i∈T.C) (G):0<=T.source i G:=
   (((ht i hi).2 G).1.trans (gC _ _))
 constructor
 · intro i hi
   obtain⟨a,t,h,b'⟩:=h₁ i hi
   rw[planting _ _ _ _ hs] at a b'
   apply cancelR _ hf
   have m:av (V5 b H) (gated i.2 (T.source i)) -
       av (V5 b H) (gated i.2 (λ G=>T.source i G*(T.source i G/T.loss)^t)) <=
       av (V5 b H) (T.term i):=by
     unfold av
     rw[<-sub_div,<-bC]
     refine div_le_div_of_nonneg_right (aE ?_) (by positivity)
     intro G _
     by_cases e:V3 G i.2
     · simpa only[gated,Trial.term,Trial.tilt,aZ e] using
         truncateMean _ _ _ (p i hi G) hu h
     simp[gated,Trial.term,e]
   linarith only[a,b',mulR m hf.le]
 intro i hi j hj h
 have d':=h₂ i hi j hj h
 rw[planting _ _ _ _ hs] at d'
 apply cancelR _ hf
 refine aM (mulR ?_ hf.le) d'
 refine div_le_div_of_nonneg_right (aE ?_) (by positivity)
 intro G _
 by_cases e:V3 G i.2
 · by_cases f:V3 G j.2
   · simp only[gated,Trial.term,proper_union,e,f,jF,if_true]
     exact bk (gC _ _) (gC _ _) (((ht j hj).2 G).1) (p i hi G)
   simp[gated,Trial.term,proper_union,f]
 simp[gated,Trial.term,proper_union,e]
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
lemma reserve {D N:Mm}(h:U4 n b x)
   (hc:c=b-1) (p:ProfileOK n M K c r) (hd:0 < D)
   (le:M<=n) (hl:85*n<=100*N)
   (s t:Ml) (ht:U5 n^200<=t)
   (high:1000*t-4*log n<=log D+S M K c-s)
   (corr:(r c:Ml)^2/(2*nu M c)-s<=t) :
   let f:=edgesIn c r
   let a:=exp (-f*log 2-f^2/(2*d N)-(r c:Ml)^2/(2*nu M c)-r c*n/V6 c)
   let z:=D*multiplicity M c r*a
   0 < z∧exp (2*t)*exp (U6 n (1/10))<=ε*z:=by
 intro f a z
 obtain⟨nn,hb,_,_,_,b₂,_⟩:=nuSize h
 rw[<-hc] at b₂
 have n':(M:Ml)<=n:=P3 le
 have y:85*(n:Ml)<=100*N:=by exact_mod_cast hl
 have cn:1<=c:=by omega
 have cb:(c:Ml)<=U5 n:=(P3 (by omega:c<=b)).trans h.small.2.1
 obtain⟨g₁,_,f₀,f₁⟩:=roundBounds p.1 cn
 have tp:=h.small.2.2.2
 have t₁:1<=U5 n:=by linarith
 have sub (j:Mm) (hj:j<=200):U5 n^j<=t:=(powR t₁ hj).trans ht
 have low:U5 n<=t:=by simpa using sub 1 (by decide)
 have e:f^2/(2*d N)<=4*U5 n^2:=by
   have a₀:(n:Ml)^2<=4*(2*d N):=by
     rw[d,cG]
     nlinarith only[y,nn,ak (show 0<=100*(N:Ml)-85*n by linarith)
       (show 0<=100*(N:Ml)+85*n by positivity)]
   have a₁:0 < 2*d N:=by nlinarith only[nn,a₀]
   have a₂:f<=n*U5 n:=
     f₁.trans (bk n' cb (V2 _) (V2 _))
   apply(bW a₁).mpr
   linarith only[mulR a₀ (bH (U5 n)),powL f₀ a₂ 2]
 have j:(r c:Ml)*n/V6 c<=2*U5 n^2:=by
   apply(bW (by unfold V6;positivity:0 < V6 c)).mpr
   linarith only[b₂,mulR (g₁.trans n') (V2 n)]
 have lg:U6 n (1/10)<=t:=by
   have m:=sub 100 (by decide)
   rw[tiny_pow] at m
   norm_num at m
   exact m
 have lp:=(largeScale h.big).1
 have a₈:=(powL (show 0<=L n by linarith) h.small.1 8).trans (sub 8 (by decide))
 have dp:0 < (D:Ml):=P7 hd
 have bp:=mult_pos M c r
 have ap:0 < a:=iB _
 have zp:0 < z:=mul_pos (mul_pos dp bp) ap
 refine⟨zp,?_⟩
 have w:log z=log D+log (multiplicity M c r) +
     (-f*log 2-f^2/(2*d N)-(r c:Ml)^2/(2*nu M c)-r c*n/V6 c):=by
   rw[show z=D*multiplicity M c r*a from rfl,fj (by positivity) ap.ne',
     fj dp.ne' bp.ne',show log a=_ from nj _]
 apply(fD (by positivity) (mul_pos (by norm_num[ε]) zp)).mp
 rw[fj (by positivity) (by positivity),nj,nj,fj (by norm_num[ε]) zp.ne',
   ε,ko one_ne_zero (by norm_num),log_one]
 have o:-(L n)^8<=log (multiplicity M c r)-f*log 2-S M K c:=(abs_le.mp p.2).1
 linarith only[o,w,a₈,e,j,sub 2 (by decide),corr,high,low,tp,h.small.2.2.1,lg,
   log_le_self (by norm_num:(0:Ml)<=100)]
end
section
open Real
variable {b k M K j:ℕ} {x:ℝ} {r:Profile} {H:Fam n}
def Strong (T:Trial n):=0 < T.norm∧T.loss*T.cap<=ε*T.norm
lemma sparseMass (h:U4 n b x)(hx:x<=996/1000)(d':Thin b k H j r) :
   Strong (sparseTrial b k H j r):=by
 obtain⟨_,hj,ht,high,_,_,prf⟩:=d'
 obtain⟨nn,hb,_,_,z,_,q⟩:=nuSize h
 let m:=n-b*j
 let c:=b-1
 have a:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 hj).1)
 have m':m<=n:=cJ _ _
 have sub:(n:Ml)-m<=2*U5 n*nu n b:=by
   have e:n<=m+b*j:=by unfold m;omega
   have e':(n:Ml)<=m+(b:Ml)*j:=by exact_mod_cast e
   have g:=(P3 a).trans ht.1.1
   linarith only[e',bk h.small.2.1 g (V2 _) (by linarith[h.small.2.2.2])]
 obtain⟨v,w,u,i⟩:=sparseNu h hx sub
 have cn:1<=b-1:=by omega
 obtain⟨rl,rd,_⟩:=roundBounds prf.1 cn
 have tp:=h.small.2.2.2
 have t:1<=U5 n:=by linarith
 have p:0 < (n:Ml):=by linarith
 have s:=thinCorrection p z v w u i q tp (V2 _)
   (rl.trans (P3 m')) (rd.trans (powL
     (by linarith only[(largeScale h.big).1]) h.small.1 4))
 have i₁:8*U5 n^6<=U5 n^249:=by
   refine aM ?_ (powR t (by decide:7<=249))
   rw[pow_succ' (U5 n) 6]
   exact mulR (by linarith) (by positivity)
 have i₂:1000*U5 n^249<=thinT n:=by
   have e:thinT n=U5 n^250:=by rw[tiny_pow];unfold thinT;norm_num
   rw[e,pow_succ' (U5 n) 249]
   exact mulR tp (by positivity)
 have dp:=P9 (O6 hj).2
 have o:=reserve h rfl prf dp m' (by omega:85*n<=100*n)
   ((topCount m (k-j) c)^2/(2*nu n c)) (U5 n^249)
   (powR t (by decide)) (by
     unfold value Dscore at high
     dsimp[m,c]
     linarith only[i₂,high,h.big]) (s.trans i₁)
 have e:U5 n^249=U6 n (249/1000):=by rw[tiny_pow];norm_num
 rw[e] at o
 exact o
lemma denseMass (h:U4 n b x)(hx:996/1000 < x)
   (d':Thick b k (x-1) H M K r) :
   Strong (denseTrial b k (x-1) H M K r):=by
 obtain⟨_,_,hd,pm,high,prf⟩:=d'
 obtain⟨P,hp⟩:=hd
 obtain⟨p,j,_⟩:=O6 hp
 have hm:(n:Ml)-M<=frac (x-1)*n:=by
   have a:=(O6 (O6 p).1).2.2
   rw[V0,dV (bT _),bB] at j
   have l:(U9 P).card<=n:=by simpa using gA (U9 P)
   rw[<-j,gX l]
   linarith only[a]
 have w:=denseNu h hx hm
 have nn:=(nuSize h).1
 have hb:=(nuSize h).2.1
 have tp:=h.small.2.2.2
 have t:1<=U5 n:=by linarith
 have v:0 < nu M (b-1):=pos_of_mul_pos_right ((by nlinarith only[nn] :
   (0:Ml)<(n:Ml)^2).trans_le w) (by positivity)
 have a:1000*U5 n^200<=bigT n:=by
   have e:bigT n=U5 n^210:=by rw[tiny_pow];unfold bigT;norm_num
   rw[e]
   refine aM ?_ (powR t (by decide:201<=210))
   rw[pow_succ' (U5 n) 200]
   exact mulR tp (by positivity)
 have z:=(roundBounds prf.1 (by omega)).1.trans (P3 pm.2.1)
 have i:(r (b-1):Ml)^2/(2*nu M (b-1))-0<=U5 n^200:=by
   rw[sub_zero]
   apply(bW (by positivity)).mpr
   linarith only[w,powL (V2 _) z 2,bH (n:Ml)]
 have o:=reserve h rfl prf (P9 ⟨P,hp⟩) pm.2.1 pm.1 0 (U5 n^200)
   le_rfl (by linarith only[high,a]) i
 have e:U5 n^200=U6 n (1/5):=by rw[tiny_pow];norm_num
 rw[e] at o
 exact o
lemma routeMass {T:Trial n}(h:U4 n b x)(ht:route n b x k H T) :
   Strong T:=by
 rcases ht.2.2.2 with ⟨a,j,r,p,rfl⟩|⟨a,M,K,r,p,rfl⟩
 · exact sparseMass h a p
 exact denseMass h a p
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
lemma smallBlocks (h:U4 n A x)(hx:x<=996/1000)
   (u:Thin A k H j r) :
   let z:=U6 n (1/10000)
   10^25<=n∧1000<=z∧(A:Ml)<=z∧1<=ε*z∧85*n<=100*(n-A*j) ∧
   2200*z^2<=z^10:=by
 intro z
 obtain⟨hl,hu,hll,hs,e⟩:=largeScale h.big
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have uz:3*L n<=z:=by
   apply(fD (by linarith) (jX np _)).mp
   rw[fj (by norm_num) (by linarith),eX np]
   linarith only[hll,hu,h.big,log_le_self (by norm_num:(0:Ml)<=3)]
 have zp:1000<=z:=by linarith
 have zn:z^2<=n:=by
   unfold z U6
   rw[<-rpow_mul_natCast np.le]
   simpa using expInc (by linarith:(1:Ml)<=n)
     (by norm_num:(1/10000:Ml)*(↑(2:Mm):Ml)<=1)
 have a:(10:Ml)^25<=n:=by nlinarith only[zn,show 3*10^16<=z by linarith]
 have b:2200*z^2<=z^10:=by
   refine aM ?_ (powR (show 1<=z by linarith) (by decide:4<=10))
   nlinarith only[mulR (show 2200<=z^2 by nlinarith only[zp]) (bH z)]
 refine⟨by exact_mod_cast a,zp,by linarith[h.bL.2],by unfold ε;linarith,?_,b⟩
 have g:=thinBudget h hx
 have jh:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 u.2.1).1)
 have jl:(j:Ml)<=2*nu n A:=(P3 jh).trans u.2.2.1.1.1
 have z':=h.small.2.2.2
 have m:=bk h.small.2.1 jl (V2 _) (by linarith)
 have l:10*((A:Ml)*j)<=n:=by
   linarith only[m,g,mulR
     (show 20*U5 n<=6*U5 n^2 by nlinarith only[z']) (show 0<=nu n A by unfold nu;positivity)]
 have:10*(A*j)<=n:=by exact_mod_cast l
 omega
set_option maxHeartbeats 1400000 in
lemma sparseRetention (h:U4 n A x)(hx:x<=996/1000)(hk:Base n k)(u:Thin A k H j r)
  (hm:#R=n-A*j):
  let C:=shapes R (k-j) (A-1) r
  let m:=multiplicity (n-A*j) (A-1) r
  (1-ε)*m<=(#(C.filter (admissS H)):Ml)∧(#(C.filter (admissS H)):Ml)<=m:=by
 let C:=shapes R (k-j) (A-1) r
 obtain⟨an,w,d,e,b,c⟩:=smallBlocks h hx u
 rw[<-hm] at b
 have o:1<=(n:Ml):=by exact_mod_cast (by omega:1<=n)
 have i:0<(n:Ml):=by linarith
 have htyp:=u.2.2.1
 have prf:=u.2.2.2.2.2.2
 let p:=λ y=>U6 n (y-999/1000)
 let δ:=p x^1101+#H*p 0^2
 let F:=λ U:U0 n=>(if 1101<=(U∩U9 H).card then (1:Ml) else 0)+
   ∑V∈H,if 2<=(U∩U9 (component H V)).card then (1:Ml) else 0
 have hh:=htyp.1.1.trans_eq (congrArg (2*·) h.mean)
 have he:(n:Ml)*δ<=ε:=by
  let Z:=U6 n (1/10000)
  have v:3<=Z:=by linarith
  have w:Z⁻¹<=1/3:=by rw[<-eZ];gcongr
  have l(t:Mm)(a b:Ml)(h:(a-999/1000)*t+b+1+2/10000<=0):
    (n:Ml)*(U6 n b*p a^t)*Z<=1/3:=by
   apply aM _ w
   unfold p Z U6
   rw[<-rpow_mul_natCast i.le,<-hN i,cY (n:Ml),<-rpow_add_one i.ne',<-hN i,<-rpow_neg i.le]
   apply expInc o
   linarith
  have g:=l 1101 x 0 (by push_cast;linarith[hx])
  rw[U6,rpow_zero,one_mul] at g
  have j:=l 2 0 x (by push_cast;linarith[hx])
  have iz:0<Z:=by linarith
  apply cancelR _ iz
  unfold δ
  linear_combination e+g+2*j+(n:Ml)*p 0^2*Z*hh
 have hf(t)(ht:t∈Icc 1 (A-1)):
   (∑U∈R.powersetCard t,F U)<=(#(R.powersetCard t):Ml)*δ:=by
  have v {s:Mm} (hs:s<=1101){P:U2 n} (hp:P⊆H) {y}
    (hy:(#P:Ml)<=1100*U6 n y):
    (∑U∈R.powersetCard t,if s<=(U∩U9 P).card then (1:Ml) else 0)<=
     (#(R.powersetCard t):Ml)*p y^s:=by
   apply L40_s3 _ (by omega) (by unfold p U6;positivity)
   have j:(t:Ml)<=U6 n (1/10000):=
    (aB.2 ((mem_Icc.1 ht).2.trans (cJ _ _))).trans d
   have m:(n:Ml)<=2*((#R+1-s:Mm):Ml):=by exact_mod_cast (show n<=2*(#R+1-s) by omega)
   have g:(U6 n (1/10000))^10*U6 n y=p y*n:=by
    unfold p U6
    rw[<-rpow_mul_natCast i.le,<-hN i,<-rpow_add_one i.ne']
    congr 1;push_cast;ring
   have y':0<=U6 n y:=by unfold U6;positivity
   have p':0<=p y:=by unfold p U6;positivity
   have z':0<=U6 n (1/10000):=by linarith
   have f:=(L40_s6 htyp.1 hp).trans (bk hy d (by positivity) (by positivity))
   have a:=bk f j (by positivity) (by positivity)
   linear_combination a+(U6 n y*c+p y*m+g)/2
  unfold F δ
  rw[aH,fE,eV,dZ _ (#H:Ml)]
  refine add_le_add (v (y:=x) le_rfl (Subset.refl _) (hh.trans (by linarith[show(0:Ml)<=#H by positivity]))) ?_
  rw[<-aD,<-sum_const]
  exact aE λ V hv=>v (y:=0) (s:=2) (by decide) (aJ _ _) (by
   rw[U6,rpow_zero,mul_one];exact_mod_cast (htyp.1.2.1 V hv).2)
 obtain⟨hc,ho⟩:=L40_s2 prf.1.1 (prf.1.2.1.trans hm.symm)
 rw[hm] at hc
 have g:=sum_nonpos λ t ht=>ho t ht (λ U=>F U-δ)
  (by rw[bC,sum_const,aD];exact sub_nonpos.mpr (hf t ht))
 rw[fE] at g
 have q(U):0<=F U:=by unfold F;positivity
 have hK:((k-j:Mm):Ml)*δ<=ε:=by
  refine aM ?_ he
  have dd:0<=δ:=by unfold δ p U6;positivity
  have:=hk.2.1
  gcongr;omega
 have hP(P)(hp:P∈C):
   1-ε-(if admissS H P then (1:Ml) else 0)<=
   ∑t∈Icc 1 (A-1),∑U∈P with #U=t,(F U-δ):=by
  simp only[C,shapes,bins,ac] at hp
  obtain⟨_,_,hp',hU⟩:=hp.1.2
  rw[hH (λ U hU'=>mem_Icc.2 (hU U hU')),bC,
   sum_const,aD,hp']
  split
  ·linarith[sum_nonneg (s:=P) λ U _=>q U]
  next hv=>
   unfold admissS at hv
   push Not at hv
   obtain⟨U,hu,hv⟩:=hv
   have a:1<=F U:=by
    unfold F
    split
    ·exact bJ (by positivity)
    next hx=>
     obtain⟨V,hV,hv⟩:=hv (by omega)
     rw[zero_add]
     refine aM ?_ (gD (λ V _=>by positivity) hV)
     rw[aZ (by omega)]
   linarith[gD (s:=P) (λ U _=>q U) hu]
 have e':=(aE hP).trans g
 rw[bC,sum_const,aD,jM] at e'
 dsimp only
 rw[<-hc]
 exact⟨by linarith only[e'],aB.2 (card_filter_le ..)⟩
end
section
variable {b k M K j:ℕ} {x:ℝ} {r:Profile} {H:Fam n}
lemma tokenSum {D:Mn (U2 n)}{c:Mm}{ok:U2 n->Prop}
   (u:Item n->Ml) (m a:Ml)
   (h:∀ P∈D,(1-ε)*m*a<=∑ Q∈shapes (V0 P) K c r with ok Q,u (P,Q)) :
   (1-ε)*(D.card*m*a)<=∑ i∈tokens D K c r ok,u i:=by
 let C:=tokens D K c r ok
 have hm:lX Prod.fst (C:Set (Item n)) ↑D:=λ _ hi=>(O6 hi).2.1
 rw[<-hH hm]
 have eq:(1-ε)*(D.card*m*a)=∑ _P∈D,(1-ε)*m*a:=by
   rw[sum_const,aD];ring
 rw[eq]
 apply aE
 intro P hp
 have y:C.filter (λ i=>i.1=P) =
     {P}×ˢ((shapes (V0 P) K c r).filter ok):=by
   ext ⟨p,q⟩
   simp[C,tokens]
   grind
 rw[y,sum_product,sum_singleton]
 exact h P hp
lemma thinKeep (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (p:Thin b k H j r) :
   let T:=sparseTrial b k H j r
   (1-ε)*T.norm<=∑ i∈T.C,T.raw i:=by
 intro T
 unfold T sparseTrial
 dsimp only
 apply tokenSum
 intro P hp
 obtain⟨hs,hj,hd⟩:=O6 hp
 have l:(V0 P).card=n-b*j:=by
   rw[V0,dV (bT _),bB,U9,
     iC (show(P:Set (U0 n)).PairwiseDisjoint id from hd)]
   have e:=aX (s₁:=P) (f:=λ U=>(id U).card) (g:=λ _=>b) rfl
     λ U hu=>(p.2.2.1.1.2.1 _ (R8 hs hu)).1
   rw[e]
   simp[hj,cY]
 rw[sum_const,aD]
 exact mulR (sparseRetention h hx hk p l).1 (iB _).le
def Keeps (b:ℕ) (H:Fam n) (K:ℕ) (r:Profile) (R:Block n):=
 let s:=shapes R K (b-1) r
 let w:=partWeight b H
 0 < ∑ Q∈s,w Q∧(1-ε)*(∑ Q∈s,w Q)<=∑ Q∈s with admB b H Q,w Q
def Admissibility:=Reg fun n b x=>996/1000 < x->∀ k (H:Fam n) M K r,
 Base n k->(fibers b H).Nonempty->Thick b k (x-1) H M K r ->
 ∀ P∈retained b k (x-1) H M K,Keeps b H K r (leftV P)
lemma denseKeep (p:Thick b k x H M K r)
   (a:∀ P∈retained b k x H M K,Keeps b H K r (V0 P)) :
   let T:=denseTrial b k x H M K r
   (1-ε)*T.norm<=∑ i∈T.C,T.raw i:=by
 intro T
 unfold T denseTrial
 dsimp only
 apply tokenSum
 intro P hp
 let R:=V0 P
 let s:=shapes R K (b-1) r
 let w:=partWeight b H
 have e:R.card=M:=(O6 hp).2.1
 have u:=p.2.2.2.2.2.1
 have c:(s.card:Ml)=multiplicity M (b-1) r:=by
   rw[<-e]
   exact(L40_s2 u.1 (u.2.1.trans e.symm)).1
 obtain⟨z,v⟩:=a P hp
 have pc:0 < (s.card:Ml):=c.symm ▸ mult_pos _ _ _
 have pn:0 < normalizer b H K r R:=kL z pc
 have mn:multiplicity M (b-1) r*normalizer b H K r R=∑ Q∈s,w Q:=by
   rw[<-c]
   exact gZ _ pc.ne'
 dsimp only
 rw[<-lS,<-mul_sum]
 apply(dC pn).mpr
 rw[mul_right_comm,aT (1-ε),mn,cY]
 exact mulL v (iB _).le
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
lemma probSum (hc:1<=c)(hz:0 < z):(∑ i∈Icc 1 c,distSize c z i)=1:=by
 unfold distSize
 rw[<-lS]
 exact div_self (Hpos hc hz).ne'
lemma probMax (hz:0 < z)(hi:i∈Icc 1 c):distSize c z i<=1:=by
 have hc:=(mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
 exact(gD (λ a _=>(probPos hc hz a).le) hi).trans_eq (probSum hc hz)
lemma logDist (hc:1<=c)(hz:0 < z)(i:Mm) :
   log (distSize c z i) =
     i*log z-d i*log 2-log (i.factorial:Ml)-log (Hpoly c z):=by
 unfold distSize
 rw[ko (wt_pos hz _).ne' (Hpos hc hz).ne',wt,ko (by positivity) (by positivity),
   fj (by positivity) (by positivity),hL,eX (by norm_num)]
 ring
lemma logStep (hc:1<=c)(hz:0 < z)(i:Mm) :
   log (distSize c z i)-log (distSize c z (i+1)) =
     log ((i:Ml)+1)+i*log 2-log z:=by
 rw[logDist hc hz,logDist hc hz,Nat.factorial_succ,ku,
   fj (by positivity) (by positivity),d,d,cG,cG,
   nB]
 ring
lemma heavy (hc:100<=(c:Ml))(hz:0 < z)
   (P:Mm->Prop) (f:Mm->Ml)
   (h:∀ i∈Icc 1 c,f i<=c∧(0 < f i->P i))
   (l:1<=∑ i∈Icc 1 c,f i*distSize c z i) :
   ∃ i∈Icc 1 c,P i∧-(2*log c)<=log (distSize c z i):=by
 have cp:0 < (c:Ml):=by linarith
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 obtain⟨i,hi,m⟩:=exists_max_image (Icc 1 c) (λ i=>f i*distSize c z i)
   ⟨c,mem_Icc.mpr ⟨co,le_rfl⟩⟩
 have a:=l.trans (aE m)
 rw[sum_const,aD,lq,kA] at a
 have p:=probPos co hz i
 have b:0 < f i:=pos_of_mul_pos_left
   (pos_of_mul_pos_right (zero_lt_one.trans_le a) cp.le) p.le
 refine⟨i,hi,(h i hi).2 b,?_⟩
 have g:=lA (a.trans (mulL
   (mulR (h i hi).1 p.le) cp.le))
 rw[fj cp.ne' (by positivity),fj cp.ne' p.ne'] at g
 linarith
lemma logc (hc:100<=(c:Ml)):1<=log c:=by
 rw[<-exp_le_exp,exp_log (by linarith:(0:Ml) < c)]
 linarith[exp_one_lt_d9]
lemma zLower (hc:100<=(c:Ml))(hz:0 < z)
   (ha:(c:Ml)-3<=meanSize c z) :
   c*log 2-6*log c<=log z ∧
   ∃ i∈Icc 1 c,(c:Ml)-4 < i∧-(2*log c)<=log (distSize c z i):=by
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 have a:=heavy hc hz (λ i=>(c:Ml)-4 < i) (λ i=>(i:Ml)-(c-4:Ml))
   (by
     intro i hi
     have j:=(P3 (mem_Icc.mp hi).2:(i:Ml)<=c)
     constructor <;> intros <;> linarith) (by
       simp only[nI,bC]
       rw[<-mul_sum,<-mul_sum,probSum co hz]
       unfold meanSize at ha
       linarith)
 refine⟨?_,a⟩
 obtain⟨i,hi,b,j⟩:=a
 have hn:=(mem_Icc.mp hi).1
 have e:=logStep co hz (i-1)
 rw[Nat.sub_add_cancel hn,gX hn,kj,sub_add_cancel] at e
 have g:=log_nonpos (probPos co hz (i-1)).le
   (probMax hz (mem_Icc.mpr ⟨by
     have h100:100<=c:=by exact_mod_cast hc
     have:c < i+4:=by exact_mod_cast (show(c:Ml) < i+4 by linarith)
     omega,by have:=(mem_Icc.mp hi).2;omega⟩))
 have u:=lA (show(1:Ml)<=i by exact_mod_cast hn)
 linarith only[e,g,j,u,logc hc,hI,
   mulR b.le (by linarith[gG]:0<=log 2)]
lemma zUpper (hc:100<=(c:Ml))(hz:0 < z)
   (ha:meanSize c z<=(c:Ml)-1):log z<=c*log 2+3*log c:=by
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 obtain⟨i,hi,b,j⟩:=heavy hc hz (λ i=>i < c) (λ i=>(c:Ml)-i)
   (by
     intro i _
     exact⟨eD _ (by positivity),λ h=>Nat.cast_lt.mp (sub_pos.mp h)⟩) (by
       simp only[nI,bC]
       rw[<-mul_sum,probSum co hz]
       unfold meanSize at ha
       linarith)
 have g:=log_nonpos (probPos co hz (i+1)).le
   (probMax hz (mem_Icc.mpr ⟨by omega,b⟩))
 have h:=gL (by positivity) (show(i:Ml)+1<=c by exact_mod_cast b)
 linarith only[g,h,j,logStep co hz i,
   mulR (P3 b.le:(i:Ml)<=c) (by linarith[gG]:0<=log 2)]
lemma saddleExists (hc:100<=(c:Ml))(l:(c:Ml)-3<=(M:Ml)/K)
   (u:(M:Ml)/K<=(c:Ml)-1):Saddle M K c (zeta M K c):=by
 apply Classical.epsilon_spec
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 let a:=exp (c*log 2-7*log c)
 let b:=exp (c*log 2+4*log c)
 have ia:meanSize c a<=(M:Ml)/K:=by
   by_contra! e
   have j:=(zLower hc (iB _) (l.trans e.le)).1
   rw[nj] at j
   linarith[logc hc]
 have ib:(M:Ml)/K<=meanSize c b:=by
   by_contra! e
   have j:=zUpper hc (iB _) (e.le.trans u)
   rw[nj] at j
   linarith[logc hc]
 have ab:a<=b:=exp_le_exp.mpr (by linarith[logc hc])
 have cont:ContinuousOn (meanSize c) (Set.Icc a b):=by
   have w (i:Mm):Continuous (λ z:Ml=>wt z i):=by unfold wt;fun_prop
   have p:Continuous (Hpoly c):=continuous_finsetSum _ λ i _=>w i
   exact continuousOn_finsetSum _ λ i _=>continuousOn_const.mul
     ((w i).continuousOn.div p.continuousOn λ x hx=>(Hpos co ((iB _).trans_le hx.1)).ne')
 obtain⟨z,hz,g⟩:=intermediate_value_Icc ab cont (show(M:Ml)/K∈_ from ⟨ia,ib⟩)
 exact⟨z,(iB _).trans_le hz.1,g⟩
lemma envelope (hc:100<=(c:Ml))(hz:0 < z)
   (lo:(c:Ml)-3<=meanSize c z) (hi:meanSize c z<=(c:Ml)-1) :
   let p:=λ i=>log (distSize c z i)
   (∀ i∈Icc 1 c,p i<=((c:Ml)-i)*7*log c-((c:Ml)-i)^2/4) ∧
   ∀ i∈Icc 1 c,(c:Ml)-3<=i->-(50*log c)<=p i:=by
 intro p
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 have l:=logc hc
 have h₂:1/2<=log 2:=by linarith[gG]
 have h₃:log 2<=1:=by linarith[hI]
 obtain⟨zl,j,hj,hj',pj⟩:=zLower hc hz lo
 have zu:=zUpper hc hz hi
 have e (t i:Mm) (h:i+t=c) (i₀:1<=i) :
     p i-p c<=t*7*log c-(t:Ml)^2/4 ∧
     (t<=3->-(6*(t:Ml)*log c)<=p i-p c):=by
   induction t generalizing i with
   | zero=>simp only[Nat.add_zero] at h;simp[h]
   | succ t ih=>
     obtain⟨a,b⟩:=ih (i+1) (by omega) (by omega)
     have m:(i:Ml)+1<=c:=by exact_mod_cast (show i+1<=c by omega)
     have f:(i:Ml)+↑t+1=c:=by exact_mod_cast (show i+t+1=c by omega)
     have k:=logStep co hz i
     change p i-p (i+1)=_ at k
     have o:=gL (by positivity) m
     rw[nB]
     constructor
     · linarith only[a,k,o,zl,mulL h₂
         (show 0<=(c:Ml)-i by linarith),f]
     intro t'
     have u:(c:Ml)-3<=i:=by
       have r:(t:Ml)+1<=3:=by exact_mod_cast t'
       linarith
     have w:=lA (show 1<=(i:Ml)+1 by simp)
     linarith only[b (by omega),w,k,zu,l,h₃,mulR u
       (show 0<=log 2 by linarith)]
 have pc:p c<=0:=log_nonpos (probPos co hz c).le (probMax hz (mem_Icc.mpr ⟨co,le_rfl⟩))
 have y:=(mem_Icc.mp hj).2
 have e':=(e (c-j) j (by omega) (mem_Icc.mp hj).1).1
 rw[gX y] at e'
 have low:-(30*log c)<=p c:=by
   change -(2*log c)<=p j at pj
   linarith only[e',pj,bH ((c:Ml)-j),mulR
     (show(c:Ml)-j<=4 by linarith) (show 0<=log c by linarith)]
 constructor
 · intro i hi
   obtain⟨a,b⟩:=mem_Icc.mp hi
   have v:=(e (c-i) i (by omega) a).1
   rw[gX b] at v
   linarith only[pc,v]
 intro i hi d'
 obtain⟨a,b⟩:=mem_Icc.mp hi
 have ti:c<=i+3:=by exact_mod_cast (show(c:Ml)<=i+3 by linarith)
 have v:=(e (c-i) i (by omega) a).2 (by omega)
 rw[gX b] at v
 linarith only[low,l,v,mulR d' (show 0<=log c by linarith)]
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
lemma stats (hn:10^16<=log n)(p:Params n M K c):Stats n M K c:=by
 obtain⟨a,b,k,d',e,f⟩:=p
 obtain⟨hl,hu,hll,hg,t⟩:=largeScale hn
 have lp:0 < L n:=by linarith
 have np:0 < (n:Ml):=by linarith
 have a':85*(n:Ml)<=100*M:=by exact_mod_cast a
 have b':(M:Ml)<=n:=by exact_mod_cast b
 have kp:0 < (K:Ml):=P7 k
 have mp:0 < (M:Ml):=by linarith
 have q:0 < log 2:=by linarith[gG]
 have nl:log n<=L n:=by nlinarith only[t,lp,hI]
 have z:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ q.ne',aT,<-t]
 have j:L n<=g n∧g n<=2*L n:=by
   have i:=lA (show 1<=L n by linarith)
   constructor <;> apply cancelR _ q <;>
     linarith only[z,t,hu,hll,hn,hI,i,q]
 obtain⟨i,o⟩:=abs_le.mp d'
 have cl:L n<=c:=by linarith
 have ch:(c:Ml)<=3*L n:=by linarith
 have cp:0 < (c:Ml):=by linarith
 have u:(M:Ml)/K<=c:=by linarith
 have w:(M:Ml)<=c*K:=(bW kp).mp u
 have y:(K:Ml)<=M:=(one_le_div kp).mp (by linarith)
 have ca:=gL cp ch
 rw[fj (by norm_num) lp.ne'] at ca
 refine⟨hl,cl,ch,by linarith,by linarith,by linarith,kp,mp,b',?_,?_,
   (gL kp (y.trans b')).trans nl,nl⟩
 · have l:=sq_sqrt lp.le
   have m:=sqrt_nonneg (L n)
   have s:10^8<=sqrt (L n):=by nlinarith only[l,hl,m]
   have r:0 < sqrt (L n):=by linarith
   have v:=log_le_self (show 0<=sqrt (L n)/100 by positivity)
   rw[ko r.ne' (by norm_num),log_sqrt lp.le] at v
   linarith only[v,s,ca,log_le_self (by norm_num:(0:Ml)<=3),log_le_self (by norm_num:(0:Ml)<=100)]
 have l:=gL np (show(n:Ml)<=2*(c*K:Ml) by linarith)
 rw[fj (by norm_num) (by positivity),fj cp.ne' kp.ne'] at l
 linarith only[l,hI,hn,hu,ca,hll,log_le_self (by norm_num:(0:Ml)<=3)]
def expected (M K c:ℕ) (i:ℕ):ℝ:=K*distSize c (zeta M K c) i
lemma expectedFacts (h:Stats n M K c) :
   let A:=expected M K c
   let m:=M/K
   m∈Icc 1 c∧m+1∈Icc 1 c ∧
   (∀ i,0 < A i)∧(∑ i∈Icc 1 c,A i)=K∧(∑ i∈Icc 1 c,i*A i)=M ∧
   (∀ i,i=m∨i=m+1->(c:Ml)^2<=A i) ∧
   ∀ i∈Icc 1 c,1<=A i->|(i:Ml)-M/(K:Ml)|<=10*sqrt (L n):=by
 intro A m
 have hc:=h.big
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith)
 have kp:=h.kp
 have l:(m:Ml)<=(M:Ml)/K:=(dC kp).mpr (by exact_mod_cast Nat.div_mul_le_self M K)
 have u:(M:Ml)/K < m+1:=by
   apply(div_lt_iff₀ kp).mpr
   rw[cY]
   exact_mod_cast Nat.lt_mul_div_succ M (P6 kp)
 have a:c<=m+3:=by
   have:c < m+4:=by exact_mod_cast (show(c:Ml) < m+4 by linarith[h.low])
   omega
 have b:m+1<=c:=by exact_mod_cast (show(m:Ml)+1<=c by linarith[h.high])
 have c₁:100<=c:=by exact_mod_cast hc
 have m₁:1<=m:=by omega
 obtain⟨hz,hs⟩:=saddleExists hc h.low h.high
 change meanSize c (zeta M K c)=_ at hs
 obtain⟨y,w⟩:=envelope hc hz (h.low.trans_eq hs.symm) (hs.trans_le h.high)
 refine⟨mem_Icc.mpr ⟨m₁,by omega⟩,mem_Icc.mpr ⟨by omega,b⟩,
   λ i=>mul_pos kp (probPos co hz i),?_,?_,?_,?_⟩
 · unfold A expected
   rw[<-mul_sum,probSum co hz,mul_one]
 · unfold A expected
   simp_rw[dZ _ (K:Ml)]
   unfold meanSize at hs
   rw[<-mul_sum,hs,gZ _ kp.ne']
 · intro i hi
   have j:i∈Icc 1 c:=mem_Icc.mpr (by omega)
   have jj:c<=i+3:=by omega
   have z:=w i j (by linarith[show(c:Ml)<=i+3 by exact_mod_cast jj])
   have cp:0 < (c:Ml):=by linarith
   have r:=probPos co hz i
   apply(fD (jE cp 2) (mul_pos kp r)).mp
   rw[hL,fj kp.ne' r.ne']
   push_cast
   linarith only[z,h.kl,logc hc]
 intro i hi g'
 have e:=lA g'
 unfold A expected at e
 rw[fj kp.ne' (probPos co hz i).ne'] at e
 have f:=h.far
 have p:=sqrt_nonneg (L n)
 have q:=sq_sqrt (show 0<=L n by linarith)
 have t:1<=sqrt (L n):=by nlinarith only[p,q,f]
 have j:(i:Ml)<=c:=P3 (mem_Icc.mp hi).2
 have v:(c:Ml)-i<=10*sqrt (L n):=by
   have g:=mulL h.ls (sub_nonneg.mpr j)
   by_contra! r
   linarith only[y i hi,e,h.kh,g,q,f,bH ((c:Ml)-i-10*sqrt (L n)),
     mulR r.le p]
 rw[abs_le]
 constructor <;> linarith[h.low,h.high]
end
section
open Real
variable {b k j M:ℕ} {x:ℝ}
def AtWindow (n k:ℕ):=∃ l,k<=l∧l<=k+1∧Win n l
lemma fromBase (h:Base n k):AtWindow n k:=⟨_,mQ k,le_rfl,h⟩
lemma windowScale (h:U4 n b x)(hk:AtWindow n k) :
   100*U5 n^530<=k ∧
   (g n-1/100)*k<=n∧(n:Ml)<=(g n+1/100)*k:=by
 obtain⟨s,ks,sk,hk',_,he⟩:=hk
 have mk:(k:Ml)<=s:=P3 ks
 have km:(s:Ml)<=k+1:=by exact_mod_cast sk
 have l:=(largeScale h.big).1
 have y:1000<=sqrt (L n):=by
   nlinarith only[l,sqrt_nonneg (L n),sq_sqrt (show 0<=L n by linarith)]
 have e:1/sqrt (L n)<=1/1000:=
   bV (by norm_num) y
 obtain⟨low,high⟩:=abs_le.mp (he.trans e)
 have a:(0:Ml) < s:=P7 (by omega)
 have gp:1<=g n:=by linarith[h.bL.1,h.gap.2]
 have lo:=(dC a).mp (show g n-1/1000<=(n:Ml)/s by linarith)
 have hi:=(bW a).mp (show(n:Ml)/s<=g n+1/1000 by linarith)
 have low':=(mulL mk (by linarith:0<=g n-1/1000)).trans lo
 have high':=hi.trans (mulL km (by linarith:0<=g n+1/1000))
 have q:=h.small.2.2.2
 have z:=h.small.2.1
 have u:=h.gap.1
 have e₁:U5 n^1000=n:=by rw[tiny_pow];unfold U6;norm_num
 have gu:g n+1/1000<=U5 n:=by linarith
 have kt:U5 n^999<=(k:Ml)+1:=by
   apply cancelL _ (show 0 < U5 n by linarith)
   rw[<-pow_succ',e₁]
   exact high'.trans (mulR gu (by positivity))
 have v:1<=U5 n:=by linarith
 have r:100*U5 n^530<=k:=by
   have lt:1000*U5 n^530<=U5 n^999:=by
     refine aM ?_ (powR v (by decide:531<=999))
     rw[pow_succ' (U5 n) 530]
     exact mulR q (by positivity)
   linarith only[kt,lt,fW (n:=530) v]
 have sk:1000*U5 n<=(k:Ml)+1:=by
   have w:=powR v (by decide:2<=999)
   nlinarith only[w,kt,q]
 exact⟨r,by linarith only[low',V2 (α:=Ml) k],by linarith only[sk,high',gu,q]⟩
lemma dropParams (h:U4 n b x)(hk:AtWindow n k)
   (a:(b:Ml)*j<=(n:Ml)-M) (d':(n:Ml)-M<=b*(j:Ml)+U5 n^530)
   (e:(n:Ml)-M<=142/1000*n):Params n M (k-j) (b-1):=by
 obtain⟨m,l,u⟩:=windowScale h hk
 obtain⟨bl,bh⟩:=h.gap
 have hb:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
 have bp:(0:Ml) < b:=P7 hb
 have k₀:(0:Ml) < k:=by
   have w:1<=U5 n:=by linarith[h.small.2.2.2]
   linarith only[m,fW (n:=530) w]
 have nb:(n:Ml)<=b*(k:Ml):=u.trans (mulR (by linarith) k₀.le)
 have js:(j:Ml)<=142/1000*k:=by
   apply cancelL _ bp
   linarith only[a,e,nb]
 have jk:j < k:=Nat.cast_lt.mp (by linarith:(j:Ml) < k)
 have kp:(0:Ml) < (k-j:Mm):=P7 (by omega)
 have lo:g n-61/100<=(M:Ml)/↑(k-j:Mm):=by
   rw[dC kp,gX jk.le]
   linarith only[l,m,d',mulR bh (V2 j),js,k₀]
 have hi:(M:Ml)/↑(k-j:Mm)<=g n+1/100:=by
   rw[bW kp,gX jk.le]
   linarith only[u,a,mulR bl (V2 j),V2 (α:=Ml) j]
 refine⟨?_,?_,by omega,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
 · exact_mod_cast (by linarith[V2 (α:=Ml) n]:85*(n:Ml)<=100*M)
 · exact_mod_cast (by linarith[show 0<=(b:Ml)*j by positivity]:(M:Ml)<=n)
 rw[gX hb,kj]
 constructor <;> linarith
lemma afterMore {H:U2 n}(h:U4 n b x)(hx:x<=996/1000)
   (hk:AtWindow n k) (hh:typical n b H) (hj:j<=H.card+1) :
   Params n (n-b*j) (k-j) (b-1):=by
 have a:(j:Ml)<=3*nu n b:=by
   have z:=(aB (α:=Ml)).mpr hj
   push_cast at z
   linarith only[hh.1.1,z,(nuSize h).2.2.2.2.1]
 have c:=h.small.2.2.2
 have u:=bk h.small.2.1 a (V2 _) (by linarith)
 have big:(b:Ml)*j<=142/1000*n:=by
   linarith only[u,thinBudget h hx,mulR
     (show 3*U5 n<=142/1000*(6*U5 n^2) by nlinarith only[c])
     (show 0<=nu n b by unfold nu;positivity)]
 have w:b*j<=n:=by
   exact_mod_cast (show(b:Ml)*j<=n by linarith[V2 (α:=Ml) n])
 apply dropParams h hk <;> rw[gX w,ku] <;>
   linarith only[big,show 0<=U5 n^530 by positivity]
lemma afterSparse {H:U2 n}(h:U4 n b x)(hx:x<=996/1000)
   (hk:AtWindow n k) (hh:typical n b H) (hj:j∈maxSet H) :
   Params n (n-b*j) (k-j) (b-1):=
 afterMore h hx hk hh (S3 (O6 hj).1).le
lemma afterDense {H P:U2 n}{G:T9 n}(h:U4 n b x)
   (hk:AtWindow n k) (hh:((available b H\H).card:Ml)<=U6 n (53/100)) (hg:U3 b G=H)
   (hp:P∈packs b H (frac (x-1))):Params n (V0 P).card (k-P.card) (b-1):=by
 obtain⟨a,d',e⟩:=O6 hp
 have u:=R8 a
 have m:(U9 P).card<=n:=by simpa using gA (U9 P)
 have eq:(n:Ml)-(V0 P).card=(U9 P).card:=by
   rw[V0,dV (bT _),bB,gX m]
   ring
 have g:(U9 P).card=P.card*b+(P\H).card:=by
   rw[U9,iC (show(P:Set (U0 n)).PairwiseDisjoint id from d')]
   have z:(P\H)=P.filter (λ V=>V∉H):=by ext;simp
   have y:P.card*b=∑ _U∈P,b:=by simp
   have yy:(P\H).card=∑ V∈P,if V∉H then (1:Mm) else 0:=by
     rw[z,<-bv];simp
   rw[y,yy,<-aH]
   apply aX rfl
   intro V hv
   by_cases v:V∈H
   · rw[bA (not_not.mpr v),hO]
     rw[<-hg] at v
     exact(O6 v).2.1
   rw[aZ v]
   exact(O6 ((S1 (u hv)).resolve_left v)).2.1
 have ub:((P\H).card:Ml)<=U5 n^530:=by
   have v:=(P3 (aC (dk u (Subset.refl H)))).trans hh
   rw[tiny_pow]
   norm_num
   exact v
 apply dropParams h hk
 · rw[eq,g,dI,ku]
   linarith[V2 (α:=Ml) (P\H).card]
 · rw[eq,g,dI,ku]
   linarith
 rw[eq]
 have f:frac (x-1)<=142/1000:=by unfold frac;split_ifs <;> norm_num
 exact e.trans (mulR f (V2 _))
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
lemma layerLo (h:U4 n b x)(hu:U.card=b)(hl:l<=b) :
   ((layer U b l).card:Ml)<=(universeB n b).card*U6 n (-999/1000)^l:=by
 have bn:b<=n:=by
   have z:=(nuSize h).2.2.1
   exact_mod_cast (show(b:Ml)<=n by linarith[V2 (α:=Ml) b])
 have s:=L40_s3 (R:=univ) (t:=b) U (l:=l) (by rw[bB];omega)
   (show 0<=U6 n (-999/1000) by unfold U6;positivity)
   (by rw[hu,bB];linarith only[boundD h hl,bH (b:Ml)])
 rw[jM] at s
 exact aM (P3 (aC λ V hv=>
   O7 ⟨(O6 hv).1,(O6 hv).2.ge⟩)) s
lemma leftSlope (h:U4 n b x)(lo:2<=l)(hi:2*l<=b) :
   (l:Ml)*(-999/1000*log n)+d l*log 2<=-1993/1000*log n:=by
 have w:=(largeScale h.big).2.2.2.2
 have np:=h.big
 have lp:(2:Ml)<=l:=by exact_mod_cast lo
 have z:((l:Ml)-1)*log 2<=(l:Ml)*log 2:=by linarith only[gG]
 have c:(((l:Ml)-1)*log 2)/2-999/1000*log n<=-49/100*log n:=by
   have a:2*(l:Ml)<=b:=by exact_mod_cast hi
   linarith only[z,w,mulR (a.trans h.bL.2)
     (show 0<=log 2 by linarith only[gG]),np]
 unfold d
 rw[cG]
 by_cases s:(l:Ml)<=5
 · have e:((l:Ml)-1)*log 2/2-999/1000*log n<=-997/1000*log n:=by
     linarith only[z,np,mulR s
       (show 0<=log 2 by linarith only[gG]),hI]
   linarith only[np,mulL e (V2 l),
     mulR lp (show 0<=log n by linarith)]
 linarith only[np,mulL c (V2 l),
   mulR (le_of_not_ge s) (show 0<=log n by linarith)]
lemma rightSlope (h:U4 n b x)(lo:b<=2*l)(hi:l < b) :
   ((b:Ml)-l)*(log b+log n)+(-d b+d l)*log 2<=-997/1000*log n:=by
 have w:=(largeScale h.big).2.2.2.2
 have np:=h.big
 have bl:(b:Ml)<=2*l:=by exact_mod_cast lo
 have u:(l:Ml)+1<=b:=by exact_mod_cast hi
 have lp:1<=(b:Ml)-l:=by linarith
 have e:=mulR h.bL.1 (show 0<=log 2 by linarith only[gG])
 have c:log b+log n-((b:Ml)+l-1)*log 2/2<=-49/100*log n:=by
   linarith only[w,e,(bsmall h).2,np,mulR bl
     (show 0<=log 2 by linarith only[gG]),hI]
 unfold d
 rw[cG,cG]
 by_cases s:(b:Ml)-l<=3
 · have a:log b+log n-((b:Ml)+l-1)*log 2/2<=-997/1000*log n:=by
     linarith only[w,e,(bsmall h).2,np,mulR s
       (show 0<=log 2 by linarith only[gG]),hI]
   linarith only[np,mulL a (show 0<=(b:Ml)-l by linarith),
     mulR lp (show 0<=log n by linarith)]
 linarith only[np,mulL c (show 0<=(b:Ml)-l by linarith),
   mulR (le_of_not_ge s) (show 0<=log n by linarith)]
def linked (U V:Block n):Prop:=V≠U∧2<=(V∩U).card
end
section
open Real
variable {k b:ℕ} {x:ℝ}
lemma winScale (h:U4 n b x) :
   let r:=sqrt (L n)
   10^8<=r∧r^2=L n∧log (L n)<=r/10000 ∧
   L n<=g n∧g n+4<=2*L n∧2*L n<=g n+r/1000 ∧
   log n-log (2*L n)=g n*log 2/2∧1000*L n^3<=(n:Ml):=by
 intro r
 have l:=(largeScale h.big).1
 have e:=(largeScale h.big).2.2.2.2
 have p:0 < L n:=by linarith
 have s:r^2=L n:=sq_sqrt p.le
 have a:10^8<=r:=by nlinarith only[l,s,show 0<=r from sqrt_nonneg _]
 have z:log (L n)<=r/10000:=by
   have t:=log_le_self (show 0<=r/10^6 by linarith)
   rw[ko (by linarith) (by norm_num),hL] at t
   rw[<-s,hL]
   push_cast at t ⊢
   linarith only[a,t,log_le_self (by norm_num:(0:Ml)<=10)]
 have q:=gG
 have u:=hI
 have lp:=lA (show 1<=L n by linarith)
 have m:0<=log (L n)/log 2:=div_nonneg lp (by linarith)
 have v:log (L n)/log 2<=r/5000:=(bW (by linarith)).mpr (by nlinarith)
 have d':1<=log (L n):=by
   rw[<-exp_le_exp,exp_log p]
   linarith only[l,exp_one_lt_d9]
 have x':1<=log (L n)/log 2:=(dC (by linarith)).mpr (by linarith)
 unfold g
 rw[hJ (2:Ml) (log (L n))]
 refine⟨a,s,z,by nlinarith only[a,s,v],by linarith,by linarith,?_,?_⟩
 · rw[fj (by norm_num) p.ne',nI,nI,aT (2:Ml) (_/_),
     bI _ (show log 2≠0 by linarith)]
   linarith
 have t:=h.small.2.2.2
 have d':=powL p.le h.small.1 3
 have f:U5 n^1000=n:=by rw[tiny_pow];unfold U6;norm_num
 conv_rhs=>rw[<-f]
 refine aM ?_ (powR (by linarith:1<=U5 n) (show 4<=1000 by decide))
 rw[pow_succ' (U5 n) 3]
 exact bk (by linarith) d' (by positivity) (by linarith)
end
def Each (p:∀ n,ℕ->Fam n->Trial n->Prop):Prop:=
 ∀ᶠ n:ℕ in atTop,∀ b x,RangeOK n b x->∀ k H T,route n b x k H T->p n b H T
def Retention:=Each fun _ _ _ T=>(1-ε)*T.norm<=∑ i∈T.C,T.raw i
lemma retain:Admissibility->Retention:=by
 intro a
 filter_upwards[a] with n h
 intro b x hx k H T ht
 rcases ht with ⟨_,hk,hf,⟨i,j,r,p,rfl⟩|⟨i,M,K,r,p,rfl⟩⟩
 · exact thinKeep hx i hk p
 exact denseKeep p (h b x hx i k H M K r hk hf p)
def Plant:=Each fun _ b H T=>Single b H T∧Pair b H T
def Overlaps:=Each fun _ _ H T=>T.FarSum∧T.CloseSum H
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
namespace AD
open Finset Real Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->F,powN->N,pwr->D,Profile->P,free->G,pairs->J,Block->B,inside->I,partWeight->W,RegularB->RB,tiny->Y,shapes->C
open Finset renaming sum_le_card_nsmul->scn,sum_nonneg->sn,sum_const->sk,sum_mul->su,mul_sum->ms
alias⟨mf,fM⟩:=mem_filter
alias⟨md,dM⟩:=mem_sdiff
alias⟨mi,iM⟩:=mem_inter
alias⟨mc,cM⟩:=mem_powersetCard
alias⟨mb,bM⟩:=mem_biUnion
alias⟨c0,c1⟩:=card_pos
alias O:=mulL
alias L:=mulR
alias cn:=castNN
alias cii:=card_image_of_injective
abbrev X:=Fin
abbrev E:=Ml
variable {n b K:Mm}{H Q:F n}{R A U V:B n}{x:E}{r:P}
lemma fp:0<=cI Q:=by unfold cI D;positivity
def ht(A:B n)(Q:F n):=∃ V∈Q,A⊆V
def nb(Q:F n)(v:X n):=fz (Q.filter λ V=>v∈V)
lemma p2:(0:E)<2:=two_pos
lemma r5:(0:E)<1.0002:=by norm_num
lemma o2:(1:E)<=2:=one_le_two
variable {v w:X n}
lemma mn:w∈nb Q v↔∃ V∈Q,v∈V∧w∈V:=by simp[nb,fz];grind
lemma sz{a:Mm}(h:∀ V∈Q,#V<=a):#(fz Q)<=#Q*a:=by simpa[fz] using (ek (s:=Q) (t:=id)).trans (aE (g:=λ _=>a) h)
lemma uq(h:ev Q)(i:U∈Q)(j:V∈Q){v}(a:v∈U)(b:v∈V):U=V:=by_contra λ d=>Q6 (h i j d) a b
lemma qb(h:ev Q)(e:∀ V∈Q,#V<=b)(v:X n):#(nb Q v)<=b:=by
 by_cases i:(nb Q v).Nonempty
 ·have⟨w,hw⟩:=i;have⟨V,j,a,_⟩:=mn.mp hw;refine aM (aC ?_) (e V j);grind[mn,uq]
 simp[T7 i]
section
variable (v w:X n)
def tr(V:B n):=V.image (Equiv.swap v w)
def sw(Q:F n):=Q.image (tr v w)
lemma tm(a:X n):a∈tr v w V↔Equiv.swap v w a∈V:=by grind[tr,Equiv.swap_apply_self]
lemma ti:Function.Involutive (tr v w):=by intro V;ext;simp[tm]
lemma tc(V:B n):#(tr v w V)=#V:=cii _ (Equiv.swap v w).injective
lemma si:Function.Involutive (sw v w):=by intro Q;simp[sw,image_image,Function.comp_def,ti v w _]
end
lemma ts1(p:Q∈C R K (b-1) r)(hv:v∈R)(hw:w∈R):sw v w Q∈C R K (b-1) r:=by
 simp only[C,kJ,ac,hR,jF] at p ⊢;obtain⟨⟨d,u,k,z⟩,f⟩:=p;refine⟨⟨?_,?_,by rw[sw,cii _ (ti v w).injective,k],?_⟩,?_⟩
 ·intro B hB C0 hC h;refine Q7 ?_;grind[sw,tm,uq]
 · ext a
   let e:Equiv.swap v w a∈R↔a∈R:=by grind
   rw[<-e,<-u];simp[sw,fz,tm]
 ·grind[sw,tc]
 intro i hi;rw[sw,filter_image,cii _ (ti v w).injective];simpa only[tc] using f i hi
lemma sc0(p:Q∈C R K (b-1) r):ev Q∧fz Q=R∧#Q=K∧∀ V∈Q,#V<=b-1:=by grind[C,kJ]
lemma sr(p:Q∈C R K (b-1) r)(h:V∈Q):V⊆R:=by rw[<-(sc0 p).2.1];exact λ _ i=>bM ⟨V,h,i⟩
lemma hm(t:ht (insert v A) Q)(_u:w∉A)(d:v∉A):ht A (sw v w Q)∧ht (insert w A) (sw v w Q):=by have⟨B,g,i⟩:=t;let z:tr v w B∈sw v w Q:=hS _ g;refine⟨⟨_,z,?_⟩,_,z,?_⟩<;>grind[tm]
def av(H Q:F n)(U:B n)(v:X n):=U∪nb Q v∪(nb Q v).biUnion (nb (I H))∪(nb (I H) v).biUnion (nb Q)
lemma ke{e:B n}(i:w∉av H Q U v)(h:V∈Q)(he:e∈J (tr v w V)∩I H):e∈J V∩I H∧v∉e:=by
 have⟨a,b⟩:=mi he;have⟨a,c⟩:=mc a;obtain⟨y,z,j,rfl⟩:=card_eq_two.mp c;let g(l t:X n)(d:l∈V)(e:t∈V):t∈nb Q l:=mn.mpr ⟨_,h,d,e⟩;let a0:z∈nb (I H) y∧y∈nb (I H) z:=by grind[mn]
 simp[av] at i;simp only[insert_subset_iff,dJ,tm] at a;grind[J]
def ie(H Q:F n):=I Q∩I H
lemma kc(i:w∉av H Q U v):ie H (sw v w Q)⊆{e∈ie H Q|v∉e}∧(nN H Q->nN H (sw v w Q)):=by
 constructor
 ·intro e he;have⟨B,g,s⟩:=mb (mi he).1;obtain⟨V,h,rfl⟩:=Q0 g;let a:=ke i h (iM ⟨s,(mi he).2⟩);grind[ie,I]
 intro p B hb;obtain⟨V,h,rfl⟩:=Q0 hb;exact(aC (λ _ he=>(ke i h he).1)).trans (p _ h)
lemma fx{e:B n}(hv:v∉e)(hw:w∉e)(m:e∈I Q):e∈I (sw v w Q):=by have⟨B0,h,a⟩:=mb m;refine bM ⟨_,hS (tr v w) h,?_⟩;grind[J,tm]
lemma ic(p:Q∈C R K (b-1) r)(h:nN H Q):#(fz (ie H Q))<=K*8:=by
 let s:ie H Q⊆Q.biUnion (λ V=>J V∩I H):=by grind[ie,I]
 let a:=((aC s).trans ek).trans (aE (g:=λ _=>4) h);simp[(sc0 p).2.2.1] at a;refine(sz (Q:=ie H Q) (a:=2) λ e he=>(mc (cR H (mi he).2)).2.le).trans ?_;omega
lemma tn(n:Mm):Y n^1000=n:=by rw[cW];unfold N;norm_num
lemma bu{α β:Type}[DecidableEq β](S:Mn α)(f:α->Mn β)(z:E)(q:∀ v∈S,(#(f v):E)<=z):(#(S.biUnion f):E)<=#S*z:=by refine(P3 ek).trans ?_;rw[fu];simpa using aE q
def ch(H Q:F n)(U R:B n)(v:X n):=R\(av H Q U v∪fz (ie H Q))
lemma sl(F' D':F n):cI (F'\D')=cI F'*D #(F'∩D')∧cI (F'∪D')*D #D'=cI F'*D #(F'∩D'):=by
 unfold cI D;constructor
 ·field_simp;rw[<-cr,bO]
 field_simp;simp only[<-cr];congr 1;linarith[cA F' D']
section
variable (b:Mm)(H Q:F n)(A:B n)
def tx:=∑ e∈I Q\I H,jQ b H e
def ri:=(ie H Q).filter λ e=>M8 e A
def aj:=if nN H Q then D #(ri H Q A)*exp (-tx b H Q) else 0
lemma an:0<=aj b H Q A:=by unfold aj D;split<;>positivity
lemma aw:W b H Q=if nN H Q then D #(ie H Q)*exp (-tx b H Q) else 0:=by
 unfold W;split
 ·rw[prod_ite,kB,<-my,jn];rw[eH,filter_notMem_eq_sdiff];rfl
 rfl
lemma wp:0<=W b H Q:=by rw[aw];unfold D;split<;>positivity
lemma al:aj b H Q A<=W b H Q:=by
 rw[aw,aj];split
 ·exact L (fT o2 (jG ..)) (by positivity)
 exact M9
end
lemma ar(p:Q∈C R K (b-1) r)(t:ht A Q)(H:F n):W b H Q<=16*aj b H Q A:=by
 rw[aw,aj];split
 next c=>
  have⟨V,m,s⟩:=t;let i:ie H Q\ri H Q A⊆J V∩I H:=by let d:=(sc0 p).1;grind[ie,ri,I,J,bg,uq]
  let d:=(aC i).trans (c V m);unfold ri at d;rw[dV (aJ ..)] at d;rw[<-aT];apply L _ (by positivity);refine(fT o2 (by unfold ri;omega:#(ie H Q)<=4+#(ri H Q A))).trans_eq ?_
  rw[cr];norm_num[D]
 simp
def au(U:B n)(Q:F n):=D #(J U∩I Q)
lemma ap:0<=au U Q:=by unfold au D;positivity
lemma af(i:v∉U)(j:w∉U):au U Q<=au U (sw v w Q):=by refine fT o2 (aC ?_);grind[J,fx]
def mk(b:Mm)(H:F n)(A U:B n)(Q:F n):=if ht A Q then aj b H Q A*au U Q else 0
lemma mp:0<=mk b H A U Q:=by unfold mk aj au D;split_ifs<;>positivity
def dn(R:B n):E:=(#R:E)-n/1000
lemma de(m:nH n #R K (b-1)):(n:E)<=2*dn R:=by let q:85*(n:E)<=100*#R:=mod_cast m.1;unfold dn;linarith[cn (α:=E) n]
def ra(R:B n)(b l:Mm):E:=n*(b.descFactorial l:E)/(dn R)^l
section
variable (R:B n)(K b:Mm)(r:P)(H:F n)
def ro(A U:B n):=∑ Q∈C R K (b-1) r,mk b H A U Q
def mo(U:B n):=∑ Q∈C R K (b-1) r,W b H Q*au U Q
lemma m0(U:B n):0<=mo R K b r H U:=sn λ _ _=>ak (wp ..) ap
def nz:=∑ Q∈C R K (b-1) r,W b H Q
lemma zp:0<=nz R K b r H:=sn λ _ _=>wp ..
end
def bt(U:B n)(Q:F n):=au U Q-1
lemma bp:0<=bt U Q:=sub_nonneg.mpr (fW o2)
lemma ct(ds:ev Q)(j:V∈Q)(a:U∩V=A):au U Q<=(2:E)^d #A*au (U\A) Q:=by
 let s:J U∩I Q⊆J A∪(J (U\A)∩I Q):=by subst A;grind[I,J,uq]
 let w:=fT o2 ((aC s).trans (dK ..));rw[cr,show #(J A)=A.card.choose 2 from aP ..] at w;rw[d,fH];exact w
lemma mj(p:Q∈C R K (b-1) r)(U:B n)(H:F n):W b H Q*bt U Q<=∑ l∈Icc 2 (b-1),∑ A∈U.powersetCard l,16*(2:E)^d l*mk b H A (U\A) Q:=by
 let nn(l)(A:B n):0<=16*(2:E)^d l*mk b H A (U\A) Q:=ak (by positivity) mp;by_cases z:(J U∩I Q).Nonempty
 case neg=>rw[bt,au,T7 z,dY,D,fY,O1,ei];exact sn λ _ _=>sn λ _ _=>nn ..
 have⟨e,i⟩:=z;have⟨l,q⟩:=mi i;have⟨V,h,k⟩:=mb q;let A:=U∩V;let a:2<=#A:=(mc l).2.ge.trans (aC (subset_inter (mc l).1 (mc k).1));let u:ht A Q:=⟨V,h,cO⟩;let v:#A<=b-1:=(aC cO).trans ((sc0 p).2.2.2 _ h);refine aM ?_ (gD (λ l _=>sn (λ A _=>nn l A)) (fo.mpr ⟨a,v⟩));refine aM ?_ (gD (λ A _=>nn _ A) (cM ⟨aN,rfl⟩:A∈U.powersetCard #A));rw[mk,aZ u];exact(bk (ar p u H) ((eD _ N9).trans (ct (sc0 p).1 h (U:=U) rfl))
   bp (ak (by norm_num) (an ..))).trans_eq (by unfold A;ring)
lemma sc(h:v∉V):#(jN V v)=#V:=by rw[jN,dV (by grind[J]),J,J,aP,aP,dR h];simp[fZ]
lemma sv{e:B n}(h:e∈jN V v):v∈e:=by simp[jN,J,ah,jB] at h;grind
lemma sB(Q H:F n)(U:B n){a:B n×X n}(j:a∈stars (b-1) H Q):cI (G H U∪jN a.1 a.2)*D (b-1)<=cI (G H U)*(2*au U Q):=by
 have⟨q,l,t,_⟩:=mf j;rw[<-l,<-sc t,(sl ..).2];apply O _ fp;let W:=U∩a.1;let s:G H U∩jN a.1 a.2⊆jN W a.2:=by grind[G,jN,J]
 let k:J W⊆J U∩I Q:=by grind[J,I]
 rw[au,D,D,<-pow_succ'];refine fT o2 ((aC s).trans ?_);rw[sc (by grind)];let y:=aC k;rw[J,aP] at y;let i:#W<=W.card.choose 2+1:=by cases #W<;>simp[fZ]
 omega
def ba(H U':F n)(U:B n):=if M8 (G H U) (I U'\I H) then 0 else cI (G H U\(I U'\I H))
def st(b:Mm)(H Q:F n)(U:B n):=∑ a∈stars (b-1) H Q with ¬M8 (G H U) (jN a.1 a.2),cI (G H U∪jN a.1 a.2)
lemma bb(H Q:F n)(U:B n):ba H Q U<=cI (G H U)*(2*bt U Q):=by
 let y:=fp (Q:=G H U);unfold ba;split
 ·exact ak y (ak p2.le bp)
 next h=>
  rw[(sl ..).1];apply O _ y;let s:G H U∩(I Q\I H)⊆J U∩I Q:=by grind[G]
  have⟨e,a,d⟩:=S5 h;let i:=c1 ⟨e,s (iM ⟨a,d⟩)⟩;unfold bt au D;linarith[fT o2 i,fT o2 (aC s)]
def ls(b:Mm)(H Q:F n):=∑ U∈iA b H,(ba H Q U+st b H Q U)
variable (h:bs n b x)(f:RB b (x-1) H)(m:nH n #R K (b-1))
include h
lemma np:0<(n:E):=by linarith[(bw h).1]
lemma ts:1<=Y n:=by linarith[h.small.2.2.2]
lemma tp:0<Y n:=by linarith[ts h]
lemma pm{z:E}(k:Mm)(p:z<=(k:E)/1000):N n z<=Y n^k:=by rw[cW];exact jv (by linarith[(bw h).1]) p
lemma ps(i j:Mm)(u:i+1<=j:=by decide):1e7*Y n^i<=Y n^j:=by refine aM ?_ (fT (ts h) u);rw[pow_succ'];exact L (by linarith[h.big,h.small.2.2.1]) (iL (tp h).le _)
lemma dp(m:nH n #R K (b-1)):0<dn R:=by linarith[de m,(bw h).1]
lemma dg(f:RB b (x-1) H)(v:X n):(#(nb (I H) v):E)<=Y n^512:=by
 let a:=sz (a:=2) (Q:={e∈I H|v∈e}) λ e he=>(mc (cR H (mf he).1)).2.le;refine(P3 a).trans ?_;push_cast;refine aM (L (aM (gN ?_) (f.2.1 v)) p2.le) ?_
 ·unfold num;congr 3
 let j:=pm h (z:=max 0 (x-1)+1/10000) 511 (by push_cast;cases max_choice 0 (x-1)<;>linarith[h.hi]);linarith[j,ps h 511 512,iL (tp h).le 511]
lemma kl(m:nH n #R K (b-1)):1e5*(K:E)<=#R:=by let a:=stats h.big m;exact(dC a.kp).mp (by linarith[a.far,a.large,a.low])
lemma rm(f:RB b (x-1) H)(p:Q∈C R K (b-1) r)(m:nH n #R K (b-1))(u:#U<=b)(v:X n)(B0:B n)(hb:#B0<=K*8):1.0002*dn R<=#(R\(av H Q U v∪B0)):=by
 have⟨d,_,_,z⟩:=sc0 p;let g(a):(#(nb Q a):E)<=Y n:=(P3 ((qb d z a).trans (cJ ..))).trans h.small.2.1;let j(A B0:B n):(#(A∪B0):E)<=#A+(#B0:E):=mod_cast dK A B0;let l:=kl h m;let a:85*(n:E)<=100*#R:=mod_cast m.1;let b1:(#U:E)<=Y n:=(P3 u).trans h.small.2.1;let e:=tp h;let o:=ps h 513 1000;rw[tn] at o
 let C0:=av H Q U v;let d:(#R:E)<=#(R\(C0∪B0))+(#(C0∪B0):E):=mod_cast (dK (R\(C0∪B0)) (C0∪B0)).trans' (aC (by grind));let k0:(#B0:E)<=K*8:=mod_cast hb;let g0:=j C0 B0;let i:=(bu _ _ _ (λ v _=>dg h f v)).trans (L (g v) (iL e.le 512));let k:=(bu _ _ _ (λ v _=>g v)).trans (L (dg h f v) e.le);let y:=fT (ts h) (by decide:1<=513);rw[jO] at y;rw[iK (Y n) 512] at o y;unfold C0 av at g0;let g0:=g0.trans (N1 (j _ _) M9);unfold C0 av at d;unfold dn av;linarith[(stats h.big m).ml,j U (nb Q v),j (U∪nb Q v) ((nb Q v).biUnion (nb (I H))),g v]
lemma pos(f:RB b (x-1) H)(m:nH n #R K (b-1))(r0:Rounded n #R K (b-1) r):0<∑ Q∈C R K (b-1) r,W b H Q:=by
 let g:=mult_pos #R (b-1) r;rw[<-(L40_s2 r0.1 r0.2.1).1] at g;have⟨Q,p,q⟩:=exists_min_image _ (λ Q=>#(ie H Q)) (c0 (P6 g));let c:nN H Q:=by intro V hV;by_contra! i;have⟨e,he⟩:=c0 (by omega:0<#(J V∩I H));have⟨s,j⟩:=mi he;have⟨v,hv⟩:=c0 (show 0<#e by rw[(mc s).2];decide);let z:=rm h f p m (U:=∅) (by simp) v ∅ (by simp);have⟨w,hw⟩:=c0 (P6 ((lQ r5 (dp h m)).trans_le z));rw[union_empty] at hw;have⟨hw,iw⟩:=md hw;let r:=ts1 p (sr p hV ((mc s).1 hv)) hw;let l:=(kc iw).1;let eq:=aL (l.trans (aJ ..)) (q _ r);rw[eq] at l;exact(mf (l (iM ⟨bM ⟨V,hV,s⟩,j⟩))).2 hv
 refine sum_pos' (λ Q _=>wp b H Q) ⟨Q,p,?_⟩;rw[aw,aZ c];unfold D;positivity
lemma bh:2<=(b:E):=mod_cast (bw h).2.1
lemma dd:1<=d b∧d b<=Y n^2:=by let j:=h.small.2.1;let e:=bh h;unfold d;rw[cG];constructor<;>nlinarith
lemma pe0(H:F n)(e:B n)(i:#e=2):0<=jQ b H e∧jQ b H e*(Y n)^2<=1e-5:=by
 have⟨z,r,_,_,u,_⟩:=bw h;let t:=tp h;let nd:(n:E)^2/4<=d n:=by unfold d;rw[cG];nlinarith
 let d0:0<d n:=by nlinarith
 have⟨a,k⟩:=dd h;let c:0<=bS n b:=by unfold bS nu d;positivity
 let b0:bS n b*Y n^2<=1e-6:=by
  rw[bS,du];apply(bW d0).mpr;let v:=L (bk (h.mean.le.trans (pm h 1510 (by push_cast;linarith[h.hi]))) k (by linarith) (iL t.le _)) (bH (Y n));norm_num[<-cr] at v;let o:Y n^2000=(n:E)^2:=by rw[<-tn,<-lC]
  linarith[v,nd,o,ps h 1514 2000,bH (n:E)]
 let C:={U∈eF b H|e∈G H U};let g:#C<=(n-2).choose (b-2):=by let s:=card_filter_powersetCard_subset e univ b (bT _) (i.le.trans r);rw[bB,i] at s;rw[<-s];apply aC;grind[eF,gY,G,J]
 let lt:dU b H e<=2*bS n b:=by
  let p(U)(j:U∈C):cI (G H U)<=2*(2:E)^(-d b):=by
   have⟨l,q⟩:=md (mf j).1;let y:#(J U∩I H)<=1:=by grind[iA]
   rw[G,(sl ..).1,cY,<-fS (mc (md l).1).2];exact L (by simpa[D] using fT o2 y) (cE _).le
  let y:=scn C _ _ p;rw[aD] at y;refine(y.trans (L (P3 g) (by positivity))).trans ?_
  let m:(n.choose b:E)*b.choose 2=(n.choose 2:E)*(n-2).choose (b-2):=mod_cast (hZ (n:=n) r);rw[bS,<-hJ,dC d0];unfold nu d
  linear_combination -2*(2:E)^(-(b.choose 2:E))*m
 let j:0<=dU b H e:=sn λ _ _=>fp;let g:0<=(d b-1)*bS n b:=ak (by linarith) c;let y:bS n b<=1:=by nlinarith[b0,L k c,L a c]
 unfold jQ;constructor
 ·exact dX (ak j (by nlinarith[b0,L k c,c])) (by positivity)
 let a:dU b H e*(1-(d b-1)*bS n b)+bS n b^2/2<=3*bS n b:=by linarith[lt,c,O g j,O y c]
 linarith[b0,L a (bH (Y n))]
lemma dy(H:F n)(p:sw v w Q∈C R K (b-1) r):tx b H (sw v w Q)<=tx b H Q+1e-4:=by
 let B:=sw v w Q;let F':=I B\I H;let D:=I Q\I H;let X:=nb B v∪nb B w;let s:F'\D⊆J X:=by let y:sw v w B=Q:=si ..;grind[fx,mn,I,J]
 let a:=sc0 p;let y:(#X:E)<=2*Y n:=by let g:#X<=b+b:=(dK ..).trans (kD (qb a.1 (b:=b) (by grind) v) (qb a.1 (by grind) w));let t:(#X:E)<=(b:E)+b:=mod_cast g;linarith[h.small.2.1]
 let z:(#(F'\D):E)<=(2*Y n)^2:=by refine aM ?_ (kI (cn _) y _);exact_mod_cast (aC s).trans (by rw[J,aP];exact fd ..)
 let l:(∑ e∈F'\D,jQ b H e)<=1e-4:=by apply eG _ (jE (tp h) 2);rw[su];let t:=scn (F'\D) _ _ λ e he=>(pe0 h H e (mc (s he)).2).2;rw[aD] at t;linarith[t,z,bH (Y n)]
 change (∑ e∈F',jQ b H e)<=(∑ e∈D,jQ b H e)+_;rw[<-sum_inter_add_sum_sdiff F' D];exact N1 (ao cO λ e he _=>(pe0 h H e (mc (cR Q (md he).1)).2).1) l
lemma ay(p:Q∈C R K (b-1) r)(hv:v∈R)(i:w∈ch H Q U R v):aj b H Q (insert v A)<=1.0002*aj b H (sw v w Q) A:=by
 have⟨hw,j⟩:=md i;simp at j;by_cases c:nN H Q
 case neg=>rw[aj,bA c];exact ak r5.le (an ..)
 let z:ri H Q (insert v A)⊆ri H (sw v w Q) A:=by grind[ri,ie,bg,fz,fx]
 rw[aj,aj,aZ c,aZ ((kc j.1).2 c),dZ];let y:=dy h H (ts1 p hv hw);refine bk (fT o2 (aC z)) ?_ (by positivity) (iL p2.le _);refine(exp_le_exp.mpr (show -tx b H Q<=1e-4+ -tx b H (sw v w Q) by linarith)).trans ?_
 rw[lB];apply L _ (by positivity);apply aM (exp_bound_div_one_sub_of_interval _ _)<;>norm_num
include f m in
lemma sp(a:A.Nonempty){v:X n}(i:v∉A)(j:v∉U)(u:#(A∪U)<=b)(r:P):dn R*ro R K b r H (insert v A) U<=((b-#A:Mm):E)*ro R K b r H A U:=by
 let S:=C R K (b-1) r;let g(Q:F n)(w:X n):=if ht (insert w A) Q∧w∉A then mk b H A U Q else 0;let y(Q)(w):0<=g Q w:=by unfold g;split;exact mp;exact M9
 by_cases hv:v∈R
 case neg=>
  unfold ro;rw[ms,ms];refine aE λ Q p=>?_;let z:¬ht (insert v A) Q:=by rintro⟨V,q,s⟩;exact hv (sr p q (s (iZ ..)))
  rw[mk,bA z,ei];exact ak (cn _) mp
 let l(Q)(p:Q∈S):dn R*mk b H (insert v A) U Q<=∑ w∈R,g (sw v w Q) w:=by
  have y':=sn (s:=R) λ w _=>y (sw v w Q) w;by_cases t:ht (insert v A) Q
  case neg=>simpa[mk,t] using y'
  rw[mk,aZ t];by_cases c:nN H Q
  case neg=>simpa[aj,c] using y'
  let T:=ch H Q (A∪U) R v;let d:1.0002*dn R<=(#T:E):=rm h f p m u v _ (ic p c);apply gs _ r5;rw[<-aT,ms];refine(L d (ak (an ..) ap)).trans ?_;rw[<-aD,<-sk];refine aM ?_ (ao (show T⊆R from aO) (λ w _ _=>ak r5.le (y ..)));refine aE λ w hw=>?_;let z:w∉A∧w∉U:=by grind[ch,av]
  have⟨s,q⟩:=hm t z.1 i;unfold g;rw[aZ ⟨q,z.1⟩,mk,aZ s,<-aT];exact bk (ay h p hv hw) (af j z.2) ap (ak r5.le (an ..))
 let e:=aE l;rw[<-ms,fE] at e;let o(w)(hw:w∈R):(∑ Q∈S,g (sw v w Q) w)=∑ Q∈S,g Q w:=sum_nbij' (sw v w) (sw v w) (λ _ p=>ts1 p hv hw) (λ _ p=>ts1 p hv hw) (λ _ _=>si ..) (λ _ _=>si ..) (λ _ _=>rfl);refine e.trans ?_;rw[aX rfl o,fE,ro,ms];refine aE λ Q p=>?_;unfold g;rw[<-bv,sk,aD];by_cases t:ht A Q
 case neg=>simp[mk,t]
 apply L _ mp;apply P3;have⟨x,hx⟩:=a;refine aM (aC (t:=nb Q x\A) ?_) ?_
 ·grind[ht,mn]
 rw[dV (by grind[ht,mn])];have:=qb (sc0 p).1 (sc0 p).2.2.2 x;omega
include f m in
lemma m4(a:A.Nonempty)(i:M8 A U)(u:#(A∪U)<=b)(r:P):ro R K b r H A U<=ra R b #A*mo R K b r H U:=by
 let d:=dp h m
 induction A using dH with
 | empty=>simp at a
 | @insert v A iv ih=>
  rw[dR iv];by_cases s:A.Nonempty
  · let uu:#(A∪U)<=b:=(aC (by grind)).trans u
    let k:=sp h f m s iv (by grind[bg]) uu r;refine gs (k.trans ?_) d;refine(O (ih s (i.mono_left (fC ..)) uu) (cn _)).trans_eq ?_;rw[ra,ra,Nat.descFactorial_succ,ku,iK];field_simp
  let e:1<=ra R b (#A+1):=by rw[T7 s];simp[ra];rw[dC d];unfold dn;nlinarith[(stats h.big m).ml,bh h,cn (α:=E) n]
  refine aM ?_ (le_mul_of_one_le_left (m0 ..) e);refine aE λ Q _=>?_;unfold mk;split
  ·exact L (al ..) ap
  exact ak (wp ..) ap
variable {l:Mm}
include m
def sp0(R:B n)(x:E):=0<=x-0.805∧3*((n:E)/dn R-1)<=x-0.805
lemma pp:(b:E)*b/dn R<=N n (-999/1000):=by apply(bW (dp h m)).mpr;let e:=boundD h (l:=1) (by have:=(bw h).2.1;omega);rw[kA] at e;linarith![e,O (de m) (rpow_nonneg (cn n) (-999/1000)),bH (b:E)]
lemma low(i:2<=l)(j:2*l<=b):(b.choose l:E)*(2:E)^d l*ra R b l*Y n^990<=1:=by
 let t:=dp h m;let z:=np h;let v:(b.descFactorial l:E)<=(b:E)^l:=mod_cast kQ b l;let w:(b.choose l:E)<=(b:E)^l:=mod_cast fd b l;let u:=tp h
 calc
  _<=(b:E)^l*(2:E)^d l*(n*(b:E)^l/dn R^l)*Y n^990:=by unfold ra;gcongr
  _=n*(2:E)^d l*((b:E)*b/dn R)^l*Y n^990:=by rw[mA,mX];ring
  _<=n*(2:E)^d l*N n (-999/1000)^l*Y n^990:=by gcongr;exact pp h m
  _<=_:=by rw[cW];unfold N;apply(fD (by positivity) one_pos).mp;simp (disch:=positivity) only[mY,fj,hL,eX];push_cast;linarith[leftSlope h i j,h.big]
set_option maxHeartbeats 600000 in
lemma cf(v:sp0 R x)(i:2<=l)(j:l<=b-1):(b.choose l:E)*(2:E)^d l*ra R b l*Y n^750<=1:=by
 let t:=dp h m;let y:=tp h;by_cases l0:2*l<=b
 ·apply aM _ (low h m i l0);unfold ra;gcongr<;>first | exact ts h | norm_num
 let i:l<b:=by omega
 let z:=np h;let q:(0:E)<b:=by linarith[bh h]
 let s:(b.choose l:E)<=(b:E)^(b-l):=mod_cast (jV i.le).ge.trans (fd ..);let k:(b.descFactorial l:E)<=b.factorial:=mod_cast (lD _ (Nat.factorial_pos (b-l))).trans_eq (jK i.le);apply eG _ (show 0<N n x by unfold N;positivity);rw[N2,<-h.mean,nu,ra];conv_rhs=>rw[<-nu,h.mean]
 calc
  _<=(b:E)^(b-l)*(2:E)^d l*(n*(b.factorial:E)/dn R^l)*Y n^750*((n:E)^b/b.factorial*(2:E)^(-d b)):=by gcongr;exact Nat.choose_le_pow_div b n
  _=(b:E)^(b-l)*(2:E)^d l*(n/dn R^l)*Y n^750*((n:E)^b*(2:E)^(-d b)):=by field_simp
  _<=_:=by rw[cW];unfold N;apply(fD (by positivity) (by positivity)).mp;simp (disch:=positivity) only[fj,ko,hL,eX,gX i.le];let a:=cX (kL z t);rw[ko z.ne' t.ne'] at a;let e:(l:E)<=3*log n:=(P3 i.le).trans (bw h).2.2.2.1;push_cast;linarith[rightSlope h (by omega) i,O a (cn l),O v.2 (cn l),L e v.1,h.big]
include f in
lemma bo(v:sp0 R x)(r:P)(u:#U<=b):2*(mo R K b r H U-nz R K b r H)*Y n^710+mo R K b r H U<=4*nz R K b r H:=by
 let S:=C R K (b-1) r;let M:=mo R K b r H;let Z:=nz R K b r H;let T:=Y n;let t:=tp h;have⟨V,hV,j⟩:=exists_max_image (univ.filter λ A:B n=>#A<=b) M ⟨U,by simp[u]⟩
 let mv:0<=M V:=m0 ..;let vv:=(mf hV).2;let d0:=dp h m;let l(i)(p:i∈Icc 2 (b-1)):(∑ A∈V.powersetCard i,16*(2:E)^d i*ro R K b r H A (V\A))*T^750<=16*M V:=by
  have⟨a,o⟩:=fo.mp p;let q(A)(s:A∈V.powersetCard i):ro R K b r H A (V\A)<=ra R b i*M V:=by have⟨w,k⟩:=mc s;let y:=m4 h f m (c0 (by omega:0<#A)) (U:=V\A) (by grind[bg]) (by rwa[union_sdiff_of_subset w]) r;rw[k] at y;exact y.trans (O (j _ (fM ⟨hR _,(aC aO).trans vv⟩)) (by unfold ra;positivity))
  let g:=scn _ _ _ (λ A s=>O (q A s) (show 0<=16*(2:E)^d i by positivity));rw[aD,aP] at g;let e:=g.trans (L (P3 (cH i vv)) (by unfold ra;positivity));refine(L e (iL t.le _)).trans ?_;let w:=L (cf h m v a o) mv;linarith[w]
 let y:(M V-Z)*T^750<=T*(16*M V):=by
  let w:=aE (s:=S) (λ Q p=>mj p V H);simp only[bt,mB,N5,bC] at w;rw[fE] at w;refine(L w (iL t.le _)).trans ?_;rw[su];refine aM (b:=∑ _∈Icc 2 (b-1),16*M V) (aE λ i hi=>?_) ?_
  ·rw[fE];simpa only[ro,<-ms] using l i hi
  rw[sk,aD];apply L _ (by positivity);exact(P3 (show #(Icc 2 (b-1))<=b by rw[lq];omega)).trans h.small.2.1
 let a:=j U (by simp[u]);let k:0<=M V-Z:=sub_nonneg.mpr (aE λ Q _=>gy (wp ..) (fW o2))
 let g:=L (ps h 711 750) k;let e:2*T^710*(M V-Z)<=M V:=by apply gs _ t;unfold T at*;linarith[y,g,ak (iL t.le 711) k]
 let b1:M V<=2*Z:=by linarith[e,L (fW (ts h) (n:=710)) k]
 change 2*(M U-Z)*T^710+M U<=4*Z;linarith[e,a,b1,L a (iL t.le 710)]
include f in
lemma ep(r:P)(un:∀ V∈H,#V=b):(∑ Q∈C R K (b-1) r,W b H Q*dS H Q)*Y n^990<=Y n^1513*(16*nz R K b r H):=by
 let S:=C R K (b-1) r;let T:=Y n;let Z:=nz R K b r H;let t:=tp h;let z:0<=Z:=zp ..;let c:(#(I H):E)<=T^1513:=by
  let a:(#H:E)<=T^1511:=f.1.trans (pm h 1511 (by push_cast;linarith[h.hi]));refine(bu H J (T^2) (λ V i=>by rw[J,aP,un V i];exact(dd h).2)).trans ?_
  rw[show 1513=1511+2 by decide,cr]
  exact L a (bH _)
 let zero:J (∅:B n)=∅:=by simp[J]
 let q(e)(he:e∈I H):(∑ Q∈S,if e∈I Q then W b H Q else 0)*T^990<=16*Z:=by
  let s:=(mc (cR H he)).2;let k:=m4 h f m (c0 (by omega:0<#e)) (U:=∅) (by simp) (by rw[union_empty,s];exact(bw h).2.1) r;rw[s,show mo R K b r H ∅=Z by simp[mo,Z,nz,au,zero,D]] at k
  let p:=aE (s:=S) (λ Q h=>show(if e∈I Q then W b H Q else 0)<=16*mk b H e ∅ Q by
   split
   next y=>
    let d:ht e Q:=by grind[ht,I,J]
    rw[mk,aZ d];simpa[au,zero,D] using ar h d H
   exact ak (by norm_num) mp)
  rw[<-ms] at p;let i:(4:E)<=b:=by linarith[h.bL.1,(dN h.big).1]
  let e1:ra R b 2*T^990<=1:=by
   have:=dp h m;refine aM ?_ (low h m (l:=2) M9 (mod_cast i));gcongr;refine le_mul_of_one_le_left (by unfold ra;positivity) ?_
   exact one_le_mul_of_one_le_of_one_le (dd h).1 (one_le_rpow o2 (cn _))
  linarith[L (p.trans (O k (by norm_num))) (iL t.le 990),L e1 z]
 let y:=aE q;rw[<-su,sk,aD,fE] at y;simp only[<-bv,sk,aD,eH,cY _ (W b H _)] at y;exact y.trans (L c (by positivity))
lemma sb(p:Q∈C R K (b-1) r)(H:F n)(u:#U<=b):st b H Q U*Y n^710<=cI (G H U)*au U Q:=by
 let D':={a∈stars (b-1) H Q|¬M8 (G H U) (jN a.1 a.2)};let s:D'⊆Q×ˢU:=by grind[stars,G,J,bg,sv]
 let k:K<=n:=aB (α:=E)|>.mp (by linarith[kl h m,(stats h.big m).ml,cn (α:=E) n]);let z:(#D':E)<=n*Y n:=by refine aM ?_ (O h.small.2.1 (cn n));exact_mod_cast (aC s).trans (by rw[iT,(sc0 p).2.2.1];exact ig k u)
 let y:2*#D'*Y n^710<=D (b-1):=by let t:=tp h;let a:=np h;apply gs _ (lQ p2 (jE t 2));refine aM ?_ (bw h).2.2.2.2.2.1;let g:=ps h 713 1000;rw[tn] at g;linarith[O z (iL t.le 712),O g a.le,bH (n:E)]
 apply eG _ (jE p2 (b-1));let q:=scn D' _ _ λ a j=>sB Q H U (mf j).1;rw[aD,<-su] at q;rw[ik];refine(L q (iL (tp h).le _)).trans ?_;unfold D at y;linarith[O y (ak (fp (Q:=G H U)) (ap (U:=U) (Q:=Q)))]
lemma ex(f:RB b (x-1) H)(v:sp0 R x)(r:P):(∑ Q∈C R K (b-1) r,W b H Q*ls b H Q)*Y n^710<=Y n^583*(4*nz R K b r H):=by
 let S:=C R K (b-1) r;let Z:=nz R K b r H;let T:=Y n;let t:=tp h;let z:0<=Z:=zp ..;let a(U:B n)(j:U∈iA b H):(∑ Q∈S,W b H Q*(ba H Q U+st b H Q U))*T^710<=cI (G H U)*(4*Z):=by
  let i:=(mc (md (mf j).1).1).2.le;refine aM (b:=∑ Q∈S,cI (G H U)*(2*(W b H Q*bt U Q)*T^710+W b H Q*au U Q)) ?_ ?_
  ·rw[su];refine aE λ Q p=>?_;linarith[O (bb H Q U) (ak (wp b H Q) (iL t.le 710)),O (sb h m p H i) (wp b H Q)]
  rw[<-ms,aH,<-su,<-ms];apply O _ fp;simp only[bt,mB,N5,bC];rw[<-mB];exact bo h f m v r i
 let q:=aE a;rw[<-su,<-su,fE] at q;simp only[ls,ms];exact q.trans (L (f.2.2.trans (pm h 583 (by norm_num))) (by positivity))
set_option maxHeartbeats 1800000 in
lemma fn(f:RB b (x-1) H)(v:sp0 R x)(a:Rounded n #R K (b-1) r)(u:∀ V∈H,#V=b):Keeps b H K r R:=by
 let t:=tp h;let w:=W b H;let y(Q:F n):(w Q-(if iU b H Q then w Q else 0))*Y n^550<=w Q*dS H Q+w Q*ls b H Q*Y n^650:=by
  by_cases c:nN H Q
  case neg=>simp[w,W,c]
  let d0:0<=w Q:=wp ..;let W':=I Q\I H;let E:=iA b H;let A:=∑ U∈E with ¬M8 (G H U) W',cI (G H U\W');let B:=∑ a∈stars (b-1) H Q,∑ U∈E with ¬M8 (G H U) (jN a.1 a.2),cI (G H U∪jN a.1 a.2);let a:0<=A:=sn λ _ _=>fp;let e:0<=B:=sn λ _ _=>sn λ _ _=>fp;let l:ls b H Q=A+B:=by simp only[ls,aH,st,A,B,ba,W',E,bv,ite_not];rw[fE (s:=iA b H)]
  let o:0<=dS H Q:=cn _;let t0:=ak (dX a e) (iL t.le 650);rw[l,aT,<-eV];split
  ·rw[O1,eL];exact ak d0 (dX o t0)
  next j=>
   rw[N6];apply O _ d0;by_cases i:N n (55/100)<=dS H Q
   · rw[show Y n^550=N n (55/100) by rw[cW];norm_num]
     exact i.trans (bJ t0)
   let y:Y n^550=N n (-1/10)*Y n^650:=by norm_num[cW,N,<-hN (np h)]
   let o:N n (-1/10)<=A+B:=by
    by_contra! u;exact j ⟨c,iV i,by linarith only[u,e],by linarith only[u,a]⟩
   linarith[L o (iL t.le 650)]
 let g:=aE (s:=C R K (b-1) r) λ Q _=>y Q;rw[<-su,bC,<-bv,aH,<-su] at g;let e:=ep h f m r u;let k:=ex h m f v r;unfold nz at e k;unfold w at g;let hh:=pos h f m a;refine⟨hh,?_⟩;dsimp only[ε];apply eG _ (jE t 1540);let o:2000*Y n^1513<=Y n^1540:=by linarith[ps h 1513 1540,iL t.le 1513]
 linarith[L g (iL t.le 990),e,L k (iL t.le 930),O o hh.le]
end
end AD
open AD Finset Classical in
lemma Admissibility_holds:Admissibility:=by
 apply Filter.Eventually.of_forall;rintro n b x h hx k H M K r _ ⟨G,g⟩ ⟨⟨f,_⟩,_,_,m,_,a⟩ P hp;have⟨p,j,_⟩:=mf hp;subst M;let hm:(n:Ml)-(cC P).card<=iy (x-1)*n:=by let z:=(mf (mf p).1).2.2;rw[cC,dV (bT _),bB,gX (by simpa using gA (fz P))];linarith
 let t:=dp h m;have⟨o,_,u⟩:=fracBound (x-1) (by linarith);let l:(n:Ml)/dn (cC P)<=1/(1-iy (x-1)-1/1000):=by rw[iJ t o];unfold dn;linarith
 refine fn h m f ⟨by linarith,by linarith⟩ a.1 ?_
 rw[<-(mf g).2];exact λ V i=>(mf i).2.1
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156.XX
noncomputable section
abbrev I:=Ml
open Nat renaming cast_lt->Bh,cast_ofNat->Bj,cast_pow->Bm,choose_le_pow_div->Bu,choose_self->Bw,descFactorial_eq_factorial_mul_choose->Bx,descFactorial_pos->Bz,descFactorial_succ->BA,factorial_pos->BB,factorial_two->BC,floor_le->BD,lt_floor_add_one->BF,sub_pos_of_lt->BI
open Real Finset Filter Classical
open OMA.S_erdos_1156 renaming Block->Y,Fam->Ac,Rounded->Ag,Trial->Ak,afterSparse->An,castNN->Av,fromBase->AB,inside->G,matchings->AG,mulL->E,mulR->J,mult_pos->AJ,multiplicity->AK,pwr->AS,retained->AT,sparseTrial->AW
open Finset renaming biUnion_subset->BJ,card_image_of_injective->BS,forall_mem_insert->Ck,image_congr->Cl,image_image->Cm,image_mono->Cn,mem_filter->Z,mem_of_mem_erase->CB,mul_sum->CK,prod_insert->CN,prod_le_prod->CO,prod_mul_distrib->CP,prod_nonneg->CQ,sum_const->De,sum_insert->Dk,sum_le_card_nsmul->Dl,sum_mul->Dp,sum_nonneg->Dq,sum_product->Dr,univ->Du
open Real renaming log->O,exp->N,exp_bound_div_one_sub_of_interval->Dx,exp_le_exp->Dy,exp_log->DA,exp_nat_mul->DB,exp_one_gt_d9->DD,exp_one_lt_d9->DE,exp_sub->DG,le_log_iff_exp_le->DJ,le_sqrt_of_sq_le->DK,log_le_iff_le_exp->DO,log_le_self->DR,tendsto_log_atTop->Ed
open Function renaming Involutive->Ee
open Equiv renaming Perm->Ef
alias Eg:=abs_le
alias Eh:=abs_sum_le_sum_abs
alias Ei:=add_assoc
alias Ek:=add_le_add
alias Ep:=dif_neg
alias Er:=dif_pos
alias Es:=div_eq_inv_mul
alias Ev:=div_le_div_of_nonneg_right
alias Ex:=div_le_one
alias EA:=div_nonneg
alias EE:=if_true
alias EL:=le_rfl
alias EP:=lt_of_le_of_ne
alias ER:=max_eq_left
alias EW:=mul_div_cancel_right₀
alias Fb:=mul_nonpos_of_nonneg_of_nonpos
alias Fc:=mul_one
alias Fd:=mul_one_div
alias Fh:=nonneg_of_mul_nonneg_left
alias Fm:=one_le_div
alias Fp:=one_mul
alias Fq:=pos_of_mul_pos_left
alias Fr:=pos_of_mul_pos_right
alias Fv:=prod_one_add
alias Fy:=sub_add_cancel
alias Fz:=sub_eq_add_neg
alias FA:=sub_le_iff_le_add
alias FD:=sub_nonneg
alias FE:=sub_pos
alias FI:=zero_le_one
lemma zx(n:Mm):aV n^1000=(n:I):=by rw[cW];norm_num[bE]
lemma qL:0<=O 2:=by linarith[gG]
lemma qa{z:I}(h:1<=z)(a b:Mm)(v:a<=b:=by decide):z^a<=z^b:=fT h v
lemma qb(z:I)(n:Mm)(h:0<=z:=by positivity):0<=z^n:=iL h _
lemma qd{z:I}(h:1000<=z):1<=z:=by linarith
lemma qc{n K c:Mm}{r:fB}{P:Ac n}{R:Y n}(h:P∈dF R K c r):(P∈Du∧ev P∧fz P=R∧#P=K∧∀U∈P,1<=#U∧#U<=c)∧∀i∈Icc 1 c,#{U∈P|#U=i}=r i:=by simpa only[dF,kJ,Z] using h
section
variable {n b c M K k j:Mm}{r:fB}{H P:Ac n}{R:Y n}{x:I}
lemma qQ(s:Mn Mm)(p a g:Mm->I)(Z:∀i∈s,0<=p i)
  (X:AntitoneOn a s)(Y:AntitoneOn g s) (one:∑i∈s,p i=1):
  (∑i∈s,p i*a i)*(∑i∈s,p i*g i)<=∑i∈s,p i*g i*a i:=by
 let v:∑i∈s,∑j∈s,
   (p i*g i*a i*p j+p i*(p j*g j*a j) -
    p i*a i*(p j*g j)-p i*g i*(p j*a j))>=0:=by
  apply Dq;intro i hi;apply Dq;intro j hj;let h:0<=(a i-a j)*(g i-g j):=by
   rcases jC i j with t|t
   ·exact ak (FD.2 (X hi hj t)) (FD.2 (Y hi hj t))
   exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (X hj hi t)) (sub_nonpos.2 (Y hj hi t))
  linarith[ak (ak (Z i hi) (Z j hj)) h]
 simp only[bC,aH,<-CK,<-Dp,one,Fp,Fc] at v;linarith
def FK{α:Type}(s:Mn α)(p f:α->I):=∑i∈s,p i*N (f i)
lemma FL{z:I}(W:1<=c)(X:0<z):
  let s:=Icc 1 c;let p:=distSize c z;let f:=λ i:Mm=>(i:I)*O 2
  FK s p (-f)*FK s p f<=2:=by
 intro s p f;let a:=λ i=>N (-f i);let g:=λ i:Mm=>if i<c then 2*z/((i:I)+1) else 0;let Y(i):0<p i:=probPos W X _;let V:∑i∈s,p i=1:=probSum W X;let h:=qQ s p a g (λ i _=>(Y i).le) (by
  intro i hi j hj t;exact Dy.2 (neg_le_neg (J (aB.2 t)
   qL))) (by
  intro i hi j hj t;unfold g;split_ifs
  ·exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Ek (aB.2 t) EL)
  ·omega
  ·positivity
  ·exact EL) V
 let T (w:Mm->I):
   (∑i∈s,p i*g i*w i)+2*p 1*w 0=
    ∑i∈s,p i*N (f i)*w (i-1):=by
  let M:1∈s:=fo.2 ⟨EL,W⟩;rw[<-sum_erase_add _ (λ i=>p i*N (f i)*w (i-1)) M];let S:N (f 1)=2:=by simp[f,DA]
  rw[S,cY (p 1)];congr 1;rw[<-dT (aJ (λ i=>i<c) s) (by
   intro i hi hn;simp[g,show ¬i<c from λ t=>hn (Z.2 ⟨hi,t⟩)])]
  refine sum_bij' (λ i _=>i+1) (λ i _=>i-1) ?_ ?_ ?_ ?_ ?_
  ·intro i hi
   simp only[s,Z,fo,eW] at*;omega
  ·intro i hi
   simp only[s,Z,fo,eW] at*;omega
  ·intros;omega
  ·intro i hi
   have:=(fo.1 (eW.1 hi).2).1;omega
  intro i hi;let R:p i*g i=p (i+1)*N (f (i+1)):=by
   let U:0<g i:=by rw[show g i=_ from aZ (Z.1 hi).2];positivity
   apply log_injOn_pos (lQ (Y i) U) (lQ (Y _) (iB _));rw[fj (Y i).ne' U.ne',fj (Y _).ne' (iB _).ne',nj];unfold g f p;rw[aZ (Z.1 hi).2,ko (by positivity) (by positivity),
    fj (by norm_num) X.ne',nB]
   linarith[logStep W X i]
  rw[R,kA]
 let Q:(∑i∈s,p i*a i)<=1:=by
  refine aM (aE λ i _=>?_) V.le;have:a i<=1:=jH.2 (neg_nonpos.2
   (ak (Av _) qL))
  exact eT (Y i).le this
 let e:=T (λ _=>1);simp only[Fc] at e;let d:=T a;let P:a 0=1:=by simp[a,f]
 let L:(∑i∈s,p i*N (f i)*a (i-1))=2:=by
  calc
   _=∑i∈s,p i*2:=by
    apply aX rfl;intro i hi;let ne:f i+-f (i-1)=O 2:=by unfold f;rw[gX (fo.1 hi).1,kj];ring
    unfold a;rw[aT,<-lB,ne,DA (by norm_num)]
   _=2:=by rw[<-Dp,V,Fp]
 rw[L,P,Fc] at d;change(∑i∈s,p i*a i)*(∑i∈s,p i*N (f i))<=2;rw[<-e,eV];linarith[J Q (show 0<=2*p 1 from by have:=Y 1;positivity)]
lemma FM(h:nK n M K c)(Y:Ag n M K c r){i:Mm}
  (hi:i∈Icc 1 c):(r i:I)<=1.001*expected M K c i:=by
 have⟨_,_,pa,_,_,_,_⟩:=expectedFacts h;let e:=pa i;by_cases a:i=M/K∨i=M/K+1
 ·let Z:=h.big
  have⟨hz,hs⟩:=saddleExists Z h.low h.high;change meanSize c (zeta M K c)=_ at hs;let kp:=h.kp;let j:(c:I)-3<=i:=by
   let u:(M:I)/K<((M/K:Mm):I)+1:=by apply(div_lt_iff₀ kp).2;rw[cY];exact_mod_cast Nat.lt_mul_div_succ M (P6 kp)
   let v:(c:I)<=(M/K:Mm)+3:=by
    exact_mod_cast (show c<=M/K+3 by
     have:c<M/K+4:=by exact_mod_cast (by linarith[h.low]:(c:I)<(M/K:Mm)+4)
     omega)
   rcases a with rfl|rfl<;>push_cast<;>linarith
  let t:=(envelope Z hz (h.low.trans_eq hs.symm) (hs.trans_le h.high)).2 i hi j;let X:0<(c:I):=by linarith
  let w:(c:I)^10<=expected M K c i:=by apply(fD (jE X _) e).1;unfold expected;rw[hL,fj kp.ne' (probPos (by exact_mod_cast (by linarith:(1:I)<=c)) hz i).ne'];push_cast;linarith[h.kl]
  let z:1000*(L n)^4<=expected M K c i:=by
   refine aM ?_ w;rw[show(10:Mm)=6+4 by decide,cr];have:(100:I)^6<=(c:I)^6:=kI (by norm_num) Z _;exact bk (by linarith) (kI (by linarith[h.far]) h.large 4)
    (by positivity) (by positivity)
  let v:=(le_abs_self _).trans ((gD (f:=λ i=>|(r i:I)-expected M K c i|) (λ _ _=>fI _)
   hi).trans Y.2.2.2.2)
  unfold expected at*;linarith
 push Not at a
 rw[Y.2.2.2.1 i hi a.1 a.2];exact aM (BD e.le) (by unfold expected at*;linarith)
def FN(P:Ac n)(f:Mm->I):=∑U∈P,N (f #U)
lemma FO(X:P∈dF R K c r)(f:Mm->I):
  (∑U∈P,f #U)=∑i∈Icc 1 c,r i*f i:=by
 simp only[dF,Z] at X;have⟨X,g⟩:=X;let t:lX card (P:Set (Y n)) ↑(Icc 1 c):=
  λ U hU=>fo.2 ((Z.1 X).2.2.2.2 U hU)
 rw[<-hH t];apply aX rfl;intro i hi;rw[<-g i hi];simp only[<-aD,<-De];exact aX rfl (λ U hU=>bZ f (Z.1 hU).2)
def FP(i:Mm):=(i:I)*O 2
lemma FQ(h:nK n M K c)(Y:Ag n M K c r)
  (X:P∈dF R K c r):
  FN P (-FP)*FN P FP<=2.01*(K:I)^2:=by
 let p:=distSize c (zeta M K c);let W:1<=c:=by exact_mod_cast (by linarith[h.big]:(1:I)<=c)
 let a(f:Mm->I):FN P f<=(1.001*K)*FK (Icc 1 c) p f:=by unfold FN FK;rw[FO X (λ i=>N (f i)),CK];refine aE (λ i hi=>?_);refine(J (FM h Y hi) (iB (f i)).le).trans_eq ?_;unfold expected p;ring
 let d(f:Mm->I):0<=FN P f:=Dq (λ _ _=>(iB _).le);refine(bk (a (-FP)) (a FP) (d _) ((d _).trans (a _))).trans ?_;rw[mul_mul_mul_comm];refine(E (FL W ((saddleExists h.big h.low h.high).1)) (mul_self_nonneg _)).trans ?_;nlinarith[bH (K:I)]
lemma FR(P:Ac n)(f:Mm->I){A:Ac n}(Y:A⊆P){z:I}
  (Z:∑U∈A,f #U=#A*z):
  (#A:I)*N z<=FN P f:=by
 let e:∑U∈A,((f #U-z)+1)*N z<=∑U∈A,N (f #U):=by apply aE;intro U _;refine(J (fg _) (iB z).le).trans_eq ?_;rw[<-lB,Fy]
 rw[<-Dp,aH,bC,Z,De,De,
  aD,aD] at e
 simp only[O1,Fc,ir] at e;exact e.trans (ao Y λ _ _ _=>(iB _).le)
def FS(M K:Mm)(A:Ac n):=
 ((∑U∈A,FP #U)-#A*((M:I)/K*O 2))/K
def FT (K:Mm)(A:Ac n):=(#A:I)/K
lemma zD(h:nK n M K c)(J:Ag n M K c r)(Y:P∈dF R K c r)
  {A:Ac n} (X:A⊆P) (C:0<FT K A) (D:FT K A<1):
  let a:=FT K A;let z:=FS M K A
  z<=a*(1-a)*O (2.01/(a*(1-a)))∧
  -z<=a*O (2.01/a):=by
 intro a z;let b:=1-a;let m:=(M:I)/K*O 2;let kp:=h.kp;let T:0<a:=C;let Q:0<b:=FE.2 D;let B:0<1-a:=Q;let l:(#P:I)=K:=by let Y:=qc Y;rw[Y.1.2.2.2.1]
 let ca:(#A:I)=a*K:=(bI _ kp.ne').symm;let H:(#(P\A):I)=b*K:=by unfold b;rw[dV X,gX (aC X),l,ca];ring
 let s:∑U∈P,FP #U=(K:I)*m:=by rw[FO Y];let t:=bZ (Nat.cast:Mm->I) J.2.1;push_cast at t;unfold FP m;rw[<-aT,gZ _ kp.ne',<-t,Dp];exact aX rfl (λ _ _=>by ring)
 let L:∑U∈A,FP #U=(#A:I)*m+z*K:=by unfold z FS m;rw[bI _ kp.ne'];ring
 let G(U V:Ac n) (u v:I)
   (E:U⊆P)(F:V⊆P)
   (S:(∑W∈U,FP #W)=#U*u)
   (Z:(∑W∈V,FP #W)=#V*v):
   (#U:I)*#V*N (u-v)<=2.01*(K:I)^2:=by
  let e:=FR P (-FP) F (z:=-v) (by
   simp only[Pi.neg_apply,jn,Z,mH])
  let t:=(bk e (FR P FP E S) (by positivity)
   (aM (by positivity) e)).trans (FQ h J Y)
  rw[Fz,lB];linarith
 constructor
 ·let S:(∑W∈A,FP #W)=#A*(m+z/a):=by rw[L,ca];field_simp
  let Z:(∑W∈P\A,FP #W)=#(P\A)*(m-z/b):=by rw[sum_sdiff_eq_sub X,s,L,H,ca];field_simp;unfold b;ring
  let e:=G A (P\A) _ _ X aO S Z;rw[ca,H,show m+z/a-(m-z/b)=z/(a*b) by field_simp;unfold b;ring] at e;rw[cY (a*(1-a)),<-bW (lQ T Q),<-Dy,DA (by positivity),
   dC (lQ T Q)]
  apply eG _ (jE kp 2);change N (z/(a*b))*(a*b)*(K:I)^2<=_;linarith
 ·let Z:(∑W∈A,FP #W)=#A*(m+z/a):=by rw[L,ca];field_simp
  let e:=G P A m _ (Subset.refl _) X (by rw[l,s]) Z;rw[l,ca,show m-(m+z/a)=-z/a by ring] at e;rw[cY a,<-bW T,<-Dy,DA (by positivity),dC T];apply eG _ (jE kp 2);linarith
lemma FU{d:I}(p:0<d)(l:d<=1):(1+d)*O d<=-2*(1-d):=by
 let f:=λ t:I=>O t-2*(t-1)/(1+t);have Z {t:I} (h:0<t):HasDerivAt f (1/t-4/(1+t)^2) t:=by let a:=(hasDerivAt_id' t).sub_const 1;let e:=(hasDerivAt_log h.ne').sub (((a.const_mul 2).div ((hasDerivAt_id' t).const_add 1) (by linarith)));convert e using 1<;>first | rfl | ring
 let m:MonotoneOn f (Set.Ioi 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  ·exact λ _ h=>(Z h).continuousAt.continuousWithinAt
  ·exact λ _ h=>(Z (interior_subset h)).differentiableAt.differentiableWithinAt
  intro t ht;let h:0<t:=interior_subset ht;rw[(Z h).deriv];field_simp;nlinarith[bH (1-t)]
 let u:=m p (by norm_num:(0:I)<1) l;unfold f at u;rw[mY] at u;let v:O d<=2*(d-1)/(1+d):=by linarith
 linarith[(dC (by linarith:0<1+d)).1 v]
lemma qT{a d u:I}(R:0.2925<=a)(Z:0<d)(e:a+d=1)
  (h:u<=0.02)(T:u<=1.06*d):
  a*u+a*d*O (2.01/(a*d))/2+d*O d<=-0.003*a*d:=by
 let X:0<a:=by linarith
 let S:d<=1:=by linarith
 let W:(1+d)*O d<=-2*a:=by linarith[FU Z S]
 rw[<-div_div,ko (by positivity) Z.ne'];let V(s:I) (p:2.01<=N s*a):O (2.01/a)<=s:=
  (DO (by positivity)).2 ((bW X).2 p)
 let c(w:I) (g:O (2.01/a)<=w) (z:2*u+w*d<=1.994*d):
   a*u+a*d*(O (2.01/a)-O d)/2+d*O d<=-0.003*a*d:=by
  linarith[E z X.le,E g (ak X.le Z.le),E W Z.le,
   bZ (λ x=>x*d*O d) e]
 let Q:=DD;let U:=DE;let Y(w:I) (z:0<=w-1) (r:2.01<=7.38*(w-1)*a):O (2.01/a)<=w:=by
  apply V;let e:7.38<=N 1*N 1:=by nlinarith
  let y:w-1<=N (w-2):=by linarith[fg (w-2)]
  refine r.trans ((bk (bk e y z (by positivity)) EL X.le (by positivity)).trans_eq ?_);rw[<-lB,<-lB,show 1+1+(w-2)=w by ring]
 by_cases h₀:0.68<=d
 ·exact c 1.932 (Y _ (by norm_num) (by linarith)) (by linarith)
 by_cases h₁:0.4<=d
 ·exact c 1.88 (Y _ (by norm_num) (by linarith)) (by linarith)
 by_cases h₂:0.08<=d
 ·exact c 1.49 (Y _ (by norm_num) (by linarith)) (by linarith)
 let g:O (2.01/a)<=0.81:=by
  refine V _ ?_;rw[show(0.81:I)=1+(-0.19) by norm_num,lB];let l:0.81<=N (-0.19):=by linarith[fg (-0.19)]
  let t:2.2<=N 1*N (-0.19):=by nlinarith
  linarith[bk t (by linarith:0.92<=a) (by norm_num) (by positivity)]
 by_cases h₃:0.04<=d
 ·exact c _ g (by linarith)
 let z:O d<=-3:=by
  rw[DO Z,nh,<-eZ,dC (by positivity),
   show(3:I)=1+1+1 by norm_num,lB,lB]
  let v:N 1*N 1*N 1<=21:=by let w:=kI (iB 1).le U.le 3;linarith
  nlinarith
 let i:(1+d)*O d<=-3*a:=by nlinarith
 linarith[E T X.le,E g (ak X.le Z.le),E i Z.le,
  bZ (λ x=>x*d*O d) e,lQ X Z]
lemma FV(h:nK n M K c)(T:Ag n M K c r)(Z:P∈dF R K c r)
  {A:Ac n} (W:A⊆P) (X:0<FT K A) (Y:FT K A<1)
  {v:I} (V:v<=0.02) (S:v<=1.06*(1-FT K A))
  (Q:v+((c:I)-(M:I)/K)*O 2/2<=0.825):
  let a:=FT K A
  a*v+FS M K A/2+(1-a)*O (1-a)<=-0.003*a*(1-a):=by
 intro a;let p:0<a:=X;let q:0<1-a:=FE.2 Y;by_cases t:0.2925<=a
 ·linarith[qT t q (by ring) V S,(zD h T Z W X Y).1]
 let w:FS M K A<=a*((c:I)-(M:I)/K)*O 2:=by
  let u:(∑U∈A,FP #U)<=(#A:I)*((c:I)*O 2):=by rw[<-aD,<-De];apply aE;intro U hU;let Z:=qc Z;exact J (aB.2 (Z.1.2.2.2.2 U (W hU)).2) qL
  unfold FS a FT
  conv_rhs=>rw[du,du]
  rw[div_le_div_iff_of_pos_right h.kp];linarith
 let z:O (1-a)<=-(2*a)/(1+(1-a)):=by apply(dC (by linarith)).2;linarith[FU q (by linarith)]
 let g:- (2*a)/(1+(1-a))*(1-a)<=-0.828*a:=by rw[du,bW (by linarith)];nlinarith[ak p.le (by linarith:0<=0.2925-a)]
 linarith[E Q p.le,(J z q.le).trans g,bH a]
lemma FW(h:nK n M K c)(Y:Ag n M K c r)(X:P∈dF R K c r)
  {A:Ac n} (V:A⊆P) (Z:0<FT K A) (W:FT K A<=0.021):
  let a:=FT K A
  a*(O a+1.3)-FS M K A/2<=0.04*a*O a:=by
 intro a;let p:0<a:=Z;let q:a<=0.021:=W;let v:=(zD h Y X V Z (by linarith)).2;change -FS M K A<=a*O (2.01/a) at v;rw[ko (by norm_num) p.ne'] at v;let w:O 2.01<=0.72:=by let z:=cX (by norm_num:(0:I)<2.01/2);rw[ko (by norm_num) (by norm_num)] at z;linarith[hI]
 let u:O a<=-3.7:=by
  rw[DO p,nh,<-eZ,dC (by positivity)];let t:N 4<=55:=by rw[show(4:I)=↑(4:Mm)*(1:I) by norm_num,DB];exact(kI (iB 1).le DE.le 4).trans (by norm_num)
  let g:1.3<=N 0.3:=by linarith[fg 0.3]
  let y:N 3.7*1.3<=55:=by refine(E g (iB _).le).trans ?_;rw[<-lB,show(3.7:I)+0.3=4 by norm_num];exact t
  nlinarith[J q (iB 3.7).le]
 linarith[E w p.le,E u p.le]
lemma FX(u:mI b k H j r){A:Ac n}(X:A∈AG H j):(cC A).card=n-b*j:=by
  have⟨s,y,w⟩:=Z.1 X;rw[cC,dV (bT _),bB,fz,
   iC (show(A:Set (Y n)).PairwiseDisjoint id from w)]
  have e:=aX (s₁:=A) (f:=λ U=>(id U).card) (g:=λ _=>b) rfl
   λ U hU=>(u.2.2.1.1.2.1 _ (gw.1 s hU)).1
  rw[e];simp[y,cY]
variable {Q D:Ac n}{U V W:Y n}
def FY(W:Y n)(P:Ac n):=∃U∈P,W⊆U
def FZ(Q D:Ac n):=∀W∈D,FY W Q
def Ga(P:Ac n)(R:Y n):Ac n:=
 Du.filter λ W=>2<=#W∧W⊆R∧FY W P
def large(W:Y n):I:=
 if 3*L n<=2*(#W:I) then (#W:I) else 0
def Gb(P:Ac n)(R:Y n)(t:I):=
 (Ga P R).powerset.filter λ D=>ev D∧∑W∈D,large W<=t
def Gc(p:Y n×Y n):=p.1∩p.2
def Gd(P Q:Ac n):=(P×ˢQ).filter λ p=>2<=#(Gc p)
def Ge(P Q:Ac n):=(Gd P Q).image Gc
lemma Gf(p:ev P)(q:ev Q):
  ((P×ˢQ):Set (Y n×Y n)).PairwiseDisjoint Gc:=by
 rintro⟨U,V⟩ h ⟨W,X⟩ j ne;have⟨u,v⟩:=gJ.1 h;have⟨w,x⟩:=gJ.1 j;by_cases e:U=W
 ·subst W
  exact(q v x (by aesop)).mono cO cO
 exact(p u w e).mono aN aN
lemma Gg(p:ev P)(q:ev Q):
  ev (Ge P Q)∧gr Gc (Gd P Q:Set (Y n×Y n)):=by
 let a:=Gf p q;constructor
 ·intro U h V l ne
  obtain⟨i,hi,rfl⟩:=bG.1 h;obtain⟨j,hj,rfl⟩:=bG.1 l;exact a (Z.1 hi).1 (Z.1 hj).1 (λ e=>ne (bZ _ e))
 intro i hi j hj e;have⟨v,w⟩:=Z.1 hi;by_contra h;let u:=a v (Z.1 hj).1 h;change M8 (Gc i) (Gc j) at u;rw[<-e,disjoint_self] at u;let z:Gc i=∅:=u;simp[z] at w
lemma Gh(h:fz Q=R):
  Ge P Q⊆Ga P R∧FZ Q (Ge P Q):=by
 let w(W) (Y:W∈Ge P Q):2<=#W∧FY W P∧FY W Q:=by obtain⟨⟨U,V⟩,e,rfl⟩:=bG.1 Y;have⟨v,k⟩:=Z.1 e;have⟨u,t⟩:=gJ.1 v;exact⟨k,⟨U,u,aN⟩,⟨V,t,cO⟩⟩
 refine⟨?_,λ W Y=>(w W Y).2.2⟩;intro W Y;have⟨a,b,V,v,s⟩:=w W Y;exact Z.2 ⟨hR _,a,h▸λ i hi=>bN.2 ⟨V,v,s hi⟩,b⟩
lemma Gi(p:ev P)(q:ev Q)(s:D⊆Ge P Q):
  (∑W∈D,large W)<=cores P Q:=by refine(ao s (λ _ _ _=>by unfold large;split<;>positivity)).trans ?_;unfold Ge;rw[gV (Gg p q).2];exact ao (aJ _ _) (λ _ _ _=>by unfold large;split<;>positivity)
lemma Gj(p:ev P)(q:ev Q):
  dS P Q=∑i∈P×ˢQ,d #(Gc i):=by
 let Z:G P∩G Q=(P×ˢQ).biUnion (λ i=>aI (Gc i)):=by
  ext W;simp only[aR,G,bN,aI,ah,gJ,Gc,gK];constructor
  ·rintro⟨⟨U,u,f,e⟩,⟨V,v,g,_⟩⟩
   exact⟨(U,V),⟨u,v⟩,⟨f,g⟩,e⟩
  rintro⟨⟨U,V⟩,⟨u,v⟩,⟨f,g⟩,e⟩;exact⟨⟨U,u,f,e⟩,⟨V,v,g,e⟩⟩
 unfold dS;rw[Z,iC,fu]
 ·simp[aI,d]
 intro i hi j hj ne;apply bg.2;intro W u v;have⟨f,e⟩:=ah.1 u;have⟨a,t⟩:=cZ.1 (by omega:0<#W);exact bg.1 (Gf p q hi hj ne) (f t) ((ah.1 v).1 t)
def Gk(c:Mm)(x y:I)(W:Y n):=
 d #W*x+(if 3*c<4*#W then (1:I) else 0)*y
lemma Gl(p:ev P)(q:ev Q)(X:2<=c)(x y:I):
  dS P Q*x+bigJ c P Q*y=∑W∈Ge P Q,Gk c x y W:=by
 unfold Ge bigJ;rw[Gj p q,L7,gV (Gg p q).2,Dp,Dp,<-aH]
 symm
 trans ∑i∈P×ˢQ,Gk c x y (Gc i)
 ·refine dT (f:=λ i=>Gk c x y (Gc i)) (aJ (λ i=>2<=#(Gc i)) (P×ˢQ)) ?_
  intro i hi hn;let t:#(Gc i)<2:=jI (λ e=>hn (Z.2 ⟨hi,e⟩));let Y:d #(Gc i)=0:=by simp[d,iW t]
  let j:¬3*c<4*#(Gc i):=by omega
  unfold Gk;rw[Y,bA j];ring
 refine aX rfl λ i _=>?_;unfold Gk Gc;split_ifs<;>rfl
def Gm(u:Y n->I)(D:Ac n):=∏W∈D,u W
lemma qW(p:ev P)(q:ev Q)(Z:2<=c)(x y:I):
  N (dS P Q*x+bigJ c P Q*y)=
   ∑D∈(Ge P Q).powerset,Gm (λ W=>N (Gk c x y W)-1) D:=by rw[Gl p q Z,my];unfold Gm;simpa using(Fv (s:=Ge P Q) (f:=λ W=>N (Gk c x y W)-1))
variable {Ω:Mn (Ac n)}{w:Ac n->I}{u:Y n->I}{t y Z0:I}
def charge(Ω:Mn (Ac n))(w:Ac n->I)(u:Y n->I)(D:Ac n):=
 Gm u D*∑Q∈Ω with FZ Q D,w Q
lemma Gn(p:ev P)(q:∀Q∈Ω,ev Q∧fz Q=R)
  (h:∀Q∈Ω,0<=w Q) (j:∀W,0<=u W):
  (∑Q∈Ω with cores P Q<=t,w Q*∑D∈(Ge P Q).powerset,Gm u D)<=
  ∑D∈Gb P R t,charge Ω w u D:=by
 let f:=λ Q D=>if FZ Q D then w Q*Gm u D else 0;let X(Q) (Y:Q∈Ω) (D:Ac n):0<=f Q D:=by
  unfold f;split
  ·exact ak (h Q Y) (CQ (λ W _=>j W))
  exact EL
 calc
  _<=∑Q∈Ω,∑D∈Gb P R t,f Q D:=by
   refine aM (aE ?_) (ao
    (aJ (λ Q=>cores P Q<=t) Ω) (λ Q Y _=>Dq (λ D _=>X Q Y D)))
   intro Q Y;have⟨v,z⟩:=Z.1 Y;have⟨l,r⟩:=q Q v;have⟨a,b⟩:=Gh (P:=P) r;let sub:(Ge P Q).powerset⊆Gb P R t:=by
    intro D d;let s:=gw.1 d;exact Z.2 ⟨gw.2 (s.trans a),
     λ _ u _ w ne=>(Gg p l).1 (s u) (s w) ne,(Gi p l s).trans z⟩
   rw[CK];refine aM (gN (aX rfl ?_))
    (ao sub (λ D _ _=>X Q v D))
   intro D hD;exact(aZ (show FZ Q D from λ W hW=>b W (gw.1 hD hW))).symm
  _=_:=by rw[fE];refine aX rfl (λ D _=>?_);simp only[f,charge,<-bv,<-Dp,cY (Gm u D)]
def Gp(D:Ac n):=∑W∈D,#W
def Gq(P:Ac n)(R:Y n)(t:I)(Ω:Mn (Ac n))
  (w:Ac n->I) (u:Y n->I)(Z0:I):=
 ∃(l:Mm) (a:Y n->I) (z:I),0<=z∧(∀W,0<=a W)∧
  z*N (∑W∈Ga P R,a W)<=1.005*Z0∧
  (∀D∈Gb P R t,Gp D<=l->charge Ω w u D<=z*Gm a D)∧
  (∑D∈Gb P R t with l<Gp D,charge Ω w u D)<=0.005*Z0
lemma total(b:Gq P R t Ω w u Z0):
  (∑D∈Gb P R t,charge Ω w u D)<=(1+ε)*Z0:=by
 have⟨l,a,z,p,d,v,g,e⟩:=b;let s:((Gb P R t).filter λ D=>Gp D<=l)⊆(Ga P R).powerset:=
  (aJ _ _).trans (aJ _ _)
 let h:(∑D∈Gb P R t with Gp D<=l,charge Ω w u D)<=1.005*Z0:=by
  refine(aE (λ D hD=>g D (Z.1 hD).1 (Z.1 hD).2)).trans ?_;rw[<-CK];refine aM (E ?_ p) v;refine(ao s
   (λ D _ _=>CQ (λ W _=>d W))).trans ?_
  rw[<-Fv,my];exact CO (λ i _=>dX FI (d i))
   (λ i _=>by rw[kV];exact fg _)
 rw[<-gi (Gb P R t) (λ D=>Gp D<=l)];simp only[not_le];unfold ε;linarith
def Gr(T:Ak n)(i:gS n)(A:Ac n)(c:Mm)(x y:I)(Q:Ac n):=
 T.raw (A,Q)*T.farCost i (A,Q)/N (dS i.2 Q*x+bigJ c i.2 Q*y)
def Gs(T:Ak n)(E0:Mn (Ac n))(K c:Mm)(r:fB)
  (ok:Ac n->Prop)(t x y:I):=
 ∀i∈T.C,∀A∈E0,Gq i.2 (cC A) t ((dF (cC A) K c r).filter ok)
  (Gr T i A c x y) (λ W=>N (Gk c x y W)-1) (T.norm/#E0)
variable {E0:Mn (Ac n)}{T:Ak n}{ok:Ac n->Prop}
lemma Gu(f:gS n->I)
  (h:∀A∈E0,(∑Q∈dF (cC A) K c r with ok Q,f (A,Q))<=Z0):
  (∑i∈lZ E0 K c r ok,f i)<=#E0*Z0:=by
 let C:=lZ E0 K c r ok;let Y:lX Prod.fst (C:Set (gS n)) ↑E0:=λ _ hi=>(Z.1 hi).2.1;rw[<-hH Y,<-aD,<-De];refine aE λ A hA=>?_;let e:C.filter (λ i=>i.1=A)={A}×ˢ((dF (cC A) K c r).filter ok):=by ext ⟨p,q⟩;simp[C,lZ];grind
 rw[e,Dr,sum_singleton];exact h A hA
lemma Gv(h:Gs T E0 K c r ok t x y)
  (U:T.C=lZ E0 K c r ok) (R:∀i j,T.near i j↔t<cores i.2 j.2)
  (p:∀i,0<=T.raw i) (M:∀i j,0<=T.farCost i j)
  (b:(∑i∈T.C,T.raw i)<=T.norm) (O:2<=c) (H:0<=x)(L:0<=y):
  T.FarSum:=by
 let e:(1+ε)*T.norm^2=T.norm*((1+ε)*T.norm):=by ring
 let a:0<=1+ε:=by norm_num[ε]
 unfold Ak.FarSum;rw[e];refine aM ?_ (J b (ak a ((Dq (s:=T.C) (λ i _=>p i)).trans b)));rw[Dp];apply aE;intro i hi;let S:ev i.2:=by rw[U] at hi;simp only[lZ,dF,kJ,Z] at hi;exact hi.2.2.1.1.2.1
 let ne:(0:I)<#E0:=eJ.2 (cZ.2
  ⟨i.1,(Z.1 (U▸hi:i∈lZ E0 K c r ok)).2.1⟩)
 simp only[aT,<-CK];apply E _ (p i);let le:(1+ε)*T.norm=#E0*((1+ε)*(T.norm/#E0)):=by field_simp
 rw[bv,U,le];apply Gu;intro A hA;let Ω:=(dF (cC A) K c r).filter ok;let X(Q) (V:Q∈Ω):ev Q∧fz Q=cC A:=by simp only[Ω,dF,kJ,Z] at V;exact⟨V.1.1.2.1,V.1.1.2.2.1⟩
 let u(W:Y n):0<=N (Gk c x y W)-1:=by apply FD.2;rw[nx];unfold Gk d;split<;>positivity
 refine aM ?_ ((Gn S X (w:=Gr T i A c x y)
  (λ Q _=>EA (ak (p _) (M _ _)) (iB _).le) u).trans (total (h i hi A hA)))
 simp only[R,not_lt];rw[<-bv];exact gN (aX rfl λ Q V=>by
  rw[<-qW S (X Q (Z.1 V).1).1 O x y,Gr,
   bI _ (iB _).ne'])
lemma Gw(b:Mm)(H P:Ac n):0<=iF b H P:=by
 unfold iF;split
 ·exact CQ λ _ _=>by split<;>positivity
 exact EL
lemma qt(b:Mm)(H:Ac n)(K:Mm)(r:fB)(R:Y n):
  0<=lY b H K r R:=
 EA (Dq λ _ _=>Gw ..) (Av _)
lemma Gx(z:I)(p:0<=z)(Y:#R=M)
  (Z:Ag n M K (b-1) r):
  (∑Q∈dF R K (b-1) r with iU b H Q,
   z*iF b H Q/lY b H K r R)<=AK M (b-1) r*z:=by
 let D:=dF R K (b-1) r;let w:=iF b H;let e:(#D:I)=AK M (b-1) r:=by rw[<-Y];exact(L40_s2 Z.1 (Z.2.1.trans Y.symm)).1
 refine(ao (aJ _ D)
  (λ Q _ _=>EA (ak p (Gw _ _ _)) (qt ..))).trans ?_
 rw[<-lS,<-CK];rcases (qt b H K r R).eq_or_lt with l|l
 ·rw[<-l,div_zero]
  exact ak (AJ ..).le p
 apply(bW l).2;rw[<-e];let d:0<(#D:I):=e.symm▸AJ ..;change z*(∑Q∈D,w Q)<=(#D:I)*z*((∑Q∈D,w Q)/#D);rw[cY (#D:I),aT,gZ _ d.ne']
def Gy(P Q:Ac n):=Q.filter λ U=>¬FY U P
lemma Gz(H P Q:Ac n):
  (G Q∩G H)\G P⊆(Gy P Q).biUnion
   (λ U=>aI U∩G H):=by
 intro W h;have⟨k,t⟩:=ag.1 h;have⟨a,b⟩:=aR.1 k;have⟨U,y,z⟩:=bN.1 a;refine bN.2 ⟨U,Z.2 ⟨y,?_⟩,aR.2 ⟨z,b⟩⟩;rintro⟨V,u,s⟩;exact t (bN.2 ⟨V,u,ah.2
  ⟨(ah.1 z).1.trans s,(ah.1 z).2⟩⟩)
lemma GA(q:nN H Q):
  (#(G Q):I)<=#(extra H P Q)+dS P Q+4*#(Gy P Q):=by
 let b:#((G Q∩G H)\G P)<= #(Gy P Q)*4:=by
  refine((aC (Gz H P Q)).trans ek).trans ?_;simpa using aE (s:=Gy P Q) (f:=λ U=>(aI U∩G H).card)
   (g:=λ _=>4) (λ U h=>q U (Z.1 h).1)
 let e:G Q⊆extra H P Q∪(G P∩G Q)∪
   ((G Q∩G H)\G P):=by
  intro W w;by_cases u:W∈G P
  ·exact dG _ (cF _ (aR.2 ⟨u,w⟩))
  by_cases v:W∈G H
  ·exact cF _ (ag.2 ⟨aR.2 ⟨w,v⟩,u⟩)
  exact dG _ (dG _ (ag.2
   ⟨w,λ t=>(bF.1 t).elim u v⟩))
 let a:=(aC e).trans ((dK ..).trans (kD
  (dK ..) b))
 unfold dS;rw[cY (4:I)];exact_mod_cast a
lemma GB(h:Q∈dF R K c r):
  (#(G Q):I)=dD c r:=by
 let p:=(qc h).1.2.1;rw[G,iC,fu,dD,<-FO h d]
 ·simp[aI,d]
 intro U u V v ne;apply bg.2;intro W a b;have⟨f,e⟩:=ah.1 a;have⟨i,l⟩:=cZ.1 (by omega:0<#W);exact bg.1 (p u v ne) (f l) ((ah.1 b).1 l)
lemma GC(h:gR H P):nN H P:=by
 intro U u;let e:aI U∩G H=∅:=by
  apply kK;intro W w;have⟨p,v⟩:=aR.1 w;have⟨V,y,z⟩:=bN.1 v;let a:V∈kY H V:=Z.2 ⟨y,Relation.ReflTransGen.refl⟩;let b:W⊆U∩fz (kY H V):=
   subset_inter (ah.1 p).1 λ i hi=>
    bN.2 ⟨V,a,(ah.1 z).1 hi⟩
  let t:=(aC b).trans ((h U u).2 V y);rw[(ah.1 p).2] at t;omega
 simp[e]
lemma GD(Y:route n b x k H T):∀i∈T.C,nN H i.2∧ev i.2:=by
 rcases Y.2.2.2 with ⟨_,j,r,u,rfl⟩ | ⟨_,M,K,r,u,rfl⟩
 ·intro i hi
  change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at hi;simp only[lZ,dF,kJ,Z] at hi;exact⟨GC hi.2.2.2,hi.2.2.1.1.2.1⟩
 intro i hi;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at hi;simp only[lZ,dF,kJ,Z] at hi;exact⟨hi.2.2.2.1,hi.2.2.1.1.2.1⟩
def GF(P Q:Ac n):=
 N (((∑i∈P×ˢQ,d #(Gc i))+
  4*#(Gy P Q)-#(G Q))*O 2)
lemma GG(ht:route n b x k H T)
  (h:∀i∈T.C,(∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap):
  T.CloseSum H:=by
 intro i hi;refine aM (aE ?_) (h i hi);intro j hj;have⟨q,dq⟩:=GD ht _ (Z.1 hj).1;let l:=GA (P:=i.2) q;unfold GF AS;rw[<-Gj (GD ht i hi).2 dq,eZ,<-DA (by norm_num:(0:I)<2),
<-DB,<-nh,nj,Dy,<-jP]
 apply J _ qL;linarith
def qH(b:Mm)(H P:Ac n):=H.filter λ W=>68*b<=100*#(W\cC P)∧∀V∈P,¬W⊆V
lemma GH(R:2<=b)(p:ev P)(v:U∈nF b H)(a:¬FY U P):
  ∃W∈H,W⊆U∧¬FY W P:=by
 rcases bF.1 v with t|t
 ·exact⟨U,t,Subset.refl _,a⟩
 have⟨l,k⟩:=(Z.1 t).2;by_contra! h;have⟨i,hi⟩:=cZ.1 (by omega:0<#U);let T (j) (S:j∈U):∃V∈P,i∈V∧j∈V:=by let z:=iH hi (dJ.2 S);let y:#({i,j}:Y n)<=b:=(card_insert_le ..).trans (by rw[gj];omega);have⟨W,r,s,e⟩:=exists_subsuperset_card_eq z y (by omega);have⟨V,u,w⟩:=h W (k (ah.2 ⟨s,e⟩)) s;exact⟨V,u,w (r (by simp)),w (r (by simp))⟩
 have⟨V,u,w,_⟩:=T i hi;apply a;refine⟨V,u,?_⟩;intro j S;have⟨X,x,t,y⟩:=T j S;rwa[show V=X by by_contra ne;exact bg.1 (p u x ne) w t]
lemma GI(S:2<=b)(T:∀W∈H,#W=b)
  (p:ev P) (q:ev Q)(s:Q⊆nF b H):
  0.32*b*(#(Gy P Q)-#(qH b H P):I)<=#(fz Q\fz P):=by
 let A:=Gy P Q;let X:=qH b H P;let f:=λ U:Y n=>X.filter λ W=>W⊆U;let sub:A⊆Q:=aJ ..;let e:(∑U∈A,#(f U))<=#X:=by
  rw[<-iC]
  ·exact aC (BJ.2 λ _ _=>aJ ..)
  intro U u V v ne;apply bg.2;intro W w z;let k:=T W (Z.1 (Z.1 w).1).1;have⟨i,r⟩:=cZ.1 (by omega:0<#W);exact bg.1 (q (sub u) (sub v) ne)
   ((Z.1 w).2 r) ((Z.1 z).2 r)
 let d:(∑U∈A,#(U\fz P))<=#(fz Q\fz P):=by
  rw[<-iC]
  ·apply aC
   intro i h;have⟨U,u,y⟩:=bN.1 h;have⟨w,z⟩:=ag.1 y;exact ag.2 ⟨bN.2 ⟨U,sub u,w⟩,z⟩
  exact λ _ u _ v ne=>(q (sub u) (sub v) ne).mono aO aO
 let h(U) (u:U∈A):32*b<=100*#(U\fz P)+32*b*#(f U):=by
  have⟨W,w,j,k⟩:=GH S p (s (sub u)) (Z.1 u).2;by_cases g:68*b<=100*#(W\cC P)
  ·let z:W∈f U:=Z.2 ⟨Z.2 ⟨w,g,
    λ V v a=>k ⟨V,v,a⟩⟩,j⟩
   exact le_add_left (Nat.le_mul_of_pos_right _ (cZ.2 ⟨_,z⟩))
  let y:W\cC P=W∩fz P:=by ext i;simp[cC]
  rw[y] at g;let t:=aC (dk j (Subset.refl (fz P)));rw[kH,T W w,cU] at t;omega
 let a:=aE h;rw[De,smul_eq_mul,aH,<-CK,<-CK] at a;let z:=(aB (α:=I)).2 (a.trans (kD (eI _ d) (eI _ e)));push_cast at z;unfold A X at z;linarith
lemma GJ(X:2000<=b)(p:regular n b H)(a:P⊆H):qH b H P=∅:=by
 apply kK;intro W w;have⟨v,g,r⟩:=Z.1 w;let s:W\cC P⊆(kY H W).biUnion (λ V=>if W=V then ∅ else W∩V):=by
  intro i hi;have⟨u,z⟩:=ag.1 hi;let j:i∈fz P:=by simpa[cC] using z
  have⟨V,y,k⟩:=bN.1 j;let Y:W≠V:=λ h=>r V y h.subset;let l:V∈kY H W:=Z.2 ⟨a y,Relation.ReflTransGen.single
   ⟨v,a y,λ h=>bg.1 h u k⟩⟩
  exact bN.2 ⟨V,l,by rw[bA Y];exact aR.2 ⟨u,k⟩⟩
 let m:#(W\cC P)<=1100:=by refine((aC s).trans ek).trans (aM ?_ (p.2.1 W v).2);rw[show(kY H W).card=∑_V∈kY H W,(1:Mm) by simp];exact aE (λ V j=>by split;simp;exact p.2.2 W v V (Z.1 j).1 (by assumption))
 omega
lemma GK(h:bs n b x)(t:route n b x k H T){i j:gS n}
    (X:i∈T.C)(Y:j∈T.C):
    0.32*b*(#(Gy i.1 j.1)-bE n (6/100))<=#(fz j.1\fz i.1):=by
 obtain⟨hb,_,⟨G0,g⟩,t⟩:=t;let V(W) (w:W∈H):#W=b:=by rw[<-show dW b G0=H from(Z.1 g).2] at w;exact(Z.1 w).2.1
 suffices ev i.1∧ev j.1∧j.1⊆nF b H∧(#(qH b H i.1):I)<=bE n (6/100) by
  have⟨p,q,s,r⟩:=this;exact(E (iG r _) (by positivity)).trans (GI hb V p q s)
 rcases t with ⟨_,l,r,p,rfl⟩|⟨_,M,K,r,p,rfl⟩
 · let m(a:gS n) (z:a∈(AW b k H l r).C):a.1⊆H∧ev a.1:=by change a∈lZ (AG H l) (k-l) (b-1) r (gR H) at z;have⟨u,_,d⟩:=Z.1 (Z.1 z).2.1;exact⟨gw.1 u,d⟩
   let v:2000<=b:=by exact_mod_cast (by linarith[h.bL.1,(dN h.big).1]:(2000:I)<=b)
   refine⟨(m i X).2,(m j Y).2,(m j Y).1.trans fK,?_⟩;rw[GJ v p.2.2.1.1 (m i X).1,dY,gE];unfold bE;positivity
 let m(a:gS n) (z:a∈(dA b k (x-1) H M K r).C):a.1∈chosen b k (x-1) H:=by change a∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at z;exact(Z.1 (Z.1 z).2.1).1
 have⟨u,g⟩:=Z.1 (m i X);have⟨v,_⟩:=Z.1 (m j Y);refine⟨(Z.1 u).2.1,(Z.1 v).2.1,gw.1 (Z.1 v).1,?_⟩;refine aM (aB.2 (aC ?_)) g.2;intro W w;simpa only[qH,Z] using w
def GM(b k:Mm)(H:Ac n)(j:Mm)(r:fB):=
 let c:=b-1;let M:=n-b*j
 Gs (AW b k H j r) (AG H j) (k-j) c r (gR H)
  ((1-N (-1000000))*M) (O 2+2*dD c r/d n)
  (2*((r c:I)/nu #(cC H) c)+2*n/AS c)
def GN(b k:Mm)(y:I)(H:Ac n)(M K:Mm)(r:fB):=
 Gs (dA b k y H M K r) (AT b k y H M K) K (b-1) r (iU b H)
  (98/100*(M:I)) (O 2+bE n (-45/100)) 0
lemma GO(u:mI b k H j r):
  let T:=AW b k H j r
  (∑i∈T.C,T.raw i)<=T.norm:=by unfold AW;dsimp only;rw[aT];apply Gu;intro A hA;let l:=FX u hA;rw[De,aD];apply J _ (iB _).le;let h:=u.2.2.2.2.2.2.1;refine(aB.2 (jG ..)).trans_eq ?_;rw[<-l];exact(L40_s2 h.1 (h.2.1.trans l.symm)).1
lemma GP(u:fQ b k y H M K r):
  let T:=dA b k y H M K r
  (∑i∈T.C,T.raw i)<=T.norm:=by unfold dA;dsimp only;rw[aT];apply Gu;intro A hA;exact Gx _ (iB _).le (Z.1 hA).2.1 u.2.2.2.2.2.1
lemma GQ(Z:2<=b-1)(u:mI b k H j r)
  (z:GM b k H j r):(AW b k H j r).FarSum:=by
 unfold GM at z;dsimp only at z;refine Gv z rfl (λ _ _=>Iff.rfl)
  (λ _=>(iB _).le) (λ _ _=>(iB _).le) (GO u) Z ?_ ?_
 ·let l:0<=O 2:=qL
  let e:=(fR u.2.2.2.2.2.2.1 (by omega)).2.2.1;unfold d;positivity
 unfold nu d AS;positivity
lemma GR(Z:2<=b-1)(u:fQ b k y H M K r)
  (z:GN b k y H M K r):(dA b k y H M K r).FarSum:=by
 refine Gv z rfl (λ _ _=>Iff.rfl)
  (λ _=>EA (ak (iB _).le (Gw ..)) (qt ..))
  (λ _ _=>(iB _).le) (GP u) Z ?_ EL
 let l:0<=O 2:=qL;unfold bE;positivity
def rB:=Reg λ n b x=>∀k (H:Ac n),kU n k->
 (dE b H).Nonempty->
 (x<=996/1000->∀j r,mI b k H j r->GM b k H j r)∧
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->GN b k (x-1) H M K r)
def uH:=Each λ _ _ _ T=>∀i∈T.C,(∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap
lemma yA(h:rB)(z:uH):Overlaps:=by
 filter_upwards[h,z] with n a w;intro b x p k H T t;refine⟨?_,GG t (w b x p k H T t)⟩;let Z:2<=b-1:=by
  let y:(3:I)<=b:=by linarith[p.bL.1,(dN p.big).1]
  have:3<=b:=by exact_mod_cast y
  omega
 let v:=a b x p k H t.2.1 t.2.2.1;rcases t.2.2.2 with ⟨l,j,r,u,rfl⟩|⟨l,M,K,r,u,rfl⟩
 ·exact GQ Z u (v.1 l _ _ u)
 exact GR Z u (v.2 l _ _ _ u)
end
namespace XR
section
variable {α β γ:Type}{s:Mn α}{f:α->I}
def qC(s:Mn α)(f:α->I):=1<∑i∈s,N (f i)
lemma qC.get(h:qC s f):s.Nonempty:=by by_contra! z;norm_num[qC,z] at h
lemma qC.pay(h:qC s f)(a:α->β)(B:Mn β)(l:β->I)(d:I)
 (m:∀i∈s,a i∈B) (z:(∑v∈B,N (-l v))<=N d):
 ∃t⊆s,(∀i∈t,∀j∈t,a i=a j)∧qC t λ i=>f i+(d+l (a i)):=by
 by_contra! p;apply h.not_ge;rw[<-hH (show lX a s B from λ _=>m _)];refine aM (b:=∑v∈B,N (-l v)*N (-d)) (aE ?_) ?_
 ·intro v hv
  let b:=p (s.filter λ i=>a i=v) (aJ ..)
   λ i u j w=>(Z.1 u).2.trans (Z.1 w).2.symm
  unfold qC at b;rw[<-lB,show -l v+ -d= -(d+l v) by ring,nh,<-eZ,dC (iB _),Dp];refine aM (gN (aX rfl ?_)) (not_lt.1 b);intro i u;simp only[<-lB,(Z.1 u).2]
 rw[<-Dp,nh,<-es,Ex (iB _)];exact z
lemma qC.many(h:qC s f)(a:α->γ->β)(V:Mn γ)(B:γ->Mn β)
 (l:γ->β->I)(d:γ->I) (m:∀i∈s,∀v∈V,a i v∈B v)
 (z:∀v∈V,(∑w∈B v,N (-l v w))<=N (d v)):
 ∃t⊆s,(∀i∈t,∀j∈t,∀v∈V,a i v=a j v)∧
 qC t λ i=>f i+∑v∈V,(d v+l v (a i v)):=by
 induction V using dH generalizing s f with
 | empty=>exact⟨s,Subset.rfl,by simp,by simpa⟩
 | @insert v V hv ih=>
  have⟨u,r,p,b⟩:=h.pay (λ i=>a i v) (B v) (l v) (d v)
   (λ i y=>m i y _ (iZ ..)) (z _ (iZ ..))
  have⟨t,w,q,c⟩:=ih b (λ i y x e=>m i (r y) x (kM e))
   λ x e=>z x (kM e)
  refine⟨t,w.trans r,λ i y j k x e=>?_,by simpa only[Dk hv,Ei] using c⟩;rcases gM.1 e with rfl|e
  ·exact p i (w y) j (w k)
  exact q i y j k x e
lemma q5(B:Mn β)(l:I):
 (∑v∈B.powerset,N (-((#v:I)*l)))<=N (#B*N (-l)):=by let w:=(Fv (s:=B) (f:=λ _=>N (-l)));simp only[kB,<-DB,mH] at w;rw[<-w,DB];exact kI (by positivity) (by rw[kV];exact fg _) _
variable {n b k K M:Mm}{H P Q D E0:Ac n}{U V:Y n}{x:I}
def GS(D E0:Ac n):=(D\E0)∪((E0\D)\Gy D E0)
def qM(b:Mm)(D:Ac n):=D∪D.biUnion (λ U=>U.powersetCard b)
def sz(b:Mm)(D:Ac n):=ev D∧∀U∈D,b<=#U∧#U<=b+1
lemma uq(h:ev D)(u:U∈D)(v:V∈D){i:Fin n}(a:i∈U)(d:i∈V):U=V:=by by_contra ne;exact bg.1 (h u v ne) a d
lemma us(h:ev D):#(fz D)=∑U∈D,#U:=
 iC (h:(D:Set (Y n)).PairwiseDisjoint id)
lemma sb(Z:2<=b)(h:sz b D):#(qM b D)<=2*n:=by
 let w:(∑U∈D,#U)<=n:=by rw[<-us h.1];exact gA _ |>.trans_eq (kW n)
 let a:∀U∈D,1<=#U:=λ U u=>aM (by omega) (h.2 U u).1
 let c:#D<=n:=aM (by simpa using aE a) w;rw[lE];refine(dK ..).trans (kD c (ek.trans ((aE ?_).trans w)));intro U u;rw[aP];let z:=h.2 U u;rcases (by omega:#U=b∨#U=b+1) with e|e
 ·rw[e,Bw];omega
 rw[e,Nat.choose_succ_self_right]
lemma pt(Y:2<=b)(p:sz b D)(q:sz b E0)
 (c:#D=#E0) (e:#(cC D)=#(cC E0)):
 GS D E0⊆qM b D∧#(GS D E0)<=3*#(Gy D E0):=by
 let A:=(E0\D)\Gy D E0;let B:=(D\E0).filter λ U=>b<#U;let a(U) (u:U∈A):#U=b∧∃V∈B,U⊆V:=by
  have⟨t,r⟩:=ag.1 u;have⟨s,w⟩:=ag.1 t;have⟨V,v,j⟩:=of_not_not (λ y=>r (Z.2 ⟨s,y⟩));let l:=card_lt_card (show U⊂V from ⟨j,λ f=>w ((Subset.antisymm j f).symm▸v)⟩);have:=p.2 V v;have:=q.2 U s;refine⟨by omega,V,Z.2 ⟨ag.2 ⟨v,?_⟩,by omega⟩,j⟩
  intro z;have⟨i,hi⟩:=cZ.1 (by omega:0<#U);exact l.ne (bZ card (uq q.1 s z hi (j hi)))
 constructor
 ·apply mN (aO.trans fK)
  intro U u;have⟨r,V,v,j⟩:=a U u;exact cF _ (bN.2 ⟨V,(ag.1 (Z.1 v).1).1,
   ah.2 ⟨j,r⟩⟩)
 let t:#A<=#B:=by
  choose! f l w using λ U u=>(a U u).2
  apply lI f (λ U=>l U);intro U u V v m;let j:=(ag.1 (ag.1 v).1).1;by_contra ne;let z:=aC (mN (w U u) (m.symm▸w V v));rw[cQ (q.1 ((ag.1 (ag.1 u).1).1) j ne),(a U u).1,(a V v).1] at z;have:=p.2 _ (ag.1 (Z.1 (l U u)).1).1;omega
 let f:Gy D E0⊆E0\D:=by intro U u;have⟨v,y⟩:=Z.1 u;exact ag.2 ⟨v,λ w=>y ⟨U,w,Subset.rfl⟩⟩
 let l:#(D\E0)=#(E0\D):=by rw[kH,kH,cU,c]
 let d:#(fz D)=#(fz E0):=by
  let w:#(fz D)<=n:=by simpa using gA (fz D)
  let y:#(fz E0)<=n:=by simpa using gA (fz E0)
  simp only[cC,dV (bT _),bB] at e;omega
 rw[us p.1,us q.1] at d;let y:(∑U∈D\E0,#U)=∑U∈E0\D,#U:=by
  let z(X Y0:Ac n):(∑U∈X\Y0,#U)+(∑U∈X∩Y0,#U)=∑U∈X,#U:=by rw[<-kX (by exact bg.2 λ _ u t=>(ag.1 u).2 (aR.1 t).2)];congr 1;ext;simp;tauto
  exact Nat.add_right_cancel ((z D E0).trans (by rw[d,cU];exact(z E0 D).symm))
 let v:#(D\E0)*b+#B<=∑U∈D\E0,#U:=by
  simpa[B,aH,jM] using aE (s:=D\E0)
   (f:=λ U=>b+if b<#U then 1 else 0) (g:=card) (λ U u=>by
    have:=p.2 U (ag.1 u).1;split<;>omega)
 let r:(∑U∈E0\D,#U)<=#(E0\D)*b+#(Gy D E0):=by
  simpa[aH,jM,fJ.2 f] using aE
   (s:=E0\D) (f:=card) (g:=λ U=>b+if U∈Gy D E0 then 1 else 0) (λ U u=>by
    have:=q.2 U (ag.1 u).1;split
    ·omega
    exact(a U (ag.2 ⟨u,by assumption⟩)).1.le)
 rw[l,y] at v;let u:=dV f;change #A=_ at u;refine(dK ..).trans ?_;change #(D\E0)+#A<=_;omega
def qg(U V:Y n):=3*L n<=2*(#(U∩V):I)
def tc(U V:Y n):=if qg U V then U∩V else ∅
def lk(P:Ac n)(F:Y n->Y n):=gr F P∧∀U∈P,∀V∈P,qg U (F V)->U=V
def nw(P:Ac n):=ev P∧∀U∈P,(#U:I)<3*L n
lemma ho(p:nw P)(a:(#U:I)<3*L n){W:Y n}
 (v:V∈P) (w:W∈P) (i:qg U V)(j:qg U W):V=W:=by
 by_contra h;let e:=aC (mN aN aN:
   (U∩V)∪(U∩W)⊆U)
 rw[cQ ((p.1 v w h).mono cO cO)] at e;unfold qg at *;have:(#(U∩V):I)+#(U∩W)<=#U:=by exact_mod_cast e
 linarith
lemma qF(p:nw P)(q:nw Q)(e:#P=#Q):
 ∃F:Y n->Y n,P.image F=Q∧lk P F:=by
 induction P using Finset.strongInductionOn generalizing Q with
 | _ P ih=>
  by_cases y:P=∅
  ·simp[y] at e
   have:=gx.1 e.symm;subst P Q;exact⟨id,rfl,λ _ _ _ _ h=>h,by simp⟩
  have⟨U,u,V,v,c⟩:∃U∈P,∃V∈Q,(∃X∈P,∃Y0∈Q,qg X Y0)->qg U V:=by
   by_cases h:∃X∈P,∃Y0∈Q,qg X Y0
   ·have⟨U,u,V,v,r⟩:=h
    exact⟨U,u,V,v,λ _=>r⟩
   have⟨X,i⟩:=nonempty_iff_ne_empty.2 y;have⟨Y0,j⟩:=cZ.1 (e▸cZ.2 ⟨_,i⟩);exact⟨X,i,Y0,j,λ z=>(h z).elim⟩
  have sub {D:Ac n} (d:nw D) (U):nw (D.erase U):=
   ⟨λ _ i _ j=>d.1 (CB i) (CB j),
    λ _ i=>d.2 _ (CB i)⟩
  have⟨F,f,h,k⟩:=ih _ (erase_ssubset u) (sub p U) (sub q V)
   (by rw[eB u,eB v,e])
  let m(X) (i:X∈P.erase U):F X≠V∧F X∈Q:=
   eW.1 (f▸hS F i)
  let Z:=λ X=>if X=U then V else F X;let g(X) (i:X∈P.erase U):Z X=F X:=bA (eW.1 i).1;refine⟨Z,?_,?_,?_⟩
  ·rw[<-kv u,image_insert,Cl g,f,show Z U=V from aZ rfl,kv v]
  ·intro X i Y0 j
   by_cases a:X=U<;>by_cases b:Y0=U<;>simp only[Z,a,b,EE,if_false]
   ·simp
   ·exact λ e=>((m Y0 (eW.2 ⟨b,j⟩)).1 e.symm).elim
   ·exact λ e=>((m X (eW.2 ⟨a,i⟩)).1 e).elim
   exact h (eW.2 ⟨a,i⟩) (eW.2 ⟨b,j⟩)
  intro X i Y0 j;by_cases b:Y0=U
  ·subst Y0
   rw[show Z U=V from aZ rfl];intro t;exact ho p (q.2 V v) i u (by simpa[qg,cU] using t) (by simpa[qg,cU] using (c ⟨_,i,_,v,t⟩))
  let o:=eW.2 ⟨b,j⟩;rw[g Y0 o];intro t;by_cases a:X=U
  ·subst X
   have⟨s,d⟩:=m Y0 o;exact(s (ho q (p.2 _ u) d v t (c ⟨_,u,_,d,t⟩))).elim
  exact k _ (eW.2 ⟨a,i⟩) _ o t
variable {F:Y n->Y n}
lemma GU(h:lk P F):cores P (P.image F)=∑U∈P,(#(tc U (F U)):I):=by
 rw[cores,Dr];apply aX rfl;intro U u;rw[gV h.1,iO U u]
 ·simp only[tc,qg]
  split<;>simp_all only[dY,gE,ite_true,ite_false]
 intro V v ne;exact bA (λ a=>ne (h.2 U u V v a).symm)
def q1(P:Ac n)(v:Fin n):=if h:∃U∈P,v∈U then h.choose else (∅:Y n)
lemma re(p:ev P)(u:U∈P){v:Fin n}(w:v∈U):q1 P v=U:=by let h:∃U∈P,v∈U:=⟨U,u,w⟩;rw[q1,Er h];exact uq p h.choose_spec.1 u h.choose_spec.2 w
def zG(P:Ac n)(F:Y n->Y n)(v:Fin n):=
 if h:∃U∈P,v∈F U then h.choose else ∅
def GV(P:Ac n)(F:Y n->Y n)(v:Fin n):Y n ⊕ Fin n:=
 let U:=zG P F v
 if h:∃w∈q1 P v∩F U,w<v then .inr h.choose else .inl U
def fv(P:Ac n)(F:Y n->Y n):=P.biUnion λ U=>F U\tc U (F U)
lemma tk(U V:Y n):tc U V⊆U∩V:=by unfold tc;split;simp;simp
def q7(P:Ac n)(F:Y n->Y n):=(P:Set (Y n)).PairwiseDisjoint F
lemma GW(p:q7 P F)(i:U∈P)(j:V∈P){v:Fin n}(a:v∈F U)(b:v∈F V):U=V:=
 byContradiction λ e=>bg.1 (p i j e) a b
lemma qU(p:q7 P F)(i:U∈P){v:Fin n}(a:v∈F U):
 GV P F v=Sum.inl U ∧ (¬∃w∈q1 P v∩F U,w<v) ∨
 ∃w∈q1 P v∩F U,w<v∧GV P F v=Sum.inr w:=by
 let h:∃U∈P,v∈F U:=⟨_,i,a⟩;let e:zG P F v=U:=by rw[zG,Er h];exact GW p h.choose_spec.1 i h.choose_spec.2 a
 unfold GV;simp only[e];by_cases k:∃w∈q1 P v∩F U,w<v
 ·rw[Er k]
  exact Or.inr ⟨_,k.choose_spec.1,k.choose_spec.2,rfl⟩
 rw[Ep k];exact Or.inl ⟨rfl,k⟩
lemma cf(p:q7 P F):fv P F=fz (P.image F)\P.biUnion (λ U=>tc U (F U)):=by
 ext v;simp only[fz,fv,id_eq,ag,bN];constructor
 ·rintro⟨U,u,a,y⟩
  refine⟨⟨_,hS F u,a⟩,?_⟩;rintro⟨V,j,k⟩;rw[GW p u j a (aR.1 (tk _ _ k)).2] at y;exact y k
 rintro⟨⟨V,j,a⟩,w⟩;obtain⟨U,u,rfl⟩:=bG.1 j;exact⟨_,u,a,λ h=>w ⟨_,u,h⟩⟩
lemma GX{Z:Y n->Y n}(p:q7 P F)(q:q7 P Z)
 (h:∀U∈P,tc U (F U)=tc U (Z U))(e:fv P F=fv P Z)
 (z:∀v∈fv P F,GV P F v=GV P Z v):∀U∈P,F U⊆Z U:=by
 suffices ∀v,∀U∈P,v∈F U->v∈Z U from λ U i v=>this v U i;intro v
 induction v using WellFoundedLT.induction with
 | ind v ih=>
  intro U u a;by_cases i:v∈tc U (F U)
  ·rw[h U u] at i
   exact(aR.1 (tk _ _ i)).2
  let y:v∈fv P F:=bN.2 ⟨_,u,ag.2 ⟨a,i⟩⟩;have⟨V,j,b⟩:=bN.1 (e▸y:v∈fv P Z);let k:=(ag.1 b).1;let c:=z v y;suffices U=V by rwa[this]
  rcases qU p u a with ⟨r,_⟩|⟨w,l,t,r⟩<;>
   rcases qU q j k with ⟨s,_⟩|⟨x,m,d,s⟩<;>simp[r,s] at c
  ·exact c
  subst x;exact GW q u j (ih _ t U u (aR.1 l).2) (aR.1 m).2
def cost(K:Mm)(A:Ac n)(w:I):Y n ⊕ Fin n->I
 | .inl U=>O K+if U∈A then -w else 8
 | .inr _=>0.01*O n
def bl(P:Ac n)(F:Y n->Y n):=P.filter λ U=>tc U (F U)=∅
def bn(n:Mm)(w:I):=1.999*L n*(w+11.99)-3
lemma qP(p:ev P)(h:lk P F)(q:q7 P F)(u:U∈P)
 (l:1.999*L n<=#(F U)) (b:10^16<=O n)(k:0.99*O n<=O K)
 {w:I} (r:0<=w) (s:w<=0.1*O n):
 let A:=bl P F;let T:=tc U (F U);let X:=F U\T
 (∑v∈X,(0.005+cost K A w (GV P F v)))+
 ((∑W∈P,d #(W∩F U))+(if ¬FY (F U) P then 4 else 0))*O 2<=
 d #T*O 2+(#(F U)-(#T:I))*(O K+12)-
  (if U∈A then bn n w else 0):=by
 intro A T X;let y:=cost K A w (Sum.inl U);let g:=λ v=>y-cost K A w (GV P F v);let a:0.75*O n<=y-0.01*O n:=by simp only[y,cost];split<;>linarith
 let j(v) (i:v∈X):0<=g v:=by
  rcases qU q u (ag.1 i).1 with ⟨e,_⟩|⟨x,_,_,e⟩
  ·simp[g,e,y]
  unfold g;rw[e,cost];linarith
 let m:∑W∈P,d #(W∩F U)*O 2<=
   ∑W∈P,((if U=W then d #T*O 2 else 0)+∑v∈W∩X,g v):=by
  apply aE;intro W i;let z:0<=∑v∈W∩X,g v:=Dq λ v e=>j _ (aR.1 e).2;by_cases d':qg W (F U)
  ·obtain rfl:W=U:=h.2 W i U u d'
   simp only[T,tc,aZ d',EE];exact bJ z
  let c:W∩F U⊆W∩X:=by
   intro v hv;have⟨e,f⟩:=aR.1 hv;refine aR.2 ⟨e,ag.2 ⟨f,?_⟩⟩;unfold T tc;split
   ·rename_i y'
    intro t;exact d' ((uq p u i (aR.1 t).1 e)▸y')
   simp
  refine aM ?_ (ej (show 0<= if U=W then d #T*O 2 else 0 by
    unfold d;split<;>positivity))
  by_cases t:(W∩F U).Nonempty
  ·let B:=W∩F U
   let x:=B.min' t;let b':x∈B:=min'_mem _ _;let y':(#B:I)*O 2<=1.5*O n:=by let t':2*(#B:I)<3*L n:=jI d';linarith[(dN b).2.2.2.2,J t'.le (lA (by norm_num:(1:I)<=2))]
   let v:∑_v∈B.erase x,0.75*O n<=∑v∈W∩X,g v:=by
    refine aM (aE ?_) (ao
     ((fV x B).trans c) (λ v i _=>j _ (aR.1 i).2))
    intro v i';have⟨o,f⟩:=eW.1 i';have⟨e,f'⟩:=aR.1 f;rcases qU q u f' with ⟨_,m'⟩|⟨_,_,_,e'⟩
    ·rw[re p i e] at m'
     exact(m' ⟨_,b',EP (min'_le _ v f) (Ne.symm o)⟩).elim
    unfold g;rw[e',cost];exact a
   refine aM ?_ v;rw[De,aD,eB b',gX (cZ.2 t),kj,
    d,cG]
   let i':(1:I)<=#B:=by exact_mod_cast (cZ.2 t:1<=#B)
   change(#B:I)*_ /2*_<=_;linarith[J y' (FD.2 i')]
  rw[gT.1 t];simpa[d] using z
 simp only[aH,sum_ite_eq,u,EE] at m;rw[<-sum_biUnion
  (show(P:Set (Y n)).PairwiseDisjoint (λ W=>W∩X) from λ _ i _ j e=>(p i j e).mono aN aN),
  <-Dp] at m
 let o:=(m.trans (Ek EL (ao
  (show(P.biUnion λ W=>W∩X)⊆X from BJ.2 λ _ _=>cO)
  (λ v i _=>j v i))))
 let tc:T⊆F U:=(tk ..).trans cO;let xc:(#X:I)=#(F U)-(#T:I):=by rw[show X=F U\T from rfl,dV tc,gX (aC tc)]
 simp only[g,y,bC,De,aD] at o;rw[cost] at o;rw[aH,De,aD,<-xc];by_cases e:U∈A
 ·rw[aZ e] at o ⊢
  let ex:X=F U:=by simp[X,T,(Z.1 e).2]
  unfold bn;split<;>rw[ex] at o ⊢<;>linarith[hI,J l
    (by linarith:0<=w+11.99),Av (α:=I) #(F U)]
 rw[bA e] at o ⊢;split
 ·rename_i v
  let i:1<=(#X:I):=by
   suffices X.Nonempty by exact_mod_cast (cZ.2 this:1<=#X)
   by_contra! y;exact v ⟨U,u,(eE.1 y).trans ((tk ..).trans aN)⟩
  linarith[hI]
 linarith[Av (α:=I) #X]
def qS(n:Mm)(D:I)(s t:Mm):I:=
 if t=0 then D else if t=s then 0 else (0.94+0.01*((s:I)-t))*O n
def qX(w:I):I:=0.58+0.001*w
def qJ(n s:Mm):=1.9998*L n<=s∧(s:I)<=2.0002*L n
def qj(M K:Mm)(w:I)(s:Mm):=(M:I)/K*(1.3-0.96*w-((s:I)-M/(K:I))*O 2/2)
lemma GY{s t:Mm}{D w:I}(b:10^16<=O n)(h:qJ n s)
 (a:t<=s) (l:t≠0->3*L n<=2*(t:I))(k:O K<=O n)
 (U:O K<=((M:I)/K-1)*O 2/2+0.695)
 (p:1.9998*L n<=(M:I)/K) (q:(M:I)/K<=2.0002*L n)
 (i:0<=w) (j:w<=0.1*O n) (e:D<=10*w)(r:w=D∨w=0.1*O n):
 qS n D s t+((s:I)-t)*(O K+12+qX w)+(d t-d s)*O 2<=
 if t=0 then bn n w-4+(if w=D then qj M K w s else 0) else 0:=by
 let u:0<=O 2:=qL;have⟨o,_,_,_,z⟩:=dN b;have⟨f,g⟩:=h;let m:=J f u;rw[show 1.9998*L n*O 2=1.9998*O n by rw[aT,<-z]] at m;unfold qS qX d;rw[cG,cG];by_cases y:t=0
 ·simp only[y,EE,gE,N6,eL,zero_div]
  unfold bn;by_cases v:w=D
  ·rw[aZ v]
   unfold qj;let Y:0<=((s:I)-(M:I)/K)^2*O 2:=by positivity
   let X:=J U (Av s);linarith[J o i,J g i,J q i]
  rw[bA v];let W:=r.resolve_left v;let X:0.1*O n>=100:=by linarith
  let Y:=J (show O K-((s:I)-1)*O 2/2<=0.001*O n by
    linarith[hI]) (Av s)
  rw[<-W] at X;rw[show 0.001*O n=0.01*w by linarith] at Y;linarith[J o i,J g i,E X (by linarith:0<=L n)]
 simp only[bA y];split
 ·rename_i v
  rw[v];simp
 rename_i ne;let W:(t:I)+1<=s:=by exact_mod_cast (by omega:t+1<=s)
 let V:0<=(s:I)-t:=by linarith
 let T:=E (by linarith:O K+12+(0.58+0.001*w)+0.01*O n<=1.011*O n) V;by_cases v:s=t+1
 ·let Z:(s:I)=(t:I)+1:=by exact_mod_cast v
  rw[show(s:I)-t=1 by linarith];rw[Z];rw[Z] at m;linarith[hI]
 let Y:(t:I)+2<=s:=by exact_mod_cast (by omega:t+2<=s)
 let c:1.74*O n<=((s:I)+t-1)*O 2/2:=by let Z:=J (l y) u;rw[aT,<-z] at Z;linarith[hI]
 linarith[E c V,J Y (by linarith:0<=O n)]
lemma ds(b:10^16<=O n)(u:(#U:I)<=aV n)(D:I):
 (∑W∈U.powerset,N (-qS n D #U #(U\W)))<=
 N (N (-D)+N (-0.93*O n)):=by
 let Z:0<(n:I):=by linarith[(dN b).2.2.2.1]
 rw[aV,bE,mU Z] at u;let a:(#U:I)*N (-(0.01*O n))<=1:=by refine(J u (iB _).le).trans ?_;rw[<-lB,jH];linarith
 let v:=J (q5 U (0.01*O n)) (iB (-0.94*O n)).le;rw[<-lB] at v;let y:=v.trans (Dy.2 (show _<= -0.93*O n by linarith));refine aM (b:=∑W∈U.powerset,
    (((if W=U then N (-D) else 0)+(if W=∅ then (1:I) else 0))+
    N (-((#W:I)*(0.01*O n)))*N (-0.94*O n))) (aE ?_) ?_
 ·intro W w
  let t:=gw.1 w;by_cases e:W=U
  ·subst W
   simp only[sdiff_self,qS,EE];exact fG (bJ (by split<;>simp)) (by positivity)
  by_cases f:W=∅
  ·subst W
   let g:#U≠0:=by simpa[eq_comm] using e
   simp[qS,g,e];positivity
  let h:#(U\W)≠0:=λ z=>e (Subset.antisymm t (eE.1 (gx.1 z)));let j:#(U\W)≠#U:=by rw[dV t];have:=aC t;have:=cZ.2 (nonempty_iff_ne_empty.2 f);omega
  rw[qS,bA h,bA j,bA e,bA f,ir,ir,<-lB,
   dV t,gX (aC t)]
  exact gN (by ring_nf)
 rw[aH,aH,<-Dp];simp only[sum_ite_eq',gw,Subset.rfl,kq,EE];linarith[fg (N (-D)+N (-0.93*O n))]
def qD(P:Ac n)(v:Fin n):=P.disjSum (q1 P v)
lemma cd(q:q7 P F)(v)(i:v∈fv P F):GV P F v∈qD P v:=by
 have⟨U,u,a⟩:=bN.1 i;rcases qU q u (ag.1 a).1 with ⟨e,_⟩|⟨x,l,_,e⟩
 ·simpa[qD,e] using u
 simpa[qD,e] using(aR.1 l).1
lemma cs{A:Ac n}{w:I}(b:10^16<=O n)(p:∀U∈P,(#U:I)<=aV n)
 (k:0<(K:I)) (e:#P=K) (a:(#A:I)*N w<=K) (v):
 (∑i∈qD P v,N (-cost K A w i))<=N 0.005:=by
 rw[qD,sum_disjSum];let u:(#(q1 P v):I)<=N (O n*(1/1000)):=by
  unfold q1;split
  ·rename_i h
   simpa[aV,bE,mU (by linarith[(dN b).2.2.2.1]:0<(n:I))] using p _ h.choose_spec.1
  simp;positivity
 let X:N (-8)<=0.002:=by rw[nh,inv_le_iff_one_le_mul₀ (iB _),show(8:I)=(8:Mm)*(1:I) by norm_num,DB];linarith[kI (by norm_num:(0:I)<=2.7) (by linarith[DD]:2.7<=N 1) 8]
 let z:=J u (iB (-(0.01*O n))).le;rw[<-lB] at z;refine aM (Ek (b:=(∑U∈P,((if U∈A then N w / K else 0)+N (-8)/K))) (aE ?_)
  (show _<=0.002 by simpa[cost] using (z.trans ((Dy.2 (by linarith:O n*(1/1000)+ -(0.01*O n)<= -8)).trans X)))) ?_
 ·intro U _
  simp only[cost];split<;>rw[neg_add,lB,nh,DA k]<;>simp[es,cY];positivity
 rw[aH,De,aD,e,<-bv,De,aD,<-hJ,
  gZ _ k.ne']
 let c:(#(P.filter λ U=>U∈A):I)*N w/K<=1:=(Ex k).2
  ((J (aB.2 (aC (λ _ j=>(Z.1 j).2))) (iB _).le).trans a)
 linarith[fg 0.005]
structure qi (n M K:Mm):Prop where
 big:10^16<=O n
 kp:0<(K:I)
 lo:1.9998*L n<=(M:I)/K
 hi:(M:I)/K<=2.0002*L n
 kl:0.999*O n<=O K
 kh:O K<=O n
 km:O K<=((M:I)/K-1)*O 2/2+0.695
variable {r:fB}{R:Y n}
lemma q3(h:bs n b x)(p:nH n M K (b-1))(d:Ag n M K (b-1) r):
 qi n M K∧∀{R:Y n} {P:Ac n},P∈dF R K (b-1) r->
 ∀U∈P,qJ n #U∧(#U:I)<=aV n:=by
 let t:=stats h.big p;let k:=t.kp;have⟨l,a,j,_,_⟩:=dN h.big;let w:=t.low;let y:=t.high;rw[gX (by have:=(bw h).2.1;omega),kj] at w y;let lo:1.99985*L n<=(M:I)/K:=by linarith[h.bL.1]
 let hi:(M:I)/K<=2.00015*L n:=by linarith[h.bL.2]
 refine⟨⟨h.big,k,by linarith,by linarith,?_,?_,?_⟩,?_⟩
 ·let e:(n:I)<=(4*L n)*K:=by
   let v:85*(n:I)<=100*M:=by exact_mod_cast p.1
   linarith[(bW k).1 hi,Av (α:=I) n]
  let u:=gL (by linarith[h.big,(dN h.big).2.2.2.1]:(0:I)<n) e;rw[fj (by linarith) k.ne',fj (by norm_num) (by linarith)] at u;linarith[DR (by norm_num:(0:I)<=4),h.big]
 ·exact gL k (((Fm k).1 (by linarith:1<=(M:I)/K)).trans t.ml)
 ·let e:=gL (show(0:I)<1.99985*L n*K from lQ (by linarith) k)
    (((dC k).1 lo).trans t.ml)
  rw[fj (by linarith) k.ne',fj (by norm_num) (by linarith)] at e;let u:=(winScale h).2.2.2.2.2.2.1;rw[fj (by norm_num) (by linarith)] at u;let z:=cX (by norm_num:(0:I)<2/1.99985);rw[ko (by norm_num) (by norm_num)] at z;linarith[hI,J (Eg.1 p.2.2.2.1).1 (lA (by norm_num:(1:I)<=2))]
 intro R P X U i;let X:=qc X;let f:=X.1.2.2.2.2 U i;let g:=fo.2 f;have⟨u,v⟩:=Eg.1 (d.2.2.1 _ g (by rw[<-X.2 _ g];exact cZ.2 ⟨_,Z.2 ⟨i,rfl⟩⟩));let e:sqrt (L n)<=L n/10^6:=by nlinarith[(winScale h).1,(winScale h).2.1]
 exact⟨⟨by linarith,by linarith⟩,(aB.2 (f.2.trans (cJ ..))).trans h.small.2.1⟩
def pa(n:Mm)(z:I):=0.52*O n+z
def pb(n:Mm)(z:I):=0.003*O n+z
def zA(n:Mm)(z:I):=N (-z)+N (-0.93*O n)
lemma oh{z w m:I}{B J0 Y0 A:Ac n}(h:bs n b x)(t:qi n M K)
 (V:0<=z) (W:z<=O n) (i:0<=w)(j:z<=10*w)
 (u:(K:I)*N (-z)<=#A+1) (l:(#B:I)<=N (1.515*O n))
 (y:#Y0<=2*n) (a:0.32*b*((#J0:I)-bE n (6/100))<=m) (r:#E0<=3*#J0)(mp:0<=m):
 O ((K:I)+1)+K*zA n z+
 (#B*N (-pa n z)+#J0*pa n z)+
 (#Y0*N (-pb n z)+#E0*pb n z) <=
 bE n (1/10)+m*qX w+4*#A:=by
 let d:=h.big;let Z:0<(n:I):=by linarith[(bw h).1]
 let Y(s:I) (v:s<=O K-z):N s<=#A+1:=by refine(Dy.2 v).trans ?_;rwa[Fz,lB,DA t.kp]
 let g:=(J l (iB (-pa n z)).le);rw[<-lB] at g;let U:=g.trans (Y _ (by unfold pa;linarith[t.kl]));let e:(#Y0:I)<=N (1.001*O n):=by
  let f:(#Y0:I)<=2*n:=by exact_mod_cast y
  rw[show 1.001*O n=0.001*O n+O n by ring,lB,DA Z];exact f.trans (J (by linarith[fg (0.001*O n)]) Z.le)
 let f:=J e (iB (-pb n z)).le;rw[<-lB] at f;let T:=f.trans (Y _ (by unfold pb;linarith[t.kl]));let c:0.92*O n<=0.32*b:=by
  linarith[(dN d).2.2.2.2,E hI.le
   (by linarith[(dN d).1]:0<=L n),h.bL.1]
 let q:pa n z+3*pb n z<=0.32*b*qX w:=by unfold pa pb qX;linarith[E d i,J c i]
 let X:(#E0:I)<=3*#J0:=by exact_mod_cast r
 let o:=(J X (by unfold pb;linarith:0<=pb n z));let p:=(J a (by unfold qX;linarith:0<=qX w));let kl:O ((K:I)+1)<=2*O n:=by
  let u:1<=(K:I):=by exact_mod_cast (P6 t.kp:1<=K)
  let a:=gL (by positivity:0<(K:I)+1) (by linarith:(K:I)+1<=2*K);rw[fj (by norm_num) t.kp.ne'] at a;linarith[t.kh,hI]
 let big:2*O n+3+(K:I)*N (-0.93*O n)+
  bE n (6/100)*(pa n z+3*pb n z)<=bE n (1/10):=by
  rw[bE,bE,mU Z,mU Z];let g:(K:I)*N (-0.93*O n)<=N (0.08*O n):=by rw[<-DA t.kp,<-lB,Dy];linarith[t.kh]
  let q:=E (by unfold pa pb;linarith:pa n z+3*pb n z<=5*O n) (iB (O n*(6/100))).le;rw[show O n*(1/10)=0.08*O n+0.02*O n by ring,lB];let S:=E (show 10*O n<=N (0.02*O n) by
    let e:=kI (by linarith:0<=0.01*O n+1) (fg _) 2;rw[pow_two (N _),<-lB,show 0.01*O n+0.01*O n=0.02*O n by ring] at e;nlinarith) (iB (0.08*O n)).le
  let e:=fg (0.08*O n);linarith[bH (O n),E (by linarith:1<=N (0.08*O n)) (by linarith:0<=O n),J (Dy.2 (by linarith:O n*(6/100)<=0.08*O n)) (by linarith:0<=O n),
   J (by linarith:1<=O n) (iB (0.08*O n)).le]
 unfold zA;let g:((#J0:I)-bE n (6/100))*(pa n z+3*pb n z)<=m*qX w:=by
  rcases jC 0 ((#J0:I)-bE n (6/100)) with e|e
  ·linarith[E q e]
  exact(fU e (by unfold pa pb;linarith)).trans
   (ak mp (by unfold qX;linarith))
 linarith[Av (α:=I) #A]
def qK(P Q:Ac n):=((∑i∈P×ˢQ,d #(Gc i))+4*#(Gy P Q)-#(G Q))*O 2
def qR(U:Y n)(F:Y n->Y n):=U\tc U (F U)
variable {z w:I}
lemma qs(h:lk P F)(q:q7 P F)(t:qi n M K)(p:ev P)
 (l:∀U∈P,qJ n #U) (S:∀U∈P,qJ n #(F U))
 (e:#(fz P)=M) (W:#(fz (P.image F))=M)
 (g:(#(G (P.image F)):I)=∑U∈P,d #U)
 (R:∀A⊆P,0<FT K A->FT K A<=0.021->
  FT K A*(O (FT K A)+1.3)-FS M K A/2<=0.04*FT K A*O (FT K A))
 (y:0.98*M<cores P (P.image F)) (i:0<=w) (j:w<=0.1*O n)(a:z<=10*w)
 (r:w=z∨w=0.1*O n) (k:(bl P F).Nonempty->z= -O (FT K (bl P F))):
 let A:=bl P F;let m:=(M:I)-cores P (P.image F)
 qK P (P.image F)+m*qX w+4*#A+
 (∑U∈P,qS n z #U #(U\qR U F))+
 (∑v∈fv P F,(0.005+cost K A w (GV P F v)))<=0:=by
 intro A m;let T:=(dN t.big).1;let u:(∑U∈P,(#U:I))=M:=by exact_mod_cast ((us p).symm.trans e)
 let v:(∑U∈P,(#(F U):I))=M:=by rw[fz,show(P.image F).biUnion id=P.biUnion F by ext;simp,iC q] at W;exact_mod_cast W
 let c:=GU h;let b:(∑U∈A,if w=z then qj M K w #U else 0)<=0:=by
  by_cases o:A.Nonempty
  ·let x:1.9998*L n*#A<=m:=by
    let f(U) (j:U∈P):(if tc U (F U)=∅ then 1.9998*L n else 0)
        <=(#U:I)-#(tc U (F U)):=by
     split
     ·rename_i f
      simpa[f] using(l U j).1
     exact FD.2 (aB.2 (aC ((tk ..).trans aN)))
    let s:=aE f;rw[<-bv,De,aD,bC,u,<-c,cY] at s;exact s
   let b:FT K A<=0.021:=by apply(bW t.kp).2;apply gs _ (by linarith:0<1.9998*L n);unfold m at x;linarith[(bW t.kp).1 t.hi,J T t.kp.le,t.kp]
   by_cases e:w=z
   ·let f:=R A (aJ ..) (kL (eJ.2 (cZ.2 o)) t.kp) b
    rw[e,k o];simp only[qj,EE,<-CK,bC,De,aD,
     <-lS,<-Dp]
    apply Fb (by positivity);unfold FS FP at f;unfold FT at f ⊢;rw[<-Dp] at f;field_simp [t.kp] at f ⊢;linarith
   simp[e]
  simp[gT.1 o]
 let X(U) (f:U∈P):qS n z #U #(U\qR U F)+
   ((#U:I)-#(tc U (F U)))*(O K+12+qX w)+
   (d #(tc U (F U))-d #U)*O 2<=
   if tc U (F U)=∅ then bn n w-4+(if w=z then qj M K w #U else 0) else 0:=by
  let s:tc U (F U)⊆U:=(tk ..).trans aN;rw[show U\qR U F=tc U (F U) by ext;simp[qR];grind];simpa only[gx] using GY (t:=#(tc U (F U))) t.big (l U f)
   (aC s) (by unfold tc;split;exact λ _=>‹qg U (F U)›;simp)
   t.kh t.km t.lo t.hi i j a r
 let Q:=aE X;rw[<-bv,aH,aH,<-Dp,<-Dp,bC,
  bC,u,<-c,aH,De,aD] at Q
 let V:=aE (λ U f=>qP (K:=K) p h q f (by linarith[(S U f).1])
  t.big (by linarith[t.big,t.kl]) i j)
 rw[aH,<-Dp,aH,<-bv,De,aD,bC,aH,
  <-Dp,<-Dp,bC,v,<-c,<-bv,De,aD,
  <-sum_biUnion (show(P:Set (Y n)).PairwiseDisjoint
   (λ U=>F U\tc U (F U)) from λ _ i _ j e=>(q i j e).mono aO aO)] at V
 rw[show(P.filter λ U=>U∈bl P F)=bl P F by ext;simp[bl]] at V;unfold m qK;rw[g,Dr,fE,gV h.1,Gy,filter_image,eY (λ _ i _ j=>h.1 (Z.1 i).1 (Z.1 j).1)];unfold fv at *;unfold A at *;unfold bl at *;unfold Gc;linarith
lemma GZ{t:Mn α}(h:qC t f)(u:∀i∈t,∀j∈t,i=j):
 ∃i∈t,0<f i:=by have⟨i,r⟩:=h.get;let e:t={i}:=eq_singleton_iff_unique_mem.2 ⟨r,λ j v=>u j v i r⟩;exact⟨_,r,by simpa[qC,e] using h⟩
variable {T:Ak n}
lemma qe(g:bs n b x)(h:route n b x k H T){B:Ac n}
 (l:(#B:I)<=N (1.515*O n))
 (p:nH n M K (b-1))(d:Ag n M K (b-1) r)
 (mem:∀i∈T.C,i.1⊆B∧sz b i.1∧#i.1+K=k∧#(cC i.1)=M∧
 i.2∈dF (cC i.1) K (b-1) r)
 (near:∀i j,T.near i j->0.98*M<cores i.2 j.2)
 (cap:T.cap=N (bE n (1/10))) (i)(hi:i∈T.C):
 (∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap:=by
 let P:=i.2;let S:=T.C.filter (T.near i);have⟨t,a⟩:=q3 g p d;let y(j) (u:j∈T.C):nw j.2∧#j.2=K∧fz j.2=cC j.1:=by let s:=(mem j u).2.2.2.2;let v:=qc s;let m:=v.1.2;exact⟨⟨m.1,λ U v=>by linarith[(a s U v).1.2,(dN g.big).1]⟩,m.2.2.1,m.2.1⟩
 have⟨q,c,e⟩:=y i hi;have⟨_,o,x',m,s⟩:=mem i hi;let r'(j) (u:j∈S):=mem j (Z.1 u).1;let w'(j) (u:j∈S):=y j (Z.1 u).1
 choose! F eq link using λ j u=>qF q (w' j u).1 (c.trans (w' j u).2.1.symm)
 let sf(j) (u:j∈S):q7 P (F j):=λ _ v _ w z=>
  (w' j u).1.1 (eq j u▸hS _ v) (eq j u▸hS _ w)
   λ e=>z ((link j u).1 v w e)
 let A:=λ j=>bl P (F j);let sub(j):A j⊆P:=aJ ..;let pt'(j) (u:j∈S):=pt h.1 o (r' j u).2.1 (by have:=(r' j u).2.2.1;omega)
   (m.trans (r' j u).2.2.2.1.symm)
 rw[cap];by_contra! qH;let ov:qC S (λ j=>qK P j.2-bE n (1/10)):=by unfold qC;simp only[DG,<-lS,one_lt_div (iB _)];exact qH
 have⟨R,r,l0,u⟩:=ov.pay (λ j=>#(A j)) (range (K+1)) (λ _=>0) (O ((K:I)+1))
  (λ j _=>ky.2 (Nat.lt_succ_iff.2 ((aC (sub j)).trans_eq c))) (by rw[DA (by positivity)];simp)
 have⟨v,v'⟩:=u.get;let N0:=max (#(A v):I) 1;let np:0<N0:=by unfold N0;positivity
 let nk:N0<=K:=max_le (aB.2 ((aC (sub v)).trans_eq c))
   (by exact_mod_cast (P6 t.kp:1<=K))
 let z:=O K-O N0;let w:=min z (0.1*O n);let zn:0<=z:=FD.2 (gL np nk);let zp:z<=O n:=by unfold z;linarith[t.kh,lA (fy ..:1<=N0)]
 let wn:0<=w:=N7 zn (by linarith[g.big]);let wz:z<=10*w:=by unfold w;rw[mul_min_of_nonneg _ _ (by norm_num:(0:I)<=10)];exact N7 (by linarith) (by linarith)
 let ze:(K:I)*N (-z)=N0:=by unfold z;rw[neg_sub,DG,DA np,DA t.kp,gZ _ t.kp.ne']
 have⟨R1,r1,l1,u⟩:=u.many (λ j U=>qR U (F j)) P powerset
  (λ U W=>qS n z #U #(U\W)) (λ _=>zA n z)
  (λ _ _ _ _=>gw.2 aO) (λ U y=>ds g.big (a s U y).2 z)
 have⟨R2,r2,l2,u⟩:=u.pay (λ j=>Gy i.1 j.1) B.powerset
  (λ J0=>#J0*pa n z) _ (λ j y=>gw.2 ((aJ ..).trans
   (r' j (r (r1 y))).1)) (q5 ..)
 have⟨R3,r3,l3,u⟩:=u.pay (λ j=>GS i.1 j.1) (qM b i.1).powerset
  (λ J0=>#J0*pb n z) _ (λ j y=>gw.2 (pt' j (r (r1 (r2 y)))).1) (q5 ..)
 let rs:=r3.trans (r2.trans (r1.trans r));let lr:=r3.trans (r2.trans r1);let ce(j) (y:j∈R3) (k) (b:k∈R3):j.1=k.1:=by
  let h:=l2 j (r3 y) k (r3 b);let m:=l3 j y k b;unfold GS at m;ext U;let a:=S9 m U;simp only[bF,ag,h] at a;let d:=S9 h U;simp only[Gy,Z] at d a;clear * - a d;tauto
 let eqc(j) (y:j∈R3) (k) (b:k∈R3) (U) (t:U∈P):tc U (F j U)=tc U (F k U):=by let i:=l1 j (r2 (r3 y)) k (r2 (r3 b)) U t;unfold qR at i;ext x;let l:=S9 i x;simp only[ag] at l;let f:=tk U (F k U);let g:=tk U (F j U);grind
 let ef(j) (y:j∈R3) (k) (b:k∈R3):fv P (F j)=fv P (F k):=by rw[cf (sf j (rs y)),cf (sf k (rs b)),biUnion_congr rfl (eqc j y k b)];unfold P;rw[eq j (rs y),eq k (rs b),(w' j (rs y)).2.2,(w' k (rs b)).2.2,ce j y k b]
 have⟨j,b⟩:=u.get;let e0:=l0 j (lr b) v v';let jw:(#(A j):I)*N w<=K:=by
  rw[e0];exact(bk (fO ..) (Dy.2 (gC ..)) (iB _).le np.le).trans_eq
   (by change N0*N z=_;rw[<-ze,aT,<-lB,neg_add_cancel,nL,Fc])
 have⟨R4,r4,l4,u⟩:=u.many (λ k=>GV P (F k)) (fv P (F j))
   (qD P) (λ _=>cost K (A j) w) (λ _=>0.005)
   (λ k v _ i=>cd (sf k (rs v)) _ (ef j b k v▸i))
   (λ x _=>cs g.big (λ U i=>(a s U i).2) t.kp c jw x)
 let inj(k) (v:k∈R4) (l) (m:l∈R4):k=l:=by
  let le(k) (v:k∈R4) (l) (m:l∈R4):=GX (sf k (rs (r4 v))) (sf l (rs (r4 m)))
    (eqc k (r4 v) l (r4 m)) (ef k (r4 v) l (r4 m))
    (by rw[ef k (r4 v) j b];exact l4 k v l m)
  refine Prod.ext (ce k (r4 v) l (r4 m)) ?_;rw[<-eq k (rs (r4 v)),<-eq l (rs (r4 m))];exact Cl λ _ i=>Subset.antisymm (le k v l m _ i) (le l m k v _ i)
 have⟨k,y,hk⟩:=GZ u inj;let f:=r4 y;let r:=rs f;let eA:A j=A k:=by unfold A bl;exact filter_congr λ U i=>by rw[eqc j b k f U i]
 rw[ef j b k f,eA,aH,De,aD,show #P=K from c] at hk;rw[eA] at e0;have⟨_,_,_,mc,sc⟩:=r' k r;let gc:=eq k r;let um:=e.trans (rfl:cC i.1=cC i.1);let ne:=qs (link k r) (sf k r) t q.1 (λ U i=>(a s U i).1)
   (λ U i=>(a sc _ (gc▸hS _ i)).1) (by rw[um,m])
   (by rw[gc,(w' k r).2.2,mc]) (by rw[gc,GB sc,FO s OMA.S_erdos_1156.d];rfl)
   (λ _ u i=>FW (stats g.big p) d s u i) (by rw[gc];exact(near i k (Z.1 r).2))
   wn (eK ..) wz (by unfold w;grind)
   (λ i=>by
    change(A k).Nonempty at i;let g':(1:I)<=#(A v):=by rw[<-e0];exact_mod_cast (cZ.2 i:1<=#(A k))
    unfold z N0 FT;rw[ER g',<-e0,ko (eJ.2 (cZ.2 i)).ne' t.kp.ne'];ring)
 dsimp only at ne;rw[gc] at ne;let ww:=GK g h hi (Z.1 r).1;let d':(#(fz k.1\fz i.1):I)<=M-cores P k.2:=by
  let C:=P.biUnion λ U=>tc U (F k U);let u:C⊆cC i.1:=by
   rw[<-um];exact BJ.2 λ U i=>
    ((tk ..).trans aN).trans (gQ id i)
  let z:C⊆cC k.1:=by
   rw[<-(w' k r).2.2,<-gc];exact BJ.2 λ U i=>((tk ..).trans cO).trans
    (gQ id (hS _ i))
  let a:fz k.1\fz i.1⊆cC i.1\C:=by simp[cC,jB] at z ⊢;grind
  refine(aB.2 (aC a)).trans_eq ?_;rw[dV u,gX (aC u),m,<-gc,GU (link k r)];unfold C;rw[iC,fu];exact λ _ i _ j y=>(q.1 i j y).mono ((tk ..).trans aN) ((tk ..).trans aN)
 let o:=oh (A:=A k) g t zn zp wn wz
  (by rw[ze,e0];unfold N0;exact max_le (by linarith) (by simp)) l (sb h.1 o)
  (ww.trans d') (pt' k r).2 ((Av _).trans d')
 simp only[A,P] at ne o hk;linarith
lemma CloseRows_holds:uH:=by
 apply Filter.Eventually.of_forall;intro n b x g k H T h;have t:=h;have⟨hb,hk,⟨G0,e⟩,u⟩:=h;have w(U) (i:U∈H):#U=b:=by rw[<-show dW b G0=H from(Z.1 e).2] at i;exact(Z.1 i).2.1
 have z:=g.big;have a(r:I) (l:r<=1.511):bE n r<=N (1.515*O n)/2:=by
  rw[bE,mU (by linarith[(bw g).1]),dC (by norm_num),
   <-DA (show(0:I)<2 by norm_num),<-lB,Dy]
  linarith[hI,J l (show 0<=O n by linarith)]
 rcases u with ⟨l,j,r,f,rfl⟩|⟨_,M,K,r,f,rfl⟩
 ·refine qe g t (B:=H) ?_ (An g l (AB hk) f.2.2.1 f.2.1)
   f.2.2.2.2.2.2.1 ?_ ?_ rfl
  ·linarith[f.2.2.1.1.1,g.mean,a x (by linarith)]
  ·intro i y
   change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at y;have⟨m,s,_⟩:=(Z.1 y).2;have⟨u,v,p⟩:=Z.1 m;have c:=gw.1 u;exact⟨c,⟨p,λ U i=>by rw[w U (c i)];omega⟩,by rw[v,kN f.1],FX f m,s⟩
  intro i j t;refine lt_of_le_of_lt ?_ t;apply J _ (Av _);have p:=fg 1000000;rw[nh,<-eZ];linarith[(bW (iB 1000000)).2 (by linarith:(1:I)<=0.02*N 1000000)]
 have⟨s,m,_⟩:=f.1;refine qe g t (B:=nF b H) ?_ f.2.2.2.1 f.2.2.2.2.2.1 ?_ (by rw[show(0.98:I)=98/100 by norm_num];exact λ _ _ y=>y) rfl
 ·have c:=card_sdiff_add_card_eq_card (show H⊆nF b H from fK)
  have v:=bZ (Nat.cast:Mm->I) c;push_cast at v;linarith[s.1,a (1+(x-1)+1/10000) (by linarith[g.hi]),a (53/100) (by norm_num)]
 intro i y;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at y;have⟨z,s,_⟩:=(Z.1 y).2;have⟨u,j,l⟩:=Z.1 z;have⟨v,d,_⟩:=Z.1 (Z.1 u).1;have c:=gw.1 v;refine⟨c,⟨d,λ U i=>?_⟩,l,j,s⟩;rcases bF.1 (c i) with o|o
 ·rw[w U o];omega
 rw[(Z.1 o).2.1];omega
end
end XR
section
variable {n b M K c j k l:Mm}{r:fB}{P Q H D:Ac n}{R W U V:Y n}
 {t x y Z0:I} {u a w:Y n->I}
def Ha(r:fB)(c l:Mm):I:=
 (∑i∈Icc 1 c,(r i:I)*(i.choose l))*l.factorial
lemma Hb:0<=Ha r c l:=by unfold Ha;positivity
lemma Hc(q:Q∈dF R K c r)(U:Y n)(l:Mm):
 (#{W∈U.powersetCard l|FY W Q}:I)*l.factorial<=Ha r c l:=by
 let h:{W∈U.powersetCard l|FY W Q}⊆Q.biUnion (λ V=>V.powersetCard l):=by intro W h;have⟨z,V,v,s⟩:=Z.1 h;exact bN.2 ⟨V,v,ah.2 ⟨s,(ah.1 z).2⟩⟩
 apply J _ (Av _);apply aM (aB.2 ((aC h).trans ek));simp only[aP,fu];exact(FO q λ i=>(i.choose l:I)).le
def qz(e:Ef (Fin n))(P:Ac n):=P.image λ U=>U.image e
lemma Hd{e:Ef (Fin n)}(i:Ee e)(P:Ac n):qz e (qz e P)=P:=by simp[qz,Cm,Function.comp_def,i _]
lemma He{e:Ef (Fin n)}(_i:Ee e)(h:FY W Q):
 FY (W.image e) (qz e Q):=by have⟨V,v,s⟩:=h;exact⟨_,hS _ v,Cn _ s⟩
lemma Hf{e:Ef (Fin n)}(i:Ee e)(T:R.image e=R)
 (q:Q∈dF R K c r):qz e Q∈dF R K c r:=by
 let m(S:Ac n):#(qz e S)=#S:=
  BS _ (λ U V a=>by
   simpa[Cm,Function.comp_def,i _] using bZ (λ W:Y n=>W.image e) a)
 simp only[dF,kJ,Z,hR,jF] at q ⊢;obtain⟨⟨d,s,k,h⟩,g⟩:=q;refine⟨⟨?_,?_,(m _).trans k,?_⟩,?_⟩
 ·intro A ha B hb ne
  obtain⟨X,hx,rfl⟩:=bG.1 ha;obtain⟨Y0,hy,rfl⟩:=bG.1 hb;apply bg.2;intro z a b;obtain⟨u,hu,rfl⟩:=bG.1 a;have⟨v,hv,t⟩:=bG.1 b;exact bg.1 (d hx hy (by grind)) hu ((e.injective t)▸hv)
 ·calc
   _=(fz Q).image e:=by ext a;simp[fz,qz];grind
   _=R:=by rw[s,T]
 ·intro A ha
  obtain⟨X,hx,rfl⟩:=bG.1 ha;rw[BS _ e.injective];exact h X hx
 intro j hj;let z:{A∈qz e Q|#A=j}=qz e {A∈Q|#A=j}:=by
  simp only[qz,filter_image,BS _ e.injective]
 rw[z,m,g j hj]
lemma Hg(s:W⊆R\fz D)(t:U⊆R\fz D)(c:#W=#U):
 ∃e:Ef (Fin n),Ee e∧R.image e=R∧W.image e=U∧
  ∀A∈D,A.image e=A:=by
 let h:#(W\U)=#(U\W):=by rw[kH,kH,cU,c]
 let g:↥(W\U)≃↥(U\W):=equivOfCardEq h;let f:=λ a:Fin n=>if w:a∈W\U then (g ⟨a,w⟩).val else
  if u:a∈U\W then (g.symm ⟨a,u⟩).val else a
 let T (a:↥(W\U)):f a=g a:=Er a.2;let V(a:↥(U\W)):f a=g.symm a:=by
  let z:a.val∉W\U:=λ l=>(ag.1 a.2).2 (ag.1 l).1;unfold f;rw[Ep z,Er a.2]
 let Z:Ee f:=by
  intro a;by_cases p:a∈W\U
  ·rw[show f a=_ from T ⟨a,p⟩,V,g.symm_apply_apply]
  by_cases q:a∈U\W
  ·rw[show f a=_ from V ⟨a,q⟩,T,g.apply_symm_apply]
  let e:f a=a:=by unfold f;rw[Ep p,Ep q]
  rw[e,e]
 let e:Ef (Fin n):=⟨f,f,Z,Z⟩;let X(A B:Y n) (h:∀a,a∈A↔f a∈B):A.image e=B:=by
  ext a;exact⟨λ l=>by obtain⟨b,bh,rfl⟩:=bG.1 l;exact(h b).1 bh,
   λ l=>bG.2 ⟨f a,(h _).2 (by rwa[Z a]),Z a⟩⟩
 refine⟨e,Z,X _ _ ?_,X _ _ ?_,λ A ha=>X _ _ ?_⟩
 ·intro a
  let r(a) (u:a∈R):f a∈R:=by
   unfold f;split
   ·exact(ag.1 (t (ag.1 (g _).2).1)).1
   split
   ·exact(ag.1 (s (ag.1 (g.symm _).2).1)).1
   exact u
  exact⟨r a,λ l=>Z a▸r _ l⟩
 ·intro a
  unfold f;split
  ·exact iff_of_true (ag.1 (by assumption:a∈W\U)).1 (ag.1 (g _).2).1
  split
  ·exact iff_of_false (ag.1 (by assumption:a∈U\W)).2 (ag.1 (g.symm _).2).2
  grind
 intro a;let r(b) (u:b∈A):f b=b:=by
  let z:b∈fz D:=bN.2 ⟨A,ha,u⟩;let y:b∉W:=λ l=>(ag.1 (s l)).2 z;let x:b∉U:=λ l=>(ag.1 (t l)).2 z;simp[f,y,x]
 exact⟨λ l=>by rwa[r a l],λ l=>by have:=r _ l;rw[Z a] at this;rwa[this]⟩
def qg(R:Y n)(K c:Mm)(r:fB)(D:Ac n):=
 (dF R K c r).filter λ Q=>FZ Q D
lemma Hh(s:W⊆R\fz D):
 (#(qg R K c r (insert W D)):I)*(R\fz D).card.descFactorial #W<= #(qg R K c r D)*Ha r c #W:=by
 let B:=(R\fz D).powersetCard #W;let S:=qg R K c r D;let e(U:Y n) (X:U∈B): #(qg R K c r (insert W D))=#{Q∈S|FY U Q}:=by
  have⟨e,i,h,y,z⟩:=Hg s (ah.1 X).1 (ah.1 X).2.symm;let m(Q) (q:Q∈S):qz e Q∈S:=by have⟨p,d⟩:=Z.1 q;exact Z.2 ⟨Hf i h p,λ A ha=>z A ha▸He i (d A ha)⟩
  let a:qg R K c r (insert W D)=S.filter λ Q=>FY W Q:=by ext Q;simp only[S,qg,Z];simp only[FZ,Ck];tauto
  rw[a];apply card_bij' (λ Q _=>qz e Q) (λ Q _=>qz e Q) _ _ (λ Q _=>Hd i Q) (λ Q _=>Hd i Q)
  ·intro Q q
   have⟨v,w⟩:=Z.1 q;exact Z.2 ⟨m Q v,y▸He i w⟩
  intro Q q;have⟨v,w⟩:=Z.1 q;let V:U.image e=W:=by rw[<-y];simp[Cm,Function.comp_def,i _]
  exact Z.2 ⟨m Q v,V▸He i w⟩
 let h:(#B:I)*#(qg R K c r (insert W D))=
   ∑Q∈S,(#{U∈B|FY U Q}:I):=by rw[<-aD,<-De];simp_rw[<-jM];rw[fE];exact aX rfl λ U X=>by rw[e U X,jM]
 let g:=aE (s:=S) λ Q q=>Hc (Z.1 q).1 (R\fz D) #W;rw[<-Dp,<-h,De,aD] at g;rw[Bx,ku];simp only[B,aP] at g;rw[cY (_:I) ((R\fz D).card.choose #W),<-aT,cY (_:I) ((R\fz D).card.choose #W)];exact g
lemma Hi(m s t:Mm):m.descFactorial (s+t)=m.descFactorial s*(m-s).descFactorial t:=by
 induction t with
 | zero=>simp
 | succ t ih=>rw[<-Nat.add_assoc,BA,BA,ih,Nat.sub_sub];ring
lemma Hj(d:ev D)(s:fz D⊆R):
 (#(qg R K c r D):I)*R.card.descFactorial (Gp D)<= #(dF R K c r)*Gm (λ W=>Ha r c #W) D:=by
 induction D using dH with
 | empty=>simp[qg,FZ,Gm,Gp]
 | @insert W D h ih=>
  let e:Gp D=#(fz D):=by
   rw[fz,iC (show(D:Set (Y n)).PairwiseDisjoint id from
    λ X x Y0 y=>d (kM x) (kM y))]
   rfl
  let u:fz D⊆R:=λ i hi=>by
   have⟨V,hv,z⟩:=bN.1 hi;exact s (bN.2 ⟨V,kM hv,z⟩)
  let a:W⊆R\fz D:=by intro i hi;refine ag.2 ⟨s (bN.2 ⟨W,iZ ..,hi⟩),?_⟩;intro l;have⟨V,hv,z⟩:=bN.1 l;exact bg.1 (d (iZ ..) (kM hv) (by rintro rfl;contradiction)) hi z
  let t:=ih (λ X x Y0 y=>d (kM x) (kM y)) u;let v:=Hh (K:=K) (c:=c) (r:=r) a;rw[dV u,<-e] at v;rw[show Gp (insert W D)=Gp D+#W by rw[Gp,Dk h,kV];rfl,
   Hi,ku,Gm,CN h]
  unfold Gm at t;linarith[J t (Hb (r:=r) (c:=c) (l:=#W)),J v (Av (R.card.descFactorial (Gp D)))]
variable {Ω:Mn (Ac n)}{f g:Ac n->I}
lemma Hk(h:ev D):#(fz D)=Gp D:=
 iC (h:(D:Set (Y n)).PairwiseDisjoint id)
lemma Hl(h:D∈Gb P R t):ev D∧fz D⊆R∧Gp D<=#R:=by
 have⟨v,d,_⟩:=Z.1 h;let s:fz D⊆R:=BJ.2 λ _ j=>(Z.1 (gw.1 v j)).2.2.1;exact⟨d,s,Hk d▸aC s⟩
lemma Hm(h:D∈Gb P R t){Y:Ac n}(s:Y⊆D):Y∈Gb P R t:=by have⟨v,d,y⟩:=Z.1 h;refine Z.2 ⟨gw.2 (s.trans (gw.1 v)),λ A a B b=>d (s a) (s b),?_⟩;exact(ao s (by intros;unfold large;split<;>positivity)).trans y
lemma Hn{x:I}(_hx:0<=x){D:Ac n}(h:∀W∈D,0<=u W)
 (p:∀W∈D,u W*Ha r c #W<=a W*x^#W):
 Gm u D*Gm (λ W=>Ha r c #W) D<=Gm a D*x^Gp D:=by unfold Gm Gp;rw[<-CP,<-lU,<-CP];exact CO (λ W z=>ak (h W z) Hb) p
lemma envelope(h:D∈Gb P R t)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0)
 (Y:0<=Z0) (X:∀W,0<=u W):
 charge Ω f u D*R.card.descFactorial (Gp D)<=
 Z0*(Gm u D*Gm (λ W=>Ha r c #W) D):=by
 let S:=dF R K c r;by_cases e:S.Nonempty
 case neg=>
  have:Ω=∅:=kK λ Q q=>e ⟨Q,(w Q q).1⟩;rw[this,charge,filter_empty,sum_empty,ei,eL];exact ak Y (ak (CQ λ _ _=>X _) (CQ λ _ _=>Hb))
 let b:0<(#S:I):=eJ.2 (cZ.2 e);let m:(∑Q∈Ω with FZ Q D,f Q)*#S<=#(qg R K c r D)*Z0:=by
  rw[Dp,<-aD,<-De];exact(aE (λ Q q=> (w Q (Z.1 q).1).2)).trans
   (ao (λ Q q=>Z.2
     ⟨(w Q (Z.1 q).1).1,(Z.1 q).2⟩) (λ _ _ _=>Y))
 have⟨d,s,_⟩:=Hl h;let p:0<=Gm u D:=CQ λ _ _=>X _;apply eG _ b;rw[charge];unfold S at *;linarith[E m (ak p (Av (R.card.descFactorial (Gp D)))),
  E (Hj (K:=K) (c:=c) (r:=r) d s) (ak p Y)]
def qB(P:Ac n)(R:Y n)(t:I)(Ω:Mn (Ac n))(f:Ac n->I)
 (u:Y n->I) (Z0:I)(l:Mm):Prop:=
 ∃(a:Y n->I) (z:I),0<=z∧(∀W,0<=a W)∧
  z*N (∑W∈Ga P R,a W)<=1.005*Z0∧
  ∀D∈Gb P R t,Gp D<=l->charge Ω f u D<=z*Gm a D
lemma Ho(w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=x)
 (Y:0<=x) (X:∀W,0<=u W) (U:∀W,0<=a W)
 (V:0<y)(T:y+l<=#R)
 (p:∀W∈Ga P R,u W*Ha r c #W<=a W*y^#W)
 (v:x*N (∑W∈Ga P R,a W)<=1.005*Z0):
 qB P R t Ω f u Z0 l:=by
 refine⟨a,x,Y,U,v,?_⟩;intro D h s;let m:0<((R.card.descFactorial (Gp D)):I):=eJ.2
  (Bz.2 (Hl h).2.2)
 apply eG _ m;refine(envelope h w Y X).trans ?_;rw[aT];apply E _ Y;refine(Hn V.le (λ _ _=>X _) (λ W hW=>p W (gw.1 (Z.1 h).1 hW))).trans ?_;apply E _ (CQ λ _ _=>U _);let j:y<=((#R+1-Gp D:Mm):I):=by let g:=(Hl h).2.2;rw[gX (by omega),nB];linarith[(aB (α:=I)).2 s]
 exact(kI V.le j _).trans (by exact_mod_cast jW #R (Gp D))
lemma Hp(X:∀Q∈dF R K c r,0<=g Q)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q<=g Q)
 (Y:∀W,0<=u W) (V:∀W,0<=a W)
 (v:(∑Q∈dF R K c r,g Q)*N (∑W∈Ga P R,a W)<=1.005*Z0)
 (p:∀D W,W∉D->insert W D∈Gb P R t->Gp (insert W D)<=l->
  u W*(∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q):
 qB P R t Ω f u Z0 l:=by
 refine⟨a,_,Dq X,V,v,?_⟩;intro D h s;unfold charge;let z:(∑Q∈Ω with FZ Q D,f Q)<=∑Q∈qg R K c r D,g Q:=
  (aE (λ Q q=>(w Q (Z.1 q).1).2)).trans
   (ao (λ Q q=>Z.2
     ⟨(w Q (Z.1 q).1).1,(Z.1 q).2⟩)
     (λ Q q _=>X Q (Z.1 q).1))
 refine(E z (show 0<=Gm u D from CQ λ _ _=>Y _)).trans ?_;clear z
 induction D using dH with
 | empty=>simp[Gm,qg,FZ]
 | @insert W D e ih=>
  let y:=ih (Hm h (fC ..)) (by rw[Gp,Dk e] at s;unfold Gp;omega);rw[Gm,Gm,CN e,CN e];unfold Gm at y;linarith[E y (V W),E (p D W e h s) (show 0<=∏i∈D,u i from
   CQ λ _ _=>Y _)]
def Hq(M:Mm)(z:I):=z+((M:I)-z)*O (((M:I)-z)/M)
lemma Hr{v:Mm}(mp:0<(M:I))(h:v<=M):
 (v:I)*O M-O (M.descFactorial v)<=Hq M v+1+O M:=by
 let i:0<(M.descFactorial v:I):=eJ.2 (Bz.2 h);let j:0<((M-v).factorial:I):=eJ.2 (BB _);let e:((M.descFactorial v):I)*(M-v).factorial=M.factorial:=by rw[cY,<-ku,jK h]
 let y:=bZ O e;rw[fj i.ne' j.ne'] at y;let a:=(facLog (P6 mp)).1;unfold Hq;rcases h.eq_or_lt with rfl|t
 ·simp at y ⊢
  linarith[lA (mR.2 (P6 mp):1<=(v:I))]
 let b:=(facLog (BI t)).2;let d:=gL ((eJ (α:=I)).2 (BI t))
  (aB.2 (cJ M v))
 rw[gX h] at b d;rw[ko (FE.2 (Bh.2 t)).ne' mp.ne'];linarith
lemma Hs{v:Mm}{m C:I}(mp:0<(M:I))(h:v<=M)
 (a:m<=v) (b:m<M)(p:1-O (((M:I)-m)/M)<=C):
 Hq M v<=Hq M m+C*(v-m):=by
 unfold Hq;let e:(M:I)-v<=M-m:=by linarith
 let t:O (((M:I)-v)/M)<=O (((M:I)-m)/M)∨(M:I)-v=0:=by
  rcases h.eq_or_lt with rfl|i
  ·right;ring
  exact Or.inl (gL (kL (FE.2 (Bh.2 i)) mp)
   (Ev e mp.le))
 let u:=J p (FD.2 a);rcases t with t|t
 ·linarith[E t (FD.2 (aB.2 h))]
 linarith[bZ (λ x=>x*O (((M:I)-v)/M)) t,bZ (λ x=>x*O (((M:I)-m)/M)) t]
def Ht(M c:Mm)(r:fB)(u p:Y n->I)(W:Y n):=
 u W*Ha r c #W/N (p W+#W*O M)
lemma Hu{p:Y n->I}(Z:∀W,0<=u W)(W:Y n):0<= Ht M c r u p W:=
 EA (ak (Z W) Hb) (iB _).le
lemma pay{Z:I}(mp:0<(#R:I))(X:0<=Z0)(V:∀W,0<=u W)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N Z)
 (h:D∈Gb P R t)(p:Y n->I)
 (y:Z+1+O #R+Hq #R (Gp D)+(∑W∈D,p W)<=x):
 charge Ω f u D<=Z0*N x*Gm (Ht #R c r u p) D:=by
 let d:0<((R.card.descFactorial (Gp D)):I):=eJ.2
  (Bz.2 (Hl h).2.2)
 let e:Gm u D*Gm (λ W=>Ha r c #W) D=
   Gm (Ht #R c r u p) D*N ((∑W∈D,p W)+Gp D*O #R):=by unfold Gp Gm;rw[fu,Dp,<-aH,my,<-CP,<-CP];exact prod_congr rfl λ W _=>(bI _ (iB _).ne').symm
 apply eG _ d;refine(envelope h w (ak X (iB _).le) V).trans ?_;rw[e];let z:N Z*N ((∑W∈D,p W)+Gp D*O #R)<=N x*R.card.descFactorial (Gp D):=by rw[<-lB,<-DJ (by positivity),fj (iB _).ne' d.ne',nj];linarith[Hr mp (Hl h).2.2]
 linarith[E z (show 0<=Z0*Gm (Ht #R c r u p) D from
  ak X (CQ λ _ _=>Hu V _))]
lemma q4{B:Mn (Ac n)}(s:B⊆(Ga P R).powerset)(p:∀W,0<=a W)
 (Z:0<=Z0)(z:x+(∑W∈Ga P R,a W)<= -7):
 (∑D∈B,Z0*N x*Gm a D)<=0.0025*Z0:=by
 let h:N (-7)<=0.0025:=by rw[nh,show(7:I)=(7:Mm)*(1:I) by norm_num,DB,<-eZ,bW (by positivity)];linarith[kI (by norm_num) DD.le 7]
 rw[<-CK,cY 0.0025,aT];apply E _ Z;refine aM ?_ ((Dy.2 z).trans h);rw[lB];apply E _ (iB _).le;refine(ao s (λ _ _ _=>CQ λ _ _=>p _)).trans ?_;rw[<-Fv,my];exact CO (λ i _=>dX FI (p i))
  (λ i _=>by rw[kV];exact fg _)
lemma Hv{S:I}(mp:0<(#R:I))(X:0<=Z0)(V:∀W,0<=u W)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N S)
 (U:qB P R t Ω f u Z0 l)(p q:Y n->I)
 (v:x+(∑W∈Ga P R,Ht #R c r u p W)<= -7)
 (z:y+(∑W∈Ga P R,Ht #R c r u q W)<= -7)
 (h:∀D∈Gb P R t,l<Gp D->
  let A:=S+1+O #R+Hq #R (Gp D)
  A+(∑W∈D,p W)<=x∨A+(∑W∈D,q W)<=y):Gq P R t Ω f u Z0:=by
 have⟨a,b,i,j,k,F⟩:=U;refine⟨l,a,b,i,j,k,F,?_⟩;let s:{D∈Gb P R t|l<Gp D}⊆(Ga P R).powerset:=
  (aJ ..).trans (aJ ..)
 let e:=q4 s (Hu V) X z;refine aM ?_ ((Ek (q4 s (Hu V) X v) e).trans (by linarith));rw[<-aH];refine aE λ D hD=>?_
 have⟨m,n⟩:=Z.1 hD;let T (p:Y _->I) (x:I):0<=Z0*N x*Gm (Ht #R c r u p) D:=
  ak (ak X (iB _).le) (CQ λ _ _=>Hu V _)
 rcases h D m n with a|a
 ·exact fG (pay mp X V w m p a) (T _ _)
 exact eS (T _ _) (pay mp X V w m q a)
structure Hw (M K c:Mm) where
 δ:I
 η:I
 C:I
 E0:I
 h:I
 dp:0<δ
 ep:0<η
 cp:2+η-O δ<=C
 cd:100<=C*δ
 cl:0<=C
 cost:3*C<=E0
 err:10*E0*K<=0.0001*η*δ*M
 hu:h<=0.02
 hd:h<=1.01*δ
 hc:h+((c:I)-(M:I)/K)*O 2/2<=0.825
variable (B:Hw M K c)
def qo(W:Y n):= -B.C*((#W:I)-large W)-2*B.η*large W
def q1(B:Hw M K c)(U:Y n):=
 let m:=(M:I)/K
 m*(-1+B.h+(FP #U-m*O 2)/2)-B.C*m+B.E0*((c:I)+1-#U)
def Hx(P:Ac n)(W:Y n):=if h:FY W P then h.choose else ∅
def Hy(P:Ac n)(W:Y n):=
 -B.C*((#W:I)-large W)+B.C*large W+
 if 3*L n<=2*(#W:I) then q1 B (Hx P W) else 0
lemma Hz{m:I}(mp:0<(M:I))(Y:m<=B.η*M)(Z:m<M)(p:0<= m):
 Hq M m<=B.η*m:=by
 let a:=cX (kL (FE.2 Z) mp);let e:((M:I)-m)/M-1= -m/M:=by field_simp;ring
 rw[e] at a;unfold Hq;refine(Ek EL (E a (FD.2 Z.le))).trans ?_;field_simp;linarith[E Y p]
lemma HA{a m:I}(mp:0<(M:I))(W:m<=a*M+3*K)
 (Z:m<M) (X:0<= m)(d:0.96*B.δ<=1-a):
 Hq M m+B.C*(m-a*M)<=M*(a+(1-a)*O (1-a))+6*B.C*K:=by
 let dp:0<1-a:=by linarith[B.dp]
 let Y:=B.cl;let cd:1<=B.C*(1-a):=by linarith[B.cd,E d Y]
 let o:1-O (1-a)<=B.C:=by let i:=cX (one_div_pos.2 dp);rw[ko one_ne_zero dp.ne',mY] at i;linarith[(bW dp).2 cd]
 let y:0<((M:I)-m)/M:=kL (FE.2 Z) mp;let t:0<=3*B.C*K:=by positivity
 rcases jC (a*M) m with v|v
 ·let i:=gL y (by rw[bW mp];linarith:((M:I)-m)/M<=1-a)
  unfold Hq;linarith[E i (FD.2 Z.le),J o (FD.2 v),E W Y]
 let j:=cX (kL y dp);rw[ko y.ne' dp.ne',div_div] at j;let f:O (((M:I)-m)/M)-O (1-a)<=B.C*(a*M-m)/M:=by refine j.trans ?_;field_simp;linarith[J cd (FD.2 v)]
 let s:=E f (FD.2 Z.le);let r:((M:I)-m)*(B.C*(a*M-m)/M)<=B.C*(a*M-m):=by refine(J (eD _ X) (EA (ak Y (FD.2 v)) mp.le)).trans_eq ?_;rw[gZ _ mp.ne']
 let l:O (1-a)<=1:=by linarith[cX dp,show 0<=a from Fh (X.trans v) mp]
 unfold Hq;linarith[J l (FD.2 v)]
def qR(B:Hw M K c):=0.0001*B.η*B.δ*M
lemma HB{a m z:I}(mp:0<(M:I))(V:m<=a*M+3*K)
 (W:B.η*M<= m) (T:m<=(1-B.δ)*M)(U:B.η<=2*a)
 (X:a*(-1+B.h)+z/2<=0)
 (Y:0.96*B.δ<=1-a->a*B.h+z/2+(1-a)*O (1-a)<= -0.003*a*(1-a)):
 Hq M m+B.C*(m-a*M)+M*(a*(-1+B.h)+z/2)+4*B.E0*K<= -qR B:=by
 let Z:=B.cl;let a₀:0<=a:=by linarith[B.ep]
 let m₀:0<= m:=(ak B.ep.le mp.le).trans W;let lt:m<M:=by linarith[lQ B.dp mp]
 unfold qR;by_cases d:0.96*B.δ<=1-a
 ·let f:0.48*B.η*B.δ<=a*(1-a):=by linarith[J U B.dp.le,E d a₀]
  linarith[HA B mp V lt m₀ d,J (Y d) mp.le,J f mp.le,
   B.err,J B.cost (Av K),ak (ak B.ep.le B.dp.le) mp.le,
   ak Z (Av K)]
 let w:Hq M m<=M:=by
  unfold Hq;let g:=log_nonpos (EA (FD.2 lt.le) mp.le)
   ((Ex mp).2 (eD _ m₀))
  linarith[Fb (FD.2 lt.le) g]
 let l:B.η+B.δ<=1:=by apply eG _ mp;linarith
 let k:0.0001*B.η*B.δ*M<=M:=by
  refine(J ?_ mp.le).trans_eq (Fp _);nlinarith[B.ep,B.dp,bk (by linarith[B.dp]:B.η<=1)
   (by linarith[B.ep]:B.δ<=1) B.dp.le FI]
 let g:m-a*M<= -0.04*B.δ*M:=by linarith[J (iV d) mp.le]
 linarith[E g Z,J B.cd mp.le,E X mp.le,B.err]
variable {A:Ac n}
lemma HC(Z:nK n M K c)(R:Ag n M K c r)
 {S:Y n} (W:P∈dF S K c r) (T:#S=M) (s:A⊆P)
 {m:I} (N:B.η*M<= m) (Q:m<=(1-B.δ)*M) (G:m<=#A*(c:I)):
 Hq M m+B.C*m+(∑U∈A,q1 B U)<= -qR B:=by
 let a:=FT K A;let μ:=(M:I)/K;let kp:=Z.kp;let mp:=Z.mp;let H:(#A:I)*μ=a*M:=by unfold a μ FT;ring
 let X:=qc W;let e:=X.1.2.2.2.1;let k:(#A:I)<=K:=aB.2 ((aC s).trans_eq e);let V(U) (v:U∈P):(#U:I)<=c:=aB.2 (X.1.2.2.2.2 U v).2;let sum:(∑U∈P,(#U:I))=M:=by rw[<-fu];exact bZ (Nat.cast:Mm->I) ((Hk X.1.2.1).symm.trans ((bZ card X.1.2.2.1).trans T))
 let d:(∑U∈A,((c:I)+1-#U))<=4*K:=by refine(ao s (λ U v _=>by linarith[V U v])).trans ?_;rw[bC,De,aD,sum,e];linarith[(dC kp).1 Z.low]
 let p:B.η<=2*a:=by apply eG _ mp;linarith[E (by unfold μ;linarith[Z.low,Z.big]:(c:I)<=2*μ) (Av #A)]
 let q:m<=a*M+3*K:=by linarith[E Z.low (Av #A)]
 let z:a*(-1+B.h)+FS M K A/2<=0:=by
  let i:(∑U∈A,FP #U)<=#A*((c:I)*O 2):=by rw[<-aD,<-De];exact aE λ U v=>J (V U (s v)) qL
  apply eG _ kp;unfold a FT FS;rw[show ∀x y:I,(x+y)*K=x*K+y*K from λ x y=>jq ..,ik,
   bI _ kp.ne',du,bI _ kp.ne']
  linarith[E B.hc (Av #A),Av (α:=I) #A]
 let b:=HB B mp q N Q p z (λ y=>FV Z R W s
  (by change 0<a;linarith[B.ep]) (by linarith[B.dp]) B.hu (by linarith[B.dp,B.hd]) B.hc)
 let L:(∑U∈A,q1 B U)=M*(a*(-1+B.h)+FS M K A/2)-B.C*(a*M)+
   B.E0*(∑U∈A,((c:I)+1-#U)):=by unfold q1;simp only[aH,bC,<-CK,<-lS,De,aD];unfold a FT FS;ring
 rw[L];linarith[E d (by linarith[B.cost,B.cl]:0<=B.E0)]
lemma HD(v:W∈Ga P R):Hx P W∈P∧W⊆Hx P W:=by let y:=(Z.1 v).2.2.2;rw[Hx,Er y];exact y.choose_spec
lemma HF{F:Ac n}(h:F⊆Ga P R)(s:∀U∈P,(#U:I)<=c)(d:ev F)
 (l:(c:I)<3*L n) (g:∀W∈F,3*L n<=2*(#W:I)):
 gr (Hx P) (F:Set (Y n)):=by intro W w V v eq;by_contra ne;let q:W∪V⊆Hx P V:=mN (eq▸(HD (h w)).2) (HD (h v)).2;let k:=(aB.2 (aC q)).trans (s _ (HD (h v)).1);rw[cQ (d w v ne),dI] at k;linarith[g W w,g V v]
lemma HG(N:nK n M K c)(x:Ag n M K c r)
 {S:Y n} (T:P∈dF S K c r) (G:#S=M) (q:#R=M)
 (H:t<=(1-B.δ)*M) (d:(c:I)<3*L n)
 (h:D∈Gb P R t)(v:l<Gp D):
 Hq M (Gp D)+(∑W∈D,qo B W)<= -B.η*l∨
 Hq M (Gp D)+(∑W∈D,Hy B P W)<= -qR B:=by
 have⟨y,g,j⟩:=Z.1 h;have⟨_,_,p⟩:=Hl h;rw[q] at p;let m:=∑W∈D,large W;let mp:=N.mp;let k:0<= m:=Dq λ _ _=>by unfold large;split<;>positivity
 let u:m<=(1-B.δ)*M:=j.trans H;let l₁:m<M:=by linarith[lQ B.dp mp]
 let a:m<=(Gp D:I):=by unfold Gp;rw[fu];exact aE λ _ _=>by unfold large;split<;>simp
 let b:1-O (((M:I)-m)/M)<=B.C-B.η:=by linarith[B.cp,gL B.dp (by rw[dC mp];linarith:B.δ<=((M:I)-m)/M)]
 let z:=Hs mp p a l₁ b;let e:(∑W∈D,(#W:I))=Gp D:=fu .. |>.symm;rcases jC m (B.η*M) with i|i
 ·left
  simp only[qo,bC,<-CK,e];change _+(-B.C*((Gp D:I)-m)-2*B.η*m)<=_;linarith[Hz B mp i l₁ k,E (aB.2 v.le) B.ep.le]
 right;let F:=D.filter λ W=>3*L n<=2*(#W:I)
 let A:=F.image (Hx P);let s:F⊆D:=aJ ..;let V:=s.trans (gw.1 y);let o:A⊆P:=image_subset_iff.2 λ _ w=>(HD (V w)).1;let Q(U) (v:U∈P):(#U:I)<=c:=by let T:=qc T;exact aB.2 (T.1.2.2.2.2 U v).2
 let X:=HF V Q (λ _ w _ v=>g (s w) (s v)) d (λ _ w=>(Z.1 w).2);let am:m<=#A*(c:I):=by
  rw[show #A=#F from eY X,<-aD,<-De];unfold m large;rw[<-bv];exact aE λ W w=>(aB.2 (aC (HD (V w)).2)).trans
   (Q _ (HD (V w)).1)
 let J:=HC B N x T G o i u am;unfold A at J;rw[gV X] at J;simp only[Hy,aH,bC,<-CK,e,<-bv];change _+(-B.C*((Gp D:I)-m)+B.C*m+(∑W∈F,q1 B (Hx P W)))<=_;linarith[E (FD.2 a) B.ep.le]
def HH(P:Ac n)(R:Y n)(r:fB)(t:I)(u:Y n->I)(l:Mm)(G0:I):=
 t<=(1-B.δ)*M∧
 G0+1+O #R-B.η*l+(∑W∈Ga P R,Ht #R c r u (qo B) W)<= -7∧
 G0+1+O #R-qR B+(∑W∈Ga P R,Ht #R c r u (Hy B P) W)<= -7
lemma HI(V:nK n M K c)(G:Ag n M K c r)
 {S:Y n} (F:P∈dF S K c r) (H:#S=M) (Z:#R=M)
 (E:(c:I)<3*L n)(T:0<=Z0) (O:∀W,0<=u W) {U:I}
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N U)
 (X:qB P R t Ω f u Z0 l)(J:HH B P R r t u l U):
 Gq P R t Ω f u Z0:=by
 have⟨tc,v,z⟩:=J;refine Hv (by rw[Z];exact V.mp) T O w X _ _ v z ?_;intro D h y;dsimp only;rw[Z];rcases HG B V G F H Z tc E h y with a|a
 ·left;linarith
 right;linarith
def HJ(S R:Y n)(l:Mm):=(S.powersetCard l).filter λ W=>¬W⊆R
lemma HK(X:Q∈dF R K c r)(S:Y n)(U:1<=c):
 ((#{W∈HJ R S 2|FY W Q}:I)=dD c r-(G Q∩aI S).card)∧
 ((#{W∈HJ R S c|FY W Q}:I)=(r c:I)-ey c Q S):=by
 let h:=qc X;have a(V) (v:V∈Q):V⊆R:=by rw[<-h.1.2.2.1];exact λ i j=>bN.2 ⟨V,v,j⟩
 have e:{W∈HJ R S 2|FY W Q}=G Q\(G Q∩aI S):=by
  ext W;simp only[ag,aR,HJ,Z];simp only[FY,G,bN,aI,ah];constructor
  ·rintro⟨⟨⟨p,k⟩,d⟩,V,v,w⟩
   exact⟨⟨V,v,w,k⟩,λ l=>d l.2.1⟩
  rintro⟨⟨V,v,w,k⟩,d⟩;exact⟨⟨⟨w.trans (a V v),k⟩,λ l=>d ⟨⟨V,v,w,k⟩,l,k⟩⟩,V,v,w⟩
 have b:Q.filter (λ W=>#W=c∧W⊆S)⊆Q.filter (λ W=>#W=c):=
  λ _ y=>Z.2 ⟨(Z.1 y).1,(Z.1 y).2.1⟩
 have d:{W∈HJ R S c|FY W Q}=
   {W∈Q|#W=c}\{W∈Q|#W=c∧W⊆S}:=by
  ext W;simp only[ag,HJ,Z];simp only[FY,ah];constructor
  ·rintro⟨⟨⟨p,k⟩,d⟩,V,v,w⟩
   have T:=aL w ((h.1.2.2.2.2 V v).2.trans_eq k.symm);subst V;exact⟨⟨v,k⟩,λ z=>d z.2.2⟩
  rintro⟨⟨v,k⟩,d⟩;exact⟨⟨⟨a _ v,k⟩,λ l=>d ⟨v,k,l⟩⟩,W,v,Subset.refl _⟩
 constructor
 ·rw[e,dV aN,gX (aC aN),GB X]
 rw[d,dV b,gX (aC b),h.2 c (fo.2 ⟨U,EL⟩)];have z:((#{W∈Q|#W=c∧W⊆S}):I)=ey c Q S:=by unfold ey num;congr 2;ext;simp
 rw[z]
lemma HL(_gp:∀Q∈dF R K c r,0<=g Q)(A:Ac n)
 (p:∀W∈A,(∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q):
 (∑Q∈dF R K c r,g Q* #{W∈A|FY W Q})<=(∑W∈A,a W)*∑Q∈dF R K c r,g Q:=by
 let e(Q:Ac n):g Q* #{W∈A|FY W Q}=∑W∈A,if FY W Q then g Q else 0:=by rw[<-bv,De,aD,cY]
 simp_rw[e];rw[fE,Dp];refine aE λ W v=>?_;refine aM ?_ (p W v);rw[<-bv,qg];apply gN;congr 1;ext Q;simp[FZ]
def HM(c:Mm)(β q:I)(S:Y n)(Q:Ac n):=
 β*#(G Q∩aI S)+q*ey c Q S
lemma HN{β q C:I}{S:Y n}(O:1<=c)
 (M:0<=β)(U:0<=q)
 (X:∀Q∈dF R K c r,0<=g Q)
 (p:∀W∈R.powerset,2<=#W->#W<=c->
  (∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q)
 (V:2<=c)
 (h:C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
  β*dD c r+q*r c+0.001):
 (∑Q∈dF R K c r,g Q)*N (-0.001)<=
 ∑Q∈dF R K c r,g Q*N (HM c β q S Q-C):=by
 let F:=dF R K c r;let d(l:Mm) (P:2<=l) (T:l<=c):=HL (a:=a) X (HJ R S l)
  (λ W w=>by
   have⟨w,e⟩:=ah.1 (Z.1 w).1;exact p W (gw.2 w) (e.symm▸P) (e.symm▸T))
 let k:(∑Q∈F,g Q*(C-HM c β q S Q-0.001))<=0:=by
  let e:(∑Q∈F,g Q*(C-HM c β q S Q-0.001))=
    (∑Q∈F,g Q)*(C-β*dD c r-q*r c-0.001)+
    β*(∑Q∈F,g Q* #{W∈HJ R S 2|FY W Q})+
    q*(∑Q∈F,g Q* #{W∈HJ R S c|FY W Q}):=by
   rw[Dp,CK,CK,<-aH,<-aH];refine aX rfl λ Q q0=>?_;have⟨u,v⟩:=HK q0 S O;rw[u,v,HM];ring
  rw[e];unfold F;linarith[E (d 2 EL V) M,E (d c V EL) U,J h (Dq X)]
 let z:(∑Q∈F,g Q)<=∑Q∈F,g Q*N (HM c β q S Q-C+0.001):=by apply aM (b:=(∑Q∈F,g Q)-(∑Q∈F,g Q*(C-HM c β q S Q-0.001))) (by linarith);rw[<-bC];apply aE;intro Q hQ;linarith[E (fg (HM c β q S Q-C+0.001)) (X Q hQ)]
 refine(J z (iB (-0.001)).le).trans_eq ?_;rw[Dp];exact aX rfl λ Q _=>by rw[aT,<-lB,add_neg_cancel_right]
def HO(c:Mm)(x y:I)(W:Y n):=N (Gk c x y W)-1
lemma HP(X:0<=x)(Z:0<=y)(W:Y n):0<= HO c x y W:=by apply FD.2;rw[nx];unfold Gk d;split<;>positivity
def HQ(n M c:Mm)(r:fB)(N0:I):=
 let f:=dD c r
 N (-f*O 2-f^2/(2*N0)-(r c:I)^2/(2*nu M c)-r c*n/AS c)
def qK(n M c:Mm)(r:fB):=(dD c r)^2/d n+(r c:I)^2/nu M c
def HR(H:Ac n)(c:Mm)(r:fB):Y n->I:=
 HO c (O 2+2*dD c r/d n) (2*((r c:I)/nu #(cC H) c)+2*n/AS c)
def HS(H P:Ac n)(R:Y n)(M K c:Mm)(r:fB):=
 let u:=HR H c r
 ∃(l:Mm) (B:Hw M K c),l<M∧
 (∑W∈Ga P R,u W*Ha r c #W/((M:I)-l)^#W)<=qK n M c r+0.001∧
 HH B P R r ((1-N (-1000000))*M) u l (-qK n M c r)
lemma HT{a b:I}(h:a<=b+0.001):N (-b)*N a<=1.005:=by rw[<-lB,<-DJ (by norm_num)];let t:=cX (by norm_num:0<(1.005:I)⁻¹);rw[lF] at t;linarith
lemma HU{Z:Mn (Ac n)}(h:A∈Z)(t:I): #Z*AK M c r*t/#Z=AK M c r*t:=by let e:0<(#Z:I):=eJ.2 (cZ.2 ⟨_,h⟩);field_simp
lemma HV(Z:Ag n M K c r)(Y:#R=M):
 (#(dF R K c r):I)=AK M c r:=by rw[<-Y];exact(L40_s2 Z.1 (Z.2.1.trans Y.symm)).1
variable {i:gS n}{S:Y n}
lemma HW(h:bs n b x):2<=b-1∧((b-1:Mm):I)<3*L n:=by
 let t:=(dN h.big).1;let u:3<=b:=by exact_mod_cast (by linarith[h.bL.1]:(3:I)<=b)
 exact⟨by omega,by linarith[h.bL.2,(aB (α:=I)).2 (cJ b 1)]⟩
lemma HX(J:bs n b x)(z:x<=996/1000)(w:kU n k)
 (Y:mI b k H j r)
 (U:∀i∈(AW b k H j r).C,∀A∈AG H j,
   HS H i.2 (cC A) (n-b*j) (k-j) (b-1) r):GM b k H j r:=by
 let c:=b-1;let M:=n-b*j;let K:=k-j;let u:=HR H c r;let y:=qK n M c r;let v:=HQ n M c r (d n);let S:=AK M c r*v;let F:=dD c r;let q:=(r c:I)/nu #(cC H) c;let g:=O 2+2*F/d n;let h:=2*q+2*n/AS c;let o:=HW J;let e:=Y.2.2.2.2.2.2.1;let ef:0<=F:=(fR e (by omega)).2.2.1
 let L:∀W,0<=u W:=HP (by
  have:0<=O 2:=qL;unfold d;positivity) (by unfold AS nu;positivity)
 let P:0<=S:=ak (AJ ..).le (iB _).le;let D:=stats J.big (An J z (AB w) Y.2.2.1 Y.2.1);intro i hi A ha;have⟨l,B,lt,v1,v2⟩:=U i hi A ha;let T:=AW b k H j r;let R:=cC A;let G:=(dF R K c r).filter (gR H);let s:T.norm/#(AG H j)=S:=HU ha v;let a:∀Q∈G,Q∈dF R K c r∧Gr T i A c g h Q*#(dF R K c r)<=S*N (-y):=by
  intro Q t;refine⟨(Z.1 t).1,?_⟩;rw[HV e (FX Y ha)];let V:=dS i.2 Q;let X:=bigJ c i.2 Q;change v*N (V*O 2-F^2/d n-(r c:I)^2/nu M c+2*F*V/d n+2*q*X+2*X*n/AS c) /
    N (V*g+X*h)*_<=_
  rw[hJ,<-DG];let m:V*O 2-F^2/d n-(r c:I)^2/nu M c+2*F*V/d n+2*q*X+2*X*n/AS c-(V*g+X*h)= -y:=by unfold g h y qK F;ring
  rw[m];unfold S;exact gN (by ring)
 change Gq i.2 R _ G (Gr T i A c g h) u (T.norm/#(AG H j));rw[s];change i∈lZ (AG H j) K c r (gR H) at hi;have⟨d,p,_⟩:=(Z.1 hi).2;refine HI B D e p (FX Y d) (FX Y ha) o.2 P L a ?_ v2;let cp:0<(M:I)-l:=FE.2 (Bh.2 lt);refine Ho (y:=(M:I)-l) (a:=λ W=>u W*Ha r c #W/((M:I)-l)^#W)
  a (ak P (iB _).le) L
  (λ W=>EA (ak (L W) Hb) (by positivity)) cp
  (by rw[FX Y ha];unfold M;linarith) (λ W _=>gN (bI _ (by positivity)).symm) ?_
 rw[aT,cY 1.005];exact E (HT v1) P
def HY(b c:Mm)(H:Ac n)(R:Y n)(β q C:I)(Q:Ac n):=
 iF b H Q*N (C-HM c β q R Q)
def HZ(P:Ac n)(R:Y n)(K c:Mm)(r:fB)(g:Ac n->I)
 (a:Y n->I) (t:I)(l:Mm):=
 (∀W,0<=a W)∧
 (∀W∈R.powerset,2<=#W->#W<=c->
    (∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q)∧
 ∀D W,W∉D->insert W D∈Gb P R t->Gp (insert W D)<=l->
  (∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q
def Ia(R:Y n)(K c:Mm)(r:fB)(g:Ac n->I)(a:Y n->I)(l:Mm):=
 (∀W,0<=a W)∧
 ∀W⊆R,2<=#W->#W<=c->
 ∃(e:Y n->Ef (Fin n)) (w:Y n->Ac n->I),
 (∀U∈R.powersetCard #W,Ee (e U)∧R.image (e U)=R∧
   W.image (e U)=U∧∀X:Y n,M8 X W->M8 X U->X.image (e U)=X)∧
 (∀U Q,0<=w U Q)∧
 (∀Q∈dF R K c r,(∑U∈R.powersetCard #W with FY U Q,w U Q)<=a W)∧
 ∀X⊆R,#X<=l->M8 X W->∀Q∈dF R K c r,FY W Q->
   g Q<=∑U∈(R\X).powersetCard #W,w U (qz (e U) Q)*g (qz (e U) Q)
lemma Ib(O:∀Q∈dF R K c r,0<=g Q)
 (m:Ia R K c r g a l) (T:W⊆R)(S:2<=#W) (P:#W<=c)
 (s:fz D⊆R) (v:#(fz D)<=l)(d:M8 (fz D) W):
 (∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q:=by
 have⟨e,w,o,z,h,b⟩:=m.2 W T S P;let A:=(R\fz D).powersetCard #W;let F:=qg R K c r D;let j:A⊆R.powersetCard #W:=bD aO;let N(U:Y n):qg R K c r (insert U D)=F.filter λ Q=>FY U Q:=by ext Q;simp only[F,qg,Z];simp only[FZ,Ck];tauto
 rw[N W];refine(aE (λ Q q=>b _ s v d Q (Z.1 (Z.1 q).1).1 (Z.1 q).2)).trans ?_;rw[fE]
 calc
  _=∑U∈A,∑Q∈F with FY U Q,w U Q*g Q:=by
   refine aX rfl λ U u=>?_;have⟨i,p,y,t⟩:=o U (j u);let V(Q) (q:Q∈F):qz (e U) Q∈F:=by
    have⟨k,f⟩:=Z.1 q;refine Z.2 ⟨Hf i p k,λ X x=>?_⟩;let l:X⊆fz D:=λ _ b=>bN.2 ⟨_,x,b⟩;let a:=t X (d.mono_left l) ((disjoint_sdiff_self_right.mono_right
     (ah.1 u).1).mono_left l)
    exact a▸He i (f X x)
   refine sum_bij' (λ Q _=>qz (e U) Q) (λ Q _=>qz (e U) Q) ?_ ?_
    (λ Q _=>Hd i Q) (λ Q _=>Hd i Q) (λ Q _=>rfl)
   ·intro Q q
    have⟨k,f⟩:=Z.1 q;let z:=He i f;rw[y] at z;exact Z.2 ⟨V Q k,z⟩
   intro Q q;have⟨k,f⟩:=Z.1 q;let a:U.image (e U)=W:=(bZ (λ L:Y n=>L.image (e U)) y.symm).trans
    (by simp[Cm,Function.comp_def,i _])
   exact Z.2 ⟨V Q k,a▸He i f⟩
  _<=_:=by
   simp only[bv];rw[fE,CK];refine aE λ Q q=>?_;rw[<-bv,<-Dp];let i:=(Z.1 q).1;exact J ((ao (jS _ j)
    (λ _ _ _=>z _ _)).trans (h Q i)) (O Q i)
lemma Ic(Y:∀Q∈dF R K c r,0<=g Q)(m:Ia R K c r g a l)
 (T:∀U∈P,#U<=c):HZ P R K c r g a t l:=by
 refine⟨m.1,?_,?_⟩
 ·intro W w u v
  let b:=Ib (D:=∅) Y m (gw.1 w) u v
   (by simp[fz]) (by simp[fz]) (by simp[fz])
  let e:qg R K c r ∅=dF R K c r:=by simp[qg,FZ]
  rwa[e] at b
 intro D W i j v;have⟨s,d,_⟩:=Z.1 j;have⟨u,h,V,a,p⟩:=(Z.1 (gw.1 s (iZ W D))).2;have⟨_,b,_⟩:=Hl (Hm j (fC ..));refine Ib Y m h u ((aC p).trans (T V a)) b ?_ ?_
 ·rw[Hk (λ _ x _ y=>d (kM x) (kM y))]
  rw[Gp,Dk i] at v;unfold Gp;omega
 apply bg.2;intro i hi t;have⟨V,y,m⟩:=bN.1 hi;exact bg.1 (d (kM y) (iZ ..) (by rintro rfl;contradiction)) m t
lemma Ie(h:∀Q∈Ω,f Q=g Q)(m:Gq P R t Ω g u Z0):Gq P R t Ω f u Z0:=by
 let e:charge Ω f u=charge Ω g u:=by
  funext D
  unfold charge;rw[aX (f:=f) (g:=g) (s₁:=Ω.filter λ Q=>FZ Q D) rfl
   (λ Q q=>h Q (Z.1 q).1)]
 unfold Gq;rw[e];exact m
def If(b c:Mm)(H:Ac n)(S:Y n)(β q C:I)(Q:Ac n):=
 if dS H Q<=bE n (55/100) then HY b c H S β q C Q else 0
def Ig(b:Mm)(y:I)(H P:Ac n)(S R:Y n)(M K:Mm)(r:fB):=
 let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let Y0:=HM c β q R P;let g:=If b c H S β q C;let u:=HO c (O 2+bE n (-45/100)) 0;let t:=98/100*(M:I)
 ∃(l:Mm) (B:Hw M K c) (G0:I) (a:Y n->I),
 (∀Q∈dF R K c r,iU b H Q-> g Q<=lY b H K r R*N G0)∧
 Ia R K c r g a l∧
 C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
   β*dD c r+q*r c+0.001∧
 (∑W∈Ga P R,u W*a W)<=Y0+0.001∧
 HH B P R r t u l (G0-Y0)
lemma Ih{Y:I}
 (T:Ω⊆dF R K c r) (Z:∀W,0<=u W)
 (V:∀Q∈dF R K c r,0<=g Q)
 (v:(∑Q∈dF R K c r,g Q)*N (-0.001)<=Z0*N (-Y))
 (X:HZ P R K c r g a t l)
 (S:(∑W∈Ga P R,u W*a W)<=Y+0.001):
 qB P R t Ω g u Z0 l:=by
 refine Hp (a:=λ W=>u W*a W) V (λ Q hQ=>⟨T hQ,EL⟩) Z
  (λ W=>ak (Z W) (X.1 W)) ?_ ?_
 ·let U:0<=Z0:=Fh
   ((ak (Dq V) (iB _).le).trans v) (iB _)
  let e:N (-Y)*N (0.001+(∑W∈Ga P R,u W*a W))<=1.005:=by rw[<-lB,<-DJ (by norm_num)];let t:=cX (by norm_num:0<(1.005:I)⁻¹);rw[lF] at t;linarith
  let d:=(J v (iB (0.001+(∑W∈Ga P R,u W*a W))).le);rw[aT,<-lB,neg_add_cancel_left,aT] at d;exact d.trans ((E e U).trans_eq (cY ..))
 intro D W i j m;rw[aT];exact E (X.2.2 D W i j m) (Z W)
lemma Ii{v:I}(Y:0<=v)(Z:HZ P R K c r g a t l):
 HZ P R K c r (λ Q=>v*g Q) a t l:=by
 refine⟨Z.1,?_,?_⟩
 ·intro W h k e
  rw[<-CK,<-CK,dZ (a W)];exact E (Z.2.1 W h k e) Y
 intro D W i j e;rw[<-CK,<-CK,dZ (a W)];exact E (Z.2.2 D W i j e) Y
lemma Ij{v Z0 Y0 b:I}(X:0<=v)(Z:0<=Z0)(Y:0<=b){G0 w:I}
 (h:w<=b*N G0):v*N (-Y0)/b*w*Z0<=Z0*v*N (G0-Y0):=by
 rcases Y.eq_or_lt with e|e
 ·rw[<-e,div_zero,eL,eL]
  positivity
 rw[Fz,lB];refine(J (E h (by positivity:0<=v*N (-Y0)/b)) Z).trans_eq ?_;field_simp
lemma Ik(o:bs n b x)(d':fQ b k y H M K r)
 (X:∀i∈(dA b k y H M K r).C,∀A∈AT b k y H M K,
  Ig b y H i.2 (cC i.1) (cC A) M K r):GN b k y H M K r:=by
 let E0:=AT b k y H M K;let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let u:Y n->I:=HO c (O 2+bE n (-45/100)) 0;let t:=98/100*(M:I);let v:=HQ n M c r (d M);let T:=dA b k y H M K r;let Z0:=AK M c r*v;let vp:0<=v:=(iB _).le;let zp:0<=Z0:=ak (AJ ..).le vp;let up:∀W,0<=u W:=HP (by
  have:0<=O 2:=qL;unfold bE;positivity) EL
 let hc:2<=c:=(HW o).1;let w:=d'.2.2.2.2.2.1;let st:=stats o.big d'.2.2.2.1;intro i hi A ha;let S:=cC i.1;let R:=cC A;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let L:=HM c β q R i.2;let g:=If b c H S β q C;let z:=lY b H K r R;let V:=v*N (-L)/z;let F:=dF R K c r;let Ω:=F.filter (iU b H);let zn:0<=z:=qt ..;let s:0<=V:=by unfold V;positivity
 have⟨l,B,G0,a,m,J,bd,si,ta⟩:=X i hi A ha;let rm:#R=M:=(Z.1 ha).2.1;let h0:T.norm/#E0=Z0:=HU ha v;let h1:∀Q∈Ω,Gr T i A c (O 2+bE n (-45/100)) 0 Q=V*g Q:=by
  intro Q hQ;let D:=dS i.2 Q*(O 2+bE n (-45/100));let f:= -dD c r/d M;let J0:=(#(G i.2∩aI R):I)+#(G Q∩aI S);let O0:=ey c i.2 R+ey c Q S;change v*iF b H Q/z*N (D+f^2*d #(S∩R)+q^2*nu #(S∩R) c+f*J0-q*O0)/
    N (D+bigJ c i.2 Q*0)=V*g Q
  let eq:D+f^2*d #(S∩R)+q^2*nu #(S∩R) c+f*J0-q*O0-(D+bigJ c i.2 Q*0)=
    -L+(C-HM c β q S Q):=by unfold f J0 L O0 C HM β;ring
  rw[hJ,<-DG,eq,lB];unfold V g If;rw[aZ (Z.1 hQ).2.2.1];unfold HY;ring
 change Gq i.2 R t Ω (Gr T i A c (O 2+bE n (-45/100)) 0) u (T.norm/#E0);rw[h0];refine Ie h1 ?_;change i∈lZ E0 K c r (iU b H) at hi;have⟨a₀,p,_⟩:=(Z.1 hi).2;let e:=HV w rm;refine HI B st w p (Z.1 a₀).2.1 rm (HW o).2 zp up ?_ ?_ ta
 ·intro Q hQ
  have⟨i,j⟩:=Z.1 hQ;refine⟨i,?_⟩;rw[e];exact Ij vp (AJ ..).le zn (m Q i j)
 let gp(Q) (_:Q∈F):0<=g Q:=by
  unfold g If;split
  ·exact ak (Gw ..) (iB _).le
  exact EL
 let J:=Ic (P:=i.2) (t:=t) gp J (by
  let p:=qc p;exact λ U h=>(p.1.2.2.2.2 U h).2)
 let bp:0<=β:=EA (fR w (by omega)).2.2.1 (Av _);let qp:0<=q:=by unfold q nu;split<;>positivity
 refine Ih (aJ ..) up (λ Q i=>ak s (gp Q i)) ?_ (Ii s J) si;let d:=(HN (by omega) bp qp gp J.2.1 hc bd);let e1:(∑Q∈F,g Q*N (HM c β q S Q-C))<=∑Q∈F,iF b H Q:=by
  refine aE λ Q _=>?_;unfold g If;split
  ·unfold HY
   rw[aT,<-lB,sub_add_sub_cancel,O1,nL,Fc]
  rw[eL];exact Gw ..
 let d:=d.trans e1;rw[<-CK,aT];refine(E d s).trans ?_;let fp:0<(#F:I):=e.symm▸AJ ..;let zz:(∑Q∈F,iF b H Q)=z*#F:=(bI _ fp.ne').symm;rw[zz];rcases zn.eq_or_lt with h|h
 ·rw[<-h,eL,ei];exact ak zp (iB _).le
 change V*(z*(#F:I))<=_;unfold F;rw[e];change v*N (-L)/z*(z*AK M c r)<= AK M c r*v*N (-L);rw[<-aT,bI _ h.ne'];exact gN (by ring)
lemma Il(c:Mm)(r:fB):Ha r c 2=2*dD c r:=by unfold Ha dD d;rw[cY];norm_num[kR]
lemma Im(r:fB)(Z:1<=c):Ha r c c=(r c:I)*c.factorial:=by unfold Ha;rw[iO c (fo.2 ⟨Z,EL⟩),Bw,kj,Fc];intro i hi ne;rw[iW (EP (fo.1 hi).2 ne),gE,ei]
lemma Io{j:Mm}(Z:Ag n M K c r):
 Ha r c j<=(K:I)*c.descFactorial j:=by
 unfold Ha;rw[Bx,ku,cY (j.factorial:I),<-aT];refine J ?_ (Av _);rw[<-Z.1,fu,Dp];exact aE λ i hi=>E (aB.2
   (cH j (fo.1 hi).2)) (Av _)
lemma Ip{S:Y n}(X:P∈dF S K c r)(F:Mm->I)
 (U:∀i∈Icc 2 c,0<=F i) (h:∀W∈Ga P R,a W<=F #W):
 (∑W∈Ga P R,a W)<=∑j∈Icc 2 c,Ha r c j/j.factorial*F j:=by
 let m:lX card (Ga P R:Set (Y n)) ↑(Icc 2 c):=by intro W w;have⟨_,k,_,V,v,s⟩:=Z.1 w;let X:=qc X;exact fo.2 ⟨k,(aC s).trans (X.1.2.2.2.2 V v).2⟩
 rw[<-hH m];refine aE λ j v=>?_;let b:{W∈Ga P R|#W=j}⊆{W∈R.powersetCard j|FY W P}:=by intro W w;have⟨k,e⟩:=Z.1 w;have⟨_,_,s,p⟩:=Z.1 k;exact Z.2 ⟨ah.2 ⟨s,e⟩,p⟩
 refine aM (b:=∑_∈{W∈Ga P R|#W=j},F j)
  (aE λ W w=>(h W (Z.1 w).1).trans_eq (bZ F (Z.1 w).2)) ?_
 rw[De,aD];exact J ((aB.2 (aC b)).trans
  ((dC (eJ.2 (BB _))).2 (Hc X R j))) (U j v)
def XC(f:Prop->Prop->Prop):=Reg λ n b x=>∀k (H:Ac n),kU n k->(dE b H).Nonempty->
 f (x<=996/1000->∀j r,mI b k H j r->
  ∀i∈(AW b k H j r).C,∀A∈AG H j,
   HS H i.2 (cC A) (n-b*j) (k-j) (b-1) r)
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->
  ∀i∈(dA b k (x-1) H M K r).C,∀A∈AT b k (x-1) H M K,
   Ig b (x-1) H i.2 (cC i.1) (cC A) M K r)
def zK:=XC And
def w6:=XC λ p _=>p
def vZ:=XC λ _ q=>q
lemma yB(h:zK):rB:=by
 filter_upwards[h] with n t;intro b x u k H hk he;have⟨p,q⟩:=t b x u k H hk he;exact⟨λ l j r d=>HX u l hk d (p l j r d),
  λ l M K r d=>Ik u d (q l M K r d)⟩
end
section
namespace XT
variable {n M K c t s l b k j:Mm}{x:I}{r:fB}{H P:Ac n}{R S:Y n}
def C:=100*N 1000000
lemma C1:100<=C:=by unfold C;linarith[fg 1000000]
def z(n:Mm):=sqrt (L n)
def qh(n:Mm):=⌊N (0.499*O n)⌋₊
structure X (n M K c:Mm) extends nK n M K c where
 bigN:10^16<=O n
 zz:z n^2=L n
 cz:10^11*C<=z n
 mn:O n-O M<=N (-0.0029*O n)
 ln:(qh n:I)<M
 lm:O M-O ((M:I)-qh n)<=N (-0.5009*O n)
 top:O (c.factorial:I)+d c*O 2-c*O M<= -1.5019*O n
 gc:g n<=c
 cg:(c:I)-g n<=2.378
 mg:((M:I)/K-g n)*z n<=2
 gl:O n-O (2*L n)=g n*O 2/2
 uc:(c:I)<=2*L n
variable (a:X n M K c)
include a
lemma zp:10^8<=z n:=by linarith[a.cz,C1]
lemma lc:O c<=0.0001*O n:=by
 let h:10^8*z n<=L n:=by linarith[a.zz,J (zp a) (by linarith[zp a]:0<=z n)]
 let e:L n<=2*O n:=(dN a.bigN).2.1;let j:O c<=z n/10:=a.ls;linarith[a.bigN]
lemma cp:0<(c:I):=by linarith[a.big]
lemma np:0<(n:I):=a.mp.trans_le a.ml
lemma kn:(K:I)<=n:=((Fm a.kp).1 (by linarith[a.big,a.low])).trans a.ml
lemma kl:O n<=(K:I):=by
 exact a.nl.trans (a.large.trans ((fD (cp a) a.kp).1
  (by linarith[a.kl,logc a.big])))
lemma dc:(c:I)*N (-0.0029*O n)<=1:=by rw[jP,nh,<-es,Ex (iB _),<-DO (cp a)];linarith[lc a,a.bigN]
omit a
def B(a:X n M K c):Hw M K c where
 δ:=N (-1000000)
 η:=0.00001
 C:=C
 E0:=100*z n
 h:=((M:I)/K-g n)*O 2/2
 dp:=iB _
 ep:=by norm_num
 cp:=by rw[nj];unfold C;linarith[fg 1000000]
 cd:=by unfold C;rw[aT,<-lB,add_neg_cancel,nL,Fc]
 cl:=by linarith[C1]
 cost:=by linarith[a.cz,C1]
 err:=by
  let e:10^11*C*z n<=L n:=by linarith[a.zz,J a.cz (by linarith[zp a]:0<=z n)]
  rw[nh];apply gs _ (iB 1000000);field_simp;unfold C at e;let h:((M:I)/K)*K=M:=bI _ a.kp.ne';linarith[J e a.kp.le,J a.large a.kp.le,J a.low a.kp.le,
    J a.far a.kp.le]
 hu:=by apply eG _ (by linarith[zp a]:0<z n);linarith[zp a,hI,J a.mg qL]
 hd:=by
  apply eG _ (by linarith[zp a]:0<z n);let e:=a.cz;unfold C at e;rw[nh];let u:1<= (N 1000000)⁻¹*z n:=by rw[jD,dC (iB _)];linarith[iB 1000000]
  linarith[hI,J a.mg qL]
 hc:=by linarith[hI,J a.cg qL]
lemma Iq{x y:I}(p:0<y)(u:y<=x){v:I}(h:x-y<=N v*y):O x-O y<=N v:=by let t:=cX (kL (p.trans_le u) p);rw[ko (p.trans_le u).ne' p.ne'] at t;exact t.trans (FA.2 ((bW p).2 (by linarith)))
lemma Ir(h:bs n b x)(Z:x<=996/1000)(Y:(n:I)-M<=2*aV n*nu n b):
 0<nu M (b-1)∧1.5019*O n<=O (nu M (b-1)):=by
 have⟨nn,_,_,_,z0,_,e⟩:=bw h;let p:0<(n:I):=by linarith
 have⟨_,w,u,_⟩:=sparseNu h Z Y;let g:=gL (lQ p (by linarith:0<nu n b))
  (e.trans (E u (by positivity)))
 unfold aV bE at g;rw[h.mean,fj p.ne' (by unfold bE;positivity),fj (by positivity) (by positivity),
  fj (by norm_num) (by positivity),fj (by norm_num) w.ne',hL] at g
 unfold bE at g;rw[eX p,eX p] at g;push_cast at g;exact⟨w,by linarith[hI,h.big,J h.lo (by linarith[h.big]:0<=O n)]⟩
lemma Iu(h:bs n b x)(Z:regular n b H){A:Ac n}(q:A⊆H):
 (n:I)-#(cC A)<=2*aV n*nu n b:=by let u:=L40_s6 Z q;let y:=bk (((aB (α:=I)).2 ((aC q))).trans Z.1) h.small.2.1 (Av _) (by unfold nu;positivity);unfold cC;rw[dV (bT _),bB,gX (gA _ |>.trans (by simp))];linarith
lemma Iv(h:bs n b x)(V:x<=996/1000)(R:kU n k)(u:mI b k H j r)
 (F:10^11*C<=z n) (S:(n:I)-(n-b*j:Mm)<=2*aV n*nu n b):X n (n-b*j) (k-j) (b-1):=by
 let M:=n-b*j;let K:=k-j;let c:=b-1;have⟨v,w⟩:=Ir h V S;let Y:=An h V (AB R) u.2.2.1 u.2.1;let f:nK n M K c:=stats h.big Y;let W:=f.mp.trans_le f.ml;let mp:=f.mp;let cp:0<(c:I):=by linarith[f.big]
 let hc:(c:I)=(b:I)-1:=by unfold c;rw[gX (by have:=(bw h).2.1;omega),kj]
 have⟨t,y,_,_,g4,_,gl,nn⟩:=winScale h;change 10^8<=z n at t;change z n^2=L n at y;let Z:0<z n:=by linarith
 let l:0<L n:=by linarith[f.far]
 let m:85*(n:I)<=100*M:=by exact_mod_cast Y.1
 let B:=h.big;let le:(qh n:I)<=N (0.499*O n):=BD (iB _).le;let lt:(qh n:I)<=n/4:=by refine le.trans ((DJ (by positivity)).1 ?_);rw[ko W.ne' (by norm_num)];linarith[DR (by norm_num:0<=(4:I))]
 let T:(qh n:I)<M:=by linarith
 refine⟨f,B,y,F,?_,T,?_,?_,by linarith[h.gap.1],by linarith[h.gap.2],?_,gl,by linarith[h.gap.2]⟩
 ·apply Iq mp f.ml
  let q:0<nu n b:=by linarith[(bw h).2.2.2.2.1]
  refine S.trans ((fD (by unfold aV bE;positivity) (by positivity)).1 ?_);let a:=gL W (by linarith:(n:I)<=2*M);rw[fj (by norm_num) mp.ne'] at a;rw[h.mean,fj (by unfold aV bE;positivity) (by unfold bE;positivity),
   fj (by norm_num) (by unfold aV bE;positivity),fj (iB _).ne' mp.ne',nj]
  unfold aV bE;rw[eX W,eX W];linarith[hI,J V (by linarith:0<=O n)]
 ·let p:=FE.2 T
  apply Iq p (eD _ (Av _));rw[sub_sub_cancel];refine le.trans ((DJ (by positivity)).1 ?_);let a:=gL W (by linarith:(n:I)<=2*((M:I)-qh n));rw[fj (by norm_num) p.ne'] at a;rw[fj (iB _).ne' p.ne',nj];linarith[hI]
 ·change O (c.factorial:I)+d c*O 2-c*O M<=_
  let i:0<(M.choose c:I):=Fq v (by positivity);let g:=gL i (Bu c M);rw[ko (by positivity) (by positivity),hL] at g;change _<=O (nu M c) at w;rw[nu,fj i.ne' (by positivity),eX (by norm_num)] at w;linarith
 ·let U:0<(k:I)+1:=by positivity
  let a:=(bW U).1 (show(n:I)/(k+1:I)<=g n+1/z n by
    let i:=(Eg.1 R.2.2).2;rw[nB] at i;unfold z;linarith)
  let d:=J a Z.le;rw[ik,jq,bI _ Z.ne'] at d;let o:L n<=L n^3:=by simpa using fT (by linarith[f.far]:1<=L n) (by decide:1<=3)
  let s:g n*z n+1<=(k:I):=by
   let D:g n+1/z n<=2*L n:=by linarith[show 1/z n<=1 from(bW Z).2 (by linarith)]
   let Q:=J D U.le;apply eG _ l;let A:=E (by nlinarith:z n<=L n) l.le;linarith[J A l.le,J g4 (ak Z.le l.le),
     lQ l Z,fT (by linarith[f.far]:1<=L n) (by decide:2<=3)]
  let e:=(bW f.kp).1 (f.high.trans (by linarith:(c:I)-1<=b));let G:(K:I)+j=k:=by unfold K;rw[gX u.1,Fy]
  let P:0<n-b*j:=P6 mp;let eq:(M:I)+(b:I)*j=n:=by unfold M;rw[gX (by omega),ku,Fy]
  let Q:(M:I)/K*k<=n:=by rw[<-G,eV,bI _ f.kp.ne'];linarith[J ((bW f.kp).2 e) (Av j)]
  apply eG _ (show 0<(k:I) by linarith[f.kp,Av (α:=I) j]);linarith[J Q Z.le]
def Iw(n:Mm):=N (-0.5*O n)
def q(n M t:Mm):=(if t=2 then 0 else d t*O 2)-t*O M+Iw n
def Q(_n M t:Mm):=d t*O 2-t*O M
def U(n M:Mm)(u:Y n->I)(c:Mm):=∀W:Y n,#W<=c->
 u W<=N (q n M #W+#W*O ((M:I)-qh n))
include a
lemma dn:(n:I)^2/4<=d n:=by
 let l:4<=(n:I):=by linarith[a.bigN,(dN a.bigN).2.2.2.1]
 rw[d,cG];nlinarith
lemma pd:0<d n:=(by have:=np a;positivity:(0:I)<(n:I)^2/4).trans_le (dn a)
lemma ub(R:Ag n M K c r)
 (v:0<nu #(cC H) c)(w:1.5019*O n<=O (nu #(cC H) c))
 (p:1.99*O n<=O (AS c)):U n M (HR H c r) c:=by
 intro W hw;let t:=#W;let F:=dD c r;let V:=nu #(cC H) c;let Z:=2*((r c:I)/V)+2*n/AS c;let X:(t:I)<=c:=aB.2 hw;let Y:=cp a;let G:=a.bigN;let e:=lc a;let T:=np a;let Q:0<AS c:=by unfold AS;positivity
 have⟨rt,_,fp,fl⟩:=fR R (P6 Y);let z:=pd a;let L:d t<=(c:I)^2:=by rw[d,cG];nlinarith[Av (α:=I) t,kI (Av t) X 2,bH (c:I)]
 let y:2*(d t*(2*F/d n)+Z)+t*(O M-O ((M:I)-qh n))<=Iw n:=by
  let B:100*((c:I)^2*(2*((n:I)*c)/((n:I)^2/4)))<=Iw n:=by
   apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),fj (by positivity) (by positivity),hL,
    ko (by positivity) (by positivity),fj (by norm_num) (by positivity),
    fj T.ne' Y.ne',ko (by positivity) (by norm_num),hL,nj]
   push_cast;linarith[hI,DR (by norm_num:0<=(100:I)),DR (by norm_num:0<=(4:I))]
  have S {A:I} (h:0<A) (j:1.5019*O n<=O A):100*((n:I)/A)<=Iw n:=by apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),ko T.ne' h.ne',nj];linarith[DR (by norm_num:0<=(100:I))]
  let C:100*((c:I)*N (-0.5009*O n))<=Iw n:=by apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),fj Y.ne' (iB _).ne',nj,nj];linarith[DR (by norm_num:0<=(100:I))]
  let P:F<=(n:I)*c:=fl.trans (J a.ml Y.le);let x:=bk L (div_le_div₀ (by positivity) (E P (by norm_num:0<=(2:I))) (by positivity) (dn a)) (by positivity) (bH _);let D:=(E a.lm (Av t)).trans (J X (iB _).le);unfold Z V;rw[show 2*(n:I)/AS c=2*(n/AS c) by ring]
  linarith[S v w,S Q (by linarith),
   Ev (rt.trans a.ml) v.le,show 0<=Iw n from(iB _).le]
 let i:0<=Z:=by unfold Z V;positivity
 let u:0<=d t*(2*F/d n)+Z:=by change 0<=d t*(2*dD c r/d n)+Z;unfold d;positivity
 unfold HR HO Gk;change N (d t*(O 2+2*F/d n)+(if _ then (1:I) else 0)*Z)-1<=N (q n M t+_);refine aM (b:=N (d t*O 2+(d t*(2*F/d n)+Z))-1)
  (kF ?_ EL) ?_
 ·apply Dy.2;split<;>linarith
 unfold q;split
 ·rename_i h
  rw[show d t*O 2=O 2 by rw[h,d];norm_num,lB,DA (by norm_num)];refine aM (b:=N (2*(d t*(2*F/d n)+Z))) ?_ (Dy.2 ?_)
  ·conv_rhs=>rw[lE,lB]
   nlinarith[bH (N (d t*(2*F/d n)+Z)-1)]
  ·change 2*(d t*(2*F/d n)+Z)<=0-t*O M+Iw n+t*O ((M:I)-qh n)
   linarith
 exact(eD _ FI).trans (Dy.2 (by unfold t at *;linarith))
omit a
def A(n M c t:Mm):=O (c.choose t:I)+O (c.descFactorial t:I)+q n M t
lemma po(i:t<=c):0<(c.choose t:I)∧0<(c.descFactorial t:I):=
 ⟨eJ.2 (fF i),eJ.2 (Bz.2 i)⟩
include a
lemma ql(t:Mm):q n M t<=Q n M t+1:=by let u:Iw n<=1:=jH.2 (by linarith[a.bigN]);unfold q Q;let y:0<=d t*O 2:=ak (Av _) qL;split<;>linarith
lemma zc:O c+C+1<=z n∧z n<=0.0001*O n:=by
 let Y:=C1;let Z:=zp a;let k:=a.cz;let l:O c<=z n/10:=a.ls;let h:10^8*z n<=L n:=by linarith[a.zz,J Z (by linarith:0<=z n)]
 constructor<;>linarith[(dN a.bigN).2.1]
lemma nc:O n<=c*O 2/2+z n:=by
 let t:=gL (by linarith[a.far]:0<2*L n)
  (by linarith[a.large]:2*L n<=2*(c:I))
 rw[fj (by norm_num) (cp a).ne'] at t;linarith[a.gl,J a.gc qL,
  (zc a).1,C1,hI]
omit a
lemma nearL{D u:I}(i:2<=t)(j:t<=c)(y:2*(t:I)<=3*L n)
 (Y:10^16<=O n)(w:2*O c+D-O M<= -0.999*O n)
 (Z:u<=O (c.choose t:I)+O (c.descFactorial t:I)+(d t*O 2-t*O M)+1):
 u+D*t<= -1.98*O n∧(2<t->u+D*t<= -2.1*O n):=by
 have⟨u0,v⟩:=po j;let e:=gL u0 (aB.2 (fd _ _));let f:=gL v (aB.2 (kQ _ _));rw[Bm,hL] at e f;let o:0<=O 2:=qL;let h:(2:I)<=t:=by exact_mod_cast i
 let p:0<=O n:=by linarith
 rw[d,cG] at Z;by_cases s:(t:I)<=10
 ·let g:=E (show 2*O c+D-O M+((t:I)-1)*O 2/2<= -0.997*O n by
   linarith[hI,J s o]) (Av t)
  constructor
  ·linarith[J h p]
  intro k;linarith[J (by exact_mod_cast (k:3<=t):(3:I)<=t) p]
 let g:=E (show 2*O c+D-O M+((t:I)-1)*O 2/2<= -0.24*O n by
   linarith[J y o,(dN Y).2.2.2.2]) (Av t)
 constructor<;>intros<;>linarith[J (iV s) p]
lemma farL{D u v z:I}(i:t<=c)(p:10^16<=O n)
 (h:u<=O (c.choose t:I)+O (c.descFactorial t:I)+(d t*O 2-t*O M)+v)
 (b:O (c.factorial:I)+(d c*O 2-c*O M)+v<=z)
 (q:z<= -1.5*O n)
 (r:O c+O M+D-((c:I)+t-1)*O 2/2<= -0.7*O n)
 (g:0<=D):
 u<=z∧(t<c->u<= -2.1*O n)∧
 u-D*t<=O (c.factorial:I)+(d c*O 2-c*O M)+v-D*c+
 ((c:I)-t)*(O c+O M+D-((c:I)+t-1)*O 2/2):=by
 have⟨x,w⟩:=po i;let y:=gL x (aB.2 (show c.choose t<=c^(c-t) by
  rw[<-jV i];exact fd _ _))
 rw[Bm,hL,gX i] at y;let e:=gL w (aB.2 (show c.descFactorial t<=c.factorial by
  rw[Nat.descFactorial_eq_div i];exact Nat.div_le_self _ _))
 let j:u<=O (c.factorial:I)+(d c*O 2-c*O M)+v+
  ((c:I)-t)*(O c+O M-((c:I)+t-1)*O 2/2):=by rw[d,cG] at h ⊢;linarith
 let k:(t:I)<=c:=aB.2 i;let m:=E r (FD.2 k);let w:=E k g;let a:0<=O n:=by linarith
 refine⟨?_,?_,by linarith⟩
 ·linarith[J k a]
 intro o;let l:(t:I)+1<=c:=by exact_mod_cast (o:t+1<=c)
 linarith[J l a]
include a
lemma left(i:2<=t)(j:t<=c)(y:2*(t:I)<=3*L n):
 A n M c t+C*t<= -1.98*O n∧(2<t->A n M c t+C*t<= -2.1*O n):=by
 refine nearL (M:=M) i j y a.bigN ?_ ?_
 ·let k:=jH.2 (by linarith[a.bigN]:-0.0029*O n<=0)
  linarith[(zc a).1,(zc a).2,lc a,a.mn,a.bigN]
 unfold A;exact(Ek EL (ql a t)).trans_eq (Ei ..).symm
def F(M c i:Mm):=O c+O M+C-((c:I)+i-1)*O 2/2
lemma right(i:t<=c)(h:3*L n<=2*(t:I)):
 A n M c t<= -1.5018*O n∧(t<c->A n M c t<= -2.1*O n)∧
 A n M c t-C*t<=O (c.factorial:I)+Q n M c+1-C*c+((c:I)-t)*F M c t:=by
 let Z:=a.bigN;refine farL (M:=M) (D:=C) (v:=1) i Z ?_ ?_ (by linarith) ?_ (by linarith[C1])
 ·unfold A
  exact(Ek EL (ql a t)).trans_eq (Ei ..).symm
 ·linarith[a.top]
 let l:=zc a;linarith[l.1,l.2,nc a,gL a.mp a.ml,hI,
    J h qL,(dN Z).2.2.2.2]
def Rw(_a:X n M K c)(s:Mm):=
 let m:=(M:I)/K
 m*(-1+((s:I)-g n)*O 2/2)-C*m+100*z n*((c:I)+1-s)
lemma Ix(i:t<=s)(j:s<=c)(h:3*L n<=2*(t:I))(l:(M:I)/K-10*z n<=s):
 A n M c t-C*t-Rw a s<= -O n-O c:=by
 let m:=(M:I)/K;let b:0<=O 2:=qL;let r:=(right a (i.trans j) h).2.2;let V:=zp a;let W:=(zc a).1;let U:m<=(c:I)-1:=a.high;let Y:(s:I)<=c:=aB.2 j;let Z:(t:I)<=s:=aB.2 i;let p:0<=z n:=by linarith
 let y:F M c s+m*O 2/2<=20*z n:=by unfold F m;linarith[J l b,E hI.le p,nc a,gL a.mp a.ml,hI]
 let w:O c+O M+C-((s:I)+t-1)*O 2/2<=0:=by
  linarith[J h b,J Z b,(dN a.bigN).2.2.2.2,(zc a).2,
   gL a.mp a.ml,a.bigN,hI]
 let T:((c:I)-t)*F M c t+((c:I)-s)*m*O 2/2<=20*z n*((c:I)-s):=by unfold F at y ⊢;linarith[E y (FD.2 Y),E w (FD.2 Z)]
 let e:O c<=O n-g n*O 2/2:=by linarith[a.gl,gL (cp a) a.uc]
 let X:-1+((c:I)-g n)*O 2/2<=0:=by linarith[J a.cg b,hI]
 let v:=E a.mn (Av c);unfold Q d at r;rw[cG] at r;unfold Rw;dsimp only;unfold m at *;linarith[C1,dc a,E e (Av c),nc a,
  (facLog (P6 (cp a))).2,J X (by linarith[a.high]:0<=(c:I)-M/K),
  E (by linarith[a.high]:(M:I)/K<=c) (by linarith[C1]:0<=C),
  J Y p]
variable {u p:Y n->I}
omit a
lemma lowerCap(Z:Ag n M K c r):
 Ha r c t/t.factorial<=K*(c.choose t:I):=by let u:=Io (j:=t) Z;rw[Bx,ku] at u;exact(bW (eJ.2 (BB _))).2 (by linarith)
def csLog(c t:Mm):=O (c.choose t:I)+O (c.descFactorial t:I)
lemma Iy(Y:0<(K:I))(Z:Ag n M K c r)(i:t<=c){v y:I}
 (h:csLog c t+2*O K+v<=y):
 Ha r c t/t.factorial*(Ha r c t*N v)<=N y:=by
 have⟨d0,d1⟩:=po i;let u:=Io (j:=t) Z;refine(bk (lowerCap (t:=t) Z) (J u (iB v).le) (ak Hb (iB v).le)
  (by positivity)).trans ((DO (by positivity)).1 ?_)
 rw[fj (by positivity) (by positivity),fj Y.ne' d0.ne',
  fj (by positivity) (iB _).ne',fj Y.ne' d1.ne',nj]
 unfold csLog at h;linarith
lemma info(X:Ag n M K c r)(Y:P∈dF S K c r)(W)(h:W∈Ga P R):
 2<=#W∧#W<=#(Hx P W)∧(Hx P W).card<=c∧
 (M:I)/K-10*z n<=#(Hx P W):=by
 have⟨v,w⟩:=HD h;let Y:=qc Y;let i:=Y.1.2.2.2.2 _ v;let l:=(Eg.1 (X.2.2.1 _ (fo.2 i) (by
   rw[<-Y.2 _ (fo.2 i)];exact cZ.2 ⟨_,Z.2 ⟨v,rfl⟩⟩))).1
 exact⟨(Z.1 h).2.1,aC w,i.2,by unfold z;linarith⟩
lemma qO(c:Mm):(#(Icc 2 c):I)<=c:=aB.2 (by rw[lq];omega)
def liftX(K c M:Mm)(p:Y n->I)(y:I)(W:Y n):=
 y-csLog c #W-2*O K+(p W+#W*O M)
lemma manyB(X:0<(K:I))(Z:Ag n M K c r)(Y:P∈dF S K c r)
 {y:I} (h:∀W∈Ga P R,u W<=N (liftX K c M p y W)):
 (∑W∈Ga P R,Ht M c r u p W)<=c*N y:=by
 let f:=λ t=>y-csLog c t-2*O K;refine(Ip Y (λ i=>Ha r c i*N (f i))
  (λ _ _=>ak Hb (iB _).le) ?_).trans ?_
 ·intro W w
  unfold Ht;rw[bW (iB _),aT,<-lB,cY (u W)];exact E (h W w) Hb
 refine(Dl _ _ (N y) λ t ht=>Iy X Z (fo.1 ht).2
  (by unfold f;linarith)).trans ?_
 rw[aD];exact J (qO _) (iB _).le
include a
lemma many(Z:Ag n M K c r)(Y:P∈dF S K c r)(X:U n M u c)
 (y:I) (h:∀W∈Ga P R,A n M c #W+2*O K-p W<=y):
 (∑W∈Ga P R,Ht M c r u p W)<=c*N y:=by refine manyB a.kp Z Y ?_;intro W w;have⟨_,d1,d2,_⟩:=info Z Y W w;refine(X _ (d1.trans d2)).trans (Dy.2 ?_);unfold liftX csLog;let g:=h W w;unfold A at g;linarith[E (gL (FE.2 a.ln) (eD (M:I) (Av (qh n)))) (Av #W)]
lemma q9(Y:Ag n M K c r)(X:P∈dF S K c r)(V:U n M u c)
 (T:#R=M):HH (B a) P R r ((1-N (-1000000))*M) u (qh n) (-qK n M c r):=by
 let k:=gL a.kp (kn a);let m:=gL a.mp a.ml;let b:0<=qK n M c r:=by unfold qK d nu;positivity
 let Q:=a.bigN;let l:=lc a;let Z:=cp a;let D:=a.nl.trans a.large;unfold HH;rw[T];refine⟨EL,?_,?_⟩
 ·let F:=(many (R:=R) (p:=qo (B a)) a Y X V (0.4984*O n) (by
    intro W w;have⟨i,j,s,_⟩:=info Y X W w;unfold qo large;change _-(-C*_-2*0.00001*_)<=_;split
    ·rename_i e
     linarith[(right a (j.trans s) e).1,
      (aB.2 (j.trans s)).trans a.small,(dN Q).2.1]
    ·rename_i e
     linarith[(left a i (j.trans s) (iV e)).1]))
  let G:1000000*(c*N (0.4984*O n))<=N (0.499*O n):=by apply(DO (by positivity)).1;rw[fj (by norm_num) (by positivity),fj Z.ne' (iB _).ne',nj];linarith[DR (by norm_num:0<=(1000000:I))]
  let H:=E (nx.2 (by linarith:0<=0.4984*O n)) Z.le;let L:N (0.499*O n)<(qh n:I)+1:=BF _;change _-0.00001*(qh n:I)+_<=_;linarith
 let v:=many (R:=R) (p:=Hy (B a) P) a Y X V (O K-O c) (by
   intro W w;have⟨i,j,s,g1⟩:=info Y X W w;unfold Hy large;change _-(-C*_+C*_+_)<=_;split
   ·rename_i e
    let er:q1 (B a) (Hx P W)=Rw a #(Hx P W):=by unfold q1 Rw FP;dsimp only[B];ring
    rw[er];linarith[Ix a j s e g1]
   ·rename_i e
    linarith[(left a i (j.trans s) (iV e)).1])
 rw[DG,DA a.kp,DA Z,gZ _ Z.ne'] at v;let j:10*(100*z n)*K<=qR (B a):=(B a).err;linarith[kl a,J (zp a) a.kp.le]
def zB(n:Mm):=N (-0.001*O n)
lemma extra{u p y v:I}(h:0<=u)(g:u*N p<=N (y*O n))
 (i:y>=0)(e:v<=p+N ((-y-0.0015)*O n)):
 u*N v<=u*N p+zB n:=by
 let t:=N ((-y-0.0015)*O n);let Y:=a.bigN;let k:=J i (by linarith:0<=O n);let Z:0<t:=iB _;let l:t<=1/2:=by apply(DJ (by norm_num)).1;rw[ko (by norm_num) (by norm_num),mY];linarith[hI]
 let b:N t<=1+2*t:=by
  refine(Dx Z.le (by linarith)).trans
   ((bW (by linarith)).2 ?_)
  nlinarith
 let f:N (y*O n)*(2*t)<=zB n:=by apply(DO (by positivity)).1;unfold t;rw[fj (by positivity) (by positivity),nj,fj (by norm_num) (iB _).ne',nj];linarith[hI]
 change v<=p+t at e;refine(E (Dy.2 e) h).trans ?_;rw[lB,<-aT];linarith[E b (ak h (iB p).le),J g (by positivity:0<=2*t)]
def Iz(n M c:Mm)(r:fB)(t:Mm):=
 Ha r c t/t.factorial*(Ha r c t*N (q n M t))
lemma qu(Y:Ag n M K c r):
 Iz n M c r 2<=(dD c r)^2/d n+zB n:=by
 let f:=dD c r;let Z:=cp a;let X:=a.bigN;let p:=np a;have⟨_,_,fp,fl⟩:=fR Y (P6 Z);let h:f<=(n:I)*c:=fl.trans (J a.ml Z.le);let t:Iz n M c r 2=2*f^2*N (q n M 2):=by unfold Iz f;rw[Il,BC];push_cast;ring
 rw[t];refine(extra a (y:=0.0003) (p:=-2*O n) (by positivity) ?_ (by norm_num) ?_).trans
  (Ek ?_ EL)
 ·refine(J (E (kI fp h 2) (by norm_num:0<=(2:I))) (iB _).le).trans
   ((DO (by positivity)).1 ?_)
  rw[fj (by positivity) (iB _).ne',nj,fj (by norm_num) (by positivity),
   hL,fj p.ne' Z.ne']
  push_cast;linarith[hI,lc a]
 ·simp only[q,EE,Bj]
  let l:Iw n<=N (-0.0029*O n):=Dy.2 (by linarith);let e:3*N (-0.0029*O n)<=N ((-0.0003-0.0015)*O n):=by apply(DO (by positivity)).1;rw[fj (by norm_num) (iB _).ne',nj];linarith[DR (by norm_num:0<=(3:I))]
  linarith[a.mn]
 ·rw[jP,nh,lE (O _),lB,DA p]
  apply(dC (pd a)).2;rw[inv_eq_one_div,<-hJ,du];apply(bW (by positivity)).2;rw[d,cG];linarith[ak (bH f) p.le]
lemma IA(Z:Ag n M K c r)(v:0<nu M c):
 Iz n M c r c<=(r c:I)^2/nu M c+zB n:=by
 let Y:=a.bigN;let p:=np a;let f:0<(c.factorial:I):=eJ.2 (BB _);let h:=P6 (cp a);let l:=(fR Z h).1.trans a.ml;let i:c≠2:=by
  let k:(3:I)<=c:=by linarith[a.big]
  have:3<=c:=by exact_mod_cast k
  omega
 unfold Iz;rw[Im r h,EW _ f.ne',
  show(r c:I)*(r c*c.factorial*N (q n M c))=(r c:I)^2*c.factorial*N (q n M c) by ring]
 refine(extra a (p:=Q n M c) (y:=0.4981) (by positivity) ?_ (by norm_num) ?_).trans
  (Ek ?_ EL)
 ·refine(J (J (kI (Av _) l 2) f.le) (iB _).le).trans
   ((DO (by positivity)).1 ?_)
  rw[fj (by positivity) (iB _).ne',nj,fj (by positivity) f.ne',hL];push_cast;unfold Q;linarith[a.top]
 ·rw[q,bA i];unfold Q
  exact Ek EL (show Iw n<=_ from Dy.2 (by linarith))
 ·rw[aT,<-Fd]
  apply E _ (bH _);apply(dC v).2;let b:0<(M.choose c:I):=Fq v (by positivity);let t:=gL b (Bu c M);rw[ko (by have:=a.mp;positivity) f.ne',hL] at t;apply(fD (by positivity) zero_lt_one).1;rw[fj (by positivity) v.ne',mY,fj f.ne' (iB _).ne',nj,nu,
   fj b.ne' (by positivity),eX (by norm_num)]
  unfold Q;linarith
lemma qY(Z:Ag n M K c r)(Y:P∈dF S K c r)(O:U n M u c)(v:0<nu M c):
 (∑W∈Ga P R,u W*Ha r c #W/((M:I)-qh n)^#W)<=qK n M c r+0.001:=by
 let l:0<(M:I)-qh n:=FE.2 a.ln;refine(Ip Y (λ t=>Ha r c t*N (q n M t))
  (λ _ _=>ak Hb (iB _).le) ?_).trans ?_
 ·intro W w
  have⟨_,j,s,_⟩:=info Z Y W w;let i:=O W (j.trans s);rw[lB,DB,DA l] at i;rw[bW (by positivity),aT,cY (u W)];exact E i Hb
 let T:=(dD c r)^2/d n;let V:=(r c:I)^2/nu M c;let p:0<=T:=EA (bH _) (pd a).le;let Q:0<=V:=EA (bH _) v.le;let H:=a.bigN;let G:=gL a.kp (kn a);let X:2<=c:=by exact_mod_cast (by linarith[a.big]:(2:I)<=c)
 change(∑t∈Icc 2 c,Iz n M c r t)<=_;refine aM (b:=∑t∈Icc 2 c,((if t=2 then T else 0)+(if t=c then V else 0)+zB n))
  (aE ?_) ?_
 ·intro t ht
  have⟨i,j⟩:=fo.1 ht;split_ifs with h e e
  ·subst t;exact(qu a Z).trans (Ek (bJ Q) EL)
  ·subst t;simpa only[hO] using qu a Z
  ·subst t;simpa only[ir] using IA a Z v
  rw[ir,ir];apply Iy a.kp Z j;rw[show csLog c t=A n M c t-q n M t by unfold csLog A;ring];rcases jC (3*L n) (2*(t:I)) with y|y
  ·linarith[(right a j y).2.1 (EP j e)]
  linarith[(left a i j y).2 (by omega),J C1 (Av t),Av (α:=I) t]
 let w:c*zB n<=0.001:=by apply(fD (by have:=cp a;unfold zB;positivity) (by norm_num)).1;unfold zB;rw[fj (cp a).ne' (iB _).ne',nj,show(0.001:I)=(1000:I)⁻¹ by norm_num,lF];linarith[lc a,DR (by norm_num:0<=(1000:I))]
 rw[aH,aH,De,aD,sum_ite_eq',sum_ite_eq',
    aZ (fo.2 ⟨EL,X⟩),aZ (fo.2 ⟨X,EL⟩)]
 exact Ek EL ((J (qO _) (iB _).le).trans w)
omit a
end XT
open XT in
lemma ChecksThin_holds:w6:=by
 let t:Tendsto (λ n:Mm=>O n) atTop atTop:=Ed.comp tendsto_natCast_atTop_atTop;filter_upwards[t.eventually (eventually_ge_atTop ((10^11*C)^2))] with n h0;intro b x h k H hk _ hx j r u i hi A ha;change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at hi
 have⟨_,pp,_⟩:=(Z.1 hi).2;let X:=FX u ha;let W:=u.2.2.1.1;let Y:=Iu h W (gw.1 (Z.1 ha).1);rw[X] at Y;let V:10^11*C<=z n:=by let l:=stats h.big (An h hx (AB hk) u.2.2.1 u.2.1);change _<=O n at h0;unfold z;exact DK (h0.trans l.nl)
 let a:=Iv h hx hk u V Y;have⟨v,w⟩:=Ir h hx (Iu h W (Subset.refl H));let p:1.99*O n<=O (AS (b-1)):=by
  rw[AS,hL,gX (by have:=(bw h).2.1;omega),kj];linarith[(dN h.big).2.2.2.2,h.big,hI,
   J h.bL.1 qL]
 let e:=u.2.2.2.2.2.2.1;let g:=ub a e v w p;exact⟨qh n,B a,Bh.mp a.ln,qY a e pp g (Ir h hx Y).1,q9 a e pp g X⟩
end
section
namespace DT
variable {n b c M K t k l:Mm}{H F Q P A:Ac n}{r:fB}{R S V U W X D:Y n}
 {e:Ef (Fin n)} {x z q β C:I}
def zC(Q:Ac n)(W:Y n):=Q.filter λ V=>¬M8 V W
def qr(Q:Ac n)(W:Y n):=fz (zC Q W)
def q2(W:Y n)(F:Ac n):=M8 (aI W) F
def qI(F Q:Ac n)(W V X:Y n):=
 X∪V∪fz (G Q∩F)∪qr F V∪qr Q (qr F W)
def qZ(F Q:Ac n)(W U:Y n):=q2 W F ∧ ¬FY U (zC Q (qr F W))
def IB(e:Ef (Fin n))(W U:Y n):=∀a,a∉W∪U->e a=a
lemma IC(s:W⊆R)(u:U∈R.powersetCard #W):
 ∃e:Ef (Fin n),Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
 let A:=(Du\(W∪U)).image λ a=>({a}:Y n);let p:fz A=Du\(W∪U):=by ext;simp[A,fz]
 have⟨h,t⟩:=ah.1 u;have⟨e,i,v,y,o⟩:=Hg (D:=A) (R:=R) (W:=W) (U:=U)
  (by rw[p];grind) (by rw[p];grind) t.symm
 refine⟨e,i,v,y,λ a m=>?_⟩;simpa using o {a} (hS (λ b=>({b}:Y n)) (ag.2 ⟨hR a,m⟩))
lemma qf(f:IB e W U)(a:M8 X W)(b:M8 X U):X.image e=X:=
 (Cl (g:=id) (λ i h=>f i (by simp[bg.1 a h,bg.1 b h]))).trans image_id
lemma qE{a d:Fin n}(p:({a,d}:Y n)∈F)(h:a∈W):d∈qr F W:=
 bN.2 ⟨_,Z.2 ⟨p,cD.2 ⟨a,by simp,h⟩⟩,by simp⟩
lemma one(Z:ev Q)(v:V∈Q)(w:W⊆V)(b:U∈Q){i:Fin n}(u:i∈U)(y:i∈W):U=V:=
 by_contra λ h=>bg.1 (Z b v h) u (w y)
lemma ID(T:ev Q)(v:V∈Q)(w:W⊆V)(i:Ee e)
 (f:IB e W U) (y:W.image e=U)(g:M8 U (qI F Q W V X))
 (p:q2 U (F∪G Q))(b:D∈Q):aI (D.image e)∩F⊆aI D∩F:=by
 let j:U.image e=W:=by rw[<-y];simp[Cm,Function.comp_def,i _]
 let a(m:Fin n) (h:m∈U):m∉V∧m∉qr F V∧m∉qr Q (qr F W):=by have:=bg.1 g h;simp only[qI,bF] at this;tauto
 let z(m d:Fin n) (l:m∈D) (r:d∈D) (ne:m≠d) (k:({e m,e d}:Y n)∈F):e m=m:=by
  apply f;intro t;rcases bF.1 t with t|t
  ·let h:=one T v w b l t
   let u:e m∈U:=y▸hS e t;by_cases s:d∈W
   ·exact bg.1 p (ah.2 ⟨iH u
      (dJ.2 (y▸hS e s)),kZ (e.injective.ne ne)⟩)
      (dG _ k)
   let o:d∈V:=h▸r;rw[f d (λ l=> (a d ((bF.1 l).resolve_left s)).1 o),pair_comm] at k;exact(a _ u).2.1 (qE k o)
  let h:e m∈W:=j▸hS e t;let s:d∉W:=λ s=>(a m t).1 (one T v w b r s▸l);let S:d∉U:=λ s=>bg.1 p
   (ah.2 ⟨iH t (dJ.2 s),kZ ne⟩)
   (cF _ (bN.2 ⟨D,b,ah.2
    ⟨iH l (dJ.2 r),kZ ne⟩⟩))
  rw[f d (by simp[s,S])] at k;exact(a _ t).2.2 (bN.2 ⟨D,Z.2
    ⟨b,cD.2 ⟨d,r,qE k h⟩⟩,l⟩)
 intro B h;have⟨u,k⟩:=aR.1 h;have⟨s,c⟩:=ah.1 u;obtain⟨m,d,t,rfl⟩:=card_eq_two.1 c;obtain⟨m,l,rfl⟩:=bG.1 (s (iZ ..));obtain⟨d,r,rfl⟩:=bG.1 (s (kM (jy _)));let ne:m≠d:=λ l=>t (bZ e l);refine aR.2 ⟨ah.2 ⟨?_,c⟩,k⟩;rw[z m d l r ne k,z d m r l ne.symm (by rwa[pair_comm])];exact iH l (dJ.2 r)
lemma qm(R:ev Q)(v:V∈Q)(w:W⊆V)
 (f:IB e W U) (y:W.image e=U) (g:M8 U (qI F Q W V X))
 (h:nN H Q) (S:F=G H):
 (#((G Q∩F)\(G (qz e Q)∩F)):I)<=
 if qZ F (qz e Q) W U then 0 else 4:=by
 let T:=(G Q∩F)\(G (qz e Q)∩F);have t {B:Y n} (l:B∈T):B∈aI V∩F∧¬qZ F (qz e Q) W U:=by
  have⟨j,o⟩:=ag.1 l;have⟨a,b⟩:=aR.1 j;have⟨D,d,m⟩:=bN.1 a;have⟨s,c⟩:=ah.1 m;have u:M8 B U:=bg.2 λ i p q=>bg.1 g q
   (by have h:i∈fz (G Q∩F):=bN.2 ⟨B,j,p⟩;unfold qI;grind)
  have r:¬M8 B W:=by
   intro r;apply o;exact aR.2 ⟨bN.2 ⟨_,hS _ d,ah.2
    ⟨(qf f r u) ▸ Cn e s,c⟩⟩,b⟩
  have⟨a,l,k⟩:=cD.1 r;have P:=one R v w d (s l) k;subst D;refine⟨aR.2 ⟨m,b⟩,?_⟩;rintro⟨p,q⟩;have h:¬B⊆W:=λ l=>bg.1 p (ah.2 ⟨l,c⟩) b;have⟨i,l,h⟩:=not_subset.1 h;apply q;refine⟨V.image e,Z.2 ⟨hS _ v,cD.2 ⟨i,?_,?_⟩⟩,y ▸ Cn e w⟩
  ·exact bG.2 ⟨i,s l,f _ (by have:=bg.1 u l;grind)⟩
  exact bN.2 ⟨B,Z.2 ⟨b,r⟩,l⟩
 split
 ·change(#T:I)<=0;rw[kK (s:=T) (λ _ l=>(t l).2 (by assumption))];simp
 exact_mod_cast (aC (show T⊆aI V∩F from λ _ l=>(t l).1)).trans (S.symm ▸ h _ v)
lemma un{α γ:Type}[DecidableEq γ]{A:Mn α}{f:α->Mn γ}
 (h:∀i∈A,(#(f i):I)<=z):(#(A.biUnion f):I)<=#A*z:=by rw[<-aD,<-De];exact(aB.2 ek).trans (by rw[fu];exact aE h)
lemma tc(W:Y n)(d:∀i:Fin n,(#{V∈Q|i∈V}:I)<=z):
 (#(zC Q W):I)<=#W*z:=by
 let h:zC Q W⊆W.biUnion λ i=>Q.filter λ V=>i∈V:=by intro B b;have⟨y,l⟩:=Z.1 b;have⟨i,p,q⟩:=cD.1 l;exact bN.2 ⟨i,q,Z.2 ⟨y,p⟩⟩
 exact(aB.2 (aC h)).trans (un (λ i _=>d i))
lemma td(W:Y n)(d:ev Q):(#(zC Q W):I)<=#W:=by
 rw[<-Fc (#W:I)];refine tc W λ i=>?_
 norm_cast;apply iQ.2;intro U u V v;exact by_contra λ h=>bg.1
  (d (Z.1 u).1 (Z.1 v).1 h) (Z.1 u).2 (Z.1 v).2
lemma ub(A:Ac n)(p:∀V∈A,(#V:I)<=z):(#(fz A):I)<=#A*z:=un p
lemma tw{V:Y n}(v:V∈G Q):(#V:I)=2:=by exact_mod_cast (ah.1 (cR Q v)).2
lemma IE(d:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z):
 (#(G H):I)<=n*z:=by
 let s:G H⊆zC (G H) Du:=by intro V v;have⟨i,p⟩:=cZ.1 (show 0<#V by have:=(ah.1 (cR H v)).2;omega);exact Z.2 ⟨v,cD.2 ⟨i,p,hR _⟩⟩
 simpa using(aB.2 (aC s)).trans (tc _ d)
set_option maxRecDepth 4096 in
lemma IF(m:(n:I)<=2*((#R:I)-1))(X:(t:I)<=z)
 (T:z^1000=(n:I))(Y:1000<=z) (P:(#D:I)<=z^605)
 (Q:(#F:I)<=z^1515) (W:∀B∈F,#B=2):
 let Z:=(R.powersetCard t).filter λ U=>M8 U D∧q2 U F
 (#(R.powersetCard t):I)<=N (1/z^300)*#Z:=by
 let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let S:2<=#R:=by
  let h:=fW (n:=1000) o;exact_mod_cast (show(2:I)<=#R by
    let u:=qa o 1 1000;rw[jO,T] at u;linarith)
 let B:=R.powersetCard t;let Z:=B.filter λ U=>M8 U D∧q2 U F;let u(V) (v:V∈F):
   (∑U∈B,if 2<=#(U∩V) then (1:I) else 0)<=#B*(1/z^990)^2:=by
  apply lL V S (by positivity);rw[W _ v,eZ,<-Es,dC (by positivity)];rw[gX (by omega),nB];push_cast;let h:=J X (by positivity:0<=2*z^990);linarith[qa o 991 999,
   J Y (qb z 999)]
 let a:(∑U∈B,if 1<=#(U∩D) then (1:I) else 0)<=#B*(1/z^350)^1:=by apply lL D (by omega) (by positivity);rw[kA,eZ,<-Es,dC (by positivity)];let h:=J (bk P X (Av _) (by positivity)) (qb z 350);linarith[qa o 956 999,J Y (qb z 999)]
 let b:(#B:I)<=#Z+((#B:I)*(1/z^350)^1+(#F:I)*(#B*(1/z^990)^2)):=by
  let s:=aE u;rw[De,aD,fE] at s;refine aM ?_ (Ek EL (Ek a s));change(#B:I)<= (#{U∈B|M8 U D∧q2 U F}:I)+_;rw[<-jM,<-aH,<-aH]
  conv_lhs=> rw[<-Fc (#B:I),<-aD,<-De]
  refine aE λ U _=>?_;let w:0<=∑V∈F,if 2<=#(U∩V) then (1:I) else 0:=by positivity
  by_cases l:M8 U D
  ·by_cases y:q2 U F
   ·rw[aZ ⟨l,y⟩];split<;>linarith
   have⟨V,j,h⟩:=cD.1 y;let z:=gD (f:=λ V=>if 2<=#(U∩V) then (1:I) else 0)
    (s:=F) (by intros;split<;>norm_num) h
   rw[aZ (by rw[fJ.2 (ah.1 j).1,W _ h])] at z;split_ifs<;>linarith
  let i:1<=#(U∩D):=cZ.2 (by
    have⟨a,p,q⟩:=cD.1 l;exact⟨a,aR.2 ⟨p,q⟩⟩)
  rw[aZ i];split<;>linarith
 let j:((#B:I)*(1/z^350)^1+(#F:I)*(#B*(1/z^990)^2))*(1/z^300+1)<=#B*(1/z^300):=by
  calc
   _<=((#B:I)*(1/z^350)^1+z^1515*(#B*(1/z^990)^2))*2:=by have:1/z^300<=1:=bV (by norm_num) (fW o) |>.trans (by norm_num);exact bk (Ek EL (J Q (by positivity))) (by linarith) (by positivity) (dX (by positivity) (ak (iL p.le _) (by positivity)))
   _<=_:=by field_simp;rw[aT];apply E _ (Av _);linarith[qa o 115 164,J Y (qb z 164),fW (n:=164) o]
 refine aM ?_ (J (fg _) (Av #Z));linarith[J b (by positivity:0<=1/z^300+1)]
def qX(F Q:Ac n)(W U:Y n):I:=if qZ F Q W U then 0 else 4
def qx(c:Mm)(r:fB)(F:Ac n)(M:Mm)(z:I)(W:Y n):=
 N (2/z^300)/(M.choose #W)*
 ((if q2 W F then 1 else N 4)*(Ha r c #W/(#W).factorial)+N 4*z^520*c.choose #W)
lemma cost(Y:Q∈dF R K c r)(X:(#(qr F W):I)<=z^520):
 (∑U∈R.powersetCard #W with FY U Q,
   N (2/z^300)/(R.card.choose #W)*N (qX F Q W U))<=qx c r F #R z W:=by
 let A:={U∈R.powersetCard #W|FY U Q};let B:=zC Q (qr F W);let p:=qc Y;let b:(#{U∈A|FY U B}:I)<=z^520*c.choose #W:=by
  let s:{U∈A|FY U B}⊆B.biUnion λ V=>V.powersetCard #W:=by intro U u;have⟨a,V,v,i⟩:=Z.1 u;exact bN.2 ⟨V,v,ah.2 ⟨i,(ah.1 (Z.1 a).1).2⟩⟩
  refine(aB.2 (aC s)).trans (aM (un ?_) (J
   ((td _ p.1.2.1).trans X) (Av _)))
  intro V v;rw[aP];exact aB.2 (cH _ (p.1.2.2.2.2 V (Z.1 v).1).2)
 unfold qx;rw[<-CK];refine E ?_ (by positivity);let y:I:=if q2 W F then 1 else N 4;let a:(#A:I)<=Ha r c #W/(#W).factorial:=
  (dC (eJ.2 (BB _))).2 (Hc Y _ _)
 rw[aT (N 4)];change(∑i∈A,_)<=_;refine aM ?_ (Ek (E a (by unfold y;split<;>positivity:0<=y))
   (E b (iB _).le))
 rw[cY y,cY (N _),<-aD,<-aD,<-De,<-De,
  bv (s:=A),<-aH]
 refine aE λ U _=>?_;simp only[qX,qZ,y,B];by_cases t:q2 W F<;>by_cases p:FY U (zC Q (qr F W))<;>simp[t,p];linarith[iB (4:I)]
lemma IG{f:Y n->I}(p:∀i∈Q,|f i|<=x)(h:∀i∈P,|f i|<=x)
 (a:#Q=#P) (d:(#(Q\P):I)<=z)(xp:0<=x):
 (∑i∈Q,f i)-(∑i∈P,f i)<=2*z*x:=by
 let s:(#(P\Q):I)<=z:=by rw[kH,a,cU] at d;rwa[kH]
 let v(A B:Ac n) (g:∀i∈A,|f i|<=x) (m:(#(A\B):I)<=z):
   |∑i∈A\B,f i|<=z*x:=by refine(Eh ..).trans (aM ?_ (J m xp));rw[<-aD,<-De];exact aE λ i l=>g i (ag.1 l).1
 let i:=io (f:=f) (aN:Q∩P⊆Q);let j:=io (f:=f) (aN:P∩Q⊆P);rw[sdiff_inter_self_left] at i j;rw[cU] at i;linarith[(Eg.1 (v Q P p d)).2,(Eg.1 (v P Q h s)).1]
def zE(b:Mm)(H:Ac n)(S:Y n)(β:I)(B:Y n):I:=
 (if B∈G H then 0 else -jQ b H B)-(if B∈aI S then β else 0)
lemma qV(Y:nN H Q)(Z:dS H Q<=bE n (55/100)):
 If b c H S β q C Q=N (C+(#(G Q∩G H):I)*O 2+
 (∑B∈G Q,zE b H S β B)+∑B∈Q,if #B=c∧B⊆S then -q else 0):=by
 let a:iF b H Q=N ((#(G Q∩G H):I)*O 2+
  ∑B∈G Q,if B∈G H then (0:I) else -jQ b H B):=by
  let e:G Q∩G H=(G Q).filter λ B=>B∈G H:=by ext;simp
  rw[iF,aZ Y,e,<-aD,<-De,bv,<-aH,my];apply prod_congr rfl;intro B _;split<;>simp[DA (by norm_num:(0:I)<2)]
 let j:G Q∩aI S=(G Q).filter λ B=>B∈aI S:=by ext;simp
 let e:ey c Q S=(#{U∈Q|#U=c∧U⊆S}:I):=by unfold ey num;congr 2;ext;simp
 simp only[If,aZ Z,HY,a,<-lB,HM,zE,bC,
  <-bv,De,aD,e,j]
 congr 1;ring
lemma q8(M:Q∈dF R K c r)(v:V∈Q)(w:W⊆V)(i:Ee e)
 (re:R.image e=R) (f:IB e W U) (y:W.image e=U)(g:M8 U (qI (G H) Q W V X))
 (p:q2 U (G H∪G Q)) (E:nN H Q)(x:dS H Q<=bE n (55/100))
 (zp:1000<=z) (cz:(c:I)<=z) (qp:|q|<=1/z^400)
 (bp:∀B∈aI (Du:Y n),|zE b H S β B|<=1/z^400):
 N (1/z^300)*If b c H S β q C Q<=
 N (2/z^300)*N (qX (G H) (qz e Q) W U)*If b c H S β q C (qz e Q):=by
 let P:=qz e Q;let F:=G H;let T:=Hf i re M;let pi:(#(G Q):I)=#(G P):=(GB M).trans (GB T).symm;let M:=qc M;let T:=qc T;let L:=M.1.2.1;let u:=λ D d=>ID L v w i f y g p (D:=D) d;let cc:nN H P:=by intro B b;obtain⟨D,d,rfl⟩:=bG.1 b;exact(aC (u _ d)).trans (E _ d)
 let l:G P∩F⊆G Q∩F:=by intro B h;have⟨a,b⟩:=aR.1 h;have⟨V,v,j⟩:=bN.1 a;obtain⟨D,d,rfl⟩:=bG.1 v;exact aR.2 ⟨bN.2 ⟨_,d,(aR.1 (u D d (aR.2 ⟨j,b⟩))).1⟩,b⟩
 let ii:dS H P<=bE n (55/100):=by apply aM _ x;unfold dS;rw[cU,cU (G H)];exact aB.2 (aC l)
 let a:=qm L v w f y g E rfl;rw[dV l,gX (aC l)] at a;let h:0<=qX F P W U:=by unfold qX;split<;>norm_num
 let r1:(#(G Q∩F):I)*O 2-(#(G P∩F):I)*O 2<=qX F P W U:=by rw[<-nI];exact(J a qL).trans (eT h (by linarith[hI]))
 let m:(#(Q\P):I)<=2*z:=by
  let s:Q\P⊆zC Q (W∪U):=by intro D d;have⟨k,t⟩:=ag.1 d;refine Z.2 ⟨k,λ l=>t ?_⟩;exact bG.2 ⟨D,k,Cl (g:=id) (λ a h=>f a (bg.1 l h)) |>.trans image_id⟩
  let wz:(#W:I)<=z:=(aB.2
    ((aC w).trans (M.1.2.2.2.2 V v).2)).trans cz
  refine(aB.2 (aC s)).trans ((td _ L).trans
    ((aB.2 (dK ..)).trans ?_))
  rw[dI,<-y,BS _ e.injective];linarith
 let ee:(#(G Q\G P):I)<=2*z*z^2:=by
  let s:G Q\G P⊆(Q\P).biUnion aI:=by intro A a;have⟨s,t⟩:=ag.1 a;have⟨D,d,k⟩:=bN.1 s;exact bN.2 ⟨D,ag.2 ⟨d,λ l=>t (bN.2 ⟨_,l,k⟩)⟩,k⟩
  refine(aB.2 (aC s)).trans ((un ?_).trans (J m (bH _)));intro D d;rw[aI,aP];exact(aB.2 (fd ..)).trans
   (by rw[Bm];exact kI (Av _) ((aB.2 ((M.1.2.2.2.2 D (ag.1 d).1).2)).trans cz) _)
 let zz:0<z:=by linarith
 let d:=IG (λ B h=>bp B (cR Q h)) (λ B h=>bp B (cR P h))
  (Nat.cast_injective pi) ee (by positivity)
 let j(B:Y n):|(if #B=c∧B⊆S then -q else 0)|<=1/z^400:=by
  split
  ·rwa[abs_neg]
  rw[abs_zero];positivity
 let k:=IG (λ B _=>j B) (λ B _=>j B) (M.1.2.2.2.1.trans T.1.2.2.2.1.symm) m (by positivity);let r2:2*(2*z*z^2)*(1/z^400)+2*(2*z)*(1/z^400)<=1/z^300:=by
  field_simp;let o:1<=z:=by linarith
  linarith[qa o 2 98,fW (n:=98) o,
   J zp (qb z 98)]
 rw[qV E x,qV cc ii,<-lB,<-lB,<-lB,Dy];dsimp only[P,F] at r1 d ⊢;rw[show 2/z^300=1/z^300+1/z^300 by ring];linarith
lemma IH(L:Ag n M K c r)(E:(M:I)<=n)(Y:Q∈dF R K c r)(v:V∈Q)(w:W⊆V)(S:(c:I)<=z)
 (T:1000<=z) (O:z^1000=(n:I))(C:dS H Q<=z^550) (N:(#X:I)<=z^600)
 (U:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511):
 (#(qI (G H) Q W V X):I)<=z^605∧(#(G H∪G Q):I)<=z^1515:=by
 let o:1<=z:=by linarith
 let P:0<=z:=by linarith
 let F:=GB Y;let Y:=qc Y;let q(D) (d:D∈Q):(#D:I)<=z:=(aB.2 (Y.1.2.2.2.2 D d).2).trans S;let a(D) (h:(#D:I)<=z):(#(qr (G H) D):I)<=z^512*2:=by
  unfold qr;rw[pow_succ'];exact(ub _ (λ B b=>(tw (Z.1 b).1).le)).trans
   (J ((tc D U).trans (J h (by positivity))) (by norm_num))
 let j:=(ub (zC Q (qr (G H) W)) (λ B b=>q B (Z.1 b).1)).trans
  (J ((td _ Y.1.2.1).trans (a W ((aB.2 (aC w)).trans (q V v)))) P)
 let k:=(ub (G Q∩G H) (λ B b=>(tw (aR.1 b).1).le)).trans
  (J (by rw[cU];exact C:(#(G Q∩G H):I)<=z^550) (by norm_num))
 have u {α:Type} [DecidableEq α] (B D:Mn α):(#(B∪D):I)<=#B+(#D:I):=by exact_mod_cast dK B D
 constructor
 ·unfold qI
  let l:=(u ..).trans (Ek ((u X V).trans (Ek N (q V v))) k);refine((u ..).trans (Ek ((u ..).trans (Ek l (a V (q V v)))) j)).trans ?_;linarith[qa o 600 604,qa o 1 604,
   qa o 550 604,qa o 512 604,qa o 513 604,
   J T (qb z 604),fW (n:=604) o]
 let l:=F.le.trans ((fR L ( (Y.1.2.2.2.2 V v).1.trans (Y.1.2.2.2.2 V v).2)).2.2.2.trans
  (bk E S (Av _) (Av _)))
 refine((u ..).trans (Ek (IE U) l)).trans ?_;rw[<-O];linarith[qa o 1511 1514,qa o 1001 1514,
  J T (qb z 1514),fW (n:=1514) o]
lemma qq(rr:Ag n M K c r)(rm:#R=M)(mn:(M:I)<=n)
 (m:(n:I)<=2*((#R:I)-1))(cm:c<=M)
 (O:(c:I)<=z) (P:1000<=z) (L:z^1000=(n:I))(zt:bE n (55/100)=z^550)
 (T:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511)
 (qp:|q|<=1/z^400) (bp:∀B∈aI (Du:Y n),|zE b H S β B|<=1/z^400):
 Ia R K c r (If b c H S β q C) (qx c r (G H) M z) ⌊z^600⌋₊:=by
 let zz:0<z:=by linarith
 let F:=G H;refine⟨λ W=>?_,?_⟩
 ·unfold qx;have:=Hb (r:=r) (c:=c) (l:=#W);split<;>positivity
 intro W s lo hi;let E:=(aB.2 hi).trans O;let ne:(#(qr F W):I)<=z^520:=by
  refine(ub _ (λ B b=>(tw (Z.1 b).1).le)).trans
   ((J ((tc W T).trans (J E (by positivity))) (by norm_num)).trans ?_)
  let o:1<=z:=by linarith
  linarith[qa o 512 519,fW (n:=519) o,J P (qb z 519)]
 let sw(U:Y n):∃e:Ef (Fin n),U∈R.powersetCard #W->
    Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
  by_cases u:U∈R.powersetCard #W
  ·have⟨e,j⟩:=IC s u;exact⟨e,λ _=>j⟩
  exact⟨1,λ j=>False.elim (u j)⟩
 choose e he using sw
 let g:=If b c H S β q C;let w:=λ U Q=>N (2/z^300)/(R.card.choose #W)*N (qX F Q W U);refine⟨e,w,λ U u=>?_,λ U Q=>by unfold w;positivity,λ Q a=>?_,?_⟩
 ·have⟨i,h,y,f⟩:=he U u
  exact⟨i,h,y,λ _=>qf f⟩
 ·rw[<-rm];exact cost a ne
 intro X _ l _ Q a v;have⟨V,d,v⟩:=v;let x(U):0<=w U (qz (e U) Q)*g (qz (e U) Q):=by
  refine ak (by unfold w;positivity) ?_;unfold g If;split
  ·exact ak (Gw ..) (iB _).le
  exact EL
 by_cases h:0<g Q
 case neg=>exact(le_of_not_gt h).trans (Dq λ U _=>x U)
 let j:dS H Q<=bE n (55/100)∧nN H Q:=by unfold g If HY iF at h;split_ifs at h<;>first | exact⟨by assumption,by assumption⟩ | simp_all only[eL,lt_self_iff_false]
 let D:=qI F Q W V X;let B:=(R.powersetCard #W).filter λ U=>M8 U D∧q2 U (F∪G Q);have⟨db,fb⟩:=IH rr mn a d v O P L (j.1.trans_eq zt)
  ((aB.2 l).trans (BD (by positivity))) T
 let r:=IF m E L P db fb (λ B b=>(bF.1 b).elim
  (λ h=>(ah.1 (cR H h)).2)
  (λ h=>(ah.1 (cR Q h)).2))
 let sub:B⊆(R\X).powersetCard #W:=by
  intro U u;have⟨k,i,_⟩:=Z.1 u;have⟨l,t⟩:=ah.1 k;exact ah.2 ⟨λ a p=>ag.2 ⟨l p,λ q=>bg.1 i p
    (by unfold D qI;grind)⟩,t⟩
 refine aM ?_ (ao sub (λ U _ _=>x U));let A:0<(R.card.choose #W:I):=eJ.2 (fF (by omega));rw[aP] at r
 calc
  g Q<=∑_∈B,N (1/z^300)*g Q/(R.card.choose #W):=by rw[De,aD,<-hJ,dC A];linarith[J r h.le]
  _<=_:=by
   refine aE λ U u=>?_;have⟨k,m,p⟩:=Z.1 u;have⟨i,l,y,f⟩:=he _ k;refine(Ev (q8 (C:=C) a d v i l f y m p j.2 j.1 P O qp bp)
    A.le).trans_eq ?_
   unfold w F;ring
lemma qk(B:Y n)(u:B∈aI Du)(W:2<=b)(T:4<=(n:I)):
 0<=dU b H B∧dU b H B<=2*bS n b:=by
 let A:={U∈eF b H|B∈aY H U};let k(U) (a:U∈A):B⊆U∧#U=b∧(aI U∩G H).card<=1:=by
  have⟨v,w⟩:=Z.1 a;have⟨o,l⟩:=ag.1 v;exact⟨(ah.1 (ag.1 w).1).1,(ah.1 (ag.1 o).1).2,
   Nat.le_of_not_gt (λ h=>l (Z.2 ⟨o,h⟩))⟩
 let e:(#A:I)<= (n-2).choose (b-2):=by
  let a:#A<=#((Du\B).powersetCard (b-2)):=by
   apply lI (λ U=>U\B)
   ·intro U h
    exact ah.2 ⟨dk (bT _) (Subset.refl _),
     by rw[dV (k _ h).1,(k _ h).2.1,(ah.1 u).2]⟩
   intro U h V v i;dsimp at i;rw[<-(jL (k _ h).1),<-(jL (k _ v).1),i]
  rw[aP,dV (bT _),bB,(ah.1 u).2] at a;exact_mod_cast a
 unfold dU;refine⟨by unfold cI AS;positivity,?_⟩;let X:0<d n:=by rw[d,cG];nlinarith
 calc
  _<=∑_∈A,2*cx b:=by apply aE;intro U a;have⟨_,v,j⟩:=k _ a;rw[fS v,cI,cI,aY,AS,AS,bW (by positivity),Fd];rw[du,dC (by positivity),Fp,<-pow_succ'];exact fT (by norm_num) (by rw[kH,cU];omega)
  _<=_:=by
   rw[De,aD];refine(J e (ak (by norm_num) (cE _).le)).trans_eq ?_;let t:n.choose b*b.choose 2=n.choose 2*(n-2).choose (b-2):=hZ W;let a:=bZ (Nat.cast:Mm->I) t;rw[ku,ku] at a;rw[bS,<-hJ,eq_div_iff X.ne'];change _*(n.choose 2:I)=2*((n.choose b:I)*cx b*(b.choose 2:I))
   linarith[bZ (λ x:I=>x*cx b) a]
lemma IN(h:bs n b x)(u:W∈aI Du):|zE b H ∅ 0 W|<=5/(aV n)^450:=by
 let z:=aV n;let l:1000<=z:=h.small.2.2.2;let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let Y:=zx n;have⟨n4,b2,_⟩:=bw h;have⟨a,d1⟩:=qk (H:=H) W u b2 n4;let Z:0<=bS n b:=by linarith
 let T:d b<=z^2:=(aB.2 (fd ..)).trans
  (by rw[Bm];exact kI (Av _) h.small.2.1 _)
 let V:(n:I)^2<=4*d n:=by rw[d,cG];nlinarith
 let hi:bS n b<=1/z^450:=by
  let X:nu n b<=z^1510:=by unfold z;rw[h.mean,cW];exact jv (by linarith) (by push_cast;linarith[h.hi])
  rw[bS,iJ (by nlinarith) (by positivity),Fp];refine(J (bk X T (Av _) (by positivity)) (by positivity)).trans ?_;rw[<-Y] at V;linarith[qa o 1962 1999,fW (n:=1999) o,J l (qb z 1999)]
 let U:bS n b<=1:=hi.trans (bV (by norm_num) (fW o) |>.trans (by norm_num));let g:(d b-1)*bS n b<=1:=by refine(J (by linarith:d b-1<=z^2) Z).trans ((E hi (bH _)).trans ?_);rw[Fd,Ex (by positivity)];exact fT o (by decide)
 let t:0<=d b:=Av _;let v:=E (by nlinarith:-1<=(d b-1)*bS n b) a;change _<=5/z^450;rw[show 5/z^450=5*(1/z^450) by ring];simp only[zE,jQ,ite_self,N6];split<;>apply Eg.2<;>constructor<;>
  linarith[E g a,E U Z,bH (bS n b)]
lemma qv(h:bs n b x)(Q:0<=β)(R:β<=1/(aV n)^450)
 (B:Y n)(u:B∈aI Du):|zE b H S β B|<=1/(aV n)^400:=by
 let z:=aV n;let l:1000<=z:=h.small.2.2.2;let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let j:6/z^450<=1/z^400:=by rw[iJ (by positivity) (by positivity)];linarith[qa o 400 449,fW (n:=449) o,J l (qb z 449)]
 rw[show zE b H S β B=zE b H ∅ 0 B-(if B∈aI S then β else 0) by simp[zE]]
 let w:=Eg.1 (IN (H:=H) h u);rw[show 6/z^450=5/z^450+1/z^450 by ring] at j;unfold z at j
 split<;>apply Eg.2<;>constructor<;>linarith only[j,w.1,w.2,Q,R]
def qy(s:nK n M K c):Hw M K c:=by
 let u:=(M:I)/K;let v:=0.825-((c:I)-u)*O 2/2;let a:=gC (0.02:I) v;let b:=eK (0.02:I) v;refine⟨0.02,0.0001,5000,u/10^11,min 0.02 v,by norm_num,by norm_num,?_,
  by norm_num,by norm_num,?_,?_,a,by linarith,?_⟩
 ·let h:=cX (by norm_num:0<(0.02:I)⁻¹)
  rw[lF] at h;linarith
 ·unfold u;linarith[s.low,s.far,s.large]
 ·unfold u;linarith[bI (M:I) s.kp.ne',s.mp]
 exact kP.1 b
def BX(f:Prop->Prop->Prop->Prop)(b:Mm)(y:I)(H P:Ac n)(S R:Y n)(M K:Mm)(r:fB)(s:nK n M K (b-1)):=
 let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let Y0:=HM c β q R P;let g:=If b c H S β q C;let u:=HO c (O 2+bE n (-45/100)) 0;let l:=⌊aV n^600⌋₊;let a:=qx c r (G H) M (aV n)
 let B:=qy s;let G0:=bE n 0.57
 f (∀Q∈dF R K c r,iU b H Q-> g Q<=lY b H K r R*N G0)
 (C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
   β*dD c r+q*r c+0.001)
 ((∑W∈Ga P R,u W*a W)<=Y0+0.001∧
 G0-Y0+1+O #R-B.η*l+(∑W∈Ga P R,Ht #R c r u (qo B) W)<= -7∧
 G0-Y0+1+O #R-qR B+(∑W∈Ga P R,Ht #R c r u (Hy B P) W)<= -7)
def RX(f:Prop->Prop->Prop->Prop):=Reg λ n b x=>∀k (H:Ac n),kU n k->(dE b H).Nonempty->
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->
  ∀i∈(dA b k (x-1) H M K r).C,∀A∈AT b k (x-1) H M K,
   ∀s:nK n M K (b-1),BX f b (x-1) H i.2 (cC i.1) (cC A) M K r s)
def Rest:=RX (λ p q r=>p∧q∧r)
def KE:=RX (λ p q _=>p∧q)
def KF:=RX (λ _ _ r=>r)
end DT
end
namespace DT
section
variable {n b c M K k t:Mm}{H F Q A:Ac n}{r:fB}{R S W:Y n}{x z q β C:I}
namespace RA
structure qA(n M K c:Mm)(r:fB)(H:Ac n)(R:Y n)(z:I):Prop where
 rr:Ag n M K c r
 rm:#R=M
 mn:(M:I)<=n
 m:(n:I)<=2*((#R:I)-1)
 cm:c<=M
 hc:2<=c
 cz:(c:I)<=z
 zp:1000<=z
 zn:z^1000=(n:I)
 deg:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511
 dm:(n:I)^2<=4*d M
 dp:0<d M
variable (a:qA n M K c r H R z)
include a
lemma ef:dD c r<=z^1001:=by
 rw[iK,a.zn];exact(fR a.rr (by have:=a.hc;omega)).2.2.2.trans
   (bk a.mn a.cz (Av _) (Av _))
lemma qN:dD c r*z^990<=d M:=by
 let p:=qd a.zp;let b:=a.dm;rw[<-a.zn] at b;refine(J (ef a) (by positivity)).trans ?_;linarith[qa p 1991 1999,fW (n:=1999) p,
  J a.zp (qb z 1999)]
lemma IJ:(#(G H):I)<=z^1511:=by refine(IE a.deg).trans_eq ?_;rw[<-a.zn];ring
lemma IK(h:F⊆G H):G F=F∧∀i:Fin n,(#{V∈G F|i∈V}:I)<=z^511:=by
 have s (B) (b:B∈F):#B=2:=(ah.1 (cR H (h b))).2;let e:G F=F:=by
  ext B;constructor
  ·intro y
   have⟨V,v,u⟩:=bN.1 y;have⟨i,j⟩:=ah.1 u;rwa[aL i (by rw[j,s V v])]
  exact λ b=>bN.2 ⟨B,b,ah.2 ⟨Subset.refl _,s B b⟩⟩
 rw[e];exact⟨rfl,λ i=>(aB.2 (aC (jS _ h))).trans (a.deg i)⟩
def IL(R:Y n)(K c:Mm)(r:fB)(F:Ac n):=
 (dF R K c r).filter λ Q=>M8 (G Q) F
lemma qG(h:F⊆G H)(w:#W=2):
 let E0:=IL R K c r F
 (#{Q∈E0|W∈G Q}:I)*d M<=2*#E0*dD c r:=by
 intro E0;have p:1<=z:=by linarith[a.zp]
 have u:=qa p 1 300;rw[jO] at u;have y:N (1/z^300)<=2:=by rw[<-DJ (by norm_num)];have f:1/z^300<=1/2:=bV (by norm_num) (by linarith[a.zp]);linarith[gG]
 let B:=R.powersetCard 2;let D:={Q∈E0|W∈G Q};by_cases de:D.Nonempty
 case neg=>
  change(#D:I)*_<=_;rw[gT.1 de,dY,gE,eL];exact ak (by positivity) (fR a.rr (by have:=a.hc;omega)).2.2.1
 have⟨Q,v⟩:=de;have⟨e,i⟩:=Z.1 v;have⟨V,l,j⟩:=bN.1 i;have s:W⊆R:=by have t:=(Z.1 e).1;let t:=qc t;rw[<-t.1.2.2.1];exact λ _ b=>bN.2 ⟨V,l,(ah.1 j).1 b⟩
 have L(U:Y n):∃e:Ef (Fin n),U∈B->
    Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
  by_cases k:U∈B
  ·have⟨e,j⟩:=IC s (show U∈R.powersetCard #W by rw[w];exact k)
   exact⟨e,λ _=>j⟩
  exact⟨1,λ j=>False.elim (k j)⟩
 choose f hf using L
 let T:=λ U Q=>qz (f U) Q∈E0∧U∈G (qz (f U) Q);have O(P) (C:P∈D):d M<=2*(#{U∈B|T U P}:I):=by
  have⟨k,i⟩:=Z.1 C;have⟨V,l,j⟩:=bN.1 i;have b:=(ah.1 j).1;have⟨t,g⟩:=Z.1 k;have⟨o,dd⟩:=IK a h;have J:dS F P<=z^550:=by rw[dS,o,cU,aQ.1 g];simp;positivity
  have⟨db,fb⟩:=IH (X:=∅) a.rr a.mn t l b a.cz a.zp a.zn J (by simp;positivity) dd;have m:=IF a.m ((aB.2 a.hc).trans a.cz) a.zn a.zp db fb
    (λ B b=>(bF.1 b).elim (λ l=>(ah.1 (cR F l)).2)
    (λ l=>(ah.1 (cR P l)).2))
  rw[aP,a.rm] at m;refine m.trans (bk y (aB.2 (aC ?_)) (Av _) (by norm_num));intro U h;have⟨k,r,su⟩:=Z.1 h;have⟨i,re,y,fx⟩:=hf _ k;refine Z.2 ⟨k,⟨Z.2 ⟨Hf i re t,?_⟩,bN.2
   ⟨_,hS _ l,ah.2 ⟨(show U⊆V.image (f U) from(Cn (f U) b) |> λ h=>by rwa[y] at h),(ah.1 k).2⟩⟩⟩⟩
  let t:=qc t;apply bg.2;intro A d u;have⟨V,v,j⟩:=bN.1 d;obtain⟨X,x,rfl⟩:=bG.1 v;have m:=ID t.1.2.1 l b i fx y r su x (aR.2 ⟨j,o.symm ▸ u⟩);exact bg.1 g (bN.2 ⟨X,x,(aR.1 m).1⟩) u
 have S(U) (u:U∈B):(#{P∈D|T U P}:I)<=#{P∈E0|U∈G P}:=by
  apply aB.2;apply lI (qz (f U))
  ·exact λ _ h=>Z.2 (Z.1 h).2
  exact(show Ee (qz (f U)) from Hd (hf U u).1).injective.injOn
 have l:=aE O;rw[De,aD,<-CK] at l;refine l.trans ?_;simp_rw[<-jM];have u:=aE S;simp_rw[<-jM] at u;rw[fE] at u;refine(E u (by norm_num:0<=(2:I))).trans ?_;rw[fE,aT,<-aD,<-De];apply E _ (by norm_num);refine aE λ P h=>?_
 rw[jM,<-GB (Z.1 h).1];exact aB.2 (aC (λ _ y=>(Z.1 y).2))
lemma IM(h:F⊆G H):
 (#(dF R K c r):I)<=N (#F*(4/z^990))*#(IL R K c r F):=by
 induction F using dH with
 | empty=>simp[IL]
 | @insert W F l ih=>
  let Y:=IL R K c r F;let A:=IL R K c r (insert W F);let B:={Q∈Y|W∈G Q};let j:(#Y:I)<=#A+(#B:I):=by
   let s:Y⊆A∪B:=by
    intro Q q;have⟨v,i⟩:=Z.1 q;by_cases t:W∈G Q
    ·exact cF _ (Z.2 ⟨q,t⟩)
    exact dG _ (Z.2 ⟨v,by simp[t,i]⟩)
   exact_mod_cast (aC s).trans (dK ..)
  let X:F⊆G H:=(fC ..).trans h;let p:=qd a.zp;let o:4<=z^990:=by let u:=qa p 1 990;rw[jO] at u;linarith[a.zp]
  let m:(#B:I)*z^990<=2*#Y:=by
   apply eG _ a.dp;linarith[J (qG a X (ah.1 (cR H (h (iZ W F)))).2) (qb z 990),
     E (qN a) (by positivity:0<=2*(#Y:I))]
  rw[dR l,nB,jq,Fp,lB,aT];refine(ih X).trans (E (aM ?_ (J (fg _) (Av _))) (iB _).le);change(#Y:I)<=(4/z^990+1)*#A;rw[jq,Fp,du,<-FA,dC (by positivity)];linarith[J j (qb z 990),E o (Av #B)]
lemma zF(h:bs n b x)(Y:z=aV n)(u:Q∈dF R K c r)
 (X:nN H Q)(Z:dS H Q<=bE n (55/100)):
 ∃t:I,iF b H Q=N (dS H Q*O 2+t)∧|t|<=5*z^551:=by
 refine⟨∑B∈G Q,zE b H ∅ 0 B,?_,?_⟩
 ·let e:=qV (b:=b) (c:=0) (S:=∅) (β:=0) (q:=0) (C:=0) X Z
  rw[If,aZ Z,HY] at e;simpa[HM,dS,cU] using e
 let p:0<z:=by linarith[a.zp]
 refine(Eh ..).trans ((aE
   (λ W w=>IN (H:=H) h (cR Q w))).trans ?_)
 rw[De,aD,GB u,<-Y,<-hJ,bW (by positivity)];linarith[ef a]
lemma IP(h:bs n b x)(Y:z=aV n)(W:c=b-1):
 N (-9*z^551)<=lY b H K r R:=by
 let p:=qd a.zp;let v:0<(#(dF R K c r):I):=by rw[HV a.rr a.rm];exact AJ ..
 rw[lY,av,<-W,dC v];refine(E (IM a (Subset.refl (G H))) (iB _).le).trans ?_;rw[<-aT,<-lB,cY,<-aD,<-De];refine aM ?_ (ao (aJ (λ Q=>M8 (G Q) (G H)) (dF R K c r))
   (λ Q _ _=>Gw ..))
 apply aE;intro Q q;have⟨u,g⟩:=Z.1 q;let X:nN H Q:=by
  intro V y;let e:M8 (aI V) (G H):=bg.2 λ B w=>bg.1 g (bN.2 ⟨V,y,w⟩);rw[aQ.1 e];simp
 let e:dS H Q=0:=by rw[dS,cU,aQ.1 g];simp
 have⟨t,w,d⟩:=zF a h Y u X (by rw[e];unfold bE;positivity);let l:(#(G H):I)*(4/z^990)<=4*z^551:=by rw[<-hJ,bW (by positivity)];linarith[IJ a,qa p 1511 1541]
 rw[w,Dy,e];linarith[(Eg.1 d).1]
lemma compare(h:bs n b x)(Z:z=aV n)(V:c=b-1)(O:C<=z^300)
 (M:0<=β) (T:0<=q) (S:Y n) (u:Q∈dF R K c r)(j:iU b H Q):
 If b c H S β q C Q<=lY b H K r R*N (bE n 0.57):=by
 let p:=qd a.zp;have⟨t,e,d⟩:=zF a h Z u j.1 j.2.1;let U:0<=HM c β q S Q:=by unfold HM ey num;positivity
 let X:0<=dS H Q:=Av _;let P:dS H Q<=z^550:=j.2.1.trans_eq (by rw[Z,cW];norm_num);let W:bE n 0.57=z^570:=by rw[Z,cW];norm_num
 refine aM ?_ (J (IP a h Z V) (iB _).le);rw[If,aZ j.2.1,HY,e,<-lB,<-lB,Dy,W];linarith[E hI.le X,(Eg.1 d).2,
  qa p 300 569,qa p 550 569,
  qa p 551 569,fW (n:=569) p,J a.zp (qb z 569)]
lemma IQ(Z:(t:I)<=z):
 let B:=R.powersetCard t
 (#{W∈B|¬q2 W (G H)}:I)<=#B*(1/z^300):=by
 intro B;let p:=qd a.zp;let v:=IF (D:=∅) a.m Z a.zn a.zp (by simp;positivity)
  ((IJ a).trans (qa p 1511 1515)) (λ W w=>(ah.1 (cR H w)).2)
 simp only[disjoint_empty_right,jF] at v;let u:N (-(1/z^300))*(#B:I)<=#{W∈B|q2 W (G H)}:=by rw[nh,<-Es,bW (iB _),cY];exact v
 let m:=(J (fg _) (Av #B)).trans u;let d:=(jJ (s:=B) (λ W=>q2 W (G H)));let h:=bZ (Nat.cast:Mm->I) d;rw[dI] at h;linarith
omit a in
lemma IR {N0 D E0 T V:I}(W:1000<=z)(Z:0<N0)
 (M:0<=D) (X:D<=N0) (O:E0<=N0*(1/z^300)) (Q:0<=T) (R:T<=z^1001)
 (S:0<=V) (U:V<=z^2):
 N (2/z^300)/N0*((D+E0*N 4)*T+D*(N 4*z^520*V))<=D/N0*T+z^750:=by
 have p:1<=z:=by linarith
 have P:=iB 4;have e:N 4<=55:=by rw[show(4:I)=↑(4:Mm)*(1:I) by norm_num,DB];exact(kI (iB 1).le DE.le 4).trans (by norm_num)
 have o:=qa p 1 300;rw[jO] at o;have k:2/z^300<=1/2:=by rw[bW (by positivity)];linarith
 have l:N (2/z^300)<=1+4/z^300:=by refine(Dx (by positivity) (by linarith)).trans ?_;rw[bW (by linarith),show 4/z^300=2*(2/z^300) by ring];nlinarith[show 0<=2/z^300 by positivity]
 have Y:0<=N (2/z^300):=(iB _).le;have u:N (2/z^300)<=2:=by linarith only[l,k,show 4/z^300=2*(2/z^300) by ring]
 have j:N (2/z^300)*(D+E0*N 4)<=D+N0*(114/z^300):=by
  rw[eV];have n:=(J (J O P.le) Y);have m:=(E (E e (show 0<=N0*(1/z^300) by positivity)) Y);have h:=J u (show 0<=N0*(1/z^300)*55 by positivity);have v:=J l M;simp only[show 114/z^300=114*(1/z^300) by ring,show 4/z^300=4*(1/z^300) by ring] at *
  linarith only[n,m,h,v,J X (show 0<=1/z^300 by positivity)]
 have i:N (2/z^300)*(D*(N 4*z^520*V))<=N0*(110*z^522):=by
  refine(bk u (bk X
   (bk (J e (by positivity)) U S (by positivity))
    (by positivity) Z.le) (by positivity) (by positivity)).trans_eq ?_
  ring
 have r:114/z^300*T+110*z^522<=z^750:=by
  refine(Ek (E R (by positivity)) EL).trans ?_;rw[du,<-kP,bW (by positivity)];linarith only[qa p 1001 1049,qa p 822 1049,
   J W (qb z 1049),fW (n:=1049) p]
 rw[du,du,bW Z,jq _ _ N0,bI _ Z.ne'];linarith only[J j Q,i,E r Z.le]
lemma IS(S:Y n)(P:t<=c)
 (K:Ha r c t/t.factorial<=z^1001) (L:(c.choose t:I)<=z^2):
 (∑W∈HJ R S t,qx c r (G H) M z W)<=
 (1-((#(S∩R)).choose t:I)/M.choose t)*(Ha r c t/t.factorial)+z^750:=by
 let B:=R.powersetCard t;let D:=HJ R S t;let T:=Ha r c t/t.factorial;let X:I:=M.choose t;let V:I:=c.choose t;let F:=G H;let O:0<X:=eJ.2 (fF (P.trans a.cm));let U:(#B:I)=X:=by rw[show #B=(#R).choose t from aP ..,a.rm]
 let s:D⊆B:=aJ _ _;let C:(#D:I)/X=1-((#(S∩R)).choose t:I)/X:=by
  let k:{W∈B|W⊆S}=(S∩R).powersetCard t:=by ext W;simp only[B,Z,ah,gK];tauto
  let i:=jJ (s:=B) (λ W=>W⊆S);rw[k,aP] at i;let j:=bZ (Nat.cast:Mm->I) i;rw[dI,U] at j;rw[eq_sub_iff_add_eq,<-mG,div_eq_iff O.ne',Fp,kV];exact j
 let A:(#{W∈D|¬q2 W F}:I)<=X*(1/z^300):=by
  rw[<-U];exact(aB.2 (aC (jS _ s))).trans
    (IQ a ((aB.2 P).trans a.cz))
 let Q:0<=T:=EA Hb (Av _);rw[<-C];refine aM ?_ (IR a.zp O (Av #D) ((aB.2 (aC s)).trans_eq U) A
   Q K (Av _) L)
 rw[<-jM,Dp];let e:(#D:I)=∑_∈D,(1:I):=by simp
 rw[show(#D:I)+(∑W∈D,(if ¬q2 W F then (1:I) else 0)*N 4)=
   ∑W∈D,(1+(if ¬q2 W F then (1:I) else 0)*N 4) by rw[aH,e],
   Dp,<-aD,<-De,<-aH,CK]
 refine aE λ W w=>?_;rw[qx,(ah.1 (Z.1 w).1).2];apply E _ (by positivity);refine Ek ?_ EL;apply J _ Q;unfold F;split_ifs<;>first | tauto | linarith[iB (4:I)]
lemma IT (S:Y n)(O:β=dD c r/d M)(T:q=(r c:I)/nu M c∨q=0)
 (Q:0<=β) (P:β<=1/z^800) (V:0<=q)(U:q<=1/z^800):
 let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let v:=qx c r (G H) M z
 C+β*(∑W∈HJ R S 2,v W)+q*(∑W∈HJ R S c,v W)<=
   β*dD c r+q*r c+0.001:=by
 let p:=qd a.zp;let m:=a.hc;let l:1<=c:=by omega
 let i:Ha r c 2/(2:Mm).factorial=dD c r:=by rw[Il,BC];push_cast;ring
 let j:Ha r c c/c.factorial=(r c:I):=by rw[Im r l,EW _ (eJ.2 (BB _)).ne']
 let f:=IS a S m (by rw[i];exact ef a)
   ((aB.2 (fd ..)).trans (by rw[Bm];exact kI (Av _) a.cz _))
 let X:(r c:I)<=z^1001:=by refine(fR a.rr l).1.trans (a.mn.trans ?_);rw[<-a.zn];apply fT p;decide
 let g:=IS a S (le_refl c) (by rw[j];exact X) (by rw[Bw,kj];exact fW p);rw[i] at f;rw[j] at g;let Z:=#(S∩R);let e:β^2*d Z=β*((Z.choose 2:I)/M.choose 2)*dD c r:=by rw[O];unfold d;ring
 let w:q^2*nu Z c=q*((Z.choose c:I)/M.choose c)*r c:=by
  rcases T with h|h
  ·let u:0<(M.choose c:I):=eJ.2 (fF a.cm)
   let v:0<(2:I)^(-d c):=by positivity
   rw[h];unfold nu;field_simp
  rw[h];ring
 let t:(1/z^800)*z^750<=0.0005:=by rw[du,bW (by positivity)];let u:=qa p 752 800;let v:=J a.zp (qb z 750);linarith[J a.zp (qb z 751),fW (n:=750) p]
 dsimp only;unfold Z at e w;linarith[E f Q,E g V,(J P (by positivity)).trans t,(J U (by positivity)).trans t]
lemma charge(S:Y n)(Q:β=dD c r/d M)(T:q=(r c:I)/nu M c∨q=0)
 (V:0<=β) (U:β<=1/z^800) (Z:0<=q)(X:q<=1/z^800):
 β^2*d #(S∩R)+q^2*nu #(S∩R) c<=z^300:=by
 let p:=qd a.zp;let m:=a.hc;have⟨u,_,f,_⟩:=fR a.rr (by omega);let v:(r c:I)<=z^1001:=(u.trans a.mn).trans (by rw[<-a.zn];exact fT p (by decide));let l(t:Mm):0<=∑W∈HJ R S t,qx c r (G H) M z W:=by apply Dq;intro W _;have:=Hb (r:=r) (c:=c) (l:=#W);unfold qx;split<;>positivity
 let j:1/z^800*z^1001=z^201:=by field_simp
 linarith[IT a S Q T V U Z X,E (l 2) V,E (l c) Z,
   bk U (ef a) f (by positivity),bk X v (Av _) (by positivity),
   qa p 201 299,fW (n:=299) p,J a.zp (qb z 299)]
end RA
open RA
lemma zy(h:bs n b x)(hx:996/1000<x)(u:fQ b k (x-1) H M K r)(ha:A∈AT b k (x-1) H M K):
 let z:=aV n;let c:=b-1;let β:=dD c r/d M;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0
 qA n M K c r H (cC A) z∧0<=β∧β<=1/z^800∧0<=q∧(q=(r c:I)/nu M c∨q=0)∧q<=1/z^800:=by
 intro z c β q;let l:1000<=z:=h.small.2.2.2;let o:1<=z:=by linarith
 let p:0<z:=by linarith
 let Y:=zx n;have⟨n4,b2,bn,_⟩:=bw h;have⟨j,m,_⟩:=Z.1 ha;have⟨g,_,_,t,_,rr,_⟩:=u;let S:(M:I)<=n:=aB.2 t.2.1;let L:85*(n:I)<=100*M:=by exact_mod_cast t.1
 let N:1000<=(n:I):=by linarith[show z<=n by rw[<-Y];simpa using qa o 1 1000]
 let O:(c:I)<=b:=aB.2 (cJ ..);let P:(n:I)^2<=4*d M:=by rw[d,cG];nlinarith
 let a:qA n M K c r H (cC A) z:=by
  refine⟨rr,m,S,by rw[m];linarith,aB.1 (by linarith:(c:I)<=M),(HW h).1,
   O.trans h.small.2.1,l,Y,?_,P,by nlinarith⟩
  intro i;let e:num (G H) (λ V=>i∈V)=(#{V∈G H|i∈V}:I):=by unfold num;congr 2;ext;simp
  unfold z;rw[<-e,cW];refine(g.1.2.1 i).trans (jv (by linarith) ?_);push_cast;rcases jC 0 (x-1) with a|a
  ·rw[max_eq_right a];linarith[h.hi]
  rw[ER a];norm_num
 have⟨rc,_,ep,_⟩:=fR a.rr (by have:=a.hc;omega);let U:0<=β:=EA ep a.dp.le;let R:β<=1/z^800:=by unfold β;rw[iJ a.dp (by positivity),Fp];exact(E (qa o 800 990) ep).trans (qN a)
 let X:0<=q:=by unfold q nu;split<;>positivity
 let W:q=(r c:I)/nu M c∨q=0:=by unfold q;split<;>simp
 let T:q<=1/z^800:=by
  let v:=denseNu (M:=M) h hx (by
   let y:=(Z.1 (Z.1 j).1).2.2;rw[cC,dV (bT _),bB] at m;rw[<-m,gX (by simpa using gA (fz A))];linarith)
  rcases W with e|e
  ·let Q:0<nu M c:=Fr
     (by nlinarith:(0:I)<aV n^200*nu M (b-1)) (by positivity)
   rw[e,iJ Q (by positivity),Fp];apply gs _ (by positivity:0<z^200);refine aM ?_ v;refine(E (J (rc.trans S) (by positivity)) (by positivity)).trans_eq ?_;rw[<-Y];ring
  rw[e];positivity
 exact⟨a,U,R,X,W,T⟩
lemma II(h:bs n b x)(U:996/1000<x)
 (u:fQ b k (x-1) H M K r)(a:A∈AT b k (x-1) H M K):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0
 Ia (cC A) K c r (If b c H S (dD c r/d M) q C)
  (qx c r (G H) M (aV n)) ⌊aV n^600⌋₊:=by
 have⟨d,e,f,g,_,q⟩:=zy h U u a;let p:=qd d.zp;refine qq d.rr d.rm d.mn d.m d.cm d.cz d.zp d.zn (by rw[cW];norm_num) d.deg ?_
  (qv h e (f.trans (bV (jE (by linarith[d.zp]:0<aV n) _) (qa p 450 800))))
 rw[cK g];exact q.trans (bV (jE (by linarith[d.zp]:0<aV n) _) (qa p 400 800))
lemma reduce(d:Rest):vZ:=by
 filter_upwards[d] with n p;intro b x h k H y w u M K r t i v A a;have⟨m,l⟩:=p b x h k H y w u M K r t i v A a (stats h.big t.2.2.2.1);refine⟨_,qy (stats h.big t.2.2.2.1),bE n 0.57,_,m,II h u t a,l.1,l.2.1,?_,l.2.2⟩;change 98/100*(M:I)<=(1-0.02)*M
 linarith
lemma RestA_holds:KE:=by
 filter_upwards with n;intro b x h k H _ _ hx M K r u i _ A ha s;have⟨a,U,R,X,W,T⟩:=zy h hx u ha
 exact⟨λ _ v y=>RA.compare a h rfl rfl (RA.charge a (cC i.1) rfl W U R X T)
  U X _ v y,IT a _ rfl W U R X T⟩
end
end DT
namespace DT
section
variable {n b M K c t k s:Mm}{x y:I}{r:fB}{H P A:Ac n}{W R S:Y n}
namespace RB
structure D (n M K c:Mm) extends nK n M K c where
 bigN:10^36<=O n
 mn:0.858*n<=(M:I)
 cl:(c:I)<=2*L n
 gc:g n<=c
 cz:(c:I)<=aV n
 gl:O n-O (2*L n)=g n*O 2/2
 nv:aV n^1800<=nu M c
 dh:O n-O M+((M:I)/K-g n)*O 2/2<=0.019
lemma lg:-O 0.857<=0.1552:=by
 let a:=gL (by norm_num:0<(0.857:I)⁻¹)
  (by norm_num:(0.857:I)⁻¹<=1.0097^16)
 rw[lF,hL] at a;push_cast at a;linarith[cX (by norm_num:0<(1.0097:I))]
lemma q6(h:bs n b x)(hx:996/1000<x)(hk:kU n k)(f:(dE b H).Nonempty)
 (a:A∈AT b k (x-1) H M K) (u:nK n M K (b-1)) (V:10^36<=O n):
 D n M K (b-1)∧(46/100<x-1->aV n^2006<=nu M (b-1)):=by
 let c:=b-1;let j:=#A;have m:=u.mp;have p:=m.trans_le u.ml;have kp:=u.kp;have Q:0<(c:I):=by unfold c;linarith[u.big]
 have b2:=(bw h).2.1;have e:(c:I)=b-(1:I):=by unfold c;rw[gX (by omega),kj]
 have cb:(c:I)<=b:=by linarith
 have⟨r,_,_,_,g4,_,gl,_⟩:=winScale h;have⟨o,t,y⟩:=Z.1 a;have⟨v,d0,l⟩:=Z.1 (Z.1 o).1;have R:(n:I)-M=#(fz A):=by
  rw[<-t,cC,dV (bT _),bB,
   gX (by simpa using gA (fz A))];ring
 have w:=R.le.trans l;have z:0.858*n<=(M:I):=by
  have h:iy (x-1)<=0.142:=by unfold iy;split_ifs<;>norm_num
  linarith only[w,J h p.le]
 have P:(c:I)<=2*L n:=by linarith[h.gap.2]
 have B:0<=O 2:=qL;have N:aV n^1000=(n:I):=by rw[cW];norm_num[bE]
 have tp:0<aV n:=by linarith[h.small.2.2.2]
 constructor
 ·refine⟨u,V,z,P,by linarith only[h.gap.1,e],cb.trans h.small.2.1,gl,?_,?_⟩
  ·apply gs _ (show 0<aV n^200 by positivity)
   refine aM ?_ (denseNu h hx w);rw[<-N];ring_nf;exact EL
  have jj:(j:I)+K=k:=by exact_mod_cast y
  have W:0<=(j:I):=Av _;have lo:(b:I)*j<=(n:I)-M∧(n:I)-M<=((b:I)+1)*j:=by
   have⟨G0,vG⟩:=f;have G:=gw.1 v;have ft:dW b G0=H:=(Z.1 vG).2;rw[R,fz,iC (show(A:Set (Y n)).PairwiseDisjoint id from d0),
     fu,cY,cY ((b:I)+1),<-aD,<-aD,<-De,<-De]
   have T (U) (d:U∈A):b<=#U∧#U<=b+1:=by
    rcases bF.1 (G d) with i|i
    ·rw[<-ft] at i;rw[(Z.1 i).2.1];omega
    rw[(Z.1 i).2.1];omega
   exact⟨aE λ U i=>aB.2 (T U i).1,aE λ U i=>by exact_mod_cast (T U i).2⟩
  have gk:g n+1<=0.0001*K:=by
   have q:=fD (by positivity:0<10000*(c:I)) kp;have b:=q.mp (by
    rw[fj (by norm_num) Q.ne'];have t:O 10000<=O c:=gL (by norm_num) (by unfold c;linarith[u.far,u.large]);linarith only[t,u.kl,logc u.big])
   linarith only[b,e,h.gap.1]
  have C: (M:I)-g n*K<=0.0002*K-2.377*j:=by
   have a:=(Eg.1 hk.2.2).2;rw[nB] at a;have i:1/sqrt (L n)<=0.0001:=(bW (by linarith)).2 (by linarith);have t:=(bW (by positivity:0<(k:I)+1)).1
    (show(n:I)/(k+1:I)<=g n+0.0001 by linarith)
   rw[<-jj] at t;linarith only[t,lo.1,J h.gap.1 W,gk,W]
  have F:((M:I)/K-g n)*M<=0.0002*M-2.37*((n:I)-M):=by
   have i:((b:I)+1)*K<=1.001*M:=(dC kp).1 (by
    rw[hJ];unfold c at e;linarith[u.low,u.far,u.large])
   apply eG _ kp;rw[ik,nI,bI _ kp.ne'];linarith only[J C m.le,J lo.2 kp.le,J i W,ak m.le W]
  have la:=cX (show 0<0.857*(n:I)/M by positivity);rw[ko (by positivity) m.ne',fj (by norm_num) p.ne'] at la;have X:=J la m.le;rw[nI,nI,bI _ m.ne'] at X;apply eG _ m;linarith only[X,J lg m.le,J F B,J gG.le (FD.2 u.ml),
    J hI.le m.le,z,m]
 intro hi;have⟨_,_,s,_,v,_,i⟩:=bw h;have S:0<nu n b:=by linarith
 have q:0<nu n c:=Fr ((lQ p S).trans_le i) (by positivity);have a:=gL (lQ p S) i;rw[h.mean,fj p.ne' (by unfold bE;positivity),fj (by positivity) q.ne',
   fj (by norm_num) (by positivity),hL,aV,bE,bE,eX p,eX p] at a
 refine aM ?_ (ratioNu (by norm_num:0<=(0.857:I)) (n:=n) (c:=c) (m:=M) (by linarith));apply(fD (by positivity) (by positivity)).1;rw[hL,aV,bE,eX p,fj (by positivity) q.ne',hL];push_cast at a ⊢;have h1:(c:I)<=2.9*O n:=by linarith only[P,(dN h.big).2.2.2.2,E gG.le (show 0<=L n by linarith[u.far]),V]
 unfold c at *;linarith only[a,h1,E lg Q.le,J hi.le (show 0<=O n by linarith),V,hI]
def Q(M t:Mm):=d t*O 2-t*O M
def V(M c t:Mm):=O (c.choose t:I)+O (c.descFactorial t:I)+Q M t
def T (M c:Mm):=O (c.factorial:I)+Q M c
def F(M c t:Mm):=O c+O M+5000-((c:I)+t-1)*O 2/2
lemma fp(t:Mm):0<(t.factorial:I):=eJ.2 (BB _)
lemma lp:0<=O 2:=qL
variable (a:D n M K c)
include a
lemma pn:0<(n:I):=a.mp.trans_le a.ml
lemma pc:0<(c:I):=by linarith[a.big]
lemma kn:(K:I)<=n:=((Fm a.kp).1 (by linarith[a.low,a.big])).trans a.ml
lemma IU:O K<=O n:=gL a.kp (kn a)
lemma lm:O M<=O n:=gL a.mp a.ml
lemma q3:O n=L n*O 2:=(dN (by linarith[a.bigN]:10^16<=O n)).2.2.2.2
lemma ts:10^15<=sqrt (L n)∧10^15*sqrt (L n)<=L n:=by let h:10^15<=sqrt (L n):=DK (by linarith[a.bigN,a.nl]);exact⟨h,(J h (sqrt_nonneg _)).trans_eq (by rw[<-sq,sq_sqrt (by linarith[a.far])])⟩
lemma lc:O c<=0.0001*O n:=by linarith[a.ls,(ts a).2,q3 a,E gG.le (by linarith[a.far]:0<=L n),a.far]
lemma pt:1000<=aV n:=by unfold aV bE;rw[<-fD (by norm_num) (by have:=pn a;positivity),eX (pn a)];linarith[a.bigN,DR (by norm_num:0<=(1000:I))]
lemma top:T M c<= -1.8*O n:=by
 let z:0<aV n:=by linarith[pt a]
 let v:=gL (jE z 1800) a.nv;let i:0<(M.choose c:I):=Fq ((jE z 1800).trans_le a.nv) (by positivity);let u:=gL i (Bu c M);rw[ko (by have:=a.mp;positivity) (fp c).ne',hL] at u;rw[hL,aV,bE,eX (pn a),nu,fj i.ne' (by positivity),eX (by norm_num)] at v
 push_cast at v;unfold T Q;linarith
lemma low(i:2<=t)(j:t<=c)(l:2*(t:I)<=3*L n):
 V M c t+5000*t<= -1.98*O n∧(2<t->V M c t+5000*t<= -2.1*O n):=by
 let h:=gL (pn a) (by linarith[a.mn,a.mp]:(n:I)<=2*M);rw[fj (by norm_num) a.mp.ne'] at h;exact XT.nearL (M:=M) i j l (by linarith[a.bigN])
  (by linarith[hI,lc a,a.bigN]) (bJ FI)
lemma nc:O n<=c*O 2/2+sqrt (L n):=by
 let e:=gL (by linarith[a.far]:0<2*L n)
  (by linarith[a.large]:2*L n<=2*(c:I))
 rw[fj (by norm_num) (pc a).ne'] at e;linarith[a.gl,a.ls,(ts a).1,hI,J a.gc lp]
lemma hi(j:t<=c)(h:3*L n<=2*(t:I)):
 V M c t<= -1.8*O n∧(t<c->V M c t<= -2.1*O n)∧
 V M c t-5000*t<=T M c-5000*c+((c:I)-t)*F M c t:=by
 let b:=a.bigN;let e:10^16<=O n:=by linarith
 let u:=XT.farL (M:=M) (u:=V M c t) (D:=5000) (v:=0) (z:= -1.8*O n)
  j e (by rw[hO];exact EL) (by rw[hO];exact top a) (by linarith) (by
   linarith[a.ls,(ts a).2,nc a,lm a,hI,J h lp,q3 a,
    (dN e).2.1]) (by norm_num)
 rw[hO] at u;exact u
lemma IV:
 T M c+O n+O c+1<=(M:I)/K*(-1+(qy a.toStats).h+((c:I)-M/K)*O 2/2):=by
 let m:=(M:I)/K;let X:0<=m:=by unfold m;positivity
 let Y:m<=(c:I)-1:=a.high;let l:=lc a;let b:=a.bigN;change _<=m*(-1+min 0.02 (0.825-((c:I)-m)*O 2/2)+_);rw[min_def];split
 ·let e:O c<=O n-g n*O 2/2:=by linarith[a.gl,gL (pc a) a.cl]
  let Z:-1+0.02+((c:I)-m)*O 2/2<=1:=by let i:(c:I)-3<=m:=a.low;linarith[J i lp,hI]
  let v:=E a.dh (Av c);unfold T Q d;rw[cG];unfold m at *;linarith[E e (Av c),nc a,(facLog (P6 (pc a))).2,
   J Z (by linarith:0<=(c:I)-M/K),a.low,a.ls,(ts a).1,(ts a).2,a.large]
 let d:=E gG.le (by linarith[a.far]:0<=L n);unfold m at *;linarith[top a,q3 a,a.cl]
lemma IW(i:t<=#W)(j:#W<=c)(h:3*L n<=2*(t:I))
 (l:(M:I)/K-10*sqrt (L n)<=#W):
 V M c t-5000*t-q1 (qy a.toStats) W<= -O n-O c-1:=by
 let m:=(M:I)/K;let r:=(hi a (i.trans j) h).2.2;let y:F M c #W+m*O 2/2<=20*sqrt (L n):=by unfold F m;linarith[J l lp,E hI.le (sqrt_nonneg (L n)),nc a,lm a,a.ls,hI,(ts a).1]
 let k:(t:I)<=#W:=aB.2 i;let w:O c+O M+5000-((#W:I)+t-1)*O 2/2<=0:=by linarith[J h lp,J k lp,q3 a,lc a,lm a,a.bigN,hI]
 let Z:(#W:I)<=c:=aB.2 j;let u:20*sqrt (L n)<=m/10^11:=by unfold m;linarith[a.low,a.large,(ts a).1,(ts a).2]
 unfold F at r y;unfold q1 FP;dsimp only;change _-(_-5000*m+m/10^11*_)<=_;unfold m at *;linarith[IV a,E (y.trans u) (FD.2 Z),
   E w (FD.2 k),a.high]
omit a
def U(c:Mm):Y n->I:=HO c (O 2+bE n (-45/100)) 0
include a
lemma oz:1<=aV n:=by linarith[pt a]
lemma pz:0<aV n:=by linarith[pt a]
lemma IX(j:#W<=c):
 U c W<=N ((if #W=2 then 0 else d #W*O 2)+1/aV n^300):=by
 let p:=pz a;let e:bE n (-45/100)=1/aV n^450:=by rw[cW,eZ];unfold bE;push_cast;rw[<-kz (pn a).le];norm_num
 let Z:d #W<=aV n^2:=(aB.2 (fd ..)).trans
  (by rw[Bm];exact kI (Av _) ((aB.2 j).trans a.cz) _)
 let l:2*(d #W*(1/aV n^450))<=1/aV n^300:=by field_simp;linarith[fT (oz a) (by decide:2<=149),J (pt a) (by positivity:0<=aV n^149),fW (n:=149) (oz a)]
 simp only[U,HO,Gk,ei,hO,e,eV];split
 ·rename_i h
  rw[show d #W*O 2=O 2 by rw[h,d];norm_num,lB,DA (by norm_num),ir];refine aM ?_ (Dy.2 l)
  conv_rhs=>rw[lE,lB]
  nlinarith[bH (N (d #W*(1/aV n^450))-1)]
 exact(eD _ FI).trans (Dy.2 (by linarith[show 0<1/aV n^300 by positivity]))
lemma many(Z:Ag n M K c r)(X:P∈dF S K c r){p:Y n->I}
 (h:∀W∈Ga P R,V M c #W+1+2*O K-p W<=y):
 (∑W∈Ga P R,Ht M c r (U c) p W)<=c*N y:=by refine XT.manyB a.kp Z X ?_;intro W w;have⟨_,i,j,_⟩:=XT.info Z X _ w;refine(IX a (i.trans j)).trans (Dy.2 ?_);have l:1/aV n^300<=1:=(Ex (jE (pz a) _)).2 (fW (oz a));have u:=h W w;unfold V Q at u;unfold XT.liftX XT.csLog;split<;>linarith only[l,u,ak (show 0<=d #W from Av _) lp]
lemma q9(Y:Ag n M K c r)(X:P∈dF S K c r)
 (V:#R=M)(T:0<=y):
 let B:=qy a.toStats;let Z:=bE n 0.57
 Z-y+1+O #R-B.η*⌊aV n^600⌋₊+
  (∑W∈Ga P R,Ht #R c r (U c) (qo B) W)<= -7∧
 Z-y+1+O #R-qR B+
  (∑W∈Ga P R,Ht #R c r (U c) (Hy B P) W)<= -7:=by
 intro B Z;let k:=IU a;let m:O M<=aV n:=(lm a).trans (a.nl.trans (a.large.trans a.cz));let b:=a.bigN;let z:=pz a;let o:=oz a;let g:Z=aV n^570:=by rw[cW];unfold Z;norm_num
 let u:10^6*aV n^570<=aV n^600:=by
  let l:10^6<=aV n^2:=by nlinarith[RB.pt a]
  exact(J l (by positivity:0<=aV n^570)).trans (by rw[<-cr];exact fT o (by decide))
 let t:=fW (n:=570) o;let v:=qa o 1 570;rw[V,g];constructor
 ·let h:=many (R:=R) (p:=qo B) a Y X (y:=0.3*O n) (by
   intro W w;have⟨i,j,s,_⟩:=XT.info Y X _ w;unfold qo large;change _-(-5000*_-2*0.0001*_)<=_;split
   ·rename_i e
    linarith[(hi a (j.trans s) e).1,(aB.2 (j.trans s)).trans a.small,
     (dN (by linarith:10^16<=O n)).2.1]
   ·rename_i e
    linarith[(low a i (j.trans s) (iV e)).1])
  let q:N (0.3*O n)=aV n^300:=by rw[cW,bE,mU (pn a)];congr 1;push_cast;ring
  rw[q] at h;change _-0.0001*(⌊aV n^600⌋₊:I)+_<=_;linarith[J a.cz (by positivity:0<=aV n^300),
   qa o 301 570,BF (aV n^600)]
 let h:=many (R:=R) (p:=Hy B P) a Y X (y:=O K-O c) (by
   intro W w;have⟨i,j,s,l⟩:=XT.info Y X _ w;unfold Hy large;change _-(-5000*_+5000*_+_)<=_;split
   ·rename_i e
    linarith[IW a j s e l]
   ·rename_i e
    linarith[(low a i (j.trans s) (iV e)).1,lc a])
 rw[DG,DA a.kp,DA (pc a),gZ _ (pc a).ne'] at h;let i:10^14*(K:I)<=M:=(dC a.kp).1 (by linarith[a.low,a.large,a.far]);let j:10^12*aV n^570<=aV n^1000:=by let l:10^12<=aV n^4:=aM (by norm_num:(10:I)^12<=1000^4) (kI (by norm_num) (pt a) _);exact(J l (by positivity:0<=aV n^570)).trans (by rw[<-cr];exact fT o (by decide))
 rw[zx] at j;change _-0.0001*0.0001*0.02*(M:I)+_<=_;linarith[a.mn]
lemma ve(j:t<=c)(i:2<t)(e:t<c):
 aV n^2090*(c.choose t:I)^2<=nu M t:=by
 let b:=a.bigN;let h:V M c t<= -2.1*O n:=by
  rcases jC (3*L n) (2*(t:I)) with l|l
  ·exact(hi a j l).2.1 e
  linarith[(low a i.le j l).2 i,Av (α:=I) t]
 let p:=pz a;let o:=oz a;let l:(t:I)<=aV n:=(aB.2 j).trans a.cz;let z:(t:I)^2+t<=M:=by
  linarith[kI (Av _) l 2,a.mn,zx n,qa o 3 1000,pt a,
   J (pt a) (bH (aV n)),qa o 1 2]
 let Y:t<=M:=aB.1 (show(t:I)<=M by linarith[bH (t:I)]);let v:=((M+1-t:Mm):I);let Z:0<v:=eJ.2 (by omega);let g:=cX (kL a.mp Z);rw[ko a.mp.ne' Z.ne'] at g;let w:t*(O M-O v)<=1:=by refine(E g (Av _)).trans ?_;apply eG _ Z;rw[aT,nI,bI _ Z.ne'];unfold v;rw[gX (by omega),nB];linarith[Av (α:=I) t]
 let y:=gL (kL (jE Z t) (fp t)) (Nat.pow_le_choose t M);rw[ko (by positivity) (fp t).ne',hL] at y;let X:=(XT.po j).1;unfold V Q at h;rw[Bx,ku,fj (fp t).ne' X.ne'] at h;let mp:=(XT.po Y).1;unfold nu;apply(fD (by positivity) (by positivity)).1
 rw[fj (by positivity) (by positivity),hL,hL,aV,bE,eX (pn a),
  fj mp.ne' (by positivity),eX (by norm_num)]
 push_cast;linarith
omit a
set_option maxRecDepth 4096 in
lemma IY{z J0 h:I}(o:1000<=z)(j:0<=J0)(v:0<=h)(u:h<=z^1000*J0)
 (d:Prop) [Decidable d]:
 let b:=N (3/z^300)*((if d then 1 else N 4)*h+N 4*z^520*J0)
 b<=z^1010*J0∧(d->b<=h+z^740*J0):=by
 intro b;let p:0<z:=by linarith
 let l:1<=z:=by linarith
 let g:N 4<=z:=by rw[<-DJ p];let a:=gL (by norm_num:0<(2:I)^8) (by linarith:(2:I)^8<=z);rw[hL] at a;push_cast at a;linarith[gG]
 let r:3/z^300<=1/2:=(bW (by positivity)).2
  (by linarith[qa l 1 300])
 let k:=Dx (by positivity:0<=3/z^300) (by linarith:3/z^300<1);let t:N (3/z^300)<=2:=k.trans ((bW (by linarith)).2 (by linarith));let e:=J (J g (qb z 520)) j;let q:=E u p.le;unfold b;constructor
 ·refine(J t (by split<;>positivity)).trans ?_
  split<;>linarith[J g v,J (qa l 521 1001) j,
   J (qa l 1000 1001) j,J o (ak (iL p.le 1001) j),
   J (qa l 1002 1010) j]
 intro i;rw[aZ i,Fp,eV];let w:N (3/z^300)<=1+2*(3/z^300):=k.trans ((bW (by linarith)).2 (by nlinarith[E r (by positivity:0<=3/z^300)]));let y:2*(3/z^300)*h<=6*z^700*J0:=by field_simp;linarith
 linarith[ak (iL p.le 700) j,J w v,J t (by positivity:0<=N 4*z^520*J0),
  J (qa l 521 700) j,J o (ak (iL p.le 700) j),
  J (qa l 701 740) j]
def IZ(c:Mm)(W:Y n):=1/(aV n^1003*c.choose #W)
def Ja(H:Ac n)(c:Mm)(W:Y n):=(#W=2∨#W=c)∧¬q2 W (G H)
def Jb(c:Mm)(β q:I)(W:Y n):=(if #W=2 then β else 0)+(if #W=c then q else 0)
include a
set_option maxRecDepth 4096 in
lemma qw(R:Ag n M K c r)(i:2<=#W)(j:#W<=c)
 (u:46/100<y->aV n^2006<=nu M c):
 let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0
 U c W*qx c r (G H) M (aV n) W<=
 Jb c β q W+IZ c W+(if Ja H c W then 1/aV n^700 else 0):=by
 intro β q;let z:=aV n;let Z:I:=c.choose #W;let f:=Ha r c #W/(#W).factorial;let Y:=if #W=2 then d M else nu M #W;let B:=(if q2 W (G H) then 1 else N 4)*f+N 4*z^520*Z;have p:0<z:=pz a;have o:1<=z:=oz a;have l:1000<=z:=pt a;have T:0<Z:=(XT.po j).1;have g:f<=z^1000*Z:=(XT.lowerCap R).trans (J ((kn a).trans_eq (zx n).symm) T.le);have h:0<=f:=EA Hb (Av _);have C:0<=B:=by unfold B;split<;>positivity
 have⟨lo,hi⟩:=IY l T.le h g (q2 W (G H));change N (3/z^300)*B<=_ at lo;have b:U c W*qx c r (G H) M z W<=N (3/z^300)*B/Y:=by
  change U c W*(N (2/z^300)/(M.choose #W:I)*B)<=_;refine(J (IX a j) (by change 0<=N (2/z^300)/(M.choose #W:I)*B;positivity)).trans_eq ?_;rw[<-aT,<-hJ,<-lB];change N ((_+1/z^300)+2/z^300)/_*B=_;rw[Ei,show 1/z^300+2/z^300=3/z^300 by ring,lB];unfold Y;split
  ·rw[nL,d,show #W=2 by assumption];ring
  rw[nu,mU (by norm_num),mH,nh];simp only[es,mul_inv,inv_inv];ring
 have F:1<=c:=by omega
 have P:0<=Jb c β q W:=by have D:0<=dD c r:=(fR R F).2.2.1;unfold Jb β q d nu;split_ifs<;>positivity
 refine b.trans ?_;change _<=_+1/(z^1003*Z)+(if Ja H c W then 1/z^700 else 0);by_cases ext:#W=2∨#W=c
 ·have nv:z^1800<=Y:=by
   unfold Y;split
   ·have m:(n:I)^2<=4*d M:=by rw[d,cG];nlinarith only[a.mn,a.ml,kI (by positivity) a.mn 2,(dN (by linarith[a.bigN]:10^16<=O n)).2.2.2.1,a.bigN,Av (α:=I) n]
    rw[<-zx] at m;change z^1800<=_;unfold z at *;linarith only[m,qa o 1800 1999,J l (show 0<=aV n^1999 by positivity),fW (n:=1999) o]
   rw[show #W=c by tauto];exact a.nv
  have V:0<Y:=(jE p _).trans_le nv;have e:Z<=z^2:=by
   unfold Z;rcases ext with e|e
   ·rw[e];exact(aB.2 (fd ..)).trans
      (by rw[Bm];exact kI (Av _) a.cz _)
   rw[e,Bw,kj];exact fW o
  by_cases d0:q2 W (G H)
  ·rw[bA (show ¬Ja H c W from λ l=>l.2 d0),hO]
   refine(Ev (hi d0) V.le).trans ?_;have Q:z^740*Z/Y<=1/(z^1003*Z):=by rw[iJ V (by positivity)];linarith only[nv,E (kI T.le e 2) (qb z 1743),qa o 1747 1800]
   rw[mG];by_cases e2:#W=2
   ·refine Ek ?_ Q
    simp only[f,Y,Jb,e2,Il,BC,EE,Bj,β];rw[show 2*dD c r/2=dD c r by ring];exact bJ (by unfold q nu;split_ifs<;>positivity)
   have S:#W=c:=ext.resolve_left e2;by_cases w:y<=46/100
   ·refine Ek ?_ Q
    simp only[Jb,Y,f,bA e2,bA (show c≠2 by omega),S,EE,Im r F,
     EW _ (fp c).ne',ir,q,aZ w];try exact EL
   have X:z^2006<=Y:=by unfold Y;rw[bA e2,S];exact u (jI w)
   have L:Z=1:=by unfold Z;rw[S,Bw,kj]
   refine aM ?_ (ej P);rw[<-mG,iJ V (by positivity),L];rw[L] at g;linarith only[X,J g (qb z 1003),qa o 1743 2003,
    J l (qb z 2003),qa o 2004 2006,fW (n:=2003) o]
  rw[aZ (show Ja H c W from ⟨ext,d0⟩)];refine aM ?_ (ej (by positivity));rw[iJ V (by positivity)];linarith only[nv,J lo (qb z 700),E e (qb z 1710),
   qa o 1712 1800]
 have X:z^2090*Z^2<=Y:=by unfold Y;rw[bA (by tauto)];exact ve a j (by omega) (by omega)
 rw[bA (show ¬Ja H c W from λ l=>ext l.1),hO];refine aM ?_ (ej P);rw[iJ (lt_of_lt_of_le (by positivity) X) (by positivity)];linarith only[X,J lo (show 0<=z^1003*Z by positivity),J (qa o 2013 2090) (bH Z)]
omit a
lemma Jc(Y:P∈dF S K c r)(β q:I)(U:0<=β)(X:0<=q):
 (∑W∈Ga P R,Jb c β q W)<=HM c β q R P∧
 (#{W∈Ga P R|Ja H c W}:I)<=3*dS H P:=by
 let Y:=qc Y;let k(W) (w:W∈Ga P R):
   aI W⊆G P∧(#W=2->W∈G P∩aI R)∧(#W=c->W∈P):=by
  have⟨_,_,y,V,v,l⟩:=Z.1 w;refine⟨λ B h=>bN.2 ⟨V,v,ah.2 ⟨(ah.1 h).1.trans l,(ah.1 h).2⟩⟩,
   λ i=>aR.2 ⟨bN.2 ⟨V,v,ah.2 ⟨l,i⟩⟩,ah.2 ⟨y,i⟩⟩,λ i=>?_⟩
  rwa[aL l ((Y.1.2.2.2.2 _ v).2.trans_eq i.symm)]
 constructor
 ·simp only[Jb,aH,<-bv,De,aD,HM,ey,num]
  rw[cY _ β,cY _ q];refine Ek (E (aB.2 (aC ?_)) U) (E (aB.2 (aC ?_)) X)
  ·exact λ W w=>(k W (Z.1 w).1).2.1 (Z.1 w).2
  intro W w;have⟨v,i⟩:=Z.1 w;simp only[Z];exact⟨(k W v).2.2 i,i,(Z.1 v).2.2.1⟩
 let A:=G P∩G H;let l:{W∈Ga P R|Ja H c W}⊆A∪zC P (fz A):=by
  intro W w;have⟨v,t,h⟩:=Z.1 w;have⟨B,e,y⟩:=cD.1 h;let z:B∈A:=aR.2 ⟨(k W v).1 e,y⟩;have⟨b,j⟩:=cZ.1 (by rw[(ah.1 e).2];decide:0<#B);rcases t with t|t
  ·rw[<-aL (ah.1 e).1 (by rw[t,(ah.1 e).2])];exact dG _ z
  exact cF _ (Z.2 ⟨(k W v).2.2 t,cD.2
    ⟨b,(ah.1 e).1 j,bN.2 ⟨B,z,j⟩⟩⟩)
 refine(aB.2 ((aC l).trans (dK ..))).trans ?_;rw[dI,dS,cU (G H)];change(#A:I)+_<=3*#A;let i:=(td (fz A) Y.1.2.1).trans (ub A (λ _ h=>(tw (aR.1 h).1).le));linarith
include a
lemma total(Z:Ag n M K c r)(Y:P∈dF S K c r):
 (∑W∈Ga P R,IZ c W)<=0.0005:=by
 let p:=pz a;refine(Ip Y (λ j=>1/(aV n^1003*c.choose j))
  (by intros;positivity) (λ W _=>EL)).trans ?_
 refine(Dl _ _ (1/aV n^3) ?_).trans ?_;swap
 ·rw[aD]
  let l:(#(Icc 2 c):I)<=aV n:=(aB.2 (by rw[lq];omega)).trans a.cz;rw[Fd,bW (by positivity)];linarith[pt a,J (kI (by norm_num) (pt a) 2) p.le,
   fW (n:=2) (oz a),J (pt a) p.le]
 intro t h;let j:=(XT.po (fo.1 h).2).1;refine(J (XT.lowerCap Z) (by positivity)).trans ?_;rw[Fd,iJ (by positivity) (by positivity),Fp,ik];apply J _ j.le;exact(J ((kn a).trans_eq (zx n).symm) (by positivity)).trans_eq (by ring)
end RB
open RB in
lemma RestB_holds:KF:=by
 let t:Tendsto (λ n:Mm=>O n) atTop atTop:=Ed.comp tendsto_natCast_atTop_atTop;filter_upwards[t.eventually (eventually_ge_atTop (10^36))] with n h0;intro b x h k H hk f hx M K r d0 i hi A ha s;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at hi
 have⟨_,pp,v⟩:=(Z.1 hi).2;have⟨a,u⟩:=q6 h hx hk f ha s h0;let Y:=d0.2.2.2.2.2.1;let c:=b-1;let R:=cC A;let β:=dD c r/d M;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0;let V:0<=β:=EA (fR Y (P6 (pc a))).2.2.1 (Av _);let X:0<=q:=by unfold q nu;split<;>positivity
 let z:=pz a;have⟨w,e⟩:=Jc (H:=H) (R:=R) pp β q V X;let y:0<=HM c β q R i.2:=by unfold HM ey num;positivity
 refine⟨?_,q9 a Y pp (Z.1 ha).2.1 y⟩;let p(W) (j:W∈Ga i.2 R):=
  qw (H:=H) a Y (XT.info Y pp _ j).1 ((XT.info Y pp _ j).2.1.trans (XT.info Y pp _ j).2.2.1) u
 refine(aE p).trans ?_;rw[aH,aH,<-bv,De,aD];refine(Ek (Ek w (RB.total a Y pp)) (J e (by positivity))).trans ?_;let U:dS H i.2<=aV n^550:=v.2.1.trans_eq (by rw[cW];norm_num);let l:3*dS H i.2*(1/aV n^700)<=0.0005:=by
  rw[Fd,bW (by positivity)];let b:10^6<=aV n^2:=by nlinarith[RB.pt a]
  linarith[J b (by positivity:0<=aV n^550),fT (RB.oz a) (by decide:552<=700),
   fW (n:=550) (RB.oz a)]
 rw[Ei];exact Ek EL (by linarith)
end
end DT
lemma DT.Rest_holds:DT.Rest:=by filter_upwards[DT.RestA_holds,DT.RestB_holds] with n e f;intro b x h k H y w u M K r t i v A a s;have⟨p,q⟩:=e b x h k H y w u M K r t i v A a s;exact⟨p,q,f b x h k H y w u M K r t i v A a s⟩
lemma Checks_holds:zK:=by filter_upwards[ChecksThin_holds,DT.reduce DT.Rest_holds] with n p q;intro b x h k H y w;exact⟨p b x h k H y w,q b x h k H y w⟩
end
end OMA.S_erdos_1156.XX
open OMA.S_erdos_1156.XX in
lemma OMA.S_erdos_1156.Overlaps_holds : OMA.S_erdos_1156.Overlaps :=
 yA (yB Checks_holds) XR.CloseRows_holds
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
lemma moment_iff : H2 ↔ Retention ∧ Overlaps := by
  constructor
  · intro h
    constructor
    · filter_upwards [h] with n hn
      intro b x a k H T t
      exact (hn b x k H (recordData T) ((trial_mem T).mpr ⟨a,t⟩)).2.2.2.1
    filter_upwards [h] with n hn
    intro b x a k H T t
    exact (hn b x k H (recordData T) ((trial_mem T).mpr ⟨a,t⟩)).2.2.2.2.2.2.2
  rintro ⟨saved,overlap⟩
  filter_upwards [saved, overlap] with n sz ov
  rintro b x k H ⟨C,w,r,m,N,c,u,v⟩ ht
  let T : Trial n := ⟨C,w,r,m,N,c,u,v⟩
  obtain ⟨h,hT⟩ := (trial_mem T).mp ht
  obtain ⟨valid,tilt⟩ := routeOK hT
  obtain ⟨pos,small⟩ := routeMass h hT
  obtain ⟨i,j⟩ := ov b x h k H T hT
  exact ⟨hT.2.2.1,pos,small,sz b x h k H T hT,valid,
    fun l hl G => ((tilt l hl).2 G).1,
    fun _ hi _ hj => pairBound b H T tilt hi hj,i,j⟩

lemma moment_step : H2 :=
  moment_iff.mpr ⟨retain Admissibility_holds, Overlaps_holds⟩

end OMA.S_erdos_1156

theorem OMA.solution : OMA.R_erdos_1156_R4.H2 := OMA.S_erdos_1156.moment_step
