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
def Split:Prop:=∀ᶠ n:ℕ in atTop,∃ b x,RangeOK n b x
lemma disintegrate {α β:Type} [Fintype β] [DecidableEq β] (s:Finset α) (Y:α->β) (P:α->Prop)
   {d:ℝ} (hd:0<=d)
   (h:∀ b,let t:=s.filter λ x=>Y x=b;t.Nonempty->mass t P<=d):mass s P<=d:=by
 by_cases he:s.Nonempty
 · have c:(0:ℝ) < s.card:=by exact_mod_cast cZ.mpr he
   apply(bW c).mpr
   have step (b:β):let t:=s.filter λ x=>Y x=b;num t P<=d*t.card:=by
     let t:=s.filter λ x=>Y x=b
     by_cases hb:t.Nonempty
     · exact(bW (by exact_mod_cast cZ.mpr hb:(0:ℝ)<t.card)).mp (h b hb)
     change num t P<=d*t.card
     simp[gT.mp hb,num]
   have z:=aE (s:=Finset.univ) (λ b _=>step b)
   simp only[L7,<-Finset.mul_sum] at z
   rw[Finset.sum_fiberwise s Y,<-fu,Finset.sum_card_fiberwise_eq_card_filter s Finset.univ Y,
     <-L7] at z
   simpa using z
 simp[gT.mp he,mass,num,hd]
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
set_option maxHeartbeats 800000 in
lemma rangeAt (hn:10^16<=log n):∃ b x,RangeOK n b x:=by
 obtain⟨hl,hu,hll,hs,e⟩:=largeScale hn
 have p:0 < L n:=by linarith
 have l:=gG
 have u:=hI
 have q:0 < log 2:=by linarith
 have z:=lA (by linarith:1<=L n)
 have g₂:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ q.ne',aT,<-e]
 have gl:19999/10000*L n<=g n:=by
   apply cancelR _ q
   linarith only[g₂,e,hll,hl,u,mulL l.le p.le]
 have gu:g n<=2*L n:=by
   apply cancelR _ q
   linarith only[g₂,e,z,q]
 let b:=⌊g n+3378/1000⌋₊
 have j:(b:ℝ)<=g n+3378/1000:=Nat.floor_le (by linarith)
 have k:g n+3378/1000 < (b:ℝ)+1:=Nat.lt_floor_add_one _
 have bl:19999/10000*L n<=b:=by linarith
 have bu:(b:ℝ)<=20001/10000*L n:=by linarith
 have bp:(0:ℝ) < b:=by linarith
 have bn:20000*(b:ℝ)<=n:=by linarith
 have a:=stepLog bp (mul_pos p (by norm_num:(0:ℝ)<2)) (by linarith)
 have d':=stepLog (mul_pos p (by norm_num:(0:ℝ)<2)) bp (by linarith)
 rw[fj p.ne' (by norm_num)] at a d'
 obtain⟨lo,hi⟩:=nuLog (eJ.mp bp) bn (by linarith)
 let t:=log n-log b+1-((b:ℝ)-1)*log 2/2
 have tl:1754/10000<=t-2/10000:=by
   dsimp[t]
   linarith only[a,g₂,u,mulR j q.le]
 have tu:t<=5226/10000:=by
   dsimp[t]
   linarith only[d',g₂,l,mulR k.le q.le]
 dsimp[t] at tl tu
 have lb:504/1000*log n<=log (nu n b):=by
   linarith only[lo,bl,hl,e,mulL tl bp.le,mulL u.le p.le]
 have ub:log (nu n b)<=151/100*log n:=by
   linarith only[hi,bu,hl,e,mulL tu bp.le,mulL l.le p.le]
 have pn:1 < (n:ℝ):=by linarith only[hn,hs]
 have pv:0 < nu n b:=by
   have bn':b<=n:=by exact_mod_cast (show(b:ℝ)<=n by linarith)
   exact mul_pos (eJ.mpr (fF bn')) (by positivity)
 have big:3*L n<=tiny n:=by
   apply(fD (by positivity) (jX (by linarith:(0:ℝ)<n) _)).mp
   rw[fj (by norm_num) p.ne',eX (by linarith)]
   linarith only[hll,hu,hn,log_le_self (by norm_num:(0:ℝ)<=3)]
 refine⟨b,logb n (nu n b),
   (rpow_logb (by linarith) pn.ne' pv).symm,?_,?_,
   ⟨by linarith only[k],by linarith only[j]⟩,hn,⟨bl,bu⟩,
   by refine⟨?_,?_,?_,?_⟩ <;> linarith only[big,hl,bu,e,mulL u.le p.le]⟩
 · exact(dC (log_pos pn)).mpr lb
 exact(bW (log_pos pn)).mpr ub
lemma splitRange:Split:=by
 have h:Tendsto (λ n:ℕ=>log n) atTop atTop:=
   tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 exact(h.eventually (eventually_ge_atTop (10^16))).mono λ _ hn=>rangeAt hn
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
lemma prMono {A B:T9 n->Prop}(h:∀ G,A G->B G) :
     pr n A<=pr n B:=by
   unfold pr
   apply div_le_div_of_nonneg_right _ (by positivity)
   apply P3
   apply aC
   intro G hG
   exact O7 ⟨hR _,h G (O6 hG).2⟩
lemma unionPr (A B:T9 n->Prop) :
   pr n (λ G=>A G∨B G)<=pr n A+pr n B:=by
 unfold pr
 rw[<-add_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[<-dI,aB]
 refine aM (aC ?_) (card_union_le _ _)
 intro G hG
 simp only[ac,hR,jF,bF] at hG ⊢
 exact hG
def Hot (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=∃ T,route n b x k H T
def width (n:ℕ):=powN n (1/100)/3
def score (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 if x<=996/1000 then sparseD b k H else Real.log (ZZ b k H (frac (x-1)))
def threshold (n:ℕ) (x:ℝ):=if x<=996/1000 then thinT n else bigT n
def Short (n k l:ℕ):=Win n l∧k < l∧(l:ℝ)<=(k:ℝ)+1+powN n (1/100)
def Reg (p:ℕ->ℕ->ℝ->Prop):Prop:=
 ∀ᶠ n:ℕ in atTop,∀ b x,RangeOK n b x->p n b x
def Noise (n b:ℕ) (x:ℝ) (m:ℕ) (G:Graph n):=
 ¬ Win n (min (chi G) m)∨score b x (min (chi G) m) (family b G) < -threshold n x
def Gap (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 score b x k H < threshold n x ∧
   ∃ l,Short n k l∧-threshold n x<=score b x l H
def Clipped:=Reg fun n b x=>∃ m,pr n (Noise n b x m)<=1/20
def Jump:=Reg fun n b x=>∀ k,Base n k->pr n (fun G=>Gap b x k (family b G))<=1/40
def Supply:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>threshold n x<=score b x k (family b G)∧¬Hot b x k (family b G))<=1/40
def Locate:=Reg fun n b x=>∀ a:ℝ,
   probNear n a (width n)<=1/10 ∨
   ∃ k,probNear n a (width n)<=1/10 +
     pr n (fun G=>Hot b x k (family b G)∧k < chi G)
lemma locate:Clipped->Jump->Supply->Locate:=by
 intro ll jj ss
 filter_upwards[ll,jj,ss] with n l j s
 intro b x h a
 obtain⟨r,low⟩:=l b x h
 have near (G:T9 n) (u:|(chi G:Ml)-a| < width n) :
     |((min (chi G) r:Mm):Ml)-min a r| < width n:=by
   rw[Nat.cast_min]
   have v:0 < width n:=(abs_nonneg _).trans_lt u
   obtain⟨i,t⟩:=abs_lt.mp u
   rw[abs_lt]
   simp only[min_def]
   split_ifs <;> constructor <;> linarith
 have L3 (n:Mm) (a:Ml) :
     probNear n a (width n)=pr n (λ G=>|(chi G:Ml)-a| < width n):=by
   unfold probNear pr
   congr 2
 have L4 {a:Ml} (h:∃ l:Mm,Win n l∧|(l:Ml)-a| < width n) :
     ∃ k:Mm,Base n k∧∀ l:Mm,Win n l->|(l:Ml)-a| < width n->Short n k l:=by
   obtain⟨hw,ha⟩:=Nat.find_spec h
   have ht:=hw.1
   have he:Nat.find h-1+1=Nat.find h:=by omega
   refine⟨Nat.find h-1,by unfold Base;rwa[he],?_⟩
   intro l hl hl'
   have hm:=Nat.find_min' h (show Win n l∧|(l:Ml)-a| < width n from ⟨hl,hl'⟩)
   refine⟨hl,by omega,?_⟩
   have hc:((Nat.find h-1:Mm):Ml)+1=(Nat.find h:Ml):=by exact_mod_cast he
   unfold width at ha hl'
   have hp:0<=U6 n (1/100):=by unfold U6;positivity
   linarith! only[hc,hp,(abs_lt.mp ha).1,(abs_lt.mp hl').2]
 rw[L3]
 by_cases hi:∃ m:Mm,Win n m∧|(m:Ml)-min a r| < width n
 · obtain⟨k,hk,cv⟩:=L4 hi
   refine Or.inr ⟨k,?_⟩
   let A:=λ G:T9 n=>Gap b x k (U3 b G)
   let B:=λ G:T9 n=>threshold n x<=score b x k (U3 b G)∧¬Hot b x k (U3 b G)
   let C:=λ G:T9 n=>Hot b x k (U3 b G)∧k < chi G
   have sub:∀ G:T9 n,|(chi G:Ml)-a| < width n->Noise n b x r G∨A G∨B G∨C G:=by
     intro G hg
     by_cases m:Noise n b x r G
     · exact Or.inl m
     unfold Noise at m
     push Not at m
     have p:=cv _ m.1 (near G hg)
     by_cases u:score b x k (U3 b G) < threshold n x
     · exact Or.inr (.inl ⟨u,_,p,m.2⟩)
     by_cases t:Hot b x k (U3 b G)
     · exact Or.inr (.inr (.inr ⟨t,p.2.1.trans_le (gC _ _)⟩))
     exact Or.inr (.inr (.inl ⟨le_of_not_gt u,t⟩))
   have ha:pr n A<=1/40:=j b x h k hk
   have hb:pr n B<=1/40:=s b x h k hk
   refine(prMono sub).trans ((unionPr _ _).trans ?_)
   change _<=1/10+pr n C
   linarith only[low,ha,hb,unionPr A (λ G=>B G∨C G),unionPr B C]
 left
 refine aM (prMono ?_) (low.trans (by norm_num))
 exact λ G hG=>Or.inl λ hw=>hi ⟨_,hw,near G hG⟩
lemma pickBatch {α β:Type}[DecidableEq β](s:Mn α)(t:Mn β)(f:α->β)
   (w:β->Ml) (u:Ml) (map:∀ a∈s,f a∈t)
   (hp:0 < ∑ a∈s,w (f a)) (hb:u<=∑ a∈s,w (f a)) :
   ∃ b∈t,let d:=s.filter λ a=>f a=b;d.Nonempty∧u<=t.card*((d.card:Ml)*w b):=by
 let d:=λ b=>s.filter λ a=>f a=b
 let g:=λ b=>((d b).card:Ml)*w b
 have h:∑ a∈s,w (f a)=∑ b∈t,g b:=by
   rw[<-hH map]
   apply aX rfl
   intro b _
   calc
     _=∑ _a∈d b,w b:=aX rfl λ a ha=>congrArg w (O6 ha).2
     _=_:=by rw[sum_const,aD]
 rw[h] at hp hb
 have ht:t.Nonempty:=by
   by_contra h'
   simp[T7 h'] at hp
 obtain⟨b,m,l⟩:=exists_max_image t g ht
 have z:=aE l
 rw[sum_const,aD] at z
 refine⟨b,m,?_,hb.trans z⟩
 have r:=hp.trans_le z
 change (d b).Nonempty
 by_contra h'
 simp[g,T7 h'] at r
lemma largeClass {b k:Mm}{y:Ml}{H:U2 n}(hn:4<=n)(hk:Base n k)
   (h:HalfGood b k y H)
   (hm:∀ P∈chosen b k y H,Params n (V0 P).card (k-P.card) (b-1))
   (hz:bigT n<=Real.log (ZZ b k H (frac y))) :
   ∃ M K,(retained b k y H M K).Nonempty∧Params n M K (b-1) ∧
     bigT n-4*Real.log n<=Real.log (retained b k y H M K).card+S M K (b-1):=by
 let f:=λ P:U2 n=>((V0 P).card,k-P.card)
 let t:=range (n+1)×ˢrange (n+1)
 let w:=λ u:Mm×Mm=>Real.exp (S u.1 u.2 (b-1))
 let Z:=ZZ b k H (frac y)
 have nn:(4:Ml)<=n:=by exact_mod_cast hn
 have np:(0:Ml) < n:=by linarith
 have zp:0 < Z:=by
   have z:0<=Z:=sum_nonneg λ _ _=>(iB _).le
   apply z.lt_of_ne
   intro e
   change bigT n<=Real.log Z at hz
   rw[<-e,Real.log_zero] at hz
   exact(jX np (21/100)).not_ge hz
 have map:∀ P∈chosen b k y H,f P∈t:=by
   intro P _
   have m:(V0 P).card<=n:=by simpa using gA (V0 P)
   have l:=hk.2.1
   exact S8 ⟨S4 (Nat.lt_succ_of_le m),S4 (by dsimp[f];omega)⟩
 obtain⟨⟨M,K⟩,_,hd,hw⟩:=pickBatch _ _ _ w (Z/2) map
   ((kL zp (by norm_num:(0:Ml)<2)).trans_le h) h
 have eq:(chosen b k y H).filter (λ P=>f P=(M,K))=retained b k y H M K:=by
   ext P
   simp only[retained,ac,f,Prod.mk.injEq]
   apply and_congr_right
   intro hp
   have:=(hm P hp).2.2.1
   omega
 rw[eq] at hd hw
 obtain⟨P,hp⟩:=hd
 obtain⟨a,c,d'⟩:=O6 hp
 have pm:=hm P a
 rw[c,show k-P.card=K by omega] at pm
 have de:(retained b k y H M K).Nonempty:=⟨P,hp⟩
 refine⟨M,K,de,pm,?_⟩
 let D:=(retained b k y H M K).card
 have dp:(0:Ml) < D:=P7 (P9 de)
 have e:2*(t.card:Ml)<=(n:Ml)^4:=by
   simp only[t,iT,card_range,ku,dI,kj]
   nlinarith[bH ((n:Ml)^2-3)]
 have ub:Z<=(n:Ml)^4*((D:Ml)*Real.exp (S M K (b-1))):=by
   refine aM ?_ (mulR e (by positivity))
   rw[aT]
   exact(div_le_iff₀' (by norm_num:(0:Ml)<2)).mp hw
 have v:=gL zp ub
 rw[fj (by positivity) (by positivity),hL,fj dp.ne'
   (iB _).ne',nj] at v
 norm_num at v
 change bigT n<=Real.log Z at hz
 change _<=Real.log D+_
 linarith
def Profiles:=∀ᶠ n:ℕ in atTop,∀ M K c,Params n M K c->∃ r,ProfileOK n M K c r
def Suitable (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):Prop:=
 2<=b ∧
 if x<=996/1000 then
   typical n b H∧∃ j,j∈maxSet H∧value b k H j=sparseD b k H ∧
     ((H.card-j:ℕ):ℝ)<=2*nu n b*powN n (-1/750)∧Params n (n-b*j) (k-j) (b-1)
 else
   Good b k (x-1) H∧bitTilt b H ∧
   ∀ P∈chosen b k (x-1) H,Params n (leftV P).card (k-P.card) (b-1)
def Regularity:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>¬Suitable b x k (family b G))<=1/40
lemma supply:Profiles->Regularity->Supply:=by
 intro p h
 filter_upwards[p,h,eventually_ge_atTop 4] with n prof reg hn
 intro b x hx k hk
 refine aM (prMono ?_) (reg b x hx k hk)
 rintro G ⟨hs,hc⟩
 let H:=U3 b G
 have hf:(V5 b H).Nonempty:=⟨G,O7 ⟨hR _,rfl⟩⟩
 rintro⟨hb,ht⟩
 apply hc
 by_cases e:x<=996/1000
 · rw[aZ e] at ht
   obtain⟨u,j,hm,he,hu,hp⟩:=ht
   obtain⟨r,hr⟩:=prof _ _ _ hp
   simp only[score,threshold,aZ e] at hs
   have:=hp.2.2.1
   exact⟨_,hb,hk,hf,Or.inl ⟨e,j,r,⟨by omega,hm,u,hs.trans_eq he.symm,he,hu,hr⟩,rfl⟩⟩
 rw[bA e] at ht
 obtain⟨u,i,t⟩:=ht
 simp only[score,threshold,bA e] at hs
 obtain⟨M,K,q,a,g'⟩:=largeClass hn hk u.2.2 t hs
 obtain⟨r,hr⟩:=prof _ _ _ a
 exact⟨_,hb,hk,hf,Or.inr ⟨jI e,M,K,r,⟨u,i,q,a,g',hr⟩,rfl⟩⟩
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
lemma repair {m:Mm}{A:Mm->Ml}(hc:100<=(c:Ml))
   (a:m∈Icc 1 c) (b:m+1∈Icc 1 c) (p:∀ i,0 < A i)
   (s:(∑ i∈Icc 1 c,A i)=K) (u:(∑ i∈Icc 1 c,i*A i)=M)
   (w:∀ i,i=m∨i=m+1->(c:Ml)^2<=A i) :
   ∃ r:Profile,(∑ i∈Icc 1 c,r i)=K∧(∑ i∈Icc 1 c,i*r i)=M ∧
     (∀ i,i≠m->i≠m+1->r i=⌊A i⌋₊) ∧
     (∀ i,0 < r i->1<=A i)∧∀ i,|(r i:Ml)-A i|<=4*(c:Ml)^2:=by
 let I:=Icc 1 c
 let f:=λ i=>⌊A i⌋₊
 let F:=∑ i∈I,f i
 let G:=∑ i∈I,i*f i
 have j (i):(f i:Ml)<=A i:=Nat.floor_le (p i).le
 have l (i):A i<=f i+1:=(Nat.lt_floor_add_one _).le
 have z:I.card=c:=by simp[I,lq]
 have fk:F<=K:=by
   have g:=(aE (s:=I) λ i _=>j i).trans_eq s
   rw[<-fu] at g
   exact P2 g
 have gm:G<=M:=by
   have g:=(aE (s:=I) λ i _=>mulL (j i) (V2 i)).trans_eq u
   apply(aB (α:=Ml)).mp
   simpa only[G,fu,ku] using g
 let D:=K-F
 let E:=M-G
 have dc:D<=c:=by
   have g:=aE (s:=I) λ i _=>l i
   rw[aH,sum_const,aD,z,<-fu,mul_one,s] at g
   have g':K<=F+c:=by exact_mod_cast g
   unfold D
   omega
 have ec:E<=c^2:=by
   have g:=aE (s:=I) (g:=λ i:Mm=>((i*f i:Mm):Ml)+c)
     (f:=λ i:Mm=>(i:Ml)*A i) λ i hi=>by
       rw[ku]
       linarith only[mulL (l i) (V2 i),
         show(i:Ml)<=c from P3 (mem_Icc.mp hi).2]
   rw[aH,sum_const,aD,z,<-fu,u,<-sq] at g
   have g':M<=G+c^2:=by exact_mod_cast g
   unfold E
   omega
 have r₀:(m+1)*D<=c^2:=by rw[sq];exact ig (mem_Icc.mp b).2 dc
 have r₁:m*D<=c^2:=by rw[sq];exact ig (mem_Icc.mp a).2 dc
 have ka (i) (h:i=m∨i=m+1):c^2<=f i:=Nat.le_floor (by simpa using w i h)
 let r:=λ i=>if i=m then f i+(m+1)*D-E else if i=m+1 then f i+E-m*D else f i
 have g (i):(r i:Ml)=f i +
     (if i=m then (((m+1)*D:Mm):Ml)-E else 0) +
     (if i=m+1 then (E:Ml)-((m*D:Mm):Ml) else 0):=by
   unfold r
   split
   next h=>
     have:=ka i (Or.inl h)
     rw[bA (show i≠m+1 by omega),gX (by omega),dI]
     ring
   split
   next h=>
     have:=ka i (Or.inr h)
     rw[gX (by omega),dI]
     ring
   simp
 have fe:(F:Ml)+D=K:=by exact_mod_cast kN fk
 have ge:(G:Ml)+E=M:=by exact_mod_cast kN gm
 refine⟨r,?_,?_,λ i h v=>by simp[r,h,v,f],?_,?_⟩
 · apply Nat.cast_injective (R:=Ml)
   rw[fu]
   simp_rw[g]
   rw[aH,aH,<-fu]
   simp only[sum_ite_eq',aZ a,aZ b,ku,dI,kj]
   unfold F I at fe
   linarith only[fe]
 · apply Nat.cast_injective (R:=Ml)
   rw[fu]
   simp only[ku,g,eV,mul_ite,ei,aH,sum_ite_eq',aZ a,aZ b]
   unfold G I at ge
   push_cast at ge ⊢
   linarith only[ge]
 · intro i hi
   by_cases h:i=m∨i=m+1
   · nlinarith only[hc,w i h]
   push Not at h
   simp only[r,bA h.1,bA h.2] at hi
   exact aM (by exact_mod_cast hi:(1:Ml)<=f i) (j i)
 intro i
 have a₀:(((m+1)*D:Mm):Ml)<=(c:Ml)^2:=by exact_mod_cast r₀
 have a₁:((m*D:Mm):Ml)<=(c:Ml)^2:=by exact_mod_cast r₁
 have a₂:(E:Ml)<=(c:Ml)^2:=by exact_mod_cast ec
 rw[g,abs_le]
 have sc:1<=(c:Ml)^2:=by nlinarith only[hc]
 split_ifs <;> constructor <;> linarith only[l i,j i,a₀,a₁,a₂,sc,
   V2 (α:=Ml) ((m+1)*D),V2 (α:=Ml) (m*D),V2 (α:=Ml) E]
lemma entropy (h:Stats n M K c)(r:Profile)
   (hr:∑ i∈Icc 1 c,r i=K) (hm:∑ i∈Icc 1 c,i*r i=M) :
   log (multiplicity M c r)-edgesIn c r*log 2-S M K c =
   (log (M.factorial:Ml)-M*log M+M) +
     ∑ i∈Icc 1 c,(r i*log (expected M K c i)-log ((r i).factorial:Ml)-expected M K c i):=by
 let z:=zeta M K c
 have hz:0 < z:=(saddleExists h.big h.low h.high).1
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith[h.big])
 let w:=λ i:Mm=>(i.factorial:Ml)^r i*(r i).factorial
 let f:=λ i=>(r i:Ml)*log (expected M K c i)-log ((r i).factorial:Ml)-expected M K c i
 have a:∀ i,f i=(r i:Ml)*(log K-log (Hpoly c z)) +
     ((i*r i:Mm):Ml)*log z-(r i*d i)*log 2-log (w i)-expected M K c i:=by
   intro i
   unfold f w expected
   rw[fj h.kp.ne' (probPos co hz i).ne',logDist co hz,fj (by positivity) (by positivity),
     hL,ku]
   unfold z
   ring
 have g:=aX (s₁:=Icc 1 c) rfl (λ i _=>a i)
 have e:=(expectedFacts h).2.2.2.1
 conv_rhs at g=>
   rw[bC,bC,bC,aH,<-sum_mul,<-sum_mul,
     <-sum_mul,<-fu,<-fu,hr,hm,e]
 have y (i:Mm):0 < w i:=by unfold w;positivity
 have eq:log (multiplicity M c r)=log (M.factorial:Ml)-∑ i∈Icc 1 c,log (w i):=by
   change log ((M.factorial:Ml)/∏ i∈Icc 1 c,w i)=_
   rw[ko (by positivity) (prod_pos λ i _=>y i).ne',log_prod (λ i _=>(y i).ne')]
 rw[eq]
 unfold f z at g
 unfold edgesIn S
 linarith only[g]
lemma poissonLog (a:Mm){x t:Ml}(ht:1<=t)(hp:0 < x)
   (h:|(a:Ml)-x|<=4*t^2) (l:0 < a->1<=x) (u:0 < a->log a<=t) :
   |a*log x-log (a.factorial:Ml)-x|<=30*t^4:=by
 obtain⟨i,j⟩:=abs_le.mp h
 have y:=powR ht (by decide:2<=4)
 have v:=fW (n:=2) ht
 have w:t<=t^2:=by nlinarith only[ht]
 by_cases z:a=0
 · subst a
   simp only[Nat.cast_zero,eL,Nat.factorial_zero,kj,log_one,sub_zero,zero_sub,abs_neg,abs_of_pos hp] at i ⊢
   linarith
 have ap:=Nat.pos_of_ne_zero z
 have q:0 < (a:Ml):=P7 ap
 have m:=cX (kL hp q)
 rw[ko hp.ne' q.ne'] at m
 have b:=mulR m q.le
 rw[nI,nI,bI _ q.ne'] at b
 have g:=cX (kL q hp)
 rw[ko q.ne' hp.ne'] at g
 have k:(a:Ml)/x<=1+4*t^2:=by
   apply(bW hp).mpr
   linarith only[j,mulL (l ap) (bH t)]
 have d':a*(log a-log x)<=(1+4*t^2)*(4*t^2):=by
   refine aM (mulL g q.le) ?_
   rw[show(a:Ml)*(a/x-1)=(a/x)*((a:Ml)-x) by field_simp]
   exact aM (mulL j (by positivity))
     (mulR k (by positivity))
 obtain⟨l₁,l₂⟩:=facLog ap
 rw[abs_le]
 constructor <;> linarith only[l₁,l₂,d',i,u ap,b,y,v,w]
lemma profileExists (h:Stats n M K c):∃ r,ProfileOK n M K c r:=by
 obtain⟨a,b,p,s,u,g,y⟩:=expectedFacts h
 obtain⟨r,r₁,r₂,r₃,r₄,r₅⟩:=repair h.big a b p s u g
 have l:=h.far
 have l₁:1<=L n:=by linarith
 have l₀:0 < L n:=by linarith
 have cp:1<=(c:Ml):=by linarith[h.big]
 have cc:(Icc 1 c).card=c:=by simp[lq]
 have small (j:Mm):(c:Ml)^j<=(3*L n)^j:=powL (by positivity) h.small _
 have boost (j:Mm):10^16*(L n)^j<=(L n)^(j+1):=by
   rw[pow_succ' (L n) j]
   exact mulR l (iL l₀.le _)
 have l₃:=boost 3
 have l₅:=boost 5
 norm_num at l₃ l₅
 refine⟨r,⟨r₁,r₂,λ i hi e=>y i hi (r₄ i e),λ i _=>r₃ i,?_⟩,?_⟩
 · have z:=aE (s:=Icc 1 c) λ i _=>r₅ i
   rw[sum_const,aD,cc] at z
   exact z.trans (by linarith only[small 3,l₃,show 0<=(L n)^3 by positivity])
 have m:=P6 h.mp
 have m₁:|log (M.factorial:Ml)-M*log M+M|<=1+L n:=by
   obtain⟨j,k⟩:=facLog m
   have z:=(gL h.mp h.ml).trans h.nl
   rw[abs_le]
   constructor <;> linarith
 have e (i) (hi:i∈Icc 1 c):(r i:Ml)<=K:=by
   exact P3 ((gD (f:=r) (λ _ _=>lK _) hi).trans_eq r₁)
 have t:=aE (s:=Icc 1 c) λ i hi=>poissonLog (r i) cp (p i) (r₅ i) (r₄ i)
   (λ d'=>(gL (P7 d') (e i hi)).trans (h.kh.trans h.large))
 rw[sum_const,aD,cc] at t
 rw[entropy h _ r₁ r₂]
 refine aM (abs_add_le _ _) (aM (add_le_add m₁ ((abs_sum_le_sum_abs _ _).trans t)) ?_)
 have high:=powR l₁ (by decide:6<=8)
 have high':=powR l₁ (by decide:1<=5)
 rw[jO] at high'
 linarith only[small 5,l₅,high,high',l₁]
lemma profiles_large:∀ᶠ n:Mm in atTop,∀ M K c,Params n M K c->∃ r,ProfileOK n M K c r:=by
 have t:Tendsto (λ n:Mm=>log n) atTop atTop:=
   tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 filter_upwards[t.eventually (eventually_ge_atTop (10^16))] with n hn
 exact λ _ _ _ h=>profileExists (stats hn h)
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
variable {M K J c:ℕ} {z w:ℝ}
lemma dual (hc:1<=c)(hs:Saddle M K c z)(kp:0 < (K:Ml))(hw:0 < w) :
   M*(log w-log z)<=K*(log (Hpoly c w)-log (Hpoly c z)):=by
 obtain⟨hz,m⟩:=hs
 let p:=distSize c z
 let q:=distSize c w
 have a (i:Mm) :
     i*p i*(log w-log z)-p i*(log (Hpoly c w)-log (Hpoly c z))<=q i-p i:=by
   have b:=probPos hc hz i
   have u:=probPos hc hw i
   have h:=cX (kL u b)
   rw[ko u.ne' b.ne',logDist hc hw,logDist hc hz] at h
   have y:=mulR h b.le
   rw[nI _ 1,bI _ b.ne'] at y
   unfold p q
   linarith only[y]
 have g:=aE (s:=Icc 1 c) λ i _=>a i
 unfold p q at g
 rw[bC,bC,<-sum_mul,<-sum_mul,m,probSum hc hw,probSum hc hz] at g
 have j:=mulL g kp.le
 rw[mB,<-aT (K:Ml),gZ _ kp.ne'] at j
 linarith only[j]
lemma compareMeans (hc:1<=c)(hw:0 < w)(hz:0 < z)(le:w<=z)
   (f:Mm->Ml) (hf:Monotone f) :
   (∑ i∈Icc 1 c,f i*distSize c w i)<=∑ i∈Icc 1 c,f i*distSize c z i:=by
 let p:=distSize c z
 let q:=distSize c w
 have a (i j:Mm) (h:i<=j):p i*q j<=p j*q i:=by
   have u:=probPos hc hz i
   have v:=probPos hc hz j
   have b:=probPos hc hw i
   have d':=probPos hc hw j
   apply(fD (mul_pos u d') (mul_pos v b)).mp
   rw[fj u.ne' d'.ne',fj v.ne' b.ne',logDist hc hz,logDist hc hz,
     logDist hc hw,logDist hc hw]
   linarith only[ak (sub_nonneg.mpr (P3 h:(i:Ml)<=j))
     (sub_nonneg.mpr (gL hw le))]
 have b (i j:Mm):f i*p i*q j+q i*(f j*p j)>=f i*q i*p j+p i*(f j*q j):=by
   rcases jC i j with l|l
   · linarith only[ak (sub_nonneg.mpr (hf l)) (sub_nonneg.mpr (a i j l))]
   linarith only[ak (sub_nonneg.mpr (hf l)) (sub_nonneg.mpr (a j i l))]
 have t:=aE (s:=Icc 1 c) λ i _=>
   aE (s:=Icc 1 c) λ j _=>b i j
 have g:∑ i∈Icc 1 c,q i=1:=probSum hc hw
 have y:∑ i∈Icc 1 c,p i=1:=probSum hc hz
 simp only[aH,<-mul_sum,g,y,mul_one,<-sum_mul,one_mul] at t
 unfold p q at t
 linarith only[t]
lemma toplip (h:Stats n M K c)(u:Stats n M J c)(l:K < J) :
   topCount M K c-topCount M J c<=((J:Ml)-K)*c:=by
 have hc:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith[h.big])
 let z:=zeta M K c
 let w:=zeta M J c
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 obtain⟨hw,b⟩:=saddleExists u.big u.low u.high
 have j:(K:Ml) < J:=Nat.cast_lt.mpr l
 have lw:w<=z:=by
   by_contra! he
   have y:=compareMeans hc hz hw he.le (λ i=>i) (λ _ _ h=>P3 h)
   rw[a,b] at y
   exact(div_lt_div_of_pos_left h.mp h.kp j).not_ge y
 let f:=λ i:Mm=>min (i:Ml) ((c:Ml)-1)
 have eq (z:Ml) :
     (∑ i∈Icc 1 c,f i*distSize c z i) =
     (∑ i∈Icc 1 c,(i:Ml)*distSize c z i)-distSize c z c:=by
   have q:=aX (s₁:=Icc 1 c) rfl
     (f:=λ i=>f i*distSize c z i)
     (g:=λ i=>(i:Ml)*distSize c z i-if i=c then distSize c z i else 0)
     (λ i hi=>by
       by_cases h₀:i=c
       · rw[h₀,aZ rfl]
         unfold f
         rw[mM (by linarith)]
         ring
       have a':i+1<=c:=by have:=(mem_Icc.mp hi).2;omega
       have y:(i:Ml)+1<=c:=by exact_mod_cast a'
       unfold f
       rw[bA h₀,sub_zero,min_eq_left (by linarith)])
   rw[q,bC,sum_ite_eq',aZ (mem_Icc.mpr ⟨hc,le_refl c⟩)]
 have g:=compareMeans hc hw hz lw f (λ _ _ e=>min_le_min (P3 e) le_rfl)
 rw[eq,eq,a,b] at g
 have v:J*((M:Ml)/J)=M:=gZ _ u.kp.ne'
 have y:K*((M:Ml)/K)=M:=gZ _ h.kp.ne'
 unfold topCount
 linarith only[v,y,mulL g h.kp.le,
   ak (sub_nonneg.mpr j.le) (probPos hc hw c).le,
   mulL (show(M:Ml)/J<=c by linarith[u.high]) (sub_nonneg.mpr j.le)]
lemma polyBound (h:Stats n M K c):log (Hpoly c (zeta M K c))<=5*(c:Ml)^2:=by
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 change meanSize c _=_ at a
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith[h.big])
 have g:=(envelope h.big hz (h.low.trans_eq a.symm) (a.trans_le h.high)).2
   c (mem_Icc.mpr ⟨co,le_rfl⟩) (by linarith)
 dsimp only at g
 rw[logDist co hz] at g
 have w:=zUpper h.big hz (a.trans_le h.high)
 have i:=log_le_self (V2 c)
 have e:=lA (show(1:Ml)<=c.factorial by exact_mod_cast Nat.factorial_pos _)
 have u:log (zeta M K c)<=4*c:=by
   nlinarith only[i,w,hI,V2 (α:=Ml) c]
 nlinarith only[g,i,e,h.big,mulL u (V2 c),
   ak (show 0<=d c by unfold d;positivity) (show 0<=log 2 by linarith[gG])]
lemma scorelip (h:Stats n M K c)(u:Stats n M J c)(l:K < J) :
   S M J c-S M K c<=((J:Ml)-K)*(1+5*(c:Ml)^2):=by
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith[h.big])
 have hz:=saddleExists h.big h.low h.high
 have hw:=saddleExists u.big u.low u.high
 have j:=dual co hw u.kp hz.1
 have y:(K:Ml)<=J:=P3 l.le
 have q:=lA (show(1:Ml)<=K by exact_mod_cast P6 h.kp)
 have a:=bk y (gL h.kp y) q u.kp.le
 unfold S
 linarith only[j,a,mulL (polyBound h) (sub_nonneg.mpr y)]
end
section
open Real
variable {M K J b k l:ℕ} {x:ℝ}
lemma scaledLip (hr:U4 n b x)(p:Params n M K (b-1))(q:Params n M J (b-1))
   (lt:K < J) (le:(J:Ml)<=K+1+U6 n (1/100)) :
   S M J (b-1)<=S M K (b-1)+bigT n ∧
   Dscore n M J (b-1)<=Dscore n M K (b-1)+thinT n:=by
 have h:=stats hr.big p
 have u:=stats hr.big q
 obtain⟨nn,hb,_,_,z,_,v⟩:=nuSize hr
 let c:=b-1
 let t:=U5 n
 have g:1000<=t:=hr.small.2.2.2
 have t₁:1<=t:=by linarith
 have ct:(c:Ml)<=t:=(P3 (cJ _ _)).trans hr.small.2.1
 have e:U6 n (1/100)=t^10:=by unfold t;rw[tiny_pow];norm_num
 have r:(J:Ml)-K<=2*t^10:=by linarith only[le,e,fW (n:=10) t₁]
 have a:S M J c-S M K c<=12*t^12:=by
   have f:1+5*(c:Ml)^2<=6*t^2:=by
     linarith only[powL (V2 _) ct 2,fW (n:=2) t₁]
   refine(scorelip h u lt).trans ((bk r f (by positivity) (by positivity)).trans ?_)
   exact gN (by ring)
 have s:topCount M K c-topCount M J c<=2*t^11:=by
   refine(toplip h u lt).trans ((bk r ct (by positivity) (by positivity)).trans ?_)
   exact gN (by ring)
 have tp {j:Mm} (w:Stats n M j c) :
     0<=topCount M j c∧topCount M j c<=n:=by
   have hz:=(saddleExists w.big w.low w.high).1
   have ci:c∈Icc 1 c:=mem_Icc.mpr ⟨by unfold c;omega,le_rfl⟩
   have g':1<=(M:Ml)/j:=by linarith[w.low,w.big]
   exact⟨ak w.kp.le (probPos (mem_Icc.mp ci).1 hz c).le,
     (eT w.kp.le (probMax hz ci)).trans
      (((one_le_div w.kp).mp g').trans w.ml)⟩
 have v₁:(n:Ml)<=2*t^2*nu n c:=
   (gy (V2 n) z).trans v
 have v₂:0 < nu n c:=pos_of_mul_pos_right
   ((by linarith:(0:Ml) < n).trans_le v₁) (by positivity)
 have j:(topCount M K c)^2/(2*nu n c)-(topCount M J c)^2/(2*nu n c)<=4*t^13:=by
   rw[<-sub_div,bW (by positivity),show(topCount M K c)^2-(topCount M J c)^2 =
     (topCount M K c-topCount M J c)*(topCount M K c+topCount M J c) by ring]
   have w:=add_le_add (tp h).2 (tp u).2
   have m:topCount M K c+topCount M J c<=4*t^2*nu n c:=by linarith only[w,v₁]
   refine(bk s m (add_nonneg (tp h).1 (tp u).1) (by positivity)).trans ?_
   exact gN (by ring)
 have w:16*t^13<=t^14:=by
   rw[pow_succ' t 13]
   exact mulR (by linarith) (by positivity)
 have y:=powR t₁ (by decide:12<=13)
 have f:bigT n=t^210:=by unfold t bigT;rw[tiny_pow];norm_num
 have o:thinT n=t^250:=by unfold t thinT;rw[tiny_pow];norm_num
 change S M J c<=S M K c+bigT n∧Dscore n M J c<=Dscore n M K c+thinT n
 rw[f,o,Dscore,Dscore]
 constructor
 · linarith only[a,w,y,powR t₁ (by decide:14<=210),show 0<=t^13 by positivity]
 linarith only[a,j,w,y,powR t₁ (by decide:14<=250)]
section
open Real
variable {b M m K k:ℕ} {x:ℝ}
lemma edgeProb (h:Stats n m k (b-1))(hb:2<=b) :
   -(60*log b)<=log (distSize (b-1) (zeta m k (b-1)) b):=by
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 change meanSize _ _=_ at a
 have co:1<=b-1:=by omega
 have g:=(envelope h.big hz (h.low.trans_eq a.symm) (a.trans_le h.high)).2
   _ (mem_Icc.mpr ⟨co,le_rfl⟩) (by linarith)
 dsimp only at g
 have w:=(zLower h.big hz (h.low.trans_eq a.symm)).1
 have e:=logStep co hz (b-1)
 have j:((b-1:Mm):Ml)+1=b:=by exact_mod_cast Nat.sub_add_cancel (by omega:1<=b)
 rw[Nat.sub_add_cancel (by omega:1<=b),j] at e
 have p:0 < ((b-1:Mm):Ml):=P7 co
 have y:=gL p (P3 (cJ b 1))
 linarith only[e,g,w,y,logc h.big]
lemma chooseLog (h:U4 n b x) :
   b*log n-d b*log 2-log (b.factorial:Ml)<=x*log n+1:=by
 obtain⟨nn,hb,q,_,p,_,_⟩:=nuSize h
 have bn:b<=n:=by exact_mod_cast (show(b:Ml)<=n by linarith)
 have np:0 < (n:Ml):=by linarith
 let u:=((n+1-b:Mm):Ml)
 have up:0 < u:=P7 (by omega)
 have t:=cX (kL np up)
 rw[ko np.ne' up.ne'] at t
 have v:=h.small.2.2.2
 have r:(b:Ml)^2<=u:=by
   have y:=powR (by linarith:1<=U5 n) (by decide:3<=1000)
   rw[tiny_pow n 1000] at y
   norm_num[U6] at y
   unfold u
   rw[gX (by omega),nB]
   linarith only[powL (V2 b) h.small.2.1 2,q,y,
     mulR v (bH (U5 n)),nn]
 have d':b*(log n-log u)<=1:=by
   refine(mulL t (V2 _)).trans ?_
   apply cancelR _ up
   rw[aT,nI,bI _ up.ne']
   unfold u at *
   rw[gX (by omega),nB] at r ⊢
   linarith only[r,V2 (α:=Ml) b]
 have i:=gL (kL (jE up b) (P7 (Nat.factorial_pos _)))
   (Nat.pow_le_choose b n)
 rw[ko (jE up b).ne' (by positivity),hL] at i
 have j:=congrArg log h.mean
 unfold nu U6 at j
 rw[fj (P7 (fF bn)).ne' (by positivity),
   eX (by norm_num),eX np] at j
 linarith only[d',i,j]
lemma terminal (s:Stats n M K (b-1))(p:Stats n m k (b-1))
   (hb:2<=b) (e:m+b=M) (f:k+1=K) :
   topCount m k (b-1)<=topCount M K (b-1):=by
 have co:1<=b-1:=by omega
 obtain⟨hz,hz'⟩:=saddleExists s.big s.low s.high
 obtain⟨hw,hw'⟩:=saddleExists p.big p.low p.high
 have u:(K:Ml)=k+1:=by exact_mod_cast f.symm
 have v:(M:Ml)=m+b:=by exact_mod_cast e.symm
 have r:(m:Ml)/k < M/(K:Ml):=by
   rw[div_lt_div_iff₀ p.kp s.kp,u,v]
   have z:=(bW p.kp).mp p.high
   rw[gX (by omega:1<=b),kj] at z
   linarith only[z,p.kp]
 have l:zeta m k (b-1)<=zeta M K (b-1):=by
   by_contra! a
   have y:=compareMeans co hz hw a.le (λ i=>i) (λ _ _ h=>P3 h)
   rw[hz',hw'] at y
   exact r.not_ge y
 let F:Mm->Ml:=λ i=>if b-1<=i then 1 else 0
 have hf:Monotone F:=by
   intro i j h
   unfold F
   split_ifs <;> norm_num
   omega
 have a (z:Ml):(∑ i∈Icc 1 (b-1),F i*distSize (b-1) z i)=distSize (b-1) z (b-1):=by
   rw[sum_eq_single_of_mem (b-1) (mem_Icc.mpr ⟨co,le_rfl⟩)]
   · simp only[F,aZ (le_refl _),one_mul]
   intro i hi hn
   have:=(mem_Icc.mp hi).2
   simp only[F,bA (show ¬ b-1<=i by omega),eL]
 have d':=compareMeans co hw hz l F hf
 rw[a,a] at d'
 exact bk (by linarith only[u]) d' (probPos co hw _).le s.kp.le
lemma gain (h:U4 n b x)(hx:x<=996/1000)
   (s:Params n M K (b-1)) (p:Params n m k (b-1))
   (e:m+b=M) (f:k+1=K) :
   Dscore n M K (b-1)+log n/500<=Dscore n m k (b-1):=by
 have sm:=stats h.big s
 have pm:=stats h.big p
 obtain⟨nn,hb,_,_,_,_,_⟩:=nuSize h
 have co:1<=b-1:=by omega
 have v:(M:Ml)=m+b:=by exact_mod_cast e.symm
 have u:(K:Ml)=k+1:=by exact_mod_cast f.symm
 have kp:1<=(k:Ml):=by exact_mod_cast P6 pm.kp
 have ml:(M:Ml)*log M-M-(m*log m-m)<=b*log n:=by
   have a:=cX (kL sm.mp pm.mp)
   rw[ko sm.mp.ne' pm.mp.ne'] at a
   have l:=mulR a pm.mp.le
   rw[nI,nI,bI _ pm.mp.ne'] at l
   linarith only[l,v,congrArg (λ t:Ml=>t*log M) v,
     mulL (gL sm.mp sm.ml) (V2 b)]
 have kl:log k+k*log k<=K*log K:=by
   rw[<-one_add_mul]
   exact bk (by linarith) (gL pm.kp (by linarith)) (lA kp) sm.kp.le
 have kb:(n:Ml)<=2*(b*k:Ml):=by
   have a:85*(n:Ml)<=100*m:=by exact_mod_cast p.1
   have c:((b-1:Mm):Ml)<=b:=P3 (cJ _ _)
   have j:=(bW pm.kp).mp (pm.high.trans (show((b-1:Mm):Ml)-1<=b by linarith))
   linarith only[j,a,nn]
 have g:=gL (by linarith:(0:Ml) < n) kb
 have bp:0 < (b:Ml):=by exact_mod_cast (by omega:0 < b)
 rw[fj (by norm_num) (mul_pos bp pm.kp).ne',fj bp.ne' pm.kp.ne'] at g
 obtain⟨ll,lu,lo,_⟩:=largeScale h.big
 have lb:=gL bp (h.bL.2.trans (by linarith:20001/10000*L n<=3*L n))
 rw[fj (by norm_num) (by linarith)] at lb
 obtain⟨hz,_⟩:=saddleExists sm.big sm.low sm.high
 have hw:=saddleExists pm.big pm.low pm.high
 have dual':=dual co (saddleExists sm.big sm.low sm.high) sm.kp hw.1
 have w:=edgeProb pm hb
 rw[logDist co hw.1] at w
 have se:S M K (b-1)+log n/500<=S m k (b-1):=by
   unfold S
   have vu:(M:Ml)*log (zeta m k (b-1))=(m+b:Ml)*log (zeta m k (b-1)):=by rw[v]
   have vv:=congrArg (λ t:Ml=>t*log (Hpoly (b-1) (zeta m k (b-1)))) u
   linarith only[ml,kl,u,g,hI,lb,lo,lu,h.big,log_le_self (by norm_num:(0:Ml)<=3),
     w,dual',vu,vv,chooseLog h,mulR hx (show 0<=log n by linarith[h.big])]
 have y:=powL (ak pm.kp.le (probPos co hw.1 _).le) (terminal sm pm hb e f) 2
 have j:=div_le_div_of_nonneg_right y (show 0<=2*nu n (b-1) by unfold nu;positivity)
 unfold Dscore topCount
 unfold topCount at j
 linarith only[j,se]
end
section
open Real
variable {H:Fam n} {b j k:ℕ} {x:ℝ}
def isolated (H:Fam n):=H.filter fun U=>¬1 < (component H U).card
lemma extendBound (H:U2 n)(j:Mm) :
   (matchings H j).card*((isolated H).card-j)<=(matchings H (j+1)).card*H.card:=by
 let D:=matchings H j
 let A:=λ P:U2 n=>isolated H\P
 let S:=(D×ˢH).filter (λ x=>x.2∈A x.1)
 have sub (P):A P⊆H:=aO.trans (aJ _ _)
 have eq:S.card=∑ P∈D,(A P).card:=by
   have m:lX Prod.fst (S:Set (U2 n×U0 n)) ↑D:=
     λ _ hx=>(S7 (O6 hx).1).1
   rw[card_eq_sum_card_fiberwise m]
   refine aX rfl λ P hp=>?_
   have e:S.filter (λ x=>x.1=P)={P}×ˢA P:=by
     ext ⟨Q,V⟩
     simp[S]
     have a:V∈A P->V∈H:=@sub P V
     grind
   rw[e,iT,gj,one_mul]
 have l:D.card*((isolated H).card-j)<=S.card:=by
   rw[eq,<-smul_eq_mul,<-sum_const]
   apply aE
   intro P hp
   rw[<-(O6 hp).2.1]
   exact le_card_sdiff _ _
 have e (U:U0 n) (hu:U∈isolated H) (V:U0 n) (hv:V∈H) (d':U≠V) :
     Disjoint U V:=by
   by_contra nd
   obtain⟨u,h'⟩:=O6 hu
   have z:¬Disjoint U V:=nd
   have m:({U,V}:U2 n)⊆component H U:=
     iH (O7 ⟨u,Relation.ReflTransGen.refl⟩)
       (S6 (O7 ⟨hv,Relation.ReflTransGen.single ⟨u,hv,z⟩⟩))
   have q:=aC m
   rw[kZ d'] at q
   exact h' q
 let f:=λ x:U2 n×U0 n=>(insert x.2 x.1,x.2)
 refine l.trans (aM (lI f ?_ ?_) (iT (matchings H (j+1)) H).le)
 · rintro⟨P,U⟩ hx
   obtain⟨d',y⟩:=O6 hx
   obtain⟨a,w⟩:=S7 d'
   obtain⟨v,z,g⟩:=O6 a
   obtain⟨i,o⟩:=P0 y
   have m:=R8 v
   refine S8 ⟨O7 ⟨R9 (iH w m),?_,?_⟩,w⟩
   · exact(dR o).trans (congrArg Nat.succ z)
   intro B hB C hC d
   rcases T6 hB with rfl|u <;> rcases T6 hC with rfl|v
   · exact False.elim (d rfl)
   · exact e _ i _ (m v) d
   · exact(e _ i _ (m u) d.symm).symm
   exact g u v d
 · rintro⟨P,U⟩ hp ⟨Q,V⟩ hq e
   obtain⟨a,rfl⟩:=Prod.mk.inj e
   have x:U∉P:=(P0 (O6 hp).2).2
   have y:U∉Q:=(P0 (O6 hq).2).2
   have j':=congrArg (λ D:U2 n=>D.erase U) a
   simp only[erase_insert x,erase_insert y] at j'
   exact Prod.ext j' rfl
lemma moreMatch (h:U4 n b x)(u:typical n b H)(hj:j∈maxSet H)
   (z:2*nu n b*U6 n (-1/750) < ((H.card-j:Mm):Ml)) :
   j+1∈maxSet H ∧
   log (matchings H j).card < log (matchings H (j+1)).card+log n/500:=by
 have a:=(O6 hj).2
 have g:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 hj).1)
 rw[gX g] at z
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have w:0 < U6 n (-1/750):=jX np _
 have p:0 < nu n b:=zero_lt_one.trans_le (nuSize h).2.2.2.2.1
 have y:=u.2.trans (mulL (show U6 n (-2/1000)<=U6 n (-1/750) from
   expInc (by linarith) (by norm_num)) p.le)
 have i:num H (λ U=>1 < (component H U).card)+(isolated H).card=(H.card:Ml):=by
   have e:((isolated H).card:Ml)=num H (λ U=>¬ 1 < (component H U).card):=by
     unfold isolated num
     congr 2
     ext U
     simp
   rw[e,L7,L7,<-aH]
   convert sum_const (s:=H) (1:Ml) using 1
   · apply aX rfl
     intro U _
     by_cases q:1 < (component H U).card <;> simp[q]
   simp
 have o:nu n b*U6 n (-1/750) < ((isolated H).card:Ml)-j:=by linarith only[i,z,y]
 have l:j < H.card:=Nat.cast_lt.mp (by linarith[show 0 < 2*nu n b*U6 n (-1/750) by positivity]
   : (j:Ml) < H.card)
 have q:j<=(isolated H).card:=P2
   (by linarith only[o,mul_pos p w]:(j:Ml)<=(isolated H).card)
 have d':0 < ((matchings H j).card:Ml):=P7 (P9 a)
 have e:=(aB (α:=Ml)).mpr (extendBound H j)
 rw[ku,ku,gX q] at e
 have r:(matchings H j).card*U6 n (-1/750) < 2*((matchings H (j+1)).card:Ml):=by
   apply lt_of_mul_lt_mul_left _ p.le
   linarith only[e,mul_lt_mul_of_pos_left o d',
     mulL u.1.1 (V2 (matchings H (j+1)).card)]
 have d₂:0 < ((matchings H (j+1)).card:Ml):=by linarith only[mul_pos d' w,r]
 refine⟨O7 ⟨S4 (by omega),P8 (P6 d₂)⟩,?_⟩
 have m:=log_lt_log (mul_pos d' w) r
 rw[fj d'.ne' w.ne',fj (by norm_num) d₂.ne',U6,eX np] at m
 linarith only[m,h.big,hI]
lemma bestMatching (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (u:typical n b H) :
   ∃ j,j∈maxSet H∧value b k H j=sparseD b k H ∧
     ((H.card-j:Mm):Ml)<=2*nu n b*U6 n (-1/750):=by
 have t:(maxSet H).Nonempty:=by
   refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
   simp[matchings,disj]
 obtain⟨j,hj,e⟩:=exists_max_image _ (value b k H) t
 refine⟨j,hj,?_,?_⟩
 · rw[sparseD,dif_pos t]
   exact le_antisymm (le_sup' _ hj) (sup'_le _ _ e)
 by_contra! r
 obtain⟨l,i⟩:=moreMatch h u hj r
 have v:=afterSparse h hx (fromBase hk) u hj
 have y:=afterSparse h hx (fromBase hk) u l
 have g:=y.1
 have q:=y.2.2.1
 have np:0 < n:=P6 (by linarith only[(nuSize h).1]:(0:Ml) < n)
 rw[Nat.mul_add,Nat.mul_one] at g
 have m:=gain h hx v y (by rw[Nat.mul_add,Nat.mul_one];omega) (by omega)
 have z:=e _ l
 unfold value at z
 linarith only[m,z,i]
end
section
open Real
variable {H J:Fam n} {b j k:ℕ} {x:ℝ}
lemma valUpper {i:Mm}(z:j∈maxSet H)(w:(matchings H j).card<=(matchings J i).card)
   (b k:Mm):Dscore n (n-b*i) (k-i) (b-1)+log (matchings H j).card<=sparseD b k J:=by
 have p:=P9 (O6 z).2
 have a:=P8 (p.trans_le w)
 have h:i∈maxSet J:=by
   obtain⟨D,hD⟩:=a
   obtain⟨q,e,_⟩:=O6 hD
   exact O7 ⟨S4 (by have:=aC (R8 q);omega),⟨D,hD⟩⟩
 rw[sparseD,dif_pos (show(maxSet J).Nonempty from ⟨i,h⟩)]
 exact aM (show _<=value b k J i from add_le_add le_rfl
   (gL (P7 p) (P3 w))) (le_sup' _ h)
lemma sparseMono (b k:Mm)(h:H⊆J):sparseD b k H<=sparseD b k J:=by
 have t:(maxSet H).Nonempty:=by
   refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
   simp[matchings,disj]
 rw[sparseD,dif_pos t]
 refine sup'_le t _ λ j hj=>valUpper (J:=J) (i:=j) hj (aC ?_) b k
 intro P hp
 obtain⟨q,p⟩:=O6 hp
 exact O7 ⟨R9 ((R8 q).trans h),p⟩
lemma sparseUp (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (t:typical n b H) {U:U0 n} (c:U.card=b) (d':Disjoint U (U9 H)) :
   sparseD b k H+1<=sparseD b k (insert U H):=by
 obtain⟨j,w,e,_⟩:=bestMatching h hx hk t
 have z (V) (hv:V∈H):Disjoint U V:=
   d'.mono_right (gQ id hv)
 have a:U∉H:=by
   intro u
   have:=z U u
   have l:=(nuSize h).2.1
   simp at this
   simp[this] at c
   omega
 have r:(matchings H j).card<=(matchings (insert U H) (j+1)).card:=by
   have s:∀ P∈matchings H j,P⊆H:=λ P hp=>
     R8 (O6 hp).1
   apply lI (λ P=>insert U P)
   · intro P hp
     obtain⟨_,l,g⟩:=O6 hp
     refine O7 ⟨R9 (insert_subset_insert U (s P hp)),?_,?_⟩
     · rw[dR (λ u=>a (s P hp u)),l]
     intro B hB C hC d
     rcases T6 hB with rfl|u <;> rcases T6 hC with rfl|v
     · exact False.elim (d rfl)
     · exact z _ (s P hp v)
     · exact(z _ (s P hp u)).symm
     exact g u v d
   intro P hp Q hq eq
   have m:=congrArg (λ D:U2 n=>D.erase U) eq
   simpa only[erase_insert (show U∉P from λ u=>a (s P hp u)),
     erase_insert (show U∉Q from λ u=>a (s Q hq u))] using m
 have v:=afterSparse h hx (fromBase hk) t w
 have y:=afterMore (j:=j+1) h hx (fromBase hk) t (S3 (O6 w).1)
 have g:=y.1
 have q:=y.2.2.1
 have np:0 < n:=P6 (by linarith only[(nuSize h).1]:(0:Ml) < n)
 rw[Nat.mul_add,Nat.mul_one] at g
 have m:=gain h hx v y (by rw[Nat.mul_add,Nat.mul_one];omega) (by omega)
 unfold value at e
 linarith only[m,e,h.big,valUpper w r b k]
def Middle (b k:ℕ) (H:Fam n):=
 typical n b H∧-2*thinT n<=sparseD b k H∧sparseD b k H < thinT n
def ramp (b k:ℕ) (H:Fam n):=
 min (4*thinT n) (max 0 (sparseD b k H+2*thinT n))
def universeB (n b:ℕ):=(univ:Block n).powersetCard b
lemma rise (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)(H:U2 n) :
   ((universeB n b).card:Ml)*(if Middle b k H then 1 else 0) <=
     2*∑ U∈universeB n b,(ramp b k (insert U H)-ramp b k H):=by
 have r (U):0<=ramp b k (insert U H)-ramp b k H:=by
   unfold ramp
   exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
     (add_le_add (sparseMono b k (subset_insert _ _)) le_rfl)))
 split
 case isFalse=>rw[ei];exact ak (by norm_num) (sum_nonneg λ U _=>r U)
 case isTrue m=>
   obtain⟨u,l,g⟩:=m
   have nn:=(nuSize h).1
   have v:=(L40_s6 u.1 (Subset.refl H)).trans
     (bk u.1.1 h.small.2.1 (by positivity) (by unfold nu;positivity))
   have y:=bk v h.small.2.1 (by positivity)
     (by unfold nu U5 U6;positivity)
   have a:=L40_s3 (R:=univ) (t:=b) (U9 H) (l:=1) (by rw[bB];exact_mod_cast (show 1<=(n:Ml) by linarith)) (show(0:Ml)<=1/2 by norm_num) (by
       rw[bB,kA]
       linarith only[y,thinBudget h hx,V2 (α:=Ml) n])
   have q:1<=thinT n:=one_le_rpow (by linarith) (by norm_num)
   have z:(∑ _∈universeB n b,(1:Ml)) <=
       (∑ U∈universeB n b,if 1<=(U∩U9 H).card then (1:Ml) else 0) +
       ∑ U∈universeB n b,(ramp b k (insert U H)-ramp b k H):=by
     rw[<-aH]
     apply aE
     intro U hU
     split
     · exact bJ (r U)
     next nd=>
       have d':=aQ.mpr (gx.mp
         (show(U∩U9 H).card=0 by omega))
       have p:=sparseUp h hx hk u (O8 hU).2 d'
       rw[zero_add,ramp,ramp,max_eq_right (by linarith only[l]:0<=sparseD b k H+2*thinT n),
         mM (by linarith only[g,q]:sparseD b k H+2*thinT n<=4*thinT n)]
       apply le_sub_iff_add_le.mpr
       exact le_min (by linarith) (le_max_of_le_right (by linarith))
   rw[sum_const,aD,mul_one] at z
   unfold universeB at z ⊢
   rw[jO] at a
   linarith only[a,z]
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
lemma atU {U:U0 n}(hu:U∈universeB n b) :
   ((univ.filter λ G:T9 n=>U∈U3 b G).card:Ml)=iE (T9 n)*coin b:=by
 have c:=(O8 hu).2
 rw[coinEq c]
 simpa[allG,V3,U3,c,U8] using forcedCard ({U}:U2 n)
lemma sumInc (n b:Mm)(f:U0 n->T9 n->Ml) :
   (∑ U∈universeB n b,∑ G:T9 n with U∈U3 b G,f U G) =
     ∑ G:T9 n,∑ U∈U3 b G,f U G:=by
 simp only[bv]
 rw[fE]
 apply aX rfl
 intro G _
 have e:(universeB n b).filter (λ U=>U∈U3 b G)=U3 b G:=by
   ext U
   simp only[ac,and_iff_right_iff_imp]
   exact λ h=>famSub b G h
 rw[<-bv,e]
lemma meanCount (n b:Mm):(∑ G:T9 n,((U3 b G).card:Ml)) =
   iE (T9 n)*nu n b:=by
 have a:=sumInc n b (λ _ _=>1)
 simp only[sum_const,aD,mul_one] at a
 rw[<-a,aX rfl (λ _ hu=>atU hu),sum_const,aD,<-μeq]
 ring
lemma sizeBias (n b:Mm)(F:U2 n->Ml)(f:Monotone F)(r:Ml)(fr:∀ H,F H<=r) :
   (∑ G:T9 n,coin b*∑ U∈universeB n b,(F (insert U (U3 b G))-F (U3 b G))) <=
     ∑ G:T9 n,(((U3 b G).card:Ml)-nu n b)*F (U3 b G):=by
 have a (U:U0 n) (hu:U∈universeB n b) :
     (∑ G:T9 n,coin b*F (insert U (U3 b G))) <=
     ∑ G:T9 n with U∈U3 b G,F (U3 b G):=by
   let s:=univ.filter λ G:T9 n=>U∈U3 b G
   let w:=λ G:T9 n=>r-F (insert U (U3 b G))
   have g:(∑ G∈s,w G)*V6 (U7 U).card<=∑ G:T9 n,w G:=by
     apply flipBound
     · intro G hg
       refine⟨?_,λ _ _=>hR _⟩
       intro V hv
       have p:=(O6 (O6 hg).2).2.2
       obtain⟨u,v⟩:=O8 hv
       exact O7 ⟨O9 ⟨bT _,v⟩,
         λ a ha c hc=>p a (u ha) c (u hc)⟩
     · exact λ _ _=>sub_nonneg.mpr (fr _)
     exact λ _ _ h=>sub_le_sub_left (f (insert_subset_insert U (family_mono h b))) _
   have m:(∑ G∈s,w G)<=coin b*∑ G:T9 n,w G:=by
     rw[coinEq (O8 hu).2,fair,eZ,inv_mul_eq_div]
     exact(dC (by unfold V6;positivity)).mpr g
   have y:(∑ G∈s,w G)=∑ G∈s,(r-F (U3 b G)):=by
     apply aX rfl
     intro G hg
     simp only[w,insert_eq_of_mem (O6 hg).2]
   rw[y] at m
   unfold s w at m
   rw[bC,bC,sum_const,aD,atU hu,sum_const,
     aD,card_univ] at m
   rw[<-mul_sum]
   linarith only[m]
 have d:=aE a
 rw[sumInc n b (λ _ G=>F (U3 b G)),fE] at d
 simp only[sum_const,aD] at d
 simp only[bC,sum_const,aD,mB,nI,<-mul_sum] at d ⊢
 refine sub_le_sub d ?_
 rw[<-μeq]
 apply gN
 ring
def VarOK (n b:ℕ):=
 (∑ G:Graph n,(((family b G).card:ℝ)-nu n b)^2) <=
   Fintype.card (Graph n)*(2*nu n b)
lemma thinMiddle (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (a:VarOK n b):pr n (λ G=>Middle b k (U3 b G))<=1/80:=by
 let B:=λ G:T9 n=>if Middle b k (U3 b G) then (1:Ml) else 0
 have m:0 < nu n b:=by linarith only[(nuSize h).2.2.2.2.1]
 have size (H:U2 n):(1000*ramp b k H)^2<=nu n b:=by
   have nn:=(nuSize h).1
   have y:0<=thinT n:=by unfold thinT U6;positivity
   have t:=h.small.2.2.2
   have d':4000<=U5 n^2:=by nlinarith only[t]
   have r:0<=ramp b k H:=le_min (by linarith) (le_max_left _ _)
   have w:1000*ramp b k H<=thinT n*U5 n^2:=by
     unfold ramp
     linarith only[gC (4*thinT n) (max 0 (sparseD b k H+2*thinT n)),
       mulL d' y]
   refine(powL (by positivity) w 2).trans ?_
   rw[h.mean,tiny_pow]
   unfold thinT U6
   rw[<-hN (by linarith:(0:Ml) < n),<-rpow_mul_natCast (V2 n)]
   exact expInc (by linarith) (by push_cast;linarith only[h.lo])
 let V:=λ G:T9 n=>((U3 b G).card:Ml)-nu n b
 have r:nu n b*(∑ G:T9 n,B G) <=
     2*∑ G:T9 n,V G*ramp b k (U3 b G):=by
   have f:Monotone (ramp (n:=n) b k):=λ _ _ e=>
     min_le_min le_rfl (max_le_max le_rfl (add_le_add (sparseMono b k e) le_rfl))
   refine aM ?_ (mulL
     (sizeBias n b _ f _ λ _=>gC (4*thinT n) _) (by norm_num))
   rw[mul_sum,mul_sum]
   refine aE λ G _=>?_
   rw[<-μeq]
   unfold B
   linarith only[mulL (rise h hx hk (U3 b G)) (coinPos b).le]
 have g:2000*(∑ G:T9 n,V G*ramp b k (U3 b G)) <=
     (∑ G:T9 n,(V G)^2)+iE (T9 n)*nu n b:=by
   have e:(iE (T9 n):Ml)*nu n b=∑ _:T9 n,nu n b:=by simp
   rw[e,mul_sum,<-aH]
   exact aE λ G _=>by
     nlinarith only[size (U3 b G),bH (V G-1000*ramp b k (U3 b G))]
 change (∑ G:T9 n,(V G)^2)<=_ at a
 change num univ (λ G=>Middle b k (U3 b G))/_<=_
 rw[L7]
 apply(bW (by positivity:(0:Ml)< iE (T9 n))).mpr
 apply cancelL _ m
 unfold B at r
 linarith only[r,g,a,ak (V2 (α:=Ml) (iE (T9 n))) m.le]
variable {l:ℕ} {U:Block n}
def layer (U:Block n) (b l:ℕ):=(universeB n b).filter fun V=>(V∩U).card=l
def condWt (b l:ℕ):=coin b*(2:ℝ)^d l
lemma layerHi (hu:U.card=b)(l:Mm) :
   ((layer U b l).card:Ml)<=((b:Ml)*n)^(b-l):=by
 have s (V:U0 n) (h:V∈layer U b l):V.card=b∧(V∩U).card=l:=
   ⟨(O8 (O6 h).1).2,(O6 h).2⟩
 have t:(layer U b l).card<=(U.powersetCard (b-l)×ˢ(univ:U0 n).powersetCard (b-l)).card:=by
   apply lI (λ V=>(U\V,V\U))
   · intro V h
     obtain⟨a,e⟩:=s V h
     exact S8 ⟨O9 ⟨aO,
       by rw[card_sdiff,e,hu]⟩,O9 ⟨bT _,
         by rw[card_sdiff,inter_comm,e,a]⟩⟩
   intro V hv W hw e
   obtain⟨a,c⟩:=Prod.mk.inj e
   ext v
   have g:=S9 a v
   have y:=S9 c v
   simp only[ag] at g y
   tauto
 rw[iT,aP,aP,hu,bB] at t
 rw[mX]
 exact_mod_cast t.trans (ig (fd _ _) (fd _ _))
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
lemma layerCost (h:U4 n b x)(hx:x<=996/1000)(hu:U.card=b)
   (a:2<=l) (y:l < b) :
   (layer U b l).card*condWt b l<=U6 n (-997/1000):=by
 have np:(0:Ml) < n:=by linarith only[(nuSize h).1]
 have bp:(0:Ml) < b:=P7 (by omega)
 have cp:0<=condWt b l:=by unfold condWt coin;positivity
 rcases jC (2*l) b with u|u
 · refine(mulR (layerLo h hu y.le) cp).trans ?_
   rw[condWt,show((universeB n b).card:Ml)*U6 n (-999/1000)^l*(coin b*2^d l) =
     nu n b*U6 n (-999/1000)^l*2^d l by rw[<-μeq];ring,h.mean]
   unfold U6
   apply(fD (by positivity) (by positivity)).mp
   rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
     hL,eX np,eX np,eX np,eX (by norm_num:(0:Ml)<2)]
   linarith only[leftSlope h a u,mulR hx (by linarith[h.big]:0<=log n)]
 refine(mulR (layerHi hu l) cp).trans ?_
 unfold condWt coin U6
 apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
   fj (by positivity) (by positivity),eX np,eX (by norm_num:(0:Ml)<2),
   eX (by norm_num:(0:Ml)<2),gX y.le]
 linarith only[rightSlope h u y]
def linked (U V:Block n):Prop:=V≠U∧2<=(V∩U).card
def tailB (n b:ℕ):=b*powN n (-997/1000)
lemma layerSum (h:U4 n b x)(hx:x<=996/1000)(hu:U.card=b) :
   (∑ V∈universeB n b with linked U V,condWt b (V∩U).card)<=tailB n b:=by
 have f (V) (hv:V∈(universeB n b).filter (linked U)):(V∩U).card∈Ico 2 b:=by
   obtain⟨q,d',a⟩:=O6 hv
   have y:=(O8 q).2
   refine mem_Ico.mpr ⟨a,jI λ u=>d' ?_⟩
   have v:V∩U=V:=aL aN (by omega)
   exact aL (by rw[<-v];exact cO) (by omega)
 rw[<-hH (g:=λ V=>(V∩U).card) f]
 refine aM (b:=∑ _∈Ico 2 b,U6 n (-997/1000)) (aE λ l hl=>?_) ?_
 · obtain⟨a,y⟩:=mem_Ico.mp hl
   refine aM ?_ (layerCost h hx hu a y)
   rw[<-aD,<-sum_const]
   let S:=(universeB n b).filter (linked U)
   refine aM (b:=∑ _V∈S with (_V∩U).card=l,condWt b l) ?_ ?_
   · exact gN (aX rfl λ V hv=>by rw[(O6 hv).2])
   apply ao
   · intro V hv
     exact O7 ⟨(O6 (O6 hv).1).1,(O6 hv).2⟩
   intros
   unfold condWt coin
   positivity
 rw[sum_const,aD,Nat.card_Ico]
 exact mulR (P3 (cJ _ _)) (by unfold U6;positivity)
lemma pairCard {V:U0 n}(hu:U∈universeB n b)(hv:V∈universeB n b) :
   ((univ.filter λ G:T9 n=>U∈U3 b G∧V∈U3 b G).card:Ml) =
     iE (T9 n)*coin b*condWt b (V∩U).card:=by
 have c:=(O8 hu).2
 have d':=(O8 hv).2
 have z:(univ.filter λ G:T9 n=>U∈U3 b G∧V∈U3 b G) =
     (allG n).filter λ G=>V3 G {U,V}:=by
   ext G
   simp[allG,V3,U3,c,d']
 have e:U8 ({U,V}:U2 n)=U7 U∪U7 V:=by simp[U8]
 have a:U7 U∩U7 V=U7 (V∩U):=by
   ext A
   simp only[mem_inter,U7,ah,subset_inter_iff]
   tauto
 have m:=congrArg (Nat.cast (R:=Ml)) (card_union_add_card_inter (U7 U) (U7 V))
 rw[a] at m
 simp only[U7,aP,c,d',dI] at m
 rw[z,countExp,e,condWt,coin,d,d]
 simp only[rpow_def_of_pos (by norm_num:(0:Ml)<2),<-lB,aT]
 apply congrArg (λ x:Ml=>(iE (T9 n):Ml)*exp x)
 unfold U7
 linarith only[congrArg (λ q=>q*log 2) m]
def countLinks (P:Block n->Block n->Prop) (H:Fam n):=
 ∑ U∈H,num H (P U)
lemma overPairs (P:U0 n->U0 n->Prop){s:Ml}
   (a:∀ U:U0 n,U.card=b ->
     (∑ V∈universeB n b with P U V,condWt b (V∩U).card)<=s) :
   (∑ G:T9 n,countLinks P (U3 b G))<=iE (T9 n)*nu n b*s:=by
 unfold countLinks
 rw[<-sumInc n b (λ U G=>num (U3 b G) (P U))]
 have z:(iE (T9 n):Ml)*nu n b*s =
     ∑ _∈universeB n b,iE (T9 n)*coin b*s:=by
   rw[<-μeq,sum_const,aD]
   ring
 rw[z]
 refine aE λ U hu=>aM ?_ (mulL
   (a U (O8 hu).2) (ak (V2 _) (coinPos b).le))
 rw[mul_sum]
 have u (G:T9 n) :
     num (U3 b G) (P U)=∑ V∈universeB n b with P U V,if V∈U3 b G then (1:Ml) else 0:=by
   rw[num,jM]
   congr 2
   ext V
   simp only[ac]
   have t:=@famSub n b G V
   tauto
 simp_rw[u]
 rw[fE]
 refine aE λ V hv=>?_
 rw[jM,<-pairCard hu (O6 hv).1]
 exact gN (congrArg (λ s:Mn (T9 n)=>(s.card:Ml)) (by ext;simp))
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
lemma wtSmall (a:l<=1):condWt b l=coin b:=by
 have:l.choose 2=0:=Nat.choose_eq_zero_of_lt (by omega)
 simp[condWt,d,this]
lemma rowAll (h:U4 n b x)(hx:x<=996/1000)(U:U0 n)(hu:U.card=b) :
   (∑ V∈universeB n b,condWt b (V∩U).card)<=nu n b+2:=by
 have y:tailB n b<=1:=by
   have p:0<=tailB n b:=by unfold tailB U6;positivity
   linarith only[tailSmall h hx,mulR (nuSize h).2.2.2.2.1 p]
 have z:(∑ V∈universeB n b,condWt b (V∩U).card) <=
     ∑ V∈universeB n b,(coin b+(if V=U then 1 else 0) +
       (if linked U V then condWt b (V∩U).card else 0)):=by
   apply aE
   intro V _
   by_cases e:V=U
   · subst V
     have m:condWt b b=1:=by
       rw[condWt,coin,<-hN (by norm_num:(0:Ml)<2),neg_add_cancel,rpow_zero]
     simpa[linked,hu,m] using (coinPos b).le
   rw[bA e,hO]
   split
   · exact ej (coinPos b).le
   next l=>
     have u:(V∩U).card<=1:=by by_contra! q;exact l ⟨e,q⟩
     rw[wtSmall u,hO]
 have i:U∈universeB n b:=O9 ⟨bT _,hu⟩
 rw[aH,aH,sum_const,aD,μeq,
   sum_ite_eq' _ U (λ _=>(1:Ml)),aZ i,<-bv] at z
 linarith only[z,layerSum h hx hu,y]
lemma variance (h:U4 n b x)(hx:x<=996/1000):VarOK n b:=by
 have a:=overPairs (b:=b) (λ _ _:U0 n=>True) (s:=nu n b+2)
   (λ U hu=>by simpa using rowAll h hx U hu)
 have e (H:U2 n):countLinks (λ _ _=>True) H=(H.card:Ml)^2:=by
   simp[countLinks,num,sq]
 simp_rw[e] at a
 unfold VarOK
 simp only[sub_sq,aH,bC,sum_const,aD,card_univ,
   <-sum_mul,<-mul_sum,meanCount]
 linarith only[a]
def nextBlock (b:ℕ) (P:Fam n):=
 (universeB n b).filter fun V=>V∉P∧Disjoint (pairs V) (inside P) ∧
   1<=(V∩unionV P).card
def clump (n b:ℕ):ℕ->Finset (Fam n)
| 0=>(universeB n b).image fun U=>{U}
| j+1=>(clump n b j).biUnion fun P=>(nextBlock b P).image fun V=>insert V P
lemma clumpInfo (j:Mm)(P:U2 n)(p:P∈clump n b j) :
   P⊆universeB n b∧P.card=j+1∧fair (U8 P)=coin b^(j+1):=by
 induction j generalizing P with
 | zero=>
   rw[clump] at p
   obtain⟨V,v,rfl⟩:=Q0 p
   simp[v,U8,coinEq (O8 v).2]
 | succ j ih=>
   rw[clump] at p
   obtain⟨D,d',u⟩:=Q8 p
   obtain⟨V,v,rfl⟩:=Q0 u
   obtain⟨q,z,r,_⟩:=O6 v
   obtain⟨t,a,g⟩:=ih D d'
   refine⟨iH q t,by rw[dR z,a],?_⟩
   have l:U8 (insert V D)=U7 V∪U8 D:=by simp[U8]
   rw[l,iK,<-g,coinEq (O8 q).2]
   unfold fair V6
   rw[card_union_of_disjoint r,pow_add]
   ring
lemma stepSize (h:U4 n b x){P:U2 n}(pc:P.card<=1100)(ps:P⊆universeB n b) :
   ((nextBlock b P).card:Ml)<=(universeB n b).card*U6 n (-999/1000):=by
 have t:(U9 P).card<=1100*b:=by
   refine ek.trans ?_
   have i:∑ V∈P,V.card=P.card*b:=by
     rw[<-smul_eq_mul,<-sum_const]
     exact aX rfl λ V hv=>(O8 (ps hv)).2
   exact i.le.trans (lM _ pc)
 have u:=(aB (α:=Ml)).mpr t
 push_cast at u
 have hn:1<=n:=by exact_mod_cast (show(1:Ml)<=n by linarith only[(nuSize h).1])
 have l:=L40_s3 (R:=univ) (t:=b) (U9 P) (l:=1) (by rw[bB];exact hn)
   (show 0<=U6 n (-999/1000) by unfold U6;positivity) (by
     rw[bB]
     exact(mulR u (V2 b)).trans
       (boundD h (by have:=(nuSize h).2.1;omega)))
 rw[jM,jO] at l
 exact aM (P3 (aC λ V hv=>
   O7 ⟨(O6 hv).1,(O6 hv).2.2.2⟩)) l
lemma clumpCount (h:U4 n b x)(hx:x<=996/1000)(j:Mm)(j':j<=1100) :
   (clump n b j).card*coin b^(j+1)<=nu n b*U6 n (-3/1000)^j:=by
 have np:0 < (n:Ml):=by linarith only[(nuSize h).1]
 have e:nu n b*U6 n (-999/1000)<=U6 n (-3/1000):=by
   rw[h.mean]
   unfold U6
   rw[<-hN np]
   exact expInc (by linarith only[(nuSize h).1]) (by linarith)
 induction j with
 | zero=>
   rw[clump,pow_zero,mul_one,jO,<-μeq]
   exact mulR (P3 iX) (coinPos b).le
 | succ j ih=>
   have u:((clump n b (j+1)).card:Ml) <=
       (clump n b j).card*((universeB n b).card*U6 n (-999/1000)):=by
     rw[clump,<-aD,<-sum_const]
     refine aM (P3 ek) ?_
     rw[fu]
     refine aE λ P hp=>?_
     obtain⟨q,v,_⟩:=clumpInfo j P hp
     exact(P3 iX).trans (stepSize h (by omega) q)
   have d':=(coinPos b).le
   refine(mulR u (iL d' _)).trans ?_
   have l:=bk (ih (by omega)) e (by unfold nu U6;positivity) (by unfold nu U6;positivity)
   rw[iK _ (j+1),iK (U6 n (-3/1000))]
   rw[<-μeq] at l ⊢
   linarith only[l]
def longChain (b j:ℕ) (H:Fam n):=∃ P∈clump n b j,P⊆H
lemma clumpProb (j:Mm)(je:j=400)(h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>longChain b j (U3 b G))<=1/10000:=by
 let s:=clump n b j
 have e:(s.card:Ml)*coin b^(j+1)<=1/10000:=by
   refine aM (clumpCount h hx _ (by omega)) ?_
   rw[h.mean]
   have np:0 < (n:Ml):=by linarith only[(nuSize h).1]
   unfold U6
   rw[<-rpow_mul_natCast np.le,<-hN np]
   apply(fD (by positivity) (by norm_num)).mp
   rw[eX np,eZ,log_inv]
   rw[show(j:Ml)=400 by exact_mod_cast je]
   linarith only[mulR hx (show 0<=log n by linarith[h.big]),
     h.big,log_le_self (by norm_num:(0:Ml)<=10000)]
 let t:=λ P:U2 n=>(allG n).filter λ G=>V3 G P
 have sub:(univ.filter λ G:T9 n=>longChain b j (U3 b G))⊆s.biUnion t:=by
   intro G hg
   obtain⟨P,hp,u⟩:=(O6 hg).2
   exact Q9 ⟨P,hp,O7 ⟨hR _,λ V hv=>
     (O6 (u hv)).2.2⟩⟩
 apply(bW (by positivity:(0:Ml)< iE (T9 n))).mpr
 refine aM (P3 ((aC sub).trans ek)) ?_
 rw[fu]
 have g:(∑ P∈s,((t P).card:Ml)) =
     ∑ _∈s,iE (T9 n)*coin b^(j+1):=
   aX rfl λ P hp=>by unfold t;rw[forcedCard,(clumpInfo _ P hp).2.2]
 rw[g,sum_const,aD]
 linarith only[mulR e (V2 (iE (T9 n)))]
lemma outside {P:U2 n}(u:U∈P)(z:P.card < (component H U).card) :
   ∃ V∈H,V∉P∧1<=(V∩U9 P).card:=by
 by_contra! e
 have a:component H U⊆P:=by
   intro V hv
   have g:=(O6 hv).2
   clear hv
   induction g with
   | refl=>exact u
   | @tail V W t r ih=>
     by_contra l
     obtain⟨_,w,y⟩:=r
     have d':Disjoint W (U9 P):=aQ.mpr
       (gx.mp (by have:=e W w l;omega))
     exact y (d'.mono_right (gQ id ih)).symm
 exact z.not_ge (aC a)
def Separate (H:Fam n):=∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
lemma foundClump (m:Mm)(me:m=400)(a:H⊆universeB n b)(d':Separate H)(u:U∈H)
   (z:1100 < (component H U).card):longChain b m H:=by
 have s (j:Mm) (hj:j<=400):∃ P∈clump n b j,U∈P∧P⊆H:=by
   induction j with
   | zero=>
     rw[clump]
     exact⟨{U},Q1 ⟨U,a u,rfl⟩,jy _,S6 u⟩
   | succ j ih=>
     obtain⟨P,p,t,r⟩:=ih (by omega)
     have l:=(clumpInfo _ _ p).2.1
     obtain⟨V,v,y,w⟩:=outside (H:=H) t (by omega)
     have m:Disjoint (U7 V) (U8 P):=by
       apply Q7
       intro D hd he
       obtain⟨C,g,f⟩:=Q8 he
       have eq:=(O8 hd).2
       have c:=aC (subset_inter (O8 hd).1 (O8 f).1)
       have:=d' V v C (r g) (λ e=>y (e.symm ▸ g))
       omega
     rw[clump]
     exact⟨insert V P,Q9 ⟨P,p,Q1
       ⟨V,O7 ⟨a v,y,m,w⟩,rfl⟩⟩,mem_insert_of_mem t,iH v r⟩
 obtain⟨P,p,_,q⟩:=s m me.le
 exact⟨P,p,q⟩
lemma rare (P:T9 n->Prop)(Z:T9 n->Ml)(t:Ml)(ht:0 < t)
   (pos:∀ G,0<=Z G) (s:∀ G,P G->t<=Z G)
   (u:(∑ G,Z G)<=iE (T9 n)*t/1000):pr n P<=1/1000:=by
 have e:num univ P*t<=∑ G,Z G:=by
   rw[L7,sum_mul]
   apply aE
   intro G _
   split
   · rw[one_mul];apply s;assumption
   rw[eL];apply pos
 apply(bW (by positivity:(0:Ml)< iE (T9 n))).mpr
 exact cancelR (e.trans (by linarith only[u])) ht
lemma linksNonneg (P:U0 n->U0 n->Prop)(H:U2 n):0<=countLinks P H:=
 sum_nonneg λ _ _=>V2 _
lemma linksOne {P:U0 n->U0 n->Prop}(u:U∈H){V}(v:V∈H)
   (p:P U V):1<=countLinks P H:=by
 refine aM ?_ (gD (f:=λ W=>num H (P W))
   (λ _ _=>V2 _) u)
 exact mR.mpr (P9 ⟨V,O7 ⟨v,p⟩⟩)
lemma smallLinks (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>¬ Separate (U3 b G))<=1/1000:=by
 apply rare _ (λ G=>countLinks linked (U3 b G)) 1 (by norm_num) (λ _=>linksNonneg _ _)
 · intro G q
   unfold Separate at q
   push Not at q
   obtain⟨V,v,U,u,e,z⟩:=q
   exact linksOne u v ⟨e,z⟩
 refine(overPairs _ (λ U hu=>layerSum h hx hu)).trans ?_
 rw[aT]
 linarith only[mulL (tailSmall h hx)
   (V2 (iE (T9 n))),V2 (α:=Ml) (iE (T9 n))]
lemma typicalCount (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>2*nu n b < ((U3 b G).card:Ml))<=1/1000:=by
 have nn:=(nuSize h).1
 have m:2000<=nu n b:=by
   have a:U5 n<=nu n b:=by
     rw[h.mean]
     exact expInc (by linarith) (by linarith only[h.lo])
   linarith only[a,h.big,h.small.2.2.1]
 refine rare _ (λ G=>(((U3 b G).card:Ml)-nu n b)^2)
   ((nu n b)^2) (by exact jE (by linarith) _)
   (λ _=>bH _) ?_ ((variance h hx).trans ?_)
 · intro G g
   exact powL (by linarith) (by linarith) _
 linarith only[mulL (show 2000*nu n b<=(nu n b)^2 by nlinarith)
   (V2 (iE (T9 n)))]
def shareOne (U V:Block n):=(V∩U).card=1
lemma manyTouch (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>Separate (U3 b G)∧nu n b*U6 n (-2/1000) <
     num (U3 b G) (λ U=>1 < (component (U3 b G) U).card))<=1/1000:=by
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have m:0 < nu n b:=by linarith only[(nuSize h).2.2.2.2.1]
 refine rare _ (λ G=>countLinks shareOne (U3 b G)) (nu n b*U6 n (-2/1000))
   (mul_pos m (jX np _)) (λ _=>linksNonneg _ _) ?_ ?_
 · rintro G ⟨s,u⟩
   refine u.le.trans ?_
   let H:=U3 b G
   rw[L7]
   apply aE
   intro U hu
   split
   · next a=>
       obtain⟨V,v,e,g⟩:=outside (H:=H) (jy U) (by rwa[gj])
       have w:V≠U:=λ p=>e (eg.mpr p)
       have z:=s V v U hu w
       simp[U9] at g
       exact mR.mpr (P9 ⟨V,O7 ⟨v,le_antisymm z (P9 g)⟩⟩)
   exact V2 _
 have t:nu n b*U6 n (-999/1000)<=U6 n (-2/1000)/1000:=by
   have a:nu n b*U6 n (-999/1000)*U5 n<=U6 n (-2/1000):=by
     rw[h.mean]
     unfold U5 U6
     rw[<-hN np,<-hN np]
     exact expInc (by linarith) (by linarith)
   linarith only[a,mulL h.small.2.2.2
     (show 0<=nu n b*U6 n (-999/1000) by unfold U6;positivity)]
 refine aM (overPairs (b:=b) shareOne (s:=U6 n (-2/1000)/1000) ?_) (by apply gN;ring)
 intro U hu
 have e:=layerLo h hu (show 1<=b by have:=(nuSize h).2.1;omega)
 rw[jO] at e
 rw[<-μeq] at t
 refine aM ?_ t
 have y:(∑ V∈universeB n b with shareOne U V,condWt b (V∩U).card) =
     ∑ _∈layer U b 1,coin b:=by
   apply aX (by ext V;rw[ac,layer,ac];rfl)
   intro V hv
   have e:(V∩U).card=1:=(O6 hv).2
   exact wtSmall e.le
 rw[y,sum_const,aD]
 linarith only[mulR e (coinPos b).le]
lemma typicalPr (j:Mm)(je:j=400)(h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>¬ typical n b (U3 b G))<=1/80:=by
 let A:=λ G:T9 n=>2*nu n b < ((U3 b G).card:Ml)
 let B:=λ G:T9 n=>¬ Separate (U3 b G)
 let C:=λ G:T9 n=>longChain b j (U3 b G)
 let D:=λ G:T9 n=>Separate (U3 b G)∧nu n b*U6 n (-2/1000) <
   num (U3 b G) (λ U=>1 < (component (U3 b G) U).card)
 refine aM (b:=pr n (λ G=>(A G∨B G)∨(C G∨D G))) (prMono ?_) ?_
 · intro G g
   by_contra m
   obtain⟨v,w⟩:=not_or.mp m
   obtain⟨a,s⟩:=not_or.mp v
   obtain⟨c,d'⟩:=not_or.mp w
   have t:Separate (U3 b G):=not_not.mp s
   apply g
   refine⟨⟨le_of_not_gt a,λ U u=>⟨(O6 u).2.1,?_⟩,t⟩,?_⟩
   · exact le_of_not_gt λ w=>c (foundClump j je (famSub b G) t u w)
   exact le_of_not_gt λ w=>d' ⟨t,w⟩
 exact(unionPr _ _).trans ((add_le_add
   ((unionPr A B).trans (add_le_add (typicalCount h hx) (smallLinks h hx)))
   ((unionPr C D).trans (add_le_add (clumpProb j je h hx) (manyTouch h hx)))).trans (by norm_num))
end
section
open Real
variable {k b:ℕ} {x:ℝ}
def cell (f:Fin n->Fin k) (i:Fin k):=univ.filter fun v=>f v=i
def partsOf (f:Fin n->Fin k):=univ.image (cell f)
lemma optColor (G:T9 n):G.Colorable (chi G):=by
 have a:G.Colorable n:=⟨SimpleGraph.Coloring.mk id (λ e=>e.ne)⟩
 exact SimpleGraph.colorable_chromaticNumber a
lemma chiPos (G:T9 n)(hn:0 < n):0 < chi G:=by
 obtain⟨f⟩:=optColor G
 have t:=(f ⟨0,hn⟩).isLt
 omega
lemma onto {G:T9 n}(e:chi G=k)(f:G.Coloring (Fin k))(i:Fin k) :
   ∃ v,f v=i:=by
 let R:=univ.image (λ v=>f v)
 have d:k<=R.card:=by
   let c:=λ v=>(⟨f v,hS (λ u=>f u) (hR v)⟩:R)
   have a:G.Colorable R.card:=by
     refine⟨SimpleGraph.Coloring.mk (λ v=>R.equivFin (c v)) ?_⟩
     intro v w h eq
     exact f.valid h (congrArg Subtype.val (R.equivFin.injective eq))
   exact e.symm.le.trans (ENat.toNat_le_of_le_natCast a.chromaticNumber_le)
 have g:R=univ:=aL (bT _) (by rwa[bB])
 obtain⟨v,_,d'⟩:=Q0 (show i∈R by rw[g];exact hR _)
 exact⟨v,d'⟩
lemma manyColors (G:T9 n)(e:chi G=k) :
   k.factorial<=(univ.filter λ f:Fin n->Fin k=>V3 G (partsOf f)).card:=by
 obtain⟨f⟩:=(show G.Colorable k by rw[<-e];exact optColor G)
 rw[show k.factorial=(univ:Mn (Equiv.Perm (Fin k))).card by simp[Fintype.card_perm]]
 refine lI (λ σ v=>σ (f v)) ?_ ?_
 · intro σ _
   refine O7 ⟨hR _,?_⟩
   intro U hu v hv w hw h
   obtain⟨i,_,rfl⟩:=Q0 hu
   exact f.valid h (σ.injective ((O6 hv).2.trans (O6 hw).2.symm))
 intro σ _ τ _ eq
 apply Equiv.ext
 intro i
 obtain⟨v,rfl⟩:=onto e f i
 exact congrFun eq v
lemma edgesOf (f:Fin n->Fin k)(hk:0 < (k:Ml)) :
   n*((n:Ml)/k-1)/2<=((U8 (partsOf f)).card:Ml):=by
 let r:=λ i=>((cell f i).card:Ml)
 have q:∑ i,r i=(n:Ml):=by
   unfold r cell
   have p:lX f (↑(univ:Mn (Fin n))) (↑(univ:Mn (Fin k))):=
     λ _ _=>hR _
   rw[<-fu,<-card_eq_sum_card_fiberwise p,bB]
 have e:U8 (partsOf f)=univ.biUnion (λ i=>U7 (cell f i)):=by
   ext D
   simp[U8,partsOf]
 have u:((univ:Mn (Fin k)):Set (Fin k)).PairwiseDisjoint (λ i=>U7 (cell f i)):=by
   intro i _ j _ ij
   apply Q7
   intro D hi hj
   obtain⟨s,d'⟩:=O8 hi
   obtain⟨v,hv⟩:=P8 (show 0 < D.card by omega)
   exact ij ((O6 (s hv)).2.symm.trans
     (O6 ((O8 hj).1 hv)).2)
 rw[e,iC u,fu]
 have t:∑ i,((U7 (cell f i)).card:Ml)=((∑ i,r i^2)-n)/2:=by
   rw[<-q,<-bC,lS]
   refine aX rfl λ i _=>?_
   unfold r U7
   rw[aP,cG]
   ring
 rw[t]
 have s:=sum_mul_sq_le_sq_mul_sq univ (λ _=>(1:Ml)) r
 simp only[one_mul,q,one_pow,sum_const,aD,bB,mul_one] at s
 apply cancelL _ hk
 field_simp
 linarith only[s]
lemma colorUpper (n k:Mm)(hk:0 < (k:Ml)) :
   pr n (λ G=>chi G=k)<=exp (n*log k-log (k.factorial:Ml)-n*((n:Ml)/k-1)/2*log 2):=by
 let s:=λ G:T9 n=>((univ.filter λ f:Fin n->Fin k=>V3 G (partsOf f)).card:Ml)
 have u:num univ (λ G:T9 n=>chi G=k)*k.factorial<=∑ G,s G:=by
   rw[L7,sum_mul]
   apply aE
   intro G _
   split
   · next e=>rw[one_mul];exact P3 (manyColors G e)
   rw[eL];exact V2 _
 have eq:∑ G,s G =
     ∑ f:Fin n->Fin k,(((allG n).filter λ G=>V3 G (partsOf f)).card:Ml):=by
   unfold s allG
   simp_rw[<-jM]
   rw[fE]
 rw[eq] at u
 let v:=(n:Ml)*((n:Ml)/k-1)/2*log 2
 have t:num univ (λ G:T9 n=>chi G=k)*k.factorial <=
     ∑ _f:Fin n->Fin k,iE (T9 n)*exp (-v):=by
   refine u.trans (aE λ f _=>?_)
   rw[countExp]
   refine mulL (exp_le_exp.mpr ?_) (V2 _)
   unfold v
   linarith only[mulR (edgesOf f hk) (lA (by norm_num:(1:Ml)<=2))]
 rw[sum_const,aD,card_univ,Fintype.card_fun,kW,kW,
   Nat.cast_pow] at t
 have p:0 < (k.factorial:Ml):=P7 (Nat.factorial_pos _)
 change num univ (λ G:T9 n=>chi G=k)/_<=exp (_-v)
 rw[sub_eq_add_neg _ v,lB,exp_sub,exp_log p,exp_nat_mul,exp_log hk]
 apply(bW (by positivity:(0:Ml)< iE (T9 n))).mpr
 field_simp
 linarith only[t]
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
def Early (n k:ℕ):=0 < k∧g n+1/sqrt (L n) < (n:ℝ)/k
lemma earlyCost (h:U4 n b x)(y:Early n k) :
   pr n (λ G=>chi G=k)<=1/(n:Ml)^2:=by
 obtain⟨rr,s,_,g₁,_,g₃,e,f⟩:=winScale h
 let r:=sqrt (L n)
 have rp:0 < r:=by unfold r;linarith
 have np:0 < (n:Ml):=by linarith only[(nuSize h).1]
 have kp:=(P7 y.1:(0:Ml)<k)
 let a:=(n:Ml)/k
 have l:=(largeScale h.big).1
 have z:g n+1/r < a:=y.2
 have m:L n<=a:=by linarith only[g₁,z,one_div_pos.mpr rp]
 have ap:0 < a:=by linarith
 have lp:0 < L n:=by linarith
 have p:=cX (show 0 < 2*L n/a by positivity)
 rw[ko (by linarith) ap.ne'] at p
 have q:r*(log (2*L n)-log a)<=1/1000:=by
   refine(mulL p rp.le).trans ?_
   rw[mB,<-hJ,sub_le_iff_le_add]
   apply(bW ap).mpr
   unfold r at *
   linarith only[s,m,mulL
     (show 2*L n<=a+sqrt (L n)/1000 by linarith only[g₃,z,one_div_pos.mpr rp]) rp.le]
 have c:r*(log k-a*log 2/2)<=-1/4:=by
   have t:=(div_lt_iff₀ rp).mp (show 1/r < a-g n by linarith)
   have d:log a=log n-log k:=ko np.ne' kp.ne'
   linarith only[q,congrArg (λ u=>r*u) d,congrArg (λ u=>r*u) e,
     mulR t.le (show 0<=log 2 by linarith only[gG]),
     gG]
 have z₁:100*r<=a:=by unfold r;nlinarith only[rr,s,m]
 have k₁:100*r*k<=n:=(dC kp).mp z₁
 have k₂:2*(k:Ml)<=n:=(dC kp).mp (by linarith:(2:Ml)<=(n:Ml)/k)
 have dn:100*r*log n<=n:=by
   have rl:r<=L n:=by unfold r;nlinarith only[s,rr]
   have kl:log n<=L n:=by nlinarith only[e,s,rr,hI,lp,(largeScale h.big).2.2.2.2]
   have g':=bk rl kl (show 0<=log n by linarith[h.big]) lp.le
   linarith only[g',f,powR (show 1<=L n by linarith) (by decide:2<=3),
     bH (L n)]
 refine(colorUpper n k kp).trans ?_
 rw[eZ,<-exp_log (jE np 2),<-nh,exp_le_exp,hL]
 push_cast
 apply cancelL _ rp
 have t:a*k=(n:Ml):=bI _ kp.ne'
 change r*((n:Ml)*log k-log (k.factorial:Ml)-n*(a-1)/2*log 2)<=_
 linarith only[mulL (facLog y.1).1 rp.le,dn,k₁,k₂,
   mulL c (show 0<=(n:Ml)-k by linarith),congrArg (λ u=>r*u*log 2) t,
   V2 (α:=Ml) k]
lemma coverPr {α:Type}(t:Mn α)(P:T9 n->Prop)(f:α->T9 n->Prop)
   (h:∀ G,P G->∃ i∈t,f i G) :
   pr n P<=∑ i∈t,pr n (f i):=by
 have s:univ.filter P⊆t.biUnion λ i=>univ.filter (f i):=by
   intro G hg
   obtain⟨i,hi,e⟩:=h G (O6 hg).2
   exact Q9 ⟨i,hi,O7 ⟨hR _,e⟩⟩
 unfold pr
 rw[<-lS,<-fu]
 exact div_le_div_of_nonneg_right (P3 ((aC s).trans ek))
   (by positivity)
lemma earlyPr (h:U4 n b x):pr n (λ G=>Early n (chi G))<=1/100:=by
 let t:=(range n).filter (Early n)
 refine aM (coverPr t _ (λ k G=>chi G=k) ?_) ?_
 · intro G a
   have p:0 < (chi G:Ml):=P7 a.1
   have l:(chi G:Ml) < n:=by
     have u:=(winScale h).2.2.2.1
     have d':=(largeScale h.big).1
     have z:1 < (n:Ml)/chi G:=by linarith[a.2,show 0<=1/sqrt (L n) by positivity]
     simpa using (lt_div_iff₀ p).mp z
   exact⟨chi G,O7 ⟨S4 (Nat.cast_lt.mp l),a⟩,rfl⟩
 refine aM (b:=∑ _∈t,1/(n:Ml)^2) (aE λ i hi=>
   earlyCost h (O6 hi).2) ?_
 rw[sum_const,aD]
 have a:(t.card:Ml)<=n:=P3 ((aC (aJ _ _)).trans_eq
   (card_range n))
 have y:100<=(n:Ml):=by linarith only[h.big,(largeScale h.big).2.2.2.1]
 have np:0 < (n:Ml):=by linarith
 field_simp
 nlinarith only[a,y]
lemma upperK (h:U4 n b x) :
   ∃ k,Win n k∧(n:Ml)/k<=g n-1/(2*sqrt (L n)):=by
 let r:=sqrt (L n)
 let a:=g n-1/(2*r)
 let k:=⌈(n:Ml)/a⌉₊
 obtain⟨l,y,_,u,d',_,_,s⟩:=winScale h
 have rl:10^8<=r:=l
 have w:=(largeScale h.big).1
 have np:0 < (n:Ml):=by linarith only[(nuSize h).1]
 have rp:0 < r:=by linarith
 have p:0 < 1/(2*r):=by positivity
 have e:1/r=2*(1/(2*r)):=by ring
 have v:=bV (show(0:Ml)<10^8 by norm_num) rl
 have t:2<=g n-1/r:=by linarith
 have ap:0 < a:=by unfold a;linarith
 have au:a<=2*L n:=by unfold a;linarith
 have lo:(n:Ml)<=(k:Ml)*a:=(bW ap).mp (Nat.le_ceil _)
 have hi:(k:Ml)*a < n+a:=by
   have z:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (kL np ap).le) ap
   rwa[add_mul,bI _ ap.ne',one_mul] at z
 have ls:2*r*a^2<=n:=by
   have lr:r<=L n:=by unfold r;nlinarith only[l,y]
   have q:=bk lr (powL ap.le au 2) (bH a) (by linarith)
   linarith only[q,s,show 0<=L n^3 by positivity]
 have z:a<=(k:Ml)*(1/(2*r)):=by
   rw[<-hJ,mul_one,dC (by positivity)]
   apply cancelR _ ap
   linarith only[ls,lo]
 have kk:(2:Ml)<=k:=by
   have al:1<=a:=by unfold a;linarith
   linarith only[z,al,mulL (show 1/(2*r)<=1/2 by linarith) (V2 k)]
 have kp:0 < (k:Ml):=by linarith
 have m:g n-1/r<=(n:Ml)/k:=by
   apply(dC kp).mpr
   unfold a at hi z
   linarith only[hi,z,congrArg (λ t=>(k:Ml)*t) e]
 have a':(n:Ml)/k<=a:=(bW kp).mpr (by linarith)
 have kn:(k:Ml)<=n:=by linarith only[(dC kp).mp (show 1<=(n:Ml)/k by linarith)]
 refine⟨k,⟨by exact_mod_cast kk,by exact_mod_cast kn,abs_le.mpr ?_⟩,a'⟩
 change -(1/r)<=(n:Ml)/k-g n∧(n:Ml)/k-g n<=1/r
 unfold a at a'
 constructor <;> linarith
lemma baseS {c:Mm}(s:Stats n n k c)(kn:k<=n) :
   let a:=(n:Ml)/k
   k*((a-1)*(log n-log c-a*log 2/2)-23*log c)<=S n k c:=by
 intro a
 let z:=zeta n k c
 have kp:=s.kp
 have cp:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith[s.big])
 have lo:(c:Ml)-3<=a:=s.low
 have hi:a<=(c:Ml)-1:=s.high
 obtain⟨hz,y⟩:=saddleExists s.big s.low s.high
 have zl:c*log 2-6*log c<=log z:=(zLower s.big hz (lo.trans_eq y.symm)).1
 have q:=log_nonpos (probPos cp hz c).le (probMax hz (mem_Icc.mpr ⟨cp,le_rfl⟩))
 rw[logDist cp hz,d,cG] at q
 change (c:Ml)*log z-_-_-log (Hpoly c z)<=0 at q
 have f:=(facLog cp).2
 have lc:=logc s.big
 have m:(a-1)*(log n-log c-a*log 2/2)-23*log c <=
     a*log n-a-log k+1+log (Hpoly c z)-a*log z:=by
   have cl:0<=(c:Ml)-a:=by linarith
   have d':=mulL zl cl
   have t:=mulR (show(c:Ml)-a<=3 by linarith) (show 0<=log c by linarith)
   have w:=ak (bH ((c:Ml)-a)) (show 0<=log 2 by linarith only[gG])
   linarith only[q,f,d',t,w,cl,ak cl
     (show 0<=log 2 by linarith only[gG]),gL kp (P3 kn)]
 have e:(k:Ml)*a=n:=gZ _ kp.ne'
 change _<=n*log n-n-k*log k+k+k*log (Hpoly c z)-n*log z
 refine(mulL m kp.le).trans ?_
 simp only[eV,mB,<-aT,e,mul_one]
 exact le_rfl
lemma upperS (h:U4 n b x)(w:Win n k)
   (q:(n:Ml)/k<=g n-1/(2*sqrt (L n))) :
   k<=S n k (b-1)∧0<=Dscore n n k (b-1):=by
 have a':AtWindow n k:=⟨k,le_rfl,by omega,w⟩
 have ps:Params n n k (b-1):=by
   simpa using dropParams (M:=n) (j:=0) h a' (by simp) (by simp;positivity)
     (by simp)
 let c:=b-1
 have st:Stats n n k c:=stats h.big ps
 let a:=(n:Ml)/k
 let r:=sqrt (L n)
 have hi:a<=(c:Ml)-1:=st.high
 have lo:(c:Ml)-3<=a:=st.low
 obtain⟨l,s,y,_,d',_,e,_⟩:=winScale h
 have rl:10^8<=r:=l
 have cp:0 < (c:Ml):=by linarith only[st.big]
 have p:0 < L n:=by linarith only[st.far]
 have bc:(c:Ml)<=2*L n:=by
   have hb:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
   rw[show(c:Ml)=(b:Ml)-1 by unfold c;rw[gX hb,kj]]
   linarith only[d',h.gap.2]
 have le:=gL cp bc
 have cl:log c<=r/1000:=by
   rw[fj (by norm_num) p.ne'] at le
   unfold r
   linarith only[le,y,l,hI]
 have ap:L n/2<=a-1:=by linarith only[lo,st.large,st.far]
 have d₁:1/10<=r*(log n-log c-a*log 2/2):=by
   have rp:0 < r:=by linarith
   have t:=(bW (by positivity:0 < 2*r)).mp (show 1/(2*r)<=g n-a by
     unfold a r;linarith only[q])
   have z:=mulR t (show 0<=log 2 by linarith only[gG])
   linarith only[z,mulL le rp.le,congrArg (λ u=>r*u) e,gG]
 have m:1<=(a-1)*(log n-log c-a*log 2/2)-23*log c:=by
   have t:=bk ap d₁ (by norm_num) (by linarith)
   apply cancelL _ (by linarith:0 < r)
   have y:r^2=L n:=s
   nlinarith only[t,y,rl,mulL cl (by linarith:0<=r)]
 have g:(k:Ml)<=S n k c:=by
   simpa only[mul_one] using (mulL m st.kp.le).trans (baseS st w.2.1)
 refine⟨g,sub_nonneg.mpr (aM ?_ g)⟩
 have m₁:=(nuSize h).2.2.2.2.2.2
 have tn:=h.small.2.2.2
 have u:2*U5 n^2<=nu n b:=by
   refine aM (b:=U5 n^3) ?_ ?_
   · nlinarith only[mulR (show 2<=U5 n by linarith) (bH (U5 n))]
   rw[tiny_pow,h.mean]
   exact expInc (by linarith only[(nuSize h).1]) (by push_cast;linarith only[h.lo])
 have v:(n:Ml)<=nu n c:=by
   have pt:0 < U5 n:=by linarith
   apply cancelL _ (by positivity:0 < 2*U5 n^2)
   unfold c
   linarith only[m₁,mulR u (V2 n)]
 have pos:0 < nu n c:=st.mp.trans_le v
 have co:1<=c:=by exact_mod_cast (show(1:Ml)<=c by linarith only[st.big])
 have hz:=(saddleExists st.big st.low st.high).1
 have a:topCount n k c<=k:=eT st.kp.le (probMax hz (mem_Icc.mpr ⟨co,le_rfl⟩))
 have b':=powL (show 0<=topCount n k c from ak st.kp.le (probPos co hz _).le) a 2
 apply(bW (by positivity:0 < 2*nu n c)).mpr
 linarith only[b',mulL
   ((P3 w.2.1).trans v) st.kp.le,bH (k:Ml)]
lemma scoreTop (h:U4 n b x)(w:Win n k)
   (q:(n:Ml)/k<=g n-1/(2*sqrt (L n))) (H:U2 n):0<=score b x k H:=by
 obtain⟨a,z⟩:=upperS h w q
 unfold score
 split
 · have u:0∈maxSet H:=by
     refine O7 ⟨S4 (by omega),∅,?_⟩
     simp[matchings,disj]
   refine aM ?_ (valUpper (H:=H) (J:=H) (i:=0) u le_rfl b k)
   simp only[ei,Nat.sub_zero]
   exact add_nonneg z (lA (mR.mpr (P9 (O6 u).2)))
 apply lA
 have u:∅∈packs b H (frac (x-1)):=by
   refine O7 ⟨R9 (empty_subset _),by simp[disj],?_⟩
   have l:0<=frac (x-1):=by unfold frac;positivity
   simpa[U9] using ak l (V2 n)
 refine aM ?_ (gD (f:=λ P=>exp (logWt b k P)) (λ _ _=>(iB _).le) u)
 apply one_le_exp_iff.mpr
 simpa[logWt,V0,U9] using (V2 (α:=Ml) k).trans a
def Low:=Reg fun n b x=>
 pr n (fun G=>Win n (chi G)∧score b x (chi G) (family b G) < -threshold n x)<=1/25
lemma clipped:Low->Clipped:=by
 intro a
 filter_upwards[a] with n t
 intro b x h
 obtain⟨k,w,q⟩:=upperK h
 refine⟨k,aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (earlyPr h) (t b x h)).trans
   (by norm_num)))⟩
 intro G m
 by_cases e:Early n (chi G)
 · exact Or.inl e
 right
 unfold Noise at m
 have np:(0:Ml) < n:=by linarith only[(nuSize h).1]
 have p:=chiPos G (P6 np)
 rcases jC (chi G) k with u|u
 · rw[min_eq_left u] at m
   have cp:=(P7 p:(0:Ml)<chi G)
   have v:(n:Ml)/chi G<=g n+1/sqrt (L n):=le_of_not_gt λ v=>e ⟨p,v⟩
   have r:2<=chi G:=by
     by_contra! z
     rw[show chi G=1 by omega,kj,div_one] at v
     obtain⟨l,_,_,_,d',_,_,_⟩:=winScale h
     linarith only[v,d',bV (by norm_num:(0:Ml)<10^8) l,
       (largeScale h.big).2.1,(largeScale h.big).2.2.2.1,h.big]
   have f:Win n (chi G):=by
     refine⟨r,u.trans w.2.1,abs_le.mpr ⟨?_,by linarith⟩⟩
     linarith only[(abs_le.mp w.2.2).1,div_le_div_of_nonneg_left np.le cp (P3 u)]
   exact⟨f,m.resolve_left (not_not.mpr f)⟩
 rw[mM u] at m
 have v:=scoreTop h w q (U3 b G)
 have g:0<=threshold n x:=by unfold threshold thinT bigT U6;split <;> positivity
 exact False.elim ((m.resolve_left (not_not.mpr w)).not_ge (by linarith))
lemma nextNu (h:U4 n b x){i:Mm}(a:b<=i){y:Ml}(z:nu n i<=U6 n y) :
   nu n (i+1)<=U6 n (y-998/1000):=by
 have e:nu n (i+1)*((i:Ml)+1)*V6 i=nu n i*((n-i:Mm):Ml):=by
   have t:=congrArg (Nat.cast:Mm->Ml) (fX n i)
   rw[ku,ku,nB] at t
   have d':-d (i+1)+(i:Ml)=-d i:=by
     unfold d
     rw[cG,cG,nB]
     ring
   unfold nu V6
   rw[<-fH,show ∀ a b c e:Ml,a*b*c*e=a*c*(b*e) by intros;ring,
     <-hN (by norm_num:(0:Ml)<2),d',t]
   ring
 have p:0 < (n:Ml):=by linarith only[(nuSize h).1]
 have q:nu n (i+1)*V6 i<=U6 n y*n:=by
   refine aM ?_ (bk z (P3 (cJ n i))
     (V2 _) (by unfold U6;positivity))
   linarith only[e,ak (show 0<=nu n (i+1)*V6 i by unfold nu V6;positivity)
     (V2 (α:=Ml) i)]
 have v:(n:Ml)^2<=U5 n^2*V6 i:=by
   have g:=(nuSize h).2.2.2.2.2.1
   have l:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
   have u:V6 b=2*V6 (b-1):=by
     unfold V6
     rw[<-pow_succ',Nat.sub_add_cancel l]
   refine aM ?_ (mulL
     (show V6 b<=V6 i by exact powR (by norm_num) a) (bH (U5 n)))
   rw[u]
   linarith only[g]
 apply cancelR _ (jE p 2)
 refine(mulL v (by unfold nu;positivity:0<=nu n (i+1))).trans ?_
 rw[dZ]
 refine(mulL q (bH (U5 n))).trans ?_
 rw[tiny_pow]
 unfold U6
 rw[<-rpow_add_one p.ne',<-hN p,<-fH,<-hN p]
 push_cast
 exact gN (by ring_nf)
lemma sizeTail {i:Mm}{s:Ml}(p:0 < s)(h:1000*nu n i<=s) :
   pr n (λ G=>s<=((U3 i G).card:Ml))<=1/1000:=by
 refine rare _ (λ G=>((U3 i G).card:Ml)) s p (λ _=>V2 _)
   (λ _ h=>h) ?_
 rw[meanCount]
 linarith only[mulL h (V2 (iE (T9 n)))]
def Limited (b:ℕ) (x:ℝ) (G:Graph n):=
 ((family b G).card:ℝ)<=powN n (1+(x-1)+1/10000) ∧
 ((family (b+1) G).card:ℝ)<=powN n (53/100) ∧
 family (if x<=996/1000 then b+1 else b+2) G=∅
lemma limitPr (h:U4 n b x):pr n (λ G=>¬ Limited b x G)<=3/1000:=by
 have nn:=(nuSize h).1
 have np:0 < (n:Ml):=by linarith
 have b₁:=nextNu h le_rfl h.mean.le
 have b₂:=nextNu h (mQ _) b₁
 have l:1000<=U6 n (1/10000):=by
   linarith only[(bsmall h).1,h.bL.1,(largeScale h.big).1]
 have t {i:Mm} {z y:Ml} (p:nu n i<=U6 n z) (a:1/10000+z<=y) :
     1000*nu n i<=U6 n y:=by
   refine(bk l p (by unfold nu;positivity) (by linarith)).trans ?_
   unfold U6
   rw[<-hN np]
   exact expInc (by linarith) a
 have m:1000*nu n (if x<=996/1000 then b+1 else b+2)<=1:=by
   rw[show(1:Ml)=U6 n 0 by simp[U6]]
   split
   · exact t b₁ (by linarith)
   exact t b₂ (by linarith only[h.hi])
 have u:=sizeTail (jX np _) (t h.mean.le (by linarith:1/10000+x<=1+(x-1)+1/10000))
 have y:=sizeTail (jX np _) (t b₁ (by linarith only[h.hi] :
   1/10000+(x-998/1000)<=53/100))
 have z:=sizeTail (by norm_num) m
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add u
   ((unionPr _ _).trans (add_le_add y z))).trans (by norm_num)))
 intro G g
 by_contra! q
 apply g
 exact⟨q.1.le,q.2.1.le,gx.mp (by
   have a:=Nat.cast_lt (α:=Ml) |>.mp (show(((U3 (if x<=996/1000 then b+1 else b+2) G).card):Ml) <
     ((1:Mm):Ml) by simpa using q.2.2)
   omega)⟩
lemma extraBound {G:T9 n}(h:U4 n b x)(e:Limited b x G) :
   ((available b (U3 b G)\U3 b G).card:Ml)<=U6 n (53/100):=by
 refine aM (P3 (aC ?_)) e.2.1
 intro U hu
 obtain⟨a,r⟩:=P0 hu
 have z:=availProper (nuSize h).2.1
   (show G∈V5 b (U3 b G) from O7 ⟨hR _,rfl⟩)
 exact O7 ⟨hR _,(O6 ((S1 a).resolve_left r)).2.1,z U a⟩
lemma getParts (G:T9 n) :
   ∃ D:U2 n,disj D∧U9 D=univ∧D.card=chi G∧V3 G D ∧
     ∀ U∈D,1<=U.card:=by
 obtain⟨f⟩:=optColor G
 have w (i:Fin (chi G)):(cell f i).Nonempty:=by
   obtain⟨v,hv⟩:=onto rfl f i
   exact⟨v,O7 ⟨hR _,hv⟩⟩
 refine⟨partsOf f,?_,?_,?_,?_,?_⟩
 · intro U hu V hv d'
   obtain⟨i,_,rfl⟩:=Q0 hu
   obtain⟨j,_,rfl⟩:=Q0 hv
   apply Q7
   intro v a b'
   exact d' (congrArg (cell f) ((O6 a).2.symm.trans (O6 b').2))
 · ext v
   exact iff_of_true (Q9 ⟨cell f (f v),hS _ (hR _),
     O7 ⟨hR _,rfl⟩⟩) (hR _)
 · unfold partsOf
   rw[card_image_of_injective,bB]
   intro i j e
   obtain⟨v,a⟩:=w i
   have b':v∈cell f j:=e ▸ a
   exact(O6 a).2.symm.trans (O6 b').2
 · intro U hu v hv w hw h
   obtain⟨i,_,rfl⟩:=Q0 hu
   exact f.valid h ((O6 hv).2.trans (O6 hw).2.symm)
 intro U hu
 obtain⟨i,_,rfl⟩:=Q0 hu
 exact P9 (w i)
lemma availLarge {G:T9 n}(q:Limited b x G){U:U0 n}
   (u:V4 G U) (z:b<=U.card):U∈available b (U3 b G):=by
 by_cases d':U.card=b
 · exact mem_union_left _ (O7 ⟨hR _,d',u⟩)
 let r:=if x<=996/1000 then b+1 else b+2
 have h:U.card < r:=by
   by_contra! v
   obtain⟨V,t⟩:=powersetCard_nonempty.mpr v
   obtain⟨c,w⟩:=O8 t
   have a:V∈U3 r G:=O7 ⟨hR _,w,
     λ l i k j=>u l (c i) k (c j)⟩
   have e:U3 r G=∅:=q.2.2
   rw[e] at a
   exact notMem_empty _ a
 refine mem_union_right _ (O7 ⟨hR _,?_,?_⟩)
 · unfold r at h
   split at h <;> omega
 intro V t
 obtain⟨c,w⟩:=O8 t
 exact O7 ⟨hR _,w,λ l i k j=>u l (c i) k (c j)⟩
def Finish (b k:ℕ) (G:Graph n):=∃ P⊆available b (family b G),
 disj P∧P.card<=k∧∃ Q∈bins (leftV P) (k-P.card) (b-1),proper G Q
lemma finishOf {G:T9 n}(q:Limited b x G):Finish b (chi G) G:=by
 obtain⟨D,d',a,h,p,s⟩:=getParts G
 let P:=D.filter λ U=>b<=U.card
 have t:P⊆D:=aJ _ _
 have u:D\P⊆D:=aO
 have w (U) (hu:U∈D\P) (V) (hv:V∈P):Disjoint U V:=
   d' (u hu) (t hv) (λ e=>(P0 hu).2 (e.symm ▸ hv))
 refine⟨P,λ U hu=>availLarge q (p U (t hu)) (O6 hu).2,
   λ _ hu _ hv=>d' (t hu) (t hv),(aC t).trans_eq h,D\P,?_,
   λ V hv=>p V (u hv)⟩
 refine O7 ⟨hR _,λ _ hu _ hv=>d' (u hu) (u hv),?_,
   by rw[dV t,h],?_⟩
 · ext v
   simp only[U9,V0,bN,id_eq,ag,hR,jF]
   constructor
   · rintro⟨U,⟨j,r⟩,m⟩ ⟨V,z,i⟩
     exact Q6 (w U (P1 ⟨j,r⟩) V z) m i
   intro l
   obtain⟨U,g',v'⟩:=Q8 (show v∈U9 D by rw[a];exact hR _)
   exact⟨U,⟨g',λ e=>l ⟨U,e,v'⟩⟩,v'⟩
 intro V hv
 have z:¬b<=V.card:=λ e=>(P0 hv).2 (O7 ⟨u hv,e⟩)
 exact⟨s V (u hv),by omega⟩
end
def Typical (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):Prop:=
 if x<=996/1000 then
   typical n b H
 else Good b k (x-1) H∧bitTilt b H
def Healthy (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 LocalB b (x-1) H∧HalfGood b k (x-1) H∧bitTilt b H
def DenseRegular:=Reg fun n b x=>996/1000 < x->∀ k,Base n k ->
 pr n (fun G=>Limited b x G∧¬Healthy b x k (family b G))<=9/1000
def Regular:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>¬Typical b x k (family b G))<=1/80
lemma denseReg:DenseRegular->Regular:=by
 intro a
 filter_upwards[a] with n h
 intro b x p k hk
 by_cases e:x<=996/1000
 · simpa only[Typical,aZ e] using typicalPr 400 rfl p e
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (limitPr p)
   (h b x p (jI e) k hk)).trans (by norm_num)))
 intro G g
 by_cases l:Limited b x G
 · right
   refine⟨l,?_⟩
   rintro⟨y,z,i⟩
   apply g
   rw[Typical,bA e]
   exact⟨⟨⟨l.1,y⟩,extraBound p l,z⟩,i⟩
 exact Or.inl l
lemma regularity:Regular->Regularity:=by
 intro a
 filter_upwards[a] with n h
 intro b x hx k hk
 refine aM (prMono ?_) ((h b x hx k hk).trans (by norm_num))
 intro G g t
 apply g
 refine⟨(nuSize hx).2.1,?_⟩
 unfold Typical at t
 split
 next l=>
   rw[aZ l] at t
   obtain⟨j,jm,z,o⟩:=bestMatching hx l hk t
   exact⟨t,j,jm,z,o,afterSparse hx l (fromBase hk) t jm⟩
 next l=>
   rw[bA l] at t
   exact⟨t.1,t.2,λ _ p=>afterDense hx (fromBase hk) t.1.2.1 rfl (O6 p).1⟩
def Tame (b:ℕ) (x:ℝ) (H:Fam n):=
 if x<=996/1000 then typical n b H else RegularB b (x-1) H∧bitTilt b H
def Scarce:=Reg fun n b x=>pr n (fun G=>
 Limited b x G∧Tame b x (family b G)∧∃ k,Win n k ∧
 score b x k (family b G) < -threshold n x∧Finish b k G)<=1/50
lemma lowOf:Regular->Scarce->Low:=by
 intro a u
 filter_upwards[a,u] with n t z
 intro b x h
 obtain⟨k,w,_⟩:=upperK h
 have kl:=w.1
 have l:Base n (k-1):=by unfold Base;rw[Nat.sub_add_cancel (by omega)];exact w
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (limitPr h)
   ((unionPr _ _).trans (add_le_add (t b x h _ l) (z b x h)))).trans (by norm_num)))
 intro G y
 by_cases q:Limited b x G
 · right
   by_cases r:Typical b x (k-1) (U3 b G)
   · refine Or.inr ⟨q,?_,chi G,y.1,y.2,finishOf q⟩
     unfold Tame
     unfold Typical at r
     split
     next s=>rwa[aZ s] at r
     next s=>
       rw[bA s] at r
       exact⟨r.1.1,r.2⟩
   exact Or.inl r
 exact Or.inl q
lemma shift (hr:U4 n b x)(w:Short n k l)(j:Mm)
   (a:Params n M (k-j) (b-1)) (d':Params n M (l-j) (b-1)) :
   S M (l-j) (b-1)<=S M (k-j) (b-1)+bigT n ∧
   Dscore n M (l-j) (b-1)<=Dscore n M (k-j) (b-1)+thinT n:=by
 have:=a.2.2.1
 have u:=w.2.1
 refine scaledLip hr a d' (by omega) ?_
 rw[gX (by omega),gX (by omega)]
 linarith only[w.2.2]
lemma stable {G:T9 n}(hr:U4 n b x)(hk:Base n k)(w:Short n k l)
   (p:Typical b x k (U3 b G)) :
   score b x l (U3 b G)<=score b x k (U3 b G)+threshold n x:=by
 have u:AtWindow n l:=⟨l,le_rfl,mQ _,w.1⟩
 let H:=U3 b G
 unfold Typical at p
 unfold score threshold
 by_cases e:x<=996/1000
 · rw[aZ e] at p
   simp only[aZ e]
   have t:=p
   have hs:(maxSet H).Nonempty:=by
     refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
     simp[matchings,disj]
   unfold sparseD
   rw[dif_pos hs,dif_pos hs]
   refine sup'_le hs _ (λ i hi=>?_)
   have a:=afterSparse hr e (fromBase hk) t hi
   have z:=(shift hr w i a (afterSparse hr e u t hi)).2
   exact aM (show value b l H i<=value b k H i+thinT n by
     unfold value;linarith only[z]) (add_le_add (le_sup' _ hi) le_rfl)
 rw[bA e] at p
 simp only[bA e]
 let D:=packs b H (frac (x-1))
 by_cases hd:D.Nonempty
 · have z:ZZ b l H (frac (x-1))<=ZZ b k H (frac (x-1))*exp (bigT n):=by
     unfold ZZ
     rw[sum_mul]
     apply aE
     intro P hP
     have a:=afterDense hr (fromBase hk) p.1.2.1 rfl hP
     have y:=afterDense hr u p.1.2.1 rfl hP
     rw[<-lB]
     exact exp_le_exp.mpr (shift hr w P.card a y).1
   have pos (a):0 < ZZ b a H (frac (x-1)):=sum_pos (λ _ _=>iB _) hd
   have h:=gL (pos l) z
   rw[fj (pos k).ne' (iB _).ne',nj] at h
   exact h
 have dd:=T7 hd
 change log (ZZ b l H (frac (x-1)))<=log (ZZ b k H (frac (x-1)))+bigT n
 unfold D at dd
 simp[ZZ,dd,bigT,U6,rpow_nonneg]
end
def Narrow:=Reg fun n b x=>996/1000 < x->∀ k,Base n k ->
 pr n (fun G=>Typical b x k (family b G)∧-2*bigT n<=score b x k (family b G) ∧
   score b x k (family b G) < bigT n)<=1/80
lemma jump:Regular->Narrow->Jump:=by
 intro a b'
 filter_upwards[a,b'] with n p q
 intro b x h k hk
 let A:=λ G:T9 n=>¬ Typical b x k (U3 b G)
 let B:=λ G:T9 n=>Typical b x k (U3 b G)∧-2*threshold n x<=score b x k (U3 b G) ∧
   score b x k (U3 b G) < threshold n x
 have e:pr n B<=1/80:=by
   have t:=q b x h
   by_cases u:x<=996/1000
   · simpa only[B,Middle,Typical,threshold,score,aZ u] using thinMiddle h u hk (variance h u)
   simpa only[B,threshold,bA u] using t (jI u) k hk
 have y:=unionPr A B
 refine aM (prMono ?_) (y.trans ((add_le_add (p b x h k hk) e).trans (by norm_num)))
 rintro G ⟨s,l,w,t⟩
 by_cases r:Typical b x k (U3 b G)
 · exact Or.inr ⟨r,by linarith only[stable h hk w r,t],s⟩
 exact Or.inl r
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
namespace OMA.S_erdos_1156.Nw
open Filter Classical Finset Real
noncomputable section
variable {n b k l M K m:Mm}{x:Ml}{U:aG n}{H P:Mo n}
lemma layerCost (h:bs n b x)(hu:U.card=b)
   (a:2<=l) (y:l<b):
   (layer U b l).card*eo b l<=bE n (-4/10):=by
 have np:(0:Ml)<n:=by linarith[(bw h).1]
 have bp:(0:Ml)<b:=P7 (by omega)
 have cp:0<=eo b l:=by unfold eo cx;positivity
 rcases jC (2*l) b with u|u
 · refine(aW (layerLo h hu y.le) cp).trans ?_
   rw[eo,show((gU n b).card:Ml)*bE n (-999/1000)^l*(cx b*2^d l) =
     nu n b*bE n (-999/1000)^l*2^d l by rw[<-μeq];ring,h.mean]
   unfold bE;apply(fD (by positivity) (by positivity)).mp
   rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
     hL,eX np,eX np,eX np,eX (by norm_num:(0:Ml)<2)]
   linarith only[h.big,leftSlope h a u,aW h.hi (by linarith[h.big]:0<=log n)]
 refine(aW (layerHi hu l) cp).trans ?_;unfold eo cx bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
   fj (by positivity) (by positivity),eX np,eX (by norm_num:(0:Ml)<2),
   eX (by norm_num:(0:Ml)<2),gX y.le]
 linarith only[rightSlope h u y,h.big]
lemma row (h:bs n b x)(U:aG n)(hu:U.card=b):
 (∑ V∈gU n b,eo b (V∩U).card)<=nu n b+2:=by
 let T:=gU n b;have f (V) (_:V∈T):(V∩U).card∈Icc 0 b:=
   fo.mpr ⟨lK _,(aC cO).trans_eq hu⟩
 have z:(∑ V∈T,(eo b (V∩U).card-cx b))<=
     ∑ l∈Icc 0 b,(bE n (-4/10)+if l=b then 1 else 0):=by
   rw[<-hH (g:=λ V=>(V∩U).card) f];refine aE λ l hl=>?_;rw[aX rfl (g:=λ _=>eo b l-cx b) (λ V hv=>by rw[(O6 hv).2]),
     M3,aD]
   have p:0<=bE n (-4/10):=by unfold bE;positivity
   split
   next e=>
     subst l;have m:eo b b=1:=by
       rw[eo,cx,<-hN (by norm_num:(0:Ml)<2),neg_add_cancel,rpow_zero]
     have a:=layerHi hu b;rw[nG,fY] at a;refine eS p ?_;rw[m];exact(eT (O4 _) (eD _ (cE b).le)).trans a
   next e=>
     by_cases q:l<=1
     · rw[wtSmall q,O1,ei,hO];exact p
     rw[hO];have:=(fo.mp hl).2;exact(bj (eD _ (cE b).le) (O4 _)).trans (layerCost h hu (by omega) (by omega))
 unfold T at z;rw[bC,M3,aD,μeq,aH,M3,aD,
   lq,Nat.sub_zero,dI,kj,sum_ite_eq' _ b (λ _=>(1:Ml)),
   aZ (fo.mpr ⟨lK _,M9⟩)] at z
 have t:((b:Ml)+1)*bE n (-4/10)<=1:=by
   have y:(b:Ml)+1<=aV n^2:=by nlinarith only[h.small.2.1,h.small.2.2.2]
   refine(aW y (show 0<=bE n (-4/10) by unfold bE;positivity)).trans ?_
   have nn:=(bw h).1;rw[cW];unfold bE;rw[<-hN (by linarith:(0:Ml)<n)]
   exact rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
 linarith only[z,t]
lemma variance (h:bs n b x):VarOK n b:=by
 have a:=overPairs (b:=b) (λ _ _:aG n=>True) (s:=nu n b+2)
   (λ U hu=>by simpa using row h U hu)
 have e (H:Mo n):countLinks (λ _ _=>True) H=(H.card:Ml)^2:=by
   simp[countLinks,num,sq]
 simp_rw[e] at a;unfold VarOK;simp only[sub_sq,aH,bC,M3,aD,kT,
   <-M5,<-M4,meanCount]
 linarith only[a]
def diff (F:Mo n->Ml)(H:Mo n)(U:aG n):=F (insert U H)-F (H.erase U)
def flow (b:Mm)(F:Mo n->Ml)(H:Mo n):=
 cx b*∑ U∈gU n b,diff F H U + ∑ U∈H,diff F H U
lemma Z9 (n b:Mm)(hb:2<=b)(F:Mo n->Ml)(f:Monotone F)(r:Ml)(fr:∀ H,F H<=r):
 (∑ G:eN n,flow b F (dW b G))<=
  4*∑ G:eN n,(((dW b G).card:Ml)-nu n b)*F (dW b G):=by
 have a (U:aG n) (hu:U∈gU n b):
     (∑ G:eN n,cx b*F ((dW b G).erase U)) <=
     ∑ G:eN n with U∈dW b G,F ((dW b G).erase U):=by
   let s:=univ.filter λ G:eN n=>U∈dW b G;let w:=λ G:eN n=>r-F ((dW b G).erase U);have g:(∑ G∈s,w G)*pwr (aI U).card<=∑ G:eN n,w G:=by
     apply flipBound
     · intro G hg
       refine⟨?_,λ _ _=>hR _⟩;intro V hv;have p:=(O6 (O6 hg).2).2.2;obtain⟨u,v⟩:=O8 hv;exact O7 ⟨O9 ⟨bT _,v⟩,
         λ a ha c hc=>p a (u ha) c (u hc)⟩
     · exact λ _ _=>sub_nonneg.mpr (fr _)
     exact λ _ _ h=>iG (f (erase_subset_erase U (family_mono h b))) _
   have m:(∑ G∈s,w G)<=cx b*∑ G:eN n,w G:=by
     rw[fS (O8 hu).2,cI,eZ,jD];exact(dC (by unfold pwr;positivity)).mpr g
   unfold s w at m;rw[bC,bC,M3,aD,atU hu,M3,
     aD,kT] at m
   rw[<-M4];linarith only[m]
 have d':=aE a;rw[sumInc n b (λ U G=>F ((dW b G).erase U)),fE] at d';have up:=sizeBias n b F f r fr;let v:=λ H:Mo n=>((H.card:Ml)-nu n b)*F H;have z (H:Mo n) (s:H⊆gU n b):
     flow b F H <= cx b*(∑ U∈gU n b,(F (insert U H)-F H))+
      3*(v H+(∑ U∈gU n b,cx b*F (H.erase U))-(∑ U∈H,F (H.erase U))):=by
   have y:=dT (f:=λ U=>F H-F (H.erase U)) s (by
     intro U _ u;rw[erase_eq_of_notMem u,O1])
   have i:cx b<=1/2:=by
     have t:1<=d b:=mR.mpr (fF hb);rw[cx,kz (by norm_num),<-eZ]
     exact bV (by norm_num) (by simpa using jv (by norm_num:(1:Ml)<=2) t)
   have u:=aW i (M6 (s:=H) (f:=λ U=>F H-F (H.erase U)) (λ U _=>
     sub_nonneg.mpr (f (fV _ _))))
   have t:(∑ U∈H,diff F H U)=∑ U∈H,(F H-F (H.erase U)):=by
     exact aX rfl λ U hu=>by rw[diff,insert_eq_of_mem hu]
   unfold flow v;rw[t,<-μeq];simp only[diff,bC,M3,aD,<-M4] at y u ⊢;linarith only[u,bZ (λ x:Ml=>cx b*x) y]
 have w:=aE (s:=univ) λ G _=>z (dW b G) (famSub b G);rw[aH,<-M4,<-M4,bC,aH] at w;rw[<-M4] at up;unfold v at w;linarith only[w,up,d']
def rate (n:Mm)(x:Ml):=bE n (99/100-x)
lemma gain (h:bs n b x)
   (s:nH n M K (b-1)) (p:nH n m k (b-1))
   (e:m+b=M) (f:k+1=K):
   rate n x*exp (S M K (b-1))<=exp (S m k (b-1)):=by
 have sm:=stats h.big s;have pm:=stats h.big p;obtain⟨nn,hb,_⟩:=bw h;have co:1<=b-1:=by omega
 have v:(M:Ml)=m+b:=by exact_mod_cast e.symm
 have u:(K:Ml)=k+1:=by exact_mod_cast f.symm
 have kp:1<=(k:Ml):=by exact_mod_cast P6 pm.kp
 have ml:(M:Ml)*log M-M-(m*log m-m)<=b*log n:=by
   have a:=cX (kL sm.mp pm.mp);rw[ko sm.mp.ne' pm.mp.ne'] at a;have l:=aW a pm.mp.le;rw[nI,nI,bI _ pm.mp.ne'] at l;linarith only[l,v,bZ (λ t:Ml=>t*log M) v,
     bj (gL sm.mp sm.ml) (O4 b)]
 have kl:log k+k*log k<=K*log K:=by
   rw[<-one_add_mul];exact bk (by linarith) (gL pm.kp (by linarith)) (lA kp) sm.kp.le
 have kb:(n:Ml)<=2*(b*k:Ml):=by
   have a:85*(n:Ml)<=100*m:=by exact_mod_cast p.1
   have c:((b-1:Mm):Ml)<=b:=P3 (cJ _ _);have j:=(bW pm.kp).mp (pm.high.trans (show((b-1:Mm):Ml)-1<=b by linarith))
   linarith only[j,a,nn]
 have g:=gL (by linarith:(0:Ml)<n) kb
 have bp:0<(b:Ml):=by exact_mod_cast (by omega:0<b)
 rw[fj (by norm_num) (lQ bp pm.kp).ne',fj bp.ne' pm.kp.ne'] at g
 have hw:=saddleExists pm.big pm.low pm.high;have dual':=dual co (saddleExists sm.big sm.low sm.high) sm.kp hw.1;have w:=edgeProb pm hb;rw[logDist co hw.1] at w;rw[rate,bE,mU (by linarith:(0:Ml)<n),<-lB,exp_le_exp]
 unfold S;have vu:=bZ (λ t:Ml=>t*log (zeta m k (b-1))) v;have vv:=bZ (λ t:Ml=>t*log (Hpoly (b-1) (zeta m k (b-1)))) u;linarith only[ml,kl,u,g,hI,(bsmall h).2,h.big,
   w,dual',vu,vv,chooseLog h]
def yz (t z:Ml):=min (5*t) (max 0 (log z+3*t))
lemma zq {a z t:Ml}(p:0<a)(h:a<=z):yz t a<=yz t z:=
 min_le_min M9 (max_le_max M9 (N1 (gL p h) M9))
lemma zv {a z c t u:Ml}(p:0<a)(h:a<=z)(i:z<=c)
 (s:1<=t) (l:-2*t<=log z) (r:log z<t) (v:u<=z) (w:u<=c-a):
 u<=2*z*(yz t c-yz t a):=by
 have zp:=p.trans_le h;have cp:=zp.trans_le i;have b':=cX (kL p cp);rw[ko p.ne' cp.ne'] at b';have e:=aW b' cp.le;rw[nI (a/c),bI _ cp.ne'] at e;have q:u/(2*z)<=1/2:=(bW (by positivity)).mpr (by linarith)
 have d:u/(2*z)<=log c-log a:=by
   by_cases big:c<=2*z
   · rw[bW (by positivity)]
     linarith only[w,e,aW big (sub_nonneg.mpr (gL p (h.trans i)))]
   exact q.trans (eG (by linarith only[e,big,h]:1/2*c<=(log c-log a)*c) cp)
 unfold yz;rw[<-div_le_iff₀' (by positivity),le_sub_iff_add_le']
 have m:=eK (5*t) (max 0 (log a+3*t));rcases max_choice (0:Ml) (log a+3*t) with y|y <;> rw[y] at m ⊢ <;>
   refine N7 ?_ (le_max_of_le_right ?_) <;>
   linarith only[m,s,l,r,d,q,gL p h,gL zp i]
lemma rA {p:Ml}(b:Mm){J:Mo n}(h:H⊆J):jR b H p⊆jR b J p:=by
 intro P hp;obtain⟨a,l⟩:=O6 hp;refine O7 ⟨R9 ((R8 a).trans ?_),l⟩;intro U hu;rcases S1 hu with u|u
 · exact dG _ (h u)
 obtain⟨_,e,v⟩:=O6 u;exact cF _ (O7 ⟨hR _,e,v.trans h⟩)
lemma JO (H:Mo n)(b k:Mm)(x:Ml):0<ZZ b k H (iy (x-1)):=by
 refine mh (λ _ _=>iB _) ⟨∅,O7
   ⟨R9 (kq _),by simp[ev],?_⟩⟩
 have q:0<=iy (x-1):=by unfold iy;positivity
 simpa[fz] using ak q (O4 n)
lemma zH (b k:Mm)(p:Ml):Monotone (λ H:Mo n=>ZZ b k H p):=
 λ _ _ h=>ao (rA b h) λ _ _ _=>(iB _).le
def F (b k:Mm)(x:Ml)(H:Mo n):=yz (bigT n) (ZZ b k H (iy (x-1)))
lemma Jy (b k:Mm)(x:Ml):Monotone (F (n:=n) b k x):=
 λ _ _ h=>zq (JO _ _ _ _) (zH b k _ h)
lemma JP (hu:U.card=b){Q:Mo n}(u:U∈Q){p:Ml}:
 Q∉jR b (H.erase U) p:=by
 intro h;have j:U∈nF b (H.erase U):=R8 (O6 h).1 u;simp[nF,hu] at j
def W (b k:Mm)(P:Mo n):=exp (logWt b k P)
lemma vW (h:bs n b x)(l:-2*bigT n<=log (ZZ b k H (iy (x-1))))
 (r:log (ZZ b k H (iy (x-1)))<bigT n) (hu:U.card=b)
 (D:Mn (Mo n)) (s:D⊆jR b H (iy (x-1)))
 (f:Mo n->Mo n) (i:gr f (D:Set (Mo n)))
 (a:Ml) (v:a<=1)
 (m:∀ P∈D,f P∈jR b (insert U H) (iy (x-1))∧U∈f P∧a*W b k P<=W b k (f P)):
 a*(∑ P∈D,W b k P)<=2*ZZ b k H (iy (x-1))*diff (F b k x) H U:=by
 have t:1<=bigT n:=one_le_rpow (by linarith[(bw h).1]) (by norm_num)
 have q (P:Mo n):0<=W b k P:=(iB _).le;refine zv (JO _ _ _ _) (zH _ _ _ (fV U H))
   (zH _ _ _ (fC U H)) t l r ?_ ?_
 · exact(dQ (M6 (λ P _=>q P)) v).trans
     (ao s λ P _ _=>q P)
 let B:=jR b (H.erase U) (iy (x-1));let A:=jR b (insert U H) (iy (x-1));have st:B⊆A:=rA _ ((fV _ _).trans (fC _ _));have sub:D.image f⊆A\B:=by
   intro Q hQ;obtain⟨P,hP,rfl⟩:=Q0 hQ;exact P1 ⟨(m P hP).1,JP hu (m P hP).2.1⟩
 have g:=ao sub (f:=W b k) λ P _ _=>q P;rw[gV i,sum_sdiff_eq_sub st] at g;rw[M4];exact(aE λ P hp=>(m P hp).2.2).trans g
lemma w4 (P:Mo n):(cC P).card+(fz P).card=n:=by
 rw[cC,card_sdiff_add_card_eq_card (bT _),bB]
variable {G:eN n}
lemma u5 (hg:dW b G=H)
 (hp:P∈jR b H (iy (x-1))):
 (fz P).card=P.card*b+(P\H).card:=by
 obtain⟨a,d',e⟩:=O6 hp;have u:=R8 a;rw[fz,iC (show(P:Set (aG n)).PairwiseDisjoint id from d')];have z:(P\H)=P.filter (λ V=>V∉H):=by ext;simp
 have y:P.card*b=∑ _U∈P,b:=by simp
 have yy:(P\H).card=∑ V∈P,if V∉H then (1:Mm) else 0:=by
   rw[z,<-bv];simp
 rw[y,yy,<-aH];apply aX rfl;intro V hv;by_cases v:V∈H
 · rw[bA (not_not.mpr v),hO]
   rw[<-hg] at v;exact(O6 v).2.1
 rw[aZ v];exact(O6 ((S1 (u hv)).resolve_left v)).2.1
section
variable (h:bs n b x)(hh:((nF b H\H).card:Ml)<=bE n (53/100))(hg:dW b G=H)
include hh
lemma zI (hp:P∈jR b H (iy (x-1))) : ((P\H).card:Ml)<=aV n^530:=by
 have u:=R8 (O6 hp).1;have v:=(P3 (aC (dk u (Subset.refl H)))).trans hh;rw[cW];norm_num;exact v
def vX (H P:Mo n):=((H∩P).card:Ml)<aV n^980
include h hg
lemma vY (hp:P∈jR b H (iy (x-1)))(s:vX H P):
 ((fz P).card:Ml)+b<=1/20*n ∧ (fz P).card*(b:Ml)<=1/2*n:=by
 have t:=h.small.2.2.2;have v:1<=aV n:=by linarith
 have y:((P\H).card:Ml)<=aV n^980:=(zI hh hp).trans (fT v (by decide:530<=980))
 have a:(P.card:Ml)<=2*aV n^980:=by
   unfold vX at s;rw[cU] at s;have e:=bZ (Nat.cast:Mm->Ml) (bO P H);rw[dI] at e;linarith
 have u:((fz P).card:Ml)<=3*aV n^981:=by
   rw[u5 hg hp,dI,ku,iK];linarith only[bk a h.small.2.1 (O4 b) (by positivity),y,bj v (iL (by linarith) 980)]
 have m:=bk u h.small.2.1 (O4 b) (by positivity)
 have r:1000*aV n^982<=n:=by
   have e:aV n^1000=n:=by rw[cW];norm_num[bE]
   refine aM ?_ ((fT v (by decide:983<=1000)).trans_eq e)
   rw[pow_succ' _ 982];exact aW t (by positivity)
 rw[iK _ 981] at r;constructor
 · linarith only[r,bj v (iL (by linarith) 981),u,(bw h).2.2.1,O4 (α:=Ml) n]
 linarith only[m,r,O4 (α:=Ml) n]
omit hh hg in
lemma xQ (u:U.card=b)(d':M8 U (fz P)):U∉P:=by
 intro g;have y:M8 U U:=d'.mono_right (gQ id g);simp at y;simp[y] at u;have:=(bw h).2.1;omega
lemma zJ (hk:kU n k)
 (hp:P∈jR b H (iy (x-1)))(s:vX H P)
 (u:U.card=b) (d':M8 U (fz P)):
 insert U P∈jR b (insert U H) (iy (x-1)) ∧ U∈insert U P ∧
 rate n x*W b k P<=W b k (insert U P):=by
 have a (V) (hv:V∈P):M8 U V:=
   d'.mono_right (gQ id hv)
 have q:=xQ h u d';have e:(fz (insert U P)).card=b+(fz P).card:=by
   rw[fz,biUnion_insert];exact(cQ d').trans (bZ (·+(fz P).card) u)
 have z:((fz (insert U P)).card:Ml)<=1/20*n:=by
   rw[e,dI,kV];exact(vY h hh hg hp s).1
 have f:1/20<=iy (x-1):=by unfold iy;split_ifs <;> norm_num
 refine⟨O7 ⟨?_,?_,z.trans (aW f (O4 _))⟩,iZ _ _,?_⟩
 · have i:=rA b (fC U H) hp
   exact R9 (iH (dG _ (iZ _ _))
     (R8 (O6 i).1))
 · intro B hB C hC d
   rcases T6 hB with rfl|j <;> rcases T6 hC with rfl|l
   · exact False.elim (d rfl)
   · exact a _ l
   · exact(a _ j).symm
   exact(O6 hp).2.1 j l d
 have t:=afterDense h (fromBase hk) hh hg hp;have t':nH n (cC (insert U P)).card (k-(insert U P).card) (b-1):=by
   have y:(n:Ml)-(cC (insert U P)).card=(fz (insert U P)).card:=
     sub_eq_of_eq_add' (by exact_mod_cast (w4 (insert U P)).symm)
   apply dropParams h (fromBase hk) <;> rw[y]
   · rw[e,u5 hg hp,dR q];push_cast
     linarith only[O4 (α:=Ml) (P\H).card]
   · rw[e,u5 hg hp,dR q];push_cast
     linarith only[zI hh hp]
   linarith only[z,O4 (α:=Ml) n]
 refine gain h t t' ?_ ?_
 · have:=w4 (insert U P)
   rw[e] at this;have:=w4 P;omega
 have v:=t'.2.2.1;rw[dR q] at v ⊢;omega
def G1 (H P:Mo n)(U:aG n):=vX H P ∧ M8 U (fz P)
lemma G2 (hp:P∈jR b H (iy (x-1)))(k:Mm):
 aV n^980*W b k P<=
 cx b*(rate n x*∑ U∈gU n b,if G1 H P U then W b k P else 0)+
 ∑ U∈H,if U∈P then W b k P else 0:=by
 rw[<-bv,<-bv,M3,aD,M3,aD];have i:H.filter (·∈P)=H∩P:=by ext;simp
 rw[i];have wp:0<W b k P:=iB _;have cp:=cE b;have rp:0<=rate n x:=by unfold rate bE;positivity
 by_cases z:vX H P
 · refine fG ?_ (by positivity)
   have nn:=(bw h).1;have a:=lL (R:=univ) (t:=b) (fz P) (l:=1) (by
     rw[bB];exact_mod_cast (show 1<=(n:Ml) by linarith)) (show(0:Ml)<=1/2 by norm_num)
     (by rw[bB,kA];exact(vY h hh hg hp z).2)
   rw[jO] at a;let T:=gU n b;have c:(T.card:Ml)/2<= (T.filter (G1 H P)).card:=by
     rw[jM] at a;have w:=bZ (Nat.cast:Mm->Ml)
       (jJ (s:=T) (λ U=>1<=(U∩fz P).card))
     rw[dI] at w;refine aM ?_ (P3 (aC (s:=T.filter λ U=>¬1<=(U∩fz P).card) ?_))
     · unfold T gU at w ⊢
       linarith only[a,w]
     intro U hu;obtain⟨j,q⟩:=O6 hu;exact O7 ⟨j,z,aQ.mpr (gx.mp (by omega))⟩
   have m:2*aV n^980<=((gU n b).card:Ml)*cx b*rate n x:=by
     have t:=h.small.2.2.2;rw[μeq,h.mean,rate,bE,bE,<-hN (by linarith:(0:Ml)<n),show x+(99/100-x)=99/100 by ring,
       show(n:Ml)^(99/100:Ml)=aV n^990 by rw[cW];norm_num[bE]]
     refine aM ?_ (fT (by linarith:1<=aV n) (by decide:981<=990))
     rw[pow_succ' _ 980];exact aW (by linarith) (by positivity)
   unfold T at c;linarith only[aW m wp.le,bj c (show 0<=cx b*rate n x*W b k P by positivity)]
 exact eS (by positivity) (aW (le_of_not_gt z) wp.le)
lemma rise (hx:996/1000<x)(hk:kU n k)
 (l:-2*bigT n<=log (ZZ b k H (iy (x-1))))
 (r:log (ZZ b k H (iy (x-1)))<bigT n):
 aV n^980<=2*flow b (F b k x) H:=by
 let T:=gU n b;let D:=jR b H (iy (x-1));let Z:=ZZ b k H (iy (x-1));let j:=diff (F b k x) H;have e (U:aG n) (u:U∈T):
     rate n x*(∑ P∈D,if G1 H P U then W b k P else 0)<=2*Z*j U:=by
   have v:rate n x<=1:=rpow_le_one_of_one_le_of_nonpos
     (by linarith[(bw h).1]) (by linarith)
   have a:U.card=b:=(O8 u).2;rw[<-bv];refine vW h l r a _ (aJ _ _) (insert U) ?_ _ v ?_
   · have m (P:Mo n)(hp:P∈D.filter λ P=>G1 H P U):U∉P:=
       xQ h a (O6 hp).2.2
     intro P hp Q hq eq;simpa only[erase_insert (m P hp),erase_insert (m Q hq)] using
       bZ (λ A:Mo n=>A.erase U) eq
   intro P hp;obtain⟨p,z,d'⟩:=O6 hp;exact zJ h hh hg hk p z a d'
 have d' (U:aG n) (u:U∈H):
     (∑ P∈D,if U∈P then W b k P else 0)<=2*Z*j U:=by
   rw[<-bv,<-N2 (∑ P∈D with U∈P,W b k P)]
   have a:U.card=b:=(O6 (hg.symm ▸ u:U∈dW b G)).2.1;refine vW h l r a _ (aJ _ _) id (λ _ _ _ _ y=>y) _ M9 ?_;intro P hp;obtain⟨p,z⟩:=O6 hp;exact⟨rA b (fC U H) p,z,by simp⟩
 have m:=aE (s:=D) λ P hp=>G2 h hh hg hp k;rw[<-M4,aH,<-M4,<-M4,fE (s:=D) (t:=T),
    fE (s:=D) (t:=H),M4 T] at m
 have a:=m.trans (N1 (bj (aE e) (cE b).le) (aE d'));rw[<-M4,<-M4] at a;change aV n^980*Z<=_ at a;change aV n^980<=2*(cx b*(∑ U∈T,j U)+∑ U∈H,j U);apply eG _ (show 0<Z from JO _ _ _ _);linarith only[a]
end
lemma upper (h:bs n b x)(k:Mm):
 160*(∑ G:eN n,flow b (F b k x) (dW b G))<=
 iE (eN n)*aV n^980:=by
 have t:=h.small.2.2.2;have p:0<aV n:=by linarith
 have v:1<=aV n:=by linarith
 have nn:=(bw h).1;have y:nu n b<=aV n^1512:=by
   rw[cW,h.mean];exact jv (by linarith) (by push_cast;linarith only[h.hi])
 have g:bigT n=aV n^210:=by rw[cW];norm_num[bigT,bE]
 have size (H:Mo n):(aV n^545*F b k x H)^2<=aV n^1512:=by
   have w:0<=F b k x H:=N7 (by rw[g];positivity) (fO _ _)
   have r:F b k x H<=aV n^211:=by
     refine(gC _ _).trans ?_;rw[g,pow_succ' _ 210];exact aW (by linarith) (by positivity)
   have a:=kI (ak (iL p.le 545) w) (bj r (iL p.le 545)) 2
   rwa[<-cr,<-lC] at a
 let V:=λ G:eN n=>((dW b G).card:Ml)-nu n b;have z:2*aV n^545*(∑ G:eN n,V G*F b k x (dW b G))<=
     (∑ G:eN n,(V G)^2)+iE (eN n)*aV n^1512:=by
   rw[<-kT,<-aD,<-M3,<-aH,M4];exact aE λ G _=>by
     linarith only[size (dW b G),bH (V G-aV n^545*F b k x (dW b G))]
 have s:=(Z9 n b (bw h).2.1 (F b k x) (Jy b k x) (5*bigT n)
   λ _=>gC _ _)
 have m:=variance h;change (∑ G:eN n,(V G)^2)<=_ at m;have b':1000*aV n^1512<=aV n^545*aV n^980:=by
   rw[<-cr];refine aM ?_ (fT v (show 1513<=545+980 by decide))
   rw[pow_succ' _ 1512];exact aW t (by positivity)
 have c:=O4 (α:=Ml) (iE (eN n));apply gs _ (jE p 545);unfold V at z m;linarith only[z,m,bj y c,bj s (iL p.le 545),bj b' c,
   ak c (iL p.le 1512)]
lemma result:Narrow:=by
 refine Eventually.of_forall λ n b x h hx k hk=>?_;let B:=λ G:eN n=>Typical b x k (dW b G)∧
   -2*bigT n<=score b x k (dW b G)∧score b x k (dW b G)<bigT n
 change num univ B/(iE (eN n):Ml)<=1/80;have m:aV n^980*num univ B<=2*∑ G:eN n,flow b (F b k x) (dW b G):=by
   rw[L7,M4,M4];refine aE λ G _=>?_
   split
   next a=>
     rw[N5];simp only[B,Typical,score,bA (not_le.mpr hx)] at a;exact rise h a.1.1.2.1 rfl hx hk a.2.1 a.2.2
   rw[ei];have j (U:aG n):0<=diff (F b k x) (dW b G) U:=
     sub_nonneg.mpr (Jy b k x ((fV _ _).trans (fC _ _)))
   exact ak (by norm_num) (dX
     (ak (cE b).le (M6 λ U _=>j U)) (M6 λ U _=>j U))
 apply(bW (by positivity:(0:Ml)< iE (eN n))).mpr
 apply gs _ (jE (by linarith only[h.small.2.2.2]:0<aV n) 980)
 linarith only[m,upper h k]
end
end OMA.S_erdos_1156.Nw
lemma OMA.S_erdos_1156.Narrow_holds : OMA.S_erdos_1156.Narrow :=
 OMA.S_erdos_1156.Nw.result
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
lemma eP{t:Z}:0<=E t:=(iB t).le
lemma l2:0<=log 2:=by positivity
lemma pn(h:bs n b x):(0:Z)<n:=by linarith[(bw h).1]
lemma bh(h:bs n b x):2<=b:=(bw h).2.1
lemma eb(h:bs n b x):b-1+1=b:=by have:=bh h;omega
lemma sub(U:aG n):jU G U↔aI U⊆off G:=by simpa[off,gB,aA] using gO G {U}
def W(q:Z)(P:Mo n)(G:Gr n):=E (-q*num P (jU G))
lemma fb{S T:Mn (Gr n)}(hq:0<=q)(P:Mo n)(A:Mo n)(h:∀G∈T,A⊆off G∧∀B⊆A,addBack (G,B)∈S):(∑G∈T,W q P G)<=cI A*∑G∈S,W q P G:=by
 rw[cI,eZ,jD,dC (by unfold pwr;positivity)]
 exact flipBound _ _ _ _ h (λ_ _=>eP) (λ_ _ h=>ee.mpr (nnL (Cl (aC λ_ a=>fm ⟨(mf a).1,λv i w j l=>(mf a).2 v i w j (h l)⟩)) (neg_nonpos.mpr hq)))
lemma wi(a:U∉P)(q:Z)(G:Gr n):W q (insert U P) G=W q P G-if jU G U then (1-E (-q))*W q P G else 0:=by
 simp only[W,L7,sum_insert a,eV,lB];split<;>simp;ring
lemma er(h:#(V∩U)<=1):M8 (aI V) (aI U):=by apply dlr;intro e a d;let l:=aC (subset_inter (mc a).1 (mc d).1);have:=(mc a).2;omega
lemma nb(U:aG n)(h:∀V∈P,#(V∩U)<=1)(q:Z):cx #U*∑G:Gr n,W q P G<=∑G:Gr n with jU G U,W q P G:=by
 let T:=λQ:Mo n=>(allG n).filter λG=>gB G Q;let m(Q:Mo n)(V:aG n):(T Q).filter (λG=>jU G V)=T (insert V Q):=by ext;simp only[T,ac];simp[allG,gB,nr]
 suffices ∀Q:Mo n,(∀V∈Q,#(V∩U)<=1)->cx #U*∑G∈T Q,W q P G=∑G∈T (insert U Q),W q P G by simpa[T,allG,gB] using (this ∅ (by simp)).le
 induction P using dH with
 | empty=>
  intro Q g;let d:M8 (aA Q) (aI U):=by simpa[aA,disjoint_biUnion_left] using λV y=>er (g V y)
  simp[W,num,T,forcedCard,fS (U:=U) rfl];rw[show aA (insert U Q)=aI U∪aA Q from biUnion_insert];simp[cI,pwr,cQ d.symm,cr];ring
 | @insert V P v ih=>
  intro Q g;let j:=ih (λ_ a=>h _ (kM a));simp_rw[wi v];rw[bC,bC,<-bv,<-bv,<-mS,<-mS,m,m,Finset.insert_comm V U];rw[<-j (insert V Q) (by simp[h V (iZ ..)];exact g),<-j Q g];ring
def rs(n c:Mm)(d:Z):=∀U:aG n,#U=c->(∑V∈gU n c with nA U V,eo c #(V∩U))<=d
lemma mg{d:Z}(hd:rs n c d)(hq:0<=q)(a:P⊆gU n c)(u:U∈gU n c)(e:U∉P):(1-q*d)*cx c*(∑G:Gr n,W q P G)<=∑G:Gr n with jU G U,W q P G:=by
 let R:=P.filter λV=>#(V∩U)<=1;let T:=(gU n c).filter (nA U);let B:=∑G:Gr n,W q R G;let E:=univ.filter λG:Gr n=>jU G U;let hu:=(mc u).2;let bp:0<=B:=sn λ_ _=>eP;let co:=(cE c).le;let l:=nb (P:=R) U (λ_ h=>(mf h).2) q;rw[hu] at l;let rem:(∑G∈E,W q R G*num T (jU G))<=d*(cx c*B):=by
  refine aM ?_ (O (hd U hu) (ak co bp));simp only[L7,mS,mul_ite,mo,ei];rw[fE,sM];refine aE λV hv=>?_;rw[<-bv];let A:Mo n:={U,V};let m:cI (aA A)=cx c*eo c #(V∩U):=by
   apply mul_left_cancel₀ (show(iE (Gr n):Z)≠0 by positivity)
   rw[<-aT,<-forcedCard,<-pairCard u (mf hv).1];simp[allG,dW,A,gB,hu,(mc (mf hv).1).2]
  rw[show E.filter (λG=>jU G V)=univ.filter (λG:Gr n=>gB G A) by ext;simp[A,E,gB],dZ,<-aT,<-m]
  exact fb hq _ _ λ_ h=>⟨(gO _ _).mp (mf h).2,λ_ _=>hR _⟩
 let t:(∑G∈E,(W q R G-q*(W q R G*num T (jU G))))<=∑G∈E,W q P G:=by
  refine aE λG _=>?_;let r:num P (jU G)<=num R (jU G)+num T (jU G):=by unfold num;norm_cast;refine(aC ?_).trans (dK _ _);simp only[jB,R,T,bF,ac,nA];grind
  refine aM ?_ (ee.mpr (nnL r (by linarith:-q<=0)));rw[eV,lB];change _<=W q R G*_
  linarith[o (fg (-q*num T (jU G))) (show 0<=W q R G from eP)]
 rw[bC,<-mS] at t;rcases jC (1-q*d) 0 with h|h
 ·exact(fU (fU h co) (sn λ_ _=>eP)).trans (sn λ_ _=>eP)
 let j:(∑G:Gr n,W q P G)<=B:=aE λG _=>ee.mpr (nnL (Cl (aC (jS _ (aJ _ _)))) (neg_nonpos.mpr hq));refine(o j (ak h co)).trans ?_;unfold B E at*;linarith[o rem hq]
lemma lap{d:Z}(hd:rs n c d)(hq:0<=q)(a:P⊆gU n c):(∑G:Gr n,W q P G)<=iE (Gr n)*E
  (-(1-E (-q))*(1-q*d)*(#P*cx c)):=by
 induction P using dH with
 | empty=>simp[W,num]
 | @insert U P e ih=>
  let i:=insert_subset_iff.mp a;let t:=mg hd hq i.2 i.1 e;simp_rw[wi e];rw[bC,<-bv,<-mS,dR e,dI,kj,jq,N2,eV,lB,<-aT];refine aM ?_ (O (ih i.2) eP);refine aM ?_ (o (fg _) (sn λ_ _=>eP));linarith[o t (sub_nonneg.mpr (jH.mpr (by linarith:-q<=0)))]
def D(n c:Mm):=nu n c*N n^100/(n:Z)^2
lemma lg(h:bs n b x):10^8<=N n∧(N n)^1000=n∧(n:Z)^2<=2*N n^498*nu n (b-1):=by
 let l:10^8<=N n:=by linarith[h.bL.1,h.small.2.1,(dN h.big).1]
 let e:N n^1000=n:=by norm_num[cW,bE]
 refine⟨l,e,?_⟩;let a:N n^504<=nu n b:=by rw[cW,h.mean];exact jv (by linarith[(bw h).1]) (by push_cast;exact h.lo)
 let y:=(o a (pn h).le).trans (bw h).2.2.2.2.2.2;apply eG _ (show 0<N n^2 by positivity)
 let v:N n^498*N n^504=(n:Z)*N n^2:=by rw[<-e,<-cr,<-cr]
 linarith[o y (show 0<=N n^498 by positivity),bZ (λa=>(n:Z)*a) v]
lemma vp(h:bs n b x):0<nu n (b-1):=pos_of_mul_pos_right ((sq_pos_of_pos (pn h)).trans_le (lg h).2.2) (by positivity)
set_option maxHeartbeats 800000 in
lemma row(h:bs n (c+1) x):rs n c (D n c):=by
 intro U hu;let np:=pn h;let ct:(c:Z)<=N n:=(Cl (mQ c)).trans h.small.2.1;let cp:(0:Z)<c:=P7 (by have:=bh h;omega)
 let v:0<nu n c:=vp h;let A:=nu n c*bE n (-1.91);let p:0<=A:=by unfold A bE;positivity
 let step(l:Mm)(a:2<=l)(y:l<c):(#(layer U c l):Z)*eo c l<=A:=by
  let cp':0<=eo c l:=by unfold eo cx;bound
  rcases jC (2*l) (c+1) with j|j
  ·let bn:=gA U;rw[hu,kW] at bn
   let m:=lL (R:=univ) (t:=c) U (l:=l) (by rw[bB];omega) (show 0<=bE n (-999/1000) by unfold bE;positivity)
    (by
     rw[hu,bB];let z:=boundD h (y.le.trans (mQ c));push_cast at z;nlinarith)
   rw[jM] at m;refine aM (O (aM (Cl (aC ?_)) m) cp') ?_
   ·exact λ_ h=>fm ⟨(mf h).1,(mf h).2.ge⟩
   change (#(gU n c):Z)*_*_<=_;unfold A eo;rw[<-μeq,mul_mul_mul_comm];refine o ?_ (ak (NN _) (cE c).le);unfold bE;apply(fD (by bound) (by bound)).mp
   simp (disch:=positivity) only[fj,hL,eX];linarith[leftSlope h a j,h.big]
  refine(O (layerHi hu l) cp').trans ?_;let vl:=gL (sq_pos_of_pos np) (lg h).2.2;rw[kA,cW] at vl;unfold bE at vl;unfold eo cx A bE;apply(fD (by bound) (by bound)).mp
  simp (disch:=positivity) only[fj,eX,hL,gX y.le] at vl ⊢;let w:=(dN h.big).2.2.2.2;let e:=O h.bL.1 l2;let m:=(gL cp (Cl (mQ c))).trans (bsmall h).2;let jl:(c:Z)+1<=2*l:=by exact_mod_cast j
  let z:1<=(c:Z)-l:=by rw[le_sub_iff_add_le'];norm_cast
  push_cast at e;unfold d;rw[cG,cG];push_cast at vl;let u:log c+log n-((c:Z)+l-1)*log 2/2<= -0.45*log n:=by linarith[h.big,hI,O jl l2]
  linarith[o u (by linarith:0<=(c:Z)-l),O z (show 0<=log n by linarith[h.big]),h.big,hI]
 let f V (hv:V∈(gU n c).filter (nA U)):#(V∩U)∈Ico 2 c:=by
  obtain⟨r,u,a⟩:=mf hv;let y:=(mc r).2;refine mem_Ico.mpr ⟨a,jI λi=>u ?_⟩;exact(aL aN (by omega:#V<= #(V∩U))).symm.trans
   (aL cO (by omega))
 rw[<-hH (g:=λV=>#(V∩U)) f];refine aM (b:=∑_∈Ico 2 c,A) (aE λl hl=>?_) ?_
 ·obtain⟨a,y⟩:=mem_Ico.mp hl
  refine aM ?_ (step l a y);rw[aX rfl (g:=λ_=>eo c l) (λV h=>by rw[(mf h).2]),sc,aD]
  exact O (Cl (aC λ_ h=>fm ⟨(mf (mf h).1).1,(mf h).2⟩)) (by unfold eo cx;bound)
 rw[sc,aD,mC];refine(O ((Cl (cJ _ _)).trans ct) p).trans ?_;rw[D,dC (by bound)]
 unfold A N bE;apply(fD (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[fj,hL,eX];norm_num;linarith[h.big]
lemma en(hq:0<=q):E (-q)<=1-q+q^2/2:=by
 rw[nh,inv_le_iff_one_le_mul₀ (iB _)];let t:0<=1-q+q^2/2:=by nlinarith[bH (1-q)]
 linarith[O (quadratic_le_exp_of_nonneg hq) t,bH (q^2)]
def X(c:Mm)(G:Gr n):=(#(dW c G):Z)
lemma un(c:Mm)(G:Gr n):num (gU n c) (jU G)=X c G:=by
 unfold num X;congr 2;ext;simp[dW,gU]
lemma moM(h:bs n b x)(e:c+1=b)(hq:0<=q):(∑G:Gr n,E (q*(nu n c-X c G)))<=iE (Gr n)*E (q^2*nu n c/2+(q*nu n c)^2*N n^100/(n:Z)^2):=by
 subst b;let a:=lap (row h) hq (Subset.refl _);simp only[W,un,μeq] at a;simp_rw[mB,sub_eq_add_neg,<-jP,lB];rw[<-mS];refine(o a eP).trans ?_;rw[dZ,<-lB,<-lB];refine o (ee.mpr ?_) (NN _);let v:0<nu n c:=vp h;unfold D;simp only[es _ ((n:Z)^2)];linarith[O (en hq) v.le,O (fg (-q)) (show 0<=nu n c*N n^100*((n:Z)^2)⁻¹*q*nu n c by positivity)]
def sf(c:Mm)(G:Gr n):=n*(X c G-nu n c)<=N n^250*nu n c/4
lemma high(h:bs n b x):pr n (λG=>¬sf (b-1) G)<=1/1000:=by
 let c:=b-1;let v:=nu n c;let t:=N n;let l:10^8<=t:=(lg h).1;let tp:1<=t:=by linarith
 let p:0<v:=vp h;let np:=pn h;let q:=(n:Z)/(t^249*v);let qp:0<q:=by unfold q;positivity
 let eq:q*(t^249*v)=n:=bI _ (by positivity)
 let r:q^2*v/2<=1:=by
  let a:(n:Z)^2<=2*t^498*v:=(lg h).2.2;apply eG _ (show 0<t^498*v by bound)
  linarith[bZ (λu:Z=>u^2) eq]
 let s:(q*v)^2*t^100/(n:Z)^2<=1:=by
  rw[bW (by bound),N2,<-eq]
  linarith[o (fT tp (by decide:100<=498)) (bH (q*v))]
 let m:(∑G:Gr n,E (q*(v-X c G)))<=iE (Gr n)*(t/4)/1000:=by refine(moM h (eb h) qp.le).trans ?_;rw[hJ _ _ (1000:Z)];refine o ((ee.mpr (N1 r s)).trans ?_) (NN _);rw[lB];nlinarith[exp_one_lt_d9,iB 1]
 apply rare _ (λG=>E (q*(v-X c G))+q*(X c G-v)) (t/4) (by bound)
 ·intro G
  linarith[fg (q*(v-X c G))]
 ·intro G h
  let d:t^250*v/4<n*(X c G-v):=jI h;let f:=o d.le qp.le;apply eG _ np;linarith[bZ (λu:Z=>u*t) eq,O (iB (q*(v-X c G))).le np.le]
 unfold X;rw[aH,<-mS,bC,meanCount,sc,aD,kT];simp only[v,O1,ei,hO];exact m
def stb(R:aG n)(S:Mn (Gr n)):=∀G∈S,∀A⊆aI R,addBack (G,A)∈S
def fr(S:Mn (Gr n))(U:aG n):=S.filter λG=>jU G U
section
variable {S:Mn (Gr n)}
lemma L0(w:stb R S):stb (R\U) (fr S U):=by
 intro G h A a;obtain⟨g,i⟩:=mf h;refine fm ⟨w G g A ?_,(sub _).mpr ?_⟩
 ·exact a.trans (bD aO)
 rw[oa];intro B b;refine dm ⟨(sub _).mp i b,?_⟩;exact λy=>dl (er (by simp)) b (a y)
def ff(c:Mm)(q:Z)(i:Mm):=if i=c then E (-q)+cx c else 1
lemma fp(c:Mm)(q:Z)(i:Mm):0<ff c q i:=by have:=cE c;unfold ff;split<;>positivity
lemma ch(h:bs n (c+1) x):cx c*n<=1:=by
 let np:=pn h;unfold cx;apply(fD (by bound) zero_lt_one).mp
 simp (disch:=positivity) only[fj,eX,mY,d,cG];let e:=O h.bL.1 l2;push_cast at e;let r:1.9*log n<=c*log 2:=by linarith[h.big,(dN h.big).2.2.2.2,hI]
 let l:3<=(c:Z):=by nlinarith[h.big,hI,NN (α:=Z) c]
 nlinarith[h.big,hI]
def Y(c:Mm)(q:Z)(G:Gr n):=E (q*(nu n c-X c G))
def pt(c:Mm)(q:Z)(S:Mn (Gr n)):=∑G∈S,Y c q G
lemma pp(S:Mn (Gr n))(c:Mm)(q:Z):0<=pt c q S:=sn λ_ _=>eP
lemma fL(hq:0<=q)(w:stb R S)(u:U⊆R):pt c q (fr S U)<=cx #U*ff c q #U*pt c q S:=by
 let T:=fr S U;let I:=gU n c;let y(G:Gr n):Y c q G=E (q*nu n c)*W q I G:=by rw[Y,W,<-lB];unfold I;rw[un];ring_nf
 let f(P:Mo n):(∑G∈T,W q P G)<=cx #U*∑G∈S,W q P G:=by
  rw[fS (U:=U) rfl];apply fb hq;intro G hg;obtain⟨g,i⟩:=mf hg;exact⟨(sub _).mp i,λA a=>w G g A (a.trans (bD u))⟩
 unfold pt;simp_rw[y];rw[<-mS,<-mS,dZ];refine o ?_ eP;unfold ff;split
 next a=>
  let i:U∈I:=cm ⟨bT _,a⟩;let P:=I.erase U;let B:=∑G∈T,W q P G;let m:(∑G∈S,W q I G)=(∑G∈S,W q P G)-(1-E (-q))*B:=by
   rw[<-kv i];simp_rw[wi (mE _ _)];rw[bC,<-bv,<-mS]
   rfl
  let t:(∑G∈T,W q I G)=E (-q)*B:=by rw[<-kv i];unfold B;rw[mS];refine aX rfl λG hg=>?_;rw[wi (mE _ _),aZ (mf hg).2];unfold P;ring
  rw[a] at f;rw[m,t,a];let x:=f I;rw[m,t] at x;let cp:=(cE c).le;let b:0<=B:=sn λ_ _=>eP;linarith[o x cp,o (f P) (iB (-q)).le,o (ak (bH (E (-q))) b) cp]
 rw[mo];exact f I
def J(c s:Mm):=if s=0 then Icc 1 c else {c+1}
def de(a:Z)(K s:Mm):=if s=0 then (K:Z) else a
def C (c:Mm)(a:Z)(G:Gr n):Mm->Mm->aG n->Z
| 0,_,R=>if R=∅ then 1 else 0
| K+1,s,R=>(∑i∈J c s,∑U∈R.powersetCard i with jU G U,C c a G K (s-1) (R\U))/de a (K+1) s
variable {a:Z}
lemma dp(ha:0<a)(K s:Mm):0<de a (K+1) s:=by unfold de;split<;>positivity
lemma cp(ha:0<a)(c:Mm)(G:Gr n)(K s:Mm)(R:aG n):0<=C c a G K s R:=by
 induction K generalizing s R with
 | zero=>simp only[C];split<;>norm_num
 | succ K ih=>rw[C];exact N8 (sn λ_ _=>sn λ_ _=>ih ..) (dp ha ..).le
def F(c:Mm)(q z:Z):=∑i∈Icc 1 c,wt z i*ff c q i
lemma Fp(hc:1<=c)(hz:0<z)(q:Z):0<F c q z:=mh (λ_ _=>lQ (wt_pos hz _) (fp ..)) ⟨c,im ⟨hc,lR⟩⟩
def B(z f:Z)(K M:Mm):=(M.factorial:Z)*f^K/(K.factorial*z^M)
lemma bp{f:Z}(hz:0<z)(hf:0<f)(K M:Mm):0<B z f K M:=by unfold B;positivity
lemma rb{f:Z}(hz:0<z)(hf:0<f)(i K M:Mm):(M.choose i:Z)*(cx i*B z f K (M-i))<=B z f (K+1) M*(K+1:Z)*wt z i/f:=by
 rcases le_or_gt i M with h|h
 ·let v:=bZ (Nat.cast (R:=Z)) (Nat.choose_mul_factorial_mul_factorial h)
  rw[ku,ku] at v;let e:z^M=z^i*z^(M-i):=by rw[<-cr,kN h]
  unfold B cx wt;rw[nf,ku,dI,kj,iK,<-v,e];apply gN;field_simp
 rw[iW h,gE,eL];have:=bp hz hf (K+1) M;have:=wt_pos hz i;positivity
lemma cb(hc:1<=c)(e:c+1=b)(ha:0<a)(hz:0<z)(hq:0<=q)(w:stb R S)(u:s=0∨K*wt z b<=a*F c q z):(∑G∈S,Y c q G*C c a G K s R)<=pt c q S*B z (F c q z) K #R:=by
 let hf:=Fp hc hz q
 induction K generalizing s R S with
 | zero=>
  by_cases p:R=∅
  ·simp[C,p,pt,B]
  simp only[C,bA p,ei,sum_const_zero];exact ak (pp ..) (bp hz hf ..).le
 | succ K ih=>
  let L:=B z (F c q z) (K+1) #R;let gL:0<L:=bp hz hf ..;let y:s-1=0∨K*wt z b<=a*F c q z:=by have:=wt_pos hz b;push_cast at u;grind
  let p:=pp S c q;simp only[C,<-hJ,<-lS,mS];rw[fE,bW (dp ha K s)];refine aM (b:=∑i∈J c s,pt c q S*L*(K+1:Z)/F c q z*(wt z i*ff c q i)) ?_ ?_
  ·apply aE
   intro i hi;simp only[bv];rw[fE];refine aM (b:=∑_∈R.powersetCard i,pt c q S*ff c q i*(cx i*B z (F c q z) K (#R-i))) (aE λU hu=>?_) ?_
   ·obtain⟨v,r⟩:=mc hu
    rw[<-bv];refine(ih (L0 w) y).trans ((O (fL (c:=c) hq w v) (bp hz hf ..).le).trans ?_);rw[dV v,r];exact gN (by ring)
   rw[sc,aD,aP];let r:=o (rb hz hf i K #R) (ak p (fp c q i).le);unfold L;simp only[es] at r ⊢;linarith[r]
  rw[<-mS];unfold J de;split
  next r=>change _*F c q z<=pt c q S*L*_;rw[bI _ hf.ne',dI,kj]
  next r=>
   rw[sum_singleton,ff,bA (by omega),mo,e,du,bW hf]
   let j:=u.resolve_left r;push_cast at j;change _<=pt c q S*L*a*_;linarith[o j (ak p gL.le)]
end
variable {a:Z}
def df(j:Mm):Z:=if j=0 then 0 else if j=1 then 0.82 else if j=2 then 1.47 else
 if j=3 then 2.16 else if j=4 then 2.93 else if j=5 then 3.84 else j
lemma dw(j:Mm):0<=df (j+1)∧df (j+1)<=(df j+3/2-j)*(0.28*2^(j+1)):=by
 by_cases h:j<=5
 ·interval_cases j<;>norm_num[df]
 let m:(j:Z)+1<=0.42*2^(j+1):=by
  have y:6<=j:=by omega
  clear h
  induction j,y using Nat.le_induction with
  | base=>norm_num
  | succ j hj ih=>rw[iK,nB];linarith[NN (α:=Z) j]
 let a(i:Mm)(hi:5 < i):df i=i:=by unfold df;split_ifs<;>grind
 rw[a _ (by omega),a _ (by omega),nB]
 constructor<;>linarith
lemma sa(h:nK n M K c):Saddle M K c (zeta M K c):=saddleExists h.big h.low h.high
lemma c1(h:nK n M K c):1<=c:=by exact_mod_cast (by linarith[h.big]:(1:Z)<=c)
lemma tr(h:nK n M K c)(m:(M:Z)/K<c-3/2):wt (zeta M K c) (c+1)<=0.056*Hpoly c (zeta M K c):=by
 let z:=zeta M K c;let w:=ds c z;let hc:10000<=(c:Z):=by linarith[h.far,h.large]
 let cn:4<=c:=by exact_mod_cast (by linarith:(4:Z)<=c)
 let co:=c1 h;obtain⟨hz,r⟩:=sa h;let wp:=pP co hz;let u:=z/((c+1:Z)*2^c);let eq(i:Mm)(hi:i<=c):(c+1:Z)*(u*2^(c-i))*w i=(i+1:Z)*w (i+1):=by
  let t:-d (i+1)=-d i-i:=by unfold d;rw[cG,cG,nB];ring
  unfold u w ds wt;rw[nf,ku,nB,t,rpow_sub (by norm_num:(0:Z)<2),fH,iK,show(2:Z)^c=2^(c-i)*2^i by rw[<-cr,nsA hi]]
  field_simp
 let a:u<=0.28:=by
  by_contra! hu;let f:=λi:Mm=>df (c-(i-1))*w (i-1);let step(i:Mm)(hi:i∈Icc 1 c):((c:Z)-i-3/2)*w i<=f (i+1)-f i:=by
   obtain⟨p,y⟩:=mi hi;let j:=c-i;let t:c-(i-1)=j+1:=by omega
   let a:0<w (i-1):=wp _;let v:(0.28:Z)*2^(j+1)*w (i-1)<=w i:=by
    let d:=eq (i-1) (by omega);rw[nsA p,gX p,kj,t] at d
    apply gs _ (by bound:0<(c:Z)+1)
    let p:0<w i:=wp _;linarith[O (Cl y) p.le,O hu.le (show 0<=((c:Z)+1)*2^(j+1)*w (i-1) by positivity)]
   obtain⟨d,b⟩:=dw j;unfold f;rw[kA,t,<-gX y];change ((j:Z)-_)*_<=df j*_ - _;linarith[o v (nonneg_of_mul_nonneg_left (d.trans b) (by bound)),O b a.le]
  let g:=aE step;let ii:Icc 1 c=Ico 1 (c+1):=by ext;simp
  rw[ii,sum_Ico_sub f (by omega),<-ii] at g;let t:f (c+1)=0:=by simp[f,df]
  let d:0<=f 1:=ak (by unfold df;split_ifs<;>norm_num) (wp _).le
  let b:(∑i∈Icc 1 c,w i)=1:=probSum co hz;simp only[nI,bC,<-mS,b] at g;change (∑i∈Icc 1 c,(i:Z)*w i)=_ at r;linarith
 let l(i j:Mm)(s:i+j=c)(y:j<=3):0.999*w (i+1)<=0.28*2^j*w i:=by
  let v:=eq i (by omega);rw[show c-i=j by omega] at v
  apply gs _ (by bound:0<(c:Z)+1);let m:=O a (show 0<=2^j*w i from ak (by bound) (wp _).le)
  let p:0<w (i+1):=wp _;let f:(c:Z)<=i+3:=by norm_cast;omega
  linarith[o m (NN c),O f p.le,O hc p.le]
 apply(bW (Hpos co hz)).mp;obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le' cn;let a:0<=∑i∈Icc 1 j,w i:=sn λi _=>(wp _).le;let e:(∑i∈Icc 1 (j+4),w i)=1:=probSum co hz;change w (j+4+1)<=_;iterate 4 rw[sum_Icc_succ_top (by omega)] at e
 linarith[l (j+4) 0 rfl (by decide),l (j+3) 1 rfl (by decide),l (j+2) 2 rfl (by decide),l (j+1) 3 rfl (by decide)]
lemma cL(G:Gr n)(ha:0<a){r:Z}(T:Mo n)(i:gB G T)(f:∀U∈T,U⊆R∧#U∈J c s∧r<=C c a G K (s-1) (R\U)):(#T:Z)*r<=C c a G (K+1) s R*de a (K+1) s:=by
 rw[C,bI _ (dp ha ..).ne',<-aD,<-sc];rw[<-hH (g:=λU:aG n=>#U) (λU h=>(f U h).2.1)];refine aE λj _=>aM ?_ (ao (s:=T.filter (λU=>#U=j)) ?_ (λ_ _ _=>cp ha ..))
 ·exact aE λU h=>(f U (mf h).1).2.2
 intro U h;obtain⟨v,e⟩:=mf h;exact fm ⟨cm ⟨(f U v).1,e⟩,i U v⟩
lemma ur(d:ev P)(a:U∈P):fz (P.erase U)=fz P\U:=by ext v;simp only[fz,bN,id_eq,eW,ag];let l V (y:V∈P)(h:V≠U)(p:v∈V):=dl (d y a h) p;grind
lemma cN(ha:0<a)(m:Q∈kJ R K c)(i:gB G Q):1<=C c a G K 0 R:=by
 induction K generalizing R Q with
 | zero=>obtain⟨_,_,l,u,_⟩:=mf m;rw[gx.mp u] at l;simp[C,<-l,fz]
 | succ K ih=>
  obtain⟨_,d,l,u,f⟩:=mf m;apply eG _ (dp ha K 0);refine aM ?_ (cL G ha (r:=1) Q i ?_)
  ·simp[de,u]
  intro U h;refine⟨l ▸ λv hv=>bm ⟨U,h,hv⟩,by simpa[J] using f U h,ih (Q:=Q.erase U) (fm ⟨hR _,λ_ a _ b=>d (me a) (me b),?_,?_,λV a=>f V (me a)⟩) (λV a=>i V (me a))⟩
  ·rw[ur d h,l]
  rw[eB h,u,kA]
lemma mr(ha:0<a)(d:ev P)(i:gB G P)(p:#P<=k)(m:Q∈kJ (cC P) (k-#P) c)(v:gB G Q)
 {T:Mo n} (t:T⊆P)(f:∀U∈T,#U=c+1)(r:s=0∨a<=((#T+1-s:Mm):Z))(A:Mn (Mo n))(b:∀B∈T.powersetCard s,P\B∈A):1<=∑B∈A,C c a G (k-#B) s (cC B):=by
 let g:=λB:Mo n=>P\B;let ex(s:Mm)(B:Mo n)(h:B⊆T)(q:#B=s):(s.factorial:Z)/a^s<=C c a G (k-#(g B)) s (cC (g B)):=by
  induction s generalizing B with
  | zero=>simpa[g,gx.mp q] using cN ha m v
  | succ s ih=>
   let z:=h.trans t;let c0:=aC z;let u:k-#(g B)=k-#P+s+1:=by unfold g;rw[dV z];omega
   rw[u];apply eG _ (dp ha (k-#P+s) (s+1));refine aM ?_ (cL G ha (r:=s.factorial/a^s) B (λU j=>i U (z j)) ?_)
   ·rw[q,nf,ku,iK,de,bA (by omega)];field_simp;rfl
   intro U j;refine⟨?_,by simp[J,f U (h j)],?_⟩
   ·intro x y;refine dm ⟨hR _,?_⟩;intro e;obtain⟨V,w,l⟩:=Q8 e
    exact dl (d (z j) (md w).1 (by rintro rfl;exact(md w).2 j)) y l
   let a:=ih (B.erase U) ((fV ..).trans h) (by rw[eB j,q,kA])
   let l:cC (g (B.erase U))=cC (g B)\U:=by ext;simp only[g,cC,fz,ag,bN,eW,id_eq];have:=z j;grind
   rw[l,show k-#(g (B.erase U))=k-#P+s by unfold g;rw[dV ((fV ..).trans z),eB j];omega] at a
   rwa[kA]
 let y:1<=∑_∈T.powersetCard s,(s.factorial:Z)/a^s:=by
  rw[sc,aD,aP,<-hJ,dC (by bound),N2];rcases r with r|r
  ·simp[r]
  refine(kI ha.le r s).trans ?_;let e:=jW #T s;rw[Nat.descFactorial_eq_factorial_mul_choose,cY] at e;exact_mod_cast e
 let e:(T.powersetCard s).image g⊆A:=image_subset_iff.mpr b;refine y.trans (aM ?_ (ao e (λ_ _ _=>cp ha ..)));rw[gV]
 ·exact aE λB h=>ex s B (mc h).1 (mc h).2
 intro B h D w eq;let j:=bZ g eq;unfold g at j
 rwa[kE ((mc h).1.trans t),kE ((mc w).1.trans t)] at j
lemma fl(hc:1<=c)(hz:0<z)(hq:0<=q):log (F c q z)-log (Hpoly c z)<=-q*ds c z c+q^2/2+cx c:=by
 let hp:=Hpos hc hz;let h:=cX (kL (Fp hc hz q) hp);rw[ko (Fp hc hz q).ne' hp.ne'] at h;let e:F c q z=Hpoly c z+wt z c*(E (-q)+cx c-1):=by
  unfold F Hpoly;rw[<-sub_eq_iff_eq_add',<-bC,iO c (im ⟨hc,lR⟩)]
  ·rw[ff,aZ rfl];ring
  exact λi _ hi=>by simp[ff,hi]
 refine h.trans ?_;rw[e,mG,div_self hp.ne',O3];change 1+ds c z c*_-1<=_;let d:=(pP hc hz c).le;let a:=probMax hz (im ⟨hc,lR⟩);linarith[o (en hq) d,O a (bH q),O a (cE c).le]
lemma tpP(h:nK n M K c)(kn:K<=n):0<tc M K c∧tc M K c<=n:=by
 let co:=c1 h;let hz:=(sa h).1;let p:=pP co hz c;unfold tc;exact⟨lQ h.kp p,by nlinarith[h.kp,probMax hz (im ⟨co,lR⟩),Cl (α:=Z) kn]⟩
lemma L1(h:bs n b x)(e:c+1=b)(g:nK n M K c)(kn:K<=n)(hq:0<=q)(l:q*nu n c<=n):let z:=zeta M K c
 log (B z (F c q z) K M)<=S M K c-q*tc M K c+6+log n:=by
 subst b;intro z;let hc:=c1 g;let hz:0<z:=(sa g).1;let p:=Fp hc hz q;let f:=fl hc hz hq;let u:=(facLog (P6 g.mp)).2;let v:=(facLog (P6 g.kp)).1;let np:=pn h;let t:=h.small.2.2.2;let i:K*q^2<=4:=by
  let va:0<nu n c:=vp h;let d:(n:Z)*q<=2*N n^498:=by apply eG _ va;rw[aT];let a:=(lg h).2.2;rw[kA] at a;linarith[o l np.le]
  refine(O (Cl kn) (bH q)).trans ?_;apply gs _ np;let y:=fT (show 1<=N n by linarith) (by decide:996<=1000)
  rw[(lg h).2.1] at y;linarith[y,kI (ak np.le hq) d 2]
 let m:=o f g.kp.le;simp (disch:=positivity) only[B,ko,fj,hL];unfold S tc;unfold z at*;linarith[gL g.mp g.ml,ch h,O (show(K:Z)<=n from Cl kn) (cE c).le]
def pc(k:Mm):=0.054*(k:Z)
def rt(n b k j:Mm)(x:Z):=if x<=996/1000 then tc (n-b*j) (k-j) (b-1)/nu n (b-1) else 0
def ok(b k j s:Mm)(x:Z)(P:Mo n):=let z:=zeta #(cC P) (k-j) (b-1)
 nK n #(cC P) (k-j) (b-1)∧#P=j∧(x<=996/1000->#(cC P)=n-b*j)∧(s=0∨((k-j:Mm):Z)*wt z b<=pc k*F (b-1) (rt n b k j x) z)
def lw(b k:Mm)(x:Z)(G:Gr n):=score b x k (dW b G)< -th n x
def mx(b k j s:Mm)(x:Z)(G:Gr n):=(if x<=996/1000 then mT (dW b G) j else jR b (dW b G) (iy (x-1))).filter
  λP=>lw b k x G∧ok b k j s x P
def iP(b k j s:Mm)(x:Z)(P:Mo n):=univ.filter λG:Gr n=>P∈mx b k j s x G
lemma pz(b k:Mm)(x:Z)(H:Mo n):0<ZZ b k H (iy (x-1)):=by
 apply mh (λ_ _=>iB _);let p:0<=iy (x-1):=by unfold iy;positivity
 exact⟨∅,fm ⟨pm (kq _),by simp[ev],by simpa[fz] using ak p (NN n)⟩⟩
lemma KD{D:Gr n}(l:G<=D)(p:lw b k x G):lw b k x D:=by
 let s:=family_mono l b;refine lt_of_le_of_lt ?_ p;unfold score;split
 ·exact sparseMono b k s
 refine gL (pz ..) (ao ?_ (λ_ _ _=>eP));simp only[jR,nF,jB,gw,bF,ac] at*;grind
lemma w5:stb (cC P) (iP b k j s x P):=by
 intro G h B v;let D:=addBack (G,B);let y:G<=D:=off_le (by simp[D,oa])
 have t(U:aG n)(a:U∈P)(V:aG n)(l:V⊆U)(f:V∈dW b G):V∈dW b D:=by
  obtain⟨g,j,i⟩:=mf f;refine fm ⟨g,j,(sub V).mpr ?_⟩;unfold D;rw[oa];let r:V∩cC P=∅:=by ext;simp[cC,fz];grind
  exact λ_ w=>dm ⟨(sub V).mp i w,λu=>dl (er (by simp[r])) w (v u)⟩
 obtain⟨g,l,i⟩:=mf (mf h).2;refine fm ⟨hR _,fm ⟨?_,KD y l,i⟩⟩;split_ifs at g ⊢<;>simp only[mT,jR,ac,gw,nF,jB,bF,ah] at*<;>grind
def bl(b k j:Mm)(x:Z)(P:Mo n):=if x<=996/1000 then Dscore n (n-b*j) (k-j) (b-1) else logWt b k P
lemma pay(G:Gr n):(∑P∈mx b k j s x G,E (bl b k j x P))<=E (-th n x):=by
 rcases (mx b k j s x G).eq_empty_or_nonempty with r|⟨P,p⟩
 ·simp[r,eP]
 obtain⟨t,u,_⟩:=mf p;unfold lw score at u;refine aM (ao (aJ _ _) (λ_ _ _=>eP)) ?_;by_cases e:x<=996/1000
 ·rw[aZ e] at t u
  let H:=dW b G;let a:j∈maxSet H:=by obtain⟨g,f,_⟩:=mf t;exact fm ⟨S4 (by unfold H;have:=aC (mp g);omega),P,t⟩
  let m:(0:Z)< #(mT H j):=P7 (P9 ⟨P,t⟩);simp only[bl,aZ e,sc,aD];simpa[lB,exp_log m,cY] using ee.mpr ((valUpper (J:=H) (i:=j) a lR b k).trans u.le)
 rw[bA e] at u;let y:=ee.mpr u.le;rw[exp_log (pz ..)] at y;simp only[bl,bA e];exact y
lemma cq(p:ok b k j s x P)(h:bs n b x)(w:Win n k):let q:=rt n b k j x
 0<=q∧q*nu n (b-1)<=n∧q*nu n (b-1)*N n^250<=n*th n x∧S #(cC P) (k-j) (b-1)-q*tc #(cC P) (k-j) (b-1)+q^2*nu n (b-1)/2=bl b k j x P:=by
 intro q;let v:=vp h;unfold q rt bl th;split
 next e=>
  let a:=tpP p.1 ((cJ k j).trans w.2.1);rw[<-p.2.2.1 e,bI _ v.ne'];refine⟨(kL a.1 v).le,a.2,?_,?_⟩
  ·rw[cW];norm_num[thinT];exact O a.2 (by unfold bE;positivity)
  unfold Dscore tc;field_simp;ring
 simp[logWt,p.2.1];unfold bigT bE;positivity
def cT(b k s:Mm)(G:Gr n)(P:Mo n):=C (b-1) (pc k) G (k-#P) s (cC P)
lemma aw(w:Win n k):AtWindow n k:=⟨k,lR,mQ _,w⟩
lemma pk(w:Win n k):0<pc k:=by
 let p:0<k:=by have:=w.1;omega
 unfold pc;positivity
lemma bP(h:bs n b x)(w:Win n k)(P:Mo n):let q:=rt n b k j x;let T:=iP b k j s x P
 (∑G∈T,Y (b-1) q G*cT b k s G P)<=∑G∈T,Y (b-1) q G*(E (6+log n-q^2*nu n (b-1)/2)*E (bl b k j x P)):=by
 intro q T;rcases T.eq_empty_or_nonempty with r|⟨G,g⟩
 ·simp[r]
 let p:=(mf (mf g).2).2.2;obtain⟨a,l,_,d⟩:=cq p h w;let e:=eb h;let v:=p.1;let z:=(sa v).1;unfold cT;rw[p.2.1,<-sM];refine(cb (c1 v) e (pk w) z a w5 p.2.2.2).trans (o ?_ (pp ..));let hc:=c1 v;rw[<-lB,<-log_le_iff_le_exp (bp z (Fp hc z q) ..)];unfold q;linarith[L1 h e v ((cJ k j).trans w.2.1) a l,d]
def ct(b k j s:Mm)(x:Z)(G:Gr n):=∑P∈mx b k j s x G,cT b k s G P
lemma moN(h:bs n b x)(w:Win n k):let q:=rt n b k j x
 (∑G:Gr n,Y (b-1) q G*ct b k j s x G)<=(∑G:Gr n,Y (b-1) q G)*(E (6+log n-q^2*nu n (b-1)/2)*E (-th n x)):=by
 intro q;let a:=aE (s:=univ) λP _=>bP (j:=j) (s:=s) h w P;simp only[iP,bv] at a
 conv_rhs at a=>rw[fE]
 rw[fE] at a;simp[<-mS] at a;rw[sM];exact a.trans (aE λG _=>o (o (pay G) eP) eP)
def rk(b k j s:Mm)(x:Z)(G:Gr n):=sf (b-1) G∧1<=ct b k j s x G
lemma bu(h:bs n b x):6+log n+N n^100+4*log (n+1:Z)<=3*th n x/4:=by
 let a:=h.small.2.2.2;let i:=fT (show 1<=N n by linarith) (by decide:1<=100)
 rw[jO] at i;let y:1000*N n^100<=th n x:=by
  refine aM (b:=N n^101) ?_ ?_
  ·rw[pow_succ' (N n) 100];exact O a (by bound)
  rw[cW,th];split<;>apply jv (by linarith[(bw h).1])<;>norm_num
 let l:=pn h;let t:=gL (by positivity) (show(n:Z)+1<=2*n by linarith[(bw h).1])
 rw[fj (by norm_num) l.ne'] at t;linarith[h.small.2.2.1,hI]
lemma JQ(h:bs n b x)(w:Win n k):pr n (rk b k j s x)<=E (-4*log (n+1:Z)):=by
 let q:=rt n b k j x;let v:=nu n (b-1);let t:=th n x;let R:=univ.filter (rk (n:=n) b k j s x);rcases R.eq_empty_or_nonempty with e|⟨G,g⟩
 ·change (#R:Z)/_<=_;simp[e,eP]
 let l:=(mf g).2.2;obtain⟨P,p⟩:(mx b k j s x G).Nonempty:=by
  by_contra! a;simp[ct,a] at l;linarith
 obtain⟨y,r,u,_⟩:=cq (mf p).2.2 h w;let qp:0<=q:=y;let e:(∑G∈R,E (-t/4))<=∑G:Gr n,Y (b-1) q G*ct b k j s x G:=by
  refine aM ?_ (ao (bT R) (λG _ _=>ak eP (sn λ_ _=>cp (pk w) ..)));apply aE;intro D g;obtain⟨a,c⟩:=(mf g).2;refine aM ?_ (gy eP c);apply ee.mpr;apply gs _ (pn h);unfold sf at a;unfold t q at*;linarith[o a qp]
 rw[sc,aD] at e;let a:=moM h (eb h) qp;let c:=(e.trans (moN h w)).trans (O a (by bound))
 rw[aT,<-lB,<-lB] at c;let u:(q*v)^2*N n^100/(n:Z)^2<=N n^100:=by rw[bW (sq_pos_of_pos (pn h)),cY (N n^100)];gcongr;exact ak qp (vp h).le
 change (#R:Z)/_<=_;rw[bW (by positivity),cY];apply eG _ (iB (-t/4));rw[aT,<-lB]
 refine c.trans (o (ee.mpr ?_) (NN _));unfold q v t at*;linarith[bu h]
def kp(k:Mm):=55*k/1000
lemma ca(h:bs n b x)(w:Win n k):pc k+N n^530<=kp k∧ ((b:Z)+1)*kp k<=iy (x-1)*n∧ ((n:Z)+1)<=((b:Z)-5/2)*k+5/2*kp k:=by
 obtain⟨m,d,r⟩:=windowScale h (aw w);let a:(1000:Z)*kp k<=55*k:=by norm_cast;unfold kp;omega
 let y:55*(k:Z)<=1000*kp k+1000:=by norm_cast;unfold kp;omega
 let np:=pn h;let v:=(lg h).1;let tp:1<=N n:=by linarith
 let j:2000*N n^530<=k:=by
  apply gs _ (by linarith:0<N n)
  refine aM ?_ (r.trans (O (by linarith[h.gap.1,h.small.2.1]:g n+1/100<=N n) (NN _)))
  rw[<- (lg h).2.1];linarith[fT tp (by decide:532<=1000),O (show 2000<=N n by linarith) (show 0<=N n^531 by positivity)]
 let kt:=fW (n:=530) tp;let l:0.054*(k:Z)+N n^530<=kp k:=by linarith
 refine⟨l,?_,?_⟩
 ·let p:0.056<=iy (x-1):=by unfold iy;split_ifs<;>norm_num
  let z:0.055*((b:Z)+1)<=0.056*(g n-1/100):=by linarith[h.gap.2,h.bL.1,(dN h.big).1]
  linarith[o a (show 0<=(b:Z)+1 by positivity),O z (NN k),O p np.le]
 linarith[O h.gap.1 (NN k),NN (α:=Z) k]
lemma uc(d:ev P):#(fz P)=∑U∈P,#U:=iC (show(P:Set (aG n)).PairwiseDisjoint id from d)
lemma lc(P:Mo n):#(cC P)=n-#(fz P):=by rw[cC,dV (bT _),bB]
lemma vd(h:bs n b x)(w:Win n k)(p:Limited b x G)(hx:¬x<=996/1000)(l:lw b k x G)(u:P⊆nF b (dW b G))(d:ev P)(m:#P=j)(i:j<=kp k)(r:s=0∨j=kp k):P∈mx b k j s x G:=by
 let e:=eb h;let f:∀U∈P,b<= #U∧#U<=b+1:=by simp only[jB,nF,dW,bF,ac] at u;grind
 let cl:#P*b<= #(fz P):=by rw[uc d];simpa using aE λU h=>(f U h).1
 let cu:#(fz P)<= #P*(b+1):=by rw[uc d];simpa using aE λU h=>(f U h).2
 obtain⟨y,t,z⟩:=ca h w;let U:P∈jR b (dW b G) (iy (x-1)):=by refine fm ⟨pm u,d,aM (Cl cu) ?_⟩;rw[m,cY];push_cast;exact(o (Cl i) (by bound)).trans t
 let g:=afterDense h (aw w) (extraBound h p) rfl U;rw[m] at g;let st:=stats h.big g;rw[mx,bA hx];refine fm ⟨U,l,st,m,λu=>(hx u).elim,?_⟩;rcases r with r|r
 ·exact Or.inl r
 right
 let kn:j<=k:=by have:=g.2.2.1;omega
 let y':pc k<=j:=by rw[r];linarith[bH (N n^265)]
 let m':(#(cC P):Z)/↑(k-j:Mm)<((b-1:Mm):Z)-3/2:=by
  let c:#(cC P)+j*b<=n:=by
   let q:=gA (fz P);rw[kW] at q;rw[lc];rw[m] at cl;omega
  rw[div_lt_iff₀ st.kp,gX kn,gX (by omega:1<=b),kj];rw[<-r] at z;let v:=Cl (α:=Z) c;push_cast at v;linarith
 let z:=zeta #(cC P) (k-j) (b-1);let hz:0<z:=(sa st).1;let t':=tr st m';rw[e] at t';rw[rt,bA hx];let ge:Hpoly (b-1) z<=F (b-1) 0 z:=by
  refine aE λi hi=>gy (wt_pos hz i).le ?_;unfold ff;split<;>simp[(cE (b-1)).le]
 refine(o t' st.kp.le).trans (aM ?_ (o ge (pk w).le));rw[<-aT];apply O _ (Hpos (c1 st) hz).le;rw[gX kn];unfold pc at*;linarith[NN (α:=Z) k]
lemma get(h:bs n b x)(w:Win n k)(p:Limited b x G)(t:Tame b x (dW b G))(l:lw b k x G)(a:Finish b k G):∃j≤n,∃s≤n,1<=ct b k j s x G:=by
 obtain⟨P,u,d,f,Q,m,v⟩:=a;let e:=eb h;let i:gB G P:=λU y=>availProper (bh h) (show G∈dE b (dW b G) from fm ⟨hR _,rfl⟩) U (u y);let g:=f.trans w.2.1;let H:=dW b G;by_cases hx:x<=996/1000
 ·let sub:P⊆H:=by
   let z:=p.2.2;rw[aZ hx] at z;intro U a;rcases mu (u a) with y|y
   ·exact y
   let r:U∈dW (b+1) G:=fm ⟨hR _,(mf y).2.1,i U a⟩;simp[z] at r
  let r:#(cC P)=n-b*#P:=by let q:∀U∈P,#U=b:=λU y=>(mf (sub y)).2.1;rw[lc,uc d];simp[aX rfl q,cY]
  let y:P∈mx b k #P 0 x G:=by
   rw[mx,aZ hx];rw[Tame,aZ hx] at t;let j:=afterMore h hx (aw w) t ((aC sub).trans (mQ _));rw[<-r] at j;exact fm ⟨fm ⟨pm sub,rfl,d⟩,l,stats h.big j,rfl,λ_=>r,Or.inl rfl⟩
  exact⟨#P,g,0,by omega,(cN (pk w) m v).trans (gD (f:=cT b k 0 G) (λ_ _=>cp (pk w) ..) y)⟩
 let T:=P∩H;let s:=#P-kp k;let j:=#P-s;let a:(#(P\H):Z)<=N n^530:=by
  norm_num[cW];exact(Cl (aC (dk u (Subset.refl H)))).trans
   (extraBound h p)
 let t0:#(P\H)+#T= #P:=bO P H;let r:s=0∨pc k<=((#T+1-s:Mm):Z):=by
  by_cases t:s=0
  ·exact .inl t
  right
  let v:=Cl (α:=Z) (show kp k<=#(P\H)+(#T+1-s) by omega);push_cast at v;linarith[(ca h w).1]
 refine⟨j,by omega,s,by omega,mr (c:=b-1) (pk w) d i f m v (show T⊆P from aN) (λU a=>by rw[e];exact(mf (Q2 a).2).2.1)
  r (mx b k j s x G) ?_⟩
 intro B p';obtain⟨a,b⟩:=mc p';exact vd h w p hx l (aO.trans u) (λ_ a _ b=>d
   (md a).1 (md b).1) (by rw[dV (a.trans aN),b]) (by omega) (by omega)
lemma aS:Scarce:=by
 filter_upwards with n
 intro b x h;let I:=range (n+1);let T:=(I×ˢI×ˢI).filter λi=>Win n i.1;let f:=λi:Mm×Mm×Mm=>rk (n:=n) b i.1 i.2.1 i.2.2 x;let z:=E (-4*log (n+1:Z));refine aM (prMono ?_) ((unionPr _ (λG=>∃i∈T,f i G)).trans ((N1 (high h) ((coverPr T _ f (λ_ a=>a)).trans ((aE (g:=λ_=>z) (λi hi=>JQ h (mf hi).2)).trans ?_))).trans (by norm_num:(1:Z)/1000+1/100<=1/50)))
 ·rintro G ⟨p,t,k,w,l,a⟩
  by_cases e:sf (b-1) G
  ·obtain⟨j,u,s,r,d⟩:=get h w p t l a
   exact Or.inr ⟨(k,j,s),by simp[T,I,w,w.2.1,u,r],e,d⟩
  exact Or.inl e
 rw[sc,aD];refine(O (Cl (aC (aJ _ _))) eP).trans ?_;simp only[I,iT,card_range,ku,nB];rw[jP,nh,show(4:Z)=↑(4:Mm) by norm_num,exp_nat_mul,exp_log (by bound)]
 field_simp;linarith[(dN h.big).2.2.2.1,h.big]
end
end Sc
lemma Scarce_holds:Scarce:=Sc.aS
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156.DX
open Filter Classical Real Finset
noncomputable section
open Fintype renaming equivFin->jf
open _root_ renaming abs_sum_le_sum_abs->Kf,div_nonneg->Kl,zero_lt_one->Kp,propDecidable->Ku,sub_nonneg->Kv,HasDerivAt->Kz,abs_le->Ld,le_trans->K,le_of_le_of_eq->Et,zero_le_two->Pq,le_rfl->Pr,zero_le_one->Pt,one_le_two->PA,div_le_div_of_nonneg_right->PB,div_le_div_of_nonneg_left->PC,one_mul->PD,mul_one->PE,add_le_add->PG,le_antisymm->PJ,insert->PU,Disjoint->PV,Nat->X,Real->F,zero_lt_two->Ja,Finset->XA
open Finset renaming filter_eq_empty_iff->Gc,prod_le_prod->Gn,prod_one_add->Gp,prod_singleton->Gs,sum_fiberwise->Hl,univ_inter->Sh,sum_le_sum->Q,mul_sum->So,sum_nonneg->St,sum_const->Su,sum_mul->Sx,prod_nonneg->SN,univ->o,prod_insert->Xr,prod_mul_distrib->Xt
open Real renaming exp_log->Lk,one_le_rpow->Ll,exp_nat_mul->Lp,log->m,exp->Lr,exp_le_exp->Dd
open OMA.S_erdos_1156 renaming L->Le2,famSub->Lu,absent->Lz,logWt->Mc,Graph->E,Block->I,Fam->N,family->u,castNN->Du,inside->y,pairs->T,addBack->Dy,off_addBack->Dz,off_le->DB,goodPack->DG,layer->DH,coverPr->DK,prMono->DM,unionPr->DN,powN->O,fair->Y,free->J,mulR->C,off->Jr,pwr->Jk
alias L:=mulL
alias⟨Z,DZ⟩:=ac
alias⟨Fa,Fb⟩:=ag
alias⟨Fc,Fd⟩:=ah
alias⟨Fe,Ff⟩:=Ld
alias⟨Fg,Fh⟩:=mem_inter
alias⟨Fi,Fj⟩:=bF
alias⟨Fk,Fl⟩:=gw
alias⟨Fm,Fn⟩:=bN
alias⟨Fo,Fp⟩:=eW
alias⟨Fq,Fr⟩:=Finset.disjoint_left
alias⟨Fs,Ft⟩:=eg
alias⟨Fu,Fv⟩:=mem_product
section
variable{n:X}(b k l j r i g':X)(x p:F)(H U':N n)(f:I n->F)(D' T':N n)(m':I n->F)(B':I n->N n->Prop)(G:E n)(P:N n)(v:Fin n)(s':F)(e U V W:I n)(R S:N n)(z:F)(bQ:N n->Prop)
def Qa(n b:X)(p:F):=jR b (gU n b) p
def a:=if P∈jR b H p then Lr (Mc b k P)/ZZ b k H p else 0
def A:=a b k p (u b G)
def sg:F:=1-2*(if e∈Jr G then 1 else 0)
def df:=∑e∈T (cC P),sg G e
def Qe(n:X)(z:F):=min (n:F) (max 0 z)
def t:=if e∈T (cC P) then Qe n (df G P) else 0
def Qg:=∑P,A b k p G P*(sg G e*t G P e)
def Qh:=∑P,A b k p G P*(if e∈y P then (n:F) else 0)
def Qm:=-(∑e∈T (cC P),ny b H e)
def Qn(n:X)(z:F):=z*Qe n z
def Qq:=av (dE b H) (λ G=>Qn n (df G P))
def Qv:=fz (P.filter λ V=>¬PV W V)
def nb:=W.filter λ w=>({v,w}:I n)∈y P
def QD:=(gU n (l+j)).filter λ U=>#(U∩V)=l∧∀W∈P,W≠V->1000*#(U∩W)<=499*b+5*l
def w(P:N n)(V U:I n):=Y (J P U)*8^#(U∩(fz P\V))
def QH:=68*b<=100*#(U\cC P)∧∀V∈P,¬U⊆V
def QQ:=num H (QH b P)
def QT:=Qq b H P+(n:F)^2*QQ b H P
def QV:=∑P,A b k p G P*QT b (u b G) P
def Wa(n:X):=O n (1/50000)
def Wf:=r<=4∧g'<=2∧151/100-998/1000*r<=z∧-996/1000*g'<=z
def Wi(n b:X):=gU n b∪gU n (b+1)
def Wj:=Wa n*cx #U
def Wk:=(2:F)^d #(V∩U)
def Wv:=U∈Wi n b∧∃e∈T U,(T U\({e}:N n))⊆Jr G∧(#U=b->e∈Jr G)
def M:=(Wi n b).filter λ U=>
 Wv b G U∧∀V:I n,Wv b G V-> U⊆V->V=U
def WD:=∀V∈T',Wv b G V
def WI:=∀U∈M b G,∀V∈M b G,V≠U->#(V∩U)<=3
def WJ:=∃U∈M b G,#U=i∧∃V∈M b G,V≠U∧4<=#(V∩U)∧#(V∩U)+g'<=#V
def WN:=WI b G∧∀U∈M b G,#((M b G).filter (nA U))<=3
def WR:=WI b G∧T'⊆M b G∧i<=#((M b G∩D')\T')
def WU:=if WN b G then ∏V∈D'∩M b G,(1+m' V) else 0
def WX:=(Wi n b).filter λ V=>
 2<=#(V∩U)∧#(V∩U)<#V
def WY:=Wk U V*(O n (48/100)+if 3<=#(V∩U) then O n (96/100) else 0)
def Rf:=(Wi n b).filter λ V=>v∈V
def Rh(n:X)(x:F):=O n (max 0 (x-1)+1/10000)
def Ri(n b:X)(x:F):=Rh n x/((b:F)+1)^2
def vg:=num (y (u b G)) (λ e=>v∈e)<=Rh n x
def ok:=∀U∈gY b H,¬J H U⊆R
def Rn:=∑e∈J H o,if e∈Jr G then f e else 0
def Ro:=∑G∈dE b H,Lr (Rn H f G)
def D:=(∑G∈dE b H with bQ (Jr G),Lr (Rn H f G))/Ro b H f
def Rq:=1/(1+Lr (-z))
def qp:=∏e∈S,Rq (f e)
def RA(P:Prop):F:=if P then 1 else 0
def RH:=jf (I n) V<jf (I n) W
def RI:=B' V R∧∀W∈T',RH W V->¬B' W R
def RQ:=(eF b H).filter λ U=>e∈J H U
def RR:=(J H U).erase e⊆R
def RS:=D b H f (λ R=>e∈R)
def RT:=D b H f (λ R=>∃U∈RQ b H e,RR H e U R)
def RW:=(iA b H).filter λ U=>e∈J H U
def RY:=¬PV (J H V) U'
def RZ:=(gY b H).filter λ V=>V≠U∧RY H (J H U) V∧(e∉J H V∨V∈eF b H∧RH V U)
def Ta:=J H V\J H U
def Tb:=e∉R∧∀V∈RZ b H e U,¬Ta H U V⊆R
def B(n:X):=O n (-48/100)
def Tf(n:X):=O n (-99/100)
def Tg:=∀e∈J H o,|f e|<=Tf n
def Th:=(eF b H).filter λ V=>V≠U∧RY H (J H U) V
def Ti:=(Th b H U).filter λ V=>3<=#(V∩U)
def Tj:=∑V∈iA b H with RY H (J H U) V,Y (Ta H U V)
def Tk:=∑V∈RW b H e,Y (J H V)
def TM:=(gU n b).filter λ V=>e∈T V
def Ya:=(gY b H).filter λ W=>W≠V∧RY H (J H V) W
def Ye:=(RZ b H e U).filter λ V=>
 V∈eF b H∧#(V∩U)<=2
def Yi:=Y (Ta H U V)*(if e∈J H V then 1 else 1/2)
def Yj:=Ta H U V⊆R∧e∉R
def Yq:=∑V∈Ye b H e U,Yi H e U V
def Yr:=∑V∈Th b H U,Y (Ta H U V)*Tj b H V
def Ys:=B n^2+Tj b H U+Yr b H U
def Yx:=∑U∈RQ b H e,Y ((J H U).erase e)*(1-Yq b H e U)
def Yy:=∑U∈RQ b H e,Y (J H U)*Ys b H U
def YG:=∑U∈TM b e with ¬PV (T U) (y H),cx b
def xi:=∑U∈iA b H,Y (J H U)
def Pb:=s'*f e
def Pc:=m (Ro b H (Pb f s'))
def Pd:=∑e∈J H o,(s'*f e*RS b H 0 e+s'^2*(f e)^2/8)
def Pf:=Pc b H f s'-Pd b H f s'
def Pg:=∑e∈J H o,f e*(RS b H (Pb f s') e-RS b H 0 e-Pb f s' e/4)
end
variable{n b k j l i r g':X}{x p z:F}{P H R S:N n}{G:E n}{U e V W e':I n}{v:Fin n}{f:I n->F}
lemma ga{p:Prop}(h:p:=by first|grind|simp only[jB,ag,eW,bF,aR,gM,eg,ac,bN,gw,ah,hR,jF,cD] at*;grind):p:=h
lemma um{p:Prop}(h:p:=by norm_num[Wf]):p:=h
lemma s{p:Prop}(h:p:=by first |positivity|simp only[Wa,Wj,Wk,O,cx,B,Tf,Ro,Rq,Y,Jk,Rh,Ri,pr,DX.w,DX.D,eo];positivity):p:=h
lemma nm{p:Prop}(h:p:=by norm_num):p:=h
lemma om{p:Prop}(h:p:=by lia):p:=h
lemma la{p:Prop}(h:p:=by linarith):p:=h
lemma rg{p:Prop}(h:p:=by ring):p:=h
lemma si{p:Prop}(h:p:=by simp):p:=h
lemma Yb{α:Type}[DecidableEq α]{A B D:XA α}
 (m:D⊆A∪B){g:α->F} (p:∀i,0<=g i):(∑i∈D,g i)<=(∑i∈A,g i)+∑i∈B,g i:=by
 rw[<-fP];exact K (ao m λ _ _ _=>p _) (bJ (St λ _ _=>p _))
lemma Rv{D:E n}(h:Jr D=Jr G):D=G:=PJ (DB h.symm.subset) (DB h.subset)
lemma fp:0<=Y S:=s
lemma dl:0<=cx b:=(cE b).le
lemma Jc(t:F)(g:0<=t:=by norm_num):m t<=t:=log_le_self g
lemma Jg{x y:F}(h:m x<=m y)(p:0<x:=by positivity)(q:0<y:=by positivity):x<=y:=(fD p q).mp h
lemma Jh:0<=O n x:=s
lemma nn:0<=A b k p G P:=by unfold A a ZZ;split<;>positivity
lemma pm{B:N n}(h:H⊆B):jR b H p⊆jR b B p:=by unfold jR nF;exact ga
lemma Qb(x:2<=b):P∈jR b (u b G) p↔P∈Qa n b p∧gB G P:=by
 constructor
 ·exact λ h=>⟨pm (Lu b G) h,λ U m=>availProper x (DZ ⟨hR _,rfl⟩:G∈dE b (u b G)) U (Fk (Z h).1 m)⟩
 rintro⟨h,a⟩;simp[jR,Qa,nF,gU,u,jB,jU,gB] at*;grind
lemma zp(b k)(a:0<=p)(H:N n):0<ZZ b k H p:=by apply mh (λ _ _=>iB _);refine⟨∅,DZ ⟨Fl (kq _),by simp[ev],?_⟩⟩;simpa[fz] using ak a (Du n)
lemma Qc(b k)(x:0<=p)(G:E n):(∑P,A b k p G P)=1:=by unfold A a;rw[<-bv,eH,Sh,<-lS];exact div_self (zp b k x _).ne'
lemma ai(b k)(a:0<=p)(P:N n):Monotone (λ G:E n=>Lr (Mc b k P)/ZZ b k (u b G) p):=λ _ _ h=>PC (iB _).le (zp _ _ a _) (ao (pm (family_mono h b)) (λ _ _ _=>(iB _).le))
lemma pc(q:P∈Qa n b p)(V)(v:V∈P):#V=b∨#V=b+1:=by simp[Qa,jR,nF,gU,jB] at q;grind
lemma cc(a:2<=b)(q:P∈Qa n b p):#P<=n:=by
  let u:∑V∈P,#V<=n:=by simpa[fz,iC (show(P:Set (I n)).PairwiseDisjoint id from(Z q).2.1)] using gA (fz P)
  refine K (b:=∑_∈P,1) si (K (Q ?_) u);intro V v;have:=pc q V v;lia
lemma db{q:N n}(p:∀V∈q,#V<=b):#(y q)<=#q*b.choose 2:=by refine K ek (K (b:=∑_∈q,b.choose 2) (Q ?_) si);intro V t;rw[T,aP];exact cH _ (p V t)
lemma ds{T:N n}(p:∀V∈T,#V<=b):#(y T)<=#T*b^2:=K (db p) (eI _ (fd ..))
lemma Qf(G:E n)(P e):t (Dy (G,{e})) P e<=t G P e+2:=by
 unfold t;split
 ·let h:df (Dy (G,{e})) P<=df G P+2:=by
   let r:(∑f∈T (cC P),sg (Dy (G,{e})) f)<=∑f∈T (cC P),(sg G f+if f=e then 2 else 0):=by
    apply Q;intro f _;simp[sg,Dz,ag,eg];grind
   rw[aH,sum_ite_eq' _ _ (λ _=>(2:F))] at r;unfold df;split at r<;>linarith
  unfold Qe;grind
 norm_num
lemma Qi(g:2<=b)(x:0<=p)(k)(h:e∈Jr G):Qg b k p (Dy (G,{e})) e+Qg b k p G e<=2+Qh b k p G e:=by
 let B:=Dy (G,{e});let v:e∉Jr B:=by simp[B,Dz]
 let z:(2:F)=∑P,(2*A b k p B P+n*(A b k p B P-A b k p G P)):=by rw[aH,<-So,<-So,bC,Qc _ _ x,Qc _ _ x];ring
 unfold Qg Qh;rw[z,<-aH,<-aH];refine Q λ P _=>?_;norm_num[sg,show e∉Jr (Dy (G,{e})) from v,h];let V:A b k p G P<=A b k p B P+(if e∈y P then A b k p G P else 0):=by
  split
  ·linarith[@nn _ b k p P B]
  next r=>
   rw[hO];by_cases q:P∈jR b (u b G) p
   ·have⟨d',m⟩:=(Qb g).mp q
    let w:P∈jR b (u b B) p:=(Qb g).mpr ⟨d',(gO ..).mpr (by
     change y P⊆Jr B;rw[show Jr B=Jr G\{e} from Dz _];exact λ f hf=>Fb ⟨(gO ..).mp m hf,λ a=>r (Fs a▸hf)⟩)⟩
    simp[A,a,aZ q,aZ w];exact ai b k x P (DB (by unfold B;rw[Dz];exact aO:Jr B⊆Jr G))
   simp[A,a,bA q];exact @nn _ b k p P B
 let j:0<=t G P e∧t G P e<=(n:F):=by unfold t Qe;grind
 let c:=L (Qf G P e) (@nn _ b k p P B);let l:=C V (Kv.mpr j.2);let i:=ak (@nn _ b k p P G) j.1;split_ifs at l ⊢<;>linarith
lemma Qj(w:2<=b)(x:0<=p)(k)(t:e∈T (o:I n)):(∑G,Qg b k p G e)<=∑G:E n,(2+Qh b k p G e):=by
 let s:=o.filter λ G:E n=>e∈Jr G;let r:=o.filter λ G:E n=>e∉Jr G;let bij:(∑G∈s,Qg b k p (Dy (G,{e})) e)=∑G∈r,Qg b k p G e:=by
  refine sum_bij (λ G _=>Dy (G,{e})) ?_ ?_ ?_ (λ _ _=>rfl)
  ·simp[r,Dz]
  ·intro G a D d' q
   let m:=bZ Jr q;rw[Dz,Dz] at m;apply Rv;rw[<-jL (S6 (Z a).2),<-jL (S6 (Z d').2),m]
  intro D u;have⟨G,z⟩:=realize (PU e (Jr D)) (iH t (aJ _ _));let j:Jr G=PU e (Jr D):=z;refine⟨G,by simp[s,j],Rv ?_⟩;rw[Dz,j];have:=(Z u).2;grind
 let y:=Q (s:=s) (λ G g=>Qi w x k (Z g).2);rw[aH,bij,kV] at y;unfold s r at y;rw[gi] at y;refine K y (ao (aJ _ _) ?_);intro G _ _;exact dX Pq (St λ P _=>ak nn (by split<;>positivity))
lemma Qk(m:2<=b)(x:0<=p)(k:X)(G:E n):(∑e∈T (o:I n),(2+Qh b k p G e))<=2*(n:F)^2+n^2*((b:F)+1)^2:=by
 rw[aH,Su,aD];apply PG
 ·rw[T,aP,bB,cY]
  exact L (by exact_mod_cast fd n 2) Pq
 unfold Qh;rw[fE]
 conv_rhs=>rw[<-PD ((n:F)^2*_)];lhs;rw[<-Qc b k x G]
 rw[Sx];refine Q λ P _=>?_;rw[<-So,<-bv,eH,T8 (cR _),Su,aD];by_cases h:P∈jR b (u b G) p
 ·refine L (Et (C (show(#(y P):F)<=n*((b:F)+1)^2 from ?_) (Du n)) rg) nn
  let q:=((Qb m).mp h).1;exact_mod_cast K (ds λ V v=>by have:=pc q V v;lia) (lM _ (cc m q):#(P)*(b+1)^2<=n*(b+1)^2)
 simp[A,a,h]
lemma Qo(n)(z:F):0<=Qn n z∧n*z-(n:F)^2<=Qn n z:=by simp[Qn,Qe,min_def,max_def];split_ifs<;>constructor<;>nlinarith
lemma Qr(w:(dE b H).Nonempty)(P:N n):n*Qm b H P-(n:F)^2<=Qq b H P:=by
 let s:=dE b H;let ps:0<(#s:F):=P7 (P9 w);let u:(∑G∈s,df G P)=Qm b H P*#s:=by
  unfold df Qm;rw[fE,<-jn,Sx];refine aX rfl λ e a=>?_;let v:e∈T (o:I n):=bD (bT _) a;simp only[sg,Jr,Lz,ac,v,jF];rw[bC,<-So,<-L7,Su,aD,ny,mass];change _= -(2*(num s (λ G=>jU G e)/#s)-1)*#s;field_simp;ring
 apply(dC ps).mpr;let j:=Q (s:=s) λ G _=>(Qo n (df G P)).2;rw[bC,<-So,u,Su,aD] at j;exact K (gN rg) j
lemma Qs(b)(f:N n->F)(g:E n->F):(∑G,f (u b G)*av (dE b (u b G)) g)=∑G,f (u b G)*g G:=by
 rw[<-Hl _ (u b),<-Hl (f:=λ G=>f (u b G)*g G) _ (u b)];refine aX rfl λ H _=>?_;let s:=dE b H
 calc
  _=∑_G∈s,f H*av s g:=aX rfl λ G h=>by rw[(Z h).2]
  _=∑G∈s,f H*g G:=by
   by_cases h:s.Nonempty
   ·let ps:0<(#s:F):=P7 (P9 h)
    rw[Su,aD,<-So,av,dZ,gZ _ ps.ne']
   simp[T7 h]
  _=_:=aX rfl λ G h=>by rw[(Z h).2]
lemma Qt(x:2<=b)(p0:0<=p)(k:X):(∑G:E n,∑P,A b k p G P*Qq b (u b G) P)<=iE (E n)*(2*(n:F)^2+n^2*((b:F)+1)^2):=by
 let i:=Q (s:=T (o:I n)) (λ e m=>Qj x p0 k m);rw[fE,fE (s:=T (o:I n))] at i;let v:=Q (s:=o) λ G _=>Qk (n:=n) x p0 k G;rw[Su,aD,kT] at v;refine K (gN ?_) (K i v);rw[fE]
 conv_rhs=>arg 2;ext;unfold Qg;rw[fE]
 conv_rhs=>rw[fE]
 refine aX rfl λ P _=>?_;refine Eq.trans (Qs b (λ H=>a b k p H P) (λ G=>Qn n (df G P))) ?_;refine aX rfl λ G _=>?_;simp[A,Qn,t,mul_ite,ei,T8 (show T (cC P)⊆T o from bD (bT _)),<-So,<-Sx,df]
lemma Qu(B x:N n)(V:I n)(w:I n->F)
 (r:F) (s:∀U∈x,#(U\V)=j+1∧∀v∈U\V,U.erase v∈B)
 (u:∀W∈B,(∑v∈o with v∉W∧v∉V∧PU v W∈x,w (PU v W))<=r*w W):(j+1:F)*(∑U∈x,w U)<=r*∑U∈B,w U:=by
 rw[So,So];let y:=Q u;refine K (gN ?_) y;let t:(∑U∈x,((j:F)+1)*w U)=∑U∈x,∑v:Fin n with v∈U\V,w U:=by
  apply aX rfl;intro U g;rw[eH,Sh,Su,aD,(s U g).1];push_cast;rfl
 rw[t];simp only[bv];rw[fE]
 conv_rhs=>rw[fE]
 refine aX rfl λ v _=>?_;rw[<-bv,<-bv];refine sum_bij' (λ U _=>U.erase v) (λ W _=>PU v W) ?_ ?_ ?_ ?_ ?_
 ·intro U g
  have⟨a,d'⟩:=Z g;exact DZ ⟨(s _ a).2 _ d',mE _ _,(Fa d').2,by rw[kv (Fa d').1];exact a⟩
 ·intro W m
  have⟨a,d',i,z⟩:=Z m;exact DZ ⟨z,Fb ⟨iZ ..,i⟩⟩
 ·exact λ _ h=>kv (Fa (Z h).2).1
 ·exact λ _ h=>erase_insert (Z h).2.1
 intro U g;rw[kv (Fa (Z g).2).1]
lemma Qw(q:P∈Qa n b p)(W:I n)(g:#W<=b):(#(Qv P W):F)<=b*((b:F)+1):=by
 let T:=P.filter λ V=>¬PV W V;let m:#T<=b:=by
  let d':(T:Set (I n)).PairwiseDisjoint (λ V=>W∩V):=λ a s x r h=>PV.mono cO cO
    ((Z q).2.1 (Z s).1 (Z r).1 h)
  refine K (b:=∑V∈T,#(W∩V)) ?_ ?_
  ·refine K (b:=∑_∈T,1) si (Q λ V w=>?_)
   exact P9 (eM.mp (Z w).2)
  rw[<-iC d'];exact K (aC (biUnion_subset.mpr λ _ _=>aN)) g
 let y:#(Qv P W)<=b*(b+1):=by
  unfold Qv fz;change #(T.biUnion id)<=_;refine K ek (K (b:=∑_∈T,(b+1)) (Q ?_) ?_)
  ·intro V w
   change #V<=_;have:=pc q V (Z w).1;lia
  simpa using m
 exact_mod_cast y
lemma Qx(a:v∉Qv P W):nb P v W=∅:=by simp[Qv,nb,y,T,fz,Gc,cD] at*;grind
lemma Qy(P:N n)(a:v∉W):Y (J P (PU v W))<=Y (J P W)*(2:F)^(#(nb P v W):F)/(2:F)^#W:=by
 let f:=λ w:Fin n=>({v,w}:I n);let d':#(W\nb P v W)<=#(J P (PU v W)\J P W):=by
  apply lI f
  ·intro w x
   have:=(Fa x).1;let h:v≠w:=by grind
   simp[f,J,T,h,nb] at*;grind
  intro w x z m e;let h:w∈f z:=e ▸ show w∈f w by simp[f]
  have:=(Fa x).1;simp[f] at h;grind
 let c:J P W⊆J P (PU v W):=dk (bD (fC _ _)) Pr;let g:nb P v W⊆W:=aJ _ _;rw[dV c,dV g] at d';unfold Y Jk;rw[fH];field_simp;rw[<-cr,<-cr];apply fT PA;have:=aC c;have:=aC g;lia
lemma w0(P:N n)(V U):0<=w P V U:=s
lemma QE(q:P∈Qa n b p)(v:Fin n)(W:I n)(u:v∈Qv P W):∃V∈P,v∈V∧nb P v W⊆W∩V:=by
 have⟨x,y,i⟩:=Fm u;let z:x∈P:=(Z y).1;refine⟨x,z,i,?_⟩;intro r d;have⟨a,t⟩:=Z d;have⟨g,j,l⟩:=Fm t;let e:=(Fc l).1;let m:x=g:=by by_contra h;exact Fq ((Z q).2.1 z j h) i (e (iZ ..))
 exact Fh ⟨a,m.symm▸e si⟩
lemma iq(G:E n)(U):jU G U↔T U⊆Jr G:=by simpa[gB,y,Jr] using gO G {U}
lemma QP(d:2<=b)(m:0<=p)(k)(q:P∈Qa n b p)(U:I n):(∑G:E n with U∈u b G,A b k p G P)<=Y (J P U)*(∑G,A b k p G P):=by
 let x:=λ G:E n=>Lr (Mc b k P)/ZZ b k (u b G) p;let g(G:E n):A b k p G P=if gB G P then x G else 0:=by simp[A,a,Qb d,q,jF,x]
 simp_rw[g];rw[<-bv,<-bv,Y,eZ,jD];apply(dC s).mpr;refine flipBound _ _ _ _ ?_ (λ G _=>Kl (iB _).le (zp _ _ m _).le) (ai _ _ m _);intro G r;have⟨j,l⟩:=Z r;let i:=(iq G U).mp (Z (Z j).2).2.2;refine⟨K aO i,λ D v=>DZ ⟨hR _,(gO ..).mpr ?_⟩⟩;change y P⊆Jr (Dy (G,D));rw[Dz];exact λ e t=>Fb ⟨(gO ..).mp l t,λ w=>(Fa (v w)).2 t⟩
lemma bn:0<=QT b H P:=dX (Kl (St λ _ _=>(Qo ..).1) (Du _)) (ak (bH _) (Du _))
lemma QW(y:F):0<=iy y∧iy y<=142/1000:=by unfold iy;split_ifs<;>norm_num
lemma We(u:#U<=b+1)(a:b<=i)(y:l< i):(#(DH U i l):F)<=((b:F)+1)^(i-l+1)*(n:F)^(i-l):=by
 by_cases p:l<=#U
 case neg=>
  let e:DH U i l=∅:=Gc.mpr (λ V _ h=>p (h▸aC cO));rw[e,dY,gE];positivity
 let t:#(DH U i l)<=#(U.powersetCard (U.card-l)×ˢ(o:I n).powersetCard (i-l)):=by
  apply lI (λ V=>(U\V,V\U))
  ·intro V h
   have⟨f,e⟩:=Z h;exact Fv ⟨Fd ⟨aO,by rw[kH,e]⟩,Fd ⟨bT _,by rw[kH,cU,e,(Fc f).2]⟩⟩
  intro V m W x e;have⟨a,c⟩:=Prod.mk.inj e;ext v;have:=S9 a v;have:=S9 c v;grind
 rw[iT,aP,aP,bB] at t;let w:=K (fd #U (#U-l)) (K (gv u _)
  (fT om (om:#U-l<=i-l+1)))
 exact_mod_cast K t (ig w (fd ..))
lemma Wl:0<=Wj U:=s
lemma Wm(U V:I n):1<=Wk U V:=Ll PA (Du _)
lemma Wn:U∈Wi n b↔#U=b∨#U=b+1:=by simp[Wi,gU]
lemma Wo(v:U∈Wi n b):#U<=b+1:=by have:=Wn.mp v;lia
lemma Wp{D:N n}(p:D⊆Wi n b)(f:I n->F)(k:F)(g:∀i,i=b∨i=b+1->(∑V∈D∩gU n i,f V)<=k):(∑V∈D,f V)<=2*k:=by
 let e:D=D∩gU n b∪D∩gU n (b+1):=by rw[<-inter_union_distrib_left];exact(inter_eq_left.mpr p).symm
 let s:PV (D∩gU n b) (D∩gU n (b+1)):=by simp[bg,gU];grind
 rw[e,kX s,lE];exact PG (g _ (Or.inl rfl)) (g _ (Or.inr rfl))
lemma Ts(S T:N n):Y (T\S)=Y T*2^#(T∩S):=by let w:=bO T S;unfold Y Jk;rw[<-w,cr];field_simp
lemma Wt{T:N n}(a:((2:F)^#(T∩R))<=z):Y (T\R)<=Y T*z:=by rw[Ts];exact L a fp
lemma Wu(U V:I n):T V∩T U=T (V∩U):=by ext e;simp[T,gK];tauto
lemma Ww(u:U∈M b G):Wv b G U:=(Z u).2.1
lemma Wx(u:U∈M b G)(v:V∈M b G)(d:V≠U):#(V∩U)<#V:=by by_contra! y;let w:V∩U=V:=aL aN y;exact d ((Z v).2.2 U (Ww u) (by rw[<-w];exact cO)).symm
lemma Wy(q:Wv b G U)(h:#U=b):T U⊆Jr G:=by unfold Wv at q;exact ga
lemma WA(x:2<=b)(G:E n):y (u b G)⊆y (M b G):=by
 intro e m;have⟨U,q,i⟩:=Fm m;let g:Wv b G U:=by
  let a: #U=b:=(Z q).2.1;let t:=(iq G U).mp (Z q).2.2;have⟨e,p⟩:=powersetCard_nonempty.mpr (om:2<=#U);exact⟨Wn.mpr (Or.inl a),e,p,K aO t,λ _=>t p⟩
 by_cases t:U∈M b G
 ·exact Fn ⟨U,t,i⟩
 let z:¬∀V:I n,Wv b G V->U⊆V->V=U:=λ a=>t (DZ ⟨g.1,g,a⟩);push Not at z;have⟨V,v,j,d⟩:=z;let c:#V=b+1:=by have:=(Z q).2.1;have:=Wo v.1;have:=aC j;grind[aL]
 exact Fn ⟨V,DZ ⟨v.1,v,λ W w l=>aL l
  (Et (Wo w.1) c.symm)|>.symm⟩,bD j i⟩
lemma WB(u:U∈M b G)(v:V∈M b G)(d:V≠U)
 (a:#U=b) (c:#V=b):#(V∩U)+2<=b:=by
 by_contra! y;let k:=Wx u v d;let s:#(V∪U)=b+1:=by have:=cA V U;lia
 let j:#(V∩U)+1=b:=om;let r:#(T (V∪U)\(T V∪T U))=1:=by
  let m:=cA (T V) (T U);rw[Wu] at m;unfold T at m ⊢;rw[dV (mN (bD fK) (bD gP))];simp only[aP,s,a,c,<-j,fZ,jT,Nat.choose_zero_right] at m ⊢;lia
 have⟨e,q⟩:=card_eq_one.mp r;let f:=Fa (q.symm▸jy e:e∈T (V∪U)\(T V∪T U));let l:Wv b G (V∪U):=by
  refine⟨Wn.mpr (Or.inr s),e,f.1,?_,λ g=>by lia⟩
  have:=Wy (Ww u) a;have:=Wy (Ww v) c;exact ga
 rw[(Z u).2.2 _ l gP,a] at s;lia
lemma WC{α:Type}(f:α->Prop)[a:kS f]: (λ x=>Ku (f x):kS f)=a:=Subsingleton.elim ..
lemma WE(b)(U:I n)(q:N n):pr n (WD b (PU U q))<=((2:F)^(#(T U∩y q)))*2*(#(T U):F)*cx #U*pr n (WD b q):=by
 let A:=T U\y q;let EE:=λ e=>A\({e}:N n);let D:=λ(e:I n)(G:E n)=>WD b q G∧T U\{e}⊆Jr G;have j (e:I n):pr n (D e)<=Y (EE e)*pr n (WD b q):=by
  let g:=flipBound (o.filter (WD b q)) (o.filter (D e)) (EE e) (λ _=>1) (by
   simp only[WD,Wv,ac,D,EE,A,Dz,y,bN,jB,ag];grind) (λ _ _=>Pt) (λ _ _ _=>Pr)
  simp[Su,aD,PE] at g;rw[pr,WC (D e),pr,<-hJ,Y,eZ,jD];exact PB ((dC s).mpr g) (Du _)
 let c:0<=pr n (WD b q):=s;refine K (DK (T U) _ D ?_) ?_
 ·intro G a
  obtain⟨_,e,v,i,_⟩:=a U (iZ ..);exact⟨e,v,λ V h=>a V (kM h),i⟩
 let t:=Wt (T:=T U) (R:=y q) Pr;rw[<-fS rfl] at t;refine K (b:=∑_∈T U,(cx #U*2^(#(T U∩y q)))*2*pr n (WD b q)) (Q ?_) ?_
 ·intro e _
  let w:((2:F)^#(A∩{e}))<=2:=Et (fT PA (K (aC cO) (gj _).le)) (jO _);exact K (j e) (C (K (Wt w) (C t Pq)) c)
 rw[Su,aD];exact gN rg
lemma uo{q D:N n}(g:y H⊆y q)(m:∀V∈q,2<=#(V∩U)->V∈D):#(T U∩y H)<=∑V∈D,(#(V∩U)).choose 2:=by
 let p:T U∩y H⊆D.biUnion (λ V=>T (V∩U)):=by
  intro e t;have⟨i,z⟩:=Fg t;have⟨V,v,l⟩:=Fm (g z);let c:e∈T (V∩U):=by rw[<-Wu];exact Fh ⟨l,i⟩
  let a:=Fc c;exact Fn ⟨V,m V v (K a.2.symm.le (aC a.1)),c⟩
 exact K (aC p) (Et ek (aX rfl λ V _=>aP ..))
lemma WO{g:N n}(u:U∉g)(w:∀V∈g,#(V∩U)<=3)(q:#(g.filter (nA U))<=4):#(T U∩y g)<=12:=by refine K (uo (q:=g) (D:=g.filter (nA U)) Pr λ V v i=>DZ ⟨v,λ t=>u (t▸v),i⟩) (K (b:=∑_∈g.filter (nA U),3) (Q λ V x=>cH _ (w _ (Z x).1)) ?_);simpa using lM 3 q
lemma WV(b)(D:N n){w:I n->F}(p:∀V,0<=w V)(G:E n):0<=WU b D w G:=by
 unfold WU;split
 ·exact SN λ V _=>dX Pt (p V)
 exact Pr
lemma WZ(U V:I n):0<=WY U V:=by unfold WY Wk O;split<;>positivity
lemma Rc{α:Type}(S:XA α)(f:α->X)(u:2<=∑i∈S,f i):2<=∑i∈S,min 2 (f i):=by
 by_cases a:∀i∈S,f i<=2
 ·rwa[aX rfl (λ i g=>mM (a i g))]
 push Not at a;have⟨i,g,l⟩:=a;exact K (eO l.le).ge (gD (f:=λ j=>min 2 (f j)) (λ _ _=>lK _) g)
lemma Rr(c:(dE b H).Nonempty)(f):0<Ro b H f:=mh (λ _ _=>iB _) c
lemma Rt(c:(dE b H).Nonempty)(G:E n):G∈dE b H↔y H⊆Jr G∧ok b H (Jr G):=by
 have⟨x,j⟩:=c;let h:u b x=H:=(Z j).2;let g:=Lu b x;rw[h] at g;let r:y H⊆Jr G↔H⊆u b G:=by
  rw[Jr,<-gO];constructor
  ·intro i U e
   exact DZ ⟨hR _,(Fc (g e)).2,i U e⟩
  exact λ i U e=>(Z (i e)).2.2
 simp only[dE,fiber,ac,hR,jF];constructor
 ·intro a;let k:=r.mpr a.ge;refine⟨k,?_⟩;intro V v w
  have⟨e,i⟩:=Fa v;apply i;rw[<-a];refine DZ ⟨hR _,(Fc e).2,(iq G V).mpr ?_⟩;simp only[jB,ag,J] at k w ⊢;grind
 rintro⟨l,t⟩;refine Subset.antisymm ?_ (r.mp l);intro V v;by_contra i;exact t V (Fb ⟨Lu _ G v,i⟩) (K aO ((iq G V).mp (Z v).2.2))
lemma Ry{P:N n->Prop}:0<=D b H f P:=s
lemma Rz(c:(dE b H).Nonempty)(f):D b H f (λ _=>True)=1:=by simp[D,filter_true];exact div_self (Rr c f).ne'
lemma RB(P:N n->Prop):D b H f P=∑G∈dE b H,Lr (Rn H f G)/Ro b H f*RA (P (Jr G)):=by simp[D,RA,mul_ite,PE,ei,<-bv,lS]
lemma RC{P bQ:N n->Prop}
 (u:∀R,ok b H R->P R->bQ R):D b H f P<=D b H f bQ:=by
 rw[RB,RB];refine Q λ G g=>L ?_ s;let a:=u _ ((Rt ⟨G,g⟩ _).mp g).2;unfold RA;grind
lemma RD{P:N n->Prop}(c:(dE b H).Nonempty):D b H f P<=1:=Et (RC (bQ:=λ _=>True) (λ _ _ _=>trivial)) (Rz c f)
lemma RE{P bQ:N n->Prop}(u:∀R,ok b H R->(P R↔bQ R)):D b H f P=D b H f bQ:=PJ (RC λ R h=>(u R h).mp) (RC λ R h=>(u R h).mpr)
lemma RF(b)(H:N n)(f:I n->F)(P bQ:N n->Prop):D b H f (λ R=>P R∧bQ R)+D b H f (λ R=>P R∧¬bQ R)=D b H f P:=by simp[RB,<-aH];refine aX rfl λ G _=>?_;unfold RA;grind
lemma RJ(T:N n)(P:I n->N n->Prop):D b H f (λ R=>∃V∈T,P V R)=∑V∈T,D b H f (RI T P V):=by
 simp[RB]
 conv_rhs=>rw[fE]
 refine aX rfl λ G _=>?_;rw[<-So];apply bZ;by_cases e:∃V∈T,P V (Jr G)
 ·have⟨V,v,m⟩:=exists_min_image (T.filter λ V=>P V (Jr G)) (jf (I n)) (by simpa[filter_nonempty_iff] using e)
  let t:RI T P V (Jr G):=⟨(Z v).2,λ W w i j=>i.not_ge (m W (DZ ⟨w,j⟩))⟩;rw[iO V (Z v).1]
  ·simp[RA,t,e]
  intro W w d;let q:= (jf (I n)).injective.ne d;unfold RA RI RH;simp at m;grind
 rw[gF]<;>simp[RA,RI,e];grind
lemma RG(T:N n)(P:N n->Prop)(bQ:I n->N n->Prop)(h:∀R,ok b H R->P R->∃i∈T,bQ i R):D b H f P<=∑i∈T,D b H f (bQ i):=by refine K (RC h) ?_;rw[RJ];exact Q λ _ _=>RC λ _ _ a=>a.1
lemma RK(z:F):0<Rq z:=s
lemma RL(z:F):Rq z<=1:=by unfold Rq;exact(bW s).mpr (by linarith[iB (-z)])
lemma RM:0<=qp f S:=SN λ _ _=>(RK _).le
lemma RP(P bQ:N n->Prop)(h:∀R,ok b H R->P R->bQ R):D b H f bQ-D b H f P=D b H f (λ R=>bQ R∧¬P R):=by let v:=RF b H f bQ P;rw[RE (P:=λ R=>bQ R∧P R) (bQ:=P) (λ R g=>and_iff_right_of_imp (h R g))] at v;linarith
lemma RU(H:N n)(U):J H U⊆J H o:=dk (bD (bT _)) Pr
lemma RV(f:I n->F)(P:N n->Prop)(c:(dE b H).Nonempty):D b H f (λ R=>¬P R)=1-D b H f P:=by let a:=RF b H f (λ _=>True) P;simp[jF,Rz c] at a;linarith
lemma Tl:0<=Y (Ta H U V):=fp
lemma Tm:0<=Tj b H U:=St (λ _ _=>Tl)
lemma Tn:0<=Tk b H e:=St (λ _ _=>fp)
lemma To(u:U∈gY b H):#U=b:=(Fc (Fa u).1).2
lemma Tp(u:U∈eF b H):#U=b:=To (Fa u).1
lemma Tq(u:U∈iA b H):#U=b:=To (Z u).1
lemma Tr(u:#U=b):#(J H U)<=b.choose 2:=by let y:=aC (aO:J H U⊆T U);rwa[T,aP,u] at y
lemma Tu(d:S⊆R):Y R<=Y S:=bV s (fT PA (aC d))
lemma Tv(u:U∈eF b H):Y (J H U)<=2*cx b:=by
 let a:=Fa u;let s:#(T U∩y H)<=1:=by by_contra! t;exact a.2 (DZ ⟨a.1,t⟩)
 rw[J,Ts,<-fS (Tp u),cY];exact C (Et (fT PA s) (jO _)) dl
lemma Tw(v:RY H (J H U) V):2<=#(V∩U):=by
 have⟨i,y,z⟩:=S5 v;let p:i∈T (V∩U):=by rw[<-Wu];exact Fh ⟨(Fa y).1,(Fa z).1⟩
 exact(Fc p).2.symm.le.trans (aC (Fc p).1)
lemma TC(n):B n^2=O n (-96/100):=by unfold B O;rw[<-rpow_mul_natCast (Du n)];norm_num
lemma TH{t a:F}(p:|t|<=a):Lr (-a)/2<=Rq t∧Rq t<=Lr a/2:=by
 let g:=Fe p;let v:0<=a:=K (fI t) p;rw[Rq,dC s,bW s];constructor
 ·let j:Lr (-a)*Lr (-t)<=1:=by rw[<-lB,jH];linarith
  linarith[jH.mpr (neg_nonpos.mpr v)]
 let j:1<=Lr a*Lr (-t):=by rw[<-lB,nx];linarith
 linarith[nx.mpr v]
lemma TI{t:F}(a:t<=1/2):Lr t<=1+2*|t|:=by
 by_cases b:t<=0
 ·linarith[jH.mpr b,fI t]
 let u:=C (fg (-t)) (iB t).le;rw[<-lB,neg_add_cancel,nL] at u;rw[abs_of_pos (jI b)];apply gs _ (by linarith:0<1-t);nlinarith[ak (iV b) (by linarith:0<=1-2*t)]
lemma TP(u:U∈RQ b H e):U∈TM b e:=by have⟨a,y⟩:=Z u;exact DZ ⟨(Fa (Fa a).1).1,(Fa y).1⟩
lemma TR(v:e∈S):Y (S.erase e)=2*Y S:=by rw[show S.erase e=S\{e} by ext;simp[nr],Ts,T8 (S6 v),gj,jO,cY]
lemma TS(u:U∈RQ b H e):Y ((J H U).erase e)<=4*cx b:=by have⟨a,v⟩:=Z u;rw[TR v];linarith[Tv a]
lemma TT(H:N n)(e U):(J H U).erase e⊆J H o:=K (fV ..) (RU H U)
lemma TU(H:N n)(e)(c:#U=b):#((J H U).erase e)<=b.choose 2:=K (aC (fV ..)) (Tr c)
lemma Yf(v:V∈Ye b H e U):V∈Th b H U:=DZ ⟨(Z v).2.1,(Z (Z v).1).2.1,(Z (Z v).1).2.2.1⟩
lemma ij(H:N n)(V U:I n):#(J H V∩J H U)<=(#(V∩U)).choose 2:=by
 let j:=aC (by rw[<-Wu];exact eR aO aO:J H V∩J H U⊆T (V∩U))
 rwa[T,aP] at j
lemma Yg(v:V∈Ye b H e U):∃s∈J H V,Ta H U V=(J H V).erase s∧(J H V∩J H U)={s}:=by
 let a:=(Z (Yf v)).2.2;let m:=(Z v).2.2;let y:#(J H V∩J H U)=1:=by
  let t:=ij H V U;rw[PJ m (Tw a)] at t;exact PJ t (P9 (eM.mp a))
 have⟨s,t⟩:=card_eq_one.mp y;let r:s∈J H V∩J H U:=by rw[t];exact jy _
 refine⟨s,(Fg r).1,?_,t⟩;ext i;let y:=S9 t i;simp[Ta] at*;grind
lemma Yt:0<=Yr b H U:=St λ _ _=>ak Tl Tm
lemma Yu(b)(H:N n)(U:I n):B n^2<=Ys b H U:=K (bJ Tm) (bJ Yt)
lemma YC(e:I n):Rq ((0:I n->F) e)=1/2:=by norm_num[Rq]
lemma YD(H:N n):Tg H 0:=by simp[Tg];intros;exact s
lemma YF(d:e∈J H o):RS b H 0 e=(1+ny b H e)/2:=by simp[RS,D,Ro,Rn,ny,mass,num,Jr,Lz,(Fa d).1]
lemma YK(D B:N n)(w:I n->F)(a:∀U∈B,#U=b)(p:∀U,0<=w U):(∑e∈D,∑U∈B with e∈J H U,w U)<=d b*∑U∈B,w U:=by simp only[bv];rw[fE,So];simp only[<-bv];refine Q λ U v=>?_;rw[Su,aD,eH];exact C (P3 (K (aC cO) (Tr (a U v)))) (p _)
lemma YV(H:N n):(#(J H o):F)<=O n 2:=by let k:=K (Tr (H:=H) (bB n)) (fd n 2);rw[O,rpow_two];exact_mod_cast k
lemma YZ(z:F)(a:z<=1):Rq z<=1/2+z/4+z^2:=by
 unfold Rq;let g:2-z<=1+Lr (-z):=by linarith[fg (-z)]
 let p:0<2-z:=la;refine K (bV p g) ((bW p).mpr ?_);nlinarith[L a (bH z),bH z]
lemma Pa(z:F)(a:|z|<=1):|Rq z-1/2-z/4|<=z^2:=by
 let k:Rq (-z)=1-Rq z:=by rw[Rq,Rq,neg_neg,nh];let t:=iB z;field_simp;ring
 let y:=YZ (-z) (K (neg_le_abs z) a);rw[k] at y;exact Ff ⟨by linarith,by linarith[YZ z (K (le_abs_self _) a)]⟩
variable(h:bs n b x)(c:(dE b H).Nonempty)
include c
lemma Rx(i:S⊆J H o)(f)(B:N n->Prop):D b H f (λ R=>S⊆R∧B R)=qp f S*D b H f (λ R=>ok b H (R∪S)∧B (R∪S)):=by
 let XX:=(dE b H).filter (λ G=>S⊆Jr G∧B (Jr G));let z:=(dE b H).filter (λ G=>ok b H (Jr G∪S)∧B (Jr G∪S));let T:=XX×ˢS.powerset;let key(p:E n×N n)(u:p∈T):Jr (Dy p)∪S=Jr p.1∧S\Jr (Dy p)=p.2:=by simp[T,XX,Dz] at*;grind
 let e:(∑p∈T,Lr (Rn H f (Dy p)))=∑G∈z,Lr (Rn H f G):=by
  refine sum_bij (λ p _=>Dy p) ?_ ?_ ?_ (λ _ _=>rfl)
  ·intro p u
   have⟨g,a⟩:=Fu u;have⟨j,_,d⟩:=Z g;have⟨m,y⟩:=(Rt c _).mp j;rw[ac,Rt c,(key p u).1,Dz];simp only[ok,J,ag,jB,gw] at*;grind
  ·intro p u q v d
   let a:=key p u;rw[d,(key q v).1,(key q v).2] at a;exact Prod.ext (Rv a.1.symm) a.2.symm
  intro G g;have⟨u,t,y⟩:=Z g;have⟨x,k⟩:=realize _ (mN (aJ ..:Jr G⊆aI o) (K i aO));let j:Jr x=Jr G∪S:=k;refine⟨(x,S\Jr G),Fv ⟨DZ ⟨(Rt c _).mpr ?_,?_⟩,Fl aO⟩,?_⟩
  ·rw[j];exact⟨K ((Rt c _).mp u).1 fK,t⟩
  ·rw[j];exact⟨gP,y⟩
  apply Rv;rw[Dz,j];grind
 let a:(∑p∈T,Lr (Rn H f (Dy p)))=(∑G∈XX,Lr (Rn H f G))*(∏e∈S,(1+Lr (-f e))):=by
  unfold T;rw[sum_product,Gp,Sx];refine aX rfl λ G g=>?_;rw[So];refine aX rfl λ R r=>?_;let p:=K (Fk r) i;let q:=K (Fk r) (Z g).2.1;rw[<-my,<-lB];apply bZ;rw[show(∑e∈R,-f e)=∑e∈J H o,if e∈R then -f e else 0 by rw[<-bv,eH,T8 p],Rn,Rn,<-aH,Dz];refine aX rfl λ e _=>?_;simp[ag];grind
 unfold D;rw[WC (λ G=>S⊆Jr G∧B (Jr G)),WC (λ G=>ok b H (Jr G∪S)∧B (Jr G∪S)),<-e,a,qp,<-hJ];simp[Rq,eZ,prod_inv_distrib];rw[dZ,inv_mul_cancel₀ s,PE]
lemma RN(s:S⊆J H o):D b H f (λ R=>S⊆R)<=qp f S:=by let h:=Rx c s f (λ _=>True);simp[and_true] at h;exact K h.le (eT RM (RD c))
lemma RX(y:e∈J H o)(f):|Rq (f e)-RS b H f e-Rq (f e)*RT b H f e|<=∑U∈RW b H e,qp f (J H U):=by
 let j:=Rx c (S6 y) f (λ _=>True);simp only[dJ,and_true,qp,Gs] at j;let B:=λ R:N n=>ok b H (R∪{e});let P:=λ R:N n=>∃U∈RQ b H e,RR H e U R;let t(R)(_:ok b H R)(g:P R):¬B R:=by simp[P,B,ok,RQ,eF,RR,jB] at*;grind
 let z:=RV f B c;let u:=RP (f:=f) P (λ R=>¬B R) t;let h':Rq (f e)-RS b H f e-Rq (f e)*RT b H f e=Rq (f e)*D b H f (λ R=>¬B R∧¬P R):=by
  rw[<-u,z,RS,j];change Rq (f e)-Rq (f e)*D b H f B-Rq (f e)*D b H f P=_;ring
 rw[h',cK (ak (RK _).le Ry)];let d:=RG (b:=b) (H:=H) (f:=f) (RW b H e)
  (λ R=>¬B R∧¬P R) (RR H e) (by
   rintro R h ⟨i,l⟩;unfold B ok at i;push Not at i;have⟨U,u,q⟩:=i;let a:RR H e U R:=by simp[RR,jB] at q ⊢;grind
   let m:e∈J H U:=by have:=h U u;simp[jB] at q this;grind
   by_cases v:U∈iA b H
   ·exact⟨U,DZ ⟨v,m⟩,a⟩
   exact False.elim (l ⟨U,DZ ⟨Fb ⟨u,v⟩,m⟩,a⟩))
 refine K (L d (RK _).le) ?_;rw[So];refine Q λ U w=>?_;rw[qp,<-mul_prod_erase _ _ (Z w).2];exact L (RN c (TT H e U)) (RK _).le
lemma Tc(u:U∈RQ b H e)(f:I n->F):D b H f (RI (RQ b H e) (RR H e) U)=qp f ((J H U).erase e)*D b H f (Tb b H e U):=by
 let S:=(J H U).erase e;let B:=λ R:N n=>∀V∈RQ b H e,RH V U->¬RR H e V R;refine Eq.trans (Rx c (TT H e U) f B) ?_;apply bZ;refine RE λ R oo=>?_;have⟨t,i⟩:=Z u;let y:U∈gY b H:=(Fa t).1;let r(V):RR H e V (R∪S)↔Ta H U V⊆R:=by simp only[RR,S,Ta,jB,ag,eW,bF];grind
 let l(V):J H V⊆R∪S↔Ta H U V⊆R∧(e∈J H V->e∈R):=by simp only[S,Ta,jB,ag,eW,bF];grind
 let k(V)(j:V∈gY b H)(a:Ta H U V⊆R):RY H (J H U) V:=by
  rw[RY,cD];have:=oo V j;simp only[Ta,ag,jB] at*;grind
 let z:¬RH U U:=lt_irrefl _;let d:Ta H U U⊆R:=by simp[Ta]
 simp only[ok,B,RQ,ac,Tb,RZ,eF,ag] at*;grind
lemma Td:RT b H f e=∑U∈RQ b H e,qp f ((J H U).erase e)*D b H f (Tb b H e U):=by rw[RT,RJ];exact aX rfl λ _ u=>Tc c u f
lemma Pe(f t):Kz (Pc b H f) (∑e∈J H o,f e*RS b H (Pb f t) e) t:=by
 let e(s:F)(G:E n):Rn H (Pb f s) G=s*Rn H f G:=by simp[Rn,Pb,So]
 let k:Kz (λ z=>Ro b H (Pb f z))
   (∑G∈dE b H,Lr (Rn H (Pb f t) G)*Rn H f G) t:=by
  simp[Ro,e];refine Kz.fun_sum (λ G _=>?_);simpa using ((hasDerivAt_id' t).mul_const (Rn H f G)).exp
 let d:=k.log (Rr c _).ne';suffices (∑e∈J H o,f e*RS b H (Pb f t) e)=(∑G∈dE b H,Lr (Rn H (Pb f t) G)*Rn H f G)/Ro b H (Pb f t) by
  rw[this];exact d
 simp[RS,RB,So];rw[fE,lS];refine aX rfl λ G _=>?_;conv_rhs=>arg 1;arg 2;unfold Rn
 rw[So,lS];refine aX rfl λ e _=>?_;unfold RA;split<;>ring
lemma Ph(f t):Kz (Pf b H f) (Pg b H f t) t:=by
 let v:Kz (Pd b H f) (∑e∈J H o,(f e*RS b H 0 e+t*(f e)^2/4)) t:=by
  unfold Pd;refine Kz.fun_sum (λ e _=>?_);let d:=hasDerivAt_id' t;convert (((d.mul_const (f e)).mul_const (RS b H 0 e)).add
   (((d.pow 2).mul_const ((f e)^2)).div_const 8)) using 1
<;>first | rfl | norm_num;ring
 suffices Pg b H f t=(∑e∈J H o,f e*RS b H (Pb f t) e)-∑e∈J H o,(f e*RS b H 0 e+t*(f e)^2/4) by rw[this];exact(Pe c f t).sub v
 unfold Pg;rw[<-bC];exact aX rfl λ e _=>by unfold Pb;ring
omit c
include h
lemma Je:0<=m n:=by linarith[h.big]
lemma Qz:0<(n:F)∧0<(b:F):=⟨by linarith[(bw h).1],P7 (by have:=(bw h).2.1;lia)⟩
lemma QA:1999/1000*m n<=b*m 2:=by linarith[(dN h.big).2.2.2.2,h.big,C h.bL.1 (lA PA)]
lemma QB:b*m 2<=2001/1000*m n:=by linarith[(dN h.big).2.2.2.2,h.big,C h.bL.2 (lA PA)]
lemma QZ:1<=(n:F)∧b+1<=n∧10^12<=(b:F)∧m (b+1:F)<=m n/1000000:=by
 let c:=bw h;let k:=h.bL.1;let a:=(dN h.big).1;let t:=h.big;refine⟨by linarith[c.1],?_,by linarith,?_⟩
 ·exact_mod_cast (by linarith[c.1,c.2.2.1]:(b:F)+1<=n)
 let y:0< m n/10^8:=la;let u:=cX y;rw[ko la nm,hL] at u;let q:=gL (s:0<(b:F)+1)
  (by linarith[c.2.2.2.1]:(b:F)+1<=4*m n)
 rw[fj nm la] at q;norm_num at u;linarith[Jc 10,Jc 4]
lemma JH{r t:F}(g:bs n b x->r<=t:=by
 intro k;have⟨a,c⟩:=Qz k
 (try simp only[Wa,B,Tf,O])
 refine Jg ?_;simp (disch:=positivity) only[fj,ko,hL,eX,mY,nj];push_cast;linarith[k.big,C k.hi (Je k),(QZ k).2.2.2,(bsmall k).2,hI,Jc 1000,Jc 10000,Jc 4]):r<=t:=g h
lemma YS{a d:F}(w:a+1/1000<=d:=by norm_num):10000*O n a<=O n d:=by have:=C w (Je h);exact JH h
lemma YT{a d t:F}(w:a+d<=t:=by norm_num):O n a*O n d<=O n t:=by unfold O;rw[<-hN (Qz h).1];exact jv (QZ h).1 w
lemma QC:b*((b:F)+1)*(8*(2:F)^(499/1000*(b:F)))<=n/1000:=by have:=QB h;have:=Jc 8;exact JH h
variable(q:P∈Qa n b p)(pp:p<=142/1000)
include q pp
lemma QG(c:l+j<=b):(∑U∈QD b l j P V,w P V U)<=(#V).choose l*(n.choose j:F)*2^j/(2:F)^(199/200*(l:F)*j+d j):=by
 induction j with
 |zero=>
  let t:QD b l 0 P V⊆V.powersetCard l:=by
   intro U hu;have⟨g,v,_⟩:=Z hu;let i:#U=l:=(Fc g).2;have:=aL (aN (s₁:=U) (s₂:=V)) om;exact ga
  refine K (ao t (λ _ _ _=>w0 ..)) (K (b:=∑_∈V.powersetCard l,(1:F)) (Q ?_) (by simp[d]));intro U u;let m:PV U (fz P\V):=Fr λ _ i k=>(Fa k).2 ((Fc u).1 i);rw[w,R5 m,dY,fY,PE];exact Et (bV Kp (fW PA)) one_div_one
 |succ j ih=>
  let v:=Qu (QD b l j P V) (QD b l (j+1) P V) V (w P V) (2*((n-j:X):F)/(2:F)^(199/200*(l:F)+j)) (j:=j) (by
   intro U hu;have⟨g,v,e⟩:=Z hu;let i:#U=l+(j+1):=(Fc g).2;refine⟨by rw[kH,cU,v,i];lia,?_⟩;intro r hr;have⟨t,a⟩:=Fa hr;refine DZ ⟨Fd ⟨bT _,?_⟩,?_,?_⟩
   ·rw[eB t,i];lia
   ·rw[show U.erase r∩V=U∩V from ga,v]
   exact λ m bY y=>K (eI _ (aC (eR (fV ..) Pr))) (e m bY y)) (by
   intro W i;let u:#W=l+j:=(Fc (Z i).1).2;let D:=fz P\V;let r:=(2:F)^(499/1000*(b:F));let bK:=λ v:Fin n=>(1:F)+(if v∈D then 7 else 0)+(if v∈Qv P W then 8*r else 0);let m:(∑v:Fin n,bK v)<=2*((n-j:X):F):=by
    unfold bK;simp[aH,Sh,Su,aD];let g:=K (C (Qw q W om) (by unfold r;positivity:0<=8*r)) (QC h);let y:=K (P3 (aC (aO:D⊆fz P))) ((Z q).2.2.trans (C pp (Du n)));let t:=(bw h).2.2.1;let f:(j:F)<=b:=P3 om;rw[gX (aB (α:=F)|>.mp (by linarith:(j:F)<=n))];linarith[Du (α:=F) b]
   let e:=C (PB m (s:0<=(2:F)^(199/200*(l:F)+j))) (w0 P V W);rw[lS,Sx] at e;refine K (Q ?_) (K (ao (aJ ..) (λ v _ _=>by unfold bK r w Y Jk;split_ifs<;>positivity)) e)
   intro v hv;have⟨d,g,_⟩:=(Z hv).2;let f:#(PU v W∩D)=#(W∩D)+if v∈D then 1 else 0:=by
    split
    ·rw[show PU v W∩D=PU v (W∩D) by ext;simp;grind,dR (by simp[d])]
    rw[show PU v W∩D=W∩D by ext;simp;grind,hO]
   let B:=(2:F)^((l:F)/200);let o':1<=B:=Ll PA s;let y:(2:F)^(#(nb P v W):F)*8^(if v∈D then 1 else 0:X)<=bK v*B:=by
    unfold bK;by_cases m:v∈Qv P W
    ·have⟨bY,hv,v',a⟩:=QE q v W m
     let j':(#(nb P v W):F)<=499/1000*b+l/200:=by
      let k:=(Z i).2.2 bY hv ga;linarith[show(1000:F)*#(W∩bY)<=499*b+5*l by exact_mod_cast k,(aB (α:=F)).mpr (aC a)]
     let k:(2:F)^(#(nb P v W):F)<=r*B:=by unfold r B;rw[<-hN Ja];exact jv PA j'
     rw[aZ m];split<;>rw[fH] at k ⊢<;>norm_num<;>linarith[ak (by unfold r;positivity:0<=r) (K Pt o')]
    rw[Qx m,bA m];split<;>norm_num<;>linarith
   let a':(2:F)^#W=(2:F)^(199/200*(l:F)+j)*B:=by unfold B;rw[<-hN Ja,show 199/200*(l:F)+j+(l:F)/200=↑(l+j:X) by push_cast;ring,fH,u]
   unfold w;refine K (C (Qy P d) s) ?_;rw[a',f,cr];let j':=L y (w0 P V W);unfold w at j';let r':0<B:=Kp.trans_le o';field_simp;linarith)
  apply gs _ (s:0<(j:F)+1);refine K v (Et (L (ih om) s) ?_);let t:=bZ (Nat.cast:X->F) (fX n j);rw[ku,ku,nB] at t;rw[nB,iK,show 199/200*(l:F)*(j+1)+d (j+1)=(199/200*l+j:F)+(199/200*l*j+d j) by unfold d;rw[cG,cG,nB];ring,hN Ja (199/200*(l:F)+j) (199/200*l*j+d j)];field_simp;linarith[bZ (λ x:F=>x*((#V).choose l:F)) t]
lemma QI:(∑U∈QD b 0 b P ∅ with QH b P U,Y (J P U))<=1:=by
 apply eG _ (s:(0:F)<2^(2*b));let e:nu n b<=(2:F)^b:=by
  rw[h.mean];apply(fD (jX (Qz h).1 _) s).mp;rw[eX (Qz h).1,hL];linarith[QA h,h.big,C h.hi (Je h)]
 let g:=QG h q pp (l:=0) (V:=∅) (j:=b) om;let y:(∑U∈QD b 0 b P ∅,w P ∅ U)<=nu n b*2^b:=by simpa[nu,kz Ja.le,es,cY,dZ,aT] using g
 rw[PD,show 2*b=b+b by lia,cr,Sx];refine K ?_ (K y (C e s))
 refine K (Q ?_) (ao (aJ ..) (λ U _ _=>w0 P ∅ U));intro U x;let a:=(Z x).2.1;rw[show U\cC P=U∩fz P by ext;simp[cC]] at a;unfold w;rw[sdiff_empty,show(8:F)=2^3 by norm_num,<-lC];rw[<-cr];exact L (fT PA om) fp
lemma QM(a:V∈P)(y:499*b<=1000*l)(c:l+j=b)(t:1<=j):(∑W∈QD b l j P V,Y (J P W))<=O n (-98/100):=by
 let z:=pc q V a;let oo:(#V).choose l<=(b+1)^(j+1):=by
  rw[<-jV (om:l<=#V)];exact K (fd ..) (K (gv (om:#V<=b+1) _)
   (fT om om))
 have⟨x,w⟩:=Qz h;refine K (Q λ W _=>gy fp (fW nm:(1:F)<=8^#(W∩(fz P\V)))) (K (QG h q pp (j:=j) (V:=V) (l:=l) c.le) ?_);refine K (PB (C (bk (P3 oo) (P3 (fd n j)) (Du _) (Du _)) s) s) ?_;push_cast;unfold O;refine Jg ?_;rw[ko,fj,fj,hL,hL,hL,eX Ja,eX x,d,cG,nB]<;>try positivity
 let e:(j:F)+l=b:=by exact_mod_cast (om:j+l=b)
 let v:(1:F)<=j:=by exact_mod_cast t
 let u:(100:F)*j<=52*b:=by exact_mod_cast (om:100*j<=52*b)
 let p':0<=m 2:=lA PA;let r:=(QZ h).2.2.2;let g:m 2<=m n/1000:=by linarith[h.big,hI]
 let k:=QA h;let u':=bZ (λ z=>z*m 2) e;let i:121/100*m n<=(199/200*(l:F)+(j-1)/2)*m 2:=by linarith[h.big,C u p']
 linarith[h.big,L i (Kv.mpr v),C v (Je h),L r (Du j),L g (Du j),C v p']
omit q pp in
lemma QN:1+(n:F)*(b*O n (-98/100))<=O n (3/100):=by let q:(n:F)*(b*O n (-98/100))<=O n (21/1000):=JH h;linarith[YS h (a:=21/1000) (d:=3/100),show 1<=O n (21/1000) from Ll (QZ h).1 nm]
lemma QO:(∑U∈gU n b with QH b P U,Y (J P U))<=O n (3/100):=by
 let x:=(range b).filter λ l=>499*b<=1000*l;let S:=λ V:I n=>x.biUnion λ l=>QD b l (b-l) P V;let L:=(QD b 0 b P ∅).filter (QH b P);let m:(gU n b).filter (QH b P)⊆L∪P.biUnion S:=by
  intro U w;have⟨g,t⟩:=Z w;by_cases a:∀V∈P,1000*#(U∩V)<=499*b
  ·exact dG _ (DZ ⟨DZ ⟨by simpa using g,by simp,λ V v _=>by simpa using a V v⟩,t⟩)
  push Not at a;have⟨V,v,y⟩:=a;let l:#(U∩V)<b:=by by_contra! u;let e:U∩V=U:=aL aN ((Fc g).2.le.trans u);exact t.2 V v (by rw[<-e];exact cO)
  refine cF _ (Fn ⟨V,v,Fn ⟨_,DZ ⟨S4 l,y.le⟩,DZ ⟨by rw[kN l.le];exact g,rfl,?_⟩⟩⟩)
  intro W w d;let m:U∩W⊆U\V:=λ r z=>Fb ⟨(Fg z).1,Fq ((Z q).2.1 w v d) (Fg z).2⟩;let a:=aC m;rw[kH,cU V U,(Fc g).2] at a;lia
 let pos(U:I n):0<=Y (J P U):=fp;refine K (Yb m pos) (K (PG (QI h q pp) ?_) (QN h));have f{α:Type}(D:XA α)(d:α->N n)(z:F) (a:∀i∈D,(∑U∈d i,Y (J P U))<=z):(∑U∈D.biUnion d,Y (J P U))<=#D*z:=by
  induction D using dH with
  |empty=>simp
  | @insert i D v ih=>
   rw[biUnion_insert,dR v];push_cast;rw[jq,PD,kV];exact K (Yb Pr pos) (PG (a _ (iZ ..)) (ih λ _ u=>a _ (kM u)))
 let pc':=cc (bw h).2.1 q;refine K (f P S _ ?_) (C (P3 pc') s);intro V v;let kc:#x<=b:=K (jG ..) (card_range b).le;refine K (f x (λ l=>QD b l (b-l) P V) _ ?_) (C (P3 kc) Jh);intro l i;have⟨j,y⟩:=Z i;have:=S3 j;exact QM h q pp v y om om
omit q pp
lemma QR(x:0<=p)(pp:p<=142/1000)(k):(∑G:E n,∑P,A b k p G P*QQ b (u b G) P)<=iE (E n)*O n (3/100):=by
 let g(P:N n):(∑G:E n,A b k p G P*QQ b (u b G) P)<=O n (3/100)*(∑G,A b k p G P):=by
  by_cases q:P∈Qa n b p
  case neg=>
   simp[A,a,Qb (bw h).2.1,q]
  let y:=C (QO h q pp) (St (s:=o) (λ G _=>@nn _ b k p P G));rw[Sx] at y;refine K ?_ (K (Q λ U _=>QP (bw h).2.1 x k q U) y);simp only[bv (s:=(o:XA (E n)))]
  conv_rhs=>rw[fE]
  refine Q λ G _=>?_;let t:((gU n b).filter (QH b P)).filter (λ U=>U∈u b G)=(u b G).filter (QH b P):=by have:=Lu b G;grind
  simp only[<-bv,t,Su,aD,QQ,num];exact gN (cY ..)
 rw[fE];let z:=Q (s:=o) λ P _=>g P;rw[<-So] at z
 conv_rhs at z=>rw[fE]
 simp_rw[Qc _ _ x] at z;rw[Su,aD,kT,PE,cY] at z;exact z
lemma QS:2+((b:F)+1)^2+O n (3/100)<=O n (6/100)/2000∧(n:F)^2*O n (6/100)<=n*O n (109/100)-(n:F)^2:=by
 let a:((b:F)+1)^2<=O n (3/100):=JH h;let m:(n:F)^2*O n (6/100)<=n*O n (109/100)/2:=JH h;let u:(n:F)^2<=n*O n (109/100)/2:=JH h;exact⟨by linarith[YS h (a:=3/100) (d:=6/100),show 1<=O n (3/100) from Ll (QZ h).1 nm],la⟩
lemma QU(w:(dE b H).Nonempty)(d:¬DG b H P):(n:F)^2*O n (6/100)<=QT b H P:=by
 unfold QT;by_cases a:QQ b H P<=O n (6/100)
 ·let u:O n (109/100)<=Qm b H P:=by unfold Qm;by_contra! l;exact d ⟨by linarith,a⟩
  refine K (QS h).2 (fG ?_ (ak (bH _) (Du _)));exact K (kF (L u (Du n)) Pr) (Qr w P)
 exact eS (Kl (St λ _ _=>(Qo ..).1) (Du _)) (L (iV a) (bH _))
lemma QY(k:X)(y:F):pr n (λ G=>¬HalfGood b k y (u b G))<=1/1000:=by
 let x:=(Qz h).1;refine rare _ (QV b k (iy y)) ((n:F)^2*O n (6/100)/2) s (λ G=>St λ P _=>ak nn bn) ?_ ?_
 ·intro G i
  let H:=u b G;let p:=iy y;let r:=(n:F)^2*O n (6/100);let z:=zp b k (QW y).1 H;let l:(∑P with DG b H P,A b k p G P)<=1/2:=by
   change ¬ ZZ b k H p / 2<=∑P∈chosen b k y H,Lr (Mc b k P) at i;unfold A a;rw[<-bv,filter_comm];simp[<-lS];apply(bW z).mpr;exact Et (iV i) rg
  let m:=Qc b k (QW y).1 G;rw[<-gi o (DG b H)] at m;let t:1/2<=∑P with ¬DG b H P,A b k p G P:=by unfold H p at*;linarith
  refine K (gN (by ring:r/2=1/2*r)) (K (C t (by unfold r O;positivity)) ?_);rw[Sx]
  refine K (Q ?_) (ao (aJ ..) (λ P _ _=>ak nn bn));exact λ P g=>L (QU h ⟨G,DZ ⟨hR _,rfl⟩⟩ (Z g).2) nn
 have⟨g,pp⟩:=QW y;let a:=Qt (n:=n) (bw h).2.1 g k;let z:=QR h g pp k;unfold QV QT;simp[eV,aH];refine K (PG a (K ?_ (L z (bH (n:F))))) ?_
 ·exact gN (by simp[dZ (A ..) ((n:F)^2),<-So])
 linarith[L (QS h).1 (s:0<=iE (E n)*(n:F)^2)]
lemma Wb:2^20*((b:F)+1)^4<=Wa n:=JH h
lemma Wc(a:i=b∨i=b+1):nu n i<=O n x:=by
 rcases a with rfl|rfl
 ·exact h.mean.le
 exact K (nextNu h Pr h.mean.le) (jv (QZ h).1 la)
lemma Wd(u:#U<=b+1)(a:i<=b+1)(y:l<=b):(#(DH U i l):F)<=#(gU n i)*O n (-999/1000)^l:=by
 let k:(#U:F)*i<=1100*(b:F)*b:=by refine K (bk (P3 u) (P3 a) (Du _) (Du _)) ?_;push_cast;nlinarith[(QZ h).2.2.1]
 let s:=lL (R:=o) (t:=i) U (l:=l) (by rw[bB];have:=(QZ h).2.1;lia)
  (@Jh n (-999/1000)) (by rw[bB];exact K k (boundD h y))
 rw[jM] at s;exact K (P3 (aC λ V x=>
  DZ ⟨(Z x).1,(Z x).2.ge⟩)) s
variable(m':Wf r g' z)
include m'
lemma Wg(a:r<=l)(y:2*l<=b+1):x*m n+(l:F)*(-999/1000*m n)+d l*m 2<=z*m n:=by
 have⟨r4,_,k,_⟩:=m';let i:=Je h;let c:0<=m 2:=lA PA;unfold d;rw[cG];let j:(r:F)<=l:=by exact_mod_cast a
 let u:(r:F)<=4:=by exact_mod_cast r4
 let w:(l:F)*m 2<=11/10*m n:=by
  linarith[C (by exact_mod_cast y:2*(l:F)<=b+1) c,QB h,h.big,hI]
 let g:(r:F)*m 2<=m n/1000:=by linarith[C u c,hI,h.big]
 linarith[C h.hi i,C k i,L w (Kv.mpr j),L g (Du l),C j i,ak (Du r) i,ak (Du l) c]
lemma Wh(a:l+g'<=i)(bi:b<=i)(y:b+1<=2*l)(w:l< i):((i:F)-l+1)*m (b+1:F)+(i-l:F)*m n+(-d i+d l)*m 2<=z*m n:=by
 have⟨_,k,_,g⟩:=m';let t:=h.big;let c:0<=m 2:=lA PA;let x:=Je h;let u:(b:F)<=i:=by exact_mod_cast bi
 let e:=K (QA h) (C u c);let f:1<=(i:F)-l:=by linarith[show(l:F)+1<=i by exact_mod_cast w]
 let j:(g':F)<=(i:F)-l:=by linarith[show(l:F)+g'<=i by exact_mod_cast a]
 let r':(g':F)<=2:=by exact_mod_cast k
 let d':0<=(i:F)-l-g':=la;let q:149/100*m n<=((i:F)+l-1)*m 2/2:=by
  linarith[QA h,C (by exact_mod_cast y:(b:F)+1<=2*l) c,hI]
 let z':(g':F)*m 2<=m n/1000:=by linarith[C r' c,hI]
 unfold d;rw[cG,cG];let p:0<=(i:F)-l+1:=la;linarith[L (QZ h).2.2.2 p,L q d',L e (Du g'),L z' p,C j x,C f x,C g x]
lemma ly(j:#U<=b+1)(t:i=b∨i=b+1)(a:r<=l)(w:l< i)(y:l+g'<=i):#(DH U i l)*eo i l<=O n z:=by
 let v:0<=eo i l:=s;rcases jC (2*l) (b+1) with u|u
 ·refine K (C (Wd h j (om:i<=b+1) (om:l<=b)) v) ?_
  rw[eo,mul_mul_mul_comm,μeq];refine K (C (Wc h t) s) ?_;have:=Wg h m' a u;exact JH h
 refine K (C (We j (om:b<=i) w) v) ?_;unfold eo cx;have:=Wh h m' y om u w;rw[<-gX w.le] at this;exact JH h
lemma Wq(j:#U<=b+1){D:N n}(p:D⊆Wi n b)(u:∀V∈D,r<=#(V∩U)∧#(V∩U)<#V∧#(V∩U)+g'<=#V):(∑V∈D,Wj V*Wk U V)<=O n (z+1/1000):=by
 refine K (Wp p _ (((b:F)+1)*(Wa n*O n z)) ?_) ?_
 ·intro i hi
  let T:=D∩gU n i;let c(V)(v:V∈T):#V=i:=(Fc (Fg v).2).2;let t(V)(v:V∈T):#(V∩U)∈range (b+1):=by let y:=u V (Fg v).1;have:=c V v;exact S4 om
  rw[<-hH (g:=λ V=>#(V∩U)) t];refine K (b:=∑_∈range (b+1),Wa n*O n z) (Q ?_) si;intro l _;let R:=T.filter λ V=>#(V∩U)=l;by_cases a:R.Nonempty
  case neg=>
   change (∑V∈R,_)<=_;rw[T7 a,sum_empty];unfold Wa O;positivity
  have⟨V,v⟩:=a;have⟨k,w⟩:=Z v;let y:=u V (Fg k).1;rw[c V k,w] at y;let e:R⊆DH U i l:=by intro B d';exact DZ ⟨(Fg (Z d').1).2,(Z d').2⟩
  let q:=ly h m' j hi y.1 y.2.1 y.2.2;refine K (b:=∑_∈R,Wa n*eo i l) (gN (aX rfl ?_)) ?_
  ·intro x g
   rw[Wj,Wk,(Z g).2,c x (Z g).1,eo,aT]
  rw[Su,aD,dZ];exact L (K (C (P3 (aC e)) s) q)
   Jh
 exact JH h
omit m'
omit h in
lemma zw{D:N n}(m:D⊆gU n i):(∑V∈D,Wj V)=#D*(Wa n*cx i):=by rw[<-aD,<-Su];exact aX rfl λ V w=>by rw[Wj,(Fc (m w)).2]
lemma Wr:(∑V∈Wi n b,Wj V)<=O n (151/100+1/1000):=by
 simpa[Wk,d] using Wq h (um:Wf 0 0 (151/100)) (U:=∅) si Pr (by
  intro V v;have:=Wn.mp v;have:=(bw h).2.1;simp;exact P8 om)
lemma wx(u:U∈Wi n b)(g:N n)(w:F)(a:0<=w)(c:(2:F)^(#(T U∩y g))*2<=w*2^20):
 pr n (WD b (PU U g))<=pr n (WD b g)*(Wj U*w):=by
 let q:(#(T U):F)<=((b:F)+1)^4:=by
  rw[T,aP];exact_mod_cast K (fd ..) (K (gv (Wo u) _) (fT om (om:2<=4)))
 rw[cY];refine K (WE b U g) (C (K (C (bk c q (Du _) s) dl) ?_) s);unfold Wj;linarith[C (L (Wb h) a) (cE #U).le]
lemma WF(u:U∈Wi n b)(q:N n)(c:#(T U∩y q)<=12):pr n (WD b (PU U q))<=Wj U*pr n (WD b q):=by simpa[cY] using wx h u q 1 Pt (by rw[<-iK,PD];exact fT PA om)
omit h in
lemma wt0(n b:X):pr n (WD b (∅:N n))=1:=by rw[show WD b (∅:N n)=(λ _=>True) by funext;simp[WD]];simp[pr,Fintype.card_ne_zero]
lemma WH(u:U∈Wi n b)(v:V∈Wi n b):pr n (λ G=>Wv b G U∧Wv b G V)<=Wj U*(Wj V*Wk U V):=by
 let w:=K Pt (Wm U V);let i:=wx h v {U} _ w (by
  rw[show y ({U}:N n)=T U by simp[y],Wu,Wk,d,T,aP,fH];gcongr;norm_num)
 refine K (DM ?_) (K i (C ?_ (ak Wl w)))
 ·rintro G ⟨e,f⟩;simp[WD,e,f]
 simpa[wt0] using WF h u ∅ (by simp[y])
lemma WL(m:Wf 4 g' z)(w:i=b∨i=b+1){t:F}(q:nu n i<=O n t)(c:t+z+1/1000<=0-1/100):pr n (WJ b i g')<=1/1000:=by
 let x:=λ(U:I n)(G:E n)=>U∈M b G∧∃V∈M b G,V≠U∧4<=#(V∩U)∧#(V∩U)+g'<=#V;let e:Wa n*O n t*O n (z+1/1000)<=1/1000:=by have:=C c (Je h);exact JH h
 let a:(∑U∈gU n i,Wj U)<=Wa n*O n t:=by refine K ?_ (L q Jh);rw[zw (i:=i) Pr,<-μeq,dZ]
 refine K (DK (gU n i) _ x ?_) (K ?_ (K (C a
  Jh) e))
 ·rintro G ⟨U,u,j,l⟩
  exact⟨U,Fd ⟨bT _,j⟩,u,l⟩
 rw[Sx];refine Q λ U y=>?_;let D:=(Wi n b).filter λ V=>4<=#(V∩U)∧#(V∩U)<#V∧#(V∩U)+g'<=#V;let u:U∈Wi n b:=Wn.mpr (by rw[(Fc y).2];exact w);let g:=Wq h m (Wo u) (aJ ..:D⊆Wi n b) (λ _ v=>(Z v).2);refine K (DK D _ (λ V G=>Wv b G U∧Wv b G V) ?_) (K ?_ (L g (@Wl _ U)))
 ·rintro G ⟨j,V,v,d,t,p'⟩
  exact⟨V,DZ ⟨(Ww v).1,t,Wx j v d,p'⟩,Ww j,Ww v⟩
 rw[So];exact Q λ _ v=>WH h u (Z v).1
lemma WM:pr n (λ G=>¬WI b G)<=2/1000:=by
 let a:=WL h (um:Wf 4 2 (-198/100)) (Or.inl rfl) h.mean.le (by linarith[h.hi])
 let c:=WL h (um:Wf 4 1 (-99/100)) (Or.inr rfl)
  (nextNu h Pr h.mean.le) (by linarith[h.hi])
 refine K (DM ?_) (K (DN ..) (K (PG a c) nm));intro G u;unfold WI at u;push Not at u;have⟨U,j,V,v,d,w⟩:=u;rcases Wn.mp (Ww j).1 with e|e
 ·left
  refine⟨U,j,e,V,v,d,w,?_⟩;rcases Wn.mp (Ww v).1 with f|f
  ·exact Et (WB j v d e f) f.symm
  let t:=Wx v j d.symm;rw[cU] at t;lia
 exact Or.inr ⟨U,j,e,V,v,d,w,Wx j v d⟩
lemma WP{T:N n}(g:WI b G)(r:T⊆M b G)(a:#T<=5∨WN b G):pr n (WD b T)<=∏V∈T,Wj V:=by
 induction T using dH with
 |empty=>simp[wt0]
 | @insert U T u ih=>
  let t:T⊆M b G:=K (fC ..) r;let i:=r (iZ ..);rw[dR u] at a;let d:#(T.filter (nA U))<=4:=by
   rcases a with l|l
   ·exact K (jG ..) om
   exact K (aC (jS _ t)) (K (l.2 U i) nm)
  rw[Xr u];exact K (WF h (Ww i).1 T (WO u (λ V v=>g U i V (t v) ga) d)) (L (ih t (a.imp_left (λ _=>om))) (@Wl _ U))
lemma WQ(T:N n)(p:E n->Prop)(y:∀G,p G->WI b G∧T⊆M b G∧(#T<=5∨WN b G)):pr n p<=∏V∈T,Wj V:=by
 by_cases a:∃G,p G
 ·have⟨G,t⟩:=a;have⟨g,r,m⟩:=y G t
  refine K (DM (B:=WD b T) λ G u V v=>Ww ((y G u).2.1 v)) (WP h g r m)
 rw[pr,show o.filter p=∅ from Gc.mpr λ G _ g=>a ⟨G,g⟩,dY,gE,zero_div];exact SN λ _ _=>Wl
lemma WS(D T:N n)(a:#T+j<=5):pr n (WR b j D T)<=(∏V∈T,Wj V)*(∑V∈D,Wj V)^j:=by
 induction j generalizing T with
 |zero=>
  rw[fY,PE];exact WQ h T (WR b 0 D T) λ _ u=>⟨u.1,u.2.1,Or.inl a⟩
 |succ j ih=>
  refine K (DK (D\T) _ (λ V=>WR b j D (PU V T)) ?_) ?_
  ·rintro G ⟨g,t,p⟩
   have⟨V,v⟩:=P8 (om:0<#((M b G∩D)\T));have⟨v',d⟩:=Fa v;refine⟨V,Fb ⟨(Fg v').2,d⟩,g,iH (Fg v').1 t,?_⟩;rw[show(M b G∩D)\PU V T=((M b G∩D)\T).erase V from ga,eB v];lia
  rw[iK,<-aT,So];let s:0<=(∏V∈T,Wj V)*(∑V∈D,Wj V)^j:=ak (SN λ _ _=>Wl) (iL (St λ _ _=>Wl) _);refine K (Q ?_) (ao aO
   λ V _ _=>ak s (@Wl _ V))
  intro V v;let d:V∉T:=(Fa v).2;refine Et (ih (PU V T) (by rw[dR d];lia)) ?_;rw[Xr d];ring
lemma WXc(u:#U<=b+1):(∑V∈WX b U,Wj V*Wk U V)<=O n (-484/1000):=by
 let e:=Wq h (um:Wf 2 1 (-485/1000)) u (aJ ..:WX b U⊆Wi n b)
  λ V v=>by let y:=(Z v).2;exact⟨y.1,y.2,y.2⟩
 exact K e (jv (QZ h).1 nm)
lemma WT:pr n (λ G=>¬WN b G)<=3/1000:=by
 let D:=@WX n b;let g:=λ G:E n=>∃U∈Wi n b,WR b 4 (D U) {U} G;let t:pr n g<=1/1000:=by
  let a:O n (151/100+1/1000)*O n (-484/1000)^4<=1/1000:=JH h;refine K (DK (Wi n b) _ (λ U=>WR b 4 (D U) {U}) (λ _ u=>u)) (K ?_ (K (C (Wr h) s) a));rw[Sx];refine Q λ U u=>?_;let c:=WXc h (Wo u);let z:=WS h (D U) {U} (j:=4) si;rw[Gs] at z;exact K z (L (kI (St λ _ _=>Wl) (K (Q (λ V _=>gy (@Wl _ V) (Wm U V))) c) _) (@Wl _ U))
 refine K (DM ?_) (K (DN ..) (K (PG (WM h) t) nm));intro G z;by_cases c:WI b G
 ·right
  let m:¬∀U∈M b G,#((M b G).filter (nA U))<=3:=λ l=>z ⟨c,l⟩;push Not at m;have⟨U,u,t⟩:=m;refine⟨U,(Ww u).1,c,S6 u,K (t:4<=_) ?_⟩;apply aC;intro V v;have⟨j,d,a⟩:=Z v;exact Fb ⟨Fh ⟨j,DZ ⟨(Ww j).1,a,Wx u j d⟩⟩,λ e=>d (Fs e)⟩
 exact Or.inl c
lemma WW(D:N n){w:I n->F}(p:∀V,0<=w V):(∑G,WU b D w G)<=iE (E n)*Lr (∑V∈D,Wj V*w V):=by
 let e(G:E n):WU b D w G=∑T∈D.powerset,if WN b G∧T⊆M b G then ∏V∈T,w V else 0:=by
  unfold WU;split
  next u=>
   simp only[u,jF,<-bv,Gp];rw[show D.powerset.filter (λ T=>T⊆M b G)=(D∩M b G).powerset by
    ext;simp only[ac,gw,gK]]
  next u=>simp[u]
 let y:(∏V∈D,(1+Wj V*w V))<=Lr (∑V∈D,Wj V*w V):=by rw[my];refine Gn (λ V _=>dX Pt (ak Wl (p _))) ?_;intro V _;rw[kV];exact fg _
 refine K ?_ (L y (Du _));simp_rw[e];rw[fE,Gp,So];refine Q λ T _=>?_;let z:=WQ h T (λ G=>WN b G∧T⊆M b G) λ _ u=>⟨u.1.1,u.2,Or.inr u.1⟩;rw[pr,WC (λ G:E n=>WN b G∧T⊆M b G)] at z;let t:=(bW (s:(0:F)< iE (E n))).mp z;rw[<-bv,Su,aD,Xt];exact Et (C t (show 0<=∏V∈T,w V from SN λ _ _=>p _)) rg
lemma Re:pr n (λ G=>WN b G∧O n (56/100)<∑U∈iA b (u b G),Y (J (u b G) U))<=1/1000:=by
 let f:=λ G:E n=>∑U∈gU n b,cx b*WU b (WX b U) (WY U) G;let a(U:I n)(G:E n):0<=cx b*WU b (WX b U) (WY U) G:=ak dl (WV _ _ (WZ _) _);let x:=(Qz h).1;refine rare _ f (O n (56/100)*O n (96/100)) s (λ G=>St λ U _=>a U G) ?_ ?_
 ·rintro G ⟨g,q⟩
  refine K (C q.le Jh) ?_;rw[Sx];refine K (Q ?_) (ao (K (aJ ..) aO) λ _ _ _=>a _ G);intro U j;let T:=WX b U∩M b G;let k:=λ V:I n=>(#(V∩U)).choose 2;let a:=O n (48/100);let z:1<=a:=Ll (QZ h).1 nm;let x:=(Qz h).1;let t:O n (96/100)=a^2:=by unfold a O;rw[sq,<-hN x];norm_num
  let e:#(aI U∩y (u b G))<=∑V∈T,k V:=by
   refine uo (WA (bw h).2.1 G) λ V v t=>Fh ⟨DZ ⟨(Ww v).1,t,?_⟩,v⟩;let a:=Tq j;have:=Wn.mp (Ww v).1;let i:V=U->False:=by
    rintro rfl;exact(Fa (Z j).1).2 (DZ ⟨hR _,a,(iq G _).mpr (Wy (Ww v) a)⟩)
   grind[aL,cO,aN,aC]
  let l:=Rc T k (K (Z j).2 e);let d:Y (J (u b G) U)<=cx b*2^(∑V∈T,k V):=by rw[fS (Tq j)];exact Wt (fT PA e)
  rw[t,WU,aZ g];refine K (bk d (fT z l) (bH _) s) ?_;rw[aT,<-lU,<-lU,<-Xt];refine L (Gn (λ V _=>ak s (iL la _)) ?_) dl;intro V v;let i:Wk U V=2^k V:=by simp[Wk,k,OMA.S_erdos_1156.d]
  rw[WY,i];refine eS Pt (L ?_ s);split
  ·rw[t]
   exact K (fT z (gC ..)) (ej Jh)
  next w=>
   rw[hO];let r:k V<=1:=cH _ (om:#(V∩U)<=2);exact Et (fT z (K (eK ..) r)) (jO _)
 let p:nu n b*Lr 1<=O n (56/100)*O n (96/100)/1000:=by
  rw[h.mean];exact JH h
 unfold f;rw[fE];refine K (b:=∑_∈gU n b,cx b*(iE (E n)*Lr 1)) (Q ?_) ?_
 ·intro U j
  rw[<-So];refine L (K (WW h _ (WZ U)) (L (Dd.mpr ?_) (Du _))) dl;let z:#U<=b+1:=by rw[(Fc j).2];lia
  let e:=WXc h z;let T:=(WX b U).filter λ V=>3<=#(V∩U);let g:=Wq h (um:Wf 3 1 (-99/100)) z
   (K (aJ ..) (aJ ..):T⊆Wi n b) (λ V v=>by
    let i:=(Z (Z v).1).2;exact⟨(Z v).2,i.2,i.2⟩)
  have k{a d:F}(m:a+d<= -1/1000):O n a*O n d<=1/2:=by
   refine K (YT h m) ?_;let r:=YS h (by norm_num:-(1:F)/1000+1/1000<=0);rw[show O n 0=1 by simp[O]] at r;linarith
  let v:=PG (K (C e (@Jh n (48/100)))
   (k nm)) (K (C g (@Jh n (96/100))) (k nm))
  unfold T at v;simp only[Sx,bv (s:=WX b U),add_halves] at v;rw[<-aH] at v;exact K (gN (aX rfl λ V _=>by unfold WY;split<;>ring)) v
 rw[Su,aD,<-aT,μeq];linarith[L p (Du (iE (E n)))]
lemma Rg(v:Fin n):(∑V∈Rf b v,Wj V)<=2*(Wa n*(((b:F)+1)/n)*O n x):=by
 let a:=(Qz h).1;refine Wp (aJ ..) _ _ (λ i g=>?_);let z:=((b:F)+1)/n;let t:=lL (R:=o) (t:=i) {v} (l:=1) (by rw[bB];have:=(QZ h).2.1;lia)
  (by unfold z;positivity:0<=z) (by
   rw[bB,gj,kj,PD,kA];unfold z;rw[bI _ a.ne'];exact_mod_cast (om:i<=b+1))
 rw[jM,jO] at t;let S:=Rf b v∩gU n i;let q:(#S:F)<=#(gU n i)*z:=by refine K (P3 (aC ?_)) t;intro V m;have⟨w,j⟩:=Fg m;exact DZ ⟨j,P9 ⟨v,Fh ⟨(Z w).2,jy _⟩⟩⟩
 rw[zw (i:=i) cO];refine K (C q s) (K ?_ (L (Wc h g) s));rw[<-μeq];unfold z;exact gN rg
lemma Rj:2*(Wa n*(((b:F)+1)/n)*O n x)+m n+m 1000<=Ri n b x*m 2:=by
 have⟨a,g⟩:=Qz h;let r:0<Ri n b x:=s;let i:2*(Wa n*(((b:F)+1)/n)*O n x)<=Ri n b x/10:=by
  unfold Ri Rh;have:=C (fy 0 (x-1)) (Je h);have:=Jc 10;exact JH h
 let q:(b:F)+1<=Ri n b x/10:=by
  unfold Ri Rh;have:=C (fO 0 (x-1)) (Je h);have:=Jc 10;exact JH h
 let z:m n<=(b:F)+1:=by linarith[h.big,QA h,L hI.le g.le]
 linarith[h.big,Jc 1000,L gG.le r.le]
lemma Rk(G:E n)(v):num (y (u b G)) (λ e=>v∈e)<=(#(Rf b v∩M b G):F)*((b:F)+1)^2:=by
 let q:=Rf b v∩M b G;let a:(y (u b G)).filter (λ e=>v∈e)⊆y q:=by
  refine K (jS _ (WA (bw h).2.1 G)) ?_;unfold y q Rf M T;exact ga
 let i:#(y q)<=#q*(b+1)^2:=ds λ _ t=>Wo (Ww (Fg t).2).1;unfold num;rw[WC (λ e:I n=>v∈e)];let z:=(aB (α:=F)).mpr (K (aC a) i);push_cast at z;exact z
lemma Rl:pr n (λ G=>WN b G∧∃v,¬vg b x G v)<=1/1000:=by
 let a:=λ v:Fin n=>WU b (Rf b v) (λ _=>1);let t:=Lr (Ri n b x*m 2);let l:=(Qz h).1;let p(v)(G):0<=a v G:=WV _ _ (λ _=>Pt) _;refine rare _ (λ G=>∑v,a v G) t (iB _) (λ G=>St λ v _=>p v G) ?_ ?_
 ·rintro G ⟨g,v,q⟩
  refine K ?_ (gD (f:=λ i=>a i G) (λ i _=>p i G) (hR v));let j:Ri n b x<=(#(Rf b v∩M b G):F):=(bW s).mpr (K (iV q) (Rk h G v));unfold a WU t;rw[aZ g,kB,one_add_one_eq_two];rw[<-Lk Ja,<-Lp,Lk Ja];exact Dd.mpr (C j (lA PA))
 rw[fE];refine K (b:=∑_v:Fin n,(iE (E n):F)*(1/1000/n*t)) (Q ?_) (by rw[Su,aD,bB];field_simp;exact Pr);intro v _;let e:=WW h (Rf b v) (w:=λ _=>1) (λ _=>Pt);simp[PE] at e;refine K e (L ?_ (Du _));let r:=Dd.mpr (by linarith[Rg h v,Rj h]:(∑V∈Rf b v,Wj V)+m n+m 1000<=Ri n b x*m 2);rw[lB,lB,Lk l,Lk nm] at r;unfold t;field_simp;linarith
lemma Rm:pr n (λ G=>¬LocalB b (x-1) (u b G))<=5/1000:=by
 refine K (DM ?_) (K (DN ..) (K (PG (WT h) (K (DN ..) (PG (Rl h) (Re h)))) nm));simp only[LocalB,vg,Rh];grind
lemma Tx(u:#U=b){D:N n}(j:D⊆Th b H U)(m:Wf r 1 z)(g:∀V∈D,r<=#(V∩U)):(∑V∈D,Y (Ta H U V))<=O n (z+1/1000):=by
 let y(V)(v:V∈D):V∈eF b H:=(Z (j v)).1;let c:=Wq h m (U:=U) om (D:=D)
  (λ V v=>Wn.mpr (Or.inl (Tp (y V v)))) (λ V v=>by
   let i:=Tp (y _ v);let d:=(Z (j v)).2.1;let l:#(V∩U)<#V:=by by_contra! q;let k:V∩U=V:=aL aN q;exact d (aL (by rw[<-k];exact cO) om)
   exact⟨g _ v,l,l⟩)
 refine K (Q ?_) c;intro V v;let a:=ij H V U;rw[Ta,Ts,Wj,Tp (y _ v),Wk,d,fH];let t:(2:F)<=Wa n:=by let b':(1:F)<=((b:F)+1)^4:=fW si;linarith[Wb h]
 exact bk (K (Tv (y _ v)) (C t dl)) (fT PA a) s s
lemma Ty:0<B n:=jX (Qz h).1 _
lemma Tz:B n<=1/10000:=JH h
lemma TA:B n<=1:=by linarith[Tz h]
lemma TB:B n^2<=B n:=by nlinarith[Tz h,Ty h]
lemma TD(u:#U=b)(H:N n):(∑V∈Th b H U,Y (Ta H U V))<=B n:=K (Tx h u Pr (um:Wf 2 1 (-485/1000)) (λ V v=>Tw (Z v).2.2)) (jv (QZ h).1 nm)
lemma TE(u:#U=b)(H:N n):(∑V∈Ti b H U,Y (Ta H U V))<=B n^2:=by rw[TC];exact K (Tx h u (aJ ..) (um:Wf 3 1 (-99/100)) (λ V v=>(Z v).2)) (jv (QZ h).1 nm)
lemma TG:Tf n<=B n^2:=by rw[TC];exact jv (QZ h).1 nm
variable(w:Tg H f)
include w
lemma TJ(t:S⊆J H o)(a:#S<=b.choose 2):|qp f S-Y S|<=B n^2*Y S:=by
 let u:(#S:F)<=(b:F)^2:=by exact_mod_cast K a (fd ..)
 let y:2*#S*Tf n<=B n^2:=K (C (show 2*(#S:F)<=2*(b:F)^2 from la) (show 0<=Tf n from Jh)) (JH h);let g:0<=(#S:F)*Tf n:=s;let E(z:F):Lr (#S*z)*Y S=∏_e∈S,Lr z/2:=by rw[kB,mA,<-Lp,div_eq_mul_one_div _ ((2:F)^#S)];rfl
 let q:qp f S<=Lr (#S*Tf n)*Y S:=by rw[E];exact Gn (λ _ _=>(RK _).le) λ i v=>(TH (w i (t v))).2
 let m:Lr (-(#S*Tf n))*Y S<=qp f S:=by rw[<-mH,E];exact Gn (λ _ _=>by positivity) λ i v=>(TH (w i (t v))).1
 let i:=TI (show(#S:F)*Tf n<=1/2 by linarith[TB h,Tz h]);rw[cK g] at i;let p:=@fp _ S;rw[Ld];constructor
 ·linarith[C y p,C (fg (-(#S*Tf n))) p,C g p]
 linarith[C i p,C y p]
lemma TK(s:S⊆J H o)(a:#S<=b.choose 2):qp f S<=2*Y S:=by linarith[(Fe (TJ h w s a)).2,C (K (TB h) (TA h)) (@fp _ S)]
lemma TL(a:e∈J H o):|Rq (f e)-1/2|<=B n^2:=by let k:=TJ h w (S6 a) (by rw[gj];exact fF (bw h).2.1);simp[qp,Y,Jk] at k;linarith[bH (B n)]
omit w
lemma TN(v:e∈T o):(∑_∈TM b e,cx b)=bS n b:=by
 let en:#e=2:=(Fc v).2;let bn:=(bw h).2.1;let a:#(TM b e)=(n-2).choose (b-2):=by
  let c:#(TM b e)=#((o\e).powersetCard (b-2)):=by
   refine card_bij' (λ V _=>V\e) (λ W _=>W∪e) ?_ ?_ ?_ ?_
   ·simp[jB,TM,T,gU,en];grind[dV]
   ·intro W p
    have⟨t,r⟩:=Fc p;let g:PV W e:=Fr λ i u=>(Fa (t u)).2;exact DZ ⟨Fd ⟨bT _,by rw[cQ g,en,r];lia⟩,Fd ⟨gP,en⟩⟩
   ·exact λ V p=>jL (Fc (Z p).2).1
   intro W p;let t:=(Fc p).1;grind
  rw[c,aP,dV (bT _),bB,en]
 rw[Su,aD,a,bS,nu,d,d];let dn:0<(n.choose 2:F):=P7 (fF (by have:=(QZ h).2.1;lia));let q:=bZ (Nat.cast:X->F) (hZ bn:n.choose b*b.choose 2=n.choose 2*(n-2).choose (b-2));rw[ku,ku] at q;apply(eq_div_iff dn.ne').mpr;unfold cx d;linarith[bZ (λ z:F=>z*(2:F)^(-(b.choose 2:F))) q]
lemma TO:bS n b<=B n:=by
 let u:=(bw h).1;let v:(n:F)^2/4<=d n:=by rw[d,cG];nlinarith
 let w:d b<=(b:F)^2:=by unfold d;exact_mod_cast fd b 2
 have⟨a,m⟩:=Qz h;rw[bS,h.mean];refine K (PB (L w (@Jh n x)) (Du _)) (K (PC s s v) ?_);exact JH h
lemma TQ(v:e∈J H o):(∑_∈RQ b H e,cx b)<=B n:=K (ao (λ _ u=>TP u) (λ _ _ _=>dl))
  ((TN h (Fa v).1).le.trans (TO h))
include w
lemma TV(u:U∈RQ b H e):qp f ((J H U).erase e)<=8*cx b:=by let v:=TK h w (TT H e U) (TU H e (Tp (Z u).1));linarith[TS u]
lemma TW(e):(∑U∈RW b H e,qp f (J H U))<=2*Tk b H e:=by rw[Tk,So];exact Q λ U u=>TK h w (RU H U) (Tr (Tq (Z u).1))
lemma fq{T:N n}(t:T⊆gY b H)(U:I n):(∑V∈T,qp f (Ta H U V))<=2*∑V∈T,Y (Ta H U V):=by rw[So];refine Q λ V v=>TK h w (K aO (RU H V)) (K (aC aO) (Tr (To (t v))))
lemma Yc(a:#V=b):(∑W∈Ya b H V,qp f (Ta H V W))<=2*(B n+Tj b H V):=by refine K (fq h w (aJ ..) V) (L (K (Yb ?_ (@Tl _ H V)) (PG (TD h a H) Pr)) Pq);unfold Th eF;exact ga
omit w
lemma qa(u:U∈RQ b H e):(∑V∈Ye b H e U,Y (Ta H U V))<=B n:=K (ao (λ _ v=>Yf v) (λ _ _ _=>Tl)) (TD h (Tp (Z u).1) H)
lemma Yv(u:U∈RQ b H e):0<=Yq b H e U∧Yq b H e U<=B n:=⟨St λ _ _=>ak Tl (by split<;>norm_num),K (Q λ _ _=>eT Tl (by split<;>norm_num)) (qa h u)⟩
lemma YA(d:e∈J H o):0<=Yx b H e∧Yx b H e<=4*B n:=by
 constructor
 ·exact St λ U u=>ak fp
   (Kv.mpr ((Yv h u).2.trans (TA h)))
 refine K ?_ (L (TQ h d) nm);rw[So];exact Q λ _ u=>K (eT fp
  (eD _ (Yv h u).1)) (TS u)
lemma YH(d:e∈J H o):|bS n b-Yx b H e/2|<=B n^2+4*YG b H e:=by
 let q:=TM b e;let W:=λ U=>Y ((J H U).erase e)*(1-Yq b H e U);let l:Yx b H e=∑U∈q,if U∈RQ b H e then W U else 0:=by rw[<-bv,eH,T8 (show RQ b H e⊆q from λ _ u=>TP u)];rfl
 let s:=K (TN h (Fa d).1).le (TO h);rw[l,<-TN h (Fa d).1,lS,<-bC];refine K (Kf ..) (K ?_
  (PG (by rw[sq];exact L s (Ty h).le:B n*(∑_∈q,cx b)<=B n^2)
   Pr))
 unfold YG;rw[bv,So,So,<-aH];refine Q λ U u=>?_;let c:=cE b;let i:=ak (Ty h).le c.le;let v:#U=b:=(Fc (Z u).1).2;by_cases g:PV (T U) (y H)
 ·let p:U∈RQ b H e:=by
   let t:U∈gY b H:=by refine Fb ⟨(Z u).1,?_⟩;exact λ j=>Fq g (Z u).2 (Fn ⟨U,j,(Z u).2⟩)
   refine DZ ⟨Fb ⟨t,?_⟩,Fb
    ⟨(Z u).2,(Fa d).2⟩⟩
   simp[iA,R5 g]
  let t:=Yv h p;simp[aZ p,bA (not_not.mpr g),W,TR (Z u).2,J,cj g,<-fS v];rw[Ld];constructor<;>linarith[C t.1 c.le,C t.2 c.le]
 rw[aZ g];by_cases p:U∈RQ b H e
 ·let z:=Yv h p
  let a:W U<=4*cx b:=K (eT fp
   (eD _ z.1)) (TS p)
  let t:0<=W U:=ak fp (Kv.mpr (K z.2 (TA h)));rw[aZ p,Ld];constructor<;>linarith
 rw[bA p,Ld];constructor<;>linarith
lemma rr(H:N n)(D:N n)(f:I n->F)(t:D⊆gY b H)(p:∀V,0<=f V):
 (∑U∈eF b H,Y (J H U)*∑V∈D with V≠U∧RY H (J H U) V,Y (Ta H U V)*f V)<=B n*∑V∈D,Y (J H V)*f V:=by
 simp only[So];simp only[bv];rw[fE];simp only[<-bv];refine Q λ V v=>?_;let a:=C (TD h (To (t v)) H) (ak (@fp _ (J H V)) (p V));rw[Sx] at a;refine K (Q ?_) (K (ao ?_ (λ U _ _=>ak Tl (ak fp (p _)))) a)
 ·intro U _
  simp only[Ta,Ts,cU (J H U) (J H V)];exact gN rg
 simp only[Th,RY,cD,ac,jB];grind
lemma YO(H:N n):(∑U∈eF b H,Y (J H U)*Tj b H U)<=B n*xi b H:=by let e:=rr h H (iA b H) (λ _=>1) (aJ ..) (λ _=>Pt);simp only[PE] at e;refine K (gN (aX rfl λ U u=>?_)) e;unfold Tj;congr 2;ext;have:=(Fa u).2;grind
lemma YU:d b<=O n (1/1000):=K (by unfold d;exact_mod_cast fd b 2:d b<=(b:F)^2) (JH h)
lemma YW(t:xi b H<=O n (56/100)):(∑e∈J H o,Tk b H e)<=O n (57/100)∧(∑e∈J H o,Yy b H e)<=4*O n (57/100):=by
 let q:d b*O n (56/100)<=O n (57/100):=K (C (YU h) Jh) (YT h);let a:=K (L t (show 0<=d b from Du _)) q;refine⟨K (YK _ _ _ (λ _ u=>Tq u) (λ _=>fp)) a,K (YK _ (eF b H) (λ U=>Y (J H U)*Ys b H U) (λ _ u=>Tp u) (λ _=>ak fp (K (bH _) (Yu ..)))) ?_⟩;let m:nu n b*B n^2<=O n (56/100):=by rw[h.mean];exact JH h
 refine K ?_ (by linarith[a,K (L m (show 0<=d b from Du _)) q]:d b*(2*(nu n b*B n^2)+2*xi b H)<=4*O n (57/100))
 refine L ?_ (Du _);unfold Ys;simp only[eV,aH];rw[<-Sx];let g:(∑U∈eF b H,Y (J H U))<=2*nu n b:=by
  rw[<-μeq,<-aD,<-Su,So];exact K (Q λ _ u=>Tv u) (ao (K aO aO) (λ _ _ _=>ak Pq dl))
 let y:=K (YO h H) (dQ (show 0<=xi b H from St λ _ _=>fp) (TA h));let z:(∑U∈eF b H,Y (J H U)*Yr b H U)<=xi b H:=K (rr h H (eF b H) (Tj b H) aO (λ _=>Tm)) (K (L y (Ty h).le) (dQ (show 0<=xi b H from St λ _ _=>fp) (TA h)));linarith[C g (bH (B n))]
lemma Pj:Le2 n^6/n<=Tf n:=by
 let a:=(Qz h).1;let l:0<Le2 n:=by linarith[(dN h.big).1]
 let b':Le2 n<=b+1:=by linarith[h.bL.1]
 have:=gL l b';exact JH h
lemma Pk:Tf n*(O n (3/5)+O n 2*Tf n^2)<=err n/10000:=by
 let t:0< m n:=by linarith[h.big]
 let a:O n 2*Tf n^2<=O n (3/5):=JH h;let d:10000*(Tf n*(O n (3/5)+O n 2*Tf n^2))*m n<=1:=by
  suffices 20000*(Tf n*O n (3/5))*m n<=1 by linarith[C (L a (show 0<=Tf n from Jh)) t.le]
  have:=gL t h.small.2.2.1;let u:m (aV n)=1/1000*m n:=eX (Qz h).1 _;have:=Jc 20000;exact JH h
 rw[err,mM (bV nm (by linarith[h.big]))];exact(dC nm).mpr ((dC t).mpr la)
include c w
lemma TX(d:e∈J H o):RT b H f e<=8*B n:=by rw[Td c];refine K ?_ (L (TQ h d) (nm:(0:F)<=8));rw[So];exact Q λ _ u=>K (eT RM (RD c)) (TV h w u)
lemma TY(d:e∈J H o):|RS b H f e-Rq (f e)|<=8*B n+2*Tk b H e:=by
 let y:=Fe (K (RX c d f) (TW h w e));let p:0<=RT b H f e:=Ry;rw[Ld];constructor<;>linarith[y.1,y.2,K (dQ p (RL (f e)))
  (TX h c w d),ak (RK (f e)).le p,Ty h]
omit h c w in
lemma XX{q z m k d l r:F}(g:|q-d|<=r*d)(a:0<=z)(b:z<=1)(w:0<=d)(y:|z-m*k|<=l):
 |q*z-m*(d*k)|<=d*(l+r):=by
 rw[show q*z-m*(d*k)=d*(z-m*k)+(q-d)*z by ring]
 refine K (abs_add_le ..) ?_;rw[lG,lG,cK w,cK a];linarith[L y w,K (eT (fI (q-d)) b) g]
omit h w in
lemma rv:D b H f (λ R=>e∉R)=1-RS b H f e:=RV f _ c
lemma Yh(s:e'∈J H V)(d:e≠e'):
 |D b H f (λ R=>e∉R∧e'∉R)-(1-RS b H f e)/2|<=10*B n+2*Tj b H V:=by
 let y:=RU H V s;let j(P:N n->Prop)(g:∀R,P (R∪{e'})->P R):D b H f (λ R=>e'∈R∧P R)<=Rq (f e')*D b H f P:=by
  let a:=Rx c (S6 y) f P;simp only[dJ,qp,Gs] at a;rw[a];exact L (RC λ R _ t=>g R t.2) (RK _).le
 let a:=j (λ R=>e∉R) (by simp[d]);let t:=j (λ R=>e∈R) (by simp[d])
 let q:Tk b H e'<=Tj b H V:=by
  refine K (Q ?_) (ao ?_ (λ _ _ _=>Tl))
  ·exact λ _ _=>Tu aO
  exact λ W z=>DZ ⟨(Z z).1,cD.mpr ⟨e',(Z z).2,s⟩⟩
 let z:=RF b H f (λ R=>e'∈R) (λ R=>e∈R);let r:=RF b H f (λ R=>e∉R) (λ R=>e'∈R);rw[show(λ R:N n=>e∉R∧e'∈R)=(λ R=>e'∈R∧e∉R) by funext;simp[nr]] at r
 let i:=eT (fI (Rq (f e')-1/2)) (RD (P:=λ R=>e∉R) (f:=f) c);let k:=(K i (TL h w y));rw[<-cK (Ry:0<=D b H f (λ R=>e∉R)),<-lG,rv c] at k;rw[rv c] at r a;let l:=(Fe (TY h c w y)).1;unfold RS at*;rw[Ld];constructor<;>linarith[Fe k,Ty h,TB h,@Tm _ b H V]
omit c in
lemma Yo(j:U∈RQ b H e)(v:V∈Ye b H e U):
 (∑W∈(Ye b H e U).erase V,qp f (Ta H U W\Ta H U V))<=8*B n:=by
 let a:(∑W∈(Ye b H e U).erase V,Y (Ta H V W))<=B n+B n:=by
  rw[<-gi _ (RY H (J H V))];refine PG (K (ao ?_ (λ _ _ _=>Tl))
   (TD h (Tp (Z v).2.1) H)) (K ?_ (qa h j))
  ·intro W w
   have⟨z,s⟩:=Z w;have⟨d,t⟩:=Fo z;exact DZ ⟨(Z t).2.1,d,s⟩
  refine K (Q ?_) (ao (K (aJ ..) (fV ..)) (λ _ _ _=>Tl));intro W w;let u:PV (J H W) (J H V):=not_not.mp (Z w).2;rw[Ta,cj u];exact Tu aO
 refine K (b:=∑W∈(Ye b H e U).erase V,4*Y (Ta H V W)) (Q ?_) (by rw[<-So];linarith)
 intro W g;let i:=(Fo g).2;have⟨s,_,y,_⟩:=Yg i;let k:Ta H U W\Ta H U V⊆J H W:=K aO aO;refine K (TK h w (K k (RU H W)) (K (aC k) (Tr (Tp (Z i).2.1)))) ?_;let q:Y (Ta H U W\Ta H U V)<=2*Y (Ta H V W):=by
  refine K (Tu (show Ta H V W\{s}⊆Ta H U W\Ta H U V by
   rw[y];simp[Ta,jB];grind)) ?_
  rw[Ts,cY];exact C (Et (fT PA (K (aC cO) (gj _).le)) (jO _)) fp
 linarith
lemma Yk(j:U∈RQ b H e)(v:V∈Ye b H e U):|D b H f (RI (Ye b H e U) (Yj H e U) V)-(1-RS b H f e)*Yi H e U V| <=40*Y (Ta H U V)*(B n+Tj b H V):=by
 have⟨s,t,r,y⟩:=Yg v;let a:=(Z v).2.1;let u:=(Z j).2;let c':=(Fa a).1;let T:=(J H V).erase s;let q:=λ R:N n=>e∉R∧s∉R;let P:=λ R:N n=>∀W∈Ye b H e U,RH W V->¬Yj H e U W (R∪T);let z:=D b H f (λ R=>ok b H (R∪T)∧q R∧P R);let k:=if e∈J H V then (1:F) else 1/2;let sub:T⊆J H V:=fV _ _;let p:D b H f (RI (Ye b H e U) (Yj H e U) V)=qp f T*z:=by
  let i:e∉T:=by unfold T;rw[<-r];exact λ d=>(Fa d).2 u
  unfold RI Yj;simp only[r,and_assoc];rw[Rx c (K sub (RU H V))];apply bZ;refine RE λ R _=>?_;let m(l:ok b H (R∪T)):s∉R:=by
   have:=l V c';simp[jB,T] at this;grind
  simp only[P,Yj,q,bF,i];grind
 let i:z<=D b H f q:=RC (λ _ _ g=>g.2.1);let o:D b H f (λ R=>ok b H (R∪T)∧q R)-z<=8*B n:=by
  unfold z;rw[RP (λ R=>ok b H (R∪T)∧q R∧P R) _ (λ _ _ g=>⟨g.1,g.2.1⟩)];refine K (RG ((Ye b H e U).erase V) _ (λ W R=>Ta H U W\Ta H U V⊆R) ?_) (K (Q (λ W _=>RN c (K (K aO aO) (RU H W)))) (Yo h w j v));let z:¬RH V V:=lt_irrefl _;simp only[P,Yj,eW,jB,ag,bF,r,T,eW];grind
 let d:|D b H f q-(1-RS b H f e)*k|<=10*B n+2*Tj b H V:=by
  by_cases g:e=s
  ·subst s
   simp only[q,k,aZ t,and_self,PE,rv c,O1,abs_zero];exact dX (ak nm (Ty h).le) (ak Pq Tm)
  let l:e∉J H V:=λ t=>g (Fs (y ▸ Fh ⟨t,u⟩));simpa only[k,bA l,mul_one_div,q] using Yh h c w t g
 let g:|z-(1-RS b H f e)*k|<=24*(B n+Tj b H V):=by
  let m':D b H f q-D b H f (λ R=>ok b H (R∪T)∧q R)<=2*(B n+Tj b H V):=by
   rw[RP _ q (λ _ _ u=>u.2)];refine K (RG (Ya b H V) _ (λ W R=>Ta H V W⊆R) ?_) (K (Q λ W _=>RN c (K aO (RU H W))) (Yc h w (Tp a)));simp only[Ya,ok,ac,Ta,RY,cD,ag,jB,bF,q,T,eW] at*;grind
  rw[Ld];constructor<;>linarith[Fe d,Ty h,@Tm _ b H V]
 rw[p,Yi,r];refine K (XX (TJ h w (TT H s V) (TU H s (Tp a))) Ry (K i (RD c)) fp g) ?_;rw[aT 40,dZ 40];exact L (by linarith[TB h,Ty h,@Tm _ b H V]) fp
lemma Yw(j:U∈RQ b H e):|D b H f (Tb b H e U)-(1-RS b H f e)*(1-Yq b H e U)|<=60*Ys b H U:=by
 let T:=Ye b H e U;let A:=RZ b H e U;let P:=Yj H e U;let y:=D b H f (λ R=>∃V∈T,P V R);let m:=1-RS b H f e;let s:=D b H f (Tb b H e U);let t:T⊆A:=aJ ..;let Qm:m-s=D b H f (λ R=>∃V∈A,P V R):=by
  unfold m s;rw[<-rv c,RP (Tb b H e U) (λ R=>e∉R) (λ _ _ r=>r.1)];refine RE λ R _=>?_;simp[Tb,P,Yj,A];grind
 let lo:y<=m-s:=by rw[Qm];exact RC λ _ _ ⟨V,v,p⟩=>⟨V,t v,p⟩
 let a:m-s-y<=2*(B n^2+Tj b H U):=by
  rw[Qm];unfold y;rw[RP (λ R=>∃V∈T,P V R) (λ R=>∃V∈A,P V R) (λ _ _ ⟨V,v,p⟩=>⟨V,t v,p⟩)];refine K (RG (A\T) _ P (by simp only[ag];grind)) ?_
  refine K (Q ?_) (K (fq h w (show A\T⊆gY b H from K aO (aJ ..)) U) ?_)
  ·exact λ V _=>K (RC λ _ _ u=>u.1) (RN c (K aO (RU H V)))
  refine L (K (Yb ?_ (@Tl _ H U)) (PG (TE h (Tp (Z j).1) H) Pr)) Pq;simp[A,T,RZ,Ye,Ti,Th,eF,jB,ag,bF,ac];grind
 let q:|y-m*Yq b H e U|<=40*(B n^2+Yr b H U):=by
  unfold y Yq;rw[RJ,So,<-bC];refine K (Kf ..) (K (Q (λ _ v=>Yk h c w j v)) ?_);simp[aT,eV,<-So,aH,<-Sx];rw[<-eV,<-eV];apply L _ nm;rw[sq];refine PG (C ?_ (Ty h).le) ?_
  ·exact qa h j
  exact ao (λ _ v=>Yf v) (λ _ _ _=>ak Tl Tm)
 change |s-m*(1-Yq b H e U)|<=_;rw[Ld,Ys];constructor<;>linarith[Fe q,bH (B n),@Tm _ b H U,@Yt _ b H U]
lemma YB(e):|RT b H f e-(1-RS b H f e)*Yx b H e|<=500*Yy b H e:=by
 rw[Td c,Yx,Yy,So,So,<-bC];refine K (Kf ..) (Q λ U u=>?_);let y:=Yu b H U;let t:=TJ h w (TT H e U) (TU H e (Tp (Z u).1));refine K (XX t Ry (RD c) fp (Yw h c w u)) (?_);rw[TR (Z u).2];linarith[L y (@fp _ (J H U)),ak (@fp _ (J H U)) (bH (B n))]
lemma YX(t:xi b H<=O n (56/100)):(∑e∈J H o,|RS b H f e-RS b H 0 e-(Rq (f e)-1/2)|)<=O n (3/5):=by
 refine K (b:=∑e∈J H o,(8*Tk b H e+1000*Yy b H e+32*B n^3)) (Q ?_) ?_
 ·intro e v
  let r:=B n;let x:=Yx b H e;let q:=YA h v;let a(f:I n->F)(w:Tg H f):|(RS b H f e-Rq (f e))*(1-x/2)+x/4|<=2*Tk b H e+250*Yy b H e+8*r^3:=by
   let u:|RT b H f e-x/2|<=8*r:=by rw[Ld];constructor<;>linarith[TX h c w v,show 0<=RT b H f e from Ry,q.1,q.2]
   let z:=bk (TL h w v) u (fI _) (bH _);rw[<-lG] at z;rw[Ld];constructor<;>linarith[Fe (K (RX c v f) (TW h w e)),Fe (YB h c w e),Fe z]
  let d:=RS b H f e-RS b H 0 e-(Rq (f e)-1/2);let m:1/2<=1-x/2:=by linarith[Tz h,q.2]
  let k:=L m (fI d);rw[<-cK (la:0<=1-x/2),<-lG] at k;let g:=a 0 (YD H);rw[YC] at g;let i:|d*(1-x/2)|<=4*Tk b H e+500*Yy b H e+16*r^3:=by rw[Ld];constructor<;>unfold d<;>linarith[Fe g,Fe (a f w)]
  change |d|<=_;linarith
 simp[aH,<-So,Su,aD];have⟨a,b'⟩:=YW h t;let q:(#(J H o):F)*B n^3<=O n (57/100):=K (C (YV H) s) (JH h);linarith[YS h (a:=57/100) (d:=3/5),@Jh n (57/100)]
omit w in
lemma YY(t:xi b H<=O n (56/100))(l:(#H:F)<=O n (x+1/10000)):(∑e∈J H o,|ny b H e+bS n b|)<=O n (105/100):=by
 refine K (b:=∑e∈J H o,(40*B n^2+12*Tk b H e+500*Yy b H e+4*YG b H e)) (Q ?_) ?_
 ·intro e d;let a:=K (RX c d 0) (TW h (YD H) e);rw[YC] at a;let i:=YB h c (YD H) e;let z:=TY h c (YD H) d;rw[YC] at z;let q:=YA h d;let m:=bk z q.2 q.1 (K (fI _) z);rw[<-cK q.1,<-lG] at m;let g:=C (TA h) (@Tn _ b H e);let s:=YH h d;let r:=YF (b:=b) d;rw[r] at a i m;rw[Ld];constructor<;>linarith[Fe a,Fe i,Fe m,Fe s,bH (B n)]
 simp[aH,<-So,Su,aD];let M:(#(y H):F)<=O n (1512/1000):=by
  have⟨G,g⟩:=c;let k:u b G=H:=(Z g).2;let p:#(y H)<=#H*b.choose 2:=db λ V v=>(Z (by rwa[k]:V∈u b G)).2.1.le
  let w:=(aB (α:=F)).mpr p;rw[ku] at w;exact K w (K (bk l (YU h) (Du _) Jh) (YT h (by linarith[h.hi])))
 let z:(∑e∈J H o,YG b H e)<=O n (104/100):=by
  refine K (b:=d b*(#(y H)*B n)) ?_ ?_
  ·let x:=(gU n b).filter λ U=>¬PV (T U) (y H);let g:(∑U∈x,cx b)<=(#(y H):F)*B n:=by
    let z:(∑_∈y H,bS n b)=∑U∈gU n b,∑i∈y H with i∈T U,cx b:=by simp only[bv];rw[fE];simp only[<-bv];exact aX rfl λ i v=>(TN h (cR H v)).symm
    refine K ?_ (K z.ge (by rw[Su,aD];exact L (TO h) (Du _)))
    refine K (Q ?_) (ao (aJ ..) (λ _ _ _=>St λ _ _=>dl));intro V v;have⟨i,t,j⟩:=S5 (Z v).2;exact gD (f:=λ _=>cx b) (λ _ _=>dl) (DZ ⟨j,t⟩)
   refine K ?_ (K (YK (H:=H) (J H o) x (λ _=>cx b) (λ U M=>(Fc (Z M).1).2) (λ _=>dl)) (L g (Du _)));refine Q λ e v=>ao ?_ (λ _ _ _=>dl);unfold TM x J at*;exact ga
  let m:(#(y H):F)*B n<=O n (1032/1000):=K (C M (Ty h).le) (YT h);exact K (bk (YU h) m (ak (Du _) (Ty h).le)
   Jh) (YT h)
 let q:(#(J H o):F)*B n^2<=O n (104/100):=K (C (YV H) (bH _)) (JH h);have⟨a,g⟩:=YW h t;linarith[YS h (a:=104/100) (d:=105/100),show O n (57/100)<=O n (104/100) from jv (QZ h).1 nm,@Jh n (104/100)]
lemma Pl(a:xi b H<=O n (56/100)){t:F}(u:t∈nJ (0:F) 1):|Pg b H f t|<=err n/10000:=by
 let g:=Pb f t;let v:Tg H g:=by intro e y;unfold g Pb;rw[lG,cK u.1];exact K (dQ (fI _) u.2) (w e y)
 let q:0<=Tf n:=Jh;refine K (Kf ..) (K ?_ (Pk h));let m:=PG (YX h c v a) (C (YV H) (bH (Tf n)));rw[<-aD,<-Su,<-aH] at m;refine K ?_ (L m q);rw[So];apply Q;intro e y;rw[lG];refine bk (w e y) ?_ (fI _) q;let b':=Pa (g e) (K (v e y) (K (TG h) (K (TB h) (TA h))));let k:=kI (fI _) (v e y) 2;rw[sq_abs] at k;let m:=K b' k;exact K (abs_sub_le _ (Rq (g e)-1/2) _) (PG Pr m)
omit w
lemma Pm(t:xi b H<=O n (56/100))(l:(#H:F)<=O n (x+1/10000)):bitTilt b H:=by
 refine⟨YY h c t l,λ f w=>?_⟩;let v:Tg H f:=λ e a=>K (w e a) (Pj h);have⟨u,y,r⟩:=exists_hasDerivAt_eq_slope (Pf b H f) (Pg b H f) Kp (λ a _=>(Ph c f a).continuousAt.continuousWithinAt) (λ a _=>Ph c f a);let z:=Pl h c v t (Set.Ioo_subset_Icc_self y);rw[r,N6,div_one,Pf,Pf,Pc,Pc] at z;let e:Ro b H (Pb f 0)=(#(dE b H):F):=by simp[Ro,Rn,Pb]
 let m:Pd b H f 1=∑e∈J H o,(f e*(1+ny b H e)/2+(f e)^2/8):=by refine aX rfl λ e a=>?_;rw[YF a];ring
 rw[e,m,show Pd b H f 0=0 by simp[Pd],N6] at z
 let g:av (dE b H) (λ G=>Lr (∑e∈J H o,if jU G e then f e else 0))=Ro b H (Pb f 1)/#(dE b H):=by
  unfold av Ro;apply bZ (λ q:F=>q/#(dE b H));refine aX rfl λ G _=>bZ Lr (aX rfl λ e a=>?_);let y:e∈T o:=(Fa a).1;simp[Jr,Lz,y,Pb]
 rw[g,ko (Rr c _).ne' (P7 (P9 c)).ne',sub_right_comm];exact z
omit h c
lemma Pn:DenseRegular:=by
 filter_upwards with n;intro b x h _ k _;refine K (DM ?_) (K (DN ..) (K (PG (Rm h)
  (QY h k (x-1))) nm))
 rintro G ⟨l,i⟩;by_cases e:LocalB b (x-1) (u b G)
 ·right
  exact λ a=>i ⟨e,a,Pm h ⟨G,DZ ⟨hR _,rfl⟩⟩ e.2 (by rw[show x+1/10000=1+(x-1)+1/10000 by ring];exact l.1)⟩
 exact Or.inl e
end
end DX
lemma DenseRegular_holds:DenseRegular:=DX.Pn
end OMA.S_erdos_1156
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
lemma hot_set (h : RangeOK n b x) (k : ℕ) :
    Hot b x k = fun H => ((trialSets n).exists.choose b x k H).Nonempty := by
  funext H
  apply propext
  constructor
  · rintro ⟨T,r⟩
    exact ⟨recordData T, (trial_mem T).mpr ⟨h,r⟩⟩
  rintro ⟨⟨C,s,f,m,N,q,t,z⟩,ht⟩
  let T : Trial n := ⟨C,s,f,m,N,q,t,z⟩
  exact ⟨T, ((trial_mem T).mp ht).2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma location_iff : H1 ↔ Split ∧ Locate := by
  constructor
  · intro h
    constructor
    · filter_upwards [h] with n hn
      obtain ⟨b,x,a,c,d,e,u,v,w⟩ := hn.1
      exact ⟨b,x,a,c,d,e,u,v,w⟩
    filter_upwards [h] with n hn
    intro b x a y
    rcases hn.2 b x ⟨a.mean,a.lo,a.hi,a.gap,a.big,a.bL,a.small⟩ y with small | ⟨k,large⟩
    · exact Or.inl small
    right
    refine ⟨k,?_⟩
    rw [hot_set a k]
    exact large
  rintro ⟨split,estimate⟩
  filter_upwards [split, estimate] with n hex loc
  constructor
  · obtain ⟨b,x,a⟩ := hex
    exact ⟨b,x,a.mean,a.lo,a.hi,a.gap,a.big,a.bL,a.small⟩
  rintro b x ⟨a,c,d,e,u,v,w⟩ y
  have h : RangeOK n b x := ⟨a,c,d,e,u,v,w⟩
  rcases loc b x h y with small | ⟨k,large⟩
  · exact Or.inl small
  right
  refine ⟨k,?_⟩
  rw [hot_set h k] at large
  exact large

lemma location_step : H1 := by
  have reg := denseReg DenseRegular_holds
  exact location_iff.mpr ⟨splitRange, locate (clipped (lowOf reg Scarce_holds))
    (jump reg Narrow_holds) (supply profiles_large (regularity reg))⟩

end OMA.S_erdos_1156

theorem OMA.solution : OMA.R_erdos_1156_R4.H1 := OMA.S_erdos_1156.location_step
