-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_362458
open _root_ renaming Real → V, Nat → J, Complex → I, Finset → Fs, Continuous → Ct, HasDerivAt → HD, MeasurableSet → MS, mul_le_mul_of_nonneg_left → mL, mul_le_mul_of_nonneg_right → mR, div_le_div_of_nonneg_left → dL, div_le_div_of_nonneg_right → dR, pow_le_pow_left₀ → pL, pow_le_pow_right₀ → pR, le_div_iff₀ → lDv, div_le_iff₀ → dLv, div_le_div₀ → d0v, div_mul_cancel₀ → dMc, mul_div_cancel₀ → mDc, inv_anti₀ → iAn, one_le_div → oLd, div_le_one → dL1, div_lt_one → dLt, inv_ne_zero → iNz, abs_of_nonneg → aN, abs_of_pos → aPs, abs_le → aLb, abs_mul → aMl, abs_neg → aNg, one_div_le_one_div_of_le → oD, lt_of_lt_of_le → ltL, le_max_left → mxL, le_max_right → mxR, add_le_add → aLa, mul_le_mul → mLm, mul_comm → mCm, mul_nonneg → mNn, sq_nonneg → sq0, norm_nonneg → nNn, norm_mul → nMl, norm_inv → nIv, norm_sum_le → nSm, one_div → oDv, mul_pow → mPw, inv_pow → iPw, div_pow → dPw, pow_pos → pPs, le_trans → lTr, le_antisymm → lAs, continuous_const → kC, continuous_finsetSum → kS, sub_nonneg → sNn, sub_pos → sPs2, ge_iff_le → gLe, norm_sub_le → nSb, norm_add_le → nAd, norm_pow → nPw, sq_pos_of_pos → sqP, mul_assoc → mAs, add_assoc → aAs, div_eq_mul_inv → dMi, inv_le_one_of_one_le₀ → iL1, mul_pos → mPs, div_pos → dPs, pow_succ → pSc, le_of_lt → lLt, lt_min → ltM, min_le_left → mnL, min_le_right → mnR
open Real renaming log → l, exp → Ex, sqrt → Sq, pi → Pi, log_le_log → lL, log_pos → lP, log_nonneg → lN, log_pow → lPw, log_mul → lMl, log_div → lDv2, log_inv → lIv, log_rpow → lRp, log_one → l1, log_exp → lEx, log_le_sub_one_of_pos → lSb1, exp_le_exp → eLe, exp_pos → eP, exp_neg → eNg, exp_add → eAd, exp_log → eLg, sq_sqrt → sSq, sqrt_le_sqrt → sqL, sqrt_mul → sqM, sqrt_pos → sqP0, sqrt_nonneg → sqN, norm_eq_abs → rNa, pi_pos → pP, rpow_natCast → rN, rpow_mul → rM, rpow_add → rA, rpow_sub → rSb, mul_rpow → mRp, div_rpow → dRp, rpow_le_rpow_of_exponent_le → rE, rpow_le_rpow_of_nonpos → rP, rpow_le_rpow → rL, rpow_pos_of_pos → rp0, rpow_nonneg → rNn, rpow_one → rp1, rpow_zero → rZ, rpow_def_of_pos → rDf
open Complex renaming exp → Ce, I → Ci, norm_natCast → cN, norm_real → cR, continuous_exp → cCe, continuous_ofReal → cCo, ofReal_zero → cZr, norm_exp_ofReal_mul_I → nE, conj_ofReal → cjR, conj_I → cjI, norm_I → nCi
open Finset renaming range → Rg, Icc → Ic, Ioc → Io, Ico → I0, mem_filter → mf, mem_Icc → mi, mem_Ioc → mo, mem_Ico → mI0, mem_range → mr, mem_insert → mIn, sum_insert → sIn, sum_const → sCn, sum_le_sum_of_subset_of_nonneg → ssn, sum_le_sum → sls, sum_nonneg → snn, sum_congr → sc, mul_sum → ms, sum_mul → sm, filter_subset → fs, card_le_card → cl, card_union_le → cUn, card_biUnion_le → cBu, card_empty → cEm, card_range → cRg, mem_sdiff → mSd, mem_union → mUn, mem_biUnion → mBu, disjoint_left → dLf, sum_comm → sC, sum_eq_zero → sZ, sum_filter → sF, sum_add_distrib → sA, sum_sub_distrib → sS, sum_union → sUn, sum_subset → sSb, prod_pos → pPr, sum_div → sDv, mem_powersetCard → mPc, mem_powerset → mPs2
open Nat renaming Prime → Pr, totient → Nt, floor_le → flL, le_floor_iff → lfI, le_floor → lfl, floor_mono → fMn, ceil_lt_add_one → cl1, le_ceil → lCl, sub_one_lt_floor → sf1, lt_floor_add_one → sf2, card_Ioc → nIo, card_Icc → nIc, cast_mul → cMl, cast_add → cAd, cast_sub → cSb, cast_ofNat → cOf, cast_one → c1n, cast_zero → c0, cast_nonneg → cNn, mem_primeFactors → nPf, le_of_dvd → lD, succ_pos → sPs, prime_two → pr2, add_sub_cancel → aSc, pow_le_pow_right → nPr, cast_pow → cPw
open Set renaming Icc → SI, Ioc → SO, mem_Icc → sMi, mem_Ioc → sMo, mem_sdiff → sMs, mem_inter_iff → sMn, mem_union → sMu, sdiff_subset → sSs, inter_subset_left → sIl, Icc_subset_Icc → sIs
open MeasureTheory renaming Integrable → Ig, IntegrableOn → IO0, setIntegral_mono_on → iS, integral_const_mul → iM, integral_finsetSum → iFs, setIntegral_mono_set → iMs, integral_add → iAd
open intervalIntegral renaming integral_of_le → iO, integral_add_adjacent_intervals → iA, integral_const_mul → iIm, integral_mono_on → iMo
open Filter.Eventually renaming of_forall → eF
open Filter renaming atTop → aT, eventually_atTop → eAt
namespace MO362458
section S1
open Filter BigOperators
def q4 (y k:J):Prop :=1<=k/\∀ p:J,p.Prime->p∣k->p<=y
instance (y k:J):Decidable (q4 y k) :=decidable_of_iff (1<=k/\∀ p∈k.primeFactors,p<=y) <| by
  simp only[q4,nPf,and_imp]
  constructor
  . rintro⟨hk,h⟩
    exact⟨hk,fun p hp hd=>h p hp hd (by omega)⟩
  . rintro⟨hk,h⟩
    exact⟨hk,fun p hp hd _=>h p hp hd⟩
lemma qk {y k:J} (hk0:0<k) (hky:k<=y):q4 y k :=⟨hk0,fun _ _ hd=>(lD hk0 hd).trans hky⟩
lemma vk {y a b:J} (m:q4 y a) (e:q4 y b) : q4 y (a*b):=by
 refine⟨Nat.mul_pos m.1 e.1,fun p hp hd=>?_⟩
 rcases hp.dvd_mul.mp hd with h | h
 . exact m.2 p hp h
 . exact e.2 p hp h
noncomputable abbrev ep (t:V) (n:J):I :=Ce (-Ci*(t:I)*(l (n:V):I))
noncomputable def dirS (S:Fs J) (t:V):I :=∑ n∈S,((n:I)⁻¹)*ep t n
def ua (y B:J):J :=∏ p∈(Rg (y+1)).filter Pr,p^(Nat.log p B)
lemma vd (y B:J):0<ua y B:=by unfold ua;exact pPr fun p hp=>pPs (mf.mp hp).2.pos _
lemma zi {y B:J} (r:2<=y):B<=2*ua y B:=by
 have h:2∈(Rg (y+1)).filter Pr:=by simp only[mf,mr];exact⟨by omega,pr2⟩
 have e:2^Nat.log 2 B∣ua y B :=Finset.dvd_prod_of_mem _ h;have o:2^Nat.log 2 B<=ua y B:=lD (vd y B) e;have m:B<2^(Nat.log 2 B+1):=Nat.lt_pow_succ_log_self (by norm_num) B;rw[pow_succ'] at m;omega
lemma z7 (y B:J) (m:1<=B):ua y B<=B^y:=by
 unfold ua
 calc
  ∏ p∈(Rg (y+1)).filter Pr,p^Nat.log p B
    <= ∏ _p∈(Rg (y+1)).filter Pr,B:=by refine Finset.prod_le_prod' fun p _=>Nat.pow_log_le_self p (by omega)
  _=B^((Rg (y+1)).filter Pr).card:=by simp
  _<=B^y:=by
     refine nPr m ?_
     have h:(Rg (y+1)).filter Pr⊆Ic 1 y:=by intro p e;simp only[mf,mr,mi] at e ⊢;exact⟨e.2.one_le,by omega⟩
     calc
      ((Rg (y+1)).filter Pr).card
        <= (Ic 1 y).card:=cl h
      _=y:=by simp
lemma qz {y B k:J} (r:q4 y k) (h3:k<=B) : k∣ua y B:=by
 rw[<-Nat.factorization_le_iff_dvd (by have:=r.1;omega) (vd y B).ne'];intro p
 by_cases hp:p.Prime/\p∣k
 . rcases hp with ⟨hp_prime,hp_dvd⟩
   have h5:p<=y:=r.2 p hp_prime hp_dvd
   have o:p∈(Rg (y+1)).filter Pr:=by simp only[mf,mr];exact⟨by omega,hp_prime⟩
   have m:p^k.factorization p<=B :=(lD r.1 (Nat.ordProj_dvd k p)).trans h3;have h0:k.factorization p<=Nat.log p B :=Nat.le_log_of_pow_le hp_prime.one_lt m;have e:p^Nat.log p B∣ua y B :=Finset.dvd_prod_of_mem _ o;have h2:Nat.log p B<=(ua y B).factorization p:=(by rw[<-hp_prime.pow_dvd_iff_le_factorization (vd y B).ne'];exact e);exact h0.trans h2
 . have h4:k.factorization p=0:=by
    by_cases h1:p.Prime
    . exact Nat.factorization_eq_zero_of_not_dvd (fun h=>hp ⟨h1,h⟩)
    . exact Nat.factorization_eq_zero_of_not_prime k h1
   omega
def u0 {r:J} (hr:0<r) (hash:OMA.S_mo_362458.HashTable r) (t:J):J :=((Ic 1 t).filter (fun u=>hash ⟨u % r,Nat.mod_lt _ hr⟩ false=true)).card
lemma wd {r:J} (e:0<r) (h:OMA.S_mo_362458.HashTable r) : u0 e h 0=0:=by simp[u0]
lemma we {r:J} (o:0<r) (e:OMA.S_mo_362458.HashTable r) (t:J) : u0 o e (t+1) = u0 o e t+if e ⟨(t+1) % r,Nat.mod_lt _ o⟩ false=true then 1 else 0:=by
 unfold u0;have h0:Ic 1 (t+1)=insert (t+1) (Ic 1 t):=(by ext x;simp only[mi,mIn];omega);have m:t+1∉Ic 1 t:=(by simp only[mi];omega);rw[h0,Finset.filter_insert]
 split_ifs with h
 . rw[Finset.card_insert_of_notMem];exact fun hm=>m (mf.mp hm).1
 . simp
lemma uo {n r:J} (e:0<r) (h:OMA.S_mo_362458.HashTable r) (t:J) : OMA.S_mo_362458.numRead (fun _:Fin n=>false) e h t = min n (u0 e h t):=by
 induction t with
 | zero=>simp[OMA.S_mo_362458.numRead,wd]
 | succ t ih =>
  simp only[OMA.S_mo_362458.numRead,ih,we]
  split_ifs with h1 h2 h3
  all_goals omega
lemma z5 {r:J} (hr:0<r) (h3:OMA.S_mo_362458.HashTable r) (m:J) : ((Ic (m*r+1) ((m+1)*r)).filter (fun u=>h3 ⟨u % r,Nat.mod_lt _ hr⟩ false=true)).card = (Finset.univ.filter (fun p:Fin r=>h3 p false=true)).card:=by
 refine Finset.card_bij (fun u _=>(⟨u % r,Nat.mod_lt _ hr⟩:Fin r)) ?_ ?_ ?_
 . intro u hu;simp only[mf,Finset.mem_univ,true_and] at hu ⊢;exact hu.2
 . intro u1 h8 u2 h7 c2;have h1:=mi.mp (mf.mp h8).1;have h2:=mi.mp (mf.mp h7).1;have h:u1 % r=u2 % r:=congrArg Fin.val c2;have h6:(m+1)*r=m*r+r:=(by ring);rw[h6] at h1 h2;set o:=u1-m*r;set e:=u2-m*r;have h5:1<=o/\o<=r/\u1=m*r+o:=(by omega);have h4:1<=e/\e<=r/\u2=m*r+e:=(by omega);have c1:u1 % r=o % r:=(by rw[h5.2.2,Nat.mul_add_mod_self_right]);have h9:u2 % r=e % r:=(by rw[h4.2.2,Nat.mul_add_mod_self_right]);have h0:o % r=e % r:=c1.symm.trans (h.trans h9)
   rcases lt_or_eq_of_le h5.2.1 with h1lt | h1eq <;>
    rcases lt_or_eq_of_le h4.2.1 with h2lt | h2eq
   . rw[Nat.mod_eq_of_lt h1lt,Nat.mod_eq_of_lt h2lt] at h0;omega
   . rw[Nat.mod_eq_of_lt h1lt,h2eq,Nat.mod_self] at h0;omega
   . rw[h1eq,Nat.mod_self,Nat.mod_eq_of_lt h2lt] at h0;omega
   . omega
 . intro p hp;simp only[mf,Finset.mem_univ,true_and] at hp
   by_cases hp0:p.val=0
   . refine⟨(m+1)*r,?_,?_⟩
     . simp only[mf,mi];refine⟨⟨by nlinarith,le_rfl⟩,?_⟩
       convert hp using 2
       ext
       simp[hp0,Nat.mul_mod_left]
     . ext
       simp[hp0,Nat.mul_mod_left]
   . refine⟨m*r+p.val,?_,?_⟩
     . simp only[mf,mi];have h:(m*r+p.val) % r=p.val:=(by rw[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt p.isLt]);refine⟨⟨by omega,by nlinarith[p.isLt]⟩,?_⟩
       convert hp using 2
       ext
       exact h
     . ext
       simp only[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt p.isLt]
lemma wx {r:J} (hr:0<r) (h:OMA.S_mo_362458.HashTable r) (m:J) : u0 hr h (m*r) = m*(Finset.univ.filter (fun p:Fin r=>h p false=true)).card:=by
 induction m with
 | zero=>simp[wd]
 | succ m ih =>
  unfold u0 at ih ⊢
  have e:Ic 1 ((m+1)*r) =Ic 1 (m*r)∪Ic (m*r+1) ((m+1)*r):=by
   ext x;simp only[mi,mUn]
   have:(m+1)*r=m*r+r:=by ring
   omega
  have o:Disjoint (Ic 1 (m*r)) (Ic (m*r+1) ((m+1)*r)):=by rw[dLf];intro x h1 h0;simp only[mi] at h1 h0;omega
  rw[e,Finset.filter_union,Finset.card_union_of_disjoint (o.mono
   (fs _ _) (fs _ _)),ih,z5 hr h m]
  ring
lemma v5 {n r:J} (hn:0<n) (o:0<r) (h:OMA.S_mo_362458.HashTable r) (h0:h ⟨0,o⟩ false=true) (h7:(Finset.univ.filter (fun p:Fin r=>h p false=true)).card∣n) : OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) o h:=by
 set k:=(Finset.univ.filter (fun p:Fin r=>h p false=true)).card;have h8:0<k:=Finset.card_pos.mpr ⟨⟨0,o⟩,by simp[h0]⟩
 rcases h7 with ⟨m,hm⟩
 have h4:0 < m:=by
  by_contra hm0
  have:m=0:=by omega
  rw[this,mul_zero] at hm;omega
 have e:0 < m*r:=Nat.mul_pos h4 o;refine⟨m*r-1,?_,?_,?_⟩
 . have h1:m*r-1+1=m*r:=Nat.sub_add_cancel e;have h3:u0 o h (m*r)=n:=(by rw[wx o h m,mCm,<-hm]);have h2:=we o h (m*r-1);rw[h1,h3] at h2;have h6:(m*r) % r=0:=Nat.mul_mod_left m r
   have h5:h ⟨(m*r) % r,Nat.mod_lt _ o⟩ false=true:=by
    convert h0 using 2
    ext
    exact h6
   rw[if_pos h5] at h2;rw[uo];omega
 . have h1:m*r-1+1=m*r:=Nat.sub_add_cancel e;rw[h1,uo,wx o h m,mCm,<-hm];exact min_self n
 . rw[Nat.sub_add_cancel e];exact dvd_mul_left r m
lemma wk {r:J} (h:OMA.S_mo_362458.HashTable r->Prop) : OMA.S_mo_362458.eventProbability h<=1:=by
 classical
 unfold OMA.S_mo_362458.eventProbability;have e:(0:V)<(Fintype.card (OMA.S_mo_362458.HashTable r):V):=(by positivity);rw[dL1 e];exact_mod_cast Finset.card_le_univ _
lemma u7 {n r:J} (hn:0<n) (o:0<r) : (∑ k∈(Ic 1 r).filter (·∣n), ((r-1).choose (k-1):V)/(2:V)^r) <= OMA.S_mo_362458.eventProbability (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) o):=by
 classical
 unfold OMA.S_mo_362458.eventProbability
 have a1:Fintype.card (OMA.S_mo_362458.HashTable r)=2^r*2^r:=by
  simp only[OMA.S_mo_362458.HashTable,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw[show (2^2:J)=2*2 by rfl,mPw]
 rw[a1,cMl,cPw,cOf];rw[<-sDv];have h0:(0:V)<(2:V)^r:=(by positivity);rw[div_le_div_iff₀ h0 (mPs h0 h0)]
 have d0:(∑ k∈(Ic 1 r).filter (·∣n),(r-1).choose (k-1))*2^r <=(Finset.univ.filter (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) o)).card:=by
  let h3:Fs (OMA.S_mo_362458.HashTable r) :=Finset.univ.filter fun m =>
    m ⟨0,o⟩ false=true /\
    (Finset.univ.filter (fun p:Fin r=>m p false=true)).card∣n
  have c9:h3⊆Finset.univ.filter
    (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) o):=by
   intro m e;simp only[h3,mf,Finset.mem_univ,true_and] at e ⊢;exact v5 hn o m e.1 e.2
  refine lTr ?_ (cl c9)
  have c6:h3.card =∑ k∈(Ic 1 r).filter (·∣n),(h3.filter fun m =>
      (Finset.univ.filter (fun p:Fin r=>m p false=true)).card=k).card:=by
   rw[<-Finset.card_biUnion]
   . congr 1;ext m;simp only[mBu,mf,mi];constructor
     . intro e;have c5:=(mf.mp e).2;set k:=(Finset.univ.filter (fun p:Fin r=>m p false=true)).card;refine⟨k,⟨⟨?_,?_⟩,c5.2⟩,e,rfl⟩
       . exact Finset.card_pos.mpr ⟨⟨0,o⟩,by simp[c5.1]⟩
       . exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
     . rintro⟨k,_,e,_⟩;exact e
   . intro k1 _ k2 _ h4;change Disjoint _ _;rw[dLf];intro m h1 h2;exact h4 ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  rw[c6,sm];refine sls fun k hk=>?_;simp only[mf,mi] at hk;let S0:Fs (Fin r):=Finset.univ.erase ⟨0,o⟩;have a2:S0.card=r-1:=(by simp[S0]);let h8:=S0.powersetCard (k-1) ×ˢ (Finset.univ:Fs (Fin r->Bool));have h7:h8.card=(r-1).choose (k-1)*2^r:=(by simp[h8,a2]);rw[<-h7]
  refine Finset.card_le_card_of_injOn
   (fun pair p b=>match b with
    | false=>decide (p=⟨0,o⟩\/p∈pair.1)
    | true=>pair.2 p) ?_ ?_
  . rintro⟨A,g⟩ c4;simp only[h8,Finset.mem_coe,Finset.mem_product,mPc,Finset.mem_univ,and_true] at c4;have c7:(⟨0,o⟩:Fin r)∉A:=fun h=>(Finset.mem_erase.mp (c4.1 h)).1 rfl
    have h9:(Finset.univ.filter (fun p:Fin r =>
      decide (p=⟨0,o⟩\/p∈A)=true))=insert ⟨0,o⟩ A:=by
     ext p;simp
    have h6:(insert (⟨0,o⟩:Fin r) A).card=k:=(by rw[Finset.card_insert_of_notMem c7,c4.2];omega);simp only[h3,Finset.mem_coe,mf,Finset.mem_univ,true_and];refine⟨⟨by simp,?_⟩,?_⟩
    . rw[h9,h6];exact hk.2
    . rw[h9,h6]
  . rintro⟨A1,g1⟩ h1 ⟨A2,g2⟩ h2 c3;simp only[h8,Finset.mem_coe,Finset.mem_product,mPc,Finset.mem_univ,and_true] at h1 h2;have c2:(⟨0,o⟩:Fin r)∉A1:=fun h=>(Finset.mem_erase.mp (h1.1 h)).1 rfl;have c1:(⟨0,o⟩:Fin r)∉A2:=fun h=>(Finset.mem_erase.mp (h2.1 h)).1 rfl;ext p
    . constructor
      . intro hp;have h4:p≠⟨0,o⟩:=fun h=>c2 (h ▸ hp);have h5:=congrFun (congrFun c3 p) false;simp[h4,hp] at h5;exact h5
      . intro hp;have h4:p≠⟨0,o⟩:=fun h=>c1 (h ▸ hp);have h5:=congrFun (congrFun c3 p) false;simp[h4,hp] at h5;exact h5
    . exact congrFun (congrFun c3 p) true
 have c8:((∑ k∈(Ic 1 r).filter (·∣n),(r-1).choose (k-1):J):V) *(2:V)^r <=((Finset.univ.filter (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) o)).card:V):=(by exact_mod_cast d0);push_cast at c8;nlinarith
lemma wc (m:J) (hm:1<=m) : (16:V)^m<=((2*m).choose m:V)^2*(4*(m:V)):=by
 induction m,hm using Nat.le_induction with
 | base=>norm_num
 | succ m hm ih =>
  have h0:((2*(m+1)).choose (m+1):V)*(m+1:V) =((2*m).choose m:V)*(2*(2*m+1:V)):=by
   have h1:(2*(m+1)).choose (m+1)*(m+1)=(2*m).choose m*(2*(2*m+1)):=by
    have o:(2*m+2).choose (m+1)*(m+1)=(2*m+1).choose m*(2*m+2):=by have:=Nat.add_one_mul_choose_eq (2*m+1) m;linarith
    have e:(2*m+1).choose m*(m+1)=(2*m).choose m*(2*m+1):=by have:=Nat.choose_mul_succ_eq (2*m) m;have r:2*m+1-m=m+1:=(by omega);rw[r] at this;linarith
    have h4:2*(m+1)=2*m+2:=(by ring);rw[h4]
    have h3:(2*m+2).choose (m+1)*(m+1)*(m+1) =(2*m).choose m*(2*(2*m+1))*(m+1):=by
     calc
      (2*m+2).choose (m+1)*(m+1)*(m+1)
        = (2*m+1).choose m*(2*m+2)*(m+1):=by rw[o]
      _=((2*m+1).choose m*(m+1))*(2*m+2):=by ring
      _=((2*m).choose m*(2*m+1))*(2*m+2):=by rw[e]
      _=(2*m).choose m*(2*(2*m+1))*(m+1):=by ring
    exact Nat.eq_of_mul_eq_mul_right (sPs m) h3
   exact_mod_cast h1
  have h:(0:V)<(m+1:V):=(by positivity);have h6:(0:V)<(m:V):=(by positivity)
  have h5:((2*(m+1)).choose (m+1):V)^2*(m+1:V)^2 =((2*m).choose m:V)^2*(4*(2*m+1:V)^2):=by
   calc
    ((2*(m+1)).choose (m+1):V)^2*(m+1:V)^2
      = (((2*(m+1)).choose (m+1):V)*(m+1:V))^2:=by ring
    _=(((2*m).choose m:V)*(2*(2*m+1:V)))^2:=by rw[h0]
    _=((2*m).choose m:V)^2*(4*(2*m+1:V)^2):=by ring
  have h7:4*(m:V)*(m+1:V)<=(2*(m:V)+1)^2:=by nlinarith
  have h1:(16:V)^(m+1)*(m+1:V) <=((2*(m+1)).choose (m+1):V)^2*(4*(m+1:V)^2):=by
   calc
    (16:V)^(m+1)*(m+1:V)
      = 16*(16:V)^m*(m+1:V):=by ring
    _<=16*(((2*m).choose m:V)^2*(4*(m:V)))*(m+1:V):=by gcongr
    _=((2*m).choose m:V)^2*(16*(4*(m:V)*(m+1:V))):=by ring
    _<=((2*m).choose m:V)^2*(16*(2*(m:V)+1)^2):=by gcongr
    _=4*(((2*m).choose m:V)^2*(4*(2*(m:V)+1)^2)):=by ring
    _=4*(((2*(m+1)).choose (m+1):V)^2*(m+1:V)^2):=by rw[<-h5]
    _=((2*(m+1)).choose (m+1):V)^2*(4*(m+1:V)^2):=by ring
  have h2:(16:V)^(m+1)*(m+1:V) <=(((2*(m+1)).choose (m+1):V)^2*(4*((m+1:J):V)))*(m+1:V):=(by push_cast;linarith);exact le_of_mul_le_mul_right h2 h
lemma z4 (m:J) (hm:1<=m) : (4:V)^m/(2*Sq (m:V))<=((2*m).choose m:V):=by
 have h2:(0:V)<(m:V):=(by positivity);have h:(0:V)<2*Sq (m:V):=(by positivity);rw[dLv h];have h1:=wc m hm;have o:((4:V)^m)^2=(16:V)^m:=(by rw[<-pow_mul,mCm,pow_mul];norm_num)
 have e:(((2*m).choose m:V)*(2*Sq (m:V)))^2 =((2*m).choose m:V)^2*(4*(m:V)):=by rw[mPw,mPw,sSq (by positivity)];ring
 have h0:(0:V)<=(4:V)^m:=(by positivity);have r:(0:V)<=((2*m).choose m:V)*(2*Sq (m:V)):=(by positivity);nlinarith[o,e,h1]
lemma vz {x:V} (r:0<=x) (o:x<=1/2) : Ex (-2*x)<=1-x:=by
 have e:0<Ex (2*x):=eP _
 rw[show -2*x=-(2*x) by ring,eNg,inv_le_iff_one_le_mul₀' e]
 have m:1+2*x+(2*x)^2/2<=Ex (2*x):=by have h:=Real.sum_le_exp_of_nonneg (by linarith:(0:V)<=2*x) 3;simp[Finset.sum_range_succ,Nat.factorial] at h;linarith
 nlinarith
lemma ze {r j:J} (hr:16<=r) (hj:j<=(r-1)/2/4) : ((r-1).choose ((r-1)/2):V)*Ex (-2*(j:V)^2/((r-1)/2:J)) <= ((r-1).choose ((r-1)/2+j):V):=by
 set m:=(r-1)/2;have h9:7<=m:=(by omega);have h3:(0:V)<(m:V):=(by positivity)
 induction j with
 | zero=>simp
 | succ j ih =>
  have h5:j<=m/4:=(by omega);have a1:=ih h5;have h:(r-1).choose (m+j+1)*(m+j+1) =(r-1).choose (m+j)*(r-1 - (m+j)):=(by exact Nat.choose_succ_right_eq (r-1) (m+j));have h8:((r-1).choose (m+j+1):V)*(m+j+1:V) =((r-1).choose (m+j):V)*((r-1 - (m+j):J):V):=(by exact_mod_cast h)
  have h7:(m-j:V)<=((r-1 - (m+j):J):V):=by have h1:m-j<=r-1 - (m+j):=(by omega);have h2:j<=m:=(by omega);have:((m-j:J):V)=(m:V)-(j:V):=cSb h2;rw[<-this];exact_mod_cast h1
  have o:(0:V)<(m+j+1:V):=(by positivity);have h0:0<=(2*(j:V)+1)/(m:V):=(by positivity)
  have h4:(2*(j:V)+1)/(m:V)<=1/2:=by
   rw[dLv h3]
   have:4*(j+1)<=m:=by omega
   have:(4*(j+1):V)<=(m:V):=by exact_mod_cast this
   linarith
  have h6:Ex (-2*((2*(j:V)+1)/(m:V))) <=((m:V)-(j:V))/((m:V)+(j:V)+1):=by
   calc
    Ex (-2*((2*(j:V)+1)/(m:V)))
      <= 1-(2*(j:V)+1)/(m:V):=vz h0 h4
    _<=1-(2*(j:V)+1)/((m:V)+(j:V)+1):=by
       have:(2*(j:V)+1)/((m:V)+(j:V)+1) <=(2*(j:V)+1)/(m:V):=by gcongr;linarith
       linarith
    _=((m:V)-(j:V))/((m:V)+(j:V)+1):=by field_simp;ring
  have e:Ex (-2*((j+1:J):V)^2/(m:V)) =Ex (-2*(j:V)^2/(m:V)) *Ex (-2*((2*(j:V)+1)/(m:V))):=(by rw[<-eAd];congr 1;push_cast;ring);rw[e,<-mAs]
  calc
   ((r-1).choose m:V)*Ex (-2*(j:V)^2/(m:V)) *Ex (-2*((2*(j:V)+1)/(m:V)))
     <= ((r-1).choose (m+j):V) *(((m:V)-(j:V))/((m:V)+(j:V)+1)):=by gcongr
   _<=((r-1).choose (m+j):V) *(((r-1 - (m+j):J):V)/((m:V)+(j:V)+1)):=by gcongr
   _=((r-1).choose (m+j+1):V):=by rw[<-mul_div_assoc,div_eq_iff o.ne'];linarith
lemma uh {r k:J} {Δ:V} (hr:32<=r) (hΔ0:0<=Δ) (hΔ:Δ<=(r:V)/32) (hk:|(k:V)-(r:V)/2|<=Δ) : 1<=k/\k<=r /\ (1/(8*Sq (r:V)))*Ex (-6*(Δ+1)^2/(r:V)) <= ((r-1).choose (k-1):V)/(2:V)^r:=by
 set m:=(r-1)/2;have c8:15<=m:=(by omega);have c6:=abs_le.mp hk;have c1:(r:V)/2 - Δ<=(k:V)/\(k:V)<=(r:V)/2+Δ :=⟨by linarith,by linarith⟩;have d0:(32:V)<=(r:V):=(by exact_mod_cast hr)
 have a2:1<=k:=by
  have:(1:V)<=(k:V):=by linarith
  exact_mod_cast this
 have a1:k<=r:=by
  have:(k:V)<=(r:V):=by linarith
  exact_mod_cast this
 refine⟨a2,a1,?_⟩
 have e:∃ j:J,j<=m/4/\(j:V)<=Δ+1 /\(r-1).choose (k-1)=(r-1).choose (m+j):=by
  by_cases hkm:m<=k-1
  . refine⟨k-1 - m,?_,?_,?_⟩
    . have h8:32*k<=17*r:=by
       have:(32*k:V)<=17*(r:V):=by linarith
       exact_mod_cast this
      omega
    . rw[cSb hkm,cSb a2];have o:r<=2*m+2:=(by omega)
      have:(r:V)<=2*(m:V)+2:=by exact_mod_cast o
      push_cast;linarith
    . congr 1;omega
  . set k':=r-1 - (k-1);have c3:m<=k':=(by omega);refine⟨k'-m,?_,?_,?_⟩
    . have h8:15*r<=32*k:=by
       have:15*(r:V)<=32*(k:V):=by linarith
       exact_mod_cast this
      omega
    . have h0:(k':V)=(r:V)-(k:V):=by
       have:k'=r-k:=by omega
       rw[this,cSb a1]
      rw[cSb c3,h0];have o:r<=2*m+2:=(by omega)
      have:(r:V)<=2*(m:V)+2:=by exact_mod_cast o
      linarith
    . rw[<-Nat.choose_symm (by omega:k-1<=r-1)];congr 1;omega
 rcases e with ⟨j,hj_le,hj_Δ,hchoose_eq⟩
 rw[hchoose_eq];have h4:=ze (by omega:16<=r) hj_le;have h7:2*m<=r-1:=(by omega);have h:(2*m).choose m<=(r-1).choose m :=Nat.choose_le_choose m h7;have h9:=z4 m (by omega)
 have c7:(2:V)^r/(8*Sq (r:V))<=((r-1).choose m:V):=by
  have h2:(m:V)<=(r:V):=by
   have:m<=r:=by omega
   exact_mod_cast this
  have c4:Sq (m:V)<=Sq (r:V):=sqL h2
  have d1:(2:V)^r<=4*(4:V)^m:=by
   have c2:r<=2*m+2:=by omega
   calc
    (2:V)^r<=(2:V)^(2*m+2) :=pR (by norm_num) c2
    _=4*((2:V)^2)^m:=by rw[pow_add,pow_mul];ring
    _=4*(4:V)^m:=by norm_num
  have h1:(2:V)^r/(8*Sq (r:V)) <=(4:V)^m/(2*Sq (m:V)):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   calc
    (2:V)^r*(2*Sq (m:V))
      <= (4*(4:V)^m)*(2*Sq (r:V)):=by gcongr
    _=(4:V)^m*(8*Sq (r:V)):=by ring
  exact h1.trans (h9.trans (by exact_mod_cast h))
 have c5:Ex (-6*(Δ+1)^2/(r:V)) <=Ex (-2*(j:V)^2/(m:V)):=by
  apply eLe.mpr;have h6:(0:V)<(m:V):=(by positivity);have h5:(0:V)<(r:V):=(by positivity)
  have d2:(r:V)<=3*(m:V):=by
   have:r<=3*m:=by omega
   exact_mod_cast this
  have c9:(j:V)^2<=(Δ+1)^2:=(by nlinarith);rw[div_le_div_iff₀ h5 h6];nlinarith
 have h3:(0:V)<(2:V)^r:=(by positivity);rw[lDv h3]
 calc
  (1/(8*Sq (r:V)))*Ex (-6*(Δ+1)^2/(r:V))*(2:V)^r
    = ((2:V)^r/(8*Sq (r:V)))*Ex (-6*(Δ+1)^2/(r:V)):=by ring
  _<=((r-1).choose m:V)*Ex (-2*(j:V)^2/(m:V)):=by gcongr
  _<=((r-1).choose (m+j):V):=h4
lemma yn : ∃ x0:V,100<=x0/\∀ x:V,x0<=x->(l 2/2)*x<=Chebyshev.theta x:=by
 have e:(fun x:V=>Sq x*l x) =o[atTop] (fun x:V=>x):=by
  have m:(fun x:V=>l x) =o[atTop] (fun x:V=>x^(1/2:V)) :=isLittleO_log_rpow_atTop (by norm_num);rw[Asymptotics.isLittleO_iff] at m ⊢;intro c hc
  filter_upwards [m hc,eventually_ge_atTop (1:V)] with x hx hx1
  rw[rNa,rNa,aN (lN hx1),aN (rNn (by linarith) _)] at hx;rw[rNa,rNa,aN (mNn (sqN x) (lN hx1)),aN (by linarith)]
  calc
   Sq x*l x
     <= Sq x*(c*x^(1/2:V)):=by gcongr
   _=c*(Sq x*Sq x):=by rw[<-Real.sqrt_eq_rpow];ring
   _=c*x:=by rw[Real.mul_self_sqrt (by linarith)]
 have h:0<l 2:=lP (by norm_num);have h5:=(Asymptotics.isLittleO_iff.mp e) (c:=l 2/8) (by positivity)
 have h3:∀ᶠ x:V in atTop,l (x+2)<=(l 2/8)*x:=by
  have h4:(fun x:V=>l (x+2)) =o[atTop] (fun x:V=>x):=by
   have m:(fun x:V=>l (x+2)) =o[atTop] (fun x:V=>(x+2)^(1:V)) :=(isLittleO_log_rpow_atTop (by norm_num:(0:V)<1)).comp_tendsto
     (tendsto_id.atTop_add tendsto_const_nhds)
   have h2:(fun x:V=>(x+2)^(1:V)) =O[atTop] (fun x:V=>x):=by
    rw[Asymptotics.isBigO_iff];refine⟨2,?_⟩
    filter_upwards [eventually_ge_atTop (2:V)] with x hx
    rw[rp1,rNa,rNa,aN (by linarith),aN (by linarith)];linarith
   exact m.trans_isBigO h2
  filter_upwards [(Asymptotics.isLittleO_iff.mp h4) (c:=l 2/8) (by positivity),eventually_ge_atTop (1:V)] with x hx hx1
  rw[rNa,rNa,aN (lN (by linarith)),aN (by linarith)] at hx;exact hx
 have r:∀ᶠ x:V in atTop,100<=x/\2*Sq x*l x<=(l 2/4)*x /\l (x+2)<=(l 2/8)*x:=by
  filter_upwards [eventually_ge_atTop (100:V),h5,h3] with x hx1 hx2 hx3
  rw[rNa,rNa,aN (mNn (sqN x) (lN (by linarith))),aN (by linarith)] at hx2;exact⟨hx1,by linarith,hx3⟩
 rw[eAt] at r
 rcases r with ⟨x0,hx0⟩
 refine⟨max x0 100,mxR _ _,fun x hx=>?_⟩;have h0:x0<=x:=(mxL _ _).trans hx;obtain⟨h6,h8,h9⟩:=hx0 x h0;have h7:=Chebyshev.theta_ge' (x:=x) (by linarith);nlinarith[h]
lemma zg {x0 u:V} (h8:100<=x0) (h4:∀ x:V,x0<=x->(l 2/2)*x<=Chebyshev.theta x) (hu:x0<=u) : u<=∑ p∈(Io ⌊u⌋₊ ⌊8*u⌋₊).filter Pr,l p:=by
 have h3:0<=u:=(by linarith);have h7:=h4 (8*u) (by linarith);have h0:=Chebyshev.theta_le_log4_mul_x h3
 have e:l 4=2*l 2:=by
  rw[show (4:V)=2^2 by norm_num,lPw]
  ring
 have o:(1:V)/2<l 2:=by
  have:Ex (1/2:V)<2:=by have r:Ex 1<4:=(by linarith[Real.exp_one_lt_d9]);have h9:Ex (1/2:V)*Ex (1/2:V)=Ex 1:=(by rw[<-eAd];norm_num);nlinarith[eP (1/2:V)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
 have h5:u<=Chebyshev.theta (8*u)-Chebyshev.theta u:=by rw[e] at h0;nlinarith
 have h6:Chebyshev.theta (8*u)-Chebyshev.theta u =∑ p∈(Io ⌊u⌋₊ ⌊8*u⌋₊).filter Pr,l p:=by
  unfold Chebyshev.theta;have a1:⌊u⌋₊<=⌊8*u⌋₊:=fMn (by linarith);have h:Io 0 ⌊8*u⌋₊=Io 0 ⌊u⌋₊∪Io ⌊u⌋₊ ⌊8*u⌋₊:=(by ext n;simp only[mo,mUn];omega);have m:Disjoint (Io 0 ⌊u⌋₊) (Io ⌊u⌋₊ ⌊8*u⌋₊):=(by rw[dLf];intro n r h2;simp only[mo] at r h2;omega);rw[h,Finset.filter_union,sUn (m.mono (fs _ _) (fs _ _))];ring
 linarith
lemma wo {x0 u:V} (h0:100<=x0) (h1:∀ x:V,x0<=x->(l 2/2)*x<=Chebyshev.theta x) (hu:x0<=u) : 1/(8*l (8*u)) <= ∑ p∈(Io ⌊u⌋₊ ⌊8*u⌋₊).filter Pr,(1:V)/p:=by
 have h4:=zg h0 h1 hu;have h2:0<u:=(by linarith);have o:0<l (8*u):=lP (by linarith)
 have h3:∑ p∈(Io ⌊u⌋₊ ⌊8*u⌋₊).filter Pr,l p <=(8*u*l (8*u)) *∑ p∈(Io ⌊u⌋₊ ⌊8*u⌋₊).filter Pr,(1:V)/p:=by
  rw[ms];refine sls fun p hp=>?_;simp only[mf,mo] at hp;have h:(0:V)<(p:V):=(by exact_mod_cast hp.2.pos);have m:(p:V)<=8*u:=(lfI (by linarith)).mp hp.1.2;have r:l (p:V)<=l (8*u):=lL h m;rw[mul_one_div,lDv h]
  calc
   l (p:V)*(p:V)<=l (8*u)*(8*u):=by
       gcongr
   _=8*u*l (8*u):=by ring
 have e:0<8*l (8*u):=(by positivity);rw[dLv e];nlinarith
lemma zd (m M:J) (hm:1<=m) (hM:m<=M) : l ((M+1:V)/(m:V))<=∑ k∈Ic m M,(1:V)/k:=by
 have o:l ((M+1:V)/(m:V)) =∑ k∈Ic m M,(l ((k+1:J):V)-l (k:V)):=by
  induction M,hM using Nat.le_induction with
  | base =>
   simp only[Finset.Icc_self,Finset.sum_singleton,cAd,c1n];rw[lDv2 (by positivity) (by positivity)]
  | succ M hM ih =>
   rw[Finset.sum_Icc_succ_top (by omega),<-ih];rw[lDv2 (by positivity) (by positivity),lDv2 (by positivity) (by positivity)];push_cast;ring
 rw[o];refine sls fun k hk=>?_;have h0:1<=k:=(mi.mp hk).1 |> (lTr hm);have e:(0:V)<(k:V):=(by positivity);rw[<-lDv2 (by positivity) e.ne'];have r:((k+1:J):V)/(k:V)=1+1/(k:V):=(by push_cast;field_simp);rw[r]
 have h:=lSb1 (show (0:V)<1+1/(k:V) by positivity)
 linarith
lemma zc (m M:J) (hm:2<=m) (hM:m<=M) : ∑ k∈Ic m M,(1:V)/k<=l ((M:V)/((m-1:J):V)):=by
 have h3:l ((M:V)/((m-1:J):V)) =∑ k∈Ic m M,(l (k:V)-l ((k-1:J):V)):=by
  induction M,hM using Nat.le_induction with
  | base =>
   simp only[Finset.Icc_self,Finset.sum_singleton]
   have o:(0:V)<((m-1:J):V):=by
    have:1<=m-1:=by omega
    exact_mod_cast this
   rw[lDv2 (by positivity) o.ne']
  | succ M hM ih =>
   rw[Finset.sum_Icc_succ_top (by omega),<-ih]
   have o:(0:V)<((m-1:J):V):=by
    have:1<=m-1:=by omega
    exact_mod_cast this
   have h0:(0:V)<(M:V):=by
    have:1<=M:=by omega
    exact_mod_cast this
   rw[lDv2 (by positivity) o.ne',lDv2 h0.ne' o.ne'];have h4:M+1-1=M:=(by omega);rw[h4];ring
 rw[h3];refine sls fun k hk=>?_;have h6:2<=k:=(mi.mp hk).1 |> (lTr hm)
 have r:(0:V)<((k-1:J):V):=by
  have:1<=k-1:=by omega
  exact_mod_cast this
 have e:(0:V)<(k:V):=(by positivity);rw[<-lDv2 e.ne' r.ne']
 have h1:l (((k-1:J):V)/(k:V))<=-(1/(k:V)):=by
  have h5:((k-1:J):V)/(k:V)=1-1/(k:V):=by rw[cSb (by omega:1<=k),c1n];field_simp
  rw[h5]
  have h:=lSb1 (show (0:V)<1-1/(k:V) by rw[sPs2,dLt e];exact_mod_cast (by omega:1<k))
  linarith
 have h2:l ((k:V)/((k-1:J):V))=-l (((k-1:J):V)/(k:V)):=(by rw[<-lIv,inv_div]);linarith
lemma ve : ∃ x0:V,100<=x0/\∀ a b:V,x0<=a->64*a<=b -> l (l b/l a)/24-1/4 <= ∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/p:=by
 obtain⟨x0,h5,e4⟩:=yn;refine⟨max x0 1000,by linarith[mxR x0 1000],fun a b ha hab=>?_⟩;have c6:x0<=a:=(mxL _ _).trans ha;have e3:1000<=a:=(mxR _ _).trans ha;have e:0<l 8:=lP (by norm_num);have d3:0<l a:=lP (by linarith);have d2:0<l b:=lP (by linarith);set m:=⌈l a/l 8⌉₊;set M:=⌊l b/l 8⌋₊ - 1
 have e1:3<=m:=by
  have:(3:V)<=l a/l 8:=by rw[lDv e];have:l (8^3:V)<=l a:=lL (by norm_num) (by norm_num;linarith);rw[lPw] at this;push_cast at this;linarith
  exact lCl _ |> fun h=>by
   have:(3:V)<=(m:V):=this.trans h;exact_mod_cast this
 have r:a<=(8:V)^m:=by have h1:l a/l 8<=(m:V):=lCl _;have h2:l a<=(m:V)*l 8:=(dLv e).mp h1;rw[<-lPw] at h2;exact (Real.log_le_log_iff (by linarith) (by positivity)).mp h2
 have e2:l b/l 8>=l a/l 8+2:=by
  have h1:l (64*a)<=l b:=lL (by linarith) hab
  rw[lMl (by norm_num) (by linarith),show (64:V)=8^2 by norm_num,lPw] at h1
  have h2:l a+2*l 8<=l b:=(by push_cast at h1;linarith);have h3:(l a/l 8+2)*l 8=l a+2*l 8:=(by field_simp);rw[gLe,lDv e];linarith
 have e0:m<=M:=by
  have h1:(m:V)<l a/l 8+1:=cl1 (by positivity);have h2:l b/l 8-1<(⌊l b/l 8⌋₊:V) :=sf1 _
  have h3:(m:V)+1<=(⌊l b/l 8⌋₊:V):=by
   have:(m:V)<(⌊l b/l 8⌋₊:V):=by linarith
   have c4:m<⌊l b/l 8⌋₊:=(by exact_mod_cast this);exact_mod_cast c4
  have:m+1<=⌊l b/l 8⌋₊:=by exact_mod_cast h3
  omega
 have h4:(8:V)^(M+1)<=b:=by
  have e6:M+1<=⌊l b/l 8⌋₊:=by omega
  have h1:((M+1:J):V)<=l b/l 8 :=(by exact_mod_cast e6:((M+1:J):V)<=(⌊l b/l 8⌋₊:V)).trans
    (flL (by positivity))
  have h2:((M+1:J):V)*l 8<=l b:=(lDv e).mp h1;rw[<-lPw] at h2;exact (Real.log_le_log_iff (by positivity) (by linarith)).mp h2
 have c5:(Ic m M:Set J).PairwiseDisjoint
   (fun k=>(Io ⌊(8:V)^k⌋₊ ⌊8*(8:V)^k⌋₊).filter Pr):=by
  intro k1 f0 k2 e9 e5;change Disjoint _ _;rw[dLf];intro p d0 c9;simp only[mf,mo] at d0 c9
  rcases lt_or_gt_of_ne e5 with hlt | hgt
  . have d6:k1+1<=k2:=hlt
    have o:8*(8:V)^k1<=(8:V)^k2:=by rw[<-pow_succ'];exact pR (by norm_num) d6
    have d1:⌊8*(8:V)^k1⌋₊<=⌊(8:V)^k2⌋₊:=fMn o;omega
  . have d5:k2+1<=k1:=hgt
    have o:8*(8:V)^k2<=(8:V)^k1:=by rw[<-pow_succ'];exact pR (by norm_num) d5
    have d1:⌊8*(8:V)^k2⌋₊<=⌊(8:V)^k1⌋₊:=fMn o;omega
 have d4:(Ic m M).biUnion
   (fun k=>(Io ⌊(8:V)^k⌋₊ ⌊8*(8:V)^k⌋₊).filter Pr) ⊆
   (Io ⌊a⌋₊ ⌊b⌋₊).filter Pr:=by
  intro p hp;simp only[mBu,mi,mf,mo] at hp ⊢
  rcases hp with ⟨k,⟨a1,hkM⟩,⟨d0,c9⟩,hp_pr⟩
  refine⟨⟨?_,?_⟩,hp_pr⟩
  . have:⌊a⌋₊<=⌊(8:V)^k⌋₊:=fMn (r.trans (pR (by norm_num) a1));omega
  . have o:8*(8:V)^k<=b:=by
     calc
      8*(8:V)^k=(8:V)^(k+1):=(pow_succ' _ _).symm
      _<=(8:V)^(M+1):=pR (by norm_num) (by omega)
      _<=b:=h4
    have:⌊8*(8:V)^k⌋₊<=⌊b⌋₊:=fMn o;omega
 have h6:∑ k∈Ic m M,∑ p∈(Io ⌊(8:V)^k⌋₊ ⌊8*(8:V)^k⌋₊).filter Pr,(1:V)/p <=∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/p:=by
  rw[<-Finset.sum_biUnion c5]
  exact ssn d4 fun _ _ _=>by positivity
 have h0:∑ k∈Ic m M,1/(8*((k+1:J):V)*l 8) <=∑ k∈Ic m M,∑ p∈(Io ⌊(8:V)^k⌋₊ ⌊8*(8:V)^k⌋₊).filter Pr,(1:V)/p:=by
  refine sls fun k hk=>?_;have a1:m<=k:=(mi.mp hk).1;have hu:x0<=(8:V)^k :=c6.trans (r.trans (pR (by norm_num) a1));have hb:=wo h5 e4 hu;have h7:l (8*(8:V)^k)=((k+1:J):V)*l 8:=(by rw[<-pow_succ',lPw]);rw[h7] at hb
  calc
   1/(8*((k+1:J):V)*l 8)
     = 1/(8*(((k+1:J):V)*l 8)):=by ring
   _<=_:=hb
 have e7:l (((M+2:J):V)/((m+1:J):V)) <=∑ k∈Ic m M,(1:V)/((k+1:J):V):=by
  have c1:∑ k∈Ic m M,(1:V)/((k+1:J):V) =∑ j∈Ic (m+1) (M+1),(1:V)/(j:V):=by
   refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
   . intro k hk;simp only[mi] at hk ⊢;omega
   . intro _ _ _ _ h;omega
   . intro j hj;simp only[mi] at hj;exact⟨j-1,by simp only[mi];omega,by omega⟩
   . intro k _;rfl
  rw[c1];have h:=zd (m+1) (M+1) (by omega) (by omega)
  convert h using 2
  push_cast;ring
 have d8:l 8<3:=by
  have h8:(8:V)<Ex 3:=by
   have h1:(2.7:V)<Ex 1:=by linarith[Real.exp_one_gt_d9]
   calc
    (8:V)<2.7*2.7*2.7:=by norm_num
    _<Ex 1*Ex 1*Ex 1:=by nlinarith
    _=Ex 3:=by rw[<-eAd,<-eAd];norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h8
 have c2:(l b/l a)/2<=((M+2:J):V)/((m+1:J):V):=by
  have f1:l b/l 8<=((M+2:J):V):=by have d1:l b/l 8<(⌊l b/l 8⌋₊:V)+1:=sf2 _;have c7:M+2=⌊l b/l 8⌋₊+1:=(by omega);rw[c7];push_cast;linarith
  have e8:((m+1:J):V)<=2*(l a/l 8):=by
   have h1:(m:V)<l a/l 8+1:=cl1 (by positivity)
   have h2:(3:V)<=l a/l 8:=by rw[lDv e];have:l (8^3:V)<=l a:=lL (by norm_num) (by norm_num;linarith);rw[lPw] at this;push_cast at this;linarith
   push_cast;linarith
  calc
   (l b/l a)/2
     = (l b/l 8)/(2*(l a/l 8)):=by field_simp
   _<=((M+2:J):V)/((m+1:J):V):=by gcongr
 have c8:l (l b/l a)-l 2 <=l (((M+2:J):V)/((m+1:J):V)):=by rw[<-lDv2 (by positivity) (by norm_num)];exact lL (by positivity) c2
 have d9:l 2<1:=by
  have:(2:V)<Ex 1:=by linarith[Real.exp_one_gt_d9]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
 have h9:(∑ k∈Ic m M,1/(8*((k+1:J):V)*l 8)) =(1/(8*l 8))*∑ k∈Ic m M,(1:V)/((k+1:J):V):=by rw[ms];refine sc rfl fun k _=>?_;ring
 have f2:(1:V)/24<=1/(8*l 8):=by rw[one_div_le_one_div (by norm_num) (by positivity)];linarith
 have d7:0<=l (((M+2:J):V)/((m+1:J):V)):=by
  apply lN;rw[oLd (by positivity)]
  have:m+1<=M+2:=by omega
  exact_mod_cast this
 have a2:l (((M+2:J):V)/((m+1:J):V))/24 <=(1/(8*l 8))*∑ k∈Ic m M,(1:V)/((k+1:J):V):=by
  calc
   l (((M+2:J):V)/((m+1:J):V))/24
     = (1/24)*l (((M+2:J):V)/((m+1:J):V)):=by ring
   _<=(1/(8*l 8))*∑ k∈Ic m M,(1:V)/((k+1:J):V):=by gcongr
 have c3:l (l b/l a)/24-1/4 <=l (((M+2:J):V)/((m+1:J):V))/24:=(by linarith);linarith[c3,a2,h9,h0,h6]
lemma yb {a b:V} (ha:4<=a) (e0:a<=b) : ∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/p <= 6*l (l b/l a)+10:=by
 have h:0<l 2:=lP (by norm_num);have a2:0<l a:=lP (by linarith);have d3:0<l b:=lP (by linarith);set m:=⌊l a/l 2⌋₊;set M:=⌈l b/l 2⌉₊
 have o:2<=m:=by
  have:(2:V)<=l a/l 2:=by rw[lDv h];have:l (2^2:V)<=l a:=lL (by norm_num) (by norm_num;linarith);rw[lPw] at this;push_cast at this;linarith
  exact lfl this
 have h5:m<=M:=by have e:(m:V)<=l a/l 2:=flL (by positivity);have h2:l b/l 2<=(M:V):=lCl _;have h3:l a/l 2<=l b/l 2:=(by gcongr);have:(m:V)<=(M:V):=e.trans (h3.trans h2);exact_mod_cast this
 have d6:(2:V)^m<=a:=by have e:(m:V)*l 2<=l a:=(lDv h).mp (flL (by positivity));rw[<-lPw] at e;exact (Real.log_le_log_iff (by positivity) (by linarith)).mp e
 have d5:b<=(2:V)^M:=by have e:l b<=(M:V)*l 2:=(dLv h).mp (lCl _);rw[<-lPw] at e;exact (Real.log_le_log_iff (by linarith) (by positivity)).mp e
 have a1:(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr ⊆
   (Ic m M).biUnion (fun k=>(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr):=by
  intro p hp;simp only[mf,mo,mBu,mi] at hp ⊢
  rcases hp with ⟨⟨hp1,hp2⟩,hp_pr⟩
  have r:(0:V)<(p:V):=(by exact_mod_cast hp_pr.pos);have e9:a<(p:V):=(Nat.floor_lt (by linarith)).mp hp1;have e8:(p:V)<=b:=(lfI (by linarith)).mp hp2;set k:=⌊l (p:V)/l 2⌋₊
  by_cases heq:(p:V)=(2:V)^k
  . refine⟨k-1,⟨?_,?_⟩,⟨?_,?_⟩,hp_pr⟩
    . have d9:m<k:=by
       have:(2:V)^m<(2:V)^k:=by linarith
       have h0:l ((2:V)^m)<l ((2:V)^k) :=Real.log_lt_log (by positivity) this;rw[lPw,lPw] at h0
       have:(m:V)<(k:V):=by nlinarith
       exact_mod_cast this
      omega
    . have d8:k<=M:=by
       have:l (p:V)/l 2<=l b/l 2:=by gcongr
       have:(k:V)<=(M:V):=(flL (by positivity)).trans (this.trans (lCl _));exact_mod_cast this
      omega
    . have h9:1<=k:=by
       have:(2:V)^m<(2:V)^k:=by linarith
       have h0:l ((2:V)^m)<l ((2:V)^k) :=Real.log_lt_log (by positivity) this;rw[lPw,lPw] at h0
       have:(m:V)<(k:V):=by nlinarith
       have:m<k:=by exact_mod_cast this
       omega
      have h8:(2:V)^(k-1)<(p:V):=by rw[heq];exact pow_lt_pow_right₀ (by norm_num) (by omega)
      exact (Nat.floor_lt (by positivity)).mpr h8
    . have h9:1<=k:=by
       have:(2:V)^m<(2:V)^k:=by linarith
       have h0:l ((2:V)^m)<l ((2:V)^k) :=Real.log_lt_log (by positivity) this;rw[lPw,lPw] at h0
       have:(m:V)<(k:V):=by nlinarith
       have:m<k:=by exact_mod_cast this
       omega
      have c5:(p:V)<=2*(2:V)^(k-1):=(by rw[heq,<-pow_succ',Nat.sub_add_cancel h9]);exact (lfI (by positivity)).mpr c5
  . refine⟨k,⟨?_,?_⟩,⟨?_,?_⟩,hp_pr⟩
    . have e:l a/l 2<=l (p:V)/l 2:=by
       gcongr
      exact fMn e
    . have e:l (p:V)/l 2<=l b/l 2:=by
       gcongr
      have:(k:V)<=(M:V):=(flL (by positivity)).trans (e.trans (lCl _));exact_mod_cast this
    . have c5:(2:V)^k<=(p:V):=by
       have e:(k:V)*l 2<=l (p:V) :=(lDv h).mp (flL (by positivity));rw[<-lPw] at e;exact (Real.log_le_log_iff (by positivity) r).mp e
      have h8:(2:V)^k<(p:V):=lt_of_le_of_ne c5 (Ne.symm heq);exact (Nat.floor_lt (by positivity)).mpr h8
    . have h8:(p:V)<2*(2:V)^k:=by
       have e:l (p:V)/l 2<(k:V)+1:=sf2 _;have h2:l (p:V)<((k+1:J):V)*l 2:=(by push_cast;exact (div_lt_iff₀ h).mp e);rw[<-lPw] at h2;have h3:=(Real.log_lt_log_iff r (by positivity)).mp h2;rwa[pow_succ'] at h3
      exact (lfI (by positivity)).mpr h8.le
 have c2:∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/p <=∑ k∈Ic m M,∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(1:V)/p:=by
  calc
   ∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/p
     <= ∑ p∈(Ic m M).biUnion
       (fun k=>(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr),(1:V)/p :=
      ssn a1 fun _ _ _=>by positivity
   _<=_:=by
      clear a1
      induction (Ic m M) using Finset.induction_on with
      | empty=>simp
      | insert k s hk ih =>
       rw[Finset.biUnion_insert,sIn hk]
       have e7:=Finset.sum_union_inter
        (s₁:=(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr)
        (s₂:=s.biUnion (fun k=>(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr))
        (f:=fun p:J=>(1:V)/p)
       have e2:(0:V)<=∑ p∈((Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr) ∩
         (s.biUnion (fun k=>(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr)),
         (1:V)/p:=snn fun _ _=>by positivity
       linarith
 have c4:∀ k∈Ic m M,∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(1:V)/p <=4/(k:V):=by
  intro k hk;have f0:2<=k:=o.trans (mi.mp hk).1;have d4:(0:V)<(2:V)^k*((k:V)*l 2):=(by positivity);have c8:l ((2:V)^k)=(k:V)*l 2:=lPw 2 k
  have e:((2:V)^k*((k:V)*l 2)) *∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(1:V)/p <=Chebyshev.theta (2*(2:V)^k):=by
   rw[ms]
   calc
    ∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(2:V)^k*((k:V)*l 2)*(1/(p:V))
      <= ∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,l (p:V):=by
       refine sls fun p hp=>?_;simp only[mf,mo] at hp;have r:(0:V)<(p:V):=(by exact_mod_cast hp.2.pos);have c9:(2:V)^k<(p:V):=(Nat.floor_lt (by positivity)).mp hp.1.1
       have d7:(k:V)*l 2<=l (p:V):=by rw[<-c8];exact lL (by positivity) c9.le
       rw[mul_one_div,dLv r]
       calc
        (2:V)^k*((k:V)*l 2)
          <= (p:V)*l (p:V):=by gcongr
        _=l (p:V)*(p:V):=mCm _ _
    _<=Chebyshev.theta (2*(2:V)^k):=by unfold Chebyshev.theta;refine ssn ?_ fun p _ _=>Real.log_natCast_nonneg p;intro p hp;simp only[mf,mo] at hp ⊢;exact⟨⟨hp.2.pos,hp.1.2⟩,hp.2⟩
  have c6:=Chebyshev.theta_le_log4_mul_x (x:=2*(2:V)^k) (by positivity)
  have d1:l 4=2*l 2:=by rw[show (4:V)=2^2 by norm_num,lPw];ring
  rw[d1] at c6;have e4:((2:V)^k*((k:V)*l 2)) *∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(1:V)/p <=4*l 2*(2:V)^k:=(by linarith);rw[lDv (by positivity:(0:V)<(k:V))];have e6:0<(2:V)^k*l 2:=(by positivity);nlinarith
 have c1:∑ k∈Ic m M,∑ p∈(Io ⌊(2:V)^k⌋₊ ⌊2*(2:V)^k⌋₊).filter Pr,(1:V)/p <=4*∑ k∈Ic m M,(1:V)/(k:V):=by
  rw[ms];refine sls fun k hk=>?_
  calc
   _<=4/(k:V):=c4 k hk
   _=4*(1/(k:V)):=by ring
 have d2:=zc m M o h5
 have c7:((M:V)/((m-1:J):V))<=6*(l b/l a):=by
  have e5:(M:V)<=2*(l b/l 2):=by
   have e:(M:V)<l b/l 2+1:=cl1 (by positivity)
   have h2:(2:V)<=l b/l 2:=by
    have:(2:V)<=l a/l 2:=by rw[lDv h];have:l (2^2:V)<=l a:=lL (by norm_num) (by norm_num;linarith);rw[lPw] at this;push_cast at this;linarith
    exact this.trans (by gcongr)
   linarith
  have e1:(l a/l 2)/3<=((m-1:J):V):=by
   have e:l a/l 2-1<(m:V):=sf1 _;have h2:(2:V)<=(m:V):=(by exact_mod_cast o);rw[cSb (by omega:1<=m),c1n]
   by_cases h3:l a/l 2<=3
   . linarith
   . linarith
  have c3:(0:V)<((m-1:J):V):=by
   have:1<=m-1:=by omega
   exact_mod_cast this
  calc
   (M:V)/((m-1:J):V)
     <= (2*(l b/l 2))/((l a/l 2)/3):=by gcongr
   _=6*(l b/l a):=by field_simp;ring
 have h7:l ((M:V)/((m-1:J):V)) <=l (l b/l a)+l 6:=by
  have e:l ((M:V)/((m-1:J):V))<=l (6*(l b/l a)) :=lL (by
    have c3:(0:V)<((m-1:J):V):=by
     have:1<=m-1:=by omega
     exact_mod_cast this
    have e3:(0:V)<(M:V):=by have:2<=M:=o.trans h5;exact_mod_cast (by omega:0<M)
    positivity) c7
  rw[lMl (by norm_num) (by positivity)] at e;linarith
 have d0:l 6<2:=by
  have h6:(6:V)<Ex 2:=by
   have e:(2.7:V)<Ex 1:=by linarith[Real.exp_one_gt_d9]
   calc
    (6:V)<2.7*2.7:=by norm_num
    _<Ex 1*Ex 1:=by nlinarith
    _=Ex 2:=by rw[<-eAd];norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h6
 have h4:0<=l (l b/l a):=by apply lN;rw[oLd a2];exact lL (by linarith) e0
 linarith[c2,c1,d2,h7,d0,h4]
lemma vm : ∃ Y0:V,1000<=Y0/\∀ y:V,Y0<=y -> (1:V)/100 <= ∑ p∈(Io ⌊y^(1/10000:V)⌋₊ ⌊y^(1/2:V)⌋₊).filter Pr,(1:V)/p:=by
 obtain⟨e,h5,h6⟩:=ve;refine⟨max (e^(10000:J)) (64^(4:J)),?_,fun y hy=>?_⟩
 . have:(1000:V)<=(64:V)^(4:J):=by norm_num
   exact this.trans (mxR _ _)
 . have h:0<y:=by
    have:(1000:V)<=(64:V)^(4:J):=by norm_num
    linarith[mxR (e^(10000:J)) ((64:V)^(4:J))]
   have h3:1<y:=by
    have:(1000:V)<=(64:V)^(4:J):=by norm_num
    linarith[mxR (e^(10000:J)) ((64:V)^(4:J))]
   have m:0<e:=by linarith
   have h0:e<=y^(1/10000:V):=by
    have h1:e^(10000:J)<=y:=(mxL _ _).trans hy
    calc
     e=(e^(10000:J))^(1/10000:V):=by
        rw[<-rN,<-rM m.le];norm_num
     _<=y^(1/10000:V):=rL (by positivity) h1 (by norm_num)
   have h7:64*y^(1/10000:V)<=y^(1/2:V):=by
    have h1:(64:V)^(4:J)<=y:=(mxR _ _).trans hy
    have h2:(64:V)<=y^(1/4:V):=by
     calc
      (64:V)=((64:V)^(4:J))^(1/4:V):=by
         rw[<-rN,<-rM (by norm_num)];norm_num
      _<=y^(1/4:V):=rL (by positivity) h1 (by norm_num)
    calc
     64*y^(1/10000:V)
       <= y^(1/4:V)*y^(1/10000:V):=by gcongr
     _=y^((1/4:V)+1/10000):=(rA h _ _).symm
     _<=y^(1/2:V):=rE h3.le (by norm_num)
   have r:=h6 (y^(1/10000:V)) (y^(1/2:V)) h0 h7;have o:l (y^(1/2:V))/l (y^(1/10000:V))=5000:=(by rw[lRp h,lRp h];have h8:l y≠0:=(lP h3).ne';field_simp;norm_num);rw[o] at r
   have h4:(8:V)<l 5000:=by
    rw[Real.lt_log_iff_exp_lt (by norm_num)];have c1:Ex 1<2.72:=(by linarith[Real.exp_one_lt_d9])
    have a2:Ex 2<2.72^2:=by
     rw[show (2:V)=1+1 by norm_num,eAd]
     nlinarith[eP 1]
    have a1:Ex 4<(2.72^2)^2:=by
     rw[show (4:V)=2+2 by norm_num,eAd]
     nlinarith[eP 2]
    have h9:Ex 8<((2.72^2)^2)^2:=by
     rw[show (8:V)=4+4 by norm_num,eAd]
     nlinarith[eP 4]
    linarith[show (((2.72:V)^2)^2)^2<5000 by norm_num]
   linarith
lemma yp (k:J) : ∃ ρ Y0:V,0<ρ/\1000<=Y0 /\ ∀(e:V),0<e->e<=1/2 -> ∀(y:J),max Y0 (64/e^2)<=(y:V) -> ∀(Z:V),4/e<=Z->Z<=((y:V)/2)*(y:V)^((k:V)/10000) -> ρ*e*Z<=(((Io ⌊Z⌋₊ ⌊(1+e)*Z⌋₊).filter (q4 y)).card:V):=by
 induction k with
 | zero =>
  refine⟨1/2,1000,by norm_num,le_rfl,fun e hη0 hη1 y hy Z hZlow hZhi=>?_⟩;simp only[c0,zero_div,rZ,mul_one] at hZhi
  have c7:0<=Z:=by
   have:0<4/e:=by positivity
   linarith
  have d9:(Io ⌊Z⌋₊ ⌊(1+e)*Z⌋₊).filter (q4 y) =Io ⌊Z⌋₊ ⌊(1+e)*Z⌋₊:=by
   rw[Finset.filter_eq_self];intro n hn;simp only[mo] at hn;refine qk (by omega) ?_;have c2:(n:V)<=(1+e)*Z:=(lfI (by positivity)).mp hn.2
   have:(n:V)<=(y:V):=by nlinarith
   exact_mod_cast this
  rw[d9,nIo];have f3:⌊Z⌋₊<=⌊(1+e)*Z⌋₊:=fMn (by nlinarith);rw[cSb f3];have h1:(⌊Z⌋₊:V)<=Z:=flL c7;have h2:(1+e)*Z-1<(⌊(1+e)*Z⌋₊:V):=sf1 _;have h3:4<=e*Z:=(by rw[dLv hη0] at hZlow;linarith);linarith
 | succ k ih =>
  obtain⟨m,e4,e5,e8,e2⟩:=ih;obtain⟨e3,e7,d1⟩:=vm;set ρ:=min m (m/(100*((k+10002:J):V)));refine⟨ρ,max e4 e3,?_,?_,fun e hη0 hη1 y hy Z hZlow hZhi=>?_⟩
  . exact ltM e5 (by positivity)
  . exact e8.trans (mxL _ _)
  . have h7:max e4 (64/e^2)<=(y:V):=by
     exact max_le ((mxL _ _).trans ((mxL _ _).trans hy)) ((mxR _ _).trans hy)
    have h6:e3<=(y:V):=(mxR _ _).trans ((mxL _ _).trans hy);have f0:(1000:V)<=(y:V):=e7.trans h6;have o:(0:V)<(y:V):=(by linarith);have c1:(1:V)<(y:V):=(by linarith)
    by_cases hsmall:Z<=((y:V)/2)*(y:V)^((k:V)/10000)
    . calc
       ρ*e*Z<=m*e*Z:=by
          have:0<=e*Z:=by
           have:0<4/e:=by positivity
           nlinarith
          nlinarith[mnL m (m/(100*((k+10002:J):V)))]
       _<=_:=e2 e hη0 hη1 y h7 Z hZlow hsmall
    . push Not at hsmall
      have c7:0<=Z:=by
       have:0<4/e:=by positivity
       linarith
      set P:=(Io ⌊(y:V)^(1/10000:V)⌋₊ ⌊(y:V)^(1/2:V)⌋₊).filter Pr;set T:=(Io ⌊Z⌋₊ ⌊(1+e)*Z⌋₊).filter (q4 y)
      have f1:∀ p∈P,m*e*(Z/(p:V)) <=((T.filter (fun n=>p∣n)).card:V):=by
       intro p r;simp only[P,mf,mo] at r;have h0:(0:V)<(p:V):=(by exact_mod_cast r.2.pos);have f5:(y:V)^(1/10000:V)<(p:V) :=(Nat.floor_lt (by positivity)).mp r.1.1;have d7:(p:V)<=(y:V)^(1/2:V) :=(lfI (by positivity)).mp r.1.2
       have c4:p<=y:=by
        have h1:(y:V)^(1/2:V)<=(y:V):=by
         calc
          (y:V)^(1/2:V)<=(y:V)^(1:V) :=rE c1.le (by norm_num)
          _=(y:V):=rp1 _
        exact_mod_cast d7.trans h1
       have c6:4/e<=Z/(p:V):=by
        have c8:64/e^2<=(y:V):=(mxR _ _).trans hy
        have e9:8/e<=(y:V)^(1/2:V):=by rw[<-Real.sqrt_eq_rpow];rw[Real.le_sqrt (by positivity) o.le];rw[dPw];norm_num;exact c8
        have a2:(y:V)/2<=Z:=by have:(1:V)<=(y:V)^((k:V)/10000) :=Real.one_le_rpow c1.le (by positivity);nlinarith
        rw[lDv h0]
        calc
         (4/e)*(p:V)<=(4/e)*(y:V)^(1/2:V):=by gcongr
         _=((8/e)*(y:V)^(1/2:V))/2:=by ring
         _<=((y:V)^(1/2:V)*(y:V)^(1/2:V))/2:=by gcongr
         _=(y:V)/2:=by rw[<-rA o];norm_num
         _<=Z:=a2
       have d3:Z/(p:V)<=((y:V)/2)*(y:V)^((k:V)/10000):=by
        rw[dLv h0]
        calc
         Z<=((y:V)/2)*(y:V)^(((k+1:J):V)/10000):=hZhi
         _=((y:V)/2)*((y:V)^((k:V)/10000)*(y:V)^(1/10000:V)):=by rw[<-rA o];congr 2;push_cast;ring
         _=(((y:V)/2)*(y:V)^((k:V)/10000))*(y:V)^(1/10000:V):=by ring
         _<=(((y:V)/2)*(y:V)^((k:V)/10000))*(p:V):=by gcongr
       have d4:=e2 e hη0 hη1 y h7 (Z/(p:V)) c6 d3;refine d4.trans ?_
       norm_cast
       refine Finset.card_le_card_of_injOn (fun q=>p*q) ?_ ?_
       . intro q hq;simp only[Finset.mem_coe,mf,mo,T] at hq ⊢;have d6:Z/(p:V)<(q:V):=(Nat.floor_lt (by positivity)).mp hq.1.1;have d5:(q:V)<=(1+e)*(Z/(p:V)) :=(lfI (by positivity)).mp hq.1.2
         have d0:Z<((p*q:J):V):=by
          rw[cMl]
          exact (div_lt_iff₀ h0).mp d6 |> fun h=>by linarith
         have c9:((p*q:J):V)<=(1+e)*Z:=by rw[cMl];have h1:(p:V)*(q:V)<=(p:V)*((1+e)*(Z/(p:V))) :=mL d5 h0.le;have h2:(p:V)*((1+e)*(Z/(p:V)))=(1+e)*Z:=(by field_simp);linarith
         refine⟨⟨⟨(Nat.floor_lt (by positivity)).mpr d0,(lfI (by positivity)).mpr c9⟩,vk (qk r.2.pos c4) hq.2⟩,dvd_mul_right p q⟩
       . intro q1 _ q2 _ f4;exact Nat.eq_of_mul_eq_mul_left r.2.pos f4
      have d8:∀ n∈T,(P.filter (fun p=>p∣n)).card<=k+10002:=by
       intro n hn;simp only[T,mf,mo] at hn;set Q:=P.filter (fun p=>p∣n)
       have h8:(∏ p∈Q,p)∣n:=by
        refine Finset.prod_primes_dvd n (fun p r=>(mf.mp (mf.mp r).1).2.prime)
         (fun p r=>(mf.mp r).2)
       have d2:0<n:=hn.2.1;have h5:(∏ p∈Q,p)<=n:=lD d2 h8
       have c2:(n:V)<=(y:V)^(((k+10002:J):V)/10000):=by
        have f2:(n:V)<=(1+e)*Z:=(lfI (by positivity)).mp hn.1.2
        calc
         (n:V)<=(1+e)*Z:=f2
         _<=(3/2)*(((y:V)/2)*(y:V)^(((k+1:J):V)/10000)):=by nlinarith
         _<=(y:V)*(y:V)^(((k+1:J):V)/10000):=by
            have:0<=(y:V)^(((k+1:J):V)/10000):=by positivity
            nlinarith
         _=(y:V)^(1+((k+1:J):V)/10000):=by rw[rA o,rp1]
         _<=(y:V)^(((k+10002:J):V)/10000):=by refine rE c1.le ?_;push_cast;linarith
       have h4:((y:V)^(1/10000:V))^Q.card<=((∏ p∈Q,p:J):V):=by
        rw[Nat.cast_prod,<-Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _=>by positivity) fun p r=>?_
        have e1:=(mf.mp r).1;simp only[P,mf,mo] at e1;exact ((Nat.floor_lt (by positivity)).mp e1.1.1).le
       have c3:(y:V)^((Q.card:V)/10000) <=(y:V)^(((k+10002:J):V)/10000):=by
        calc
         (y:V)^((Q.card:V)/10000)
           = ((y:V)^(1/10000:V))^Q.card:=by rw[<-rN,<-rM o.le];congr 1;ring
         _<=((∏ p∈Q,p:J):V):=h4
         _<=(n:V):=by exact_mod_cast h5
         _<=(y:V)^(((k+10002:J):V)/10000):=c2
       have f7:(Q.card:V)/10000<=((k+10002:J):V)/10000 :=(Real.rpow_le_rpow_left_iff c1).mp c3
       have:(Q.card:V)<=((k+10002:J):V):=by linarith
       exact_mod_cast this
      have c5:∑ p∈P,((T.filter (fun n=>p∣n)).card:V) <=((k+10002:J):V)*(T.card:V):=by
       have e6:∑ p∈P,(T.filter (fun n=>p∣n)).card<=(k+10002)*T.card:=by
        calc
         ∑ p∈P,(T.filter (fun n=>p∣n)).card
           = ∑ p∈P,∑ n∈T,if p∣n then 1 else 0:=by simp only[Finset.card_filter]
         _=∑ n∈T,∑ p∈P,if p∣n then 1 else 0:=sC
         _=∑ n∈T,(P.filter (fun p=>p∣n)).card:=by simp only[Finset.card_filter]
         _<=∑ _n∈T,(k+10002):=sls d8
         _=(k+10002)*T.card:=by simp[mCm]
       exact_mod_cast e6
      have h9:(m*e*Z)*∑ p∈P,(1:V)/(p:V) <=∑ p∈P,((T.filter (fun n=>p∣n)).card:V):=by
       rw[ms];refine sls fun p r=>?_;have h1:=f1 p r
       calc
        m*e*Z*(1/(p:V))=m*e*(Z/(p:V)):=by ring
        _<=_:=h1
      have f6:=d1 (y:V) h6
      have e0:(m/(100*((k+10002:J):V)))*e*Z<=(T.card:V):=by
       have a1:(0:V)<((k+10002:J):V):=by positivity
       have h1:(m*e*Z)*(1/100)<=((k+10002:J):V)*(T.card:V):=by
        calc
         (m*e*Z)*(1/100)
           <= (m*e*Z)*∑ p∈P,(1:V)/(p:V):=by gcongr
         _<=((k+10002:J):V)*(T.card:V):=h9.trans c5
       rw[show (m/(100*((k+10002:J):V)))*e*Z =((m*e*Z)*(1/100))/((k+10002:J):V) by ring]
       exact (dLv a1).mpr (by linarith)
      calc
       ρ*e*Z<=(m/(100*((k+10002:J):V)))*e*Z :=mR
           (mR (mnR _ _) hη0.le) c7
       _<=(T.card:V):=e0
lemma y4 {ε:V} (h6:0<ε) : ∃ C_div:V,0<C_div/\∀ k:J,1<=k -> (k.divisors.card:V)<=C_div*(k:V)^ε:=by
 have c3:0<l 2:=lP (by norm_num);set B:J:=⌈(2:V)^(1/ε)⌉₊+1;set M:V:=1+1/(ε*l 2)
 have c2:1<=M:=by
  have:0<1/(ε*l 2):=by positivity
  linarith
 refine⟨M^B,by positivity,fun k hk=>?_⟩;have h7:k≠0:=(by omega);have h4:(k.divisors.card:V) =∏ p∈k.primeFactors,((k.factorization p+1:J):V):=(by rw[Nat.card_divisors h7];simp)
 have h:(k:V)^ε =∏ p∈k.primeFactors,((p:V)^ε)^(k.factorization p):=by
  conv_lhs=>rw[<-Nat.prod_factorization_pow_eq_self h7]
  simp only[Finsupp.prod,Nat.support_factorization,Nat.cast_prod,cPw]
  rw[<-Real.finsetProd_rpow _ _ (fun p _=>by positivity)]
  refine Finset.prod_congr rfl fun p _=>?_;rw[<-rN,<-rM (by positivity),mCm,rM (by positivity),rN]
 rw[h4,h]
 have m:∀ p∈k.primeFactors,((k.factorization p+1:J):V) <=(if p<B then M else 1)*((p:V)^ε)^(k.factorization p):=by
  intro p hp;have r:p.Prime:=Nat.prime_of_mem_primeFactors hp;have c6:(2:V)<=(p:V):=(by exact_mod_cast r.two_le);set e:=k.factorization p
  by_cases hlt:p<B
  . rw[if_pos hlt]
    have h5:1+(e:V)*(ε*l 2)<=((2:V)^ε)^e:=by rw[<-rN,<-rM (by norm_num),rDf (by norm_num)];have:=Real.add_one_le_exp (l 2*(ε*(e:V)));linarith
    have o:((2:V)^ε)^e<=((p:V)^ε)^e:=by gcongr
    have h0:((e+1:J):V)<=M*(1+(e:V)*(ε*l 2)):=by
     push_cast;have c4:0<ε*l 2:=(by positivity);have c5:M*(1+(e:V)*(ε*l 2)) =1+1/(ε*l 2)+(e:V)*(ε*l 2)+(e:V):=(by dsimp only[M];field_simp;ring);have h1:0<=1/(ε*l 2):=(by positivity);have h2:0<=(e:V)*(ε*l 2):=(by positivity);linarith
    exact h0.trans (mL (h5.trans o) (by linarith))
  . rw[if_neg hlt,one_mul]
    have a2:(2:V)^(1/ε)<=(p:V):=by
     have h1:B<=p:=(by omega);have h2:(2:V)^(1/ε)<=(⌈(2:V)^(1/ε)⌉₊:V):=lCl _
     have h3:(⌈(2:V)^(1/ε)⌉₊:V)<=(p:V):=by exact_mod_cast (by omega:⌈(2:V)^(1/ε)⌉₊<=p)
     exact h2.trans h3
    have a1:(2:V)<=(p:V)^ε:=by
     calc
      (2:V)=((2:V)^(1/ε))^ε:=by
         rw[<-rM (by norm_num),one_div_mul_cancel h6.ne',rp1]
      _<=(p:V)^ε:=rL (by positivity) a2 h6.le
    have c1:((e+1:J):V)<=(2:V)^e:=by
     have h9:e+1<=2^e:=by
      induction e with
      | zero=>simp
      | succ n ihn =>
       have:1<=2^n:=Nat.one_le_pow n 2 (by norm_num);rw[pow_succ'];omega
     exact_mod_cast h9
    exact c1.trans (pL (by norm_num) a1 e)
 calc
  ∏ p∈k.primeFactors,((k.factorization p+1:J):V)
    <= ∏ p∈k.primeFactors,((if p<B then M else 1)*((p:V)^ε)^(k.factorization p)) :=Finset.prod_le_prod (fun _ _=>by positivity) m
  _=(∏ p∈k.primeFactors,if p<B then M else 1) *∏ p∈k.primeFactors,((p:V)^ε)^(k.factorization p):=Finset.prod_mul_distrib
  _<=M^B*∏ p∈k.primeFactors,((p:V)^ε)^(k.factorization p):=by
     gcongr;rw[<-Finset.prod_filter];simp only[Finset.prod_const];refine pR c2 ?_;have h8:k.primeFactors.filter (·<B)⊆Rg B:=(by intro p hp;exact mr.mpr (mf.mp hp).2)
     calc
      (k.primeFactors.filter (·<B)).card<=(Rg B).card:=cl h8
      _=B:=cRg B
lemma vt (A B d:J) (h6:A<=B) (hd:1<=d) : ((Io A B).filter (fun n=>d∣n)).card=B/d-A/d:=by
 have e:0<d:=by omega
 have h1:((Io 0 B).filter (fun n=>d∣n)).card=B/d:=by
  rw[show B/d=(Io 0 (B/d)).card by simp]
  refine Finset.card_bij (fun n _=>n/d) ?_ ?_ ?_
  . intro n m;simp only[mf,mo] at m
    rcases m.2 with ⟨k,rfl⟩
    rw[Nat.mul_div_cancel_left _ e];simp only[mo]
    refine⟨?_,Nat.div_le_div_right m.1.2 |> fun h=>by
     rwa[Nat.mul_div_cancel_left _ e] at h⟩
    by_contra hk0
    have:k=0:=by omega
    rw[this,mul_zero] at m;omega
  . intro n1 h1 n2 r h0;simp only[mf] at h1 r;rw[<-Nat.div_mul_cancel h1.2,<-Nat.div_mul_cancel r.2,h0]
  . intro k o;simp only[mo] at o;refine⟨d*k,?_,Nat.mul_div_cancel_left k e⟩;simp only[mf,mo];refine⟨⟨Nat.mul_pos e o.1,?_⟩,dvd_mul_right d k⟩;exact (Nat.mul_le_mul_left d o.2).trans (Nat.mul_div_le B d)
 have r:((Io 0 A).filter (fun n=>d∣n)).card=A/d:=by
  rw[show A/d=(Io 0 (A/d)).card by simp]
  refine Finset.card_bij (fun n _=>n/d) ?_ ?_ ?_
  . intro n m;simp only[mf,mo] at m
    rcases m.2 with ⟨k,rfl⟩
    rw[Nat.mul_div_cancel_left _ e];simp only[mo]
    refine⟨?_,Nat.div_le_div_right m.1.2 |> fun h=>by
     rwa[Nat.mul_div_cancel_left _ e] at h⟩
    by_contra hk0
    have:k=0:=by omega
    rw[this,mul_zero] at m;omega
  . intro n1 h1 n2 r h0;simp only[mf] at h1 r;rw[<-Nat.div_mul_cancel h1.2,<-Nat.div_mul_cancel r.2,h0]
  . intro k o;simp only[mo] at o;refine⟨d*k,?_,Nat.mul_div_cancel_left k e⟩;simp only[mf,mo];refine⟨⟨Nat.mul_pos e o.1,?_⟩,dvd_mul_right d k⟩;exact (Nat.mul_le_mul_left d o.2).trans (Nat.mul_div_le A d)
 have h3:Io 0 B=Io 0 A∪Io A B:=(by ext n;simp only[mo,mUn];omega);have h4:Disjoint (Io 0 A) (Io A B):=(by rw[dLf];intro n ha hb;simp only[mo] at ha hb;omega);have h5:((Io 0 B).filter (fun n=>d∣n)).card =((Io 0 A).filter (fun n=>d∣n)).card +((Io A B).filter (fun n=>d∣n)).card:=(by rw[h3,Finset.filter_union,Finset.card_union_of_disjoint (h4.mono (fs _ _) (fs _ _))]);omega
lemma uy (A B d:J) (o:A<=B) (hd:1<=d) : ((B-A:J):V)/(d:V)-1<=((B/d-A/d:J):V) /\ ((B/d-A/d:J):V)<=((B-A:J):V)/(d:V)+1:=by
 have e:(0:V)<(d:V):=(by positivity);have m:A/d<=B/d:=Nat.div_le_div_right o;rw[cSb m,cSb o];have h:0<d:=(by omega);have h0:(B/d:J)*d<=B:=Nat.div_mul_le_self B d;have r:B<(B/d+1)*d:=(by linarith[Nat.lt_div_mul_add (a:=B) h]);have h2:(A/d:J)*d<=A:=Nat.div_mul_le_self A d;have h1:A<(A/d+1)*d:=(by linarith[Nat.lt_div_mul_add (a:=A) h]);have h4:((B/d:J):V)*(d:V)<=(B:V):=(by exact_mod_cast h0);have h3:(B:V)<(((B/d:J):V)+1)*(d:V):=(by exact_mod_cast r);have h6:((A/d:J):V)*(d:V)<=(A:V):=(by exact_mod_cast h2);have h5:(A:V)<(((A/d:J):V)+1)*(d:V):=(by exact_mod_cast h1);constructor
 . rw[sub_le_iff_le_add,dLv e];nlinarith
 . rw[<-sub_le_iff_le_add,lDv e];nlinarith
lemma w4 (P Q A B:J) (o:A<=B) (hQ:1<=Q) :
  let Pset:=(Io P Q).filter Pr
  let L:V:=∑ p∈Pset,(1:V)/(p:V)
  (((Io A B).filter (fun n=>∀ p∈Pset,¬ (p∣n))).card:V)*L^2 <=((B-A:J):V)*L+2*(Q:V)*L+2*(Q:V)^2:=by
 intro Pset L;let ω:J->V:=fun n=>((Pset.filter (fun p=>p∣n)).card:V)
 have h0:(((Io A B).filter (fun n=>∀ p∈Pset,¬ (p∣n))).card:V)*L^2 <=∑ n∈Io A B,(ω n-L)^2:=by
  calc
   (((Io A B).filter (fun n=>∀ p∈Pset,¬ (p∣n))).card:V)*L^2
     = ∑ _n∈(Io A B).filter (fun n=>∀ p∈Pset,¬ (p∣n)),L^2:=by simp
   _=∑ n∈(Io A B).filter (fun n=>∀ p∈Pset,¬ (p∣n)),(ω n-L)^2:=by
      refine sc rfl fun n hn=>?_;have h8:=(mf.mp hn).2;have h2:Pset.filter (fun p=>p∣n)=∅:=(by rw[Finset.filter_eq_empty_iff];exact h8);simp[ω,h2]
   _<=∑ n∈Io A B,(ω n-L)^2 :=ssn (fs _ _) fun _ _ _=>sq0 _
 have h1:∑ n∈Io A B,(ω n-L)^2 =(∑ n∈Io A B,(ω n)^2)-2*L*(∑ n∈Io A B,ω n) +((B-A:J):V)*L^2:=by
  have h9:((Io A B).card:V)=((B-A:J):V):=by simp
  calc
   ∑ n∈Io A B,(ω n-L)^2
     = ∑ n∈Io A B,((ω n)^2-2*L*ω n+L^2):=by refine sc rfl fun n _=>by ring
   _=(∑ n∈Io A B,(ω n)^2)-(∑ n∈Io A B,2*L*ω n) +(∑ _n∈Io A B,L^2):=by rw[sA,sS]
   _=_:=by rw[<-ms,sCn,nsmul_eq_mul,h9]
 have h6:(Pset.card:V)<=(Q:V):=by
  have a2:Pset⊆Ic 1 Q:=(by intro p h;simp only[Pset,mf,mo,mi] at h ⊢;exact⟨h.2.one_le,h.1.2⟩);exact_mod_cast (cl a2).trans (by simp)
 have h5:∑ n∈Io A B,ω n =∑ p∈Pset,((B/p-A/p:J):V):=by simp only[ω,Finset.card_eq_sum_ones,Nat.cast_sum,sF];rw[sC];refine sc rfl fun p h=>?_;have c4:1<=p:=(mf.mp h).2.one_le;simp only[Nat.cast_ite,c1n,c0];rw[<-sF,sCn,nsmul_eq_mul,mul_one,vt A B p o c4]
 have m:((B-A:J):V)*L-(Pset.card:V)<=∑ n∈Io A B,ω n /\∑ n∈Io A B,ω n<=((B-A:J):V)*L+(Pset.card:V):=by
  rw[h5];constructor
  . calc
     ((B-A:J):V)*L-(Pset.card:V)
       = ∑ p∈Pset,(((B-A:J):V)/(p:V)-1):=by rw[sS,sCn,nsmul_eq_mul,mul_one];simp only[L,ms,mul_one_div]
     _<=∑ p∈Pset,((B/p-A/p:J):V) :=sls fun p h =>
         (uy A B p o (mf.mp h).2.one_le).1
  . calc
     ∑ p∈Pset,((B/p-A/p:J):V)
       <= ∑ p∈Pset,(((B-A:J):V)/(p:V)+1) :=sls fun p h =>
         (uy A B p o (mf.mp h).2.one_le).2
     _=((B-A:J):V)*L+(Pset.card:V):=by rw[sA,sCn,nsmul_eq_mul,mul_one];simp only[L,ms,mul_one_div]
 have h4:∑ n∈Io A B,(ω n)^2 =∑ p∈Pset,∑ q∈Pset,((B/Nat.lcm p q-A/Nat.lcm p q:J):V):=by
  have c3:∀ n,(ω n)^2 =∑ p∈Pset,∑ q∈Pset,(if Nat.lcm p q∣n then (1:V) else 0):=by
   intro n;simp only[ω,sq,Finset.card_eq_sum_ones,Nat.cast_sum,sF];rw[sm];refine sc rfl fun p _=>?_;rw[ms];refine sc rfl fun q _=>?_;simp only[Nat.cast_ite,c1n,c0,Nat.lcm_dvd_iff]
   split_ifs <;> simp_all
  simp_rw[c3];rw[sC];refine sc rfl fun p h=>?_;rw[sC];refine sc rfl fun q r=>?_
  have e:1<=Nat.lcm p q :=Nat.pos_of_ne_zero (Nat.lcm_ne_zero (mf.mp h).2.ne_zero
    (mf.mp r).2.ne_zero)
  rw[<-sF,sCn,nsmul_eq_mul,mul_one,vt A B (Nat.lcm p q) o e]
 have h3:∑ n∈Io A B,(ω n)^2 <=((B-A:J):V)*L+((B-A:J):V)*L^2+(Pset.card:V)^2:=by
  rw[h4]
  calc
   ∑ p∈Pset,∑ q∈Pset,((B/Nat.lcm p q-A/Nat.lcm p q:J):V)
     <= ∑ p∈Pset,∑ q∈Pset,(((B-A:J):V)/(Nat.lcm p q:V)+1):=by
      refine sls fun p h=>sls fun q r=>?_
      have e:1<=Nat.lcm p q :=Nat.pos_of_ne_zero (Nat.lcm_ne_zero (mf.mp h).2.ne_zero
        (mf.mp r).2.ne_zero)
      exact (uy A B (Nat.lcm p q) o e).2
   _=(∑ p∈Pset,∑ q∈Pset,((B-A:J):V)/(Nat.lcm p q:V))+(Pset.card:V)^2:=by simp_rw[sA];simp[sq]
   _<=((B-A:J):V)*L+((B-A:J):V)*L^2+(Pset.card:V)^2:=by
      have h7:∀ p∈Pset,∀ q∈Pset,((B-A:J):V)/(Nat.lcm p q:V) <=(if p=q then ((B-A:J):V)/(p:V) else 0) +((B-A:J):V)/((p:V)*(q:V)):=by
       intro p h q r
       by_cases heq:p=q
       . subst heq;simp only[Nat.lcm_self,↓reduceIte]
         have:(0:V)<=((B-A:J):V)/((p:V)*(p:V)):=by positivity
         linarith
       . simp only[heq,↓reduceIte,zero_add];have c1:Nat.Coprime p q :=((Nat.coprime_primes (mf.mp h).2 (mf.mp r).2)).mpr heq;rw[c1.lcm_eq_mul,cMl]
      have a1:∑ p∈Pset,∑ q∈Pset,((B-A:J):V)/(Nat.lcm p q:V) <=((B-A:J):V)*L+((B-A:J):V)*L^2:=by
       calc
        ∑ p∈Pset,∑ q∈Pset,((B-A:J):V)/(Nat.lcm p q:V)
          <= ∑ p∈Pset,∑ q∈Pset,((if p=q then ((B-A:J):V)/(p:V) else 0) +((B-A:J):V)/((p:V)*(q:V))) :=sls fun p h=>sls fun q r=>h7 p h q r
        _=(∑ p∈Pset,∑ q∈Pset,if p=q then ((B-A:J):V)/(p:V) else 0) +∑ p∈Pset,∑ q∈Pset,((B-A:J):V)/((p:V)*(q:V)):=by simp_rw[sA]
        _=((B-A:J):V)*L+((B-A:J):V)*L^2:=by
           congr 1
           . simp only[L,ms,mul_one_div];refine sc rfl fun p h=>?_;simp[h]
           . simp only[L,sq,ms,sm];refine sc rfl fun p _=>sc rfl fun q _=>?_;ring
      linarith
 have c6:0<=L:=snn fun _ _=>by positivity
 have c5:(1:V)<=(Q:V):=(by exact_mod_cast hQ);have c2:(Pset.card:V)^2<=(Q:V)^2:=(by nlinarith);nlinarith[h0,h1,m.1,h3,h6,c2]
end S1
section S1a
open BigOperators
lemma ue {t x:V} (m:0<x) : HD (fun u:V=>Ce (-Ci*(t:I)*(l u:I))) ((-Ci*(t:I)/(x:I))*Ce (-Ci*(t:I)*(l x:I))) x:=by
 have e:HD (fun u:V=>(l u:I)) ((x:I)⁻¹) x:=by simpa[Complex.ofReal_inv] using (Real.hasDerivAt_log m.ne').ofReal_comp
 have h:HD (fun u:V=>-Ci*(t:I)*(l u:I))
   (-Ci*(t:I)*(x:I)⁻¹) x :=
  e.const_mul (-Ci*(t:I))
 simpa[dMi,mCm,mul_left_comm,mAs] using h.cexp
lemma v3 {t x:V} (e:0<x) : HD (fun u:V=>(u:I)⁻¹*Ce (-Ci*(t:I)*(l u:I))) ((-(1:I)-Ci*(t:I))/((x:I)^2) * Ce (-Ci*(t:I)*(l x:I))) x:=by
 have o:HD (fun u:V=>(u:I)⁻¹) (-((x:I)^2)⁻¹) x:=by have h1:HD (fun u:V=>(u:I)) 1 x:=Complex.ofRealCLM.hasDerivAt;have h2:=h1.inv (by exact_mod_cast e.ne');have m:-1/(x:I)^2=-((x:I)^2)⁻¹:=(by ring);exact m ▸ h2
 have r:=ue (t:=t) e;have h:=o.mul r;have h0:(x:I)≠0:=(by exact_mod_cast e.ne');have m:-((x:I)^2)⁻¹*Ce (-Ci*(t:I)*(l x:I)) +(x:I)⁻¹*((-Ci*(t:I)/(x:I)) *Ce (-Ci*(t:I)*(l x:I))) =(-(1:I)-Ci*(t:I))/((x:I)^2) *Ce (-Ci*(t:I)*(l x:I)):=(by field_simp[h0];ring);exact m ▸ h
lemma wu (r:V):‖Ce (Ci*(r:I))‖=1:=by rw[mCm,nE]
lemma vj (r:V):‖Ce (-Ci*(r:I))‖=1:=by
 have:-Ci*(r:I)=(((-r:V):I)*Ci):=by push_cast;ring
 rw[this,nE]
lemma uu {A B:J} {t:V} (hA:2<=A) (h3:A<=B) (ht:t≠0) : ‖∑ n∈Io A B, ((n:I)⁻¹*Ce (-Ci*(t:I)*(l n:I)))‖ <= 2/|t|+2*(1+|t|)/(A:V):=by
 set f:V->I:=fun u=>(u:I)⁻¹*Ce (-Ci*(t:I)*(l u:I))
 set F:V->I:=fun u =>
  Ce (-Ci*(t:I)*(l u:I))/(-Ci*(t:I))
 have d2:(-Ci*(t:I))≠0 :=mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
 have h5:∀ u∈Set.uIcc (A:V) (B:V),HD F (f u) u:=by
  intro u hu;rw[Set.uIcc_of_le (by exact_mod_cast h3)] at hu
  have o:0<u:=by
   have:(2:V)<=(A:V):=by exact_mod_cast hA
   linarith[hu.1]
  have h1:=(ue (t:=t) o).div_const (-Ci*(t:I))
  have c8:(-Ci*(t:I)/(u:I)) *Ce (-Ci*(t:I)*(l u:I))/(-Ci*(t:I))=f u:=by dsimp only[f];have e2:(u:I)≠0:=(by exact_mod_cast o.ne');have e3:(t:I)≠0:=Complex.ofReal_ne_zero.mpr ht;field_simp[d2,e2,e3]
  exact c8 ▸ h1
 have h:ContinuousOn f (SI (A:V) (B:V)):=by
  intro u hu
  have o:0<u:=by
   have:(2:V)<=(A:V):=by exact_mod_cast hA
   linarith[hu.1]
  exact (v3 (t:=t) o).continuousAt.continuousWithinAt
 have h6:∫ u in (A:V)..(B:V),f u=F (B:V)-F (A:V):=by refine intervalIntegral.integral_eq_sub_of_hasDerivAt h5 ?_;exact h.intervalIntegrable_of_Icc (by exact_mod_cast h3)
 have h0:‖∫ u in (A:V)..(B:V),f u‖<=2/|t|:=by
  rw[h6]
  have a1:∀ x:V,‖F x‖=1/|t|:=by
   intro x;simp only[F,norm_div,nMl,norm_neg,nCi,one_mul,cR,rNa]
   have:-Ci*(t:I)*(l x:I)=-Ci*((t*l x:V):I):=by push_cast;ring
   rw[this,vj]
  calc
   ‖F B-F A‖<=‖F B‖+‖F A‖:=nSb _ _
   _=1/|t|+1/|t|:=by rw[a1,a1]
   _=2/|t|:=by ring
 have h9:∫ u in (A:V)..(B:V),f u =∑ n∈Io A B,∫ u in ((n-1:J):V)..(n:V),f u:=by
  clear h5 h6 h0
  induction B,h3 using Nat.le_induction with
  | base=>simp
  | succ B h3 ih =>
   have c1:Io A (B+1)=insert (B+1) (Io A B):=(by ext x;simp only[mo,mIn];omega);have r:B+1∉Io A B:=(by simp only[mo];omega);rw[c1,sIn r];have a2:B+1-1=B:=(by omega);rw[a2];have h8:(B:V)<=((B+1:J):V):=(by exact_mod_cast Nat.le_succ B)
   have d0:IntervalIntegrable f MeasureTheory.volume (A:V) (B:V) :=(h.mono (Set.Icc_subset_Icc_right h8)).intervalIntegrable_of_Icc
     (by exact_mod_cast h3)
   have c9:IntervalIntegrable f MeasureTheory.volume (B:V) ((B+1:J):V) :=(h.mono (Set.Icc_subset_Icc_left (by exact_mod_cast h3))).intervalIntegrable_of_Icc
     h8
   rw[<-ih (h.mono (Set.Icc_subset_Icc_right h8))];exact (iA d0 c9).symm.trans (add_comm _ _)
 have d5:∀ n∈Io A B,‖f (n:V) - ∫ u in ((n-1:J):V)..(n:V),f u‖ <=(1+|t|)/(((n-1:J):V)^2):=by
  intro n hn;simp only[mo] at hn;have h4:A<=n-1:=(by omega)
  have e:(0:V)<((n-1:J):V):=by
   have:2<=n-1:=by omega
   positivity
  have m:(n:V)-((n-1:J):V)=1:=by rw[cSb (by omega:1<=n),c1n];ring
  have d1:f (n:V)=∫ _u in ((n-1:J):V)..(n:V),f (n:V):=by rw[intervalIntegral.integral_const,m,one_smul]
  have c3:f (n:V) - ∫ u in ((n-1:J):V)..(n:V),f u =∫ u in ((n-1:J):V)..(n:V),(f (n:V)-f u):=by
   conv_lhs=>rw[d1]
   rw[<-intervalIntegral.integral_sub intervalIntegrable_const]
   exact (h.mono (sIs (by exact_mod_cast h4)
    (by exact_mod_cast hn.2))).intervalIntegrable_of_Icc (by exact_mod_cast (by omega:n-1<=n))
  rw[c3]
  have h7:((n-1:J):V)<=(n:V):=by exact_mod_cast (by omega:n-1<=n)
  calc
   ‖∫ u in ((n-1:J):V)..(n:V),(f (n:V)-f u)‖
     <= ∫ u in ((n-1:J):V)..(n:V),‖f (n:V)-f u‖ :=intervalIntegral.norm_integral_le_integral_norm h7
   _<=∫ _u in ((n-1:J):V)..(n:V),(1+|t|)/(((n-1:J):V)^2):=by
      refine iMo h7 ?_ intervalIntegrable_const ?_
      . exact (continuousOn_const.sub (h.mono (sIs
         (by exact_mod_cast h4) (by exact_mod_cast hn.2)))).norm.intervalIntegrable_of_Icc h7
      . intro u hu;have c4:∀ x∈SI u (n:V),HD f ((-(1:I)-Ci*(t:I))/((x:I)^2) *Ce (-Ci*(t:I)*(l x:I))) x:=(by intro x hx;have c7:0<x:=ltL e (hu.1.trans hx.1);exact v3 (t:=t) c7)
        have e4:∀ x∈SI u (n:V),‖(-(1:I)-Ci*(t:I))/((x:I)^2) *Ce (-Ci*(t:I)*(l x:I))‖ <=(1+|t|)/(((n-1:J):V)^2):=by
         intro x hx;have d4:((n-1:J):V)<=x:=hu.1.trans hx.1
         have d7:‖Ce (-Ci*(t:I)*(l x:I))‖=1:=by
          have:-Ci*(t:I)*(l x:I) =-Ci*((t*l x:V):I):=by push_cast;ring
          rw[this,vj]
         rw[nMl,d7,mul_one,norm_div,nPw,cR,rNa,aPs (ltL e d4)]
         have e6:‖-(1:I)-Ci*(t:I)‖<=1+|t|:=by
          calc
           ‖-(1:I)-Ci*(t:I)‖
             <= ‖-(1:I)‖+‖Ci*(t:I)‖:=nSb _ _
           _=1+|t|:=by simp[cR]
         calc
          ‖-(1:I)-Ci*(t:I)‖/x^2
            <= (1+|t|)/x^2:=by gcongr
          _<=(1+|t|)/(((n-1:J):V)^2):=by gcongr
        have d9:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
         (f:=f) (s:=SI u (n:V))
         (fun x hx=>(c4 x hx).hasDerivWithinAt)
         e4 (convex_Icc u (n:V)) ⟨le_rfl,hu.2⟩ ⟨hu.2,le_rfl⟩
        have e5:‖(n:V)-u‖<=1:=by rw[rNa,aN (by linarith[hu.2])];linarith[hu.1,m]
        calc
         ‖f (n:V)-f u‖<=((1+|t|)/(((n-1:J):V)^2))*‖(n:V)-u‖:=d9
         _<=((1+|t|)/(((n-1:J):V)^2))*1:=by gcongr
         _=(1+|t|)/(((n-1:J):V)^2):=mul_one _
   _=(1+|t|)/(((n-1:J):V)^2):=by rw[intervalIntegral.integral_const,m,smul_eq_mul,one_mul]
 have e1:∑ n∈Io A B,(1:V)/(((n-1:J):V)^2)<=2/(A:V):=by
  have d6:∀ n∈Io A B,(1:V)/(((n-1:J):V)^2) <=(1:V)/(((n-2:J):V))-(1:V)/(((n-1:J):V)):=by
   intro n hn;simp only[mo] at hn;have h2:1<=n-2:=(by omega);have c5:(0:V)<((n-2:J):V):=(by exact_mod_cast h2)
   have e:(0:V)<((n-1:J):V):=by
    have:2<=n-1:=by omega
    exact_mod_cast (by omega:0<n-1)
   have c4:((n-1:J):V)-((n-2:J):V)=1:=by
    have:n-1=n-2+1:=by omega
    rw[this];push_cast;ring
   have a2:(1:V)/((n-2:J):V)-(1:V)/((n-1:J):V) =1/(((n-2:J):V)*((n-1:J):V)):=(by field_simp[c5.ne',e.ne'];linarith);rw[a2];rw[one_div_le_one_div (by positivity) (by positivity)];nlinarith
  calc
   ∑ n∈Io A B,(1:V)/(((n-1:J):V)^2)
     <= ∑ n∈Io A B,((1:V)/(((n-2:J):V))-(1:V)/(((n-1:J):V))) :=sls d6
   _<=(1:V)/(((A-1:J):V)):=by
      have c2:∀ M:J,A<=M ->∑ n∈Io A M,((1:V)/(((n-2:J):V))-(1:V)/(((n-1:J):V))) =(1:V)/(((A-1:J):V))-(1:V)/(((M-1:J):V)):=by
       intro M d8
       induction M,d8 using Nat.le_induction with
       | base=>simp
       | succ M d8 ih =>
        have c1:Io A (M+1)=insert (M+1) (Io A M):=(by ext x;simp only[mo,mIn];omega);have r:M+1∉Io A M:=(by simp only[mo];omega);rw[c1,sIn r,ih];have h1:M+1-2=M-1:=(by omega);have h2:M+1-1=M:=(by omega);rw[h1];ring
      rw[c2 B h3]
      have:(0:V)<=(1:V)/(((B-1:J):V)):=by positivity
      linarith
   _<=2/(A:V):=by
      have e7:(A:V)<=2*((A-1:J):V):=by
       have:A<=2*(A-1):=by omega
       exact_mod_cast this
      have c6:(0:V)<((A-1:J):V):=by
       have:1<=A-1:=by omega
       exact_mod_cast this
      have d3:(0:V)<(A:V):=(by positivity);rw[div_le_div_iff₀ c6 d3];linarith
 have e0:‖(∑ n∈Io A B,f (n:V)) - ∫ u in (A:V)..(B:V),f u‖ <=2*(1+|t|)/(A:V):=by
  rw[h9,<-sS]
  calc
   ‖∑ n∈Io A B,(f (n:V) - ∫ u in ((n-1:J):V)..(n:V),f u)‖
     <= ∑ n∈Io A B,‖f (n:V) - ∫ u in ((n-1:J):V)..(n:V),f u‖ :=nSm _ _
   _<=∑ n∈Io A B,(1+|t|)/(((n-1:J):V)^2):=sls d5
   _=(1+|t|)*∑ n∈Io A B,(1:V)/(((n-1:J):V)^2):=by rw[ms];refine sc rfl fun n _=>by ring
   _<=(1+|t|)*(2/(A:V)):=by gcongr
   _=2*(1+|t|)/(A:V):=by ring
 calc
  ‖∑ n∈Io A B,f (n:V)‖
    = ‖((∑ n∈Io A B,f (n:V)) - ∫ u in (A:V)..(B:V),f u) +∫ u in (A:V)..(B:V),f u‖:=by ring_nf
  _<=‖(∑ n∈Io A B,f (n:V)) - ∫ u in (A:V)..(B:V),f u‖ +‖∫ u in (A:V)..(B:V),f u‖:=nAd _ _
  _<=2*(1+|t|)/(A:V)+2/|t|:=aLa e0 h0
  _=2/|t|+2*(1+|t|)/(A:V):=add_comm _ _
def us (x:V):V:=10*x^3-15*x^4+6*x^5
def ul (x:V):V:=30*x^2-60*x^3+30*x^4
def qj (x:V):V:=60*x-180*x^2+120*x^3
lemma yj (x:V):HD us (ul x) x:=by
 have m:=((hasDerivAt_pow 3 x).const_mul (10:V)).sub
  ((hasDerivAt_pow 4 x).const_mul (15:V))
 have e:=m.add ((hasDerivAt_pow 5 x).const_mul (6:V));have h:10*((3:J)*x^(3-1))-15*((4:J)*x^(4-1)) +6*((5:J)*x^(5-1))=ul x:=(by unfold ul;norm_num;ring);rw[<-h];exact e
lemma ye (x:V):HD ul (qj x) x:=by
 have m:=((hasDerivAt_pow 2 x).const_mul (30:V)).sub
  ((hasDerivAt_pow 3 x).const_mul (60:V))
 have e:=m.add ((hasDerivAt_pow 4 x).const_mul (30:V));have h:30*((2:J)*x^(2-1))-60*((3:J)*x^(3-1)) +30*((4:J)*x^(4-1))=qj x:=(by unfold qj;norm_num;ring);rw[<-h];exact e
noncomputable def qy (x:V):V:=if x<=0 then 0 else if x<=1 then us x else 1
noncomputable def qi (x:V):V:=if x<=0 then 0 else if x<=1 then ul x else 0
noncomputable def qq (x:V):V:=if x<=0 then 0 else if x<=1 then qj x else 0
lemma qt (x:V):0<=qy x:=by
 unfold qy us
 split_ifs with h1 h2
 . exact le_rfl
 . have e:0<=x:=by linarith
   have h:10*x^3-15*x^4+6*x^5 =x^3*(6*(x-1)^2-3*x+4):=(by ring);rw[h]
   have:0<=6*(x-1)^2-3*x+4:=by nlinarith
   positivity
 . norm_num
lemma v1 (x:V):qy x<=1:=by
 unfold qy us
 split_ifs with h1 h2
 . norm_num
 . have m:0<=x:=by linarith
   have e:1-(10*x^3-15*x^4+6*x^5) =(1-x)^3*(6*x^2+3*x+1):=by ring
   have h:0<=(1-x)^3*(6*x^2+3*x+1):=by
    have:0<=1-x:=by linarith
    have:0<=6*x^2+3*x+1:=by nlinarith
    positivity
   linarith
 . exact le_rfl
lemma vl (x:V):|qi x|<=30:=by
 unfold qi ul
 split_ifs with h1 h2
 . simp
 . have h:30*x^2-60*x^3+30*x^4=30*x^2*(1-x)^2:=by ring
   rw[h,aN (by positivity)];have r:0<=x:=(by linarith);have o:x<=1:=h2;have m:x^2<=1:=(by nlinarith);have e:(1-x)^2<=1:=(by nlinarith);nlinarith
 . simp
lemma yl (x:V):|qq x|<=360:=by
 unfold qq qj
 split_ifs with h1 h2
 . simp
 . have o:0<=x:=by linarith
   have m:x<=1:=h2;have e:x^2<=1:=(by nlinarith);have h:x^3<=1:=(by nlinarith);rw[aLb];constructor <;> nlinarith
 . simp
lemma ud {g g':V->V} (o:∀ x,HD g (g' x) x) (h4:g 0=0) (h0:g' 0=0) (m:g' 1=0) (c:V) (hc:g 1=c) : ∀ x:V,HD (fun u=>if u<=0 then 0 else if u<=1 then g u else c) (if x<=0 then 0 else if x<=1 then g' x else 0) x:=by
 intro x;set F:V->V:=fun u=>if u<=0 then 0 else if u<=1 then g u else c
 rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
 . have h3:x<=0:=hxlt.le;rw[if_pos h3];refine (hasDerivAt_const x (0:V)).congr_of_eventuallyEq ?_
   filter_upwards [eventually_lt_nhds hxlt] with u hu
   simp[F,hu.le]
 . simp only[le_refl,↓reduceIte];rw[hasDerivAt_iff_tendsto_slope_zero];have h6:F 0=0:=(by simp[F]);have h:=hasDerivAt_iff_tendsto_slope_zero.mp (o 0);rw[h4,h0] at h;rw[Metric.tendsto_nhds] at h ⊢;intro ε e
   filter_upwards [h ε e,nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num:(0:V)<1))] with t ht ht1
   simp only[F,h6,zero_add,sub_zero,smul_eq_mul] at ht ⊢
   split_ifs with h1 h2
   . simpa using e
   . exact ht
   . linarith
 . rcases lt_trichotomy x 1 with hxlt1 | rfl | hxgt1
   . rw[if_neg (not_le.mpr hxgt),if_pos hxlt1.le];refine (o x).congr_of_eventuallyEq ?_
     filter_upwards [eventually_gt_nhds hxgt,eventually_lt_nhds hxlt1] with u hu0 hu1
     simp[F,not_le.mpr hu0,hu1.le]
   . simp only[show ¬((1:V)<=0) by norm_num,le_refl,↓reduceIte,m]
     rw[hasDerivAt_iff_tendsto_slope_zero];have h5:F 1=c:=(by simp[F,hc]);have h:=hasDerivAt_iff_tendsto_slope_zero.mp (o 1);rw[hc,m] at h;rw[Metric.tendsto_nhds] at h ⊢;intro ε e
     filter_upwards [h ε e,nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num:(-1:V)<0))] with t ht ht_gt
     simp only[F,h5,smul_eq_mul] at ht ⊢;have r:¬(1+t<=0):=(by linarith);rw[if_neg r]
     split_ifs with hle
     . exact ht
     . simpa using e
   . rw[if_neg (by linarith),if_neg (not_le.mpr hxgt1)];refine (hasDerivAt_const x c).congr_of_eventuallyEq ?_
     filter_upwards [eventually_gt_nhds hxgt1] with u hu
     simp[F,not_le.mpr (by linarith:0<u),not_le.mpr hu]
lemma ui (x:V):HD qy (qi x) x :=ud yj
  (by unfold us;norm_num) (by unfold ul;norm_num)
  (by unfold ul;norm_num) 1
  (by unfold us;norm_num) x
lemma vc (x:V):HD qi (qq x) x :=ud ye
  (by unfold ul;norm_num) (by unfold qj;norm_num)
  (by unfold qj;norm_num) 0
  (by unfold ul;norm_num) x
lemma z3:Ct qq:=by
 have h0:qj 0=0:=(by unfold qj;norm_num);have h1:qj 1=0:=(by unfold qj;norm_num);rw[continuous_iff_continuousAt];intro x
 rcases lt_trichotomy x 0 with hx | rfl | hx
 . refine (continuousAt_const (y:=(0:V))).congr ?_
   filter_upwards [eventually_lt_nhds hx] with u hu
   simp[qq,hu.le]
 . rw[Metric.continuousAt_iff];intro ε e;have m:ContinuousAt qj 0:=(by unfold qj;fun_prop);obtain⟨δ,o,h⟩:=Metric.continuousAt_iff.mp m ε e;refine⟨min δ 1,ltM o one_pos,fun u hu=>?_⟩;simp only[qq,le_refl,↓reduceIte]
   split_ifs with h1' h2'
   . simpa using e
   . rw[<-h0];exact h (ltL hu (mnL _ _))
   . have:u<1:=by
      have:=ltL hu (mnR _ _);rw[Real.dist_eq,sub_zero] at this;linarith[(abs_lt.mp this).2]
     linarith
 . rcases lt_trichotomy x 1 with hx1 | rfl | hx1
   . have m:ContinuousAt qj x:=by unfold qj;fun_prop
     refine m.congr ?_
     filter_upwards [eventually_gt_nhds hx,eventually_lt_nhds hx1] with u r hu1
     simp[qq,not_le.mpr r,hu1.le]
   . rw[Metric.continuousAt_iff];intro ε e;have m:ContinuousAt qj 1:=(by unfold qj;fun_prop);obtain⟨δ,o,h⟩:=Metric.continuousAt_iff.mp m ε e;refine⟨min δ 1,ltM o one_pos,fun u hu=>?_⟩
     simp only[qq,show ¬((1:V)<=0) by norm_num,le_refl,↓reduceIte,h1]
     have r:0<u:=(by have:=ltL hu (mnR _ _);rw[Real.dist_eq] at this;linarith[(abs_lt.mp this).1]);rw[if_neg (not_le.mpr r)]
     split_ifs with hle
     . rw[<-h1];exact h (ltL hu (mnL _ _))
     . simpa using e
   . refine (continuousAt_const (y:=(0:V))).congr ?_
     filter_upwards [eventually_gt_nhds hx1] with u hu
     simp[qq,not_le.mpr (by linarith:0<u),not_le.mpr hu]
noncomputable def qh (x:V):V:=qy (2*x-1)*qy (5-x)
noncomputable def qg (x:V):V:=2*qi (2*x-1)*qy (5-x)-qy (2*x-1)*qi (5-x)
noncomputable def qf (x:V):V :=4*qq (2*x-1)*qy (5-x)-4*qi (2*x-1)*qi (5-x) +qy (2*x-1)*qq (5-x)
lemma yu (x:V):0<=qh x :=mNn (qt _) (qt _)
lemma yv (x:V):qh x<=1:=by
 unfold qh
 calc
  qy (2*x-1)*qy (5-x)<=1*1 :=mLm (v1 _) (v1 _) (qt _) zero_le_one
  _=1:=one_mul 1
lemma wl {x:V} (h1:1<=x) (h4:x<=4):qh x=1:=by
 unfold qh qy;have ha:¬(2*x-1<=0):=(by linarith)
 have hb:¬(2*x-1<=1)\/2*x-1=1:=by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  . right;norm_num
  . left;linarith
 have r:¬(5-x<=0):=by linarith
 have o:¬(5-x<=1)\/5-x=1:=by
  rcases eq_or_lt_of_le h4 with rfl | hlt
  . right;norm_num
  . left;linarith
 have m:(if 2*x-1<=0 then 0 else if 2*x-1<=1 then us (2*x-1) else 1)=1:=by
  rw[if_neg ha]
  rcases hb with h | h
  . rw[if_neg h]
  . rw[h,if_pos le_rfl];unfold us;norm_num
 have e:(if 5-x<=0 then 0 else if 5-x<=1 then us (5-x) else 1)=1:=by
  rw[if_neg r]
  rcases o with h | h
  . rw[if_neg h]
  . rw[h,if_pos le_rfl];unfold us;norm_num
 rw[m,e,mul_one]
lemma qs {x:V} (h:x<=1/2):qh x=0:=by unfold qh qy;rw[if_pos (by linarith),zero_mul]
lemma u6 {x:V} (h:5<=x):qh x=0:=by unfold qh qy;rw[if_pos (by linarith:5-x<=0),mul_zero]
lemma w9 {x:V} (h:x<=1/2):qg x=0:=by simp[qg,qy,qi,show 2*x-1<=0 by linarith]
lemma wa {x:V} (h:5<=x):qg x=0:=by simp[qg,qy,qi,show 5-x<=0 by linarith]
lemma ub (x:V):HD qh (qg x) x:=by
 have m:HD (fun u:V=>2*u-1) 2 x:=(by have h:HD (fun u:V=>2*u-1) (2*1) x :=((hasDerivAt_id x).const_mul (2:V)).sub_const (1:V);rwa[mul_one] at h);have e:HD (fun u:V=>5-u) (-1) x:=(by have h:HD (fun u:V=>5-u) (0-1) x :=(hasDerivAt_const x (5:V)).sub (hasDerivAt_id x);rwa[zero_sub] at h);have h1:HD (fun u:V=>qy (2*u-1)) (qi (2*x-1)*2) x:=(by change HD (qy ∘ fun u:V=>2*u-1) (qi (2*x-1)*2) x;exact (ui (2*x-1)).comp x m);have r:HD (fun u:V=>qy (5-u)) (qi (5-x)*(-1)) x:=(by change HD (qy ∘ fun u:V=>5-u) (qi (5-x)*(-1)) x;exact (ui (5-x)).comp x e)
 have o:qi (2*x-1)*2*qy (5-x)+qy (2*x-1)*(qi (5-x)*(-1))=qg x:=(by unfold qg;ring);rw[<-o];exact h1.mul r
lemma v7 (x:V):HD qg (qf x) x:=by
 have m:HD (fun u:V=>2*u-1) 2 x:=(by have h:HD (fun u:V=>2*u-1) (2*1) x :=((hasDerivAt_id x).const_mul (2:V)).sub_const (1:V);rwa[mul_one] at h);have e:HD (fun u:V=>5-u) (-1) x:=(by have h:HD (fun u:V=>5-u) (0-1) x :=(hasDerivAt_const x (5:V)).sub (hasDerivAt_id x);rwa[zero_sub] at h);have h1:HD (fun u:V=>qy (2*u-1)) (qi (2*x-1)*2) x:=(by change HD (qy ∘ fun u:V=>2*u-1) (qi (2*x-1)*2) x;exact (ui (2*x-1)).comp x m);have h0:HD (fun u:V=>qy (5-u)) (qi (5-x)*(-1)) x:=(by change HD (qy ∘ fun u:V=>5-u) (qi (5-x)*(-1)) x;exact (ui (5-x)).comp x e)
 have r:HD (fun u:V=>qi (2*u-1)) (qq (2*x-1)*2) x:=(by change HD (qi ∘ fun u:V=>2*u-1) (qq (2*x-1)*2) x;exact (vc (2*x-1)).comp x m);have o:HD (fun u:V=>qi (5-u)) (qq (5-x)*(-1)) x:=(by change HD (qi ∘ fun u:V=>5-u) (qq (5-x)*(-1)) x;exact (vc (5-x)).comp x e);have hA:=(r.const_mul 2).mul h0;have hB:=h1.mul o
 have hd:2*(qq (2*x-1)*2)*qy (5-x)+2*qi (2*x-1)*(qi (5-x)*-1) -
   (qi (2*x-1)*2*qi (5-x)+qy (2*x-1)*(qq (5-x)*-1))=qf x:=by
  unfold qf;ring
 rw[<-hd];exact hA.sub hB
lemma vs:Ct qf:=by unfold qf;have m:Ct qy:=continuous_iff_continuousAt.mpr fun x=>(ui x).continuousAt;have e:Ct qi:=continuous_iff_continuousAt.mpr fun x=>(vc x).continuousAt;have h:Ct qq:=z3;fun_prop
lemma ym (x:V):|qg x|<=90:=by
 unfold qg
 have e:|2*qi (2*x-1)*qy (5-x)|<=60:=by rw[aMl,aMl,aN (by norm_num:(0:V)<=2),aN (qt _)];have:=vl (2*x-1);have:=v1 (5-x);nlinarith[abs_nonneg (qi (2*x-1)),qt (5-x)]
 have h:|qy (2*x-1)*qi (5-x)|<=30:=by rw[aMl,aN (qt _)];have:=v1 (2*x-1);have:=vl (5-x);nlinarith[abs_nonneg (qi (5-x)),qt (2*x-1)]
 calc
  |2*qi (2*x-1)*qy (5-x)-qy (2*x-1)*qi (5-x)|
    <= |2*qi (2*x-1)*qy (5-x)|+|qy (2*x-1)*qi (5-x)| :=abs_sub _ _
  _<=60+30:=aLa e h
  _=90:=by norm_num
lemma y8 (x:V):|qf x|<=5400:=by
 unfold qf
 have m:|4*qq (2*x-1)*qy (5-x)|<=1440:=by rw[aMl,aMl,aN (by norm_num:(0:V)<=4),aN (qt _)];have:=yl (2*x-1);have:=v1 (5-x);nlinarith[abs_nonneg (qq (2*x-1)),qt (5-x)]
 have e:|4*qi (2*x-1)*qi (5-x)|<=3600:=by rw[aMl,aMl,aN (by norm_num:(0:V)<=4)];have:=vl (2*x-1);have:=vl (5-x);nlinarith[abs_nonneg (qi (2*x-1)),abs_nonneg (qi (5-x))]
 have h:|qy (2*x-1)*qq (5-x)|<=360:=by rw[aMl,aN (qt _)];have:=v1 (2*x-1);have:=yl (5-x);nlinarith[abs_nonneg (qq (5-x)),qt (2*x-1)]
 calc
  |4*qq (2*x-1)*qy (5-x)-4*qi (2*x-1)*qi (5-x) +qy (2*x-1)*qq (5-x)|
    <= |4*qq (2*x-1)*qy (5-x)-4*qi (2*x-1)*qi (5-x)| +|qy (2*x-1)*qq (5-x)|:=abs_add_le _ _
  _<=(|4*qq (2*x-1)*qy (5-x)|+|4*qi (2*x-1)*qi (5-x)|) +|qy (2*x-1)*qq (5-x)|:=by gcongr;exact abs_sub _ _
  _<=1440+3600+360:=by linarith
  _=5400:=by norm_num
lemma y9 {g g' e:V->I} {a:V} (hg:∀ x∈SI a (a+1),HD g (g' x) x) (c1:∀ x∈SI a (a+1),HD g' (e x) x) (h6:ContinuousOn e (SI a (a+1))) : ‖(g a+g (a+1))/2 - ∫ u in a..(a+1),g u‖ <= (1/8:V)*∫ u in a..(a+1),‖e u‖:=by
 set m:V->I:=fun u=>((u-a:V):I)*(((a+1-u:V):I));set h:V->I:=fun u=>(((2*a+1-2*u:V):I))
 have h4:∀ x∈Set.uIcc a (a+1),HD m (h x) x:=by intro x _;have h1:HD (fun u:V=>((u-a:V):I)) 1 x:=(by simpa using ((hasDerivAt_id x).sub_const a).ofReal_comp);have h2:HD (fun u:V=>((a+1-u:V):I)) (-1) x:=(by simpa using ((hasDerivAt_const x (a+1)).sub (hasDerivAt_id x)).ofReal_comp);have hd:(1:I)*((a+1-x:V):I)+((x-a:V):I)*(-1:I)=h x:=(by dsimp only[h];push_cast;ring);exact hd ▸ h1.mul h2
 have h0:∀ x∈Set.uIcc a (a+1),HD h (-2) x:=(by intro x _;have hr:HD (fun u:V=>2*a+1-2*u) (0-2*1) x :=(hasDerivAt_const x (2*a+1)).sub ((hasDerivAt_id x).const_mul 2);rw[mul_one,zero_sub] at hr;simpa[h] using hr.ofReal_comp);have o:a<=a+1:=(by linarith);have c5:ContinuousOn g (SI a (a+1)) :=fun x hx=>(hg x hx).continuousAt.continuousWithinAt;have h8:ContinuousOn g' (SI a (a+1)) :=fun x hx=>(c1 x hx).continuousAt.continuousWithinAt;have h7:ContinuousOn m (SI a (a+1)):=(by unfold m;fun_prop);have h5:ContinuousOn h (SI a (a+1)):=(by unfold h;fun_prop)
 have h9:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
  (u:=m) (v:=g') (u':=h) (v':=e) (a:=a) (b:=a+1)
  h4
  (fun x hx=>c1 x (Set.uIcc_of_le o ▸ hx))
  (h5.intervalIntegrable_of_Icc o)
  (h6.intervalIntegrable_of_Icc o)
 have r:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
  (u:=h) (v:=g) (u':=fun _=>(-2:I)) (v':=g') (a:=a) (b:=a+1)
  h0
  (fun x hx=>hg x (Set.uIcc_of_le o ▸ hx))
  intervalIntegrable_const
  (h8.intervalIntegrable_of_Icc o)
 have c4:m a=0:=(by simp[m]);have c3:m (a+1)=0:=(by simp[m]);have a2:h a=1:=(by simp only[h];push_cast;ring);have a1:h (a+1)=-1:=(by simp only[h];push_cast;ring);rw[c4,c3,zero_mul,zero_mul,sub_self,zero_sub] at h9;rw[a2,a1,neg_one_mul,one_mul] at r;have h3:∫ x in a..(a+1),(-2:I)*g x=(-2:I)*∫ x in a..(a+1),g x :=iIm (-2:I) g;rw[h3] at r
 have c6:(g a+g (a+1))/2 - ∫ u in a..(a+1),g u =(1/2:I)*∫ u in a..(a+1),m u*e u:=by have h1:∫ x in a..(a+1),m x*e x=-(-g (a+1)-g a-(-2)*∫ x in a..(a+1),g x):=(by rw[h9,r]);rw[h1];ring
 rw[c6,nMl,show ‖(1/2:I)‖=(1/2:V) by norm_num]
 have c2:‖∫ u in a..(a+1),m u*e u‖<=(1/4:V)*∫ u in a..(a+1),‖e u‖:=by
  calc
   ‖∫ u in a..(a+1),m u*e u‖
     <= ∫ u in a..(a+1),‖m u*e u‖:=intervalIntegral.norm_integral_le_integral_norm o
   _<=∫ u in a..(a+1),(1/4:V)*‖e u‖:=by
      refine iMo o
       ((h7.mul h6).norm.intervalIntegrable_of_Icc o)
       ((h6.norm.intervalIntegrable_of_Icc o).const_mul (1/4:V))
       fun u hu=>?_
      rw[nMl]
      have c7:‖m u‖<=1/4:=by simp only[m,nMl,cR,rNa];rw[aN (by linarith[hu.1]),aN (by linarith[hu.2])];nlinarith[sq0 (u-a - 1/2)]
      gcongr
   _=(1/4:V)*∫ u in a..(a+1),‖e u‖:=iIm _ _
 linarith
lemma vu {N:J} {t:V} (hN:4<=N) (ht:t≠0) : ‖∑ n∈Ic 1 (5*N), (qh ((n:V)/(N:V)):I)*Ce (Ci*(t:I)*(l n:I))‖ <= 1000000*((N:V)/t^2+(1+t^2)/(N:V)):=by
 have e:(0:V)<(N:V):=by positivity
 set g:V->I:=fun u =>
  if u<=(N:V)/2 then 0
  else (qh (u/(N:V)):I)*Ce (Ci*(t:I)*(l u:I))
 set A:J:=N/2
 have n4:(A:V)<=(N:V)/2:=by
  have:2*A<=N:=Nat.mul_div_le N 2
  have:(2*A:V)<=(N:V):=by exact_mod_cast this
  linarith
 have g5:(N:V)/4<=(A:V):=by
  have:2*(N/2)+1>=N:=by omega
  have h4:4<=N:=hN
  have:N<=4*A:=by omega
  have:(N:V)<=4*(A:V):=by exact_mod_cast this
  linarith
 have h5:(0:V)<(A:V):=by linarith
 set h:V->I:=fun u =>
  (qh (u/(N:V)):I)*Ce (Ci*(t:I)*(l u:I))
 set h':V->I:=fun u =>
  ((qg (u/(N:V))/(N:V):I) +(qh (u/(N:V)):I)*(Ci*(t:I)/(u:I))) *Ce (Ci*(t:I)*(l u:I))
 set c3:V->I:=fun u =>
  (((qf (u/(N:V))/((N:V)^2):I) +2*(qg (u/(N:V))/(N:V):I)*(Ci*(t:I)/(u:I)) +(qh (u/(N:V)):I) *((Ci*(t:I)*(Ci*(t:I)-1))/((u:I)^2))) *Ce (Ci*(t:I)*(l u:I)))
 have o:∀ u:V,0<u ->HD (fun x:V=>Ce (Ci*(t:I)*(l x:I)))
    ((Ci*(t:I)/(u:I))*Ce (Ci*(t:I)*(l u:I))) u:=by
  intro u r;have k0:HD (fun x:V=>(l x:I)) ((u:I)⁻¹) u:=(by simpa[Complex.ofReal_inv] using (Real.hasDerivAt_log r.ne').ofReal_comp)
  simpa[dMi,mCm,mul_left_comm,mAs] using
   (k0.const_mul (Ci*(t:I))).cexp
 have c4:∀ u:V,HD (fun x:V=>x/(N:V)) ((N:V)⁻¹) u:=by intro u;simpa[dMi] using (hasDerivAt_id u).div_const (N:V)
 have h6:∀ u:V,HD (fun x:V=>(qh (x/(N:V)):I))
   ((qg (u/(N:V)):I)/(N:I)) u:=by
  intro u;have h1:HD (fun x:V=>qh (x/(N:V))) (qg (u/(N:V))*(N:V)⁻¹) u:=(by change HD (qh ∘ fun x:V=>x/(N:V)) (qg (u/(N:V))*(N:V)⁻¹) u;exact (ub (u/(N:V))).comp u (c4 u));simpa[dMi] using h1.ofReal_comp
 have c1:∀ u:V,HD (fun x:V=>(qg (x/(N:V)):I)/(N:I))
   ((qf (u/(N:V)):I)/((N:I)^2)) u:=by
  intro u;have f3:(N:I)≠0:=(by exact_mod_cast e.ne');have h1:HD (fun x:V=>qg (x/(N:V))) (qf (u/(N:V))*(N:V)⁻¹) u:=(by change HD (qg ∘ fun x:V=>x/(N:V)) (qf (u/(N:V))*(N:V)⁻¹) u;exact (v7 (u/(N:V))).comp u (c4 u));have h2:=h1.ofReal_comp.div_const (N:I);have hd:((qf (u/(N:V))*(N:V)⁻¹:V):I)/(N:I) =(qf (u/(N:V)):I)/((N:I)^2):=(by push_cast;field_simp[f3]);exact hd ▸ h2
 have c9:∀ u:V,0<u->HD h (h' u) u:=by
  intro u r;have h9:=(h6 u).mul (o u r);have hd:((qg (u/(N:V)):I)/(N:I)) *Ce (Ci*(t:I)*(l u:I)) +(qh (u/(N:V)):I) *((Ci*(t:I)/(u:I))*Ce (Ci*(t:I)*(l u:I)))=h' u:=(by dsimp only[h'];simp only[Complex.ofReal_natCast];ring);exact hd ▸ h9
 have d9:∀ u:V,0<u->HD h' (c3 u) u:=by
  intro u r;have c2:(u:I)≠0:=(by exact_mod_cast r.ne');have f3:(N:I)≠0:=(by exact_mod_cast e.ne')
  have k1:HD (fun x:V=>Ci*(t:I)/(x:I))
    (-Ci*(t:I)/((u:I)^2)) u:=by
   have h1:HD (fun x:V=>(x:I)⁻¹) (-((u:I)^2)⁻¹) u:=by have h0:=(Complex.ofRealCLM.hasDerivAt (x:=u)).inv c2;have hd:-1/(u:I)^2=-((u:I)^2)⁻¹:=(by ring);exact hd ▸ h0
   have h2:=h1.const_mul (Ci*(t:I));have hd:Ci*(t:I)*-((u:I)^2)⁻¹=-Ci*(t:I)/((u:I)^2):=(by field_simp[c2]);have e0:(fun x:V=>Ci*(t:I)*(x:I)⁻¹) =fun x:V=>Ci*(t:I)/(x:I):=(by ext x;simp[dMi]);rw[e0,hd] at h2;exact h2
  have k2:=(c1 u).add ((h6 u).mul k1);have h9:=k2.mul (o u r);have hd:((qf (u/(N:V)):I)/((N:I)^2) +((qg (u/(N:V)):I)/(N:I)*(Ci*(t:I)/(u:I)) +(qh (u/(N:V)):I)*(-Ci*(t:I)/((u:I)^2)))) *Ce (Ci*(t:I)*(l u:I)) +((qg (u/(N:V)):I)/(N:I) +(qh (u/(N:V)):I)*(Ci*(t:I)/(u:I))) *((Ci*(t:I)/(u:I))*Ce (Ci*(t:I)*(l u:I))) =c3 u:=(by dsimp only[c3];simp only[Complex.ofReal_natCast];field_simp[c2,f3];ring);exact hd ▸ h9
 have c7:ContinuousOn c3 (SI (A:V) ((5*N:J):V)):=by
  intro u r;have h7:0<u:=ltL h5 r.1;have c2:(u:I)≠0:=(by exact_mod_cast h7.ne');have n8:Ct qh:=continuous_iff_continuousAt.mpr fun x=>(ub x).continuousAt;have n7:Ct qg:=continuous_iff_continuousAt.mpr fun x=>(v7 x).continuousAt;have n6:Ct qf:=vs;have g2:ContinuousAt (fun x:V=>l x) u:=Real.continuousAt_log h7.ne';have f4:ContinuousAt (fun x:V=>(x:I)) u:=Complex.ofRealCLM.continuous.continuousAt;have e6:ContinuousAt (fun x:V=>(qh (x/(N:V)):I)) u:=(by fun_prop);have d4:ContinuousAt (fun x:V=>(qg (x/(N:V)):I)) u:=(by fun_prop);have c8:ContinuousAt (fun x:V=>(qf (x/(N:V)):I)) u:=(by fun_prop)
  have a2:ContinuousAt (fun x:V=>Ce (Ci*(t:I)*(l x:I))) u:=(by exact ContinuousAt.cexp (continuousAt_const.mul (cCo.continuousAt.comp g2)));unfold c3
  refine (((c8.div_const _).add ((continuousAt_const.mul (d4.div_const _)).mul
   (continuousAt_const.div f4 c2))).add (e6.mul
   (continuousAt_const.div (f4.pow 2) (pow_ne_zero 2 c2)))).mul a2 |>.continuousWithinAt
 have e7:∑ n∈Ic 1 (5*N),h (n:V) =∑ n∈I0 A (5*N),(h (n:V)+h ((n+1:J):V))/2:=by
  have f2:h (A:V)=0:=by simp only[h];rw[qs (by rw[dLv e];linarith)];simp
  have e2:h ((5*N:J):V)=0:=by simp only[h];rw[u6 (by rw[lDv e];push_cast;linarith)];simp
  have f8:∑ n∈Ic 1 (5*N),h (n:V)=∑ n∈Io A (5*N),h (n:V):=by
   have c5:A<=5*N:=(by omega);have h8:Io A (5*N)⊆Ic 1 (5*N):=(by intro n hn;simp only[mo,mi] at hn ⊢;omega)
   symm
   refine sSb h8 fun n hn1 hn2=>?_;simp only[mi,mo,not_and,not_le] at hn1 hn2;have e8:n<=A:=(by omega)
   have k3:(n:V)/(N:V)<=1/2:=by
    rw[dLv e]
    have:(n:V)<=(A:V):=by exact_mod_cast e8
    linarith
   simp only[h,qs k3,cZr,zero_mul]
  rw[f8];have f5:∑ n∈I0 A (5*N),(h (n:V)+h ((n+1:J):V))/2 =(∑ n∈I0 A (5*N),h (n:V))/2 +(∑ n∈I0 A (5*N),h ((n+1:J):V))/2:=(by rw[<-sDv,sA,add_div])
  have f6:∑ n∈I0 A (5*N),h ((n+1:J):V) =∑ n∈Io A (5*N),h (n:V):=by
   refine Finset.sum_bij (fun n _=>n+1) ?_ ?_ ?_ ?_
   . intro n hn;simp only[mI0,mo] at hn ⊢;omega
   . intro _ _ _ _ c6;omega
   . intro m hm;simp only[mo] at hm;exact⟨m-1,by simp only[mI0];omega,by omega⟩
   . intro n _;rfl
  have f1:∑ n∈I0 A (5*N),h (n:V) =∑ n∈Io A (5*N),h (n:V):=by have n3:A<5*N:=(by omega);have h1:I0 A (5*N)=insert A (Finset.Ioo A (5*N)):=(by ext n;simp only[mI0,mIn,Finset.mem_Ioo];omega);have h2:Io A (5*N)=insert (5*N) (Finset.Ioo A (5*N)):=(by ext n;simp only[mo,mIn,Finset.mem_Ioo];omega);rw[h1,h2,sIn (by simp),sIn (by simp),f2,e2]
  rw[f5,f6,f1];ring
 have c5:A<=5*N:=by omega
 have d5:∫ u in (A:V)..((5*N:J):V),h u =∑ n∈I0 A (5*N),∫ u in (n:V)..((n+1:J):V),h u:=by
  have d0:ContinuousOn h (SI (A:V) ((5*N:J):V)) :=fun u r=>(c9 u (ltL h5 r.1)).continuousAt.continuousWithinAt
  have k7:∀ M:J,A<=M->M<=5*N ->∫ u in (A:V)..(M:V),h u =∑ n∈I0 A M,∫ u in (n:V)..((n+1:J):V),h u:=by
   intro M e3 m5
   induction M,e3 using Nat.le_induction with
   | base=>simp
   | succ M e3 ih =>
    have k8:I0 A (M+1)=insert M (I0 A M):=(by ext x;simp only[mI0,mIn];omega);rw[k8,sIn (by simp),<-ih (by omega)]
    have g0:IntervalIntegrable h MeasureTheory.volume (A:V) (M:V) :=(d0.mono (Set.Icc_subset_Icc_right (by exact_mod_cast (by omega:M<=5*N)))).intervalIntegrable_of_Icc
      (by exact_mod_cast e3)
    have f9:IntervalIntegrable h MeasureTheory.volume (M:V) ((M+1:J):V) :=(d0.mono (sIs (by exact_mod_cast e3)
      (by exact_mod_cast m5))).intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ M)
    exact (iA g0 f9).symm.trans (add_comm _ _)
  exact k7 (5*N) c5 le_rfl
 have d6:∀ u∈SI (A:V) ((5*N:J):V),‖c3 u‖<=20000*(1+t^2)/(N:V)^2:=by
  intro u r;have m8:(N:V)/4<=u:=g5.trans r.1;have h7:0<u:=(by linarith)
  have d3:‖Ce (Ci*(t:I)*(l u:I))‖=1:=by
   have:Ci*(t:I)*(l u:I)=Ci*((t*l u:V):I):=by push_cast;ring
   rw[this,wu]
  simp only[c3,nMl,d3,mul_one];have h1:‖(qf (u/(N:V))/(N:V)^2:I)‖<=5400/(N:V)^2:=(by rw[norm_div,cR,nPw,cR,rNa,rNa,aPs e];gcongr;exact y8 _)
  have h2:‖2*(qg (u/(N:V))/(N:V):I)*(Ci*(t:I)/(u:I))‖ <=720*|t|/(N:V)^2:=by
   rw[nMl,nMl,norm_div,norm_div,nMl,nCi,one_mul,show ‖(2:I)‖=2 by norm_num,cR,cR,cR,cR,rNa,rNa,rNa,rNa,aPs e,aPs h7]
   have n5:=ym (u/(N:V));have m9:1/u<=4/(N:V):=(by rw[div_le_div_iff₀ h7 e];linarith)
   calc
    2*(|qg (u/(N:V))|/(N:V))*(|t|/u)
      <= 2*(90/(N:V))*(|t| * (4/(N:V))):=by
       have:|t|/u=|t| * (1/u):=by ring
       rw[this];gcongr
    _=720*|t|/(N:V)^2:=by ring
  have h3:‖(qh (u/(N:V)):I) *(Ci*(t:I)*(Ci*(t:I)-1)/(u:I)^2)‖ <=16*(t^2+|t|)/(N:V)^2:=by
   rw[nMl,norm_div,nMl,nPw,nMl,nCi,one_mul,cR,cR,cR,rNa,rNa,rNa,aN (yu _),aPs h7]
   have h8:‖Ci*(t:I)-1‖<=|t|+1:=by
    calc
     ‖Ci*(t:I)-1‖<=‖Ci*(t:I)‖+‖(1:I)‖:=nSb _ _
     _=|t|+1:=by simp[cR]
   have m0:(N:V)^2/16<=u^2:=by nlinarith
   have n0:1/u^2<=16/(N:V)^2:=by rw[div_le_div_iff₀ (by positivity) (by positivity)];linarith
   calc
    qh (u/(N:V))*(|t| * ‖Ci*(t:I)-1‖/u^2)
      <= 1*(|t| * (|t|+1)*(16/(N:V)^2)):=by
       have:|t| * ‖Ci*(t:I)-1‖/u^2=|t| * ‖Ci*(t:I)-1‖*(1/u^2):=by ring
       rw[this];gcongr;exact yv _
    _=16*(t^2+|t|)/(N:V)^2:=by
       have g8:|t| * |t|=t^2:=by rw[<-sq,sq_abs]
       calc
        1*(|t| * (|t|+1)*(16/(N:V)^2))
          = 16*(|t| * |t|+|t|)/(N:V)^2:=by ring
        _=16*(t^2+|t|)/(N:V)^2:=by rw[g8]
  have n2:|t|<=1+t^2:=by nlinarith[sq0 (|t| - 1),sq_abs t]
  have g9:‖(qf (u/(N:V))/(N:V)^2:I) +2*(qg (u/(N:V))/(N:V):I)*(Ci*(t:I)/(u:I)) +(qh (u/(N:V)):I) *(Ci*(t:I)*(Ci*(t:I)-1)/(u:I)^2)‖ <=5400/(N:V)^2+720*|t|/(N:V)^2+16*(t^2+|t|)/(N:V)^2:=by
   calc
    _<=‖(qf (u/(N:V))/(N:V)^2:I) +2*(qg (u/(N:V))/(N:V):I)*(Ci*(t:I)/(u:I))‖ +‖(qh (u/(N:V)):I) *(Ci*(t:I)*(Ci*(t:I)-1)/(u:I)^2)‖:=nAd _ _
    _<=_:=by
       have:=nAd (qf (u/(N:V))/(N:V)^2:I)
        (2*(qg (u/(N:V))/(N:V):I)*(Ci*(t:I)/(u:I)))
       linarith
  have f0:(0:V)<(N:V)^2:=by positivity
  have g1:5400/(N:V)^2+720*|t|/(N:V)^2+16*(t^2+|t|)/(N:V)^2 <=20000*(1+t^2)/(N:V)^2:=by rw[<-add_div,<-add_div];exact dR (by nlinarith) f0.le
  exact g9.trans g1
 have f7:‖(∑ n∈Ic 1 (5*N),h (n:V)) - ∫ u in (A:V)..((5*N:J):V),h u‖ <=12500*(1+t^2)/(N:V):=by
  rw[e7,d5,<-sS]
  calc
   ‖∑ n∈I0 A (5*N),((h (n:V)+h ((n+1:J):V))/2 - ∫ u in (n:V)..((n+1:J):V),h u)‖
     <= ∑ n∈I0 A (5*N),‖(h (n:V)+h ((n+1:J):V))/2 - ∫ u in (n:V)..((n+1:J):V),h u‖ :=nSm _ _
   _<=∑ n∈I0 A (5*N),(1/8:V)*∫ u in (n:V)..((n+1:J):V),‖c3 u‖:=by
      refine sls fun n hn=>?_;simp only[mI0] at hn;have h8:SI (n:V) ((n:V)+1)⊆SI (A:V) ((5*N:J):V) :=sIs (by exact_mod_cast hn.1) (by push_cast;exact_mod_cast (by omega:n+1<=5*N))
      have m1:=y9
       (fun u r=>c9 u (ltL h5 (h8 r).1))
       (fun u r=>d9 u (ltL h5 (h8 r).1))
       (c7.mono h8)
      simpa only[cAd,c1n] using m1
   _<=∑ _n∈I0 A (5*N),(1/8:V)*(20000*(1+t^2)/(N:V)^2):=by
      refine sls fun n hn=>?_;simp only[mI0] at hn;have h8:SI (n:V) ((n+1:J):V)⊆SI (A:V) ((5*N:J):V) :=sIs (by exact_mod_cast hn.1) (by exact_mod_cast (by omega:n+1<=5*N));have a1:(n:V)<=((n+1:J):V):=(by push_cast;linarith)
      have e9:∫ u in (n:V)..((n+1:J):V),‖c3 u‖ <=20000*(1+t^2)/(N:V)^2:=by
       calc
        ∫ u in (n:V)..((n+1:J):V),‖c3 u‖
          <= ∫ _u in (n:V)..((n+1:J):V),(20000*(1+t^2)/(N:V)^2) :=iMo a1
            ((c7.mono h8).norm.intervalIntegrable_of_Icc a1)
            intervalIntegrable_const (fun u r=>d6 u (h8 r))
        _=20000*(1+t^2)/(N:V)^2:=by rw[intervalIntegral.integral_const,smul_eq_mul];push_cast;ring
      gcongr
   _<=12500*(1+t^2)/(N:V):=by
      simp only[sCn,Nat.card_Ico,nsmul_eq_mul];have n1:((5*N-A:J):V)<=5*(N:V):=(by have:5*N-A<=5*N:=Nat.sub_le _ _;exact_mod_cast this)
      calc
       ((5*N-A:J):V)*(1/8*(20000*(1+t^2)/(N:V)^2))
         <= (5*(N:V))*(1/8*(20000*(1+t^2)/(N:V)^2)):=by
          have:0<=1/8*(20000*(1+t^2)/(N:V)^2):=by positivity
          gcongr
       _=12500*(1+t^2)/(N:V):=by field_simp[e.ne'];ring
 have e1:‖∫ u in (A:V)..((5*N:J):V),h u‖<=675000*(N:V)/t^2:=by
  have d2:(1:I)+Ci*(t:I)≠0:=(by intro c6;have:=congrArg Complex.re c6;simp at this);have d1:(2:I)+Ci*(t:I)≠0:=(by intro c6;have:=congrArg Complex.re c6;simp at this)
  have g7:|t|<=‖(1:I)+Ci*(t:I)‖:=by
   calc
    |t|=|((1:I)+Ci*(t:I)).im|:=by simp
    _<=‖(1:I)+Ci*(t:I)‖:=Complex.abs_im_le_norm _
  have g6:|t|<=‖(2:I)+Ci*(t:I)‖:=by
   calc
    |t|=|((2:I)+Ci*(t:I)).im|:=by simp
    _<=‖(2:I)+Ci*(t:I)‖:=Complex.abs_im_le_norm _
  set p1:V->I:=fun u=>(u:I)*Ce (Ci*(t:I)*(l u:I));set p2:V->I:=fun u=>(u:I)^2*Ce (Ci*(t:I)*(l u:I))
  have d8:∀ u:V,0<u ->HD p1 (((1:I)+Ci*(t:I)) *Ce (Ci*(t:I)*(l u:I))) u:=by intro u r;have c2:(u:I)≠0:=(by exact_mod_cast r.ne');have h1:HD (fun x:V=>(x:I)) 1 u:=Complex.ofRealCLM.hasDerivAt;have h9:=h1.mul (o u r);have hd:1*Ce (Ci*(t:I)*(l u:I)) +(u:I)*((Ci*(t:I)/(u:I))*Ce (Ci*(t:I)*(l u:I))) =((1:I)+Ci*(t:I))*Ce (Ci*(t:I)*(l u:I)):=(by field_simp[c2]);exact hd ▸ h9
  have d7:∀ u:V,0<u ->HD p2 (((2:I)+Ci*(t:I))*p1 u) u:=by
   intro u r;have c2:(u:I)≠0:=(by exact_mod_cast r.ne')
   have m2:HD (fun x:V=>(x:I)^2) (2*(u:I)) u:=by have h0:=(hasDerivAt_pow 2 u).ofReal_comp;have e0:(fun x:V=>((x^2:V):I))=fun x:V=>(x:I)^2:=(by ext x;push_cast;rfl);have hd:(((2:J)*u^(2-1):V):I)=2*(u:I):=(by norm_num);rw[e0,hd] at h0;exact h0
   have h9:=m2.mul (o u r);have hd:2*(u:I)*Ce (Ci*(t:I)*(l u:I)) +(u:I)^2*((Ci*(t:I)/(u:I))*Ce (Ci*(t:I)*(l u:I))) =((2:I)+Ci*(t:I))*p1 u:=(by dsimp only[p1];field_simp[c2]);exact hd ▸ h9
  have a1:(A:V)<=((5*N:J):V):=(by exact_mod_cast c5);have e6:ContinuousOn (fun x:V=>(qh (x/(N:V)):I)) (SI (A:V) ((5*N:J):V)):=(by have hc:Ct qh:=continuous_iff_continuousAt.mpr fun x=>(ub x).continuousAt;exact (cCo.comp (hc.comp (continuous_id.div_const _))).continuousOn)
  have d4:ContinuousOn (fun x:V=>(qg (x/(N:V))/(N:V):I))
    (SI (A:V) ((5*N:J):V)):=by
   have hc:Ct qg:=continuous_iff_continuousAt.mpr fun x=>(v7 x).continuousAt;exact ((cCo.comp (hc.comp (continuous_id.div_const _))).div_const _).continuousOn
  have c8:ContinuousOn (fun x:V=>(qf (x/(N:V))/((N:V)^2):I))
    (SI (A:V) ((5*N:J):V)):=by
   have hc:Ct qf:=vs;exact ((cCo.comp (hc.comp (continuous_id.div_const _))).div_const _).continuousOn
  have a2:ContinuousOn (fun x:V=>Ce (Ci*(t:I)*(l x:I)))
    (SI (A:V) ((5*N:J):V)):=by
   intro u r;exact (o u (ltL h5 r.1)).continuousAt.continuousWithinAt
  have g4:ContinuousOn p1 (SI (A:V) ((5*N:J):V)) :=cCo.continuousOn.mul a2;have g3:ContinuousOn p2 (SI (A:V) ((5*N:J):V)) :=(cCo.pow 2).continuousOn.mul a2
  have e5:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
   (u:=fun x:V=>(qh (x/(N:V)):I))
   (u':=fun x:V=>(qg (x/(N:V))/(N:V):I))
   (v:=fun x:V=>p1 x/((1:I)+Ci*(t:I)))
   (v':=fun x:V=>Ce (Ci*(t:I)*(l x:I)))
   (a:=(A:V)) (b:=((5*N:J):V))
   (fun x _=>h6 x)
   (fun x hx=>by
    rw[Set.uIcc_of_le a1] at hx;have hd:=(d8 x (ltL h5 hx.1)).div_const ((1:I)+Ci*(t:I));have c6:((1:I)+Ci*(t:I))*Ce (Ci*(t:I)*(l x:I)) /((1:I)+Ci*(t:I))=Ce (Ci*(t:I)*(l x:I)):=(by field_simp[d2]);exact c6 ▸ hd)
   (d4.intervalIntegrable_of_Icc a1)
   (a2.intervalIntegrable_of_Icc a1)
  have e4:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
   (u:=fun x:V=>(qg (x/(N:V))/(N:V):I))
   (u':=fun x:V=>(qf (x/(N:V))/((N:V)^2):I))
   (v:=fun x:V=>p2 x/((2:I)+Ci*(t:I)))
   (v':=p1)
   (a:=(A:V)) (b:=((5*N:J):V))
   (fun x _=>c1 x)
   (fun x hx=>by
    rw[Set.uIcc_of_le a1] at hx;have hd:=(d7 x (ltL h5 hx.1)).div_const ((2:I)+Ci*(t:I));have c6:((2:I)+Ci*(t:I))*p1 x/((2:I)+Ci*(t:I))=p1 x:=(by field_simp[d1]);exact c6 ▸ hd)
   (c8.intervalIntegrable_of_Icc a1)
   (g4.intervalIntegrable_of_Icc a1)
  have m3:qh ((A:V)/(N:V))=0 :=qs (by rw[dLv e];linarith);have m4:qh (((5*N:J):V)/(N:V))=0 :=u6 (by rw[lDv e];push_cast;linarith);have k5:qg ((A:V)/(N:V))=0 :=w9 (by rw[dLv e];linarith);have k6:qg (((5*N:J):V)/(N:V))=0 :=wa (by rw[lDv e];push_cast;linarith);simp only[m3,m4,cZr,zero_mul,sub_self,zero_sub] at e5;simp only[k5,k6,cZr,zero_div,zero_mul,sub_self,zero_sub] at e4
  have m6:∫ u in (A:V)..((5*N:J):V),h u =(1/(((1:I)+Ci*(t:I))*((2:I)+Ci*(t:I)))) *∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u:=by
   have h1:∫ u in (A:V)..((5*N:J):V),(qg (u/(N:V))/(N:V):I)*(p1 u/((1:I)+Ci*(t:I))) =(1/((1:I)+Ci*(t:I))) *∫ u in (A:V)..((5*N:J):V),(qg (u/(N:V))/(N:V):I)*p1 u:=by
    rw[<-iIm]
    refine intervalIntegral.integral_congr fun u _=>by ring
   have h2:∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*(p2 u/((2:I)+Ci*(t:I))) =(1/((2:I)+Ci*(t:I))) *∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u:=by
    rw[<-iIm]
    refine intervalIntegral.integral_congr fun u _=>by ring
   calc
    ∫ u in (A:V)..((5*N:J):V),h u
      = -(∫ u in (A:V)..((5*N:J):V),(qg (u/(N:V))/(N:V):I)*(p1 u/((1:I)+Ci*(t:I)))):=e5
    _=-((1/((1:I)+Ci*(t:I))) *(-(∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*(p2 u/((2:I)+Ci*(t:I)))))):=by rw[h1,e4]
    _=(1/(((1:I)+Ci*(t:I))*((2:I)+Ci*(t:I)))) *∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u:=by rw[h2,mul_neg,neg_neg,<-mAs];congr 1;field_simp[d2,d1]
  rw[m6,nMl,norm_div,norm_one,nMl]
  have k4:t^2<=‖(1:I)+Ci*(t:I)‖*‖(2:I)+Ci*(t:I)‖:=by
   have:|t| * |t|=t^2:=by rw[<-sq,sq_abs]
   nlinarith[abs_nonneg t]
  have e9:‖∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u‖<=675000*(N:V):=by
   calc
    ‖∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u‖
      <= ∫ u in (A:V)..((5*N:J):V),‖(qf (u/(N:V))/((N:V)^2):I)*p2 u‖ :=intervalIntegral.norm_integral_le_integral_norm a1
    _<=∫ _u in (A:V)..((5*N:J):V),(135000:V):=by
       refine iMo a1
        ((c8.mul g3).norm.intervalIntegrable_of_Icc a1)
        intervalIntegrable_const fun u r=>?_
       have d3:‖Ce (Ci*(t:I)*(l u:I))‖=1:=by
        have:Ci*(t:I)*(l u:I)=Ci*((t*l u:V):I):=by push_cast;ring
        rw[this,wu]
       simp only[p2,nMl,d3,mul_one,norm_div,nPw,cR,rNa,aPs e,aPs (ltL h5 r.1)];have m7:u<=5*(N:V):=(by exact_mod_cast r.2);have m0:u^2<=25*(N:V)^2:=(by nlinarith[ltL h5 r.1]);have n9:=y8 (u/(N:V))
       calc
        |qf (u/(N:V))|/(N:V)^2*u^2
          <= 5400/(N:V)^2*(25*(N:V)^2):=by gcongr
        _=135000:=by field_simp[e.ne'];norm_num
    _=(((5*N:J):V)-(A:V))*135000:=by rw[intervalIntegral.integral_const,smul_eq_mul]
    _<=(5*(N:V))*135000:=by push_cast;linarith
    _=675000*(N:V):=by ring
  have k9:1/(‖(1:I)+Ci*(t:I)‖*‖(2:I)+Ci*(t:I)‖) <=1/t^2:=oD (sq_pos_of_ne_zero ht) k4
  calc
   (1/(‖(1:I)+Ci*(t:I)‖*‖(2:I)+Ci*(t:I)‖)) *‖∫ u in (A:V)..((5*N:J):V),(qf (u/(N:V))/((N:V)^2):I)*p2 u‖
     <= (1/t^2)*(675000*(N:V)):=by gcongr
   _=675000*(N:V)/t^2:=by ring
 calc
  ‖∑ n∈Ic 1 (5*N),h (n:V)‖
    = ‖((∑ n∈Ic 1 (5*N),h (n:V)) - ∫ u in (A:V)..((5*N:J):V),h u) +∫ u in (A:V)..((5*N:J):V),h u‖:=by ring_nf
  _<=‖(∑ n∈Ic 1 (5*N),h (n:V)) - ∫ u in (A:V)..((5*N:J):V),h u‖ +‖∫ u in (A:V)..((5*N:J):V),h u‖:=nAd _ _
  _<=12500*(1+t^2)/(N:V)+675000*(N:V)/t^2:=aLa f7 e1
  _<=1000000*((N:V)/t^2+(1+t^2)/(N:V)):=by have h1:0<=(N:V)/t^2:=(by positivity);have h2:0<=(1+t^2)/(N:V):=(by positivity);have ha:675000*(N:V)/t^2=675000*((N:V)/t^2):=(by ring);have hb:12500*(1+t^2)/(N:V)=12500*((1+t^2)/(N:V)):=(by ring);linarith
noncomputable def q5 (x:V):I :=Ce (2*Pi*Ci*(x:I))
lemma qr (x:V):‖q5 x‖=1:=by unfold q5;have h:2*Pi*Ci*(x:I)=((2*Pi*x:V):I)*Ci:=(by push_cast;ring);rw[h,nE]
lemma y7 (x y:V):q5 (x+y)=q5 x*q5 y:=by unfold q5;rw[<-Complex.exp_add];congr 1;push_cast;ring
lemma yt (x:V):star (q5 x)=q5 (-x):=by unfold q5;rw[Complex.star_def,<-Complex.exp_conj];congr 1;have e:2*Pi*Ci*(x:I)=((2*Pi*x:V):I)*Ci:=(by push_cast;ring);have h:2*Pi*Ci*((-x:V):I)=-(((2*Pi*x:V):I)*Ci):=(by push_cast;ring);rw[e,h,map_mul,cjR,cjI];ring
lemma zq (x y:V):q5 (x-y)=q5 x*star (q5 y):=by rw[yt,<-y7,sub_eq_add_neg]
lemma ww (x:V) (m:ℤ):q5 (x+m)=q5 x:=by
 rw[y7]
 have e:q5 (m:V)=1:=by unfold q5;have h:2*Pi*Ci*((m:V):I)=(m:I)*(2*Pi*Ci):=(by push_cast;ring);rw[h,Complex.exp_int_mul_two_pi_mul_I]
 rw[e,mul_one]
noncomputable def va (δ:V):V :=Real.cos (Pi*δ)/Real.sin (Pi*δ)
lemma un {δ:V} (h0:0<δ) (h1:δ<1) : 0<Real.sin (Pi*δ) :=Real.sin_pos_of_pos_of_lt_pi (mPs pP h0) (by nlinarith[pP])
lemma yx {h e:V} (h6:0<h) (h5:h<=1/2) (h7:h<=e) (h8:e<=1-h) : 2*h<=Real.sin (Pi*e):=by
 have m:0<Pi:=pP
 by_cases hhalf:e<=1/2
 . have r:Real.sin (Pi*h)<=Real.sin (Pi*e) :=Real.sin_le_sin_of_le_of_le_pi_div_two
     (by nlinarith) (by nlinarith) (by nlinarith)
   have o:2*h<=Real.sin (Pi*h):=by have h3:=Real.mul_le_sin (x:=Pi*h) (by nlinarith) (by nlinarith);have h4:2/Pi*(Pi*h)=2*h:=(by field_simp[m.ne']);linarith
   exact o.trans r
 . push Not at hhalf
   have h0:Real.sin (Pi*e)=Real.sin (Pi*(1-e)):=by rw[show Pi*(1-e)=Pi-Pi*e by ring,Real.sin_pi_sub]
   rw[h0]
   have r:Real.sin (Pi*h)<=Real.sin (Pi*(1-e)) :=Real.sin_le_sin_of_le_of_le_pi_div_two
     (by nlinarith) (by nlinarith) (by nlinarith)
   have o:2*h<=Real.sin (Pi*h):=by have h3:=Real.mul_le_sin (x:=Pi*h) (by nlinarith) (by nlinarith);have h4:2/Pi*(Pi*h)=2*h:=(by field_simp[m.ne']);linarith
   exact o.trans r
lemma zh {x y:V} (o:0<x) (e:y<1) (m:x<=y) : va y<=va x:=by have h0:0<Real.sin (Pi*x):=un o (lt_of_le_of_lt m e);have r:0<Real.sin (Pi*y):=un (ltL o m) e;unfold va;rw[div_le_div_iff₀ r h0];have h:0<=Real.sin (Pi*y-Pi*x) :=Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith[pP]) (by nlinarith[pP]);rw[Real.sin_sub] at h;linarith
lemma wm {m h:V} (h0:0 < m) (r:m<=1/2) (h1:m<=h) (h2:h<=1-m) : |va h|<=1/(2*m):=by
 have o:=yx h0 r h1 h2;have e:0<Real.sin (Pi*h):=ltL (by positivity) o;unfold va;rw[abs_div,aPs e]
 calc
  |Real.cos (Pi*h)|/Real.sin (Pi*h)
    <= 1/Real.sin (Pi*h):=by gcongr;exact Real.abs_cos_le_one _
  _<=1/(2*m):=oD (by positivity) o
lemma w8 {h:V} (h0:0<h) (h1:h<1) : ((1/2:I)+(Ci/2)*(va h:I))*(1-q5 h)=1:=by
 have o:Real.sin (Pi*h)≠0:=(un h0 h1).ne';have m:(Real.sin (Pi*h):I)≠0:=Complex.ofReal_ne_zero.mpr o;unfold q5 va
 have h4:Ce (2*Pi*Ci*(h:I)) =(Real.cos (2*(Pi*h)):I)+(Real.sin (2*(Pi*h)):I)*Ci:=by rw[show 2*Pi*Ci*(h:I)=((2*(Pi*h):V):I)*Ci by push_cast;ring,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
 rw[h4,Real.cos_two_mul',Real.sin_two_mul];set c:I:=(Real.cos (Pi*h):I);set s:I:=(Real.sin (Pi*h):I);have e:c^2+s^2=1:=(by have r:Real.cos (Pi*h)^2+Real.sin (Pi*h)^2=1 :=Real.cos_sq_add_sin_sq _;dsimp only[c,s];exact_mod_cast r);have h2:((Real.cos (Pi*h)^2-Real.sin (Pi*h)^2:V):I) +((2*Real.sin (Pi*h)*Real.cos (Pi*h):V):I)*Ci =(c^2-s^2)+2*s*c*Ci:=(by simp only[c,s,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]);rw[h2];have h3:(1:I)-((c^2-s^2)+2*s*c*Ci) =2*s*(s-Ci*c):=(by linear_combination -e);rw[h3];have h6:(Ci:I)^2=-1:=Complex.I_sq
 have h5:((1/2:I)+Ci/2*(c/s))*(2*s*(s-Ci*c)) =s^2-Ci^2*c^2:=(by field_simp[m];ring);rw[Complex.ofReal_div];change ((1/2:I)+Ci/2*(c/s))*(2*s*(s-Ci*c))=1;rw[h5,h6];linear_combination e
lemma vr {a b:J} {f:J->V} {h:V} (e1:a<=b) (m:0<h) (h5:h<=1/2) (c2:∀ n,a<=n->n+2<=b->f (n+1)-f n<=f (n+2)-f (n+1)) (e:∀ n,a<=n->n+1<=b->h<=f (n+1)-f n/\f (n+1)-f n<=1-h) : ‖∑ n∈Ic a b,q5 (f n)‖<=3/h:=by
 by_cases heq:a=b
 . subst heq;simp only[Finset.Icc_self,Finset.sum_singleton,qr];rw[lDv m];linarith
 have e5:a<b:=lt_of_le_of_ne e1 heq;set z:J->I:=fun n=>q5 (f n);set w:J->I:=fun n=>(1/2:I)+(Ci/2)*(va (f (n+1)-f n):I)
 have r:∀ n,a<=n->n+1<=b->z n=w n*(z n-z (n+1)):=by
  intro n h7 h6;have hr:=e n h7 h6;have h0:0<f (n+1)-f n:=ltL m hr.1;have h1:f (n+1)-f n<1:=lt_of_le_of_lt hr.2 (by linarith)
  have d1:z n-z (n+1)=z n*(1-q5 (f (n+1)-f n)):=by
   simp only[z]
   rw[mul_sub,mul_one,<-y7,show f n+(f (n+1)-f n)=f (n+1) by ring]
  rw[d1,<-mAs,mCm (w n) (z n),mAs,w8 h0 h1,mul_one]
 have c4:∀ M:J,a+1<=M->M<=b ->∑ n∈I0 a M,z n =w a*z a-w (M-1)*z M +∑ n∈I0 a (M-1),(w (n+1)-w n)*z (n+1):=by
  intro M c9 e2
  induction M,c9 using Nat.le_induction with
  | base =>
   have h1:I0 a (a+1)={a}:=(by ext x;simp only[mI0,Finset.mem_singleton];omega);have h2:a+1-1=a:=(by omega);rw[h1,h2,Finset.Ico_self,Finset.sum_empty,add_zero,Finset.sum_singleton]
   conv_lhs=>rw[r a le_rfl (by omega)]
   ring
  | succ M c9 ih =>
   have c6:I0 a (M+1)=insert M (I0 a M):=(by ext x;simp only[mI0,mIn];omega);have c5:I0 a M=insert (M-1) (I0 a (M-1)):=(by ext x;simp only[mI0,mIn];omega);have c1:M+1-1=M:=(by omega);have a2:M-1+1=M:=(by omega);rw[c6,sIn (by simp),ih (by omega),c1,c5,sIn (by simp),a2];have hM:=r M (by omega) e2;linear_combination hM
 have h8:∑ n∈Ic a b,z n=(∑ n∈I0 a b,z n)+z b:=by have d3:Ic a b=insert b (I0 a b):=(by ext x;simp only[mi,mIn,mI0];omega);rw[d3,sIn (by simp),add_comm]
 rw[h8,c4 b (by omega) le_rfl]
 have o:∀ n,a<=n->n+1<=b->‖w n‖<=1/(2*h):=by
  intro n h7 h6;have hr:=e n h7 h6;have e4:=wm m h5 hr.1 hr.2
  calc
   ‖w n‖<=‖(1/2:I)‖+‖(Ci/2)*(va (f (n+1)-f n):I)‖:=nAd _ _
   _=1/2+|va (f (n+1)-f n)|/2:=by simp[cR,dMi,mCm]
   _<=1/2+(1/(2*h))/2:=by linarith
   _<=1/(2*h):=by
      have h1:(1/2:V)<=1/(4*h):=by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith
      have h2:(1/(2*h))/2=1/(4*h):=(by ring);have h3:1/(4*h)+1/(4*h)=1/(2*h):=(by ring);linarith
 have h4:∑ n∈I0 a (b-1),‖(w (n+1)-w n)*z (n+1)‖<=1/(2*h):=by
  have h9:∀ n∈I0 a (b-1),‖(w (n+1)-w n)*z (n+1)‖ =(va (f (n+1)-f n)-va (f (n+2)-f (n+1)))/2:=by
   intro n hn;simp only[mI0] at hn;have h1:w (n+1)-w n =(Ci/2)*(((va (f (n+2)-f (n+1))-va (f (n+1)-f n):V):I)):=(by simp only[w];push_cast;ring)
   rw[nMl,qr,mul_one,h1,nMl,norm_div,nCi,show ‖(2:I)‖=2 by norm_num,cR,rNa]
   have d8:=e n hn.1 (by omega);have d7:=e (n+1) (by omega) (by omega)
   have e3:=zh (ltL m d8.1) (lt_of_le_of_lt d7.2 (by linarith))
    (c2 n hn.1 (by omega))
   rw[abs_of_nonpos (by linarith)];ring
  rw[sc rfl h9]
  have a1:∀ M:J,a<=M ->∑ n∈I0 a M,(va (f (n+1)-f n)-va (f (n+2)-f (n+1)))/2 =(va (f (a+1)-f a)-va (f (M+1)-f M))/2:=by
   intro M hM
   induction M,hM using Nat.le_induction with
   | base=>simp
   | succ M hM ih =>
    have d2:I0 a (M+1)=insert M (I0 a M):=(by ext x;simp only[mI0,mIn];omega);rw[d2,sIn (by simp),ih];ring
  rw[a1 (b-1) (by omega)];have c8:=e a le_rfl (by omega);have c7:=e (b-1) (by omega) (by omega);have e0:=wm m h5 c8.1 c8.2;have d9:=wm m h5 c7.1 c7.2;have h1:=abs_le.mp e0;have h2:=abs_le.mp d9;linarith
 have d0:‖w a*z a-w (b-1)*z b +(∑ n∈I0 a (b-1),(w (n+1)-w n)*z (n+1))+z b‖ <=‖w a‖+‖w (b-1)‖+(∑ n∈I0 a (b-1),‖(w (n+1)-w n)*z (n+1)‖)+1:=by
  have d6:‖w a*z a‖=‖w a‖:=(by rw[nMl,qr,mul_one]);have d5:‖w (b-1)*z b‖=‖w (b-1)‖:=(by rw[nMl,qr,mul_one])
  calc
   _<=‖w a*z a-w (b-1)*z b +∑ n∈I0 a (b-1),(w (n+1)-w n)*z (n+1)‖+‖z b‖:=nAd _ _
   _<=(‖w a*z a-w (b-1)*z b‖ +‖∑ n∈I0 a (b-1),(w (n+1)-w n)*z (n+1)‖)+1:=by rw[qr];gcongr;exact nAd _ _
   _<=((‖w a*z a‖+‖w (b-1)*z b‖) +∑ n∈I0 a (b-1),‖(w (n+1)-w n)*z (n+1)‖)+1:=by
       gcongr
       . exact nSb _ _
       . exact nSm _ _
   _=_:=by rw[d6,d5]
 have h1:=o a le_rfl (by omega);have h2:=o (b-1) (by omega) (by omega)
 have d4:(1:V)<=1/(2*h):=by rw[lDv (by positivity)];linarith
 have c3:1/(2*h)+1/(2*h)+1/(2*h)+1<=3/h:=by
  have:1/(2*h)+1/(2*h)+1/(2*h)+1/(2*h)=2/h:=by ring
  have:(2:V)/h<=3/h:=by gcongr;norm_num
  linarith
 linarith[d0,h1,h2,h4,d4,c3]
def qa:J->(J->V)->J->V | 0,f,n=>f n | k+1,f,n=>qa k f (n+1)-qa k f n
lemma zl (k:J) (f:J->V) (n:J) : qa k (fun m=>-f m) n=-qa k f n:=by
 induction k generalizing n with
 | zero=>rfl
 | succ k ih =>
  simp only[qa,ih];ring
lemma yr (k r:J) (f:J->V) (n:J) : qa k (fun m=>f (m+r)-f m) n = ∑ j∈Rg r,qa (k+1) f (n+j):=by
 induction k generalizing n with
 | zero =>
  simp only[qa]
  induction r with
  | zero=>simp
  | succ r ihr =>
   rw[Finset.sum_range_succ,<-ihr]
   have:n+(r+1)=n+r+1:=by omega
   rw[this];ring
 | succ k ih =>
  simp only[qa];rw[ih (n+1),ih n,<-sS];refine sc rfl fun j _=>?_
  have:n+1+j=n+j+1:=by omega
  rw[this];rfl
lemma z9 {a b:J} {f:J->V} {h h9:V} (k4:a<=b) (c1:0<h) (c8:h<=1/4) (e6:h<=h9) (e7:∀ n,a<=n->n+2<=b->h<=qa 2 f n/\qa 2 f n<=h9) : ‖∑ n∈Ic a b,q5 (f n)‖ <= 1+20*(((b-a:J):V)*h9+2)/Sq h:=by
 by_cases hlt:b<=a+1
 ·
  have c9:(Ic a b).card<=2:=by simp;omega
  have g7:‖∑ n∈Ic a b,q5 (f n)‖<=2:=by
   calc
    ‖∑ n∈Ic a b,q5 (f n)‖
      <= ∑ n∈Ic a b,‖q5 (f n)‖:=nSm _ _
    _=((Ic a b).card:V):=by simp[qr]
    _<=2:=by exact_mod_cast c9
  have d7:Sq h<=1/2:=(by rw[Real.sqrt_le_iff];constructor <;> norm_num;exact c8);have h7:0<Sq h:=sqP0.mpr c1;have g5:0<h9:=ltL c1 e6
  have h1:(2:V)<=20*(((b-a:J):V)*h9+2)/Sq h:=by rw[lDv h7];have h0:0<=((b-a:J):V)*h9:=(by positivity);nlinarith
  linarith
 push Not at hlt;set o:J->V:=fun n=>f (n+1)-f n;have c3:∀ n,a<=n->n+2<=b->h<=o (n+1)-o n/\o (n+1)-o n<=h9 :=e7
 have h4:∀ u v,a<=u->u<=v->v+1<=b ->((v-u:J):V)*h<=o v-o u/\o v-o u<=((v-u:J):V)*h9:=by
  intro u v k3 c5 f6
  induction v,c5 using Nat.le_induction with
  | base=>simp
  | succ v c5 ih =>
   have h1:=ih (by omega);have h2:=c3 v (by omega) f6
   have d6:((v+1-u:J):V)=((v-u:J):V)+1:=by
    have:v+1-u=v-u+1:=by omega
    rw[this];push_cast;ring
   rw[d6];constructor <;> linarith
 set θ:V:=Sq h/2;have e2:0<θ:=(by positivity)
 have g6:θ<=1/4:=by
  have:Sq h<=1/2:=by rw[Real.sqrt_le_iff];constructor <;> norm_num;exact c8
  dsimp only[θ];linarith
 have e3:∑ n∈Ic a b,q5 (f n) =(∑ n∈I0 a b,q5 (f n))+q5 (f b):=by have h6:Ic a b=insert b (I0 a b):=(by ext x;simp only[mi,mIn,mI0];omega);rw[h6,sIn (by simp),add_comm]
 set m0:ℤ:=⌊o a+1/2⌋;set m1:ℤ:=⌊o (b-1)+1/2⌋
 have g8:m0<=m1:=by
  apply Int.floor_mono;have:=(h4 a (b-1) le_rfl (by omega) (by omega)).1
  have:0<=((b-1 - a:J):V)*h:=by positivity
  linarith
 have d8:I0 a b =(Ic m0 m1).biUnion (fun m=>(I0 a b).filter (fun n=>⌊o n+1/2⌋=m)):=by
  ext n;simp only[mI0,mBu,mi,mf];constructor
  . intro hn;refine⟨⌊o n+1/2⌋,⟨?_,?_⟩,hn,rfl⟩
    . apply Int.floor_mono;have:=(h4 a n le_rfl hn.1 (by omega)).1
      have:0<=((n-a:J):V)*h:=by positivity
      linarith
    . apply Int.floor_mono;have:=(h4 n (b-1) hn.1 (by omega) (by omega)).1
      have:0<=((b-1 - n:J):V)*h:=by positivity
      linarith
  . rintro⟨_,_,hn,_⟩;exact hn
 have d4:(Ic m0 m1:Set ℤ).PairwiseDisjoint
   (fun m=>(I0 a b).filter (fun n=>⌊o n+1/2⌋=m)):=by
  intro x _ y _ h8;change Disjoint _ _;rw[dLf];intro n h1 h2;exact h8 ((mf.mp h1).2.symm.trans (mf.mp h2).2)
 have c7:∀(S:Fs J),S⊆I0 a b ->(∀ x y z,x∈S->z∈S->x<=y->y<=z->y∈S) ->S=∅\/∃ u v,u<=v/\S=Ic u v:=by
  intro S _ c2
  rcases S.eq_empty_or_nonempty with rfl | h8
  . exact Or.inl rfl
  . right;refine⟨S.min' h8,S.max' h8,Finset.min'_le S _ (Finset.max'_mem S h8),?_⟩;ext y;simp only[mi];constructor
    . intro hy;exact⟨Finset.min'_le S y hy,Finset.le_max' S y hy⟩
    . rintro⟨h1,h2⟩;exact c2 _ y _ (Finset.min'_mem S h8) (Finset.max'_mem S h8) h1 h2
 have d0:∀ m∈Ic m0 m1,‖∑ n∈(I0 a b).filter (fun n=>⌊o n+1/2⌋=m),q5 (f n)‖ <=20/Sq h:=by
  intro m _;set Sm:=(I0 a b).filter (fun n=>⌊o n+1/2⌋=m);set h3:=Sm.filter (fun n=>o n-(m:V)<=-θ);set e:=Sm.filter (fun n=>-θ<o n-(m:V)/\o n-(m:V)<θ);set r:=Sm.filter (fun n=>θ<=o n-(m:V))
  have e5:∑ n∈Sm,q5 (f n) =(∑ n∈h3,q5 (f n))+(∑ n∈e,q5 (f n))+(∑ n∈r,q5 (f n)):=by
   have h1:Sm=h3∪(e∪r):=by
    ext n;simp only[h3,e,r,mUn,mf];constructor
    . intro hn
      by_cases hA:o n-(m:V)<=-θ
      . exact Or.inl ⟨hn,hA⟩
      . by_cases hB:o n-(m:V)<θ
        . exact Or.inr (Or.inl ⟨hn,by linarith,hB⟩)
        . exact Or.inr (Or.inr ⟨hn,by linarith⟩)
    . rintro (⟨hn,_⟩ | ⟨hn,_⟩ | ⟨hn,_⟩) <;> exact hn
   have g0:Disjoint h3 (e∪r):=by
    rw[dLf];intro n hA hB;simp only[h3,e,r,mUn,mf] at hA hB
    rcases hB with ⟨_,hB1,_⟩ | ⟨_,hB2⟩ <;> linarith
   have f9:Disjoint e r:=(by rw[dLf];intro n hA hB;simp only[e,r,mf] at hA hB;linarith);rw[h1,sUn g0,sUn f9,aAs]
  have f4:‖∑ n∈h3,q5 (f n)‖<=3/θ:=by
   have c2:∀ x y z,x∈h3->z∈h3->x<=y->y<=z->y∈h3:=by
    intro x y z hx hz d3 d2;simp only[h3,Sm,mf,mI0] at hx hz ⊢;have a2:a<=y/\y<b:=⟨hx.1.1.1.trans d3,lt_of_le_of_lt d2 hz.1.1.2⟩
    have f8:o x<=o y:=by
     have:=(h4 x y hx.1.1.1 d3 (by omega)).1
     have:0<=((y-x:J):V)*h:=by positivity
     linarith
    have f7:o y<=o z:=by
     have:=(h4 y z a2.1 d2 (by omega)).1
     have:0<=((z-y:J):V)*h:=by positivity
     linarith
    have e1:⌊o y+1/2⌋=m :=lAs (hz.1.2 ▸ Int.floor_mono (by linarith)) (hx.1.2 ▸ Int.floor_mono (by linarith));exact⟨⟨a2,e1⟩,by linarith⟩
   rcases c7 h3 ((fs _ _).trans (fs _ _)) c2 with
    hemp | ⟨u,v,c5,h6⟩
   . rw[hemp,Finset.sum_empty,norm_zero];positivity
   . rw[h6]
     have a1:∑ n∈Ic u v,q5 (f n) =∑ n∈Ic u v,q5 (f n-((m-1:ℤ):V)*(n:V)):=by
      refine sc rfl fun n _=>?_;have h1:f n=(f n-((m-1:ℤ):V)*(n:V))+(((m-1)*(n:ℤ):ℤ):V):=(by push_cast;ring)
      conv_lhs=>rw[h1,ww]
     rw[a1];refine vr c5 e2 (by linarith) ?_ ?_
     . intro n c6 e0;have h5:n∈h3:=h6 ▸ mi.mpr ⟨c6,by omega⟩;have c4:n+1∈h3:=h6 ▸ mi.mpr ⟨by omega,by omega⟩;simp only[h3,Sm,mf,mI0] at h5 c4;have f0:=(c3 n h5.1.1.1 (by omega)).1
       have h1:(f (n+1)-((m-1:ℤ):V)*((n+1:J):V)) -
         (f n-((m-1:ℤ):V)*(n:V))=o n-((m-1:ℤ):V):=by
        simp only[o];push_cast;ring
       have h2:(f (n+2)-((m-1:ℤ):V)*((n+2:J):V)) -
         (f (n+1)-((m-1:ℤ):V)*((n+1:J):V))=o (n+1)-((m-1:ℤ):V):=by
        simp only[o];push_cast;ring
       rw[h1,h2];linarith
     . intro n c6 e0;have h5:n∈h3:=h6 ▸ mi.mpr ⟨c6,by omega⟩;simp only[h3,Sm,mf,mI0] at h5
       have h1:(f (n+1)-((m-1:ℤ):V)*((n+1:J):V)) -
         (f n-((m-1:ℤ):V)*(n:V))=o n-((m-1:ℤ):V):=by
        simp only[o];push_cast;ring
       rw[h1];have g4:(m:V)<=o n+1/2:=(by rw[<-h5.1.2];exact Int.floor_le _);push_cast;constructor <;> linarith
  have f3:‖∑ n∈r,q5 (f n)‖<=3/θ:=by
   have c2:∀ x y z,x∈r->z∈r->x<=y->y<=z->y∈r:=by
    intro x y z hx hz d3 d2;simp only[r,Sm,mf,mI0] at hx hz ⊢;have a2:a<=y/\y<b:=⟨hx.1.1.1.trans d3,lt_of_le_of_lt d2 hz.1.1.2⟩
    have f8:o x<=o y:=by
     have:=(h4 x y hx.1.1.1 d3 (by omega)).1
     have:0<=((y-x:J):V)*h:=by positivity
     linarith
    have f7:o y<=o z:=by
     have:=(h4 y z a2.1 d2 (by omega)).1
     have:0<=((z-y:J):V)*h:=by positivity
     linarith
    have e1:⌊o y+1/2⌋=m :=lAs (hz.1.2 ▸ Int.floor_mono (by linarith)) (hx.1.2 ▸ Int.floor_mono (by linarith));exact⟨⟨a2,e1⟩,by linarith⟩
   rcases c7 r ((fs _ _).trans (fs _ _)) c2 with
    hemp | ⟨u,v,c5,h6⟩
   . rw[hemp,Finset.sum_empty,norm_zero];positivity
   . rw[h6]
     have a1:∑ n∈Ic u v,q5 (f n) =∑ n∈Ic u v,q5 (f n-(m:V)*(n:V)):=by
      refine sc rfl fun n _=>?_;have h1:f n=(f n-(m:V)*(n:V))+((m*(n:ℤ):ℤ):V):=(by push_cast;ring)
      conv_lhs=>rw[h1,ww]
     rw[a1];refine vr c5 e2 (by linarith) ?_ ?_
     . intro n c6 e0;have h5:n∈r:=h6 ▸ mi.mpr ⟨c6,by omega⟩;have c4:n+1∈r:=h6 ▸ mi.mpr ⟨by omega,by omega⟩;simp only[r,Sm,mf,mI0] at h5 c4;have f0:=(c3 n h5.1.1.1 (by omega)).1
       have h1:(f (n+1)-(m:V)*((n+1:J):V)) -
         (f n-(m:V)*(n:V))=o n-(m:V):=by
        simp only[o];push_cast;ring
       have h2:(f (n+2)-(m:V)*((n+2:J):V)) -
         (f (n+1)-(m:V)*((n+1:J):V))=o (n+1)-(m:V):=by
        simp only[o];push_cast;ring
       rw[h1,h2];linarith
     . intro n c6 e0;have h5:n∈r:=h6 ▸ mi.mpr ⟨c6,by omega⟩;simp only[r,Sm,mf,mI0] at h5
       have h1:(f (n+1)-(m:V)*((n+1:J):V)) -
         (f n-(m:V)*(n:V))=o n-(m:V):=by
        simp only[o];push_cast;ring
       rw[h1];have g3:o n+1/2<(m:V)+1:=(by have:=Int.lt_floor_add_one (o n+1/2);rw[h5.1.2] at this;exact this);constructor <;> linarith
  have f5:‖∑ n∈e,q5 (f n)‖<=2*θ/h+1:=by
   rcases e.eq_empty_or_nonempty with hemp | h8
   . rw[hemp,Finset.sum_empty,norm_zero];positivity
   . set u:=e.min' h8;set v:=e.max' h8;have hu:=Finset.min'_mem e h8;have hv:=Finset.max'_mem e h8;have c5:u<=v:=Finset.min'_le e v hv
     have c9:e.card<=v-u+1:=by
      have d6:e⊆Ic u v:=fun x hx =>
       mi.mpr ⟨Finset.min'_le e x hx,Finset.le_max' e x hx⟩
      have h1:=cl d6;rw[nIc] at h1;omega
     have d9:u∈e:=hu;have e8:v∈e:=hv;simp only[e,Sm,mf,mI0] at d9 e8;have e4:=(h4 u v d9.1.1.1 c5 (by omega)).1;have k0:((v-u:J):V)<=2*θ/h:=(by rw[lDv c1];linarith[d9.2.1,e8.2.2])
     calc
      ‖∑ n∈e,q5 (f n)‖
        <= ∑ n∈e,‖q5 (f n)‖:=nSm _ _
      _=(e.card:V):=by simp[qr]
      _<=((v-u:J):V)+1:=by exact_mod_cast c9
      _<=2*θ/h+1:=by linarith
  have h7:0<Sq h:=sqP0.mpr c1;have d7:Sq h<=1/2:=(by rw[Real.sqrt_le_iff];constructor <;> norm_num;exact c8);have f1:3/θ=6/Sq h:=(by dsimp only[θ];ring);have f2:2*θ/h=1/Sq h:=(by dsimp only[θ];have k1:Sq h*Sq h=h:=Real.mul_self_sqrt c1.le;field_simp[h7.ne'];linarith);have g9:(1:V)<=1/Sq h:=(by rw[lDv h7];linarith);rw[e5]
  calc
   ‖(∑ n∈h3,q5 (f n))+(∑ n∈e,q5 (f n)) +∑ n∈r,q5 (f n)‖
     <= ‖(∑ n∈h3,q5 (f n))+∑ n∈e,q5 (f n)‖ +‖∑ n∈r,q5 (f n)‖:=nAd _ _
   _<=(‖∑ n∈h3,q5 (f n)‖+‖∑ n∈e,q5 (f n)‖) +‖∑ n∈r,q5 (f n)‖:=by gcongr;exact nAd _ _
   _<=3/θ+(2*θ/h+1)+3/θ:=by linarith
   _<=20/Sq h:=by
      rw[f1,f2]
      have:6/Sq h+(1/Sq h+1/Sq h)+6/Sq h =14/Sq h:=by ring
      have:14/Sq h<=20/Sq h:=by gcongr;norm_num
      linarith
 have e9:((Ic m0 m1).card:V)<=((b-a:J):V)*h9+2:=by
  have d5:((Ic m0 m1).card:ℤ)=m1+1-m0:=by rw[Int.card_Icc];omega
  have d1:((Ic m0 m1).card:V)=(m1:V)+1-(m0:V):=by
   have:(((Ic m0 m1).card:ℤ):V)=((m1+1-m0:ℤ):V):=by rw[d5]
   push_cast at this;exact this
  rw[d1];have g1:(m1:V)<=o (b-1)+1/2:=Int.floor_le _;have g2:o a+1/2-1<(m0:V):=Int.sub_one_lt_floor _;have e4:=(h4 a (b-1) le_rfl (by omega) (by omega)).2
  have k2:((b-1 - a:J):V)<=((b-a:J):V):=by exact_mod_cast (by omega:b-1 - a<=b-a)
  nlinarith
 rw[e3]
 calc
  ‖(∑ n∈I0 a b,q5 (f n))+q5 (f b)‖
    <= ‖∑ n∈I0 a b,q5 (f n)‖+‖q5 (f b)‖:=nAd _ _
  _=‖∑ m∈Ic m0 m1,∑ n∈(I0 a b).filter (fun n=>⌊o n+1/2⌋=m),q5 (f n)‖+1:=by
      rw[qr];congr 2
      conv_lhs=>rw[d8,Finset.sum_biUnion d4]
  _<=(∑ m∈Ic m0 m1,‖∑ n∈(I0 a b).filter (fun n=>⌊o n+1/2⌋=m),q5 (f n)‖)+1:=by gcongr;exact nSm _ _
  _<=((Ic m0 m1).card:V)*(20/Sq h)+1:=by have:=sls d0;simp only[sCn,nsmul_eq_mul] at this;linarith
  _<=(((b-a:J):V)*h9+2)*(20/Sq h)+1:=by
      have:0<=20/Sq h:=by positivity
      gcongr
  _=1+20*(((b-a:J):V)*h9+2)/Sq h:=by ring
lemma wy {a b H:J} {z:J->I} (f4:a<=b) (hH:1<=H) (hz:∀ n,‖z n‖<=1) : ‖∑ n∈Ic a b,z n‖^2 <= (((b-a+H:J):V)/(H:V))*((b-a+1:J):V) + 2*(((b-a+H:J):V)/(H:V)) * ∑ r∈I0 1 H, if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0:=by
 have d6:(0:V)<(H:V):=(by positivity);let e:J->J->I:=fun m h=>if a+h<=m/\m<=b+h then z (m-h) else 0
 have c2:(H:I)*∑ n∈Ic a b,z n =∑ m∈Ic a (b+H-1),∑ h∈Rg H,e m h:=by
  rw[sC]
  have d5:∀ h∈Rg H,∑ m∈Ic a (b+H-1),e m h=∑ n∈Ic a b,z n:=by
   intro h hh;have f1:h<H:=mr.mp hh;have h5:Ic (a+h) (b+h)⊆Ic a (b+H-1):=(by intro m hm;simp only[mi] at hm ⊢;omega);have h3:∀ m∈Ic a (b+H-1),m∉Ic (a+h) (b+h)->e m h=0:=(by intro m _ h0;simp only[mi] at h0;simp only[e,if_neg h0]);rw[<-sSb h5 h3];refine Finset.sum_bij (fun m _=>m-h) ?_ ?_ ?_ ?_
   . intro m hm;simp only[mi] at hm ⊢;omega
   . intro m1 c3 m2 h0 d1;simp only[mi] at c3 h0;omega
   . intro n hn;simp only[mi] at hn;exact⟨n+h,mi.mpr ⟨by omega,by omega⟩,by omega⟩
   . intro m hm;simp only[mi] at hm;simp only[e,if_pos hm]
  rw[sc rfl d5,sCn,cRg,nsmul_eq_mul]
 have e2:((H:V)*‖∑ n∈Ic a b,z n‖)^2 <=((Ic a (b+H-1)).card:V) *∑ m∈Ic a (b+H-1),‖∑ h∈Rg H,e m h‖^2:=by
  have o:(H:V)*‖∑ n∈Ic a b,z n‖ <=∑ m∈Ic a (b+H-1),‖∑ h∈Rg H,e m h‖:=by have a2:(H:V)*‖∑ n∈Ic a b,z n‖ =‖(H:I)*∑ n∈Ic a b,z n‖:=(by rw[nMl,cN]);rw[a2,c2];exact nSm _ _
  have h2:(∑ m∈Ic a (b+H-1),‖∑ h∈Rg H,e m h‖)^2 <=((Ic a (b+H-1)).card:V) *∑ m∈Ic a (b+H-1),‖∑ h∈Rg H,e m h‖^2:=by
   have e5:=Finset.sum_mul_sq_le_sq_mul_sq (Ic a (b+H-1))
    (fun _=>(1:V)) (fun m=>‖∑ h∈Rg H,e m h‖)
   simpa only[one_mul,one_pow,sCn,nsmul_eq_mul,mul_one] using e5
  have e6:0<=(H:V)*‖∑ n∈Ic a b,z n‖:=(by positivity);nlinarith
 have c8:∑ m∈Ic a (b+H-1),‖∑ h∈Rg H,e m h‖^2 <=(H:V)*((b-a+1:J):V) +2*(H:V)*∑ r∈I0 1 H,if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0:=by
  have d4:∀ m,‖∑ h∈Rg H,e m h‖^2 =(∑ o∈Rg H,∑ h2∈Rg H,e m o*star (e m h2)).re:=by
   intro m;set S:=∑ h∈Rg H,e m h;have e3:S*star S=∑ o∈Rg H,∑ h2∈Rg H,e m o*star (e m h2):=(by dsimp only[S];rw[sm];refine sc rfl fun o _=>?_;rw[star_sum,ms]);rw[<-e3];have a2:(S*star S).re=‖S‖^2:=(by rw[Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]);exact a2.symm
  simp_rw[d4,<-Complex.re_sum];have d9:∑ m∈Ic a (b+H-1),∑ o∈Rg H,∑ h2∈Rg H,e m o*star (e m h2) =∑ o∈Rg H,∑ h2∈Rg H,∑ m∈Ic a (b+H-1),e m o*star (e m h2):=(by rw[sC];refine sc rfl fun o _=>sC);rw[d9,Complex.re_sum]
  have c6:∀ o∈Rg H,∀ h2∈Rg H,(∑ m∈Ic a (b+H-1),e m o*star (e m h2)).re <=if o=h2 then ((b-a+1:J):V)
     else if o<h2 then
      (if h2-o<=b-a then ‖∑ n∈Ic a (b-(h2-o)),z (n+(h2-o))*star (z n)‖ else 0)
     else
      (if o-h2<=b-a then ‖∑ n∈Ic a (b-(o-h2)),z (n+(o-h2))*star (z n)‖ else 0):=by
   intro o a1 h2 h7;have e7:o<H:=mr.mp a1;have f5:h2<H:=mr.mp h7
   by_cases d1:o=h2
   . subst d1;rw[if_pos rfl]
     have d8:∀ m,(e m o*star (e m o)).re=‖e m o‖^2:=fun m=>by
      rw[Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
     rw[Complex.re_sum];simp_rw[d8];have h5:Ic (a+o) (b+o)⊆Ic a (b+H-1):=(by intro m hm;simp only[mi] at hm ⊢;omega);have h3:∀ m∈Ic a (b+H-1),m∉Ic (a+o) (b+o)->‖e m o‖^2=0:=(by intro m _ h0;simp only[mi] at h0;simp only[e,if_neg h0,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]);rw[<-sSb h5 h3]
     calc
      ∑ m∈Ic (a+o) (b+o),‖e m o‖^2
        <= ∑ _m∈Ic (a+o) (b+o),(1:V):=by refine sls fun m hm=>?_;simp only[mi] at hm;simp only[e,if_pos hm];have:=hz (m-o);nlinarith[nNn (z (m-o))]
      _=((b-a+1:J):V):=by simp only[sCn,nIc,nsmul_eq_mul,mul_one];congr 1;omega
   . rw[if_neg d1]
     by_cases hlt:o<h2
     . rw[if_pos hlt];set r:=h2-o;have e8:1<=r:=(by omega)
       by_cases hrb:r<=b-a
       . rw[if_pos hrb]
         have h4:∑ m∈Ic a (b+H-1),e m o*star (e m h2) =∑ n∈Ic a (b-r),z (n+r)*star (z n):=by
          have h5:Ic (a+h2) (b+o)⊆Ic a (b+H-1):=by intro m hm;simp only[mi] at hm ⊢;omega
          have h3:∀ m∈Ic a (b+H-1),m∉Ic (a+h2) (b+o) ->e m o*star (e m h2)=0:=by
           intro m _ h0;simp only[mi,not_and_or,not_le] at h0
           rcases h0 with hA | hB
           . have d2:¬(a+h2<=m/\m<=b+h2):=by omega
             simp only[e,if_neg d2,star_zero,mul_zero]
           . have d3:¬(a+o<=m/\m<=b+o):=by omega
             simp only[e,if_neg d3,zero_mul]
          rw[<-sSb h5 h3];refine Finset.sum_bij (fun m _=>m-h2) ?_ ?_ ?_ ?_
          . intro m hm;simp only[mi] at hm ⊢;omega
          . intro m1 c3 m2 h0 h6;simp only[mi] at c3 h0;omega
          . intro n hn;simp only[mi] at hn;exact⟨n+h2,mi.mpr ⟨by omega,by omega⟩,by omega⟩
          . intro m hm;simp only[mi] at hm;have h9:a+o<=m/\m<=b+o:=(by omega);have h8:a+h2<=m/\m<=b+h2:=(by omega);have h6:m-o=m-h2+r:=(by omega);simp only[e,if_pos h9,if_pos h8,h6]
         rw[h4];exact Complex.re_le_norm _
       . rw[if_neg hrb]
         have c1:∑ m∈Ic a (b+H-1),e m o*star (e m h2)=0:=by
          refine sZ fun m _=>?_
          by_cases h9:a+o<=m/\m<=b+o
          . have h8:¬(a+h2<=m/\m<=b+h2):=by omega
            simp only[e,if_neg h8,star_zero,mul_zero]
          . simp only[e,if_neg h9,zero_mul]
         rw[c1];simp
     . rw[if_neg hlt];have f2:h2<o:=(by omega);set r:=o-h2
       have c7:(∑ m∈Ic a (b+H-1),e m o*star (e m h2)).re =(∑ m∈Ic a (b+H-1),e m h2*star (e m o)).re:=by
        have d7:star (∑ m∈Ic a (b+H-1),e m o*star (e m h2)) =∑ m∈Ic a (b+H-1),e m h2*star (e m o):=by
         rw[star_sum]
         refine sc rfl fun m _=>by rw[star_mul,star_star,mCm]
        rw[<-d7,Complex.star_def,Complex.conj_re]
       rw[c7]
       by_cases hrb:r<=b-a
       . rw[if_pos hrb]
         have h4:∑ m∈Ic a (b+H-1),e m h2*star (e m o) =∑ n∈Ic a (b-r),z (n+r)*star (z n):=by
          have h5:Ic (a+o) (b+h2)⊆Ic a (b+H-1):=by intro m hm;simp only[mi] at hm ⊢;omega
          have h3:∀ m∈Ic a (b+H-1),m∉Ic (a+o) (b+h2) ->e m h2*star (e m o)=0:=by
           intro m _ h0;simp only[mi,not_and_or,not_le] at h0
           rcases h0 with hA | hB
           . have d3:¬(a+o<=m/\m<=b+o):=by omega
             simp only[e,if_neg d3,star_zero,mul_zero]
           . have d2:¬(a+h2<=m/\m<=b+h2):=by omega
             simp only[e,if_neg d2,zero_mul]
          rw[<-sSb h5 h3];refine Finset.sum_bij (fun m _=>m-o) ?_ ?_ ?_ ?_
          . intro m hm;simp only[mi] at hm ⊢;omega
          . intro m1 c3 m2 h0 h6;simp only[mi] at c3 h0;omega
          . intro n hn;simp only[mi] at hn;exact⟨n+o,mi.mpr ⟨by omega,by omega⟩,by omega⟩
          . intro m hm;simp only[mi] at hm;have h9:a+o<=m/\m<=b+o:=(by omega);have h8:a+h2<=m/\m<=b+h2:=(by omega);have h6:m-h2=m-o+r:=(by omega);simp only[e,if_pos h9,if_pos h8,h6]
         rw[h4];exact Complex.re_le_norm _
       . rw[if_neg hrb]
         have c1:∑ m∈Ic a (b+H-1),e m h2*star (e m o)=0:=by
          refine sZ fun m _=>?_
          by_cases h8:a+h2<=m/\m<=b+h2
          . have h9:¬(a+o<=m/\m<=b+o):=by omega
            simp only[e,if_neg h9,star_zero,mul_zero]
          . simp only[e,if_neg h8,zero_mul]
         rw[c1];simp
  set g:J->V:=fun r =>
   if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0
  have e1:∀ r,0<=g r:=fun r=>by dsimp only[g];split_ifs <;> positivity
  calc
   ∑ o∈Rg H,(∑ h2∈Rg H,∑ m∈Ic a (b+H-1),e m o*star (e m h2)).re
     = ∑ o∈Rg H,∑ h2∈Rg H,(∑ m∈Ic a (b+H-1),e m o*star (e m h2)).re:=by refine sc rfl fun o _=>Complex.re_sum _ _
   _<=∑ o∈Rg H,∑ h2∈Rg H,(if o=h2 then ((b-a+1:J):V)
        else if o<h2 then g (h2-o) else g (o-h2)) :=
      sls fun o a1=>sls fun h2 h7=>c6 o a1 h2 h7
   _<=∑ o∈Rg H,(((b-a+1:J):V)+2*∑ r∈I0 1 H,g r):=by
      refine sls fun o a1=>?_;have e7:o<H:=mr.mp a1
      have c4:∑ h2∈Rg H,(if o=h2 then ((b-a+1:J):V)
         else if o<h2 then g (h2-o) else g (o-h2)) =
        ((b-a+1:J):V) +
        (∑ h2∈(Rg H).filter (o<·),g (h2-o)) +
        (∑ h2∈(Rg H).filter (·<o),g (o-h2)):=by
       have c9:∀ h2∈Rg H,(if o=h2 then ((b-a+1:J):V)
          else if o<h2 then g (h2-o) else g (o-h2)) =
         (if o=h2 then ((b-a+1:J):V) else 0) +
         (if o<h2 then g (h2-o) else 0) +
         (if h2<o then g (o-h2) else 0):=by
        intro h2 _
        rcases lt_trichotomy o h2 with h | rfl | h
        . simp[h.ne,h,not_lt.mpr h.le]
        . simp
        . simp[h.ne',h,not_lt.mpr h.le]
       rw[sc rfl c9,sA,sA,Finset.sum_ite_eq,if_pos a1];congr 1
       . congr 1;exact (sF (s:=Rg H) (p:=(o<·)) (f:=fun h2=>g (h2-o))).symm
       . exact (sF (s:=Rg H) (p:=(·<o)) (f:=fun h2=>g (o-h2))).symm
      rw[c4]
      have f0:∑ h2∈(Rg H).filter (o<·),g (h2-o)<=∑ r∈I0 1 H,g r:=by
       have c5:∑ h2∈(Rg H).filter (o<·),g (h2-o) =∑ r∈I0 1 (H-o),g r:=by
        refine Finset.sum_bij (fun h2 _=>h2-o) ?_ ?_ ?_ ?_
        . intro h2 h7;simp only[mf,mr,mI0] at h7 ⊢;omega
        . intro x hx y hy h6;simp only[mf] at hx hy;omega
        . intro r hr;simp only[mI0] at hr;exact⟨r+o,by simp only[mf,mr];omega,by omega⟩
        . intro _ _;rfl
       rw[c5];refine ssn ?_ (fun r _ _=>e1 r);intro r hr;simp only[mI0] at hr ⊢;omega
      have f3:∑ h2∈(Rg H).filter (·<o),g (o-h2)<=∑ r∈I0 1 H,g r:=by
       have c5:∑ h2∈(Rg H).filter (·<o),g (o-h2) =∑ r∈I0 1 (o+1),g r:=by
        refine Finset.sum_bij (fun h2 _=>o-h2) ?_ ?_ ?_ ?_
        . intro h2 h7;simp only[mf,mr,mI0] at h7 ⊢;omega
        . intro x hx y hy h6;simp only[mf] at hx hy;omega
        . intro r hr;simp only[mI0] at hr;exact⟨o-r,by simp only[mf,mr];omega,by omega⟩
        . intro _ _;rfl
       rw[c5];refine ssn ?_ (fun r _ _=>e1 r);intro r hr;simp only[mI0] at hr ⊢;omega
      linarith
   _=(H:V)*((b-a+1:J):V)+2*(H:V)*∑ r∈I0 1 H,g r:=by rw[sCn,cRg,nsmul_eq_mul];ring
 have e0:((Ic a (b+H-1)).card:V)=((b-a+H:J):V):=(by rw[nIc];congr 1;omega);rw[e0,mPw] at e2;have d0:(0:V)<(H:V)^2:=(by positivity);have e9:(H:V)^2*‖∑ n∈Ic a b,z n‖^2 <=((b-a+H:J):V)*((H:V)*((b-a+1:J):V) +2*(H:V)*∑ r∈I0 1 H,if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0) :=e2.trans (mL c8 (by positivity));have e4:‖∑ n∈Ic a b,z n‖^2 <=(((b-a+H:J):V)*((H:V)*((b-a+1:J):V) +2*(H:V)*∑ r∈I0 1 H,if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0))/(H:V)^2:=(by rw[lDv d0];linarith)
 calc
  ‖∑ n∈Ic a b,z n‖^2
    <= _:=e4
  _=(((b-a+H:J):V)/(H:V))*((b-a+1:J):V) +2*(((b-a+H:J):V)/(H:V)) *∑ r∈I0 1 H,if r<=b-a then ‖∑ n∈Ic a (b-r),z (n+r)*star (z n)‖ else 0:=by field_simp[d6.ne']
private lemma yf (q:J) {Cq N h S:V} (h9:0<Cq) (h5:0<N) (h1:0<h) (o:S^2<=(16*(Cq+2)) * (N^2*h^(1/(4*(2:V)^q-1)) + N^(2-1/(2:V)^q) + N^2*(N^2*h)^(-(1/(2*(2:V)^q))))) : S<=(4*Sq (Cq+2))*(N*h^(1/(4*(2:V)^(q+1)-2)) + N^(1-1/(2:V)^(q+1)) + N*(N^2*h)^(-(1/(2*(2:V)^(q+1))))):=by
 have a1:(1:V)<=(2:V)^q:=one_le_pow₀ (by norm_num);set E1:V:=N^2*h^(1/(4*(2:V)^q-1));set E2:V:=N^(2-1/(2:V)^q);set E3:V:=N^2*(N^2*h)^(-(1/(2*(2:V)^q)));set T1:V:=N*h^(1/(4*(2:V)^(q+1)-2));set m:V:=N^(1-1/(2:V)^(q+1));set e:V:=N*(N^2*h)^(-(1/(2*(2:V)^(q+1))))
 have h4:T1^2=E1:=by
  dsimp only[T1,E1];rw[mPw,<-rN (h^_) 2,<-rM h1.le];congr 2;rw[pSc];push_cast
  field_simp[show (4*(2:V)^q-1:V)≠0 by linarith]
 have h3:m^2=E2:=by
  dsimp only[m,E2];rw[<-rN (N^_) 2,<-rM h5.le];congr 1;rw[pSc];push_cast
  field_simp[show ((2:V)^q)≠0 by positivity]
 have h2:e^2=E3:=by
  dsimp only[e,E3];rw[mPw,<-rN ((N^2*h)^_) 2,<-rM (by positivity)];congr 2;rw[pSc];push_cast
  field_simp[show ((2:V)^q)≠0 by positivity]
 have h8:0<=T1:=(by dsimp only[T1];positivity);have h7:0<=m:=(by dsimp only[m];positivity);have h6:0<=e:=(by dsimp only[e];positivity)
 have r:E1+E2+E3<=(T1+m+e)^2:=by
  rw[<-h4,<-h3,<-h2]
  have:0<=2*T1*m+2*T1*e+2*m*e:=by positivity
  linarith[show (T1+m+e)^2=T1^2+m^2+e^2+(2*T1*m+2*T1*e+2*m*e) by ring]
 have h0:S^2<=(4*Sq (Cq+2)*(T1+m+e))^2:=by
  calc
   S^2<=(16*(Cq+2))*(E1+E2+E3):=o
   _<=(16*(Cq+2))*(T1+m+e)^2:=mL r (by positivity)
   _=(4*Sq (Cq+2)*(T1+m+e))^2:=by rw[mPw,mPw,sSq (by positivity)];ring
 exact le_of_sq_le_sq h0 (by positivity)
private lemma yw (q:J) {R Cq:V} (f7:0<Cq)
  (f4:∀(a b:J) (f:J->V) (h:V),a<=b->0<h->h<=1/4 ->(∀ n,a<=n->n+(q+2)<=b->h<=qa (q+2) f n/\qa (q+2) f n<=R*h) ->
   let N:V:=((b-a+1:J):V)
   ‖∑ n∈Ic a b,q5 (f n)‖ <=Cq*(N*h^(1/(4*(2:V)^q-2)) +N^(1-1/(2:V)^q) +N*(N^2*h)^(-(1/(2*(2:V)^q)))))
  {a b:J} {f:J->V} {h:V}
  (f5:a<=b) (o:0<h) (g1:h<=1/4)
  (d5:∀ n,a<=n->n+(q+1+2)<=b ->h<=qa (q+1+2) f n/\qa (q+1+2) f n<=R*h) :
  let N:V:=((b-a+1:J):V)
  ‖∑ n∈Ic a b,q5 (f n)‖ <=(4*Sq (Cq+2))*(N*h^(1/(4*(2:V)^(q+1)-2)) +N^(1-1/(2:V)^(q+1)) +N*(N^2*h)^(-(1/(2*(2:V)^(q+1))))):=by
 dsimp only;set Q:V:=(2:V)^q;have e7:1<=Q:=one_le_pow₀ (by norm_num);have c4:0<Q:=(by linarith);have d3:0<4*Q-2:=(by linarith);have f3:3<=4*Q-1:=(by linarith);set N:V:=((b-a+1:J):V)
 have f6:1<=N:=by dsimp only[N];exact_mod_cast (by omega:1<=b-a+1)
 have h6:0<N:=(by linarith);set e:V:=(1/(4*h))^(1/(4*Q-1))
 have h9:1<=1/(4*h):=by rw[oLd (by positivity)];linarith
 have c5:1<=e:=Real.one_le_rpow h9 (by positivity);set H0:J:=⌊e⌋₊;have c3:1<=H0:=lfl (by simpa using c5);set H:J:=min (b-a+1) H0;have e3:1<=H:=le_min (by omega) c3;have f2:(H:V)<=N:=(by dsimp only[N];exact_mod_cast mnL (b-a+1) H0)
 have a1:(H:V)<=e :=(by exact_mod_cast mnR (b-a+1) H0:(H:V)<=(H0:V)).trans
   (flL (by positivity))
 have f0:(H:V)*h<=1/4:=by
  have h1:e<=1/(4*h):=by
   calc
    e=(1/(4*h))^(1/(4*Q-1)):=rfl
    _<=(1/(4*h))^(1:V) :=rE h9 (by rw[dL1 (by linarith)];linarith)
    _=1/(4*h):=rp1 _
  have h2:(H:V)<=1/(4*h):=a1.trans h1;rw[lDv (by positivity)] at h2;linarith
 have hA:=wy (a:=a) (b:=b) (H:=H) (z:=fun n=>q5 (f n))
  f5 e3 (fun n=>by rw[qr])
 have g3:((b-a+H:J):V)<=2*N:=by
  have h1:b-a+H<=2*(b-a+1):=(by have:H<=b-a+1:=mnL _ _;omega);dsimp only[N];exact_mod_cast h1
 have c7:(0:V)<(H:V):=(by positivity);set h0:V:=Cq*(N*((H:V)*h)^(1/(4*Q-2)) +N^(1-1/Q)+N*(N^2*h)^(-(1/(2*Q))));have a2:0<=h0:=(by dsimp only[h0];positivity)
 have d1:∀ r∈I0 1 H,(if r<=b-a then ‖∑ n∈Ic a (b-r),q5 (f (n+r))*star (q5 (f n))‖ else 0) <=h0:=by
  intro r hr;simp only[mI0] at hr
  split_ifs with hrb
  . have e4:∀ n,q5 (f (n+r))*star (q5 (f n))=q5 (f (n+r)-f n) :=fun n=>(zq _ _).symm;simp_rw[e4]
    have g0:(0:V)<(r:V):=by exact_mod_cast (by omega:0<r)
    have h5:0<(r:V)*h:=by positivity
    have c9:(r:V)*h<=1/4:=by
     have:(r:V)<=(H:V):=by exact_mod_cast hr.2.le
     nlinarith
    have d2:∀ n,a<=n->n+(q+2)<=b-r ->(r:V)*h<=qa (q+2) (fun m=>f (m+r)-f m) n /\qa (q+2) (fun m=>f (m+r)-f m) n<=R*((r:V)*h):=by
     intro n g7 g6;rw[yr]
     have c1:∑ _j∈Rg r,h<=∑ j∈Rg r,qa (q+3) f (n+j) :=sls fun j hj =>
       (d5 (n+j) (by omega) (by have:=mr.mp hj;omega)).1
     have d6:∑ j∈Rg r,qa (q+3) f (n+j)<=∑ _j∈Rg r,(R*h) :=sls fun j hj =>
       (d5 (n+j) (by omega) (by have:=mr.mp hj;omega)).2
     simp only[sCn,cRg,nsmul_eq_mul] at c1 d6;exact⟨c1,by linarith⟩
    have d4:=f4 a (b-r) (fun m=>f (m+r)-f m) ((r:V)*h)
     (by omega) h5 c9 d2
    dsimp only at d4;set Nr:V:=((b-r - a+1:J):V)
    have c2:0<Nr:=by dsimp only[Nr];exact_mod_cast (by omega:0<b-r - a+1)
    have e2:Nr<=N:=by dsimp only[Nr,N];exact_mod_cast (by omega:b-r - a+1<=b-a+1)
    have f8:0<=1-1/Q:=by rw[sNn,dL1 c4];exact e7
    have c6:Nr*((r:V)*h)^(1/(4*Q-2))<=N*((H:V)*h)^(1/(4*Q-2)):=by
     have g5:(r:V)*h<=(H:V)*h:=by
      have:(r:V)<=(H:V):=by exact_mod_cast hr.2.le
      nlinarith
     have g4:0<=1/(4*Q-2):=(by positivity);gcongr
    have h8:Nr^(1-1/Q)<=N^(1-1/Q) :=rL c2.le e2 f8
    have f9:Nr*(Nr^2*((r:V)*h))^(-(1/(2*Q))) <=N*(N^2*h)^(-(1/(2*Q))):=by
     have d8:∀(M x:V),0<M->0<x ->M*(M^2*x)^(-(1/(2*Q)))=M^(1-1/Q)*x^(-(1/(2*Q))):=by
      intro M x hM hx;rw[mRp (by positivity) hx.le,<-mAs];congr 1;rw[<-rN M 2,<-rM hM.le]
      conv_lhs=>arg 1;rw[<-rp1 M]
      rw[<-rA hM];congr 1;push_cast;field_simp[c4.ne'];ring
     rw[d8 Nr ((r:V)*h) c2 h5,d8 N h h6 o]
     have d0:h<=(r:V)*h:=by
      have:(1:V)<=(r:V):=by exact_mod_cast hr.1
      nlinarith
     have e1:((r:V)*h)^(-(1/(2*Q)))<=h^(-(1/(2*Q))):=by
      rw[Real.rpow_neg h5.le,Real.rpow_neg o.le]
      exact iAn (rp0 o _)
       (rL o.le d0 (by positivity))
     exact mLm h8 e1 (by positivity) (by positivity)
    calc
     ‖∑ n∈Ic a (b-r),q5 (f (n+r)-f n)‖
       <= Cq*(Nr*((r:V)*h)^(1/(4*Q-2))+Nr^(1-1/Q) +Nr*(Nr^2*((r:V)*h))^(-(1/(2*Q)))):=d4
     _<=h0:=by dsimp only[h0];gcongr
  . exact a2
 have d9:∑ r∈I0 1 H,(if r<=b-a then ‖∑ n∈Ic a (b-r),q5 (f (n+r))*star (q5 (f n))‖ else 0) <=(H:V)*h0:=by
  calc
   _<=∑ _r∈I0 1 H,h0:=sls d1
   _=((H-1:J):V)*h0:=by simp[Nat.card_Ico]
   _<=(H:V)*h0:=by have h1:((H-1:J):V)<=(H:V):=(by exact_mod_cast Nat.sub_le H 1);gcongr
 have g2:1/(H:V)<=4*h^(1/(4*Q-1))+N^(-(1/Q)):=by
  by_cases hmin:b-a+1<=H0
  . have c8:(H:V)=N:=by
     have:H=b-a+1:=min_eq_left hmin
     dsimp only[N];exact_mod_cast this
    rw[c8]
    have h1:1/N<=N^(-(1/Q)):=by
     rw[oDv,Real.rpow_neg h6.le];refine iAn (by positivity) ?_
     calc
      N^(1/Q)<=N^(1:V) :=rE f6 (by rw[dL1 c4];exact e7)
      _=N:=rp1 N
    have:0<=4*h^(1/(4*Q-1)):=by positivity
    linarith
  . push Not at hmin
    have c8:H=H0:=min_eq_right hmin.le
    have e6:e/2<=(H:V):=by rw[c8];have h1:e-1<(H0:V):=sf1 e;have h2:(1:V)<=(H0:V):=(by exact_mod_cast c3);linarith
    have h1:1/(H:V)<=2*(1/e):=by
     have:2*(1/e)=2/e:=by ring
     rw[this,div_le_div_iff₀ c7 (by positivity)];linarith
    have h2:1/e=(4*h)^(1/(4*Q-1)):=by dsimp only[e];rw[oDv,<-Real.rpow_neg (by positivity),oDv,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
    have h3:(4*h)^(1/(4*Q-1))<=2*h^(1/(4*Q-1)):=by
     rw[mRp (by norm_num) o.le]
     have k1:(4:V)^(1/(4*Q-1))<=2:=by
      calc
       (4:V)^(1/(4*Q-1))<=(4:V)^(1/2:V) :=rE (by norm_num)
           (by rw[one_div_le_one_div (by linarith) (by norm_num)];linarith)
       _=Sq 4:=(Real.sqrt_eq_rpow 4).symm
       _=2:=by rw[show (4:V)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
     gcongr
    have:0<=N^(-(1/Q)):=by positivity
    linarith
 have e8:((H:V)*h)^(1/(4*Q-2))<=h^(1/(4*Q-1)):=by
  have h1:(H:V)*h<=e*h:=by gcongr
  have h2:e*h<=h^((4*Q-2)/(4*Q-1)):=by
   have h4:(1/(4*h))^(1/(4*Q-1))<=(1/h)^(1/(4*Q-1)):=by refine rL (by positivity) ?_ (by positivity);rw[one_div_le_one_div (by positivity) o];linarith
   calc
    e*h<=(1/h)^(1/(4*Q-1))*h:=by gcongr
    _=h^(-(1/(4*Q-1)))*h^(1:V):=by rw[oDv,Real.inv_rpow o.le,Real.rpow_neg o.le,rp1]
    _=h^(-(1/(4*Q-1))+1):=(rA o _ _).symm
    _=h^((4*Q-2)/(4*Q-1)):=by congr 1;field_simp[show (4*Q-1:V)≠0 by linarith];ring
  calc
   ((H:V)*h)^(1/(4*Q-2))
     <= (h^((4*Q-2)/(4*Q-1)))^(1/(4*Q-2)) :=rL (by positivity) (h1.trans h2) (by positivity)
   _=h^(((4*Q-2)/(4*Q-1))*(1/(4*Q-2))) :=(rM o.le _ _).symm
   _=h^(1/(4*Q-1)):=by congr 1;field_simp[d3.ne',show (4*Q-1:V)≠0 by linarith]
 set E1:V:=N^2*h^(1/(4*Q-1));set E2:V:=N^(2-1/Q);set E3:V:=N^2*(N^2*h)^(-(1/(2*Q)));have k0:0<=E1:=(by dsimp only[E1];positivity);have g9:0<=E2:=(by dsimp only[E2];positivity);have g8:0<=E3:=(by dsimp only[E3];positivity)
 have h7:‖∑ n∈Ic a b,q5 (f n)‖^2<=(16*(Cq+2))*(E1+E2+E3):=by
  have c6:(((b-a+H:J):V)/(H:V))*N<=2*N^2*(1/(H:V)):=by
   calc
    (((b-a+H:J):V)/(H:V))*N
      <= ((2*N)/(H:V))*N:=by gcongr
    _=2*N^2*(1/(H:V)):=by ring
  have e9:N*N^(1-1/Q)=E2:=by
   dsimp only[E2]
   conv_lhs=>arg 1;rw[<-rp1 N]
   rw[<-rA h6];congr 1;ring
  have h8:2*(((b-a+H:J):V)/(H:V))*((H:V)*h0) <=4*Cq*(E1+E2+E3):=by
   have f1:2*(((b-a+H:J):V)/(H:V))*(H:V)<=4*N:=by
    have:2*(((b-a+H:J):V)/(H:V))*(H:V)=2*((b-a+H:J):V):=by field_simp[c7.ne']
    linarith
   calc
    2*(((b-a+H:J):V)/(H:V))*((H:V)*h0)
      = (2*(((b-a+H:J):V)/(H:V))*(H:V))*h0:=by ring
    _<=(4*N)*(Cq*(N*h^(1/(4*Q-1)) +N^(1-1/Q)+N*(N^2*h)^(-(1/(2*Q))))):=by dsimp only[h0];gcongr
    _=4*Cq*(E1+N*N^(1-1/Q)+E3):=by dsimp only[E1,E3];ring
    _=4*Cq*(E1+E2+E3):=by rw[e9]
  have d7:N^2*N^(-(1/Q))=E2:=by dsimp only[E2];rw[<-rN N 2,<-rA h6,cOf,sub_eq_add_neg]
  have e5:2*N^2*(1/(H:V))<=8*E1+2*E2:=by
   calc
    2*N^2*(1/(H:V))
      <= 2*N^2*(4*h^(1/(4*Q-1))+N^(-(1/Q))):=by gcongr
    _=8*E1+2*(N^2*N^(-(1/Q))):=by dsimp only[E1];ring
    _=8*E1+2*E2:=by rw[d7]
  have e0:2*(((b-a+H:J):V)/(H:V)) *∑ r∈I0 1 H,(if r<=b-a then ‖∑ n∈Ic a (b-r),q5 (f (n+r))*star (q5 (f n))‖ else 0) <=4*Cq*(E1+E2+E3) :=(mL d9 (by positivity)).trans h8
  calc
   ‖∑ n∈Ic a b,q5 (f n)‖^2
     <= (8*E1+2*E2)+4*Cq*(E1+E2+E3):=by linarith[hA,c6,e5,e0]
   _<=(16*(Cq+2))*(E1+E2+E3):=by nlinarith
 exact yf q f7 h6 o (by dsimp only[E1,E2,E3,Q] at h7;exact h7)
lemma ys (q:J) {R:V} (hR:1<=R) :
  ∃ C:V,0<C/\∀(a b:J) (f:J->V) (h:V),a<=b->0<h->h<=1/4 ->(∀ n,a<=n->n+(q+2)<=b->h<=qa (q+2) f n/\qa (q+2) f n<=R*h) ->
   let N:V:=((b-a+1:J):V)
   ‖∑ n∈Ic a b,q5 (f n)‖ <=C*(N*h^(1/(4*(2:V)^q-2)) +N^(1-1/(2:V)^q) +N*(N^2*h)^(-(1/(2*(2:V)^q)))):=by
 induction q with
 | zero =>
  refine⟨41*R,by positivity,fun a b f h hab hlam0 hlam1 hdiff=>?_⟩;dsimp only;set N:V:=((b-a+1:J):V)
  have h8:1<=N:=by dsimp only[N];exact_mod_cast (by omega:1<=b-a+1)
  have m:0<N:=(by linarith);have h3:=z9 hab hlam0 hlam1 (by nlinarith) hdiff;have e:0<Sq h:=sqP0.mpr hlam0
  have h7:((b-a:J):V)<=N:=by dsimp only[N];exact_mod_cast (by omega:b-a<=b-a+1)
  have h0:h^(1/(4*(2:V)^(0:J)-2))=Sq h:=(by norm_num [Real.sqrt_eq_rpow]);have r:N^(1-1/(2:V)^(0:J))=1:=(by norm_num)
  have o:N*(N^2*h)^(-(1/(2*(2:V)^(0:J))))=1/Sq h:=by norm_num;rw[Real.rpow_neg (by positivity),mRp (by positivity) hlam0.le,<-Real.sqrt_eq_rpow,<-Real.sqrt_eq_rpow,Real.sqrt_sq m.le];field_simp[m.ne',e.ne']
  rw[h0,r,o]
  have h6:(((b-a:J):V)*(R*h))/Sq h<=R*(N*Sq h):=by
   have h2:h/Sq h=Sq h:=by rw[div_eq_iff e.ne',Real.mul_self_sqrt hlam0.le]
   calc
    (((b-a:J):V)*(R*h))/Sq h
      = R*((b-a:J):V)*(h/Sq h):=by ring
    _=R*((b-a:J):V)*Sq h:=by rw[h2]
    _<=R*N*Sq h:=by gcongr
    _=R*(N*Sq h):=by ring
  have h1:1+20*(((b-a:J):V)*(R*h)+2)/Sq h =1+20*((((b-a:J):V)*(R*h))/Sq h)+40*(1/Sq h):=(by ring);rw[h1] at h3
  have:0<=N*Sq h:=by positivity
  have:0<=1/Sq h:=by positivity
  nlinarith
 | succ q ih =>
  obtain⟨Cq,h5,h4⟩:=ih;exact⟨4*Sq (Cq+2),by positivity,fun _ _ _ _ hab hlam0 hlam1 hdiff=>yw q h5 h4 hab hlam0 hlam1 hdiff⟩
lemma z6 (q:J) {R:V} (o:1<=R) :
  ∃ C:V,0<C/\∀(a b:J) (f:J->V) (h:V),a<=b->0<h->h<=1/4 ->(∀ n,a<=n->n+(q+2)<=b->-(R*h)<=qa (q+2) f n/\qa (q+2) f n<=-h) ->
   let N:V:=((b-a+1:J):V)
   ‖∑ n∈Ic a b,q5 (f n)‖ <=C*(N*h^(1/(4*(2:V)^q-2)) +N^(1-1/(2:V)^q) +N*(N^2*h)^(-(1/(2*(2:V)^q)))):=by
 obtain⟨C,r,m⟩:=ys q o;refine⟨C,r,fun a b f h hab hlam0 hlam1 hdiff=>?_⟩;have e:‖∑ n∈Ic a b,q5 (f n)‖ =‖∑ n∈Ic a b,q5 (-f n)‖:=(by rw[<-norm_star,star_sum];congr 1;refine sc rfl fun n _=>yt (f n));rw[e];refine m a b (fun n=>-f n) h hab hlam0 hlam1 fun n hn1 hn2=>?_;rw[zl];have:=hdiff n hn1 hn2;constructor <;> linarith
lemma z8 (k:J) (f:J->V) (n:J) : qa (k+1) f n=qa k (fun m=>f (m+1)-f m) n:=by
 induction k generalizing n with
 | zero=>rfl
 | succ k ih =>
  change qa (k+1) f (n+1)-qa (k+1) f n =qa k (fun m=>f (m+1)-f m) (n+1)-qa k (fun m=>f (m+1)-f m) n;rw[ih (n+1),ih n]
lemma yz:∀(k:J) (F:J->V->V) (n:J), (∀ j<k,∀ x∈SI (n:V) ((n+k:J):V),HD (F j) (F (j+1) x) x) -> ∃ ξ∈SI (n:V) ((n+k:J):V),qa k (fun m=>F 0 (m:V)) n=F k ξ:=by
 intro k
 induction k with
 | zero =>
  intro F n _;refine⟨(n:V),⟨le_rfl,by simp⟩,rfl⟩
 | succ k ih =>
  intro F n e;let G:J->V->V:=fun j x=>F j (x+1)-F j x
  have h2:∀ j<k,∀ x∈SI (n:V) ((n+k:J):V),HD (G j) (G (j+1) x) x:=by
   intro j hj x o;have a1:x∈SI (n:V) ((n+(k+1):J):V) :=⟨o.1,o.2.trans (by push_cast;linarith)⟩;have h9:x+1∈SI (n:V) ((n+(k+1):J):V) :=⟨by linarith[o.1],by push_cast at o ⊢;linarith[o.2]⟩
   have h1:HD (fun u:V=>F j (u+1)) (F (j+1) (x+1)*1) x:=by change HD (F j ∘ fun u:V=>u+1) (F (j+1) (x+1)*1) x;exact (e j (by omega) (x+1) h9).comp x ((hasDerivAt_id x).add_const 1)
   rw[mul_one] at h1;exact h1.sub (e j (by omega) x a1)
  obtain⟨η,h,h8⟩:=ih G n h2;have h4:qa (k+1) (fun m=>F 0 (m:V)) n =qa k (fun m=>G 0 (m:V)) n:=(by rw[z8];congr 1;ext m;simp[G,cAd])
  have h5:ContinuousOn (F k) (SI η (η+1)):=by intro x o;have h3:x∈SI (n:V) ((n+(k+1):J):V) :=⟨by linarith[h.1,o.1],by push_cast at h ⊢;linarith[h.2,o.2]⟩;exact (e k (Nat.lt_succ_self k) x h3).continuousAt.continuousWithinAt
  have r:∀ x∈Set.Ioo η (η+1),HD (F k) (F (k+1) x) x:=by intro x o;have h3:x∈SI (n:V) ((n+(k+1):J):V) :=⟨by linarith[h.1,o.1],by push_cast at h ⊢;linarith[h.2,o.2]⟩;exact e k (Nat.lt_succ_self k) x h3
  obtain⟨ξ,h6,h0⟩:=exists_hasDerivAt_eq_slope (F k) (F (k+1)) (by linarith) h5 r;refine⟨ξ,⟨by linarith[h.1,h6.1],by push_cast at h ⊢;linarith[h.2,h6.2]⟩,?_⟩;rw[h4,h8];dsimp only[G];have h7:(η+1) - η=1:=(by ring);rw[h7,div_one] at h0;exact h0.symm
lemma zm {k n:J} (hk:1<=k) (hn:1<=n) : ∃ ξ∈SI (n:V) ((n+k:J):V), qa k (fun m=>l (m:V)) n = (-1:V)^(k-1)*((k-1).factorial:V)/ξ^k:=by
 let F:J->V->V:=fun j x =>
  if j=0 then l x
  else (-1:V)^(j-1)*((j-1).factorial:V)/x^j
 have o:∀ j<k,∀ x∈SI (n:V) ((n+k:J):V),HD (F j) (F (j+1) x) x:=by
  intro j _ x hx
  have h:0<x:=by
   have:(1:V)<=(n:V):=by exact_mod_cast hn
   linarith[hx.1]
  rcases j with _ | j
  . dsimp only[F];simp only[↓reduceIte,Nat.succ_ne_zero,Nat.zero_add,pow_one,Nat.sub_self,pow_zero,Nat.factorial_zero,c1n,mul_one,oDv];exact Real.hasDerivAt_log h.ne'
  . dsimp only[F];simp only[Nat.succ_ne_zero,↓reduceIte,aSc]
    have h2:HD (fun u:V=>(u^(j+1))⁻¹)
      (-((j+1:J):V)*x^j/(x^(j+1))^2) x:=by
     have h1:=(hasDerivAt_pow (j+1) x).inv (pow_ne_zero (j+1) h.ne');have hd:-(((j+1:J):V)*x^(j+1-1))/(x^(j+1))^2 =-((j+1:J):V)*x^j/(x^(j+1))^2:=(by simp only[aSc];ring);exact hd ▸ h1
    have e:=h2.const_mul ((-1:V)^j*(j.factorial:V));have h3:(fun u:V=>(-1:V)^j*(j.factorial:V)*(u^(j+1))⁻¹) =fun u:V=>(-1:V)^j*(j.factorial:V)/u^(j+1):=(by ext u;rw[dMi]);have h0:(-1:V)^j*(j.factorial:V)*(-((j+1:J):V)*x^j/(x^(j+1))^2) =(-1:V)^(j+1)*((j+1).factorial:V)/x^(j+2):=(by rw[pSc,Nat.factorial_succ,cMl];have h5:x≠0:=h.ne';field_simp[h5];ring);rw[h3,h0] at e;exact e
 obtain⟨ξ,h4,r⟩:=yz k F n o;refine⟨ξ,h4,?_⟩;have h6:(fun m:J=>F 0 (m:V))=fun m:J=>l (m:V):=(by ext m;simp[F]);rw[h6] at r;rw[r]
 simp[F,show k≠0 by omega]
private lemma vg (q M:J) (hq:q<M) : ∃ C:V,0<C/\∃ N0:J,16<=N0/\∀(N:J),N0<=N -> ∀(A B:J),N/4<=A->A<=B->B<=5*N -> ∀(t:V),(N:V)^((q:V)+2/5)<=|t|->|t|<=(N:V)^((q:V)+3/2) -> ‖∑ n∈Ic A B,Ce (Ci*(t:I)*(l (n:V):I))‖ <= C*(N:V)^(1-1/(8*(2:V)^M)):=by
 set k:J:=q+2;set Q:V:=(2:V)^q;set ε:V:=1/(8*(2:V)^M);set R:V:=(25:V)^k;have hR:1<=R:=one_le_pow₀ (by norm_num);obtain⟨f3,e9,c7⟩:=ys q hR;obtain⟨f4,k6,c8⟩:=z6 q hR;set C0:V:=max f3 f4;have m3:0<C0:=ltL e9 (mxL _ _);set e:V:=((k-1).factorial:V)/(2*Pi*(5:V)^k);have h4:0<e:=(by dsimp only[e];positivity);have g4:1<=Q:=one_le_pow₀ (by norm_num);have d3:0<Q:=(by linarith)
 have k5:Q<=(2:V)^M/2:=by have h1:(2:V)^(q+1)<=(2:V)^M:=pR (by norm_num) (by omega);rw[pSc] at h1;dsimp only[Q];linarith
 have g6:1<=M:=by omega
 have f8:(2:V)<=(2:V)^M:=by
  calc
   (2:V)=(2:V)^1:=(pow_one 2).symm
   _<=(2:V)^M:=pR (by norm_num) g6
 have f7:0<ε:=by dsimp only[ε];positivity
 have k1:ε<=1/16:=by dsimp only[ε];rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 set N0:J:=max 16 (Nat.ceil ((4*e)^2)+1);set C1:V:=max 1 (C0*(5*e^(1/(4*Q-2))+5+5*e^(-(1/(2*Q)))));have d9:0<C1:=ltL zero_lt_one (mxL _ _);refine⟨C1,d9,N0,mxL _ _,fun N hN A B hNA hAB hB5 t ht_lo ht_hi=>?_⟩;have k8:16<=N:=(mxL _ _).trans hN;have h0:(0:V)<(N:V):=(by positivity)
 have e3:(1:V)<=(N:V):=by exact_mod_cast (by omega:1<=N)
 let f:J->V:=fun n=>(t/(2*Pi))*l (n:V);have d5:∑ n∈Ic A B,Ce (Ci*(t:I)*(l (n:V):I)) =∑ n∈Ic A B,q5 (f n):=(by refine sc rfl fun n _=>?_;unfold q5 f;congr 1;have c6:(Pi:I)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero;push_cast;field_simp[c6]);rw[d5];set L:V:=((B-A+1:J):V)
 have k3:1<=L:=by dsimp only[L];exact_mod_cast (by omega:1<=B-A+1)
 have e5:0<L:=by linarith
 have d8:L<=5*(N:V):=by
  have:B-A+1<=5*N:=by omega
  dsimp only[L];exact_mod_cast this
 by_cases hL_short:L<=(N:V)^(1 - ε)
 . calc
    ‖∑ n∈Ic A B,q5 (f n)‖
      <= ∑ n∈Ic A B,‖q5 (f n)‖:=nSm _ _
    _=L:=by simp only[qr,sCn,nIc,nsmul_eq_mul,mul_one,L];exact_mod_cast (by omega:B+1-A=B-A+1)
    _<=1*(N:V)^(1 - ε):=by linarith
    _<=C1*(N:V)^(1 - ε):=by gcongr;exact mxL _ _
 push Not at hL_short;set o:V:=|t| * e/(N:V)^k;have k2:0 < |t|:=ltL (rp0 h0 _) ht_lo;have h3:0<o:=(by dsimp only[o];positivity)
 have c1:o<=e*(N:V)^(-(1/2:V)):=by
  dsimp only[o]
  calc
   |t| * e/(N:V)^k
     <= (N:V)^((q:V)+3/2)*e/(N:V)^k:=by gcongr
   _=e*((N:V)^((q:V)+3/2)/(N:V)^((k:J):V)):=by rw[rN];ring
   _=e*(N:V)^(((q:V)+3/2)-(k:V)):=by rw[<-rSb h0]
   _=e*(N:V)^(-(1/2:V)):=by congr 2;dsimp only[k];push_cast;ring
 have d7:e*(N:V)^(-(8/5:V))<=o:=by
  dsimp only[o]
  calc
   e*(N:V)^(-(8/5:V))
     = e*(N:V)^(((q:V)+2/5)-(k:V)):=by congr 2;dsimp only[k];push_cast;ring
   _=e*((N:V)^((q:V)+2/5)/(N:V)^((k:J):V)):=by rw[rSb h0]
   _=(N:V)^((q:V)+2/5)*e/(N:V)^k:=by rw[rN];ring
   _<=|t| * e/(N:V)^k:=by gcongr
 have h2:o<=1/4:=by
  have e4:(4*e)^2<=(N:V):=by have h1:Nat.ceil ((4*e)^2)<=N:=(by have:=(mxR 16 _).trans hN;omega);exact (lCl _).trans (by exact_mod_cast h1)
  have k4:4*e<=Sq (N:V):=by rw[Real.le_sqrt (by positivity) h0.le];exact e4
  have f0:e*(N:V)^(-(1/2:V))<=1/4:=(by rw[Real.rpow_neg h0.le,<-Real.sqrt_eq_rpow,<-dMi,dLv (sqP0.mpr h0)];linarith);exact c1.trans f0
 have c4:∀ n,A<=n->n+k<=B ->∃ ξ∈SI ((N:V)/5) (5*(N:V)),qa k f n=(t/(2*Pi))*((-1:V)^(k-1)*((k-1).factorial:V)/ξ^k):=by
  intro n h7 a2;have e2:1<=n:=(by omega);obtain⟨ξ,a1,f1⟩:=zm (k:=k) (n:=n) (by omega) e2
  have d0:qa k f n=(t/(2*Pi))*qa k (fun m=>l (m:V)) n:=by
   have f9:∀(j:J) (c:V) (g:J->V) (m:J),qa j (fun r=>c*g r) m=c*qa j g m:=by
    intro j
    induction j with
    | zero=>intro c g m;rfl
    | succ j ihj =>
     intro c g m;simp only[qa,ihj];ring
   exact f9 k (t/(2*Pi)) (fun m=>l (m:V)) n
  refine⟨ξ,⟨?_,?_⟩,by rw[d0,f1]⟩
  . have g8:N<=5*A:=by omega
    have k9:(N:V)<=5*(A:V):=(by exact_mod_cast g8);have m4:(A:V)<=(n:V):=(by exact_mod_cast h7);linarith[a1.1]
  . have k7:((n+k:J):V)<=5*(N:V):=by
     have:n+k<=5*N:=by omega
     exact_mod_cast this
    linarith[a1.2]
 have h9:‖∑ n∈Ic A B,q5 (f n)‖ <=C0*(L*o^(1/(4*Q-2))+L^(1-1/Q)+L*(L^2*o)^(-(1/(2*Q)))):=by
  set h6:V:=(if 0<=t then 1 else -1)*(-1:V)^(k-1)
  have h8:∀ n,A<=n->n+k<=B ->o<=h6*qa k f n/\h6*qa k f n<=R*o:=by
   intro n h7 a2;obtain⟨ξ,a1,g3⟩:=c4 n h7 a2;have d4:0<ξ:=(by linarith[a1.1])
   have c9:h6*qa k f n=|t| * ((k-1).factorial:V)/(2*Pi*ξ^k):=by
    rw[g3]
    have g1:(if 0<=t then (1:V) else -1)*t=|t|:=by
     split_ifs with ht0
     . rw[one_mul,aN ht0]
     . push Not at ht0;rw[abs_of_neg ht0];ring
    have g0:(-1:V)^(k-1)*(-1:V)^(k-1)=1:=(by rw[<-mPw];norm_num);dsimp only[h6]
    calc
     ((if 0<=t then (1:V) else -1)*(-1:V)^(k-1)) *(t/(2*Pi)*((-1:V)^(k-1)*((k-1).factorial:V)/ξ^k))
       = (((if 0<=t then (1:V) else -1)*t)*((-1:V)^(k-1)*(-1:V)^(k-1))) *((k-1).factorial:V)/(2*Pi*ξ^k):=by ring
     _=|t| * ((k-1).factorial:V)/(2*Pi*ξ^k):=by rw[g1,g0,mul_one]
   rw[c9];have c2:o=|t| * ((k-1).factorial:V)/(2*Pi*(5*(N:V))^k):=(by dsimp only[o,e];rw[mPw];ring);constructor
   . rw[c2];have f6:ξ^k<=(5*(N:V))^k:=pL d4.le a1.2 k;exact dL (by positivity) (by positivity) (by gcongr)
   . rw[c2];have k0:((N:V)/5)^k<=ξ^k:=pL (by positivity) a1.1 k;have e8:R*(|t| * ((k-1).factorial:V)/(2*Pi*(5*(N:V))^k)) =|t| * ((k-1).factorial:V)/(2*Pi*((N:V)/5)^k):=(by dsimp only[R];have g5:(N:V)≠0:=h0.ne';have c6:Pi≠0:=Real.pi_ne_zero;rw[dPw,mPw];field_simp[g5,c6];rw[<-pow_mul,mCm k 2,pow_mul];norm_num);rw[e8];exact dL (by positivity) (by positivity) (by gcongr)
  have c3:h6=1\/h6=-1:=by
   dsimp only[h6]
   rcases neg_one_pow_eq_or V (k-1) with h | h <;> split_ifs <;> simp[h]
  rcases c3 with hs | hs
  . have e0:=c7 A B f o hAB h3 h2 fun n h7 a2=>by
     simpa[hs] using h8 n h7 a2
    dsimp only at e0
    have:0<=L*o^(1/(4*Q-2))+L^(1-1/Q)+L*(L^2*o)^(-(1/(2*Q))):=by positivity
    exact e0.trans (mR (mxL _ _) this)
  . have e1:=c8 A B f o hAB h3 h2 fun n h7 a2=>by
     have h:=h8 n h7 a2;rw[hs] at h;constructor <;> linarith
    dsimp only at e1
    have:0<=L*o^(1/(4*Q-2))+L^(1-1/Q)+L*(L^2*o)^(-(1/(2*Q))):=by positivity
    exact e1.trans (mR (mxR _ _) this)
 have d1:0<4*Q-2:=by linarith
 have m2:L*o^(1/(4*Q-2))<=5*e^(1/(4*Q-2))*(N:V)^(1 - ε):=by
  have h1:o^(1/(4*Q-2))<=e^(1/(4*Q-2))*(N:V)^(-ε):=by
   calc
    o^(1/(4*Q-2))
      <= (e*(N:V)^(-(1/2:V)))^(1/(4*Q-2)) :=rL h3.le c1 (by positivity)
    _=e^(1/(4*Q-2))*((N:V)^(-(1/2:V)))^(1/(4*Q-2)) :=mRp h4.le (by positivity)
    _=e^(1/(4*Q-2))*(N:V)^(-(1/2:V)*(1/(4*Q-2))):=by rw[<-rM h0.le]
    _<=e^(1/(4*Q-2))*(N:V)^(-ε):=by
       gcongr;dsimp only[ε];rw[neg_mul,neg_le_neg_iff];have g2:2*(4*Q-2)<=8*(2:V)^M:=(by linarith)
       calc
        1/(8*(2:V)^M)<=1/(2*(4*Q-2)) :=oD (by linarith) g2
        _=1/2*(1/(4*Q-2)):=by field_simp[d1.ne']
  calc
   L*o^(1/(4*Q-2))
     <= (5*(N:V))*(e^(1/(4*Q-2))*(N:V)^(-ε)):=by gcongr
   _=5*e^(1/(4*Q-2))*((N:V)*(N:V)^(-ε)):=by ring
   _=5*e^(1/(4*Q-2))*(N:V)^(1 - ε):=by
      congr 1
      conv_lhs=>arg 1;rw[<-rp1 (N:V)]
      rw[<-rA h0,sub_eq_add_neg]
 have m1:L^(1-1/Q)<=5*(N:V)^(1 - ε):=by
  have g9:0<=1-1/Q:=by rw[sNn,dL1 d3];exact g4
  have e6:1-1/Q<=1 - ε:=by dsimp only[ε];have:1/(8*(2:V)^M)<=1/Q:=oD d3 (by linarith);linarith
  calc
   L^(1-1/Q)
     <= (5*(N:V))^(1-1/Q):=rL e5.le d8 g9
   _=(5:V)^(1-1/Q)*(N:V)^(1-1/Q):=mRp (by norm_num) h0.le
   _<=5*(N:V)^(1 - ε):=by
      have h5:(5:V)^(1-1/Q)<=5:=by
       have f2:1-1/Q<=1:=by
        have:0<=1/Q:=by positivity
        linarith
       calc
        (5:V)^(1-1/Q)<=(5:V)^(1:V) :=rE (by norm_num) f2
        _=5:=rp1 5
      have hN:(N:V)^(1-1/Q)<=(N:V)^(1 - ε) :=rE e3 e6;exact mLm h5 hN (by positivity) (by norm_num)
 have m0:L*(L^2*o)^(-(1/(2*Q)))<=5*e^(-(1/(2*Q)))*(N:V)^(1 - ε):=by
  have c5:e*(N:V)^(1/4:V)<=L^2*o:=by
   have g7:(N:V)^(2-2*ε)<=L^2:=by
    calc
     (N:V)^(2-2*ε)
       = ((N:V)^(1 - ε))^(2:J):=by rw[<-rN,<-rM h0.le];congr 1;push_cast;ring
     _<=L^2:=pL (by positivity) hL_short.le 2
   have d2:(N:V)^(2-2*ε)*(e*(N:V)^(-(8/5:V)))<=L^2*o :=mLm g7 d7 (by positivity) (by positivity);have d6:(N:V)^(2-2*ε)*(e*(N:V)^(-(8/5:V))) =e*(N:V)^(2/5-2*ε):=(by rw[mul_left_comm,<-rA h0];congr 2;ring);rw[d6] at d2;have e7:e*(N:V)^(1/4:V)<=e*(N:V)^(2/5-2*ε):=(by gcongr;linarith);exact e7.trans d2
  have f5:(L^2*o)^(-(1/(2*Q)))<=e^(-(1/(2*Q)))*(N:V)^(-ε):=by
   rw[Real.rpow_neg (by positivity)]
   calc
    ((L^2*o)^(1/(2*Q)))⁻¹
      <= ((e*(N:V)^(1/4:V))^(1/(2*Q)))⁻¹ :=iAn (by positivity) (rL (by positivity) c5 (by positivity))
    _=(e^(1/(2*Q))*(N:V)^((1/4:V)*(1/(2*Q))))⁻¹:=by rw[mRp h4.le (by positivity),<-rM h0.le]
    _=e^(-(1/(2*Q)))*(N:V)^(-((1/4:V)*(1/(2*Q)))):=by rw[mul_inv,<-Real.rpow_neg h4.le,<-Real.rpow_neg h0.le]
    _<=e^(-(1/(2*Q)))*(N:V)^(-ε):=by
       gcongr;dsimp only[ε]
       calc
        1/(8*(2:V)^M)<=1/(8*Q) :=oD (by positivity) (by linarith)
        _=1/4*(1/(2*Q)):=by ring
  calc
   L*(L^2*o)^(-(1/(2*Q)))
     <= (5*(N:V))*(e^(-(1/(2*Q)))*(N:V)^(-ε)):=by gcongr
   _=5*e^(-(1/(2*Q)))*((N:V)*(N:V)^(-ε)):=by ring
   _=5*e^(-(1/(2*Q)))*(N:V)^(1 - ε):=by
      congr 1
      conv_lhs=>arg 1;rw[<-rp1 (N:V)]
      rw[<-rA h0,sub_eq_add_neg]
 calc
  ‖∑ n∈Ic A B,q5 (f n)‖
    <= C0*(L*o^(1/(4*Q-2))+L^(1-1/Q)+L*(L^2*o)^(-(1/(2*Q)))) :=h9
  _<=C0*(5*e^(1/(4*Q-2))*(N:V)^(1 - ε) +5*(N:V)^(1 - ε) +5*e^(-(1/(2*Q)))*(N:V)^(1 - ε)):=by gcongr
  _=C0*(5*e^(1/(4*Q-2))+5+5*e^(-(1/(2*Q))))*(N:V)^(1 - ε):=by ring
  _<=C1*(N:V)^(1 - ε):=by gcongr;exact mxR _ _
lemma vb (M:J) (r:1<=M) : ∃ C:V,0<C/\∃ N0:J,16<=N0/\∀(N:J),N0<=N -> ∀(A B:J),N/4<=A->A<=B->B<=5*N -> ∀(t:V),(N:V)^(2/5:V)<=|t|->|t|<=(N:V)^((M:V)+1/2) -> ‖∑ n∈Ic A B,Ce (Ci*(t:I)*(l (n:V):I))‖ <= C*(N:V)^(1-1/(8*(2:V)^M)):=by
 have a2:∀ q:J,∃ C:V,∃ N0:J,0<C/\16<=N0 /\(q<M->∀(N:J),N0<=N ->∀(A B:J),N/4<=A->A<=B->B<=5*N ->∀(t:V),(N:V)^((q:V)+2/5)<=|t|->|t|<=(N:V)^((q:V)+3/2) ->‖∑ n∈Ic A B,Ce (Ci*(t:I)*(l (n:V):I))‖ <=C*(N:V)^(1-1/(8*(2:V)^M))):=by
  intro q
  by_cases hq:q<M
  . obtain⟨C,hC,N0,c1,h⟩:=vg q M hq;exact⟨C,N0,hC,c1,fun _=>h⟩
  . exact⟨1,16,zero_lt_one,le_rfl,fun h=>absurd h hq⟩
 choose Cf N0f hCf hN0f hbound using a2
 let h0:V:=(Rg M).sup' ⟨0,mr.mpr r⟩ Cf;let o:J:=(Rg M).sup' ⟨0,mr.mpr r⟩ N0f;have h8:0<h0:=ltL (hCf 0) (Finset.le_sup' Cf (mr.mpr r));have e:16<=o:=(hN0f 0).trans (Finset.le_sup' N0f (mr.mpr r));refine⟨h0,h8,o,e,fun N hN A B hNA hAB hB5 t ht_lo ht_hi=>?_⟩;have c2:16<=N:=e.trans hN
 have h3:(1:V)<(N:V):=by exact_mod_cast (by omega:1<N)
 have h7:∃ q<M,(N:V)^((q:V)+2/5)<=|t|/\|t|<=(N:V)^((q:V)+3/2):=by
  have h4:∀ k:J,1<=k->k<=M ->|t|<=(N:V)^((k:V)+1/2) ->∃ q<k,(N:V)^((q:V)+2/5)<=|t|/\|t|<=(N:V)^((q:V)+3/2):=by
   intro k hk
   induction k with
   | zero=>omega
   | succ k ihk =>
    intro c3 h9
    by_cases hk0:k=0
    . subst hk0;refine⟨0,Nat.zero_lt_one,?_,?_⟩
      . simpa using ht_lo
      . convert h9 using 2;norm_num
    . by_cases hle:|t|<=(N:V)^((k:V)+1/2)
      . obtain⟨q,hq,h1,h2⟩:=ihk (by omega) (by omega) hle;exact⟨q,by omega,h1,h2⟩
      . push Not at hle;refine⟨k,Nat.lt_succ_self k,?_,?_⟩
        . have h1:(N:V)^((k:V)+2/5)<=(N:V)^((k:V)+1/2) :=rE h3.le (by linarith);exact h1.trans hle.le
        . convert h9 using 2;push_cast;ring
  exact h4 M r le_rfl ht_hi
 obtain⟨q,a1,h5,h6⟩:=h7;have m:q∈Rg M:=mr.mpr a1;have h1:=hbound q a1 N ((Finset.le_sup' N0f m).trans hN) A B hNA hAB hB5 t h5 h6;exact h1.trans (mR (Finset.le_sup' Cf m) (by positivity))
lemma v8 {A B:J} {w:J->V} {z:J->I} {S:V} (e:A<=B) (_hS:0<=S) (h:∀ k,A<=k->k<=B->‖∑ n∈Ic A k,z n‖<=S) : ‖∑ n∈Ic A B,(w n:I)*z n‖ <= (|w B|+∑ n∈I0 A B,|w (n+1)-w n|)*S:=by
 let P:J->I:=fun k=>∑ n∈Ic A k,z n
 have o:∑ n∈Ic A B,(w n:I)*z n =(w B:I)*P B - ∑ n∈I0 A B,((w (n+1)-w n:V):I)*P n:=by
  clear h
  induction B,e using Nat.le_induction with
  | base=>simp[P]
  | succ B e ih =>
   have m:Ic A (B+1)=insert (B+1) (Ic A B):=(by ext n;simp only[mi,mIn];omega);have r:I0 A (B+1)=insert B (I0 A B):=(by ext n;simp only[mI0,mIn];omega)
   have h0:P (B+1)=P B+z (B+1):=by dsimp only[P];rw[m,sIn (by simp only[mi];omega),add_comm]
   rw[m,sIn (by simp only[mi];omega),ih,r,sIn (by simp only[mI0];omega),h0];push_cast;ring
 rw[o]
 calc
  ‖(w B:I)*P B - ∑ n∈I0 A B,((w (n+1)-w n:V):I)*P n‖
    <= ‖(w B:I)*P B‖+‖∑ n∈I0 A B,((w (n+1)-w n:V):I)*P n‖ :=nSb _ _
  _<=|w B| * ‖P B‖+∑ n∈I0 A B,|w (n+1)-w n| * ‖P n‖:=by
     refine aLa ?_ ?_
     . rw[nMl,cR,rNa]
     . calc
        ‖∑ n∈I0 A B,((w (n+1)-w n:V):I)*P n‖
          <= ∑ n∈I0 A B,‖((w (n+1)-w n:V):I)*P n‖:=nSm _ _
        _=∑ n∈I0 A B,|w (n+1)-w n| * ‖P n‖:=by refine sc rfl fun n _=>?_;rw[nMl,cR,rNa]
  _<=|w B| * S+∑ n∈I0 A B,|w (n+1)-w n| * S:=by refine aLa (mL (h B e le_rfl) (abs_nonneg _)) ?_;refine sls fun n hn=>?_;simp only[mI0] at hn;exact mL (h n hn.1 hn.2.le) (abs_nonneg _)
  _=(|w B|+∑ n∈I0 A B,|w (n+1)-w n|)*S:=by rw[<-sm,add_mul]
lemma w6 (M:J) (hM:1<=M) : ∃ C:V,0<C/\∃ A0:J,16<=A0/\∀(A B:J),A0<=A->A<=B->B<=5*A -> ∀(t:V),(A:V)^(2/5:V)<=|t|->|t|<=(A:V)^((M:V)+1/2) -> ‖∑ n∈Io A B, ((n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)))‖ <= C*(A:V)^(-(1/(8*(2:V)^M))):=by
 obtain⟨C,hC,N0,a1,h4⟩:=vb M hM;refine⟨C,hC,N0,a1,fun A B hA hAB hB5 t ht_lo ht_hi=>?_⟩
 by_cases hABeq:A=B
 . subst hABeq;simp;positivity
 have o:A+1<=B:=(by omega);have m:Io A B=Ic (A+1) B:=(by ext n;simp only[mo,mi];omega);rw[m];have h6:∑ n∈Ic (A+1) B,((n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))) =∑ n∈Ic (A+1) B,((((n:V)⁻¹:V):I)*Ce (Ci*((-t:V):I)*(l (n:V):I))):=(by refine sc rfl fun n _=>?_;push_cast;congr 2;ring);rw[h6];set S:V:=C*(A:V)^(1-1/(8*(2:V)^M));have hS:0<=S:=(by dsimp only[S];positivity)
 have h2:∀ k,A+1<=k->k<=B ->‖∑ n∈Ic (A+1) k,Ce (Ci*((-t:V):I)*(l (n:V):I))‖<=S:=by intro k h9 c1;exact h4 A hA (A+1) k (by omega) h9 (by omega) (-t) (by simpa using ht_lo) (by simpa using ht_hi)
 have h3:=v8 (A:=A+1) (B:=B)
  (w:=fun n=>(n:V)⁻¹)
  (z:=fun n=>Ce (Ci*((-t:V):I)*(l (n:V):I)))
  o hS h2
 have h:(0:V)<(A:V):=by exact_mod_cast (by omega:0<A)
 have h5:|(B:V)⁻¹|+∑ n∈I0 (A+1) B,|((n+1:J):V)⁻¹ - (n:V)⁻¹|<=(A:V)⁻¹:=by
  have h0:(0:V)<(B:V):=by exact_mod_cast (by omega:0<B)
  rw[aPs (inv_pos.mpr h0)]
  have h1:∀ n∈I0 (A+1) B,|((n+1:J):V)⁻¹ - (n:V)⁻¹|=(n:V)⁻¹ - ((n+1:J):V)⁻¹:=by
   intro n hn;simp only[mI0] at hn
   have r:(0:V)<(n:V):=by exact_mod_cast (by omega:0<n)
   have h8:((n+1:J):V)⁻¹<=(n:V)⁻¹ :=iAn r (by exact_mod_cast Nat.le_succ n);rw[abs_of_nonpos (by linarith),neg_sub]
  rw[sc rfl h1]
  have e:∀ C:J,A+1<=C ->∑ n∈I0 (A+1) C,((n:V)⁻¹ - ((n+1:J):V)⁻¹) =((A+1:J):V)⁻¹ - (C:V)⁻¹:=by
   intro C a2
   induction C,a2 using Nat.le_induction with
   | base=>simp
   | succ C hAC' ih =>
    have h7:I0 (A+1) (C+1)=insert C (I0 (A+1) C):=(by ext n;simp only[mI0,mIn];omega);rw[h7,sIn (by simp only[mI0];omega),ih];ring
  rw[e B o];have h8:((A+1:J):V)⁻¹<=(A:V)⁻¹:=iAn h (by exact_mod_cast Nat.le_succ A);linarith
 calc
  ‖∑ n∈Ic (A+1) B,((((n:V)⁻¹:V):I)*Ce (Ci*((-t:V):I)*(l (n:V):I)))‖
    <= (|(B:V)⁻¹|+∑ n∈I0 (A+1) B,|((n+1:J):V)⁻¹ - (n:V)⁻¹|)*S:=h3
  _<=(A:V)⁻¹*S:=mR h5 hS
  _=C*((A:V)^(-1:V)*(A:V)^(1-1/(8*(2:V)^M))):=by dsimp only[S];rw[Real.rpow_neg_one];ring
  _=C*(A:V)^(-(1/(8*(2:V)^M))):=by rw[<-rA h];congr 2;ring
end S1a
section S2
open BigOperators MeasureTheory
open scoped FourierTransform ContDiff
lemma um (K:J) : ∑ k∈Ic 1 K,(1:V)/((k:V)^2)<=2:=by
 by_cases hK:K=0
 . subst hK;simp
 have h7:1<=K:=(by omega);have m:Ic 1 K=insert 1 (Ic 2 K):=(by ext k;simp only[mi,mIn];omega);rw[m,sIn (by simp)]
 have h6:∑ k∈Ic 2 K,(1:V)/((k:V)^2)<=1:=by
  have o:∀ k∈Ic 2 K,(1:V)/((k:V)^2)<=1/((k-1:J):V)-1/(k:V):=by
   intro k hk;simp only[mi] at hk
   have e:(0:V)<(k:V):=by exact_mod_cast (by omega:0<k)
   have h:(0:V)<((k-1:J):V):=by exact_mod_cast (by omega:0<k-1)
   have h0:((k-1:J):V)=(k:V)-1:=by rw[cSb (by omega:1<=k),c1n]
   rw[h0] at h ⊢;have h2:1/((k:V)-1)-1/(k:V)=1/(((k:V)-1)*(k:V)):=(by field_simp[e.ne',h.ne'];ring);rw[h2];exact oD (mPs h e) (by nlinarith)
  have r:∑ k∈Ic 2 K,(1/((k-1:J):V)-1/(k:V))<=1:=by
   by_cases hK2:K<2
   . have:Ic 2 K=∅:=Finset.Icc_eq_empty (by omega);rw[this];simp
   push Not at hK2
   have h4:∀ M:J,2<=M ->∑ k∈Ic 2 M,(1/((k-1:J):V)-1/(k:V))=1-1/(M:V):=by
    intro M h5
    induction M,h5 using Nat.le_induction with
    | base=>norm_num
    | succ M hM2' ih =>
     have h3:Ic 2 (M+1)=insert (M+1) (Ic 2 M):=(by ext k;simp only[mi,mIn];omega);rw[h3,sIn (by simp only[mi];omega),ih]
     have:M+1-1=M:=by omega
     rw[this];ring
   rw[h4 K hK2]
   have:0<=1/(K:V):=by positivity
   linarith
  exact (sls o).trans r
 have h1:(1:V)/((1:J):V)^2=1:=(by norm_num);linarith
lemma y6 {m n B:J} (a2:1<=m) (c5:1<=n) (h5:m<=B) (a1:n<=B) : |(n:V)-(m:V)|/(B:V)<=|l ((n:V)/(m:V))|:=by
 have r:(0:V)<(m:V):=(by positivity);have o:(0:V)<(n:V):=(by positivity);have c2:(0:V)<(B:V):=(by have:1<=B:=a2.trans h5;positivity)
 have e:∀ x y:V,0<x->x<=y->(y-x)/y<=l (y/x):=by
  intro x y hx h9;have hy:0<y:=ltL hx h9
  have h1:l (x/y)<=x/y-1:=by have h4:=Real.add_one_le_exp (x/y-1);have c1:x/y-1+1=x/y:=(by ring);rw[c1] at h4;have h7:=lL (dPs hx hy) h4;rwa[lEx] at h7
  have h8:l (y/x)=-l (x/y):=(by rw[<-lIv,inv_div]);rw[h8];have h2:(y-x)/y=1-x/y:=(by field_simp[hy.ne']);linarith
 rcases le_total m n with hmn | hnm
 . have h3:(m:V)<=(n:V):=by exact_mod_cast hmn
   have c3:(n:V)<=(B:V):=(by exact_mod_cast a1);have h1:=e (m:V) (n:V) r h3;have h:0<=l ((n:V)/(m:V)) :=lN ((oLd r).mpr h3);rw[aN (by linarith),aN h]
   calc
    ((n:V)-(m:V))/(B:V)
      <= ((n:V)-(m:V))/(n:V):=by gcongr
    _<=l ((n:V)/(m:V)):=h1
 . have h0:(n:V)<=(m:V):=by exact_mod_cast hnm
   have c4:(m:V)<=(B:V):=(by exact_mod_cast h5);have h1:=e (n:V) (m:V) o h0;have h:0<=l ((m:V)/(n:V)) :=lN ((oLd o).mpr h0);have h6:l ((n:V)/(m:V))=-l ((m:V)/(n:V)):=(by rw[<-lIv,inv_div]);rw[abs_of_nonpos (by linarith),neg_sub,h6,aNg,aN h]
   calc
    ((m:V)-(n:V))/(B:V)
      <= ((m:V)-(n:V))/(m:V):=by gcongr
    _<=l ((m:V)/(n:V)):=h1
lemma z0 (L h:V) (hL:0<L) : ∫ t in (-L)..L,(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(h:I))) = if h=0 then (L:I) else (((2*(1-Real.cos (L*h))/(L*h^2):V):I)):=by
 have o:Ct (fun t:V=>(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(h:I)))):=by fun_prop
 have h5:=(iA
  (a:=-L) (b:=0) (c:=L)
  (o.intervalIntegrable (μ:=volume) _ _) (o.intervalIntegrable (μ:=volume) _ _)).symm
 rw[h5]
 have h7:∫ t in (-L)..(0:V),(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(h:I))) =∫ t in (0:V)..L,(((1-t/L:V):I)*Ce (-Ci*(t:I)*(h:I))):=by
  have h0:=intervalIntegral.integral_comp_neg (a:=0) (b:=L)
   (f:=fun t:V=>(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(h:I))))
  rw[neg_zero] at h0;rw[<-h0];refine intervalIntegral.integral_congr fun t ht=>?_;rw[Set.uIcc_of_le hL.le] at ht;simp only[aNg,aN ht.1];congr 2;push_cast;ring
 have h6:∫ t in (0:V)..L,(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(h:I))) =∫ t in (0:V)..L,(((1-t/L:V):I)*Ce (Ci*(t:I)*(h:I))):=(by refine intervalIntegral.integral_congr fun t ht=>?_;rw[Set.uIcc_of_le hL.le] at ht;simp only[aN ht.1]);rw[h7,h6];have c1:Ct (fun t:V=>(((1-t/L:V):I)*Ce (-Ci*(t:I)*(h:I)))):=(by fun_prop);have a2:Ct (fun t:V=>(((1-t/L:V):I)*Ce (Ci*(t:I)*(h:I)))):=(by fun_prop);rw[<-intervalIntegral.integral_add (c1.intervalIntegrable _ _) (a2.intervalIntegrable _ _)]
 have a1:∀ t:V,(((1-t/L:V):I)*Ce (-Ci*(t:I)*(h:I))) +(((1-t/L:V):I)*Ce (Ci*(t:I)*(h:I))) =(((2*(1-t/L)*Real.cos (t*h):V):I)):=by
  intro t
  have h1:Ce (Ci*(t:I)*(h:I))+Ce (-Ci*(t:I)*(h:I)) =(2*Real.cos (t*h):I):=by have ha:Ci*(t:I)*(h:I)=((t*h:V):I)*Ci:=(by push_cast;ring);have hb:-Ci*(t:I)*(h:I)=((-(t*h):V):I)*Ci:=(by push_cast;ring);rw[ha,hb,Complex.exp_mul_I,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin,<-Complex.ofReal_cos,<-Complex.ofReal_sin,Real.cos_neg,Real.sin_neg];push_cast;ring
  calc
   (((1-t/L:V):I)*Ce (-Ci*(t:I)*(h:I))) +(((1-t/L:V):I)*Ce (Ci*(t:I)*(h:I)))
     = ((1-t/L:V):I) *(Ce (Ci*(t:I)*(h:I))+Ce (-Ci*(t:I)*(h:I))):=by ring
   _=((1-t/L:V):I)*(2*Real.cos (t*h):I):=by rw[h1]
   _=(((2*(1-t/L)*Real.cos (t*h):V):I)):=by push_cast;ring
 simp_rw[a1,intervalIntegral.integral_ofReal]
 split_ifs with hξ
 . subst hξ;congr 1;simp only[mul_zero,Real.cos_zero,mul_one]
   have hF:∀ t∈Set.uIcc (0:V) L,HD (fun x:V=>2*x-x^2/L) (2*(1-t/L)) t:=by intro t _;have h1:HD (fun x:V=>2*x) (2*1) t:=(hasDerivAt_id t).const_mul 2;have h2:HD (fun x:V=>x^2/L) (((2:J)*t^(2-1))/L) t :=(hasDerivAt_pow 2 t).div_const L;have e:=h1.sub h2;have r:2*1-((2:J)*t^(2-1))/L=2*(1-t/L):=(by norm_num;ring);exact r ▸ e
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop:Ct (fun t:V=>2*(1-t/L))).intervalIntegrable _ _)]
   field_simp[hL.ne'];ring
 . congr 1
   let F:V->V:=fun t =>
    2*(1-t/L)*Real.sin (t*h)/h-2*Real.cos (t*h)/(L*h^2)
   have hF:∀ t∈Set.uIcc (0:V) L,HD F (2*(1-t/L)*Real.cos (t*h)) t:=by
    intro t _;have m:HD (fun x:V=>x*h) (1*h) t:=(hasDerivAt_id t).mul_const h;rw[one_mul] at m;have h9:HD (fun x:V=>Real.sin (x*h)) (Real.cos (t*h)*h) t:=(by change HD (Real.sin ∘ fun x:V=>x*h) (Real.cos (t*h)*h) t;exact (Real.hasDerivAt_sin (t*h)).comp t m);have h8:HD (fun x:V=>Real.cos (x*h)) (-Real.sin (t*h)*h) t:=(by change HD (Real.cos ∘ fun x:V=>x*h) (-Real.sin (t*h)*h) t;exact (Real.hasDerivAt_cos (t*h)).comp t m)
    have c2:HD (fun x:V=>2*(1-x/L)) (-(2/L)) t:=by have ha:HD (fun x:V=>1-x/L) (0-1/L) t :=(hasDerivAt_const t (1:V)).sub ((hasDerivAt_id t).div_const L);have hb:=ha.const_mul 2;have r:2*(0-1/L)=-(2/L):=(by ring);exact r ▸ hb
    have h4:=(c2.mul h9).div_const h;have h3:=(h8.const_mul 2).div_const (L*h^2);have e:=h4.sub h3
    have r:(-(2/L)*Real.sin (t*h)+2*(1-t/L)*(Real.cos (t*h)*h))/h -
      2*(-Real.sin (t*h)*h)/(L*h^2)=2*(1-t/L)*Real.cos (t*h):=by
     field_simp[hL.ne',hξ];ring
    exact r ▸ e
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop:Ct (fun t:V=>2*(1-t/L)*Real.cos (t*h))).intervalIntegrable _ _)]
   dsimp only[F];rw[div_self hL.ne',sub_self,mul_zero,zero_mul,zero_div,zero_sub,zero_mul,Real.sin_zero,mul_zero,zero_div,Real.cos_zero,mul_one,zero_sub];ring
lemma qu {A B:J} {T:V} {a:J->I} (hA:1<=A) (_hAB:A<=B) (hT:0<T) : ∫ t in (-T)..T,‖∑ n∈Io A B,a n*Ce (-Ci*(t:I)*(l (n:V):I))‖^2 <= 20*(T+(B:V))*∑ n∈Io A B,‖a n‖^2:=by
 let D:V->I:=fun t =>
  ∑ n∈Io A B,a n*Ce (-Ci*(t:I)*(l (n:V):I))
 have r:Ct D:=(by dsimp only[D];refine kS _ fun n _=>?_;fun_prop);set T':V:=max T (B:V);have c8:T<=T':=mxL _ _;have f5:(B:V)<=T':=mxR _ _;have a2:0<T':=ltL hT c8;set L:V:=2*T';have h0:0<L:=(by positivity);let w:V->V:=fun t=>2*(1 - |t|/L);have h3:Ct w:=(by dsimp only[w];fun_prop)
 have d7:∫ t in (-T)..T,‖D t‖^2<=∫ t in (-L)..L,w t*‖D t‖^2:=by
  have h1:∫ t in (-T)..T,‖D t‖^2<=∫ t in (-T)..T,w t*‖D t‖^2:=by
   refine iMo (by linarith)
    ((r.norm.pow 2).intervalIntegrable _ _)
    ((h3.mul (r.norm.pow 2)).intervalIntegrable _ _) fun t ht=>?_
   have e6:1<=w t:=by
    dsimp only[w,L];have d6:|t|<=T:=abs_le.mpr ht
    have g8:|t|/(2*T')<=1/2:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    linarith
   nlinarith[sq0 ‖D t‖]
  have h9:∀ t∈SI (-L) L,0<=w t*‖D t‖^2:=by
   intro t ht;have e6:0<=w t:=(by dsimp only[w];have d6:|t|<=L:=abs_le.mpr ht;have:|t|/L<=1:=(dL1 h0).mpr d6;linarith);exact mNn e6 (sq0 _)
  have h2:∫ t in (-T)..T,w t*‖D t‖^2<=∫ t in (-L)..L,w t*‖D t‖^2:=by have e9:IntervalIntegrable (fun t=>w t*‖D t‖^2) volume (-L) (-T) :=(h3.mul (r.norm.pow 2)).intervalIntegrable _ _;have e8:IntervalIntegrable (fun t=>w t*‖D t‖^2) volume (-T) T :=(h3.mul (r.norm.pow 2)).intervalIntegrable _ _;have f9:IntervalIntegrable (fun t=>w t*‖D t‖^2) volume T L :=(h3.mul (r.norm.pow 2)).intervalIntegrable _ _;have g4:=iA e9 e8;have g3:=iA (e9.trans e8) f9;have g7:0<=∫ t in (-L)..(-T),w t*‖D t‖^2 :=intervalIntegral.integral_nonneg (by linarith) fun t ht=>h9 t ⟨ht.1,by linarith[ht.2]⟩;have g6:0<=∫ t in T..L,w t*‖D t‖^2 :=intervalIntegral.integral_nonneg (by linarith) fun t ht=>h9 t ⟨by linarith[ht.1],ht.2⟩;linarith
  exact h1.trans h2
 set e:=Io A B
 let K:V->I:=fun o =>
  ∫ t in (-L)..L,((w t:I)*Ce (Ci*(t:I)*(o:I)))
 have d0:∫ t in (-L)..L,w t*‖D t‖^2 =(∑ m∈e,∑ n∈e,a m*star (a n)*K (l ((n:V)/(m:V)))).re:=by
  have e1:∀ t:V,((w t*‖D t‖^2:V):I) =∑ m∈e,∑ n∈e,a m*star (a n)*((w t:I)*Ce (Ci*(t:I)*(l ((n:V)/(m:V)):I))):=by
   intro t;have f3:((‖D t‖^2:V):I)=D t*star (D t):=(by rw[Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]);rw[Complex.ofReal_mul,f3];dsimp only[D];rw[sm,ms];refine sc rfl fun m hm=>?_;rw[star_sum,ms,ms];refine sc rfl fun n hn=>?_;simp only[e,mo] at hm hn
   have h5:(0:V)<(m:V):=by exact_mod_cast (by omega:0 < m)
   have c3:(0:V)<(n:V):=by exact_mod_cast (by omega:0<n)
   have c4:star (a n*Ce (-Ci*(t:I)*(l (n:V):I))) =star (a n)*Ce (Ci*(t:I)*(l (n:V):I)):=by
    rw[star_mul',Complex.star_def,<-Complex.exp_conj];congr 2
    have:-Ci*(t:I)*(l (n:V):I) =-((t*l (n:V):V):I)*Ci:=by push_cast;ring
    rw[this,map_mul,map_neg,cjR,cjI];push_cast;ring
   rw[c4];have c7:Ce (-Ci*(t:I)*(l (m:V):I)) *Ce (Ci*(t:I)*(l (n:V):I)) =Ce (Ci*(t:I)*(l ((n:V)/(m:V)):I)):=(by rw[<-Complex.exp_add,lDv2 c3.ne' h5.ne'];congr 1;push_cast;ring)
   calc
    (w t:I)*(a m*Ce (-Ci*(t:I)*(l (m:V):I)) *(star (a n)*Ce (Ci*(t:I)*(l (n:V):I))))
      = a m*star (a n)*((w t:I) *(Ce (-Ci*(t:I)*(l (m:V):I)) *Ce (Ci*(t:I)*(l (n:V):I)))):=by ring
    _=a m*star (a n) *((w t:I)*Ce (Ci*(t:I)*(l ((n:V)/(m:V)):I))):=by rw[c7]
  have e2:((∫ t in (-L)..L,w t*‖D t‖^2:V):I) =∑ m∈e,∑ n∈e,a m*star (a n)*K (l ((n:V)/(m:V))):=by
   rw[<-intervalIntegral.integral_ofReal];simp_rw[e1];rw[intervalIntegral.integral_finsetSum]
   . refine sc rfl fun m _=>?_;rw[intervalIntegral.integral_finsetSum]
     . refine sc rfl fun n _=>?_;exact iIm _ _
     . intro n _;exact (by fun_prop:Ct _).intervalIntegrable _ _
   . intro m _
     refine Continuous.intervalIntegrable (kS _ fun n _=>by fun_prop) _ _
  have f6:=congrArg Complex.re e2;simpa only[Complex.ofReal_re] using f6
 have c2:∀ o:V,K o =if o=0 then (2*L:I)
   else (((4*(1-Real.cos (L*o))/(L*o^2):V):I)):=by
  intro o;dsimp only[K,w];have f1:∀ t:V,((2*(1 - |t|/L):V):I)*Ce (Ci*(t:I)*(o:I)) =(2:I)*(((1 - |t|/L:V):I)*Ce (Ci*(t:I)*(o:I))):=(by intro t;push_cast;ring);simp_rw[f1];rw[iIm,z0 L o h0]
  split_ifs
  . ring
  . push_cast;ring
 have c1:∀ o:V,‖K o‖<=if o=0 then 2*L else 8/(L*o^2):=by
  intro o;rw[c2 o]
  split_ifs with hξ
  . have:(2:I)*(L:I)=((2*L:V):I):=by push_cast;ring
    rw[this,cR,rNa,aPs (by positivity)]
  . rw[cR,rNa];have h1:0<=1-Real.cos (L*o):=(by linarith[Real.cos_le_one (L*o)]);have h2:1-Real.cos (L*o)<=2:=(by linarith[Real.neg_one_le_cos (L*o)]);rw[aN (by positivity)];have f2:0<L*o^2:=mPs h0 (sq_pos_of_ne_zero hξ);exact dR (by linarith) f2.le
 have d4:∀ m∈e,∑ n∈e,‖K (l ((n:V)/(m:V)))‖<=20*(T+(B:V)):=by
  intro m hm;simp only[e,mo] at hm;have e7:1<=m:=(by omega);have h5:(0:V)<(m:V):=(by positivity);have h6:(0:V)<(B:V):=(by have:1<=B:=e7.trans hm.2;positivity);have d9:∑ n∈e,‖K (l ((n:V)/(m:V)))‖ =‖K 0‖+∑ n∈e.erase m,‖K (l ((n:V)/(m:V)))‖:=(by rw[<-Finset.add_sum_erase e _ (mo.mpr hm),div_self h5.ne',l1]);rw[d9];have g2:‖K 0‖<=4*T':=(by have:=c1 0;simp only[↓reduceIte,L] at this;linarith)
  have g5:∑ n∈e.erase m,‖K (l ((n:V)/(m:V)))‖<=16*(B:V)^2/T':=by
   have e3:∀ n∈e.erase m,‖K (l ((n:V)/(m:V)))‖<=4*(B:V)^2/(T'*((n:V)-(m:V))^2):=by
    intro n hn;obtain⟨d2,d5⟩:=Finset.mem_erase.mp hn;simp only[e,mo] at d5;have f7:1<=n:=(by omega);have c3:(0:V)<(n:V):=(by positivity);have h4:(n:V)-(m:V)≠0:=(by intro h8;have:(n:V)=(m:V):=sub_eq_zero.mp h8;exact d2 (Nat.cast_injective this));have a1:=y6 e7 f7 hm.2 d5.2;have c6:0 < |l ((n:V)/(m:V))| :=ltL (dPs (abs_pos.mpr h4) h6) a1;have c9:l ((n:V)/(m:V))≠0:=abs_pos.mp c6;have h1:=c1 (l ((n:V)/(m:V)));rw[if_neg c9] at h1
    have d8:(((n:V)-(m:V))/(B:V))^2<=(l ((n:V)/(m:V)))^2:=by rw[dPw,<-sq_abs ((n:V)-(m:V)),<-dPw,<-sq_abs (l _)];exact pL (by positivity) a1 2
    calc
     ‖K (l ((n:V)/(m:V)))‖
       <= 8/(L*(l ((n:V)/(m:V)))^2):=h1
     _<=8/(L*(((n:V)-(m:V))/(B:V))^2):=by
        exact dL (by norm_num)
         (mPs h0 (sq_pos_of_ne_zero (div_ne_zero h4 h6.ne')))
         (mL d8 h0.le)
     _=4*(B:V)^2/(T'*((n:V)-(m:V))^2):=by dsimp only[L];field_simp[a2.ne',h6.ne',h4];ring
   have f4:∑ n∈e.erase m,(1:V)/(((n:V)-(m:V))^2)<=4:=by
    have e4:e.erase m =(e.filter (m<·))∪(e.filter (· < m)):=by
     ext n;simp only[Finset.mem_erase,mUn,mf];constructor
     . rintro⟨d2,h7⟩
       rcases lt_or_gt_of_ne d2 with h | h
       . right;exact⟨h7,h⟩
       . left;exact⟨h7,h⟩
     . rintro (⟨h7,d3⟩ | ⟨h7,d3⟩)
       . exact⟨d3.ne',h7⟩
       . exact⟨d3.ne,h7⟩
    have e5:Disjoint (e.filter (m<·)) (e.filter (· < m)):=(by rw[dLf];intro n h1 h2;simp only[mf] at h1 h2;omega);rw[e4,sUn e5]
    have g9:∑ n∈e.filter (m<·),(1:V)/(((n:V)-(m:V))^2)<=2:=by
     have c5:∑ n∈e.filter (m<·),(1:V)/(((n:V)-(m:V))^2) =∑ k∈(e.filter (m<·)).image (fun n=>n-m),(1:V)/((k:V)^2):=by
      rw[Finset.sum_image]
      . refine sc rfl fun n hn=>?_;simp only[mf] at hn;rw[cSb hn.2.le]
      . intro x hx y hy h8;simp only[Finset.mem_coe,mf] at hx hy;dsimp only at h8;omega
     rw[c5]
     refine (ssn ?_ (fun _ _ _=>by positivity)).trans
      (um B)
     intro k hk
     rcases Finset.mem_image.mp hk with ⟨n,hn,rfl⟩
     simp only[mf,e,mo] at hn;exact mi.mpr ⟨by omega,by omega⟩
    have k0:∑ n∈e.filter (· < m),(1:V)/(((n:V)-(m:V))^2)<=2:=by
     have c5:∑ n∈e.filter (· < m),(1:V)/(((n:V)-(m:V))^2) =∑ k∈(e.filter (· < m)).image (fun n=>m-n),(1:V)/((k:V)^2):=by
      rw[Finset.sum_image]
      . refine sc rfl fun n hn=>?_;simp only[mf] at hn;rw[cSb hn.2.le];ring_nf
      . intro x hx y hy h8;simp only[Finset.mem_coe,mf] at hx hy;dsimp only at h8;omega
     rw[c5]
     refine (ssn ?_ (fun _ _ _=>by positivity)).trans
      (um B)
     intro k hk
     rcases Finset.mem_image.mp hk with ⟨n,hn,rfl⟩
     simp only[mf,e,mo] at hn;exact mi.mpr ⟨by omega,by omega⟩
    linarith
   calc
    ∑ n∈e.erase m,‖K (l ((n:V)/(m:V)))‖
      <= ∑ n∈e.erase m,(4*(B:V)^2/T')*(1/(((n:V)-(m:V))^2)):=by refine sls fun n hn=>?_;have h1:=e3 n hn;have h8:(4*(B:V)^2/T')*(1/(((n:V)-(m:V))^2)) =4*(B:V)^2/(T'*((n:V)-(m:V))^2):=(by rw[div_mul_div_comm,mul_one]);linarith
    _=(4*(B:V)^2/T')*∑ n∈e.erase m,(1:V)/(((n:V)-(m:V))^2):=by rw[<-ms]
    _<=(4*(B:V)^2/T')*4:=by gcongr
    _=16*(B:V)^2/T':=by ring
  have g0:T'<=T+(B:V):=max_le (by linarith) (by linarith);have g1:16*(B:V)^2/T'<=16*(B:V):=(by rw[dLv a2];nlinarith);linarith
 have d1:∀ o:V,‖K (-o)‖=‖K o‖:=by
  intro o;rw[c2 (-o),c2 o]
  by_cases hξ:o=0
  . simp[hξ]
  . simp[hξ,neg_ne_zero.mpr hξ,Real.cos_neg]
 have e0:(∑ m∈e,∑ n∈e,a m*star (a n)*K (l ((n:V)/(m:V)))).re <=20*(T+(B:V))*∑ m∈e,‖a m‖^2:=by
  calc
   (∑ m∈e,∑ n∈e,a m*star (a n)*K (l ((n:V)/(m:V)))).re
     <= ‖∑ m∈e,∑ n∈e,a m*star (a n)*K (l ((n:V)/(m:V)))‖ :=Complex.re_le_norm _
   _<=∑ m∈e,∑ n∈e,‖a m‖*‖a n‖*‖K (l ((n:V)/(m:V)))‖:=by refine (nSm _ _).trans (sls fun m _=>?_);refine (nSm _ _).trans (sls fun n _=>?_);rw[nMl,nMl,norm_star]
   _<=∑ m∈e,∑ n∈e,((‖a m‖^2+‖a n‖^2)/2)*‖K (l ((n:V)/(m:V)))‖:=by refine sls fun m _=>sls fun n _=>?_;have f8:‖a m‖*‖a n‖<=(‖a m‖^2+‖a n‖^2)/2:=(by nlinarith[sq0 (‖a m‖ - ‖a n‖)]);exact mR f8 (nNn _)
   _=(1/2:V)*(∑ m∈e,‖a m‖^2*∑ n∈e,‖K (l ((n:V)/(m:V)))‖) +(1/2:V)*(∑ n∈e,‖a n‖^2*∑ m∈e,‖K (l ((n:V)/(m:V)))‖):=by
      have h1:∀ m n,((‖a m‖^2+‖a n‖^2)/2)*‖K (l ((n:V)/(m:V)))‖ =(1/2)*(‖a m‖^2*‖K (l ((n:V)/(m:V)))‖) +(1/2)*(‖a n‖^2*‖K (l ((n:V)/(m:V)))‖):=fun m n=>by ring
      simp_rw[h1];simp only[sA,<-ms];congr 2;rw[sC];exact sc rfl fun n _=>(ms _ _ _).symm
   _<=(1/2:V)*(∑ m∈e,‖a m‖^2*(20*(T+(B:V)))) +(1/2:V)*(∑ n∈e,‖a n‖^2*(20*(T+(B:V)))):=by
      refine aLa (mL ?_ (by norm_num))
       (mL ?_ (by norm_num))
      . refine sls fun m hm=>mL (d4 m hm) (sq0 _)
      . refine sls fun n hn=>mL ?_ (sq0 _)
        have f0:∑ m∈e,‖K (l ((n:V)/(m:V)))‖ =∑ m∈e,‖K (l ((m:V)/(n:V)))‖:=by
         refine sc rfl fun m _=>?_
         have:l ((n:V)/(m:V))=-l ((m:V)/(n:V)):=by rw[<-lIv,inv_div]
         rw[this,d1]
        rw[f0];exact d4 n hn
   _=20*(T+(B:V))*∑ m∈e,‖a m‖^2:=by rw[<-sm];ring
 exact d7.trans (d0 ▸ e0)
lemma v4 {W:V->V} (h5:∀ x,0<=W x) (c5:∀ x,W x<=1) (e0:∀ x,1<=x->x<=4->W x=1) {M N N0:J} {C_vdc ε_M:V} (k3:4<=N) (_hN0:N0<=N) (g8:0<=C_vdc) (c8:∀ t:V,t≠0 -> ‖∑ n∈Ic 1 (5*N),(W ((n:V)/(N:V)):I) * Ce (Ci*(t:I)*(l (n:V):I))‖ <= (10:V)^6*((N:V)/t^2+(1+t^2)/(N:V))) (c9:∀ t:V,(N:V)^(2/5:V)<=|t|->|t|<=(N:V)^((M:V)+1/2) -> ‖∑ n∈Ic 1 (5*N),(W ((n:V)/(N:V)):I) * Ce (Ci*(t:I)*(l (n:V):I))‖ <= C_vdc*(N:V)^(1 - ε_M)) {R:Fs V} (h8:∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) (d4:∀ s∈R,∀ t∈R,|s-t|<=(N:V)^((M:V)+1/2)) (a:J->I) : ∑ t∈R,‖∑ n∈Ic N (4*N),a n * Ce (-Ci*(t:I)*(l (n:V):I))‖^2 <= (13*(10:V)^6*(N:V)+C_vdc*(R.card:V)*(N:V)^(1 - ε_M)) * ∑ n∈Ic N (4*N),‖a n‖^2:=by
 have h0:(0:V)<(N:V):=by positivity
 have h9:(1:V)<=(N:V):=by exact_mod_cast (by omega:1<=N)
 let D:V->I:=fun t =>
  ∑ n∈Ic N (4*N),a n*Ce (-Ci*(t:I)*(l (n:V):I))
 let S:V:=∑ t∈R,‖D t‖^2;have h6:0<=S:=snn fun _ _=>sq0 _;let r:V:=13*(10:V)^6*(N:V)+C_vdc*(R.card:V)*(N:V)^(1 - ε_M);have a1:0<=r:=(by dsimp only[r];positivity)
 by_cases hS0:S=0
 . change S<=r*∑ n∈Ic N (4*N),‖a n‖^2;rw[hS0];exact mNn a1 (snn fun _ _=>sq0 _)
 have g6:0<S:=lt_of_le_of_ne h6 (Ne.symm hS0);let c:V->I:=fun t=>star (D t)
 have d2:S^2<=(∑ n∈Ic N (4*N),‖a n‖^2) *∑ n∈Ic N (4*N),‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2:=by
  have e4:S=(∑ n∈Ic N (4*N),a n*∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))).re:=by
   have h1:∀ t,(‖D t‖^2:V)=(c t*D t).re:=fun t=>by
    dsimp only[c];rw[Complex.star_def,mCm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
   dsimp only[S];simp_rw[h1,<-Complex.re_sum];congr 1
   calc
    ∑ t∈R,c t*D t
      = ∑ t∈R,∑ n∈Ic N (4*N),c t*(a n*Ce (-Ci*(t:I)*(l (n:V):I))):=by refine sc rfl fun t _=>ms _ _ _
    _=∑ n∈Ic N (4*N),∑ t∈R,a n*(c t*Ce (-Ci*(t:I)*(l (n:V):I))):=by
       rw[sC]
       refine sc rfl fun n _=>sc rfl fun t _=>by ring
    _=∑ n∈Ic N (4*N),a n*∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I)):=by refine sc rfl fun n _=>(ms _ _ _).symm
  have e3:S<=∑ n∈Ic N (4*N),‖a n‖*‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖:=by
   rw[e4];refine (Complex.re_le_norm _).trans ((nSm _ _).trans ?_)
   refine sls fun n _=>by rw[nMl]
  have g0:=Finset.sum_mul_sq_le_sq_mul_sq (Ic N (4*N))
   (fun n=>‖a n‖)
   (fun n=>‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖)
  exact (pL h6 e3 2).trans g0
 let K:V->I:=fun τ =>
  ∑ n∈Ic 1 (5*N),(W ((n:V)/(N:V)):I) *Ce (Ci*(τ:I)*(l (n:V):I))
 have d5:∀ τ:V,‖K (-τ)‖=‖K τ‖:=by
  intro τ
  have e1:star (K τ)=K (-τ):=by
   dsimp only[K];rw[star_sum];refine sc rfl fun n _=>?_;rw[star_mul',Complex.star_def,cjR,<-Complex.exp_conj];congr 2
   have:Ci*(τ:I)*(l (n:V):I) =((τ*l (n:V):V):I)*Ci:=by push_cast;ring
   rw[this,map_mul,cjR,cjI];push_cast;ring
  rw[<-e1,norm_star]
 have d7:∀ s∈R,∑ t∈R,‖K (t-s)‖<=r:=by
  intro s hs;set o:J:=Nat.ceil ((N:V)^(2/5:V))
  have d3:R={s} ∪
    (R.filter (fun t=>t≠s/\|t-s|<(N:V)^(2/5:V))) ∪
    (R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|)):=by
   ext t;simp only[mUn,Finset.mem_singleton,mf];constructor
   . intro m
     by_cases hts:t=s
     . left;left;exact hts
     . by_cases a2:|t-s|<(N:V)^(2/5:V)
       . left;right;exact⟨m,hts,a2⟩
       . right;exact⟨m,not_lt.mp a2⟩
   . rintro ((rfl | ⟨m,_,_⟩) | ⟨m,_⟩)
     . exact hs
     . exact m
     . exact m
  have e5:∑ t∈R,‖K (t-s)‖ <=‖K 0‖ +∑ t∈R.filter (fun t=>t≠s/\|t-s|<(N:V)^(2/5:V)),‖K (t-s)‖ +∑ t∈R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|),‖K (t-s)‖:=by
   have d1:∀ A B:Fs V,∑ t∈A∪B,‖K (t-s)‖ <=(∑ t∈A,‖K (t-s)‖)+∑ t∈B,‖K (t-s)‖:=by intro A B;have h:=Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=fun t=>‖K (t-s)‖);have f5:0<=∑ t∈A∩B,‖K (t-s)‖:=snn fun _ _=>nNn _;linarith
   conv_lhs=>rw[d3]
   refine (d1 _ _).trans ?_;have h2:=d1 {s} (R.filter (fun t=>t≠s/\|t-s|<(N:V)^(2/5:V)));simp only[Finset.sum_singleton,sub_self] at h2;linarith
  have g7:‖K 0‖<=5*(N:V):=by
   dsimp only[K]
   calc
    ‖∑ n∈Ic 1 (5*N),(W ((n:V)/(N:V)):I) *Ce (Ci*((0:V):I)*(l (n:V):I))‖
      <= ∑ n∈Ic 1 (5*N),‖(W ((n:V)/(N:V)):I) *Ce (Ci*((0:V):I)*(l (n:V):I))‖:=nSm _ _
    _<=∑ _n∈Ic 1 (5*N),(1:V):=by refine sls fun n _=>?_;simp only[cZr,mul_zero,zero_mul,Complex.exp_zero,mul_one,cR,rNa,aN (h5 _)];exact c5 _
    _=5*(N:V):=by simp only[sCn,nIc,nsmul_eq_mul,mul_one];push_cast;ring
  set e:=R.filter (fun t=>t≠s/\|t-s|<(N:V)^(2/5:V))
  have g9:∑ t∈e,‖K (t-s)‖<=12*(10:V)^6*(N:V):=by
   have h4:∀ k:J,(e.filter (fun t=>⌊|t-s|⌋₊=k)).card<=2:=by
    intro k;set F:=e.filter (fun t=>⌊|t-s|⌋₊=k)
    have d0:F=(F.filter (s<·))∪(F.filter (·<s)):=by
     ext t;simp only[mUn,mf,F,e];constructor
     . rintro⟨⟨m,h7,a2⟩,hk⟩
       rcases lt_or_gt_of_ne h7 with h | h
       . right;exact⟨⟨⟨m,h7,a2⟩,hk⟩,h⟩
       . left;exact⟨⟨⟨m,h7,a2⟩,hk⟩,h⟩
     . rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    have h1:(F.filter (s<·)).card<=1:=by
     refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2=>?_
     by_contra h7
     simp only[mf,F,e] at ht1 ht2;have c6:=h8 t1 ht1.1.1.1 t2 ht2.1.1.1 h7;have c2:|t1-s|=t1-s:=aPs (by linarith[ht1.2]);have c1:|t2-s|=t2-s:=aPs (by linarith[ht2.2]);have g4:(k:V)<=t1-s:=(by rw[<-c2,<-ht1.1.2];exact flL (abs_nonneg _));have g2:t1-s<(k:V)+1:=(by rw[<-c2,<-ht1.1.2];exact sf2 _);have g3:(k:V)<=t2-s:=(by rw[<-c1,<-ht2.1.2];exact flL (abs_nonneg _));have g1:t2-s<(k:V)+1:=(by rw[<-c1,<-ht2.1.2];exact sf2 _);have f0:|t1-t2|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩;linarith
    have h2:(F.filter (·<s)).card<=1:=by
     refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2=>?_
     by_contra h7
     simp only[mf,F,e] at ht1 ht2;have c6:=h8 t1 ht1.1.1.1 t2 ht2.1.1.1 h7
     have c2:|t1-s|=s-t1:=by rw[abs_of_neg (by linarith[ht1.2])];ring
     have c1:|t2-s|=s-t2:=by rw[abs_of_neg (by linarith[ht2.2])];ring
     have g4:(k:V)<=s-t1:=(by rw[<-c2,<-ht1.1.2];exact flL (abs_nonneg _));have g2:s-t1<(k:V)+1:=(by rw[<-c2,<-ht1.1.2];exact sf2 _);have g3:(k:V)<=s-t2:=(by rw[<-c1,<-ht2.1.2];exact flL (abs_nonneg _));have g1:s-t2<(k:V)+1:=(by rw[<-c1,<-ht2.1.2];exact sf2 _);have f0:|t1-t2|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩;linarith
    calc
     F.card<=(F.filter (s<·)).card+(F.filter (·<s)).card:=by
        conv_lhs=>rw[d0]
        exact cUn _ _
     _<=1+1:=aLa h1 h2
     _=2:=rfl
   have h3:∀ t∈e,⌊|t-s|⌋₊∈Ic 1 o:=by
    intro t m;simp only[e,mf] at m;have c6:1<=|t-s|:=(by rw[abs_sub_comm];exact h8 s hs t m.1 m.2.1.symm);simp only[mi];constructor
    . exact lfl (by simpa using c6)
    . have d6:|t-s|<=(o:V):=m.2.2.le.trans (lCl _);exact Nat.cast_le.mp ((flL (abs_nonneg _)).trans d6)
   have f2:∑ t∈e,(1:V)/(t-s)^2<=4:=by
    have f1:=(Finset.sum_fiberwise_of_maps_to h3 (fun t=>(1:V)/(t-s)^2)).symm;rw[f1]
    calc
     ∑ k∈Ic 1 o,∑ t∈e with ⌊|t-s|⌋₊=k,(1:V)/(t-s)^2
       <= ∑ k∈Ic 1 o,2*((1:V)/(k:V)^2):=by
        refine sls fun k hk=>?_;simp only[mi] at hk
        have c3:(0:V)<(k:V):=by exact_mod_cast (by omega:0<k)
        calc
         ∑ t∈e with ⌊|t-s|⌋₊=k,(1:V)/(t-s)^2
           <= ∑ t∈e with ⌊|t-s|⌋₊=k,(1:V)/(k:V)^2:=by refine sls fun t m=>?_;simp only[mf] at m;have d6:(k:V)<=|t-s|:=(by rw[<-m.2];exact flL (abs_nonneg _));have e6:(k:V)^2<=(t-s)^2:=(by rw[<-sq_abs (t-s)];exact pL c3.le d6 2);exact oD (sqP c3) e6
         _=((e.filter (fun t=>⌊|t-s|⌋₊=k)).card:V)*((1:V)/(k:V)^2):=by simp[nsmul_eq_mul]
         _<=2*((1:V)/(k:V)^2):=by gcongr;exact_mod_cast h4 k
     _=2*∑ k∈Ic 1 o,(1:V)/(k:V)^2:=(ms _ _ _).symm
     _<=2*2:=by gcongr;exact um o
     _=4:=by norm_num
   have e7:(e.card:V)<=4*(N:V)^(2/5:V):=by
    have h1:e.card=∑ k∈Ic 1 o,(e.filter (fun t=>⌊|t-s|⌋₊=k)).card:=by have:=(Finset.sum_fiberwise_of_maps_to h3 (fun _=>(1:J))).symm;simpa using this
    have h2:e.card<=2*o:=by
     rw[h1]
     calc
      ∑ k∈Ic 1 o,(e.filter (fun t=>⌊|t-s|⌋₊=k)).card
        <= ∑ _k∈Ic 1 o,2:=sls fun k _=>h4 k
      _=o*2:=by simp[nIc]
      _=2*o:=mCm _ _
    have f3:(o:V)<=(N:V)^(2/5:V)+1 :=(cl1 (by positivity)).le;have k1:(1:V)<=(N:V)^(2/5:V):=Real.one_le_rpow h9 (by norm_num);have k4:(e.card:V)<=2*(o:V):=(by exact_mod_cast h2);linarith
   have f4:∑ t∈e,(1+(t-s)^2)/(N:V)<=8*(N:V):=by
    have k0:(1:V)<=(N:V)^(4/5:V):=Real.one_le_rpow h9 (by norm_num)
    calc
     ∑ t∈e,(1+(t-s)^2)/(N:V)
       <= ∑ _t∈e,(2*(N:V)^(4/5:V))/(N:V):=by
        refine sls fun t m=>?_;simp only[e,mf] at m
        have e6:(t-s)^2<=(N:V)^(4/5:V):=by
         rw[<-sq_abs (t-s)]
         calc
          |t-s|^2<=((N:V)^(2/5:V))^2 :=pL (abs_nonneg _) m.2.2.le 2
          _=(N:V)^(4/5:V):=by rw[<-rN,<-rM h0.le];congr 1;norm_num
        gcongr;linarith
     _=(e.card:V)*(2*(N:V)^(4/5:V)/(N:V)):=by simp[nsmul_eq_mul]
     _<=(4*(N:V)^(2/5:V))*(2*(N:V)^(4/5:V)/(N:V)):=by gcongr
     _=8*(((N:V)^(2/5:V)*(N:V)^(4/5:V))/(N:V)):=by ring
     _=8*(N:V)^(1/5:V):=by
        rw[<-rA h0];congr 1
        conv_lhs=>arg 2;rw[<-rp1 (N:V)]
        rw[<-rSb h0];congr 1;norm_num
     _<=8*(N:V):=by
        gcongr
        calc
         (N:V)^(1/5:V)<=(N:V)^(1:V) :=rE h9 (by norm_num)
         _=(N:V):=rp1 _
   calc
    ∑ t∈e,‖K (t-s)‖
      <= ∑ t∈e,(10:V)^6*((N:V)/(t-s)^2+(1+(t-s)^2)/(N:V)):=by refine sls fun t m=>?_;simp only[e,mf] at m;exact c8 (t-s) (sub_ne_zero.mpr m.2.1)
    _=(10:V)^6*((N:V)*(∑ t∈e,(1:V)/(t-s)^2) +∑ t∈e,(1+(t-s)^2)/(N:V)):=by
       rw[<-ms,sA];congr 2;rw[ms]
       refine sc rfl fun t _=>by ring
    _<=(10:V)^6*((N:V)*4+8*(N:V)):=by gcongr
    _=12*(10:V)^6*(N:V):=by ring
  have g5:∑ t∈R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|),‖K (t-s)‖ <=C_vdc*(R.card:V)*(N:V)^(1 - ε_M):=by
   calc
    ∑ t∈R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|),‖K (t-s)‖
      <= ∑ _t∈R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|),C_vdc*(N:V)^(1 - ε_M):=by refine sls fun t m=>?_;simp only[mf] at m;exact c9 (t-s) m.2 (by rw[abs_sub_comm];exact d4 s hs t m.1)
    _=((R.filter (fun t=>(N:V)^(2/5:V)<=|t-s|)).card:V)*(C_vdc*(N:V)^(1 - ε_M)):=by simp[nsmul_eq_mul]
    _<=(R.card:V)*(C_vdc*(N:V)^(1 - ε_M)):=by gcongr;exact fs _ _
    _=C_vdc*(R.card:V)*(N:V)^(1 - ε_M):=by ring
  dsimp only[r];linarith
 have d9:∑ n∈Ic N (4*N),‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2<=r*S:=by
  have e9:Ic N (4*N)⊆Ic 1 (5*N):=by intro n hn;simp only[mi] at hn ⊢;omega
  have c7:∑ n∈Ic N (4*N),‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2 <=∑ n∈Ic 1 (5*N),W ((n:V)/(N:V)) *‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2:=by
   calc
    ∑ n∈Ic N (4*N),‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2
      = ∑ n∈Ic N (4*N),W ((n:V)/(N:V)) *‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2:=by refine sc rfl fun n hn=>?_;simp only[mi] at hn;have h1:1<=(n:V)/(N:V):=(oLd h0).mpr (by exact_mod_cast hn.1);have h2:(n:V)/(N:V)<=4:=(dLv h0).mpr (by exact_mod_cast hn.2);rw[e0 _ h1 h2,one_mul]
    _<=∑ n∈Ic 1 (5*N),W ((n:V)/(N:V)) *‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2 :=ssn e9 fun n _ _ =>
        mNn (h5 _) (sq0 _)
  have c4:∑ n∈Ic 1 (5*N),W ((n:V)/(N:V)) *‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2 =(∑ s∈R,∑ t∈R,c s*star (c t)*K (t-s)).re:=by
   have f8:∀ n:J,W ((n:V)/(N:V)) *‖∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I))‖^2 =(∑ s∈R,∑ t∈R,c s*star (c t) *((W ((n:V)/(N:V)):I)*Ce (Ci*((t-s:V):I)*(l (n:V):I)))).re:=by
    intro n;set U:I:=∑ t∈R,c t*Ce (-Ci*(t:I)*(l (n:V):I));have h1:((W ((n:V)/(N:V))*‖U‖^2:V):I) =(W ((n:V)/(N:V)):I)*(U*star U):=(by rw[Complex.ofReal_mul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq])
    have h2:(W ((n:V)/(N:V)):I)*(U*star U) =∑ s∈R,∑ t∈R,c s*star (c t) *((W ((n:V)/(N:V)):I)*Ce (Ci*((t-s:V):I)*(l (n:V):I))):=by
     dsimp only[U];rw[sm,ms];refine sc rfl fun s _=>?_;rw[star_sum,ms,ms];refine sc rfl fun t _=>?_
     have f6:star (c t*Ce (-Ci*(t:I)*(l (n:V):I))) =star (c t)*Ce (Ci*(t:I)*(l (n:V):I)):=by
      rw[star_mul',Complex.star_def,<-Complex.exp_conj];congr 2
      have:-Ci*(t:I)*(l (n:V):I) =-((t*l (n:V):V):I)*Ci:=by push_cast;ring
      rw[this,map_mul,map_neg,cjR,cjI];push_cast;ring
     rw[f6];have f9:Ce (-Ci*(s:I)*(l (n:V):I)) *Ce (Ci*(t:I)*(l (n:V):I)) =Ce (Ci*((t-s:V):I)*(l (n:V):I)):=(by rw[<-Complex.exp_add];congr 1;push_cast;ring)
     calc
      (W ((n:V)/(N:V)):I) *(c s*Ce (-Ci*(s:I)*(l (n:V):I)) *(star (c t)*Ce (Ci*(t:I)*(l (n:V):I))))
        = c s*star (c t)*((W ((n:V)/(N:V)):I) *(Ce (-Ci*(s:I)*(l (n:V):I)) *Ce (Ci*(t:I)*(l (n:V):I)))):=by ring
      _=_:=by rw[f9]
    have f7:=congrArg Complex.re (h1.trans h2);simpa only[Complex.ofReal_re] using f7
   simp_rw[f8,<-Complex.re_sum];congr 1;rw[sC];refine sc rfl fun s _=>?_;rw[sC];refine sc rfl fun t _=>?_;rw[<-ms]
  have d8:(∑ s∈R,∑ t∈R,c s*star (c t)*K (t-s)).re<=r*S:=by
   have e2:∑ s∈R,‖c s‖^2=S:=by dsimp only[S,c];refine sc rfl fun s _=>by rw[norm_star]
   calc
    (∑ s∈R,∑ t∈R,c s*star (c t)*K (t-s)).re
      <= ‖∑ s∈R,∑ t∈R,c s*star (c t)*K (t-s)‖:=Complex.re_le_norm _
    _<=∑ s∈R,∑ t∈R,‖c s‖*‖c t‖*‖K (t-s)‖:=by refine (nSm _ _).trans (sls fun s _=>?_);refine (nSm _ _).trans (sls fun t _=>?_);rw[nMl,nMl,norm_star (c t)]
    _<=∑ s∈R,∑ t∈R,((‖c s‖^2+‖c t‖^2)/2)*‖K (t-s)‖:=by refine sls fun s _=>sls fun t _=>?_;exact mR (by nlinarith[sq0 (‖c s‖ - ‖c t‖)]) (nNn _)
    _=(1/2:V)*(∑ s∈R,‖c s‖^2*∑ t∈R,‖K (t-s)‖) +(1/2:V)*(∑ t∈R,‖c t‖^2*∑ s∈R,‖K (t-s)‖):=by
       have h1:∀ s t,((‖c s‖^2+‖c t‖^2)/2)*‖K (t-s)‖ =(1/2)*(‖c s‖^2*‖K (t-s)‖)+(1/2)*(‖c t‖^2*‖K (t-s)‖) :=fun _ _=>by ring
       simp_rw[h1];simp only[sA,<-ms];congr 2;rw[sC];exact sc rfl fun t _=>(ms _ _ _).symm
    _<=(1/2:V)*(∑ s∈R,‖c s‖^2*r)+(1/2:V)*(∑ t∈R,‖c t‖^2*r):=by
       refine aLa (mL ?_ (by norm_num))
        (mL ?_ (by norm_num))
       . refine sls fun s hs=>mL (d7 s hs) (sq0 _)
       . refine sls fun t m=>mL ?_ (sq0 _)
         have e8:∑ s∈R,‖K (t-s)‖=∑ s∈R,‖K (s-t)‖ :=sc rfl fun s _=>by rw[show t-s=-(s-t) by ring,d5]
         rw[e8];exact d7 t m
    _=r*S:=by rw[<-sm,e2];ring
  exact c7.trans (c4 ▸ d8)
 have k2:S^2<=(r*∑ n∈Ic N (4*N),‖a n‖^2)*S:=by
  calc
   S^2<=(∑ n∈Ic N (4*N),‖a n‖^2)*(r*S) :=d2.trans (mL d9 (snn fun _ _=>sq0 _))
   _=(r*∑ n∈Ic N (4*N),‖a n‖^2)*S:=by ring
 nlinarith
noncomputable def q9:ContDiffBump (0:V) :=⟨1/4,1/2,by norm_num,by norm_num⟩
noncomputable def qp:V :=∫ x:V,q9 x
lemma u8:(1/2:V)<=qp/\qp<=1:=by
 have h0:Ig (fun x:V=>q9 x) volume :=q9.continuous.integrable_of_hasCompactSupport q9.hasCompactSupport
 have h2:(1/2:V)<=qp:=by
  have e:Ig (Set.indicator (SI (-(1/4):V) (1/4)) (fun _=>(1:V))) volume :=(integrableOn_const (hs:=measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have r:∀ x:V,Set.indicator (SI (-(1/4):V) (1/4)) (fun _=>(1:V)) x <=q9 x:=by
   intro x
   by_cases hx:x∈SI (-(1/4):V) (1/4)
   . rw[Set.indicator_of_mem hx];have h4:x∈Metric.closedBall (0:V) q9.rIn:=(by simp only[Metric.mem_closedBall,dist_zero_right,rNa,q9];exact abs_le.mpr hx);rw[q9.one_of_mem_closedBall h4]
   . rw[Set.indicator_of_notMem hx];exact q9.nonneg
  have o:=integral_mono e h0 r
  have m:∫ x:V,Set.indicator (SI (-(1/4):V) (1/4)) (fun _=>(1:V)) x=1/2:=by rw[integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc_of_le (by norm_num)];norm_num
  dsimp only[qp];linarith
 have h3:qp<=1:=by
  have e:Ig (Set.indicator (SI (-(1/2):V) (1/2)) (fun _=>(1:V))) volume :=(integrableOn_const (hs:=measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have r:∀ x:V,q9 x <=Set.indicator (SI (-(1/2):V) (1/2)) (fun _=>(1:V)) x:=by
   intro x
   by_cases hx:x∈SI (-(1/2):V) (1/2)
   . rw[Set.indicator_of_mem hx];exact q9.le_one
   . rw[Set.indicator_of_notMem hx]
     have h1:q9.rOut<=dist x 0:=by
      simp only[dist_zero_right,rNa,q9];simp only[sMi,not_and_or,not_le] at hx
      rcases hx with h | h
      . rw[abs_of_neg (by linarith)];linarith
      . rw[aPs (by linarith)];linarith
     rw[q9.zero_of_le_dist h1]
  have o:=integral_mono h0 e r
  have m:∫ x:V,Set.indicator (SI (-(1/2):V) (1/2)) (fun _=>(1:V)) x=1:=by rw[integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc_of_le (by norm_num)];norm_num
  dsimp only[qp];linarith
 exact⟨h2,h3⟩
noncomputable def q3 (x:V):V :=q9 (x+1/2)/qp
lemma qw (x:V):0<=q3 x :=div_nonneg q9.nonneg (by linarith[u8.1])
lemma wz {x:V} (m:-(3/4)<=x) (e:x<=-(1/4)) : 1<=q3 x:=by
 unfold q3
 have h:x+1/2∈Metric.closedBall (0:V) q9.rIn:=by simp only[Metric.mem_closedBall,dist_zero_right,rNa,q9];exact abs_le.mpr ⟨by linarith,by linarith⟩
 rw[q9.one_of_mem_closedBall h];exact (oLd (by linarith[u8.1])).mpr u8.2
lemma uc {x:V} (m:x<=-1\/0<=x) : q3 x=0:=by
 unfold q3
 have e:q9.rOut<=dist (x+1/2) 0:=by
  simp only[dist_zero_right,rNa,q9]
  rcases m with h | h
  . rw[abs_of_nonpos (by linarith)];linarith
  . rw[aN (by linarith)];linarith
 rw[q9.zero_of_le_dist e,zero_div]
lemma u3:∫ x:V,q3 x=1:=by unfold q3;rw[integral_div,integral_add_right_eq_self];have h:0<qp:=(by linarith[u8.1]);exact div_self h.ne'
lemma qn:HasCompactSupport q3:=by have h:HasCompactSupport (fun x:V=>q9 (x+1/2)) :=q9.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (1/2:V));exact h.comp_left (g:=fun y=>y/qp) (zero_div qp)
lemma u4:ContDiff V ∞ q3:=by unfold q3;exact (q9.contDiff.comp (contDiff_id.add contDiff_const)).div_const qp
noncomputable def q0:SchwartzMap V I :=(qn.comp_left cZr).toSchwartzMap
  (Complex.ofRealCLM.contDiff.comp u4)
lemma ql (x:V):q0 x=(q3 x:I):=rfl
lemma uj (h:V):‖𝓕 q0 h‖<=1:=by
 rw[SchwartzMap.fourier_coe,Real.fourier_eq]
 calc
  ‖∫ v:V,Real.fourierChar (-(inner V v h))•q0 v‖
    <= ∫ v:V,‖Real.fourierChar (-(inner V v h))•q0 v‖ :=norm_integral_le_integral_norm _
  _=∫ v:V,q3 v:=by refine integral_congr_ae (eF fun v=>?_);dsimp only;rw[Circle.smul_def,norm_smul,Circle.norm_coe,one_mul,ql,cR,rNa,aN (qw v)]
  _=1:=u3
lemma u5 (h:V) : ‖𝓕 q0 h-1‖<=2*Pi*|h|:=by
 rw[SchwartzMap.fourier_coe,Real.fourier_eq];have h1:(1:I)=∫ v:V,q0 v:=(by simp_rw[ql];change ((1:V):I)=∫ v:V,Complex.ofRealLI (q3 v);rw[LinearIsometry.integral_comp_comm,u3];rfl)
 conv_lhs=>rw[h1]
 have h2:Ig (fun v:V=>Real.fourierChar (-(inner V v h))•q0 v) volume :=(Real.fourierIntegral_convergent_iff _).mpr q0.integrable;have r:Ig (fun v:V=>q0 v) volume:=q0.integrable;rw[<-integral_sub h2 r]
 have e:Ig (fun v:V=>(2*Pi*|h|)*q3 v) volume :=(u4.continuous.integrable_of_hasCompactSupport
   qn).const_mul _
 calc
  ‖∫ v:V,(Real.fourierChar (-(inner V v h))•q0 v-q0 v)‖
    <= ∫ v:V,‖Real.fourierChar (-(inner V v h))•q0 v-q0 v‖ :=norm_integral_le_integral_norm _
  _<=∫ v:V,(2*Pi*|h|)*q3 v:=by
     refine integral_mono (h2.sub r).norm e fun v=>?_
     by_cases hv:v<=-1\/0<=v
     . simp[ql,uc hv]
     . push Not at hv;rw[Circle.smul_def,smul_eq_mul,<-sub_one_mul,nMl,ql,cR,rNa,aN (qw v)]
       have h4:‖((Real.fourierChar (-(inner V v h)):I)-1)‖<=2*Pi*|h|:=by
        rw[Real.fourierChar_apply];have h5:(2*Pi*(-(inner V v h):V):I)*Ci =((2*Pi*(-(v*h)):V):I)*Ci:=(by simp only[RCLike.inner_apply,conj_trivial];push_cast;ring)
        have m:∀ θ:V,‖Ce ((θ:I)*Ci)-1‖<=|θ|:=by
         intro θ
         have h1:Ce ((θ:I)*Ci)-1 =∫ s in (0:V)..θ,Ci*Ce ((s:I)*Ci):=by
          have hd:∀ s∈Set.uIcc (0:V) θ,HD (fun x:V=>Ce ((x:I)*Ci))
             (Ci*Ce ((s:I)*Ci)) s:=by
           intro s _;have h0:HD (fun x:V=>(x:I)*Ci) (1*Ci) s :=Complex.ofRealCLM.hasDerivAt.mul_const Ci;simpa[one_mul,mCm] using h0.cexp
          rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd
           ((by fun_prop:Ct (fun s:V=>Ci*Ce ((s:I)*Ci))).intervalIntegrable _ _)]
          simp
         rw[h1]
         have h3:=intervalIntegral.norm_integral_le_of_norm_le_const
          (C:=1) (f:=fun s:V=>Ci*Ce ((s:I)*Ci))
          (a:=0) (b:=θ) fun s _=>by
           rw[nMl,nCi,one_mul,nE]
         simpa using h3
        have o:(((2*Pi*-(inner V v h):V):I)*Ci) =((2*Pi*-(v*h):V):I)*Ci:=(by simp only[RCLike.inner_apply,conj_trivial];push_cast;ring);rw[o]
        calc
         ‖Ce (((2*Pi*(-(v*h)):V):I)*Ci)-1‖
           <= |2*Pi*(-(v*h))|:=m _
         _=2*Pi*(|v| * |h|):=by rw[aMl,aMl,aNg,aMl,aPs (by norm_num:(0:V)<2),aPs pP]
         _<=2*Pi*(1*|h|):=by have h6:|v|<=1:=abs_le.mpr ⟨by linarith,by linarith⟩;gcongr
         _=2*Pi*|h|:=by ring
       exact mR h4 (qw v)
  _=2*Pi*|h|:=by rw[integral_const_mul,u3,mul_one]
lemma v9 : ∃ C_dec:V,0<C_dec/\∀ ξ:V,ξ≠0->‖𝓕 q0 ξ‖<=C_dec/ξ^2:=by
 let g1:SchwartzMap V I:=LineDeriv.lineDerivOp (1:V) q0;let o:SchwartzMap V I:=LineDeriv.lineDerivOp (1:V) g1;set h:V:=‖o.toLp 1‖;refine⟨(h+1)/(2*Pi)^2,by positivity,fun ξ hξ=>?_⟩;have h1:=SchwartzMap.fourier_lineDerivOp_eq q0 (1:V);have h2:=SchwartzMap.fourier_lineDerivOp_eq g1 (1:V);have e:=congrArg (fun f:SchwartzMap V I=>f ξ) h2;have m:=congrArg (fun f:SchwartzMap V I=>f ξ) h1
 have h3:Function.HasTemperateGrowth (fun x:V=>inner V x (1:V)):=by
  have:(fun x:V=>inner V x (1:V))=fun x:V=>x:=by ext x;simp[RCLike.inner_apply]
  rw[this];fun_prop
 have r:∀ f:SchwartzMap V I,((2*Pi*Ci)•SchwartzMap.smulLeftCLM I (fun x:V=>inner V x (1:V)) f) ξ =(2*Pi*Ci*(ξ:I))*f ξ:=(by intro f;rw[smul_apply,SchwartzMap.smulLeftCLM_apply_apply h3];simp only[RCLike.inner_apply,conj_trivial,one_mul,Complex.real_smul,smul_eq_mul];ring);rw[r] at m e
 have h0:‖𝓕 o ξ‖=(2*Pi)^2*ξ^2*‖𝓕 q0 ξ‖:=by change ‖𝓕 (LineDeriv.lineDerivOp (1:V) g1) ξ‖=_;rw[e];change ‖2*Pi*Ci*(ξ:I)*𝓕 (LineDeriv.lineDerivOp (1:V) q0) ξ‖=_;rw[m];have h6:‖(2:I)‖=2:=(by norm_num);simp only[nMl,h6,cR,rNa,nCi,mul_one,aPs pP];have h4:|ξ|^2=ξ^2:=sq_abs ξ;linear_combination (4*Pi^2*‖𝓕 q0 ξ‖)*h4
 have h7:‖𝓕 o ξ‖<=h:=SchwartzMap.norm_fourier_apply_le_toLp_one o ξ;rw[lDv (sq_pos_of_ne_zero hξ)]
 have hM:‖𝓕 q0 ξ‖*ξ^2<=h/(2*Pi)^2:=by rw[lDv (by positivity:(0:V)<(2*Pi)^2)];linarith
 have h5:h/(2*Pi)^2<=(h+1)/(2*Pi)^2:=(by gcongr;linarith);exact hM.trans h5
noncomputable def q7 (h a:V) (r:0<h):SchwartzMap V I :=
 have hsupp:HasCompactSupport (fun x:V=>(((1/h)*q3 ((x-a)/h):V):I)):=by
  have m:HasCompactSupport (fun x:V=>q3 ((x-a)/h)):=by let e:V ≃ₜ V:=(Homeomorph.subRight a).trans (Homeomorph.mulRight₀ h⁻¹ (iNz r.ne'));have hc:=qn.comp_homeomorph e;have o:q3 ∘ ⇑e=fun x:V=>q3 ((x-a)/h):=(by ext x;simp[e,dMi]);rwa[o] at hc
  exact (m.comp_left (mul_zero (1/h))).comp_left cZr
 have h0:ContDiff V ∞ (fun x:V=>(((1/h)*q3 ((x-a)/h):V):I)):=by have m:ContDiff V ∞ (fun x:V=>(1/h)*q3 ((x-a)/h)) :=contDiff_const.mul (u4.comp ((contDiff_id.sub contDiff_const).div_const h));exact Complex.ofRealCLM.contDiff.comp m
 hsupp.toSchwartzMap h0
lemma v2 {δ a:V} (hδ:0<δ) (x:V) : q7 δ a hδ x=(((1/δ)*q3 ((x-a)/δ):V):I):=rfl
lemma uq {h a:V} (m:0<h) (o:V) : 𝓕 (q7 h a m) o = Ce (-Ci*((2*Pi*o:V):I)*(a:I)) * 𝓕 q0 (h*o):=by
 rw[SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq];have h1:∫ v:V,Real.fourierChar (-(inner V v o))•q7 h a m v =Ce (-Ci*((2*Pi*o:V):I)*(a:I)) *∫ u:V,Real.fourierChar (-(inner V u o))•(((1/h)*q3 (u/h):V):I):=(by rw[<-integral_add_right_eq_self (g:=a)];rw[<-integral_const_mul];refine integral_congr_ae (eF fun u=>?_);simp only[v2,add_sub_cancel_right,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,RCLike.inner_apply,conj_trivial];rw[<-mAs,<-Complex.exp_add];congr 2;push_cast;ring);rw[h1];congr 1
 have r:=Measure.integral_comp_mul_left
  (fun u:V=>Real.fourierChar (-(inner V u o))•(((1/h)*q3 (u/h):V):I)) h
 have h4:|h⁻¹|=h⁻¹:=aPs (inv_pos.mpr m);rw[h4] at r;have e:=congrArg (fun z:I=>(h:I)*z) r;simp only[Complex.real_smul,<-mAs] at e;have h0:(h:I)*((h⁻¹:V):I)=1:=(by push_cast;exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr m.ne'));rw[h0,one_mul,<-integral_const_mul] at e;rw[<-e];refine integral_congr_ae (eF fun w=>?_);dsimp only;rw[mul_div_cancel_left₀ w m.ne',Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,ql];have h2:inner V (h*w) o=inner V w (h*o):=(by simp only[RCLike.inner_apply,conj_trivial];ring);rw[h2];have h3:(h:I)≠0:=Complex.ofReal_ne_zero.mpr m.ne';push_cast;field_simp[h3]
lemma wq (S:Fs J) {e h:V} (o:0<e) (m:0<h) : ∫ u:V,‖∑ n∈S,((n:I)⁻¹) * ((q7 e (l (n:V)) o u:I) - (q7 h (l (n:V)) m u:I))‖^2 = (1/(2*Pi)) * ∫ t:V,‖𝓕 q0 (e*(t/(2*Pi))) - 𝓕 q0 (h*(t/(2*Pi)))‖^2 * ‖∑ n∈S,((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I))‖^2:=by
 let f:SchwartzMap V I :=∑ n∈S,((n:I)⁻¹)•(q7 e (l (n:V)) o -
   q7 h (l (n:V)) m)
 have h3:∀ u:V,f u=∑ n∈S,((n:I)⁻¹) *((q7 e (l (n:V)) o u:I) -
    (q7 h (l (n:V)) m u:I)):=by
  intro u;dsimp only[f];simp only[sum_apply,smul_apply,sub_apply,smul_eq_mul]
 have h1:∀ ξ:V,𝓕 f ξ =(𝓕 q0 (e*ξ) - 𝓕 q0 (h*ξ)) *∑ n∈S,((n:I)⁻¹)*Ce (-Ci*((2*Pi*ξ:V):I)*(l (n:V):I)):=by
  intro ξ;dsimp only[f]
  have h4:𝓕 (∑ n∈S,((n:I)⁻¹)•(q7 e (l (n:V)) o -
    q7 h (l (n:V)) m)) =
    ∑ n∈S,((n:I)⁻¹)•(𝓕 (q7 e (l (n:V)) o) -
     𝓕 (q7 h (l (n:V)) m)):=by
   change SchwartzMap.fourierTransformCLM I _=_;rw[map_sum];refine sc rfl fun n _=>?_;rw[map_smul,map_sub];rfl
  rw[h4];simp only[sum_apply,smul_apply,sub_apply,smul_eq_mul,uq];rw[ms]
  refine sc rfl fun n _=>by ring
 have r:=(SchwartzMap.integral_norm_sq_fourier f).symm;simp_rw[h3,h1,nMl,mPw] at r;rw[r]
 have h2:=Measure.integral_comp_mul_left
  (fun ξ:V=>‖𝓕 q0 (e*ξ) - 𝓕 q0 (h*ξ)‖^2 *‖∑ n∈S,((n:I)⁻¹)*Ce (-Ci*((2*Pi*ξ:V):I)*(l (n:V):I))‖^2)
  ((2*Pi)⁻¹)
 have h7:|((2*Pi)⁻¹)⁻¹|=2*Pi:=by rw[inv_inv,aPs (by positivity:0<2*Pi)]
 rw[h7,smul_eq_mul] at h2;have h0:(2*Pi)≠0:=(by positivity)
 have h6:∀ t:V,2*Pi*((2*Pi)⁻¹*t)=t:=fun t=>by
  field_simp[h0]
 have h5:∀ t:V,(2*Pi)⁻¹*t=t/(2*Pi):=fun t=>by
  rw[div_eq_inv_mul]
 simp_rw[h6,h5] at h2;rw[h2,<-mAs,one_div_mul_cancel h0,one_mul]
lemma uk (h:V) : 𝓕 q0 (-h)=star (𝓕 q0 h):=by rw[SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq];rw[Complex.star_def,<-integral_conj];refine integral_congr_ae (eF fun v=>?_);dsimp only;rw[Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,Real.fourierChar_apply,Real.fourierChar_apply,RCLike.inner_apply,RCLike.inner_apply,ql,map_mul,cjR,<-Complex.exp_conj];congr 2;simp only[map_mul,cjR,cjI];push_cast;ring
lemma uz {X:J} {S:Fs J} {m o T1 T e:V} (hX:1<=X) (hS:S⊆Io X (4*X)) (h6:0 < m) (a1:m<=o) (f4:0<T1) (d1:T1<=T) (k3:T<=(X:V)) (k9:0<e) (d0:∀ ξ:V,ξ≠0->‖𝓕 q0 ξ‖<=e/ξ^2) : ∫ u:V,‖∑ n∈S,((n:I)⁻¹) * ((q7 m (l (n:V)) h6 u:I) - (q7 o (l (n:V)) (ltL h6 a1) u:I))‖^2 <= (1/Pi)*(36*T1^3*o^2 + 4*(∫ t in T1..T,‖∑ n∈S,((n:I)⁻¹) * Ce (-Ci*(t:I)*(l (n:V):I))‖^2) + 3000*e^2*(2*Pi)^4/(m*T)^4):=by
 have h7:0<o:=ltL h6 a1;have d6:0<T:=ltL f4 d1
 have h4:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h0:(0:V)<2*Pi:=(by positivity);rw[wq S h6 h7]
 let F:V->I:=fun t =>
  ∑ n∈S,((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I))
 let W:V->V:=fun t =>
  ‖𝓕 q0 (m*(t/(2*Pi))) - 𝓕 q0 (o*(t/(2*Pi)))‖^2
 let g:V->V:=fun t=>W t*‖F t‖^2;change (1/(2*Pi))*∫ t:V,g t<=_
 have h5:Ct F:=by
  refine kS S fun n _=>?_
  exact continuous_const.mul (cCe.comp
   ((continuous_const.mul cCo).mul kC))
 have c5:Ct W:=(by have h1:Ct (fun t:V=>𝓕 q0 (m*(t/(2*Pi)))) :=(𝓕 q0).continuous.comp (continuous_const.mul (continuous_id.div_const _));have h2:Ct (fun t:V=>𝓕 q0 (o*(t/(2*Pi)))) :=(𝓕 q0).continuous.comp (continuous_const.mul (continuous_id.div_const _));exact ((h1.sub h2).norm).pow 2);have r:Ct g:=c5.mul ((h5.norm).pow 2);have a2:∀ t,0<=g t:=fun t=>mNn (sq0 _) (sq0 _)
 have d4:Ig g:=by
  let f:SchwartzMap V I :=∑ n∈S,((n:I)⁻¹)•(q7 m (l (n:V)) h6 -
    q7 o (l (n:V)) h7)
  have c7:Ig (fun ξ:V=>‖𝓕 f ξ‖^2):=by
   have f9:∃ C:V,∀ ξ:V,‖𝓕 f ξ‖<=C:=by refine⟨SchwartzMap.seminorm V 0 0 (𝓕 f),fun ξ=>?_⟩;have:=SchwartzMap.le_seminorm V 0 0 (𝓕 f) ξ;simpa using this
   rcases f9 with ⟨C,hC⟩
   have m2:0<=C:=(nNn _).trans (hC 0)
   refine (((𝓕 f).integrable.norm).const_mul C).mono'
    (((𝓕 f).continuous.norm).pow 2).aestronglyMeasurable (eF fun ξ=>?_)
   rw[Real.norm_of_nonneg (sq0 _),sq];exact mR (hC ξ) (nNn _)
  have d7:∀ ξ:V,‖𝓕 f ξ‖^2=g (2*Pi*ξ):=by
   intro ξ
   have f8:𝓕 f=∑ n∈S,((n:I)⁻¹)•(𝓕 (q7 m (l (n:V)) h6) -
     𝓕 (q7 o (l (n:V)) h7)):=by
    dsimp only[f];change SchwartzMap.fourierTransformCLM I _=_;rw[map_sum];refine sc rfl fun n _=>?_;rw[map_smul,map_sub];rfl
   have f5:𝓕 f ξ =(𝓕 q0 (m*ξ) - 𝓕 q0 (o*ξ))*F (2*Pi*ξ):=by
    rw[f8];simp only[sum_apply,smul_apply,sub_apply,smul_eq_mul,uq,F];rw[ms]
    refine sc rfl fun n _=>by ring
   rw[f5,nMl,mPw];dsimp only[g,W]
   have:2*Pi*ξ/(2*Pi)=ξ:=by field_simp[h0.ne']
   rw[this]
  have f1:Ig (fun t:V=>‖𝓕 f ((2*Pi)⁻¹*t)‖^2) :=c7.comp_mul_left' (iNz h0.ne');refine f1.congr (eF fun t=>?_);dsimp only;rw[d7]
  have:2*Pi*((2*Pi)⁻¹*t)=t:=by field_simp[h0.ne']
  rw[this]
 have c3:∀ t:V,g (-t)=g t:=by
  intro t
  have d8:‖F (-t)‖=‖F t‖:=by
   have e5:F (-t)=star (F t):=(by dsimp only[F];rw[Complex.star_def,map_sum];refine sc rfl fun n _=>?_;rw[map_mul,map_inv₀,Complex.conj_natCast,<-Complex.exp_conj];congr 2;simp only[map_mul,map_neg,cjI,cjR];push_cast;ring);rw[e5,norm_star]
  have d5:W (-t)=W t:=by dsimp only[W];have h1:m*(-t/(2*Pi))=-(m*(t/(2*Pi))):=(by ring);have h2:o*(-t/(2*Pi))=-(o*(t/(2*Pi))):=(by ring);rw[h1,h2,uk,uk,<-star_sub,norm_star]
  dsimp only[g];rw[d5,d8]
 have e0:∀ t:V,‖F t‖<=3:=by
  intro t
  calc
   ‖F t‖<=∑ n∈S,‖((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I))‖ :=nSm _ _
   _<=∑ _n∈S,(1:V)/(X:V):=by
      refine sls fun n hn=>?_;have e7:=mo.mp (hS hn);rw[nMl,nIv,cN]
      have f0:‖Ce (-Ci*(t:I)*(l (n:V):I))‖=1:=by
       have:-Ci*(t:I)*(l (n:V):I)=(((-(t*l (n:V)):V):I)*Ci):=by push_cast;ring
       rw[this,nE]
      rw[f0,mul_one,oDv];exact iAn h4 (by exact_mod_cast e7.1.le)
   _=(S.card:V)/(X:V):=by simp[dMi]
   _<=((Io X (4*X)).card:V)/(X:V):=by gcongr
   _=3:=by
      rw[nIo,show 4*X-X=3*X by omega,cMl,cOf]
      field_simp[h4.ne']
 have k5:∫ t in (0:V)..T1,g t<=36*T1^3*o^2:=by
  have c8:∀ t∈SI (0:V) T1,g t<=36*T1^2*o^2:=by
   intro t ht
   have f2:W t<=(2*o*T1)^2:=by
    dsimp only[W]
    have h9:‖𝓕 q0 (m*(t/(2*Pi))) - 𝓕 q0 (o*(t/(2*Pi)))‖ <=2*o*T1:=by
     calc
      ‖𝓕 q0 (m*(t/(2*Pi))) - 𝓕 q0 (o*(t/(2*Pi)))‖
        = ‖(𝓕 q0 (m*(t/(2*Pi)))-1) -
          (𝓕 q0 (o*(t/(2*Pi)))-1)‖:=by ring_nf
      _<=‖𝓕 q0 (m*(t/(2*Pi)))-1‖ +‖𝓕 q0 (o*(t/(2*Pi)))-1‖:=nSb _ _
      _<=2*Pi*|m*(t/(2*Pi))| +2*Pi*|o*(t/(2*Pi))| :=aLa (u5 _) (u5 _)
      _=(m+o)*t:=by have m1:0<=t:=ht.1;rw[aN (by positivity),aN (by positivity)];field_simp[h0.ne']
      _<=(2*o)*T1:=by nlinarith[ht.1,ht.2]
      _=2*o*T1:=by ring
    exact pL (nNn _) h9 2
   have g1:‖F t‖^2<=9:=by have:=pL (nNn _) (e0 t) 2;linarith
   calc
    g t=W t*‖F t‖^2:=rfl
    _<=(2*o*T1)^2*9:=mLm f2 g1 (sq0 _) (sq0 _)
    _=36*T1^2*o^2:=by ring
  calc
   ∫ t in (0:V)..T1,g t
     <= ∫ _t in (0:V)..T1,(36*T1^2*o^2:V) :=iMo f4.le (r.intervalIntegrable _ _) intervalIntegrable_const c8
   _=36*T1^3*o^2:=by simp;ring
 have k4:∫ t in T1..T,g t<=4*∫ t in T1..T,‖F t‖^2:=by
  have c8:∀ t∈SI T1 T,g t<=4*‖F t‖^2:=by
   intro t _
   have k2:W t<=4:=by dsimp only[W];have h1:‖𝓕 q0 (m*(t/(2*Pi))) - 𝓕 q0 (o*(t/(2*Pi)))‖<=2 :=(nSb _ _).trans (by linarith[uj (m*(t/(2*Pi))),uj (o*(t/(2*Pi)))]);have:=pL (nNn _) h1 2;linarith
   exact mR k2 (sq0 _)
  calc
   ∫ t in T1..T,g t
     <= ∫ t in T1..T,4*‖F t‖^2 :=iMo d1 (r.intervalIntegrable _ _)
       ((continuous_const.mul ((h5.norm).pow 2)).intervalIntegrable _ _) c8
   _=4*∫ t in T1..T,‖F t‖^2:=iIm _ _
 have d9:∀ L:V,0<L->∫ t in (-L)..L,‖F t‖^2<=60*(L/(X:V)+4):=by
  intro L hL;let a:J->I:=fun n=>if n∈S then ((n:I)⁻¹) else 0
  have g2:∀ t:V,F t=∑ n∈Io X (4*X),a n*Ce (-Ci*(t:I)*(l (n:V):I)):=by
   intro t;dsimp only[F,a];rw[<-sSb hS]
   . refine sc rfl fun n hn=>by simp[hn]
   . intro n _ hn;simp[hn]
  simp_rw[g2];have f6:=qu (A:=X) (B:=4*X) (T:=L) (a:=a) hX (by omega) hL
  have k7:∑ n∈Io X (4*X),‖a n‖^2<=3/(X:V):=by
   calc
    ∑ n∈Io X (4*X),‖a n‖^2
      <= ∑ _n∈Io X (4*X),(1:V)/((X:V)^2):=by
       refine sls fun n hn=>?_;simp only[mo] at hn;dsimp only[a]
       split_ifs
       . rw[nIv,cN,iPw,oDv];exact iAn (sqP h4) (pL h4.le (by exact_mod_cast hn.1.le) 2)
       . simp
    _=((Io X (4*X)).card:V)/((X:V)^2):=by simp[dMi]
    _=3/(X:V):=by
       rw[nIo,show 4*X-X=3*X by omega,cMl,cOf]
       field_simp[h4.ne']
  calc
   ∫ t in (-L)..L,‖∑ n∈Io X (4*X),a n *Ce (-Ci*(t:I)*(l (n:V):I))‖^2
     <= 20*(L+((4*X:J):V))*∑ n∈Io X (4*X),‖a n‖^2:=f6
   _<=20*(L+((4*X:J):V))*(3/(X:V)):=by gcongr
   _=60*(L/(X:V)+4):=by push_cast;field_simp[h4.ne'];ring
 have d2:∀ K:J,∫ t in T..((2:V)^K*T),g t <=3000*e^2*(2*Pi)^4/(m*T)^4:=by
  intro K
  have e4:∀ j:J,∫ t in ((2:V)^j*T)..((2:V)^(j+1)*T),g t <=(1440*e^2*(2*Pi)^4/(m*T)^4)*((1/8:V)^j):=by
   intro j;set L0:V:=(2:V)^j*T;set L1:V:=(2:V)^(j+1)*T;have c6:0<L0:=(by positivity);have k8:L1=2*L0:=(by dsimp only[L0,L1];rw[pSc];ring);have g0:L0<=L1:=(by linarith)
   have c4:∀ t∈SI L0 L1,W t<=4*e^2*(2*Pi)^4/(m*L0)^4:=by
    intro t ht;have h8:0<t:=ltL c6 ht.1
    have h1:‖𝓕 q0 (m*(t/(2*Pi)))‖<=e*(2*Pi)^2/(m*L0)^2:=by
     have c9:m*(t/(2*Pi))≠0:=by positivity
     calc
      ‖𝓕 q0 (m*(t/(2*Pi)))‖
        <= e/(m*(t/(2*Pi)))^2:=d0 _ c9
      _=e*(2*Pi)^2/(m*t)^2:=by field_simp[h0.ne',h6.ne',h8.ne']
      _<=e*(2*Pi)^2/(m*L0)^2:=by gcongr;exact ht.1
    have h2:‖𝓕 q0 (o*(t/(2*Pi)))‖<=e*(2*Pi)^2/(m*L0)^2:=by
     have c9:o*(t/(2*Pi))≠0:=by positivity
     calc
      ‖𝓕 q0 (o*(t/(2*Pi)))‖
        <= e/(o*(t/(2*Pi)))^2:=d0 _ c9
      _=e*(2*Pi)^2/(o*t)^2:=by field_simp[h0.ne',h7.ne',h8.ne']
      _<=e*(2*Pi)^2/(m*L0)^2:=by gcongr;exact ht.1
    have h9:‖𝓕 q0 (m*(t/(2*Pi))) - 𝓕 q0 (o*(t/(2*Pi)))‖ <=2*(e*(2*Pi)^2/(m*L0)^2) :=(nSb _ _).trans (by linarith);have g8:=pL (nNn _) h9 2
    calc
     W t<=(2*(e*(2*Pi)^2/(m*L0)^2))^2:=g8
     _=4*e^2*(2*Pi)^4/(m*L0)^4:=by ring
   have d3:∫ t in L0..L1,‖F t‖^2<=∫ t in (-L1)..L1,‖F t‖^2:=by
    have h1:∫ t in (-L1)..L1,‖F t‖^2=(∫ t in (-L1)..L0,‖F t‖^2)+∫ t in L0..L1,‖F t‖^2 :=(iA
      (((h5.norm).pow 2).intervalIntegrable _ _) (((h5.norm).pow 2).intervalIntegrable _ _)).symm
    have g9:0<=∫ t in (-L1)..L0,‖F t‖^2 :=intervalIntegral.integral_nonneg (by linarith) fun _ _=>sq0 _;linarith
   have g6:L1/(X:V)+4<=6*(2:V)^j:=by
    have g7:(1:V)<=(2:V)^j:=one_le_pow₀ (by norm_num);have m0:T/(X:V)<=1:=(dL1 h4).mpr k3
    have:L1/(X:V)=(2:V)^(j+1)*(T/(X:V)):=by dsimp only[L1];ring
    rw[this,pSc];nlinarith
   calc
    ∫ t in L0..L1,g t
      <= ∫ t in L0..L1,(4*e^2*(2*Pi)^4/(m*L0)^4)*‖F t‖^2 :=iMo g0 (r.intervalIntegrable _ _)
        ((continuous_const.mul ((h5.norm).pow 2)).intervalIntegrable _ _)
        fun t ht=>mR (c4 t ht) (sq0 _)
    _=(4*e^2*(2*Pi)^4/(m*L0)^4)*∫ t in L0..L1,‖F t‖^2 :=iIm _ _
    _<=(4*e^2*(2*Pi)^4/(m*L0)^4)*(60*(L1/(X:V)+4)):=by gcongr;exact d3.trans (d9 L1 (by linarith))
    _<=(4*e^2*(2*Pi)^4/(m*L0)^4)*(60*(6*(2:V)^j)):=by gcongr
    _=(1440*e^2*(2*Pi)^4/(m*T)^4)*((1/8:V)^j):=by
       dsimp only[L0];have e1:((2:V)^j)≠0:=(by positivity);have c1:(m*T)≠0:=(by positivity);rw[mul_left_comm m ((2:V)^j) T,mPw,one_div_pow]
       have e6:(8:V)^j=((2:V)^j)^3:=by rw[show (8:V)=2^3 by norm_num,<-pow_mul,mCm,pow_mul]
       rw[e6];field_simp[e1,c1];ring
  have c2:∫ t in T..((2:V)^K*T),g t =∑ j∈Rg K,∫ t in ((2:V)^j*T)..((2:V)^(j+1)*T),g t:=by
   induction K with
   | zero=>simp
   | succ K ih =>
    rw[Finset.sum_range_succ,<-ih]
    exact (iA
     (r.intervalIntegrable _ _) (r.intervalIntegrable _ _)).symm
  have e9:∀ M:J,∑ j∈Rg M,(1/8:V)^j<=2:=by
   intro M
   have h1:(∑ j∈Rg M,(1/8:V)^j)*(7/8:V)=1-(1/8:V)^M:=by
    induction M with
    | zero=>simp
    | succ M ih=>rw[Finset.sum_range_succ,add_mul,ih,pSc];ring
   have:(0:V)<=(1/8:V)^M:=by positivity
   linarith
  calc
   ∫ t in T..((2:V)^K*T),g t
     = ∑ j∈Rg K,∫ t in ((2:V)^j*T)..((2:V)^(j+1)*T),g t:=c2
   _<=∑ j∈Rg K,(1440*e^2*(2*Pi)^4/(m*T)^4)*((1/8:V)^j) :=sls fun j _=>e4 j
   _=(1440*e^2*(2*Pi)^4/(m*T)^4)*∑ j∈Rg K,(1/8:V)^j :=(ms _ _ _).symm
   _<=(1440*e^2*(2*Pi)^4/(m*T)^4)*2:=by gcongr;exact e9 K
   _<=3000*e^2*(2*Pi)^4/(m*T)^4:=by have g9:0<=e^2*(2*Pi)^4/(m*T)^4:=(by positivity);have ha:(1440*e^2*(2*Pi)^4/(m*T)^4)*2 =2880*(e^2*(2*Pi)^4/(m*T)^4):=(by ring);have hb:3000*e^2*(2*Pi)^4/(m*T)^4 =3000*(e^2*(2*Pi)^4/(m*T)^4):=(by ring);linarith
 set B:V:=36*T1^3*o^2+4*(∫ t in T1..T,‖F t‖^2) +3000*e^2*(2*Pi)^4/(m*T)^4
 have e3:∀ K:J,∫ t in (-((2:V)^K*T))..((2:V)^K*T),g t<=2*B:=by
  intro K;set L:V:=(2:V)^K*T;have g5:∫ t in (-L)..(0:V),g t=∫ t in (0:V)..L,g t:=(by have h:=intervalIntegral.integral_comp_neg (a:=(0:V)) (b:=L) g;simp only[neg_zero] at h;have k6:∫ x in (0:V)..L,g (-x)=∫ x in (0:V)..L,g x :=intervalIntegral.integral_congr fun x _=>c3 x;linarith)
  have f3:∫ t in (-L)..L,g t=2*∫ t in (0:V)..L,g t:=by
   have h1:=(iA (μ:=volume) (a:=-L) (b:=0) (c:=L)
    (r.intervalIntegrable _ _) (r.intervalIntegrable _ _)).symm
   linarith
  have g4:∫ t in (0:V)..L,g t =(∫ t in (0:V)..T1,g t)+(∫ t in T1..T,g t)+(∫ t in T..L,g t):=by
   have h1:=(iA (μ:=volume) (a:=0) (b:=T1) (c:=T)
    (r.intervalIntegrable _ _) (r.intervalIntegrable _ _)).symm
   have h2:=(iA (μ:=volume) (a:=0) (b:=T) (c:=L)
    (r.intervalIntegrable _ _) (r.intervalIntegrable _ _)).symm
   linarith
  have h3:=d2 K;linarith
 have g3:∫ t:V,g t<=2*B:=by
  let fk:J->V->V:=fun K=>Set.indicator (SO (-((2:V)^K*T)) ((2:V)^K*T)) g
  have e2:Filter.Tendsto (fun K:J=>∫ t:V,fk K t) aT (nhds (∫ t:V,g t)):=by
   refine MeasureTheory.tendsto_integral_of_dominated_convergence g ?_ d4 ?_ ?_
   . intro K;exact r.aestronglyMeasurable.indicator measurableSet_Ioc
   . intro K;refine eF fun t=>?_;dsimp only[fk]
     by_cases ht:t∈SO (-((2:V)^K*T)) ((2:V)^K*T)
     . rw[Set.indicator_of_mem ht,Real.norm_of_nonneg (a2 t)]
     . rw[Set.indicator_of_notMem ht,norm_zero];exact a2 t
   . refine eF fun t=>?_;have e8:Filter.Tendsto (fun K:J=>(2:V)^K*T) aT aT :=(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:V)<2)).atTop_mul_const d6;have k0:∀ᶠ K:J in aT,|t|<(2:V)^K*T :=e8.eventually (Filter.eventually_gt_atTop |t|);refine tendsto_const_nhds.congr' (k0.mono fun K hK=>?_);dsimp only[fk];have f7:t∈SO (-((2:V)^K*T)) ((2:V)^K*T) :=⟨by linarith[neg_abs_le t],by linarith[le_abs_self t]⟩;exact (Set.indicator_of_mem f7 g).symm
  have k1:∀ K:J,∫ t:V,fk K t<=2*B:=by
   intro K;dsimp only[fk]
   rw[MeasureTheory.integral_indicator measurableSet_Ioc,<-iO (by linarith[show (0:V)<=(2:V)^K*T by positivity])]
   exact e3 K
  exact le_of_tendsto e2 (eF k1)
 calc
  (1/(2*Pi))*∫ t:V,g t
    <= (1/(2*Pi))*(2*B):=by gcongr
  _=(1/Pi)*B:=by field_simp[pP.ne']
end S2
section S3a
open BigOperators
open scoped ArithmeticFunction.Moebius Classical
lemma wn (v:J) : (2:V)^v=1+∑ a∈Ic 1 v,(2:V)^(a-1):=by
 induction v with
 | zero=>simp
 | succ v ih =>
  have h:Ic 1 (v+1)=insert (v+1) (Ic 1 v):=(by ext a;simp only[mi,mIn];omega);rw[h,sIn (by simp only[mi];omega),aSc,pSc];linarith
lemma yk {p M:J} (hp:4<=p) : ∑ a∈Ic 1 M,(2:V)^(a-1)/(p:V)^a<=1/((p:V)-2):=by
 have h0:(4:V)<=(p:V):=(by exact_mod_cast hp);have e:(0:V)<(p:V):=(by linarith);have h:(0:V)<(p:V)-2:=(by linarith)
 have r:∀ M':J,(∑ a∈Ic 1 M',(2:V)^(a-1)/(p:V)^a)*((p:V)-2) =1-(2/(p:V))^M':=by
  intro M'
  induction M' with
  | zero=>simp
  | succ M' ih =>
   have m:Ic 1 (M'+1)=insert (M'+1) (Ic 1 M'):=(by ext a;simp only[mi,mIn];omega);rw[m,sIn (by simp only[mi];omega),add_mul,ih,aSc,pSc,pSc,dPw];field_simp[e.ne'];ring
 have h1:=r M;have o:0<=(2/(p:V))^M:=(by positivity);rw[lDv h];linarith
lemma ya (e:Fs J) (hP:∀ p∈e,p.Prime/\4<=p) : ∀ M:J,∑ m∈Ic 1 M,(2:V)^(∑ p∈e,m.factorization p) <= (M:V)*∏ p∈e,(1+1/((p:V)-2)):=by
 induction e using Finset.induction_on with
 | empty =>
  intro M;simp[nIc]
 | insert p e hp_not ih =>
  intro M;have r:p.Prime:=(hP p (Finset.mem_insert_self p e)).1;have c6:4<=p:=(hP p (Finset.mem_insert_self p e)).2;have h5:∀ q∈e,q.Prime/\4<=q:=fun q hq=>hP q (Finset.mem_insert_of_mem hq);have c1:=ih h5
  have h6:∀ m∈Ic 1 M,(2:V)^(∑ q∈insert p e,m.factorization q) =(2:V)^(∑ q∈e,m.factorization q) +∑ a∈Ic 1 M,if p^a∣m then (2:V)^(a-1)*(2:V)^(∑ q∈e,m.factorization q) else 0:=by
   intro m hm;simp only[mi] at hm;have h4:m≠0:=(by omega);rw[sIn hp_not,pow_add,wn (m.factorization p),add_mul,one_mul,sm];congr 1
   have h8:m.factorization p<=M:=by have d0:m.factorization p<2^(m.factorization p):=Nat.lt_two_pow_self;have d1:2^(m.factorization p)<=p^(m.factorization p) :=Nat.pow_le_pow_left (by omega) _;have c9:p^(m.factorization p)<=m :=lD (Nat.pos_of_ne_zero h4) (Nat.ordProj_dvd m p);omega
   rw[<-sF];refine sc ?_ (fun _ _=>rfl);ext a;simp only[mi,mf];constructor
   . intro ha;refine⟨⟨ha.1,ha.2.trans h8⟩,?_⟩;exact (r.pow_dvd_iff_le_factorization h4).mpr ha.2
   . rintro⟨⟨c8,_⟩,c2⟩;exact⟨c8,(r.pow_dvd_iff_le_factorization h4).mp c2⟩
  rw[sc rfl h6,sA,sC]
  have h3:∀ a∈Ic 1 M,∑ m∈Ic 1 M,(if p^a∣m then (2:V)^(a-1)*(2:V)^(∑ q∈e,m.factorization q) else 0) <=((2:V)^(a-1)/(p:V)^a)*((M:V)*∏ q∈e,(1+1/((q:V)-2))):=by
   intro a ha;rw[<-sF,<-ms]
   have c3:∑ m∈(Ic 1 M).filter (p^a∣·),(2:V)^(∑ q∈e,m.factorization q) =∑ k∈Ic 1 (M/p^a),(2:V)^(∑ q∈e,k.factorization q):=by
    have o:0<p^a:=pPs r.pos a;refine Finset.sum_bij (fun m _=>m/p^a) ?_ ?_ ?_ ?_
    . intro m hm;simp only[mf,mi] at hm ⊢
      rcases hm.2 with ⟨k,rfl⟩
      have h7:1<=k:=by
       by_contra a2
       have:k=0:=by omega
       subst this;simp at hm
      rw[Nat.mul_div_cancel_left k o];exact⟨h7,(Nat.le_div_iff_mul_le o).mpr (by rw[mCm];exact hm.1.2)⟩
    . intro m1 a1 m2 h9 c7;simp only[mf] at a1 h9;have h1:=Nat.mul_div_cancel' a1.2;have h2:=Nat.mul_div_cancel' h9.2;rw[<-h1,<-h2,c7]
    . intro k hk;simp only[mi] at hk;refine⟨p^a*k,?_,Nat.mul_div_cancel_left k o⟩;simp only[mf,mi];refine⟨⟨?_,?_⟩,dvd_mul_right _ _⟩
      . exact Nat.mul_pos o (by omega)
      . have:=(Nat.le_div_iff_mul_le o).mp hk.2;linarith[mCm k (p^a)]
    . intro m hm;simp only[mf,mi] at hm
      rcases hm.2 with ⟨k,rfl⟩
      have a2:k≠0:=(by intro h;subst h;simp at hm);rw[Nat.mul_div_cancel_left k o];congr 1;refine sc rfl fun q hq=>?_;have c5:q≠p:=fun h=>hp_not (h ▸ hq);rw[Nat.factorization_mul (pow_ne_zero a r.ne_zero) a2,Finsupp.add_apply,r.factorization_pow,Finsupp.single_eq_of_ne c5,zero_add]
   rw[c3]
   have c4:((M/p^a:J):V)<=(M:V)/(p:V)^a:=by rw[lDv (by positivity)];have h1:(M/p^a)*p^a<=M:=Nat.div_mul_le_self M (p^a);exact_mod_cast h1
   have h0:0<=∏ q∈e,(1+1/((q:V)-2)):=by
    refine Finset.prod_nonneg fun q hq=>?_
    have:(4:V)<=(q:V):=by exact_mod_cast (h5 q hq).2
    have:(0:V)<(q:V)-2:=by linarith
    positivity
   calc
    (2:V)^(a-1)*∑ k∈Ic 1 (M/p^a),(2:V)^(∑ q∈e,k.factorization q)
      <= (2:V)^(a-1)*(((M/p^a:J):V)*∏ q∈e,(1+1/((q:V)-2))) :=mL (c1 (M/p^a)) (by positivity)
    _<=(2:V)^(a-1)*(((M:V)/(p:V)^a)*∏ q∈e,(1+1/((q:V)-2))):=by gcongr
    _=((2:V)^(a-1)/(p:V)^a)*((M:V)*∏ q∈e,(1+1/((q:V)-2))):=by ring
  have h0:0<=∏ q∈e,(1+1/((q:V)-2)):=by
   refine Finset.prod_nonneg fun q hq=>?_
   have:(4:V)<=(q:V):=by exact_mod_cast (h5 q hq).2
   have:(0:V)<(q:V)-2:=by linarith
   positivity
  calc
   (∑ m∈Ic 1 M,(2:V)^(∑ q∈e,m.factorization q)) +∑ a∈Ic 1 M,∑ m∈Ic 1 M,(if p^a∣m then (2:V)^(a-1)*(2:V)^(∑ q∈e,m.factorization q) else 0)
     <= ((M:V)*∏ q∈e,(1+1/((q:V)-2))) +∑ a∈Ic 1 M,(((2:V)^(a-1)/(p:V)^a)*((M:V)*∏ q∈e,(1+1/((q:V)-2)))) :=aLa (c1 M) (sls h3)
   _=(1+∑ a∈Ic 1 M,(2:V)^(a-1)/(p:V)^a) *((M:V)*∏ q∈e,(1+1/((q:V)-2))):=by rw[<-sm];ring
   _<=(1+1/((p:V)-2))*((M:V)*∏ q∈e,(1+1/((q:V)-2))):=by gcongr;exact yk c6
   _=(M:V)*∏ q∈insert p e,(1+1/((q:V)-2)):=by rw[Finset.prod_insert hp_not];ring
lemma wf {h:Fs J} {M:J} (hP:∀ p∈h,p.Prime/\4<=p) (h5:∑ p∈h,(1:V)/(p:V)<=2) : ∑ m∈Ic 1 M,(2:V)^(∑ p∈h,m.factorization p)<=55*(M:V):=by
 have h1:=ya h hP M
 have h2:∏ p∈h,(1+1/((p:V)-2))<=55:=by
  have e:∏ p∈h,(1+1/((p:V)-2)) <=∏ p∈h,Ex (2/(p:V)):=by
   refine Finset.prod_le_prod (fun p hp=>?_) (fun p hp=>?_)
   . have:(4:V)<=(p:V):=by exact_mod_cast (hP p hp).2
     have:(0:V)<(p:V)-2:=by linarith
     positivity
   . have h6:(4:V)<=(p:V):=by exact_mod_cast (hP p hp).2
     have h0:(0:V)<(p:V)-2:=by linarith
     have h3:1/((p:V)-2)<=2/(p:V):=by rw[div_le_div_iff₀ h0 (by linarith)];linarith
     calc
      1+1/((p:V)-2)<=2/(p:V)+1:=by linarith
      _<=Ex (2/(p:V)):=Real.add_one_le_exp _
  rw[<-Real.exp_sum] at e
  have o:∑ p∈h,2/(p:V)<=4:=by
   have:∑ p∈h,2/(p:V)=2*∑ p∈h,(1:V)/(p:V):=by rw[ms];refine sc rfl fun p _=>by ring
   linarith
  have r:Ex 4<=55:=by
   have he:Ex 1<2.72:=lt_trans Real.exp_one_lt_d9 (by norm_num);have h4:Ex 4=(Ex 1)^4:=(by rw[<-Real.exp_nat_mul];norm_num);rw[h4];have:(Ex 1)^4<=(2.72:V)^4:=pL (eP 1).le he.le 4
   linarith[show (2.72:V)^4<=55 by norm_num]
  exact e.trans ((eLe.mpr o).trans r)
 calc
  ∑ m∈Ic 1 M,(2:V)^(∑ p∈h,m.factorization p)
    <= (M:V)*∏ p∈h,(1+1/((p:V)-2)):=h1
  _<=(M:V)*55:=by gcongr
  _=55*(M:V):=mCm _ _
lemma v0 (k x:J) : ((x:V)^k)<=((2*(k:V))^k)*(2:V)^x:=by
 by_cases hk:k=0
 . subst hk;simp;exact one_le_pow₀ (by norm_num)
 have h0:(1/2:V)<=l 2:=(by linarith[Real.log_two_gt_d9]);have h:((x:V)*l 2)^k/(k.factorial:V)<=Ex ((x:V)*l 2) :=Real.pow_div_factorial_le_exp ((x:V)*l 2) (by positivity) k
 have e:Ex ((x:V)*l 2)=(2:V)^x:=by rw[mCm,<-rDf (by norm_num:(0:V)<2),rN]
 rw[e] at h;have o:(k.factorial:V)<=(k:V)^k:=(by exact_mod_cast Nat.factorial_le_pow k);have m:((x:V)/2)^k<=((x:V)*l 2)^k :=pL (by positivity) (by nlinarith) k
 have r:((x:V)/2)^k<=(k.factorial:V)*(2:V)^x:=by rw[dLv (by positivity)] at h;rw[mCm ((2:V)^x)] at h;exact m.trans h
 rw[dPw] at r
 have h2:(x:V)^k<=(2:V)^k*(k.factorial:V)*(2:V)^x:=by rw[dLv (by positivity)] at r;linarith
 calc
  (x:V)^k<=(2:V)^k*(k.factorial:V)*(2:V)^x:=h2
  _<=(2:V)^k*(k:V)^k*(2:V)^x:=by gcongr
  _=(2*(k:V))^k*(2:V)^x:=by rw[mPw]
lemma w0 {I1:Fs J} {k Mlo Mhi Llo Lhi:J} {w:J->I}
  (h9:∀ p∈I1,p.Prime/\4<=p) (c6:∑ p∈I1,(1:V)/(p:V)<=2)
  (hk:1<=k) (e7:1<=Mlo) (_hM:Mlo<=Mhi) (hw:∀ m,‖w m‖<=1)
  (c2:∀(g:Fin k->J),(∀ i,g i∈I1)->∀ m∈Io Mlo Mhi,(∏ i:Fin k,g i)*m∈Io Llo Lhi) :
  let coeff:J->I:=fun n =>
   ((n:I)⁻¹)*∑ g∈Fintype.piFinset (fun _:Fin k=>I1),∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then w m else 0
  (∀ t:V,(∑ p∈I1,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k *(∑ m∈Io Mlo Mhi,w m*(m:I)⁻¹*Ce (-Ci*(t:I)*(l (m:V):I))) =∑ n∈Io Llo Lhi,coeff n*Ce (-Ci*(t:I)*(l (n:V):I))) /\
  ∑ n∈Io Llo Lhi,‖coeff n‖^2 <=56*(4*(k:V))^k*(∑ p∈I1,(1:V)/((p:V)^2))^k*((Mhi:V)/((Mlo:V)^2)):=by
 intro coeff;set e:=Fintype.piFinset (fun _:Fin k=>I1);have o:∀ g∈e,∀ i:Fin k,g i∈I1:=fun g hg i=>(Fintype.mem_piFinset.mp hg) i
 have h6:∀ g∈e,0<∏ i:Fin k,g i:=fun g hg =>
  pPr fun i _=>(h9 (g i) (o g hg i)).1.pos
 have d8:∀ t:V,(∑ p∈I1,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k *(∑ m∈Io Mlo Mhi,w m*(m:I)⁻¹*Ce (-Ci*(t:I)*(l (m:V):I))) =∑ n∈Io Llo Lhi,coeff n*Ce (-Ci*(t:I)*(l (n:V):I)):=by
  intro t
  have d4:(∑ p∈I1,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k =∑ g∈e,(((∏ i:Fin k,g i:J):I)⁻¹) *Ce (-Ci*(t:I)*(l ((∏ i:Fin k,g i:J):V):I)):=by
   rw[Finset.sum_pow'];refine sc rfl fun g hg=>?_
   rw[Finset.prod_mul_distrib,<-Complex.exp_sum,Nat.cast_prod,Nat.cast_prod,Real.log_prod (fun i _=>by exact_mod_cast (h9 (g i) (o g hg i)).1.ne_zero)]
   congr 1
   . rw[Finset.prod_inv_distrib]
   . congr 1;rw[Complex.ofReal_sum,ms]
  rw[d4,sm];simp_rw[ms]
  have d9:∑ n∈Io Llo Lhi,coeff n*Ce (-Ci*(t:I)*(l (n:V):I)) =∑ g∈e,∑ m∈Io Mlo Mhi,∑ n∈Io Llo Lhi,if (∏ i:Fin k,g i)*m=n then
      w m*((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I))
     else 0:=by
   have h1:∀ n∈Io Llo Lhi,coeff n*Ce (-Ci*(t:I)*(l (n:V):I)) =∑ g∈e,∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then
       w m*((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I))
      else 0:=by
    intro n _;dsimp only[coeff];rw[mAs,sm,ms];refine sc rfl fun g _=>?_;rw[sm,ms];refine sc rfl fun m _=>?_
    split_ifs <;> ring
   rw[sc rfl h1,sC];refine sc rfl fun g _=>sC
  rw[d9];refine sc rfl fun g hg=>sc rfl fun m hm=>?_;have d6:=c2 g (o g hg) m hm;rw[Finset.sum_ite_eq (Io Llo Lhi) ((∏ i:Fin k,g i)*m),if_pos d6]
  have c8:(0:V)<(m:V):=by simp only[mo] at hm;exact_mod_cast (by omega:0 < m)
  have c5:(0:V)<((∏ i:Fin k,g i:J):V):=(by exact_mod_cast h6 g hg);rw[cMl,cMl,lMl c5.ne' c8.ne',mul_inv];rw[Complex.ofReal_add,mul_add,Complex.exp_add];ring
 refine⟨d8,?_⟩
 let r:J->J:=fun n =>
  ∑ g∈e,∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then 1 else 0
 have c1:∀ n,‖coeff n‖<=(r n:V)/(n:V):=by
  intro n;dsimp only[coeff];rw[nMl,nIv,cN,<-div_eq_inv_mul];gcongr
  calc
   ‖∑ g∈e,∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then w m else 0‖
     <= ∑ g∈e,∑ m∈Io Mlo Mhi,‖if (∏ i:Fin k,g i)*m=n then w m else 0‖ :=(nSm _ _).trans (sls fun g _=>nSm _ _)
   _<=∑ g∈e,∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then (1:V) else 0:=by
      refine sls fun g _=>sls fun m _=>?_
      split_ifs
      . exact hw m
      . simp
   _=(r n:V):=by dsimp only[r];push_cast;rfl
 have d1:∀ n,1<=n->r n<=(∑ p∈I1,n.factorization p)^k:=by
  intro n e8;have e1:n≠0:=(by omega)
  have c9:∀ g∈e,(∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then 1 else 0) <=if g∈Fintype.piFinset (fun _:Fin k=>I1∩n.primeFactors) then 1 else 0:=by
   intro g hg
   by_cases hex:∃ m∈Io Mlo Mhi,(∏ i:Fin k,g i)*m=n
   . rcases hex with ⟨m0,c7,hmul⟩
     have c4:g∈Fintype.piFinset (fun _:Fin k=>I1∩n.primeFactors):=(by rw[Fintype.mem_piFinset];intro i;refine Finset.mem_inter.mpr ⟨o g hg i,nPf.mpr ⟨(h9 (g i) (o g hg i)).1,?_,e1⟩⟩;exact (Finset.dvd_prod_of_mem g (Finset.mem_univ i)).trans ⟨m0,hmul.symm⟩);rw[if_pos c4]
     have d0:∀ m∈Io Mlo Mhi,(∏ i:Fin k,g i)*m=n->m=m0:=fun m _ hm =>
      Nat.eq_of_mul_eq_mul_left (h6 g hg) (hm.trans hmul.symm)
     have c3:(∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then 1 else 0) =∑ m∈Io Mlo Mhi,if m=m0 then 1 else 0:=by
      refine sc rfl fun m hm=>?_
      by_cases heq:m=m0
      . subst heq;simp[hmul]
      . rw[if_neg heq,if_neg (fun h=>heq (d0 m hm h))]
     rw[c3,Finset.sum_ite_eq',if_pos c7]
   . push Not at hex;have h0:(∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then 1 else 0)=0 :=sZ fun m hm=>if_neg (hex m hm);rw[h0];split_ifs <;> omega
  calc
   r n<=∑ g∈e,if g∈Fintype.piFinset (fun _:Fin k=>I1∩n.primeFactors) then 1 else 0 :=sls c9
   _<=(Fintype.piFinset (fun _:Fin k=>I1∩n.primeFactors)).card:=by rw[<-sF,sCn,smul_eq_mul,mul_one];refine cl fun g hg=>(mf.mp hg).2
   _=(I1∩n.primeFactors).card^k:=by rw[Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
   _<=(∑ p∈I1,n.factorization p)^k:=by
      gcongr
      calc
       (I1∩n.primeFactors).card
         = ∑ _p∈I1∩n.primeFactors,1:=by simp
       _<=∑ p∈I1∩n.primeFactors,n.factorization p:=by refine sls fun p hp=>?_;have h7:=(Finset.mem_inter.mp hp).2;have e5:=(nPf.mp h7).1;have e4:=(nPf.mp h7).2.1;exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h7))
       _<=∑ p∈I1,n.factorization p :=Finset.sum_le_sum_of_subset (Finset.inter_subset_left)
 have a2:∑ n∈Io Llo Lhi,((r n:V)/(n:V))^2 =∑ g∈e,∑ m∈Io Mlo Mhi,((r ((∏ i:Fin k,g i)*m):V)/(((∏ i:Fin k,g i)*m:J):V)^2):=by
  have h1:∀ n∈Io Llo Lhi,((r n:V)/(n:V))^2 =∑ g∈e,∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then (r n:V)/(n:V)^2 else 0:=by
   intro n _;rw[dPw,sq,mul_div_assoc]
   conv_lhs=>arg 1;dsimp only[r];rw[Nat.cast_sum]
   rw[sm];refine sc rfl fun g _=>?_;rw[Nat.cast_sum,sm];refine sc rfl fun m _=>?_
   split_ifs <;> simp
  rw[sc rfl h1,sC];refine sc rfl fun g hg=>?_;rw[sC];refine sc rfl fun m hm=>?_;rw[Finset.sum_ite_eq (Io Llo Lhi) ((∏ i:Fin k,g i)*m),if_pos (c2 g (o g hg) m hm)]
 have a1:∀ g∈e,∀ m∈Io Mlo Mhi,(r ((∏ i:Fin k,g i)*m):V) <=(4*(k:V))^k*(1+(2:V)^(∑ p∈I1,m.factorization p)):=by
  intro g hg m hm;simp only[mo] at hm;have c7:m≠0:=(by omega);have d7:(∏ i:Fin k,g i)≠0:=(h6 g hg).ne';have d5:1<=(∏ i:Fin k,g i)*m:=Nat.mul_pos (h6 g hg) (by omega)
  have e0:∑ p∈I1,((∏ i:Fin k,g i)*m).factorization p =k+∑ p∈I1,m.factorization p:=by
   rw[Nat.factorization_mul d7 c7];simp_rw[Finsupp.add_apply];rw[sA];congr 1;rw[Nat.factorization_prod (fun i _=>(h9 (g i) (o g hg i)).1.ne_zero)];simp_rw[Finsupp.finsetSum_apply];rw[sC];have e3:∀ i:Fin k,∑ p∈I1,(g i).factorization p=1:=(by intro i;have hp:=(h9 (g i) (o g hg i)).1;rw[hp.factorization];have:∑ p∈I1,(Finsupp.single (g i) 1) p=∑ p∈I1,if g i=p then 1 else 0 :=sc rfl fun p _=>Finsupp.single_apply;rw[this,Finset.sum_ite_eq,if_pos (o g hg i)]);simp[e3]
  set h5:=∑ p∈I1,m.factorization p;have h1:(r ((∏ i:Fin k,g i)*m):V)<=((k:V)+(h5:V))^k:=(by have:=d1 ((∏ i:Fin k,g i)*m) d5;rw[e0] at this;exact_mod_cast this)
  have h2:((k:V)+(h5:V))^k<=(2:V)^k*((k:V)^k+(h5:V)^k):=by
   rcases le_total (k:V) (h5:V) with h | h
   . calc
      ((k:V)+(h5:V))^k<=(2*(h5:V))^k:=pL (by positivity) (by linarith) k
      _=(2:V)^k*(h5:V)^k:=mPw _ _ _
      _<=(2:V)^k*((k:V)^k+(h5:V)^k):=by gcongr;linarith[show (0:V)<=(k:V)^k by positivity]
   . calc
      ((k:V)+(h5:V))^k<=(2*(k:V))^k:=pL (by positivity) (by linarith) k
      _=(2:V)^k*(k:V)^k:=mPw _ _ _
      _<=(2:V)^k*((k:V)^k+(h5:V)^k):=by gcongr;linarith[show (0:V)<=(h5:V)^k by positivity]
  have h3:=v0 k h5
  have h4:(2:V)^k*((k:V)^k+(2*(k:V))^k*(2:V)^h5) <=(4*(k:V))^k*(1+(2:V)^h5):=by
   have e9:(k:V)^k<=(2*(k:V))^k :=pL (by positivity) (by linarith) k;have f0:(2:V)^k*(2*(k:V))^k=(4*(k:V))^k:=(by rw[<-mPw];congr 1;ring)
   nlinarith[show (0:V)<=(2:V)^k by positivity,show (0:V)<=(2:V)^h5 by positivity]
  exact h1.trans (h2.trans ((mL (aLa le_rfl h3) (pow_nonneg (by norm_num:(0:V)<=2) k)).trans h4))
 have e6:∑ m∈Io Mlo Mhi,(1+(2:V)^(∑ p∈I1,m.factorization p))/((m:V)^2) <=56*((Mhi:V)/((Mlo:V)^2)):=by
  have h8:(0:V)<(Mlo:V):=by exact_mod_cast (by omega:0<Mlo)
  have d3:Io Mlo Mhi⊆Ic 1 Mhi:=by intro m hm;simp only[mo,mi] at hm ⊢;omega
  calc
   ∑ m∈Io Mlo Mhi,(1+(2:V)^(∑ p∈I1,m.factorization p))/((m:V)^2)
     <= ∑ m∈Io Mlo Mhi,(1+(2:V)^(∑ p∈I1,m.factorization p))/((Mlo:V)^2):=by
      refine sls fun m hm=>?_;simp only[mo] at hm;have e2:(Mlo:V)<=(m:V):=(by exact_mod_cast hm.1.le)
      exact dL (by positivity) (sqP h8)
       (pL h8.le e2 2)
   _<=∑ m∈Ic 1 Mhi,(1+(2:V)^(∑ p∈I1,m.factorization p))/((Mlo:V)^2) :=ssn d3 fun _ _ _=>by positivity
   _=((Mhi:V)+∑ m∈Ic 1 Mhi,(2:V)^(∑ p∈I1,m.factorization p))/((Mlo:V)^2):=by rw[<-sDv,sA];simp[nIc]
   _<=((Mhi:V)+55*(Mhi:V))/((Mlo:V)^2):=by gcongr;exact wf h9 c6
   _=56*((Mhi:V)/((Mlo:V)^2)):=by ring
 have d2:∑ g∈e,(1:V)/(((∏ i:Fin k,g i:J):V)^2) =(∑ p∈I1,(1:V)/((p:V)^2))^k:=by rw[Finset.sum_pow'];refine sc rfl fun g _=>?_;rw[Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow]
 calc
  ∑ n∈Io Llo Lhi,‖coeff n‖^2
    <= ∑ n∈Io Llo Lhi,((r n:V)/(n:V))^2 :=sls fun n _=>pL (nNn _) (c1 n) 2
  _=∑ g∈e,∑ m∈Io Mlo Mhi,((r ((∏ i:Fin k,g i)*m):V)/(((∏ i:Fin k,g i)*m:J):V)^2):=a2
  _<=∑ g∈e,∑ m∈Io Mlo Mhi,(4*(k:V))^k*((1:V)/(((∏ i:Fin k,g i:J):V)^2)) *((1+(2:V)^(∑ p∈I1,m.factorization p))/((m:V)^2)):=by
     refine sls fun g hg=>sls fun m hm=>?_;rw[cMl,mPw];have h1:=a1 g hg m hm
     calc
      (r ((∏ i:Fin k,g i)*m):V)/(((∏ i:Fin k,g i:J):V)^2*(m:V)^2)
        <= ((4*(k:V))^k*(1+(2:V)^(∑ p∈I1,m.factorization p))) /(((∏ i:Fin k,g i:J):V)^2*(m:V)^2):=by gcongr
      _=(4*(k:V))^k*((1:V)/(((∏ i:Fin k,g i:J):V)^2)) *((1+(2:V)^(∑ p∈I1,m.factorization p))/((m:V)^2)):=by ring
  _=(4*(k:V))^k*(∑ g∈e,(1:V)/(((∏ i:Fin k,g i:J):V)^2)) *(∑ m∈Io Mlo Mhi,(1+(2:V)^(∑ p∈I1,m.factorization p))/((m:V)^2)):=by simp_rw[<-ms,<-sm];rw[<-ms]
  _<=(4*(k:V))^k*(∑ p∈I1,(1:V)/((p:V)^2))^k*(56*((Mhi:V)/((Mlo:V)^2))):=by rw[d2];gcongr
  _=56*(4*(k:V))^k*(∑ p∈I1,(1:V)/((p:V)^2))^k*((Mhi:V)/((Mlo:V)^2)):=by ring
lemma ws {I3:Fs J} {k N:J}
  (h2:∀ p∈I3,p.Prime) (_hk:1<=k)
  (h3:∀(g:Fin k->J),(∀ i,g i∈I3)->(∏ i:Fin k,g i)∈Ic N (4*N)) :
  let coeff:J->I:=fun n =>
   ((n:I)⁻¹)*((Fintype.piFinset (fun _:Fin k=>I3)).filter (fun g=>(∏ i:Fin k,g i)=n)).card
  (∀ t:V,(∑ p∈I3,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k =∑ n∈Ic N (4*N),coeff n*Ce (-Ci*(t:I)*(l (n:V):I))) /\
  ∑ n∈Ic N (4*N),‖coeff n‖^2 <=((k:V)^k)*(∑ p∈I3,(1:V)/((p:V)^2))^k:=by
 intro coeff;set h:=Fintype.piFinset (fun _:Fin k=>I3);have e:∀ g∈h,∀ i:Fin k,g i∈I3:=fun g m i=>(Fintype.mem_piFinset.mp m) i
 have c6:∀ t:V,(∑ p∈I3,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k =∑ n∈Ic N (4*N),coeff n*Ce (-Ci*(t:I)*(l (n:V):I)):=by
  intro t
  have c4:(∑ p∈I3,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I)))^k =∑ g∈h,(((∏ i:Fin k,g i:J):I)⁻¹) *Ce (-Ci*(t:I)*(l ((∏ i:Fin k,g i:J):V):I)):=by
   rw[Finset.sum_pow'];refine sc rfl fun g m=>?_
   rw[Finset.prod_mul_distrib,<-Complex.exp_sum,Nat.cast_prod,Nat.cast_prod,Real.log_prod (fun i _=>by exact_mod_cast (h2 (g i) (e g m i)).ne_zero)]
   congr 1
   . rw[Finset.prod_inv_distrib]
   . congr 1;rw[Complex.ofReal_sum,ms]
  rw[c4]
  have h0:=(Finset.sum_fiberwise_of_maps_to (s:=h) (t:=Ic N (4*N))
   (g:=fun g=>∏ i:Fin k,g i) (fun g m=>h3 g (e g m))
   (fun g=>(((∏ i:Fin k,g i:J):I)⁻¹) *Ce (-Ci*(t:I)*(l ((∏ i:Fin k,g i:J):V):I)))).symm
  rw[h0];refine sc rfl fun n _=>?_;dsimp only[coeff]
  have a1:∑ g∈h with (∏ i:Fin k,g i)=n,(((∏ i:Fin k,g i:J):I)⁻¹) *Ce (-Ci*(t:I)*(l ((∏ i:Fin k,g i:J):V):I)) =∑ g∈h with (∏ i:Fin k,g i)=n,((n:I)⁻¹)*Ce (-Ci*(t:I)*(l (n:V):I)) :=sc rfl fun g m=>by rw[(mf.mp m).2]
  rw[a1,sCn,nsmul_eq_mul];ring
 refine⟨c6,?_⟩;let b:J->J:=fun n=>(h.filter (fun g=>(∏ i:Fin k,g i)=n)).card
 have c1:∀ n,b n<=k^k:=by
  intro n
  by_cases hb0:b n=0
  . omega
  have c7:(h.filter (fun g=>(∏ i:Fin k,g i)=n)).Nonempty :=Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
  rcases c7 with ⟨g0,hg0⟩
  have o:=(mf.mp hg0).1;have r:∏ i:Fin k,g0 i=n:=(mf.mp hg0).2;have c8:n≠0:=(by rw[<-r];exact Finset.prod_ne_zero_iff.mpr fun i _=>(h2 (g0 i) (e g0 o i)).ne_zero)
  have c3:h.filter (fun g=>(∏ i:Fin k,g i)=n) ⊆
    Fintype.piFinset (fun _:Fin k=>n.primeFactors):=by
   intro g m;rw[Fintype.mem_piFinset];intro i;have h9:=(mf.mp m).1;have a2:∏ j:Fin k,g j=n:=(mf.mp m).2;exact nPf.mpr ⟨h2 (g i) (e g h9 i),(Finset.dvd_prod_of_mem g (Finset.mem_univ i)).trans (a2 ▸ dvd_rfl),c8⟩
  have h6:n.primeFactors.card<=k:=by
   have h5:n.primeFactors⊆Finset.univ.image g0:=by intro p hp;have h4:=(nPf.mp hp).1;have h7:p∣∏ i:Fin k,g0 i:=r.symm ▸ (nPf.mp hp).2.1;obtain⟨i,_,hi⟩:=(h4.prime.dvd_finsetProd_iff g0).mp h7;have h8:=h2 (g0 i) (e g0 o i);have c5:p=g0 i:=(Nat.prime_dvd_prime_iff_eq h4 h8).mp hi;exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,c5.symm⟩
   calc
    n.primeFactors.card<=(Finset.univ.image g0).card:=cl h5
    _<=(Finset.univ:Fs (Fin k)).card:=Finset.card_image_le
    _=k:=by simp
  calc
   b n<=(Fintype.piFinset (fun _:Fin k=>n.primeFactors)).card:=cl c3
   _=n.primeFactors.card^k:=by rw[Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
   _<=k^k:=Nat.pow_le_pow_left h6 k
 have c2:∑ g∈h,(1:V)/(((∏ i:Fin k,g i:J):V)^2) =(∑ p∈I3,(1:V)/((p:V)^2))^k:=by rw[Finset.sum_pow'];refine sc rfl fun g _=>?_;rw[Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow]
 have h1:∑ n∈Ic N (4*N),(b n:V)/((n:V)^2) =∑ g∈h,(1:V)/(((∏ i:Fin k,g i:J):V)^2):=by
  have h0:=(Finset.sum_fiberwise_of_maps_to (s:=h) (t:=Ic N (4*N))
   (g:=fun g=>∏ i:Fin k,g i) (fun g m=>h3 g (e g m))
   (fun g=>(1:V)/(((∏ i:Fin k,g i:J):V)^2))).symm
  rw[h0];refine sc rfl fun n _=>?_
  have hc:∑ g∈h with (∏ i:Fin k,g i)=n,(1:V)/(((∏ i:Fin k,g i:J):V)^2) =∑ g∈h with (∏ i:Fin k,g i)=n,(1:V)/((n:V)^2) :=sc rfl fun g m=>by rw[(mf.mp m).2]
  rw[hc,sCn,nsmul_eq_mul];dsimp only[b];ring
 calc
  ∑ n∈Ic N (4*N),‖coeff n‖^2
    = ∑ n∈Ic N (4*N),(b n:V)*((b n:V)/((n:V)^2)):=by refine sc rfl fun n _=>?_;dsimp only[coeff,b];rw[nMl,nIv,cN,cN];ring
  _<=∑ n∈Ic N (4*N),((k:V)^k)*((b n:V)/((n:V)^2)):=by refine sls fun n _=>?_;gcongr;exact_mod_cast c1 n
  _=((k:V)^k)*∑ n∈Ic N (4*N),(b n:V)/((n:V)^2):=(ms _ _ _).symm
  _=((k:V)^k)*(∑ p∈I3,(1:V)/((p:V)^2))^k:=by rw[h1,c2]
private lemma qx {k p:J} (o:Squarefree k) : k.factorization p<=1:=by
 by_contra h
 push Not at h;have h0:k.factorization p≠0:=Nat.ne_of_gt (lt_trans Nat.zero_lt_one h);have e:p∈k.primeFactors:=(by rw[<-Nat.support_factorization];exact Finsupp.mem_support_iff.mpr h0);have m:p.Prime:=Nat.prime_of_mem_primeFactors e;have r:p^2∣k:=(m.pow_dvd_iff_le_factorization o.ne_zero).mpr h;rw[sq] at r;exact m.not_isUnit (o p r)
private lemma up {T:Fs J} (o:∀ p∈T,p.Prime) : Squarefree (∏ p∈T,p):=by
 induction T using Finset.induction_on with
 | empty=>simp
 | insert p T hp_not ih =>
  rw[Finset.prod_insert hp_not];have m:=o p (Finset.mem_insert_self p T);have h:∀ q∈T,q.Prime:=fun q hq=>o q (Finset.mem_insert_of_mem hq)
  have e:Nat.Coprime p (∏ q∈T,q) :=Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes m (h q hq)).mpr (fun heq=>hp_not (heq ▸ hq))
  exact (Nat.squarefree_mul e).mpr ⟨m.squarefree,ih h⟩
private lemma qo {k:J} (e:Squarefree k) : ∏ p∈k.primeFactors,p=k:=by
 have h:=Nat.prod_factorization_pow_eq_self e.ne_zero;rw[Finsupp.prod,Nat.support_factorization] at h;refine (Finset.prod_congr rfl fun p hp=>?_).trans h;have o:=qx (p:=p) e
 have r:1<=k.factorization p:=Nat.one_le_iff_ne_zero.mpr
  (Finsupp.mem_support_iff.mp (by rwa[Nat.support_factorization]))
 have m:k.factorization p=1:=(by omega);rw[m,pow_one]
private lemma qm {k:J} (h:Squarefree k) : Nt k=∏ p∈k.primeFactors,(p-1):=by
 have e:k≠0:=h.ne_zero;rw[Nat.totient_eq_prod_factorization e];refine Finset.prod_congr rfl fun p hp=>?_
 have m:k.factorization p=1:=by
  have o:k.factorization p<=1:=qx h
  have r:1<=k.factorization p:=Nat.one_le_iff_ne_zero.mpr
   (Finsupp.mem_support_iff.mp (by rwa[Nat.support_factorization]))
  omega
 dsimp only;rw[m,Nat.sub_self,pow_zero,one_mul]
private lemma vy (z:J) (S:Fs J) (hS:∀ p∈S,p.Prime) : ∑ m∈(Ic 1 z).filter (fun m=>m.primeFactors=S),(1:V)/(m:V) <= ∏ p∈S,(1:V)/((p:V)-1):=by
 induction S using Finset.induction_on with
 | empty =>
  have c4:(Ic 1 z).filter (fun m=>m.primeFactors=∅)⊆{1}:=by
   intro m hm;simp only[mf,mi,Finset.mem_singleton] at hm ⊢
   by_contra hne1
   obtain⟨p,hp,c1⟩:=Nat.exists_prime_and_dvd hne1;have h6:p∈m.primeFactors:=nPf.mpr ⟨hp,c1,by omega⟩;rw[hm.2] at h6;simp at h6
  calc
   ∑ m∈(Ic 1 z).filter (fun m=>m.primeFactors=∅),(1:V)/(m:V)
     <= ∑ m∈({1}:Fs J),(1:V)/(m:V) :=ssn c4 fun _ _ _=>by positivity
   _=1:=by simp
   _=∏ p∈(∅:Fs J),(1:V)/((p:V)-1):=by simp
 | insert p S hp_not ih =>
  have hp:p.Prime:=hS p (Finset.mem_insert_self p S);have c3:∀ q∈S,q.Prime:=fun q hq=>hS q (Finset.mem_insert_of_mem hq);let A:=(Ic 1 z).filter (fun m=>m.primeFactors=insert p S);let B:=(Ic 1 z).filter (fun m=>m.primeFactors=S)
  have c5:A⊆((Ic 1 z) ×ˢ B).image (fun x=>p^x.1*x.2):=by
   intro m hm;simp only[A,mf,mi] at hm;have c2:m≠0:=(by omega);have c1:p∈m.primeFactors:=(by rw[hm.2];exact Finset.mem_insert_self p S);set a:=m.factorization p;have d2:1<=a:=Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa[Nat.support_factorization]))
   have a2:a<=z:=by have h1:a<2^a:=Nat.lt_two_pow_self;have h2:2^a<=p^a:=Nat.pow_le_pow_left hp.two_le a;have h3:p^a<=m:=lD (by omega) (Nat.ordProj_dvd m p);omega
   set r:=m/p^a;have o:p^a*r=m:=Nat.mul_div_cancel' (Nat.ordProj_dvd m p);have c6:1<=r:=Nat.div_pos (lD (by omega) (Nat.ordProj_dvd m p)) (pPs hp.pos a);have h9:r<=z:=(Nat.div_le_self m (p^a)).trans hm.1.2
   have h8:¬(p∣r):=by intro c7;have h1:p^(a+1)∣m:=(by rw[pSc,<-o];exact mul_dvd_mul_left (p^a) c7);have h2:=(hp.pow_dvd_iff_le_factorization c2).mp h1;omega
   have h7:r.primeFactors=S:=by
    ext q;constructor
    . intro hq;have h:=(nPf.mp hq).1;have e:=(nPf.mp hq).2.1
      have h4:q∈insert p S:=by rw[<-hm.2];exact nPf.mpr ⟨h,e.trans ⟨p^a,by rw[mCm,o]⟩,c2⟩
      rcases mIn.mp h4 with rfl | h0
      . exact absurd e h8
      . exact h0
    . intro h0;have h:=c3 q h0;have h4:q∈m.primeFactors:=(by rw[hm.2];exact Finset.mem_insert_of_mem h0);have e:q∣p^a*r:=o.symm ▸ (nPf.mp h4).2.1
      rcases h.dvd_mul.mp e with hqp | hqm'
      . have d1:q=p:=(Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow hqp);exact absurd (d1 ▸ h0) hp_not
      . exact nPf.mpr ⟨h,hqm',by omega⟩
   exact Finset.mem_image.mpr ⟨(a,r),Finset.mem_product.mpr
    ⟨mi.mpr ⟨d2,a2⟩,mf.mpr ⟨mi.mpr ⟨c6,h9⟩,h7⟩⟩,o⟩
  have a1:∑ a∈Ic 1 z,(1:V)/((p:V)^a)<=(1:V)/((p:V)-1):=by
   have d4:(2:V)<=(p:V):=(by exact_mod_cast hp.two_le);have h5:(0:V)<(p:V)-1:=(by linarith)
   have d0:∀ M':J,(∑ a∈Ic 1 M',(1:V)/((p:V)^a))*((p:V)-1) =1-(1/(p:V))^M':=by
    intro M'
    induction M' with
    | zero=>simp
    | succ M' ihM =>
     have c8:Ic 1 (M'+1)=insert (M'+1) (Ic 1 M'):=(by ext a;simp only[mi,mIn];omega);rw[c8,sIn (by simp only[mi];omega),add_mul,ihM,pSc,pSc,dPw,one_pow];have c9:(p:V)≠0:=(by linarith);field_simp[c9];ring
   rw[lDv h5,d0 z]
   linarith[show (0:V)<=(1/(p:V))^z by positivity]
  let g:J × J->J:=fun x=>p^x.1*x.2
  calc
   ∑ m∈A,(1:V)/(m:V)
     <= ∑ m∈((Ic 1 z) ×ˢ B).image g,(1:V)/(m:V) :=ssn c5 fun _ _ _=>by positivity
   _<=(∑ a∈Ic 1 z,(1:V)/((p:V)^a))*∑ r∈B,(1:V)/(r:V):=by
      refine (Finset.sum_image_le_of_nonneg (f:=fun m:J=>(1:V)/(m:V)) fun _ _=>by positivity).trans_eq ?_
      dsimp only[g];rw[Finset.sum_product,sm];refine sc rfl fun a _=>?_;rw[ms];refine sc rfl fun r _=>?_;rw[cMl,cPw];ring
   _<=((1:V)/((p:V)-1))*∏ q∈S,(1:V)/((q:V)-1):=by
      have d3:(2:V)<=(p:V):=(by exact_mod_cast hp.two_le);have h5:(0:V)<(p:V)-1:=(by linarith)
      exact mLm a1 (ih c3) (snn fun _ _=>by positivity) (by positivity)
   _=∏ q∈insert p S,(1:V)/((q:V)-1):=by rw[Finset.prod_insert hp_not]
private lemma vp (z:J) (_hz:1<=z) : ∑ m∈Ic 1 z,(1:V)/(m:V) <= ∑ k∈(Ic 1 z).filter Squarefree,(1:V)/(Nt k:V):=by
 let o:J->J:=fun m=>∏ p∈m.primeFactors,p
 have r:∀ m∈Ic 1 z,o m∈(Ic 1 z).filter Squarefree:=by intro m hm;simp only[mi] at hm;have h2:Squarefree (o m) :=up fun p h=>(nPf.mp h).1;have e:o m∣m:=Nat.prod_primeFactors_dvd m;exact mf.mpr ⟨mi.mpr ⟨Nat.pos_of_ne_zero h2.ne_zero,(lD (by omega) e).trans hm.2⟩,h2⟩
 rw[(Finset.sum_fiberwise_of_maps_to r (fun m=>(1:V)/(m:V))).symm];refine sls fun k hk=>?_;simp only[mf,mi] at hk;have h0:Squarefree k:=hk.2
 have h3:(Ic 1 z).filter (fun m=>o m=k) ⊆
   (Ic 1 z).filter (fun m=>m.primeFactors=k.primeFactors):=by
  intro m hm;simp only[mf,mi] at hm ⊢;refine⟨hm.1,?_⟩;rw[<-hm.2];dsimp only[o];ext p;rw[nPf,nPf];have h1:(∏ q∈m.primeFactors,q)≠0 :=Finset.prod_ne_zero_iff.mpr fun q hq=>(nPf.mp hq).1.ne_zero;constructor
  . rintro⟨h,e,_⟩;exact⟨h,Finset.dvd_prod_of_mem _ (nPf.mpr ⟨h,e,by omega⟩),h1⟩
  . rintro⟨h,e,_⟩;obtain⟨q,hq,h4⟩:=(h.prime.dvd_finsetProd_iff id).mp e;have h5:p=q:=(Nat.prime_dvd_prime_iff_eq h (nPf.mp hq).1).mp h4;subst h5;exact nPf.mp hq
 calc
  ∑ m∈(Ic 1 z).filter (fun m=>o m=k),(1:V)/(m:V)
    <= ∑ m∈(Ic 1 z).filter (fun m=>m.primeFactors=k.primeFactors),(1:V)/(m:V) :=ssn h3 fun _ _ _=>by positivity
  _<=∏ p∈k.primeFactors,(1:V)/((p:V)-1) :=vy z k.primeFactors fun p h=>(nPf.mp h).1
  _=(1:V)/(Nt k:V):=by rw[qm h0,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one];congr 1;refine Finset.prod_congr rfl fun p h=>?_;rw[cSb (nPf.mp h).1.one_lt.le,c1n]
def uf (z r:J):Prop :=∀ p:J,p.Prime->p<=z->¬(p∣r)
lemma w5 {Z z:J} (hZ:1<=Z) (hz:2<=z) : (((Ic 1 Z).filter (uf z)).card:V) <= (Z:V)/l (z:V)+(z:V)^2:=by
 set f9:=(Ic 1 z).filter Squarefree;set G:V:=∑ k∈f9,(1:V)/(Nt k:V)
 have c8:l (z:V)<=G:=by
  have m4:l (z:V)<=∑ m∈Ic 1 z,(1:V)/(m:V):=by
   have k5:∀ M:J,l ((M+1:J):V)<=∑ m∈Ic 1 M,(1:V)/(m:V):=by
    intro M
    induction M with
    | zero=>simp
    | succ M ih =>
     have p5:Ic 1 (M+1)=insert (M+1) (Ic 1 M):=(by ext m;simp only[mi,mIn];omega);rw[p5,sIn (by simp only[mi];omega)];have d7:(0:V)<((M+1:J):V):=(by positivity);have d6:(0:V)<((M+2:J):V):=(by positivity)
     have n6:l ((M+2:J):V)-l ((M+1:J):V)<=1/((M+1:J):V):=by
      rw[<-lDv2 d6.ne' d7.ne'];have d5:=lSb1 (dPs d6 d7)
      have h6:((M+2:J):V)/((M+1:J):V)-1=1/((M+1:J):V):=by push_cast;field_simp[show ((M:V)+1)≠0 by positivity];ring
      linarith
     linarith
   have d5:l (z:V)<=l ((z+1:J):V) :=lL (by positivity) (by exact_mod_cast Nat.le_succ z);exact d5.trans (k5 z)
  exact m4.trans (vp z (by omega))
 have c1:0<G:=ltL (lP (by exact_mod_cast (by omega:1<z))) c8
 let e:J->V:=fun d =>
  (d:V)*∑ k∈(Ic 1 z).filter (d∣·),((μ (k/d):ℤ):V)*(((μ k:ℤ):V)/((Nt k:V)*G))
 have d3:G=∑ k∈Ic 1 z,(((μ k:ℤ):V)^2)/(Nt k:V):=by
  dsimp only[G,f9];rw[sF];refine sc rfl fun k _=>?_
  by_cases hsq:Squarefree k
  . rw[if_pos hsq]
    have:((μ k:ℤ):V)^2=1:=by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    rw[this]
  . rw[if_neg hsq,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq];simp
 have m1:e 1=1:=by
  dsimp only[e];have c7:(Ic 1 z).filter (1∣·)=Ic 1 z:=(by ext k;simp);rw[c7,c1n,one_mul];have c3:∑ k∈Ic 1 z,((μ (k/1):ℤ):V)*(((μ k:ℤ):V)/((Nt k:V)*G)) =(∑ k∈Ic 1 z,(((μ k:ℤ):V)^2)/(Nt k:V))/G:=(by rw[sDv];refine sc rfl fun k _=>?_;rw[Nat.div_one];ring);rw[c3,<-d3,div_self c1.ne']
 have m6:∀ k∈Ic 1 z,∑ d∈(Ic 1 z).filter (k∣·),e d/(d:V) =((μ k:ℤ):V)/((Nt k:V)*G):=by
  intro k hk;simp only[mi] at hk
  have o:∀ d∈(Ic 1 z).filter (k∣·),e d/(d:V)=∑ m∈Ic 1 z,if d∣m then ((μ (m/d):ℤ):V)*(((μ m:ℤ):V)/((Nt m:V)*G)) else 0:=by
   intro d hd;simp only[mf,mi] at hd
   have e9:(d:V)≠0:=by exact_mod_cast (by omega:d≠0)
   dsimp only[e];rw[mul_div_cancel_left₀ _ e9,sF]
  rw[sc rfl o,sC]
  have g8:∀ m∈Ic 1 z,(∑ d∈(Ic 1 z).filter (k∣·),if d∣m then ((μ (m/d):ℤ):V)*(((μ m:ℤ):V)/((Nt m:V)*G)) else 0) =if m=k then ((μ k:ℤ):V)/((Nt k:V)*G) else 0:=by
   intro m hm;simp only[mi] at hm
   by_cases hkm:k∣m
   . rcases hkm with ⟨q,rfl⟩
     have h8:0<q:=by
      by_contra h;have:q=0:=by omega
      subst this;simp at hm
     have g2:∑ d∈(Ic 1 z).filter (k∣·),(if d∣k*q then ((μ (k*q/d):ℤ):V) else 0) =∑ s∈q.divisors,((μ s:ℤ):V):=by
      rw[<-sF];refine Finset.sum_bij (fun d _=>k*q/d) ?_ ?_ ?_ ?_
      . intro d hd;simp only[mf,mi] at hd
        rcases hd.1.2 with ⟨t,rfl⟩
        have g1:t∣q:=(mul_dvd_mul_iff_left (by omega:k≠0)).mp hd.2;rw[Nat.mul_div_mul_left q t (by omega:0<k)];exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd g1,h8.ne'⟩
      . intro d1 h4 d2 h7 h6;simp only[mf,mi] at h4 h7;have o:=Nat.div_mul_cancel h4.2;have h2:=Nat.div_mul_cancel h7.2;have e0:k*q/d1≠0:=Nat.div_pos (lD (by omega) h4.2) (by omega) |>.ne';rw[h6] at o;exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (h6 ▸ e0)) (o.trans h2.symm)
      . intro s hs;have h5:s∣q:=(Nat.mem_divisors.mp hs).1;have a2:0<s:=Nat.pos_of_dvd_of_pos h5 h8;refine⟨k*(q/s),?_,?_⟩
        . simp only[mf,mi];have f3:1<=q/s:=Nat.div_pos (lD h8 h5) a2;refine⟨⟨⟨Nat.mul_pos (by omega) f3,?_⟩,dvd_mul_right _ _⟩,?_⟩
          . exact (Nat.mul_le_mul_left k (Nat.div_le_self q s)).trans hm.2
          . exact mul_dvd_mul_left k (Nat.div_dvd_of_dvd h5)
        . rw[Nat.mul_div_mul_left q (q/s) (by omega:0<k),Nat.div_div_self h5 h8.ne']
      . intro d _;rfl
     have m5:∑ d∈(Ic 1 z).filter (k∣·),(if d∣k*q then ((μ (k*q/d):ℤ):V)*(((μ (k*q):ℤ):V)/((Nt (k*q):V)*G)) else 0) =(∑ d∈(Ic 1 z).filter (k∣·),if d∣k*q then ((μ (k*q/d):ℤ):V) else 0) *(((μ (k*q):ℤ):V)/((Nt (k*q):V)*G)):=by rw[sm];refine sc rfl fun d _=>by split_ifs <;> ring
     rw[m5,g2]
     have p2:∑ s∈q.divisors,(μ s:ℤ)=if q=1 then 1 else 0:=by
      have h:=congrArg (fun f:ArithmeticFunction ℤ=>f q) ArithmeticFunction.moebius_mul_coe_zeta;simp only[ArithmeticFunction.mul_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,ArithmeticFunction.one_apply] at h;have c3:∑ x∈q.divisorsAntidiagonal,μ x.1*((if x.2=0 then (0:J) else 1:J):ℤ) =∑ s∈q.divisors,μ s:=(by rw[Nat.sum_divisorsAntidiagonal (fun a b=>μ a*((if b=0 then (0:J) else 1:J):ℤ))];refine sc rfl fun s hs=>?_;have h5:=(Nat.mem_divisors.mp hs).1;have e0:q/s≠0:=(Nat.div_pos (lD h8 h5) (Nat.pos_of_dvd_of_pos h5 h8)).ne';simp[e0]);rw[<-c3];exact h
     have k9:∑ s∈q.divisors,((μ s:ℤ):V)=if q=1 then 1 else 0:=(by rw[<-Int.cast_sum,p2];split_ifs <;> simp);rw[k9]
     by_cases d4:q=1
     . subst d4;simp
     . rw[if_neg d4,zero_mul,if_neg];intro h6
       have:k*q=k*1:=by simpa using h6
       exact d4 (Nat.eq_of_mul_eq_mul_left (by omega:0<k) this)
   . have e0:m≠k:=fun h=>hkm (h ▸ dvd_rfl);rw[if_neg e0];refine sZ fun d hd=>?_;have r9:k∣d:=(mf.mp hd).2;rw[if_neg (fun hdm=>hkm (r9.trans hdm))]
  rw[sc rfl g8,Finset.sum_ite_eq',if_pos (mi.mpr hk)]
 have d0:∀ d∈Ic 1 z,|e d|<=1:=by
  intro d hd;simp only[mi] at hd
  by_cases hsq_d:Squarefree d
  . have e9:d≠0:=hsq_d.ne_zero
    have p6:(0:V)<(Nt d:V):=by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have c3:e d=((μ d:ℤ):V)*((d:V)/((Nt d:V)*G)) *∑ r∈((Ic 1 (z/d)).filter (fun r=>Squarefree r/\Nat.Coprime d r)),(1:V)/(Nt r:V):=by
     dsimp only[e]
     have e6:∑ k∈(Ic 1 z).filter (d∣·),((μ (k/d):ℤ):V)*(((μ k:ℤ):V)/((Nt k:V)*G)) =∑ r∈Ic 1 (z/d),((μ r:ℤ):V)*(((μ (d*r):ℤ):V)/((Nt (d*r):V)*G)):=by
      refine Finset.sum_bij (fun k _=>k/d) ?_ ?_ ?_ ?_
      . intro k hk;simp only[mf,mi] at hk ⊢
        rcases hk.2 with ⟨r,rfl⟩
        have n0:1<=r:=by
         by_contra h
         have:r=0:=by omega
         subst this;simp at hk
        rw[Nat.mul_div_cancel_left r (by omega)];exact⟨n0,(Nat.le_div_iff_mul_le (by omega)).mpr (by rw[mCm];exact hk.1.2)⟩
      . intro k1 n3 k2 n2 h6;simp only[mf] at n3 n2;rw[<-Nat.mul_div_cancel' n3.2,<-Nat.mul_div_cancel' n2.2,h6]
      . intro r hr;simp only[mi] at hr;refine⟨d*r,?_,Nat.mul_div_cancel_left r (by omega)⟩;simp only[mf,mi]
        have d5:d*r<=z:=by have:=(Nat.le_div_iff_mul_le (by omega)).mp hr.2;linarith[mCm r d]
        exact⟨⟨Nat.mul_pos (by omega) (by omega),d5⟩,dvd_mul_right _ _⟩
      . intro k hk;simp only[mf] at hk
        conv_rhs=>rw[Nat.mul_div_cancel' hk.2]
     rw[e6,sF,ms,ms];refine sc rfl fun r _=>?_
     by_cases hrc:Squarefree r/\Nat.Coprime d r
     . rw[if_pos hrc];have f4:μ (d*r)=μ d*μ r :=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hrc.2;have f2:Nt (d*r)=Nt d*Nt r :=Nat.totient_mul hrc.2;have g7:((μ r:ℤ):V)^2=1:=(by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hrc.1);rw[f4,f2];push_cast
       have h2:((μ r:ℤ):V)*((μ d:ℤ):V)*((μ r:ℤ):V)=((μ d:ℤ):V):=by
        have:((μ r:ℤ):V)*((μ d:ℤ):V)*((μ r:ℤ):V)=((μ d:ℤ):V)*((μ r:ℤ):V)^2:=by ring
        rw[this,g7,mul_one]
       rw[mul_div_assoc',<-mAs,h2];ring
     . rw[if_neg hrc,mul_zero]
       have p1:¬Squarefree (d*r):=by
        intro e1;apply hrc;refine⟨e1.of_mul_right,?_⟩
        by_contra hncop
        have s0:1<Nat.gcd d r:=by have s9:Nat.gcd d r≠1:=hncop;have s8:0<Nat.gcd d r:=Nat.gcd_pos_of_pos_left r (by omega);omega
        obtain⟨p,hp,f1⟩:=Nat.exists_prime_and_dvd s0.ne';have p0:p∣d:=f1.trans (Nat.gcd_dvd_left d r);have n9:p∣r:=f1.trans (Nat.gcd_dvd_right d r);have f8:p*p∣d*r:=mul_dvd_mul p0 n9;exact hp.not_isUnit (e1 p f8)
       rw[ArithmeticFunction.moebius_eq_zero_of_not_squarefree p1];simp
    rw[c3,aMl,aMl];have f7:|((μ d:ℤ):V)|=1:=(by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq_d)
    rw[f7,one_mul,aPs (by positivity:0<(d:V)/((Nt d:V)*G)),aN (snn fun _ _=>by positivity)]
    have e5:(d:V)/(Nt d:V)=∑ s∈d.divisors,(1:V)/(Nt s:V):=by
     have o:(d:V)/(Nt d:V)=∏ p∈d.primeFactors,(1+(1:V)/((p:V)-1)):=by
      have m7:d=∏ p∈d.primeFactors,p:=(qo hsq_d).symm;rw[qm hsq_d]
      conv_lhs=>arg 1;rw[m7]
      rw[Nat.cast_prod,Nat.cast_prod,<-Finset.prod_div_distrib];refine Finset.prod_congr rfl fun p hp=>?_;have f8:2<=p:=(nPf.mp hp).1.two_le;rw[cSb (by omega:1<=p),c1n]
      have n8:(p:V)-1≠0:=by
       have:(2:V)<=(p:V):=by exact_mod_cast f8
       linarith
      field_simp[n8];ring
     rw[o];rw[Finset.prod_one_add];refine Finset.sum_bij (fun T _=>∏ p∈T,p) ?_ ?_ ?_ ?_
     . intro T hT;have c2:=mPs2.mp hT;refine Nat.mem_divisors.mpr ⟨?_,e9⟩
       conv_rhs=>rw[<-qo hsq_d]
       exact Finset.prod_dvd_prod_of_subset _ _ _ c2
     . intro T1 s7 T2 s6 h6;have n5:=mPs2.mp s7;have n4:=mPs2.mp s6;ext p;constructor
       . intro hp;have c6:=(nPf.mp (n5 hp)).1;have c9:p∣∏ q∈T2,q:=h6 ▸ Finset.dvd_prod_of_mem _ hp;obtain⟨q,hq,d9⟩:=(c6.prime.dvd_finsetProd_iff id).mp c9;have c5:=(nPf.mp (n4 hq)).1;exact ((Nat.prime_dvd_prime_iff_eq c6 c5).mp d9) ▸ hq
       . intro hp;have c6:=(nPf.mp (n4 hp)).1;have c9:p∣∏ q∈T1,q:=h6.symm ▸ Finset.dvd_prod_of_mem _ hp;obtain⟨q,hq,d9⟩:=(c6.prime.dvd_finsetProd_iff id).mp c9;have c5:=(nPf.mp (n5 hq)).1;exact ((Nat.prime_dvd_prime_iff_eq c6 c5).mp d9) ▸ hq
     . intro s hs;have m9:s∣d:=(Nat.mem_divisors.mp hs).1;have k6:Squarefree s:=hsq_d.squarefree_of_dvd m9;exact⟨s.primeFactors,mPs2.mpr (Nat.primeFactors_mono m9 e9),qo k6⟩
     . intro T hT;have c2:=mPs2.mp hT;have f0:Squarefree (∏ p∈T,p) :=up fun p hp=>(nPf.mp (c2 hp)).1
       have k8:(∏ p∈T,p).primeFactors=T:=by
        ext p;rw[nPf];constructor
        . rintro⟨hp,c9,_⟩;obtain⟨q,hq,d9⟩:=(hp.prime.dvd_finsetProd_iff id).mp c9;have c5:=(nPf.mp (c2 hq)).1;exact ((Nat.prime_dvd_prime_iff_eq hp c5).mp d9) ▸ hq
        . intro hp;exact⟨(nPf.mp (c2 hp)).1,Finset.dvd_prod_of_mem _ hp,f0.ne_zero⟩
       rw[qm f0,k8,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one];congr 1;refine Finset.prod_congr rfl fun p hp=>?_;have r7:1<=p:=(nPf.mp (c2 hp)).1.one_lt.le;rw[cSb r7,c1n]
    set h9:=(Ic 1 (z/d)).filter (fun r=>Squarefree r/\Nat.Coprime d r)
    have d8:(∑ s∈d.divisors,(1:V)/(Nt s:V)) *(∑ r∈h9,(1:V)/(Nt r:V))<=G:=by
     rw[sm];simp_rw[ms];rw[<-Finset.sum_product']
     have p3:Set.InjOn (fun p:J × J=>p.1*p.2) (↑(d.divisors ×ˢ h9):Set (J × J)):=by
      intro ⟨s1,r1⟩ o ⟨s2,r2⟩ h2 h6;dsimp only at h6;simp only[Finset.mem_coe,Finset.mem_product,Nat.mem_divisors,h9,mf] at o h2;have g5:s1=Nat.gcd (s1*r1) d:=(by have c4:Nat.Coprime r1 d:=o.2.2.2.symm;rw[mCm,Nat.Coprime.gcd_mul_left_cancel s1 c4,Nat.gcd_eq_left o.1.1]);have g4:s2=Nat.gcd (s2*r2) d:=(by have c4:Nat.Coprime r2 d:=h2.2.2.2.symm;rw[mCm,Nat.Coprime.gcd_mul_left_cancel s2 c4,Nat.gcd_eq_left h2.1.1]);have hs:s1=s2:=(by rw[g5,h6,<-g4]);subst hs;have a2:0<s1:=Nat.pos_of_dvd_of_pos o.1.1 (by omega);exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left a2 h6)
     have e7:∑ p∈d.divisors ×ˢ h9,((1:V)/(Nt p.1:V))*((1:V)/(Nt p.2:V)) =∑ k∈(d.divisors ×ˢ h9).image (fun p=>p.1*p.2),(1:V)/(Nt k:V):=(by rw[Finset.sum_image p3];refine sc rfl fun ⟨s,r⟩ hsr=>?_;simp only[Finset.mem_product,Nat.mem_divisors,h9,mf] at hsr;have c4:Nat.Coprime s r:=hsr.2.2.2.coprime_dvd_left hsr.1.1;rw[Nat.totient_mul c4,cMl];ring);rw[e7]
     refine ssn ?_ (fun _ _ _=>by positivity)
     intro k hk
     rcases Finset.mem_image.mp hk with ⟨⟨s,r⟩,hsr,rfl⟩
     simp only[Finset.mem_product,Nat.mem_divisors,h9,mf,mi] at hsr;have a2:1<=s:=Nat.pos_of_dvd_of_pos hsr.1.1 (by omega);have k7:s<=d:=lD (by omega) hsr.1.1;have c4:Nat.Coprime s r:=hsr.2.2.2.coprime_dvd_left hsr.1.1;have g3:Squarefree (s*r) :=(Nat.squarefree_mul c4).mpr ⟨hsq_d.squarefree_of_dvd hsr.1.1,hsr.2.2.1⟩
     have m0:s*r<=z:=by
      calc
       s*r<=d*r:=Nat.mul_le_mul_right r k7
       _<=d*(z/d):=Nat.mul_le_mul_left d hsr.2.1.2
       _<=z:=Nat.mul_div_le z d
     exact mf.mpr ⟨mi.mpr ⟨Nat.mul_pos a2 hsr.2.1.1,m0⟩,g3⟩
    calc
     (d:V)/((Nt d:V)*G)*∑ r∈h9,(1:V)/(Nt r:V)
       = ((d:V)/(Nt d:V)*∑ r∈h9,(1:V)/(Nt r:V))/G:=by ring
     _<=G/G:=by rw[e5];exact dR d8 c1.le
     _=1:=div_self c1.ne'
  . have m2:e d=0:=by
     dsimp only[e];have h0:∑ k∈(Ic 1 z).filter (d∣·),((μ (k/d):ℤ):V)*(((μ k:ℤ):V)/((Nt k:V)*G))=0:=(by refine sZ fun k hk=>?_;have s5:d∣k:=(mf.mp hk).2;have g6:¬Squarefree k:=fun h=>hsq_d (h.squarefree_of_dvd s5);rw[ArithmeticFunction.moebius_eq_zero_of_not_squarefree g6];simp);rw[h0,mul_zero]
    rw[m2,abs_zero];norm_num
 have e3:(((Ic 1 Z).filter (uf z)).card:V) <=∑ r∈Ic 1 Z,(∑ d∈(Ic 1 z).filter (·∣r),e d)^2:=by
  calc
   (((Ic 1 Z).filter (uf z)).card:V)
     = ∑ _r∈(Ic 1 Z).filter (uf z),(1:V):=by simp
   _=∑ r∈(Ic 1 Z).filter (uf z),(∑ d∈(Ic 1 z).filter (·∣r),e d)^2:=by
      refine sc rfl fun r hr=>?_;simp only[mf,mi] at hr
      have c7:(Ic 1 z).filter (·∣r)={1}:=by
       ext d;simp only[mf,mi,Finset.mem_singleton];constructor
       . rintro⟨⟨h4,s3⟩,s4⟩
         by_contra hdne1
         obtain⟨p,hp,n1⟩:=Nat.exists_prime_and_dvd hdne1;have r5:p<=z:=(lD (by omega) n1).trans s3;exact hr.2 p hp r5 (n1.trans s4)
       . rintro rfl;exact⟨⟨le_rfl,by omega⟩,one_dvd r⟩
      rw[c7,Finset.sum_singleton,m1,one_pow]
   _<=∑ r∈Ic 1 Z,(∑ d∈(Ic 1 z).filter (·∣r),e d)^2 :=ssn (fs _ _) (fun _ _ _=>sq0 _)
 have f6:∑ r∈Ic 1 Z,(∑ d∈(Ic 1 z).filter (·∣r),e d)^2 =∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z/Nat.lcm d1 d2:J):V):=by
  have r6:∀ r∈Ic 1 Z,(∑ d∈(Ic 1 z).filter (·∣r),e d)^2 =∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,if Nat.lcm d1 d2∣r then e d1*e d2 else 0:=by
   intro r _;rw[sq,sF,sm];refine sc rfl fun d1 _=>?_;rw[ms];refine sc rfl fun d2 _=>?_
   by_cases o:d1∣r <;> by_cases h2:d2∣r
   . rw[if_pos o,if_pos h2,if_pos (Nat.lcm_dvd o h2)]
   . rw[if_pos o,if_neg h2,mul_zero,if_neg (fun h=>h2 ((Nat.dvd_lcm_right d1 d2).trans h))]
   . rw[if_neg o,zero_mul,if_neg (fun h=>o ((Nat.dvd_lcm_left d1 d2).trans h))]
   . rw[if_neg o,zero_mul,if_neg (fun h=>o ((Nat.dvd_lcm_left d1 d2).trans h))]
  rw[sc rfl r6,sC];refine sc rfl fun d1 h4=>?_;rw[sC];refine sc rfl fun d2 h7=>?_;rw[<-sF,sCn,nsmul_eq_mul,mCm];congr 1;simp only[mi] at h4 h7;have a1:0<Nat.lcm d1 d2:=Nat.lcm_pos (by omega) (by omega)
  have m8:((Ic 1 Z).filter (Nat.lcm d1 d2∣·)).card=Z/Nat.lcm d1 d2:=by
   have e6:(Ic 1 Z).filter (Nat.lcm d1 d2∣·) =(Ic 1 (Z/Nat.lcm d1 d2)).image (fun q=>Nat.lcm d1 d2*q):=by
    ext r;simp only[mf,mi,Finset.mem_image];constructor
    . rintro⟨⟨n0,r3⟩,⟨q,rfl⟩⟩
      have d4:1<=q:=by
       by_contra h
       have:q=0:=by omega
       subst this;omega
      exact⟨q,⟨d4,(Nat.le_div_iff_mul_le a1).mpr (by rw[mCm];exact r3)⟩,rfl⟩
    . rintro⟨q,⟨d4,r4⟩,rfl⟩;have d5:Nat.lcm d1 d2*q<=Z:=(by have:=(Nat.le_div_iff_mul_le a1).mp r4;linarith[mCm q (Nat.lcm d1 d2)]);exact⟨⟨Nat.mul_pos a1 (by omega),d5⟩,dvd_mul_right _ _⟩
   rw[e6,Finset.card_image_of_injective _ (mul_right_injective₀ a1.ne'),nIc];exact aSc _ 1
  exact_mod_cast m8
 have e8:∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V))=(Z:V)/G:=by
  have f5:∀ d1∈Ic 1 z,∀ d2∈Ic 1 z,(1:V)/(Nat.lcm d1 d2:V) =((1:V)/((d1:V)*(d2:V))) *∑ k∈Ic 1 z,if k∣d1/\k∣d2 then (Nt k:V) else 0:=by
   intro d1 h4 d2 h7;simp only[mi] at h4 h7
   have c7:(Ic 1 z).filter (fun k=>k∣d1/\k∣d2)=(Nat.gcd d1 d2).divisors:=by
    ext k;simp only[mf,mi,Nat.mem_divisors];have g9:0<Nat.gcd d1 d2:=Nat.gcd_pos_of_pos_left d2 (by omega);constructor
    . rintro⟨_,o,h2⟩;exact⟨Nat.dvd_gcd o h2,g9.ne'⟩
    . rintro⟨hk,_⟩;have o:k∣d1:=hk.trans (Nat.gcd_dvd_left d1 d2);have h2:k∣d2:=hk.trans (Nat.gcd_dvd_right d1 d2);exact⟨⟨Nat.pos_of_dvd_of_pos o (by omega),(lD (by omega) o).trans h4.2⟩,o,h2⟩
   rw[<-sF,c7,<-Nat.cast_sum,Nat.sum_totient];have t2:(Nat.gcd d1 d2:V)*(Nat.lcm d1 d2:V)=(d1:V)*(d2:V):=(by exact_mod_cast Nat.gcd_mul_lcm d1 d2)
   have k3:(d1:V)≠0:=by exact_mod_cast (by omega:d1≠0)
   have k0:(d2:V)≠0:=by exact_mod_cast (by omega:d2≠0)
   have m3:(Nat.lcm d1 d2:V)≠0:=by exact_mod_cast (Nat.lcm_pos (by omega) (by omega)).ne'
   field_simp[k3,k0,m3];linarith
  have c3:∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V)) =(Z:V)*∑ k∈Ic 1 z,(Nt k:V) *(∑ d∈(Ic 1 z).filter (k∣·),e d/(d:V))^2:=by
   have o:∀ d1∈Ic 1 z,∀ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V)) =∑ k∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)):=by
    intro d1 h4 d2 h7;have h:=f5 d1 h4 d2 h7;have hl:e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V)) =(Z:V)*(e d1*e d2)*((1:V)/(Nat.lcm d1 d2:V)):=(by ring);rw[hl,h,<-mAs,ms];refine sc rfl fun k _=>?_
    by_cases o:k∣d1 <;> by_cases h2:k∣d2
    . simp[o,h2];ring
    . simp[o,h2]
    . simp[o,h2]
    . simp[o,h2]
   calc
    ∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V))
      = ∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,∑ k∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)) :=sc rfl fun d1 h4=>sc rfl fun d2 h7=>o d1 h4 d2 h7
    _=∑ k∈Ic 1 z,(Z:V)*(Nt k:V) *(∑ d1∈Ic 1 z,if k∣d1 then e d1/(d1:V) else 0) *(∑ d2∈Ic 1 z,if k∣d2 then e d2/(d2:V) else 0):=by
       rw[sC]
       have r0:∑ d2∈Ic 1 z,∑ d1∈Ic 1 z,∑ k∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)) =∑ k∈Ic 1 z,∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)):=by
        calc
         _=∑ d2∈Ic 1 z,∑ k∈Ic 1 z,∑ d1∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)) :=sc rfl fun _ _=>sC
         _=∑ k∈Ic 1 z,∑ d2∈Ic 1 z,∑ d1∈Ic 1 z,(Z:V)*(Nt k:V) *((if k∣d1 then e d1/(d1:V) else 0)*(if k∣d2 then e d2/(d2:V) else 0)) :=sC
         _=_:=sc rfl fun _ _=>sC
       rw[r0];refine sc rfl fun k _=>?_;simp_rw[<-ms,<-sm];ring
    _=(Z:V)*∑ k∈Ic 1 z,(Nt k:V) *(∑ d∈(Ic 1 z).filter (k∣·),e d/(d:V))^2:=by rw[ms];refine sc rfl fun k _=>?_;rw[sq,sF];ring
  rw[c3]
  have e4:∑ k∈Ic 1 z,(Nt k:V) *(∑ d∈(Ic 1 z).filter (k∣·),e d/(d:V))^2=1/G:=by
   have k4:∀ k∈Ic 1 z,(Nt k:V)*(∑ d∈(Ic 1 z).filter (k∣·),e d/(d:V))^2 =((((μ k:ℤ):V)^2)/(Nt k:V))/G^2:=by
    intro k hk;rw[m6 k hk];simp only[mi] at hk
    have g0:(Nt k:V)≠0:=by exact_mod_cast (Nat.totient_pos.mpr (by omega:0<k)).ne'
    field_simp[g0,c1.ne']
   rw[sc rfl k4,<-sDv,<-d3];field_simp[c1.ne']
  rw[e4];ring
 have p4:∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z/Nat.lcm d1 d2:J):V)<=(Z:V)/G+(z:V)^2:=by
  rw[<-e8]
  have p7:(∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z/Nat.lcm d1 d2:J):V)) -
    (∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V)))<=(z:V)^2:=by
   rw[<-sS]
   calc
    ∑ d1∈Ic 1 z,((∑ d2∈Ic 1 z,e d1*e d2*((Z/Nat.lcm d1 d2:J):V)) -
        (∑ d2∈Ic 1 z,e d1*e d2*((Z:V)/(Nat.lcm d1 d2:V))))
      = ∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,e d1*e d2*(((Z/Nat.lcm d1 d2:J):V)-(Z:V)/(Nat.lcm d1 d2:V)):=by
       refine sc rfl fun d1 _=>?_;rw[<-sS]
       refine sc rfl fun d2 _=>by ring
    _<=∑ d1∈Ic 1 z,∑ d2∈Ic 1 z,(1:V):=by
       refine sls fun d1 h4=>sls fun d2 h7=>?_;refine (le_abs_self _).trans ?_;rw[aMl,aMl];have o:=d0 d1 h4;have h2:=d0 d2 h7;simp only[mi] at h4 h7
       have e2:(0:V)<(Nat.lcm d1 d2:V):=by exact_mod_cast Nat.lcm_pos (by omega) (by omega)
       have p8:((Z/Nat.lcm d1 d2:J):V)<=(Z:V)/(Nat.lcm d1 d2:V):=by rw[lDv e2];exact_mod_cast Nat.div_mul_le_self Z (Nat.lcm d1 d2)
       have p9:(Z:V)/(Nat.lcm d1 d2:V)-1<((Z/Nat.lcm d1 d2:J):V):=by
        rw[sub_lt_iff_lt_add,div_lt_iff₀ e2]
        have r8:Z<(Z/Nat.lcm d1 d2+1)*Nat.lcm d1 d2:=by have:=Nat.div_add_mod Z (Nat.lcm d1 d2);have t0:=Nat.mod_lt Z (Nat.lcm_pos (by omega:0<d1) (by omega:0<d2));nlinarith
        have t1:(Z:V)<((Z/Nat.lcm d1 d2:J)+1)*(Nat.lcm d1 d2:V):=(by exact_mod_cast r8);linarith
       have h3:|((Z/Nat.lcm d1 d2:J):V)-(Z:V)/(Nat.lcm d1 d2:V)|<=1 :=abs_le.mpr ⟨by linarith,by linarith⟩
       have:|e d1| * |e d2|<=1:=by nlinarith[abs_nonneg (e d1),abs_nonneg (e d2)]
       nlinarith[abs_nonneg (e d1),abs_nonneg (e d2),abs_nonneg (((Z/Nat.lcm d1 d2:J):V)-(Z:V)/(Nat.lcm d1 d2:V))]
    _=(z:V)^2:=by simp[nIc,sq]
  linarith
 have n7:(Z:V)/G<=(Z:V)/l (z:V) :=dL (by positivity) (lP (by exact_mod_cast (by omega:1<z))) c8;exact e3.trans (f6 ▸ p4.trans (by linarith))
lemma y5 {X y K n:J} (hy:2<=y) (hK:4*X<y^(K+1))
  (hn:n∈Io X (4*X)) (_hX:1<=X) :
  let Pbig:=(Io y (4*X)).filter Pr
  (if q4 y n then (1:I) else 0) =∑ j∈Rg (K+1),((-1:I)^j) *∑ T∈Pbig.powersetCard j,if (∏ p∈T,p)∣n then (1:I) else 0:=by
 intro Pbig;simp only[mo] at hn;have d1:n≠0:=(by omega);set Q:=n.primeFactors.filter (y<·)
 have h3:Q⊆Pbig:=by intro p m;simp only[Q,Pbig,mf,mo] at m ⊢;have c8:=(nPf.mp m.1).1;have c4:=(nPf.mp m.1).2.1;exact⟨⟨m.2,(lD (by omega) c4).trans hn.2⟩,c8⟩
 have c1:Q.card<=K:=by
  by_contra hgt
  push Not at hgt
  have h1:y^(K+1)<∏ p∈Q,p:=by
   have d7:y^Q.card<∏ p∈Q,p:=by
    obtain⟨q,hq⟩:=Finset.card_pos.mp (by omega:0<Q.card);have c6:y<q:=(mf.mp hq).2
    have h4:y^(Q.erase q).card<=∏ p∈Q.erase q,p:=by
     calc
      y^(Q.erase q).card=∏ _p∈Q.erase q,y:=(Finset.prod_const y).symm
      _<=∏ p∈Q.erase q,p:=Finset.prod_le_prod' fun p m =>
         (mf.mp (Finset.mem_erase.mp m).2).2.le
    have h6:0<y^(Q.erase q).card:=pPs (by omega) _;have h7:Q.card=(Q.erase q).card+1:=(Finset.card_erase_add_one hq).symm;rw[h7,pow_succ',<-Finset.mul_prod_erase Q (fun p=>p) hq];exact Nat.mul_lt_mul_of_lt_of_le' c6 h4 h6
   have d6:y^(K+1)<=y^Q.card:=nPr (by omega) (by omega);omega
  have h5:(∏ p∈Q,p)∣n :=(Finset.prod_dvd_prod_of_subset _ _ _ (fs _ _)).trans (Nat.prod_primeFactors_dvd n);have d9:(∏ p∈Q,p)<=n:=lD (by omega) h5;omega
 have r:∀ T∈Pbig.powerset,((∏ p∈T,p)∣n)<->T⊆Q:=by
  intro T hT;have d0:=mPs2.mp hT;constructor
  . intro h5 p m;have o:=d0 m;simp only[Pbig,mf,mo] at o;have h2:p∣n:=(Finset.dvd_prod_of_mem _ m).trans h5;exact mf.mpr ⟨nPf.mpr ⟨o.2,h2,d1⟩,o.1.1⟩
  . intro d3;have h8:T⊆n.primeFactors:=d3.trans (fs _ _);exact (Finset.prod_dvd_prod_of_subset _ _ _ h8).trans (Nat.prod_primeFactors_dvd n)
 have e:q4 y n<->Q=∅:=by
  unfold q4;simp only[Q,Finset.eq_empty_iff_forall_notMem,mf,nPf];constructor
  . rintro⟨_,h⟩ p ⟨⟨m,h2,_⟩,d8⟩;have:=h p m h2;omega
  . intro h;refine⟨by omega,fun p m h2=>?_⟩
    by_contra hgt;push Not at hgt
    exact h p ⟨⟨m,h2,d1⟩,hgt⟩
 have a1:(∑ j∈Rg (K+1),((-1:I)^j) *∑ T∈Pbig.powersetCard j,if (∏ p∈T,p)∣n then (1:I) else 0) =∑ T∈Q.powerset,(-1:I)^T.card:=by
  have c7:∀ j∈Rg (K+1),((-1:I)^j)*(∑ T∈Pbig.powersetCard j,if (∏ p∈T,p)∣n then (1:I) else 0) =∑ T∈Q.powersetCard j,(-1:I)^T.card:=by
   intro j _;rw[ms]
   have h9:Q.powersetCard j⊆Pbig.powersetCard j:=fun T hT=>by
    rw[mPc] at hT ⊢;exact⟨hT.1.trans h3,hT.2⟩
   rw[<-sSb h9]
   . refine sc rfl fun T hT=>?_;have c2:=mPc.mp hT;have h0:T∈Pbig.powerset:=mPs2.mpr (c2.1.trans h3);rw[if_pos ((r T h0).mpr c2.1),c2.2,mul_one]
   . intro T d5 d4;have c3:=mPc.mp d5;have h0:T∈Pbig.powerset:=mPs2.mpr c3.1;have c9:¬(T⊆Q):=fun h=>d4 (mPc.mpr ⟨h,c3.2⟩);rw[if_neg (mt (r T h0).mp c9),mul_zero]
  rw[sc rfl c7]
  have d2:=(Finset.sum_fiberwise_of_maps_to (s:=Q.powerset) (t:=Rg (K+1))
   (g:=Finset.card) (fun T hT=>mr.mpr (Nat.lt_succ_of_le
    ((cl (mPs2.mp hT)).trans c1)))
   (fun T=>(-1:I)^T.card)).symm
  rw[d2];refine sc rfl fun j _=>?_;refine sc ?_ (fun _ _=>rfl);ext T;simp only[mPc,mf,mPs2]
 rw[a1]
 have a2:∑ T∈Q.powerset,(-1:I)^T.card=if Q=∅ then 1 else 0:=by
  by_cases hQe:Q=∅
  . rw[hQe];simp
  . rw[if_neg hQe];have h1:=Finset.prod_one_add (s:=Q) (f:=fun _=>(-1:I));have c5:∏ _p∈Q,(1+(-1:I))=0 :=Finset.prod_eq_zero (Finset.nonempty_iff_ne_empty.mpr hQe).choose_spec (by ring);rw[c5] at h1;simpa only[Finset.prod_const] using h1.symm
 rw[a2]
 by_cases hs:q4 y n
 . rw[if_pos hs,if_pos (e.mp hs)]
 . rw[if_neg hs,if_neg (mt e.mpr hs)]
lemma vi (h:Fs J) (K:J) : ∑ j∈Rg (K+1),∑ T∈h.powersetCard j,(1:V)/((∏ p∈T,p:J):V) <= Ex (∑ p∈h,(1:V)/(p:V)):=by
 have h1:∑ j∈Rg (K+1),∑ T∈h.powersetCard j,(1:V)/((∏ p∈T,p:J):V) <=∑ T∈h.powerset,(1:V)/((∏ p∈T,p:J):V):=by
  have m:=(Finset.sum_fiberwise_of_maps_to (s:=h.powerset) (t:=Rg (h.card+1))
   (g:=Finset.card) (fun T hT=>mr.mpr (Nat.lt_succ_of_le (cl (mPs2.mp hT))))
   (fun T=>(1:V)/((∏ p∈T,p:J):V))).symm
  have o:∀ j,∑ T∈h.powersetCard j,(1:V)/((∏ p∈T,p:J):V) =∑ T∈h.powerset with T.card=j,(1:V)/((∏ p∈T,p:J):V):=(by intro j;refine sc ?_ (fun _ _=>rfl);ext T;simp only[mPc,mf,mPs2]);simp_rw[o];rw[m]
  by_cases hle:K+1<=h.card+1
  . exact ssn (Finset.range_mono hle)
     (fun _ _ _=>snn fun _ _=>by positivity)
  . push Not at hle;have e:Rg (h.card+1)⊆Rg (K+1):=Finset.range_mono hle.le;rw[<-sSb e];intro j _ r;simp only[mr,not_lt] at r;refine sZ fun T hT=>?_;simp only[mf,mPs2] at hT;have:=cl hT.1;omega
 have h2:∑ T∈h.powerset,(1:V)/((∏ p∈T,p:J):V) =∏ p∈h,(1+(1:V)/(p:V)):=by rw[Finset.prod_one_add];refine sc rfl fun T _=>?_;rw[Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one]
 have h3:∏ p∈h,(1+(1:V)/(p:V))<=Ex (∑ p∈h,(1:V)/(p:V)):=by
  rw[Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _=>by positivity) fun p _=>?_
  linarith[Real.add_one_le_exp ((1:V)/(p:V))]
 exact h1.trans (h2 ▸ h3)
lemma wt {X y:J} {h:V} {d:J}
  (hd:2<=d) (e5:0<h) (e4:h<=1/(8*(d:V)))
  (hX:10000<=X) (hy:(X:V)^((2:V)/(d:V))<=(y:V))
  (c1:Ex (16*(d:V))<=(X:V))
  (d3:Ex (3/h)<=(X:V)) :
  let Pbig:=(Io y (4*X)).filter Pr
  let Bad:=(Io X (4*X)).filter (fun n =>
   ∃ T∈Pbig.powerset,(X:V)^(1-h)<((∏ p∈T,p:J):V)/\(∏ p∈T,p)∣n)
  (Bad.card:V)<=160*(d:V)*h*(X:V):=by
 intro Pbig Bad;have o:(0:V)<(X:V):=(by positivity)
 have h3:(1:V)<=(X:V):=by exact_mod_cast (by omega:1<=X)
 have a2:(0:V)<(d:V):=by positivity
 have h7:h<=1/16:=by
  have f8:(16:V)<=8*(d:V):=by
   have:(2:V)<=(d:V):=by exact_mod_cast hd
   linarith
  exact e4.trans (oD (by norm_num) f8)
 set e:J:=⌊4*(X:V)^h⌋₊
 have d2:Bad⊆(Ic 1 e).biUnion (fun m =>
   ((Ic 1 (4*X/m)).filter (uf y)).image (fun r=>m*r)):=by
  intro n hn;simp only[Bad,mf,mo] at hn
  rcases hn.2 with ⟨T,hT,hDT_gt,⟨m,hm_eq⟩⟩
  set D:=∏ p∈T,p
  have d4:0<D:=pPr fun p hp =>
   (mf.mp (mPs2.mp hT hp)).2.pos
  have f4:1<=m:=by
   by_contra h0
   have:m=0:=by omega
   subst this;simp at hm_eq;omega
  have d6:m<=e:=by
   have k1:(D:V)*(m:V)<=4*(X:V):=by have:D*m<=4*X:=hm_eq ▸ hn.1.2;exact_mod_cast this
   have f3:(m:V)<=4*(X:V)^h:=by
    have h1:(X:V)^(1-h)*(m:V)<=4*(X:V):=(by nlinarith);have e6:0<(X:V)^(1-h):=rp0 o _;rw[<-le_div_iff₀' e6] at h1
    have g7:4*(X:V)/(X:V)^(1-h)=4*(X:V)^h:=by
     rw[mul_div_assoc];congr 1
     conv_lhs=>arg 1;rw[<-rp1 (X:V)]
     rw[<-rSb o];congr 1;ring
    linarith
   exact lfl f3
  have d9:D<=4*X/m:=by exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw[<-hm_eq];exact hn.1.2)
  have c6:uf y D:=(by intro p hp k0 f2;obtain⟨q,hq,f1⟩:=(hp.prime.dvd_finsetProd_iff id).mp f2;have a1:=mPs2.mp hT hq;simp only[Pbig,mf,mo] at a1;have e2:p=q:=(Nat.prime_dvd_prime_iff_eq hp a1.2).mp f1;omega);refine mBu.mpr ⟨m,mi.mpr ⟨f4,d6⟩,Finset.mem_image.mpr ⟨D,mf.mpr ⟨mi.mpr ⟨d4,d9⟩,c6⟩,by rw[hm_eq,mCm]⟩⟩
 set z:J:=⌊(X:V)^(1/(8*(d:V)))⌋₊
 have c7:2<=z:=by
  have c8:16*(d:V)<=l (X:V):=by have:=lL (eP _) c1;rwa[lEx] at this
  have d8:(2:V)<=(X:V)^(1/(8*(d:V))):=by
   rw[rDf o]
   have e7:(2:V)<=l (X:V)*(1/(8*(d:V))):=by rw[mul_one_div,lDv (by positivity)];linarith
   have e9:(2:V)<=Ex 2:=(by have:=Real.add_one_le_exp (2:V);linarith);exact e9.trans (eLe.mpr e7)
  exact lfl (by simpa using d8)
 have c9:z<=y:=by
  have h1:(z:V)<=(X:V)^(1/(8*(d:V))):=flL (by positivity)
  have h2:(X:V)^(1/(8*(d:V)))<=(X:V)^((2:V)/(d:V)):=by refine rE h3 ?_;rw[div_le_div_iff₀ (by positivity) a2];nlinarith
  exact Nat.cast_le.mp (h1.trans (h2.trans hy))
 have d7:l (X:V)/(16*(d:V))<=l (z:V):=by
  have d5:(X:V)^(1/(8*(d:V)))/2<=(z:V):=by have h1:(X:V)^(1/(8*(d:V)))-1<(z:V):=sf1 _;have h2:(2:V)<=(z:V):=(by exact_mod_cast c7);linarith
  have h4:l ((X:V)^(1/(8*(d:V)))/2)<=l (z:V) :=lL (by positivity) d5;rw[lDv2 (by positivity) (by norm_num),lRp o] at h4;have c8:16*(d:V)<=l (X:V):=(by have:=lL (eP _) c1;rwa[lEx] at this);have g6:l 2<=1:=(by linarith[Real.log_two_lt_d9])
  have h1:l (X:V)/(16*(d:V))>=1:=by rw[gLe,oLd (by positivity)];exact c8
  have e2:1/(8*(d:V))*l (X:V)=2*(l (X:V)/(16*(d:V))):=(by ring);linarith
 have d1:∀ m∈Ic 1 e,(((Ic 1 (4*X/m)).filter (uf y)).card:V) <=80*(d:V)*(X:V)/((m:V)*l (X:V)):=by
  intro m hm;simp only[mi] at hm
  have h6:(0:V)<(m:V):=by exact_mod_cast (by omega:0 < m)
  have d0:(m:V)<=4*(X:V)^h:=(by exact_mod_cast hm.2:(m:V)<=(e:V)).trans (flL (by positivity))
  have f6:1<=4*X/m:=by
   refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
   have h1:(m:V)<=4*(X:V):=by
    have:(X:V)^h<=(X:V):=by
     calc
      (X:V)^h<=(X:V)^(1:V):=rE h3 (by linarith)
      _=(X:V):=rp1 _
    linarith
   exact_mod_cast (by linarith:1*(m:V)<=4*(X:V))
  have h9:(Ic 1 (4*X/m)).filter (uf y) ⊆
    (Ic 1 (4*X/m)).filter (uf z):=by
   intro r hr;simp only[mf] at hr ⊢;exact⟨hr.1,fun p hp hpz=>hr.2 p hp (hpz.trans c9)⟩
  have hs:=w5 f6 c7;have f5:((4*X/m:J):V)<=4*(X:V)/(m:V):=(by rw[lDv h6];have:(4*X/m)*m<=4*X:=Nat.div_mul_le_self (4*X) m;exact_mod_cast this);have h5:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));have e3:0<l (z:V):=lP (by exact_mod_cast (by omega:1<z))
  have g0:((4*X/m:J):V)/l (z:V) <=64*(d:V)*(X:V)/((m:V)*l (X:V)):=by
   calc
    ((4*X/m:J):V)/l (z:V)
      <= (4*(X:V)/(m:V))/(l (X:V)/(16*(d:V))) :=d0v (by positivity) f5 (by positivity) d7
    _=64*(d:V)*(X:V)/((m:V)*l (X:V)):=by field_simp[h6.ne',h5.ne',a2.ne'];ring
  have f9:(z:V)^2<=16*(d:V)*(X:V)/((m:V)*l (X:V)):=by
   have g9:(z:V)^2<=(X:V)^(1/4:V):=by
    have h1:(z:V)<=(X:V)^(1/(8*(d:V))):=flL (by positivity)
    calc
     (z:V)^2<=((X:V)^(1/(8*(d:V))))^2:=pL (by positivity) h1 2
     _=(X:V)^(2/(8*(d:V))):=by rw[<-rN,<-rM o.le];congr 1;push_cast;ring
     _<=(X:V)^(1/4:V):=by
        refine rE h3 ?_;rw[div_le_div_iff₀ (by positivity) (by norm_num)]
        have:(2:V)<=(d:V):=by exact_mod_cast hd
        linarith
   rw[lDv (mPs h6 h5)];have f0:(m:V)<=4*(X:V)^(1/16:V) :=d0.trans (mL (rE h3 h7) (by norm_num));have g2:l (X:V)<=2*(X:V)^(1/2:V):=(by have h1:=lSb1 (rp0 o (1/2:V));rw[lRp o] at h1;linarith)
   calc
    (z:V)^2*((m:V)*l (X:V))
      <= (X:V)^(1/4:V)*((4*(X:V)^(1/16:V))*(2*(X:V)^(1/2:V))):=by gcongr
    _=8*((X:V)^(1/4:V)*(X:V)^(1/16:V)*(X:V)^(1/2:V)):=by ring
    _=8*(X:V)^(13/16:V):=by rw[<-rA o,<-rA o];congr 2;norm_num
    _<=8*(X:V):=by
       gcongr
       calc
        (X:V)^(13/16:V)<=(X:V)^(1:V) :=rE h3 (by norm_num)
        _=(X:V):=rp1 _
    _<=16*(d:V)*(X:V):=by
       have:(2:V)<=(d:V):=by exact_mod_cast hd
       nlinarith
  have e1:(((Ic 1 (4*X/m)).filter (uf y)).card:V) <=(((Ic 1 (4*X/m)).filter (uf z)).card:V):=(by exact_mod_cast cl h9);have g1:64*(d:V)*(X:V)/((m:V)*l (X:V)) +16*(d:V)*(X:V)/((m:V)*l (X:V)) =80*(d:V)*(X:V)/((m:V)*l (X:V)):=(by ring);linarith
 have e0:∑ m∈Ic 1 e,(1:V)/(m:V)<=2*h*l (X:V):=by
  by_cases hM0:e=0
  . rw[hM0];simp;positivity
  have f7:1<=e:=by omega
  have c4:∀ M:J,1<=M->∑ m∈Ic 1 M,(1:V)/(m:V)<=1+l (M:V):=by
   intro M hM
   induction M,hM using Nat.le_induction with
   | base=>simp
   | succ M hM' ih =>
    have e8:Ic 1 (M+1)=insert (M+1) (Ic 1 M):=(by ext m;simp only[mi,mIn];omega);rw[e8,sIn (by simp only[mi];omega)];have c2:(0:V)<(M:V):=(by positivity);have h8:(0:V)<((M+1:J):V):=(by positivity)
    have g3:1/((M+1:J):V)<=l ((M+1:J):V)-l (M:V):=by
     have h1:=lSb1 (dPs c2 h8);rw[lDv2 c2.ne' h8.ne'] at h1
     have e2:1-(M:V)/((M+1:J):V)=1/((M+1:J):V):=by push_cast;field_simp[show ((M:V)+1)≠0 by positivity];ring
     linarith
    linarith
  have h1:=c4 e f7;have c5:(e:V)<=4*(X:V)^h:=flL (by positivity)
  have g4:l (e:V)<=l 4+h*l (X:V):=by
   calc
    l (e:V)<=l (4*(X:V)^h) :=lL (by positivity) c5
    _=l 4+l ((X:V)^h):=lMl (by norm_num) (by positivity)
    _=l 4+h*l (X:V):=by rw[lRp o]
  have g5:l 4<=2:=by
   have:l 4=2*l 2:=by rw[show (4:V)=2^(2:J) by norm_num,lPw];norm_num
   linarith[Real.log_two_lt_d9]
  have g8:3<=h*l (X:V):=by
   have h4:3/h<=l (X:V):=(by have:=lL (eP _) d3;rwa[lEx] at this);rw[dLv e5] at h4;linarith
  linarith
 calc
  (Bad.card:V)
    <= (((Ic 1 e).biUnion (fun m =>
      ((Ic 1 (4*X/m)).filter (uf y)).image
       (fun r=>m*r))).card:V):=by exact_mod_cast cl d2
  _<=∑ m∈Ic 1 e,((((Ic 1 (4*X/m)).filter (uf y)).image
       (fun r=>m*r)).card:V):=by
     exact_mod_cast cBu
  _<=∑ m∈Ic 1 e,(((Ic 1 (4*X/m)).filter (uf y)).card:V):=by refine sls fun m _=>?_;exact_mod_cast Finset.card_image_le
  _<=∑ m∈Ic 1 e,80*(d:V)*(X:V)/((m:V)*l (X:V)) :=sls d1
  _=(80*(d:V)*(X:V)/l (X:V))*∑ m∈Ic 1 e,(1:V)/(m:V):=by
     rw[ms]
     refine sc rfl fun m _=>by ring
  _<=(80*(d:V)*(X:V)/l (X:V))*(2*h*l (X:V)):=by gcongr
  _=160*(d:V)*h*(X:V):=by have c3:l (X:V)≠0:=(lP (by exact_mod_cast (by omega:1<X))).ne';field_simp[c3];ring
private lemma yh {X M:J} {R:J->V} {S o:Fs J} {H:J->Prop} [DecidablePred H]
  (h9:S⊆Io X (4*X))
  (h2:∀ p∈o,p.Prime/\R 0<(p:V)/\(p:V)<=R M)
  (h0:∀ r∈Rg M,∀ p∈o.filter (fun p:J=>R r<(p:V)/\(p:V)<=R (r+1)),∀ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,p*m∈Io (X/2) (8*X)/\1<=m) :
  let ω:J->J:=fun n=>(o.filter (·∣n)).card
  let Ir:J->Fs J:=fun r=>o.filter (fun p:J=>R r<(p:V)/\(p:V)<=R (r+1))
  let Dr:J->V->I:=fun r t =>
   ∑ p∈Ir r,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I))
  let Qr:J->V->I:=fun r t =>
   ∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if H m then (((ω m+1:J):I)⁻¹) else 0)*(m:I)⁻¹ *Ce (-Ci*(t:I)*(l (m:V):I))
  let c:J->V:=fun n =>
   ∑ r∈Rg M,∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,if p*m=n/\H m then (((ω m+1:J):V)⁻¹) else 0
  let e:J->I:=fun n=>(((if n∈S then (1:V) else 0)-c n:V):I)
  ∀ t:V,(∑ n∈S,(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))) -
   ∑ r∈Rg M,Dr r t*Qr r t =
   ∑ n∈Io (X/2) (8*X),e n*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)):=by
 intro ω Ir Dr Qr c e t
 have h3:S⊆Io (X/2) (8*X):=fun n hn=>by
  have:=mo.mp (h9 hn);exact mo.mpr ⟨by omega,by omega⟩
 have h8:∑ n∈S,(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)) =∑ n∈Io (X/2) (8*X),(((if n∈S then (1:V) else 0):V):I)*(n:I)⁻¹ *Ce (-Ci*(t:I)*(l (n:V):I)):=by
  rw[<-sSb h3]
  . refine sc rfl fun n hn=>by simp[hn]
  . intro n _ c1;simp[c1]
 have h4:∑ r∈Rg M,Dr r t*Qr r t =∑ n∈Io (X/2) (8*X),(c n:I)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)):=by
  have a2:∑ n∈Io (X/2) (8*X),(c n:I)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)) =∑ r∈Rg M,∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,∑ n∈Io (X/2) (8*X),if p*m=n/\H m then
        (((ω m+1:J):I)⁻¹)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))
       else 0:=by
   have h1:∀ n∈Io (X/2) (8*X),(c n:I)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)) =∑ r∈Rg M,∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,if p*m=n/\H m then
        (((ω m+1:J):I)⁻¹)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))
       else 0:=by
    intro n _;dsimp only[c];push_cast;rw[sm,sm];refine sc rfl fun r _=>?_;rw[sm,sm];refine sc rfl fun p _=>?_;rw[sm,sm];refine sc rfl fun m _=>?_
    split_ifs <;> simp
   rw[sc rfl h1,sC];refine sc rfl fun r _=>?_;rw[sC];refine sc rfl fun p _=>sC
  rw[a2];refine sc rfl fun r hr=>?_;dsimp only[Dr,Qr];rw[sm];refine sc rfl fun p hp=>?_;rw[ms];refine sc rfl fun m hm=>?_;have ⟨hpm_mem,hm1⟩:=h0 r hr p hp m hm;have a1:=(h2 p (mf.mp hp).1).1;have h6:(0:V)<(p:V):=(by exact_mod_cast a1.pos)
  have h7:(0:V)<(m:V):=by exact_mod_cast (by omega:0 < m)
  by_cases hHm:H m
  . rw[if_pos hHm]
    have h5:∑ n∈Io (X/2) (8*X),(if p*m=n/\H m then
       (((ω m+1:J):I)⁻¹)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))
      else 0) =
      (((ω m+1:J):I)⁻¹)*((p*m:J):I)⁻¹ *Ce (-Ci*(t:I)*(l ((p*m:J):V):I)):=by
     have:∀ n,(if p*m=n/\H m then
       (((ω m+1:J):I)⁻¹)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))
      else 0) =
      (if p*m=n then
       (((ω m+1:J):I)⁻¹)*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))
      else 0):=fun n=>by simp[hHm]
     simp_rw[this];rw[Finset.sum_ite_eq (Io (X/2) (8*X)) (p*m),if_pos hpm_mem]
    rw[h5,cMl,cMl,lMl h6.ne' h7.ne',mul_inv,Complex.ofReal_add,mul_add,Complex.exp_add];ring
  . rw[if_neg hHm,zero_mul,zero_mul,mul_zero]
    symm
    exact sZ fun n _=>if_neg (fun h=>hHm h.2)
 rw[h8,h4,<-sS];refine sc rfl fun n _=>?_;dsimp only[e];push_cast;ring
private lemma y1 {X M:J} {e:V} {R:J->V} {m:Fs J} (hX:64<=X) (f7:0<e) (f6:e<=1/4) (e6:4<=R 0) (f2:R 0<=R M) (c4:R M<=(X:V)/4) (h4:∀ p∈m,p.Prime/\R 0<(p:V)/\(p:V)<=R M) : ((((Io (X/2) (8*X)).filter (fun n:J => (X:V)/(1+e)<(n:V)/\(n:V)<=(1+e)*(X:V))).card:V) + (((Io (X/2) (8*X)).filter (fun n:J => 4*(X:V)/(1+e)<(n:V)/\(n:V)<=4*(1+e)*(X:V))).card:V) + (((Io (X/2) (8*X)).filter (fun n:J => ∃ p∈m,p^2∣n)).card:V)) <= 20*e*(X:V)+16*(X:V)/R 0+16:=by
 let c6:=(Io (X/2) (8*X)).filter (fun n:J =>
  (X:V)/(1+e)<(n:V)/\(n:V)<=(1+e)*(X:V))
 let c5:=(Io (X/2) (8*X)).filter (fun n:J =>
  4*(X:V)/(1+e)<(n:V)/\(n:V)<=4*(1+e)*(X:V))
 let h3:=(Io (X/2) (8*X)).filter (fun n:J =>
  ∃ p∈m,p^2∣n)
 have h0:∀ a b:V,0<=a->a<=b ->(((Io (X/2) (8*X)).filter (fun n:J=>a<(n:V)/\(n:V)<=b)).card:V) <=b-a+2:=by
  intro a b ha d8
  have h8:(Io (X/2) (8*X)).filter (fun n:J=>a<(n:V)/\(n:V)<=b) ⊆
    Io ⌊a⌋₊ ⌊b⌋₊:=by
   intro n hn;simp only[mf,mo] at hn ⊢;constructor
   . have a1:(⌊a⌋₊:V)<=a:=flL ha;exact_mod_cast (lt_of_le_of_lt a1 hn.2.1)
   . exact lfl hn.2.2
  have h6:((Io (X/2) (8*X)).filter (fun n:J=>a<(n:V)/\(n:V)<=b)).card <=⌊b⌋₊ - ⌊a⌋₊:=(by have:=cl h8;rwa[nIo] at this);have c3:⌊a⌋₊<=⌊b⌋₊:=fMn d8
  have h1:(((Io (X/2) (8*X)).filter (fun n:J=>a<(n:V)/\(n:V)<=b)).card:V) <=(⌊b⌋₊:V)-(⌊a⌋₊:V):=by
   have:(⌊b⌋₊ - ⌊a⌋₊:J)=(⌊b⌋₊:V)-(⌊a⌋₊:V):=by rw[cSb c3]
   rw[<-this];exact_mod_cast h6
  have f4:(⌊b⌋₊:V)<=b:=flL (ha.trans d8);have f5:a-1<(⌊a⌋₊:V):=sf1 a;linarith
 have f1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have f0:(c6.card:V)<=4*e*(X:V)+2:=by
  have h1:=h0 ((X:V)/(1+e)) ((1+e)*(X:V)) (by positivity) (by
   rw[dLv (by linarith)];have e3:(1:V)<=(1+e)*(1+e):=(by nlinarith);nlinarith)
  have d3:(1+e)*(X:V)-(X:V)/(1+e)<=4*e*(X:V):=by
   have:(1+e)*(X:V)-(X:V)/(1+e)=((2*e+e^2)/(1+e))*(X:V):=by field_simp[show (1+e:V)≠0 by linarith];ring
   rw[this]
   have d2:(2*e+e^2)/(1+e)<=4*e:=by rw[dLv (by linarith)];nlinarith
   nlinarith
  linarith
 have e9:(c5.card:V)<=16*e*(X:V)+2:=by
  have h1:=h0 (4*(X:V)/(1+e)) (4*(1+e)*(X:V)) (by positivity) (by
   rw[dLv (by linarith)];have e3:(1:V)<=(1+e)*(1+e):=(by nlinarith);nlinarith)
  have d3:4*(1+e)*(X:V)-4*(X:V)/(1+e)<=16*e*(X:V):=by
   have:4*(1+e)*(X:V)-4*(X:V)/(1+e)=4*(((2*e+e^2)/(1+e))*(X:V)):=by field_simp[show (1+e:V)≠0 by linarith];ring
   rw[this]
   have d2:(2*e+e^2)/(1+e)<=4*e:=by rw[dLv (by linarith)];nlinarith
   nlinarith
  linarith
 have e8:(h3.card:V)<=16*(X:V)/R 0:=by
  have d9:h3⊆m.biUnion (fun p=>(Ic 1 (8*X)).filter (p^2∣·)):=by
   intro n hn;simp only[h3,mf,mo] at hn
   rcases hn.2 with ⟨p,h5,hp2n⟩
   exact mBu.mpr ⟨p,h5,mf.mpr ⟨mi.mpr ⟨by omega,hn.1.2⟩,hp2n⟩⟩
  have c1:∀ p∈m,(((Ic 1 (8*X)).filter (p^2∣·)).card:V)<=8*(X:V)/((p:V)^2):=by
   intro p h5;have r:0<p^2:=pPs (h4 p h5).1.pos 2
   have e0:(Ic 1 (8*X)).filter (p^2∣·) =(Ic 1 (8*X/p^2)).image (fun q=>p^2*q):=by
    ext n;simp only[mf,mi,Finset.mem_image];constructor
    . rintro⟨⟨f8,e5⟩,⟨q,rfl⟩⟩
      have d7:1<=q:=by
       by_contra h
       have:q=0:=by omega
       subst this;omega
      exact⟨q,⟨d7,(Nat.le_div_iff_mul_le r).mpr (by rw[mCm];exact e5)⟩,rfl⟩
    . rintro⟨q,⟨d7,e4⟩,rfl⟩;have h6:p^2*q<=8*X:=(by have:=(Nat.le_div_iff_mul_le r).mp e4;linarith[mCm q (p^2)]);exact⟨⟨Nat.mul_pos r (by omega),h6⟩,dvd_mul_right _ _⟩
   have h9:((Ic 1 (8*X)).filter (p^2∣·)).card=8*X/p^2:=(by rw[e0,Finset.card_image_of_injective _ (mul_right_injective₀ r.ne'),nIc];exact aSc _ 1);rw[h9,lDv (by exact_mod_cast r)];have h6:(8*X/p^2)*p^2<=8*X:=Nat.div_mul_le_self (8*X) (p^2);exact_mod_cast h6
  set o:J:=⌊R 0⌋₊;have e2:4<=o:=lfl (by norm_num;exact e6)
  have d5:m⊆Ic (o+1) (8*X):=by
   intro p h5;have ⟨_,hlo,hhi⟩:=h4 p h5
   have f3:o<p:=by have a1:(o:V)<=R 0:=flL (by linarith);exact_mod_cast (lt_of_le_of_lt a1 hlo)
   have d1:p<=8*X:=by
    have:(p:V)<=(X:V)/4:=hhi.trans c4
    have:(p:V)<=((8*X:J):V):=by push_cast;linarith
    exact_mod_cast this
   exact mi.mpr ⟨by omega,d1⟩
  have c7:∑ p∈m,(1:V)/((p:V)^2)<=2/R 0:=by
   have d0:∀ K:J,o+1<=K ->∑ k∈Ic (o+1) K,(1:V)/((k:V)^2)<=1/(o:V):=by
    intro K hK
    have c9:∀ k∈Ic (o+1) K,(1:V)/((k:V)^2)<=1/((k-1:J):V)-1/(k:V):=by
     intro k hk;simp only[mi] at hk
     have h7:(0:V)<(k:V):=by exact_mod_cast (by omega:0<k)
     have h2:(0:V)<((k-1:J):V):=by exact_mod_cast (by omega:0<k-1)
     have d4:((k-1:J):V)=(k:V)-1:=by rw[cSb (by omega:1<=k),c1n]
     rw[d4] at h2 ⊢;have h8:1/((k:V)-1)-1/(k:V)=1/(((k:V)-1)*(k:V)):=(by field_simp[h7.ne',h2.ne'];ring);rw[h8];exact oD (mPs h2 h7) (by nlinarith)
    have c2:∀ M':J,o+1<=M' ->∑ k∈Ic (o+1) M',(1/((k-1:J):V)-1/(k:V)) =1/(o:V)-1/(M':V):=by
     intro M' e7
     induction M',e7 using Nat.le_induction with
     | base=>simp
     | succ M' hM'' ih =>
      have e1:Ic (o+1) (M'+1)=insert (M'+1) (Ic (o+1) M'):=(by ext k;simp only[mi,mIn];omega);rw[e1,sIn (by simp only[mi];omega),ih]
      have:M'+1-1=M':=by omega
      rw[this];ring
    have h1:=(sls c9).trans (le_of_eq (c2 K hK))
    have:0<=1/(K:V):=by positivity
    linarith
   have d6:o+1<=8*X:=by
    have a1:(o:V)<=R 0:=flL (by linarith)
    have:(o:V)+1<=((8*X:J):V):=by push_cast;linarith
    exact_mod_cast this
   have c8:R 0/2<=(o:V):=by have h1:R 0-1<(o:V):=sf1 (R 0);linarith
   have a2:1/(o:V)<=2/R 0:=by rw[div_le_div_iff₀ (by positivity) (by linarith)];linarith
   exact ((ssn d5 (fun _ _ _=>by positivity)).trans
    (d0 (8*X) d6)).trans a2
  calc
   (h3.card:V)
     <= ((m.biUnion (fun p=>(Ic 1 (8*X)).filter (p^2∣·))).card:V):=by exact_mod_cast cl d9
   _<=∑ p∈m,(((Ic 1 (8*X)).filter (p^2∣·)).card:V):=by exact_mod_cast cBu
   _<=∑ p∈m,8*(X:V)/((p:V)^2):=sls c1
   _=8*(X:V)*∑ p∈m,(1:V)/((p:V)^2):=by rw[ms];refine sc rfl fun p _=>by ring
   _<=8*(X:V)*(2/R 0):=by gcongr
   _=16*(X:V)/R 0:=by ring
 linarith
lemma yg {X M:J} {δ:V} {R:J->V} {S o:Fs J} {H:J->Prop} [DecidablePred H]
  (hX:64<=X) (n1:0<δ) (n0:δ<=1/4)
  (p6:4<=R 0) (h8:∀ r,R (r+1)=(1+δ)*R r)
  (k8:R M<=(X:V)/4)
  (d3:S⊆Io X (4*X))
  (h4:∀ p∈o,p.Prime/\R 0<(p:V)/\(p:V)<=R M)
  (f5:∀ n∈S,∃ p∈o,p∣n)
  (m9:∀ p∈o,∀ m:J,1<=m->((p*m∈Io X (4*X)/\H m)<->p*m∈S)) :
  let ω:J->J:=fun n=>(o.filter (·∣n)).card
  let Ir:J->Fs J:=fun r=>o.filter (fun p=>R r<(p:V)/\(p:V)<=R (r+1))
  let Dr:J->V->I:=fun r t =>
   ∑ p∈Ir r,(p:I)⁻¹*Ce (-Ci*(t:I)*(l (p:V):I))
  let Qr:J->V->I:=fun r t =>
   ∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if H m then (((ω m+1:J):I)⁻¹) else 0)*(m:I)⁻¹ *Ce (-Ci*(t:I)*(l (m:V):I))
  ∃ e:J->I,(∀ t:V,(∑ n∈S,(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))) -
    ∑ r∈Rg M,Dr r t*Qr r t =
    ∑ n∈Io (X/2) (8*X),e n*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))) /\
   (∀ n,‖e n‖<=1) /\
   (((Io (X/2) (8*X)).filter (fun n=>e n≠0)).card:V) <=20*δ*(X:V)+16*(X:V)/R 0+16:=by
 intro ω Ir Dr Qr
 have h3:∀ r,0<R r:=by
  intro r
  induction r with
  | zero=>linarith
  | succ r ih=>rw[h8];positivity
 have c9:∀ r1 r2,r1<=r2->R r1<=R r2:=by
  intro r1 r2 p8
  induction r2,p8 using Nat.le_induction with
  | base=>exact le_rfl
  | succ r2 _ ih =>
   rw[h8];nlinarith[h3 r2]
 have a1:∀ p∈o,∃! r,r∈Rg M/\p∈Ir r:=by
  intro p hp;have e2:=(h4 p hp).2
  have p4:∀ k:J,R 0<(p:V)->(p:V)<=R k->∃ r<k,R r<(p:V)/\(p:V)<=R (r+1):=by
   intro k
   induction k with
   | zero=>intro h1 h2;linarith
   | succ k ihk =>
    intro h1 h2
    by_cases hpk:(p:V)<=R k
    . obtain⟨r,hr,g7,g8⟩:=ihk h1 hpk;exact⟨r,by omega,g7,g8⟩
    . push Not at hpk;exact⟨k,Nat.lt_succ_self k,hpk,h2⟩
  obtain⟨r0,p1,g7,g8⟩:=p4 M e2.1 e2.2;refine⟨r0,⟨mr.mpr p1,mf.mpr ⟨hp,g7,g8⟩⟩,?_⟩;rintro r ⟨_,k1⟩;have r7:=(mf.mp k1).2
  by_contra e4
  rcases lt_or_gt_of_ne e4 with m8 | d2
  . have:R (r+1)<=R r0:=c9 (r+1) r0 (by omega);linarith
  . have:R (r0+1)<=R r:=c9 (r0+1) r (by omega);linarith
 let c:J->V:=fun n =>
  ∑ r∈Rg M,∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,if p*m=n/\H m then (((ω m+1:J):V)⁻¹) else 0
 let e:J->I:=fun n=>(((if n∈S then (1:V) else 0)-c n:V):I)
 have d0:∀ r∈Rg M,∀ p∈Ir r,∀ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,p*m∈Io (X/2) (8*X)/\1<=m:=by
  intro r hr p hp m hm;simp only[Ir,mf] at hp;simp only[mo] at hm;have h5:0<R r:=h3 r;have h9:0<R (r+1):=h3 (r+1)
  have d5:(X:V)/R (r+1)<(m:V):=by have h1:(⌊(X:V)/R (r+1)⌋₊:V)+1<=(m:V):=(by exact_mod_cast hm.1);have h2:=sf2 ((X:V)/R (r+1));linarith
  have g6:1<=m:=by
   have k5:(0:V)<(m:V):=lt_trans (dPs (by positivity) h9) d5
   by_contra h0
   have p2:m=0:=(by omega);subst p2;simp at k5
  have k3:(X:V)/(1+δ)<(p:V)*(m:V):=by
   have h1:R r*((X:V)/R (r+1))<(p:V)*(m:V) :=mul_lt_mul'' hp.2.1 d5 h5.le (by positivity)
   have g9:R r*((X:V)/R (r+1))=(X:V)/(1+δ):=by rw[h8];field_simp[h5.ne',show (1+δ:V)≠0 by linarith]
   linarith
  have k2:(p:V)*(m:V)<=4*(1+δ)*(X:V):=by have d7:(m:V)<=4*(X:V)/R r :=(by exact_mod_cast hm.2:(m:V)<=(⌊4*(X:V)/R r⌋₊:V)).trans (flL (by positivity));have h1:(p:V)*(m:V)<=R (r+1)*(4*(X:V)/R r) :=mLm hp.2.2 d7 (by positivity) h9.le;have g9:R (r+1)*(4*(X:V)/R r)=4*(1+δ)*(X:V):=(by rw[h8];field_simp[h5.ne']);linarith
  refine⟨mo.mpr ⟨?_,?_⟩,g6⟩
  . have r4:((X/2:J):V)<(X:V)/(1+δ):=by
     have h1:((X/2:J):V)<=(X:V)/2:=by
      have:2*(X/2)<=X:=Nat.mul_div_le X 2
      have:(2:V)*((X/2:J):V)<=(X:V):=by exact_mod_cast this
      linarith
     have h2:(X:V)/2<(X:V)/(1+δ):=by
      rw[div_lt_div_iff₀ (by norm_num) (by linarith)]
      have:(0:V)<(X:V):=by positivity
      nlinarith
     linarith
    have m8:((X/2:J):V)<((p*m:J):V):=(by rw[cMl];linarith);exact_mod_cast m8
  . have n4:((p*m:J):V)<=((8*X:J):V):=by
     rw[cMl,cMl,cOf]
     have:(0:V)<(X:V):=by positivity
     nlinarith
    exact_mod_cast n4
 have m7:∀ t:V,(∑ n∈S,(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I))) -
   ∑ r∈Rg M,Dr r t*Qr r t =
   ∑ n∈Io (X/2) (8*X),e n*(n:I)⁻¹*Ce (-Ci*(t:I)*(l (n:V):I)) :=
  yh d3 h4 d0
 have e7:∀ n:J,0<=c n/\c n<=1:=by
  intro n;constructor
  . refine snn fun _ _=>snn fun _ _=>snn fun _ _=>?_
    split_ifs <;> positivity
  . by_cases hω0:ω n=0
    . have f8:c n=0:=by
       refine sZ fun r _=>sZ fun p hp=>sZ fun m _=>?_;rw[if_neg];rintro⟨c1,_⟩;have k4:p∈o.filter (·∣n) :=mf.mpr ⟨(mf.mp hp).1,⟨m,c1.symm⟩⟩;have:0<ω n:=Finset.card_pos.mpr ⟨p,k4⟩;omega
      linarith
    have a2:0<ω n:=Nat.pos_of_ne_zero hω0
    have p0:c n<=∑ p∈o.filter (·∣n),(1:V)/(ω n:V):=by
     have m1:∀ r∈Rg M,(∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,if p*m=n/\H m then (((ω m+1:J):V)⁻¹) else 0) <=∑ p∈(Ir r).filter (·∣n),(1:V)/(ω n:V):=by
      intro r _
      conv_rhs=>rw[sF]
      refine sls fun p hp=>?_;have h7:=(mf.mp hp).1;have c6:=(h4 p h7).1
      by_cases h6:p∣n
      . rw[if_pos h6]
        rcases h6 with ⟨m0,rfl⟩
        have k9:∀ m,(if p*m=p*m0/\H m then (((ω m+1:J):V)⁻¹) else 0) <=if m=m0 then (1:V)/(ω (p*m0):V) else 0:=by
         intro m
         by_cases hmm0:m=m0
         . subst hmm0;rw[if_pos rfl]
           split_ifs with h
           . rw[oDv];refine iAn (by exact_mod_cast a2) ?_
             have n2:o.filter (·∣p*m)⊆insert p (o.filter (·∣m)):=by
              intro q hq;simp only[mf,mIn] at hq ⊢;have c5:=(h4 q hq.1).1
              rcases c5.dvd_mul.mp hq.2 with hqp | e1
              . left;exact (Nat.prime_dvd_prime_iff_eq c5 c6).mp hqp
              . right;exact⟨hq.1,e1⟩
             have m5:ω (p*m)<=ω m+1 :=(cl n2).trans (Finset.card_insert_le _ _);exact_mod_cast m5
           . positivity
         . rw[if_neg hmm0,if_neg (fun h=>hmm0 (Nat.eq_of_mul_eq_mul_left c6.pos h.1))]
        calc
         ∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if p*m=p*m0/\H m then (((ω m+1:J):V)⁻¹) else 0)
           <= ∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if m=m0 then (1:V)/(ω (p*m0):V) else 0):=sls fun m _=>k9 m
         _<=(1:V)/(ω (p*m0):V):=by
            rw[Finset.sum_ite_eq'];split_ifs
            . exact le_rfl
            . positivity
      . rw[if_neg h6];have h0:∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if p*m=n/\H m then (((ω m+1:J):V)⁻¹) else 0)=0 :=sZ fun m _=>if_neg (fun h=>h6 ⟨m,h.1.symm⟩);linarith
     have c3:(Rg M).biUnion (fun r=>(Ir r).filter (·∣n))=o.filter (·∣n):=by
      ext p;simp only[mBu,mf];constructor
      . rintro⟨r,_,c2,h6⟩;exact⟨(mf.mp c2).1,h6⟩
      . rintro⟨h7,h6⟩;obtain⟨r,⟨g2,c2⟩,_⟩:=a1 p h7;exact⟨r,g2,c2,h6⟩
     have d8:Set.PairwiseDisjoint (Rg M:Set J) (fun r=>(Ir r).filter (·∣n)):=by intro r1 g4 r2 g3 e4;dsimp only[Function.onFun];rw[dLf];intro p e3 g5;have h7:=(mf.mp (mf.mp e3).1).1;obtain⟨r0,_,c4⟩:=a1 p h7;have h1:=c4 r1 ⟨g4,(mf.mp e3).1⟩;have h2:=c4 r2 ⟨g3,(mf.mp g5).1⟩;exact e4 (h1.trans h2.symm)
     calc
      c n<=∑ r∈Rg M,∑ p∈(Ir r).filter (·∣n),(1:V)/(ω n:V) :=sls m1
      _=∑ p∈o.filter (·∣n),(1:V)/(ω n:V):=by rw[<-c3,Finset.sum_biUnion d8]
    have n8:∑ _p∈o.filter (·∣n),(1:V)/(ω n:V)=1:=by simp only[sCn,nsmul_eq_mul,oDv];exact mul_inv_cancel₀ (by exact_mod_cast a2.ne')
    linarith
 have g1:∀ n,‖e n‖<=1:=by
  intro n;dsimp only[e];rw[cR,rNa];have ⟨h0,h1⟩:=e7 n
  split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
 have d9:∀ n:J,(n:V)<=(X:V)/(1+δ)->e n=0:=by
  intro n p9
  have d6:n∉S:=by intro e8;have d2:(X:V)<(n:V):=(by exact_mod_cast (mo.mp (d3 e8)).1);have:(X:V)/(1+δ)<=(X:V):=div_le_self (by positivity) (by linarith);linarith
  have f8:c n=0:=by
   refine sZ fun r hr=>sZ fun p hp=>sZ fun m hm=>?_;rw[if_neg];rintro⟨c1,_⟩;simp only[Ir,mf] at hp;simp only[mo] at hm;have h5:0<R r:=h3 r;have h9:0<R (r+1):=h3 (r+1)
   have d5:(X:V)/R (r+1)<(m:V):=by have h1:(⌊(X:V)/R (r+1)⌋₊:V)+1<=(m:V):=(by exact_mod_cast hm.1);linarith[sf2 ((X:V)/R (r+1))]
   have k3:(X:V)/(1+δ)<(p:V)*(m:V):=by
    have h1:R r*((X:V)/R (r+1))<(p:V)*(m:V) :=mul_lt_mul'' hp.2.1 d5 h5.le (by positivity)
    have g9:R r*((X:V)/R (r+1))=(X:V)/(1+δ):=by rw[h8];field_simp[h5.ne',show (1+δ:V)≠0 by linarith]
    linarith
   have m3:(n:V)=(p:V)*(m:V):=(by exact_mod_cast c1.symm);linarith
  dsimp only[e];simp[d6,f8]
 have e0:∀ n:J,4*(1+δ)*(X:V)<(n:V)->e n=0:=by
  intro n r3
  have d6:n∉S:=by
   intro e8;have f7:(n:V)<=4*(X:V):=(by exact_mod_cast (mo.mp (d3 e8)).2)
   have:(0:V)<(X:V):=by positivity
   nlinarith
  have f8:c n=0:=by
   refine sZ fun r hr=>sZ fun p hp=>sZ fun m hm=>?_;rw[if_neg];rintro⟨c1,_⟩;simp only[Ir,mf] at hp;simp only[mo] at hm;have h5:0<R r:=h3 r;have h9:0<R (r+1):=h3 (r+1);have d7:(m:V)<=4*(X:V)/R r :=(by exact_mod_cast hm.2:(m:V)<=(⌊4*(X:V)/R r⌋₊:V)).trans (flL (by positivity))
   have k2:(p:V)*(m:V)<=4*(1+δ)*(X:V):=by have h1:(p:V)*(m:V)<=R (r+1)*(4*(X:V)/R r) :=mLm hp.2.2 d7 (by positivity) h9.le;have g9:R (r+1)*(4*(X:V)/R r)=4*(1+δ)*(X:V):=(by rw[h8];field_simp[h5.ne']);linarith
   have m3:(n:V)=(p:V)*(m:V):=(by exact_mod_cast c1.symm);linarith
  dsimp only[e];simp[d6,f8]
 let c8:=(Io (X/2) (8*X)).filter (fun n:J =>
  (X:V)/(1+δ)<(n:V)/\(n:V)<=(1+δ)*(X:V))
 let c7:=(Io (X/2) (8*X)).filter (fun n:J =>
  4*(X:V)/(1+δ)<(n:V)/\(n:V)<=4*(1+δ)*(X:V))
 let d1:=(Io (X/2) (8*X)).filter (fun n:J =>
  ∃ p∈o,p^2∣n)
 have g0:(Io (X/2) (8*X)).filter (fun n:J=>e n≠0)⊆c8∪c7∪d1:=by
  intro n hn;simp only[mf,mo] at hn
  have f2:(X:V)/(1+δ)<(n:V):=by
   by_contra f7;push Not at f7;exact hn.2 (d9 n f7)
  have n9:(n:V)<=4*(1+δ)*(X:V):=by
   by_contra d2;push Not at d2;exact hn.2 (e0 n d2)
  by_contra hnot
  simp only[mUn,c8,c7,d1,mf,mo,not_or,not_and,not_le] at hnot;have k7:(1+δ)*(X:V)<(n:V):=hnot.1.1 ⟨hn.1.1,hn.1.2⟩ f2
  have k6:(n:V)<=4*(X:V)/(1+δ):=by
   by_contra d2;push Not at d2
   have:=hnot.1.2 ⟨hn.1.1,hn.1.2⟩ d2;linarith
  have m2:∀ p∈o,¬(p^2∣n):=by have:=hnot.2 ⟨hn.1.1,hn.1.2⟩;push Not at this;exact this
  have e5:n∈Io X (4*X):=by
   refine mo.mpr ⟨?_,?_⟩
   . have n5:(X:V)<(n:V):=by nlinarith[show (0:V)<(X:V) by positivity]
     exact_mod_cast n5
   . have n7:(n:V)<=4*(X:V):=by
      have:4*(X:V)/(1+δ)<=4*(X:V):=div_le_self (by positivity) (by linarith);linarith
     exact_mod_cast n7
  have m6:c n=if n∈S then 1 else 0:=by
   by_cases hnS:n∈S
   . rw[if_pos hnS];have a2:0<ω n:=(by obtain⟨p,hp,h6⟩:=f5 n hnS;exact Finset.card_pos.mpr ⟨p,mf.mpr ⟨hp,h6⟩⟩)
     have c3:(Rg M).biUnion (fun r=>(Ir r).filter (·∣n))=o.filter (·∣n):=by
      ext p;simp only[mBu,mf];constructor
      . rintro⟨r,_,c2,h6⟩;exact⟨(mf.mp c2).1,h6⟩
      . rintro⟨h7,h6⟩;obtain⟨r,⟨g2,c2⟩,_⟩:=a1 p h7;exact⟨r,g2,c2,h6⟩
     have d8:Set.PairwiseDisjoint (Rg M:Set J) (fun r=>(Ir r).filter (·∣n)):=by
      intro r1 g4 r2 g3 e4;dsimp only[Function.onFun];rw[dLf];intro p e3 g5;have h7:=(mf.mp (mf.mp e3).1).1;obtain⟨_,_,c4⟩:=a1 p h7
      exact e4 ((c4 r1 ⟨g4,(mf.mp e3).1⟩).trans
       (c4 r2 ⟨g3,(mf.mp g5).1⟩).symm)
     have f0:∀ r∈Rg M,(∑ p∈Ir r,∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,if p*m=n/\H m then (((ω m+1:J):V)⁻¹) else 0) =∑ p∈(Ir r).filter (·∣n),(1:V)/(ω n:V):=by
      intro r _
      conv_rhs=>rw[sF]
      refine sc rfl fun p hp=>?_;have h7:=(mf.mp hp).1;have e2:=(mf.mp hp).2;have c6:=(h4 p h7).1
      by_cases h6:p∣n
      . rw[if_pos h6]
        rcases h6 with ⟨m0,rfl⟩
        have d4:1<=m0:=by
         by_contra h0
         have:m0=0:=by omega
         subst this;simp at e5
        have n6:H m0:=((m9 p h7 m0 d4).mpr hnS).2
        have f1:m0∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊:=by
         refine mo.mpr ⟨?_,?_⟩
         . have h1:(X:V)/R (r+1)<(m0:V):=by
            rw[div_lt_iff₀ (h3 (r+1))];have c1:(1+δ)*(X:V)<(p:V)*(m0:V):=(by exact_mod_cast k7);have f7:(p:V)*(m0:V)<=R (r+1)*(m0:V):=(by gcongr;exact e2.2);have r5:(0:V)<(X:V):=(by positivity);nlinarith
           have p3:(⌊(X:V)/R (r+1)⌋₊:V)<=(X:V)/R (r+1) :=flL (div_nonneg (cNn X) (h3 (r+1)).le);exact_mod_cast (lt_of_le_of_lt p3 h1)
         . have h1:(m0:V)<=4*(X:V)/R r:=by
            rw[lDv (h3 r)];have c1:(p:V)*(m0:V)<=4*(X:V)/(1+δ):=(by exact_mod_cast k6);have r8:R r*(m0:V)<(p:V)*(m0:V) :=mul_lt_mul_of_pos_right e2.1 (by exact_mod_cast d4);have r6:4*(X:V)/(1+δ)<=4*(X:V):=div_le_self (by positivity) (by linarith);linarith
           exact lfl h1
        have k0:ω m0+1=ω (p*m0):=by
         have e6:¬(p∣m0):=fun h=>m2 p h7 (by rw[sq];exact mul_dvd_mul_left p h)
         have f3:o.filter (·∣p*m0)=insert p (o.filter (·∣m0)):=by
          ext q;simp only[mf,mIn];constructor
          . rintro⟨f6,n3⟩;have c5:=(h4 q f6).1
            rcases c5.dvd_mul.mp n3 with hqp | e1
            . left;exact (Nat.prime_dvd_prime_iff_eq c5 c6).mp hqp
            . right;exact⟨f6,e1⟩
          . rintro (rfl | ⟨f6,e1⟩)
            . exact⟨h7,dvd_mul_right _ _⟩
            . exact⟨f6,dvd_mul_of_dvd_right e1 _⟩
         dsimp only[ω];rw[f3,Finset.card_insert_of_notMem (by simp[e6])]
        have e9:∀ m,(if p*m=p*m0/\H m then (((ω m+1:J):V)⁻¹) else 0) =if m=m0 then (1:V)/(ω (p*m0):V) else 0:=by
         intro m
         by_cases hmm0:m=m0
         . subst hmm0;simp[n6,k0,oDv]
         . rw[if_neg hmm0,if_neg (fun h=>hmm0 (Nat.eq_of_mul_eq_mul_left c6.pos h.1))]
        simp_rw[e9];rw[Finset.sum_ite_eq',if_pos f1]
      . rw[if_neg h6];exact sZ fun m _=>if_neg (fun h=>h6 ⟨m,h.1.symm⟩)
     calc
      c n=∑ r∈Rg M,∑ p∈(Ir r).filter (·∣n),(1:V)/(ω n:V) :=sc rfl f0
      _=∑ _p∈o.filter (·∣n),(1:V)/(ω n:V):=by rw[<-c3,Finset.sum_biUnion d8]
      _=1:=by simp only[sCn,nsmul_eq_mul,oDv];exact mul_inv_cancel₀ (by exact_mod_cast a2.ne')
   . rw[if_neg hnS];refine sZ fun r hr=>sZ fun p hp=>sZ fun m hm=>?_;rw[if_neg];rintro⟨c1,p7⟩;have ⟨_,g6⟩:=d0 r hr p hp m hm;have h7:=(mf.mp hp).1;have m4:p*m∈S:=(m9 p h7 m g6).mp ⟨c1 ▸ e5,p7⟩;exact hnS (c1 ▸ m4)
  have p5:e n=0:=(by dsimp only[e];rw[m6,sub_self,cZr]);exact hn.2 p5
 have f9:=y1 hX n1 n0 p6 (c9 0 M (Nat.zero_le M)) k8 h4;refine⟨e,m7,g1,?_⟩
 have f4:(((Io (X/2) (8*X)).filter (fun n=>e n≠0)).card:V) <=(c8.card:V)+(c7.card:V)+(d1.card:V):=by
  have h1:((Io (X/2) (8*X)).filter (fun n=>e n≠0)).card <=c8.card+c7.card+d1.card :=(cl g0).trans
    ((cUn _ _).trans (Nat.add_le_add_right (cUn _ _) _))
  exact_mod_cast h1
 exact f4.trans f9
end S3a
section S3b
open BigOperators MeasureTheory Filter
open scoped FourierTransform Classical
lemma uw (M:J) (hM:1<=M) : ∃ C_hm:V,0<C_hm/\∃ N0:J,16<=N0/\∀(N:J),N0<=N -> ∀(R:Fs V), (∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) -> (∀ s∈R,∀ t∈R,|s-t|<=(N:V)^((M:V)+1/2)) -> ∀ a:J->I, ∑ t∈R,‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+C_hm*(R.card:V)*(N:V)^(1-1/(8*(2:V)^M))) * ∑ n∈Ic N (4*N),‖a n‖^2:=by
 obtain⟨C,hC,N0,h9,h2⟩:=vb M hM;refine⟨450*C,by positivity,N0,h9,fun N hN R hsep hdiam a=>?_⟩;have c7:16<=N:=h9.trans hN
 have h:(0:V)<(N:V):=by exact_mod_cast (by omega:0<N)
 have o:∀ t:V,(N:V)^(2/5:V)<=|t|->|t|<=(N:V)^((M:V)+1/2) ->‖∑ n∈Ic 1 (5*N),(qh ((n:V)/(N:V)):I) *Ce (Ci*(t:I)*(l (n:V):I))‖ <=(450*C)*(N:V)^(1-1/(8*(2:V)^M)):=by
  intro t h3 h5
  have r:∑ n∈Ic 1 (5*N),(qh ((n:V)/(N:V)):I) *Ce (Ci*(t:I)*(l (n:V):I)) =∑ n∈Ic (N/2) (5*N),(qh ((n:V)/(N:V)):I) *Ce (Ci*(t:I)*(l (n:V):I)):=by
   have a2:Ic (N/2) (5*N)⊆Ic 1 (5*N):=fun n hn=>by
    simp only[mi] at hn ⊢;omega
   rw[<-sSb a2];intro n c4 c3;simp only[mi] at c4 c3
   have h7:(n:V)/(N:V)<=1/2:=by
    rw[div_le_div_iff₀ h (by norm_num)]
    have:n*2<=1*N:=by omega
    exact_mod_cast this
   rw[qs h7,cZr,zero_mul]
  rw[r]
  have c5:=v8 (A:=N/2) (B:=5*N) (w:=fun n=>qh ((n:V)/(N:V)))
   (z:=fun n=>Ce (Ci*(t:I)*(l (n:V):I)))
   (S:=C*(N:V)^(1-1/(8*(2:V)^M)))
   (by omega) (by positivity)
   (fun k hk1 hk2=>h2 N hN (N/2) k (by omega) hk1 (by omega) t h3 h5)
  have c8:|qh (((5*N:J):V)/(N:V))| +∑ n∈I0 (N/2) (5*N),|qh (((n+1:J):V)/(N:V))-qh ((n:V)/(N:V))|<=450:=by
   have c6:qh (((5*N:J):V)/(N:V))=0:=(by apply u6;push_cast;rw[mul_div_cancel_right₀ _ h.ne']);rw[c6,abs_zero,zero_add]
   have h6:∀ n∈I0 (N/2) (5*N),|qh (((n+1:J):V)/(N:V))-qh ((n:V)/(N:V))|<=90/(N:V):=by
    intro n _;set m:V:=(n:V)/(N:V);set e:V:=((n+1:J):V)/(N:V);have h0:m<e:=(by dsimp only[m,e];rw[div_lt_div_iff_of_pos_right h];push_cast;linarith);have h8:e-m=1/(N:V):=(by dsimp only[m,e];push_cast;ring)
    obtain⟨ξ,_,c1⟩:=exists_hasDerivAt_eq_slope qh qg h0
     (fun x _=>(ub x).continuousAt.continuousWithinAt)
     (fun x _=>ub x)
    have a1:qh e-qh m=qg ξ*(e-m):=(by have c2:e-m≠0:=sub_ne_zero.mpr h0.ne';field_simp[c2] at c1;linarith);rw[a1,h8,aMl,aPs (by positivity:(0:V)<1/(N:V))];have c9:=ym ξ
    calc
     |qg ξ| * (1/(N:V))<=90*(1/(N:V)):=by gcongr
     _=90/(N:V):=by ring
   calc
    ∑ n∈I0 (N/2) (5*N),|qh (((n+1:J):V)/(N:V))-qh ((n:V)/(N:V))|
      <= ∑ _n∈I0 (N/2) (5*N),(90/(N:V)):=sls h6
    _=((I0 (N/2) (5*N)).card:V)*(90/(N:V)):=by simp
    _<=(5*(N:V))*(90/(N:V)):=by gcongr;rw[Nat.card_Ico];have:5*N-N/2<=5*N:=Nat.sub_le _ _;exact_mod_cast this
    _=450:=by field_simp[h.ne'];ring
  calc
   ‖∑ n∈Ic (N/2) (5*N),(qh ((n:V)/(N:V)):I) *Ce (Ci*(t:I)*(l (n:V):I))‖
     <= (|qh (((5*N:J):V)/(N:V))| +∑ n∈I0 (N/2) (5*N),|qh (((n+1:J):V)/(N:V))-qh ((n:V)/(N:V))|) *(C*(N:V)^(1-1/(8*(2:V)^M))):=c5
   _<=450*(C*(N:V)^(1-1/(8*(2:V)^M))):=by gcongr
   _=(450*C)*(N:V)^(1-1/(8*(2:V)^M)):=by ring
 refine v4 yu yv (fun _ h1 h4=>wl h1 h4) (M:=M) (N:=N) (N0:=N0)
  (C_vdc:=450*C) (ε_M:=1/(8*(2:V)^M))
  (by omega) hN (by positivity)
  (fun t ht=>by simpa[show (1000000:V)=(10:V)^6 by norm_num] using vu (by omega) ht)
  o hsep hdiam a
lemma y3 {N:J} {h1 ε_M:V} {R:Fs V} {a:J->I} (h4:∀ h:J->I,∑ t∈R,‖∑ n∈Ic N (4*N),h n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+h1*(R.card:V)*(N:V)^(1 - ε_M)) * ∑ n∈Ic N (4*N),‖h n‖^2) : ∑ t∈R,‖∑ n∈Io N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+h1*(R.card:V)*(N:V)^(1 - ε_M)) * ∑ n∈Io N (4*N),‖a n‖^2:=by
 let h:J->I:=fun n=>if n=N then 0 else a n
 have h0:Io N (4*N)⊆Ic N (4*N):=fun n hn=>by
  simp only[mo,mi] at hn ⊢;omega
 have h2:∀ t:V,∑ n∈Io N (4*N),a n*ep t n =∑ n∈Ic N (4*N),h n*ep t n:=by
  intro t;rw[<-sSb h0]
  . refine sc rfl fun n hn=>?_;have e:n≠N:=(by simp only[mo] at hn;omega);simp[h,e]
  . intro n o m;simp only[mi,mo] at o m;have r:n=N:=(by omega);simp[h,r]
 have h3:∑ n∈Ic N (4*N),‖h n‖^2=∑ n∈Io N (4*N),‖a n‖^2:=by
  rw[<-sSb h0]
  . refine sc rfl fun n hn=>?_;have e:n≠N:=(by simp only[mo] at hn;omega);simp[h,e]
  . intro n o m;simp only[mi,mo] at o m;have r:n=N:=(by omega);simp[h,r]
 simp_rw[h2];rw[<-h3];exact h4 h
lemma wp {Iset:Fs J} {h m:V} (h8:4<=h) (h7:0 < m) (h6:m<=1/4) (hI:∀ p∈Iset,h<(p:V)/\(p:V)<=(1+m)*h) : (∑ p∈Iset,(1:V)/(p:V)<=2) /\ (∑ p∈Iset,(1:V)/((p:V)^2)<=1/h):=by
 have e:0<h:=(by linarith);have h3:Iset⊆Io ⌊h⌋₊ ⌊(1+m)*h⌋₊:=(by intro p o;have ⟨r,h0⟩:=hI p o;refine mo.mpr ⟨?_,lfl h0⟩;exact_mod_cast (lt_of_le_of_lt (flL e.le) r))
 have h5:(Iset.card:V)<=h:=by
  have h1:Iset.card<=⌊(1+m)*h⌋₊ - ⌊h⌋₊:=(by have:=cl h3;rwa[nIo] at this);have h4:⌊h⌋₊<=⌊(1+m)*h⌋₊:=fMn (by nlinarith);have h2:(Iset.card:V)<=(⌊(1+m)*h⌋₊:V)-(⌊h⌋₊:V):=(by have:((⌊(1+m)*h⌋₊ - ⌊h⌋₊:J):V)=(⌊(1+m)*h⌋₊:V)-(⌊h⌋₊:V) :=cSb h4;rw[<-this];exact_mod_cast h1);have h0:=flL (by positivity:0<=(1+m)*h);have r:=sf1 h;nlinarith
 constructor
 . calc
    ∑ p∈Iset,(1:V)/(p:V)
      <= ∑ _p∈Iset,(1:V)/h:=sls fun p o =>
       oD e (hI p o).1.le
    _=(Iset.card:V)/h:=by simp[dMi]
    _<=h/h:=by gcongr
    _=1:=div_self e.ne'
    _<=2:=by norm_num
 . calc
    ∑ p∈Iset,(1:V)/((p:V)^2)
      <= ∑ _p∈Iset,(1:V)/(h^2):=sls fun p o =>
       oD (sqP e) (pL e.le (hI p o).1.le 2)
    _=(Iset.card:V)/(h^2):=by simp[dMi]
    _<=h/(h^2):=by gcongr
    _=1/h:=by field_simp[e.ne']
lemma qv {h:Type*} (s:Fs h) (f:h->I) : ‖∑ i∈s,f i‖^2<=(s.card:V)*∑ i∈s,‖f i‖^2:=by
 calc
  ‖∑ i∈s,f i‖^2<=(∑ i∈s,‖f i‖)^2 :=pL (nNn _) (nSm _ _) 2
  _=(∑ i∈s,(1:V)*‖f i‖)^2:=by simp
  _<=(∑ _i∈s,(1:V)^2)*∑ i∈s,‖f i‖^2:=Finset.sum_mul_sq_le_sq_mul_sq s _ _
  _=(s.card:V)*∑ i∈s,‖f i‖^2:=by simp
lemma zb {X M1:J} {δ T1 T h6:V} {R1:J->V} {D1 Q1:J->V->I} {w1:J->I} {A:Set V} (h9:MS A) (h7:A⊆SI T1 T) (hX:64<=X) (f0:0<δ) (e9:δ<=1/4) (f2:4<=R1 0) (h4:∀ r,R1 (r+1)=(1+δ)*R1 r) (e4:R1 M1<=(X:V)/4) (e3:0<T1) (d7:T1<=T) (d6:T*R1 M1<=(X:V)) (h5:∀ r∈Rg M1,Ct (D1 r)) (a2:∀ r∈Rg M1,∀ t:V, Q1 r t=∑ m∈Io ⌊(X:V)/R1 (r+1)⌋₊ ⌊4*(X:V)/R1 r⌋₊, w1 m*((m:I)⁻¹)*ep t m) (e1:∀ m,‖w1 m‖<=1) (c3:∀ t∈A,∀ r∈Rg M1,‖D1 r t‖<=(R1 r)^(-h6)) : ∫ t in A,‖∑ r∈Rg M1,D1 r t*Q1 r t‖^2 <= (M1:V)*∑ r∈Rg M1,6400*(R1 r)^(-2*h6):=by
 have a1:0<T:=ltL e3 d7
 have h0:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h3:∀ r,0<R1 r:=by intro r;induction r with | zero=>linarith | succ r ih=>rw[h4];positivity
 have h8:∀ r1 r2,r1<=r2->R1 r1<=R1 r2:=by
  intro r1 r2 e6;induction r2,e6 using Nat.le_induction with
  | base=>exact le_rfl
  | succ r2 _ ih=>rw[h4];nlinarith[h3 r2]
 have h:∀ r∈Rg M1,Ct (Q1 r):=by
  intro r hr;have h1:Q1 r=fun t=>∑ m∈Io ⌊(X:V)/R1 (r+1)⌋₊ ⌊4*(X:V)/R1 r⌋₊,w1 m*((m:I)⁻¹)*ep t m:=funext (a2 r hr);rw[h1]
  refine kS _ fun m _=>continuous_const.mul (cCe.comp
   ((continuous_const.mul cCo).mul kC))
 have d3:A⊆SI (-T) T:=h7.trans (sIs (by linarith) le_rfl)
 have e:∀ {f:V->V},Ct f->IO0 f A:=fun hf =>
  (hf.continuousOn.integrableOn_Icc (a:=-T) (b:=T)).mono_set d3
 have e5:∫ t in A,‖∑ r∈Rg M1,D1 r t*Q1 r t‖^2 <=(M1:V)*∑ r∈Rg M1,∫ t in A,‖D1 r t*Q1 r t‖^2:=by
  have e2:∀ t:V,‖∑ r∈Rg M1,D1 r t*Q1 r t‖^2 <=(M1:V)*∑ r∈Rg M1,‖D1 r t*Q1 r t‖^2:=fun t=>by
   simpa using qv (Rg M1) (fun r=>D1 r t*Q1 r t)
  have c8:Ct (fun t=>‖∑ r∈Rg M1,D1 r t*Q1 r t‖^2) :=((kS _ fun r hr=>(h5 r hr).mul (h r hr)).norm).pow 2;have c7:Ct (fun t=>(M1:V)*∑ r∈Rg M1,‖D1 r t*Q1 r t‖^2) :=continuous_const.mul (kS _ fun r hr=>(((h5 r hr).mul (h r hr)).norm).pow 2)
  calc
   ∫ t in A,‖∑ r∈Rg M1,D1 r t*Q1 r t‖^2
     <= ∫ t in A,(M1:V)*∑ r∈Rg M1,‖D1 r t*Q1 r t‖^2 :=iS (e c8) (e c7) h9 fun t _=>e2 t
   _=(M1:V)*∫ t in A,∑ r∈Rg M1,‖D1 r t*Q1 r t‖^2 :=iM _ _
   _=(M1:V)*∑ r∈Rg M1,∫ t in A,‖D1 r t*Q1 r t‖^2:=by
      congr 1
      exact iFs _ fun r hr =>
       e ((((h5 r hr).mul (h r hr)).norm).pow 2)
 refine e5.trans (mL (sls fun r hr=>?_) (cNn M1));have f1:r<M1:=mr.mp hr;have o:0<R1 r:=h3 r;have e0:R1 (r+1)<=(X:V)/4:=(h8 (r+1) M1 (by omega)).trans e4;have d1:R1 r<=R1 M1:=h8 r M1 (by omega);set Mlo:J:=⌊(X:V)/R1 (r+1)⌋₊;set Mhi:J:=⌊4*(X:V)/R1 r⌋₊
 have c5:(X:V)/(4*R1 r)<=(Mlo:V):=by
  have c9:4<=(X:V)/R1 (r+1):=(by rw[lDv (h3 (r+1))];linarith);have h1:(X:V)/R1 (r+1)/2<=(Mlo:V):=(by have:=sf1 ((X:V)/R1 (r+1));linarith)
  have h2:(X:V)/(4*R1 r)<=(X:V)/R1 (r+1)/2:=by rw[div_div,h4];have d9:(1+δ)*R1 r*2<=4*R1 r:=(by nlinarith);exact dL h0.le (by positivity) d9
  linarith
 have d5:1<=Mlo:=by have c9:4<=(X:V)/R1 (r+1):=(by rw[lDv (h3 (r+1))];linarith);exact lfl (by norm_num;linarith)
 have c4:Mlo<=Mhi:=fMn (by
  rw[div_le_div_iff₀ (h3 (r+1)) o,h4];nlinarith[mPs h0 o])
 have c6:(Mhi:V)<=4*(X:V)/R1 r:=flL (by positivity)
 have d2:∫ t in (-T)..T,‖Q1 r t‖^2<=6400:=by
  have d8:∀ t,Q1 r t=∑ m∈Io Mlo Mhi,(w1 m*((m:I)⁻¹))*ep t m:=a2 r hr;simp_rw[d8];have hm:=qu (A:=Mlo) (B:=Mhi) (T:=T) (a:=fun m=>w1 m*((m:I)⁻¹)) d5 c4 a1
  have e7:∑ m∈Io Mlo Mhi,‖w1 m*((m:I)⁻¹)‖^2<=64*R1 r/(X:V):=by
   have c2:(0:V)<(Mlo:V):=by exact_mod_cast (by omega:0<Mlo)
   calc
    ∑ m∈Io Mlo Mhi,‖w1 m*((m:I)⁻¹)‖^2
      <= ∑ _m∈Io Mlo Mhi,(1:V)/((Mlo:V)^2):=by
       refine sls fun m hm=>?_;simp only[mo] at hm;rw[nMl,nIv,cN]
       have h1:‖w1 m‖*(m:V)⁻¹<=(Mlo:V)⁻¹ :=(mR (e1 m) (by positivity)).trans
         (by rw[one_mul];exact iAn c2 (by exact_mod_cast hm.1.le))
       have h2:=pL (by positivity) h1 2;simpa[oDv,iPw] using h2
    _=((Io Mlo Mhi).card:V)/((Mlo:V)^2):=by simp[dMi]
    _<=(Mhi:V)/((Mlo:V)^2):=by gcongr;rw[nIo];exact_mod_cast Nat.sub_le Mhi Mlo
    _<=(4*(X:V)/R1 r)/(((X:V)/(4*R1 r))^2) :=d0v (by positivity) c6 (by positivity) (pL (by positivity) c5 2)
    _=64*R1 r/(X:V):=by field_simp[h0.ne',o.ne'];ring
  have d0:T*R1 r<=(X:V):=(mL d1 a1.le).trans d6
  calc
   ∫ t in (-T)..T,‖∑ m∈Io Mlo Mhi,(w1 m*((m:I)⁻¹))*ep t m‖^2
     <= 20*(T+(Mhi:V))*∑ m∈Io Mlo Mhi,‖w1 m*((m:I)⁻¹)‖^2:=hm
   _<=20*(T+4*(X:V)/R1 r)*(64*R1 r/(X:V)):=by gcongr
   _=1280*(T*R1 r/(X:V)+4):=by field_simp[h0.ne',o.ne'];ring
   _<=1280*(1+4):=by gcongr;exact (dL1 h0).mpr d0
   _=6400:=by norm_num
 have e8:∫ t in A,‖Q1 r t‖^2<=6400:=by
  have h1:∫ t in A,‖Q1 r t‖^2<=∫ t in SO (-T) T,‖Q1 r t‖^2:=by
   have c1:A⊆SO (-T) T:=fun t ht =>
    ⟨ltL (by linarith) (h7 ht).1,(h7 ht).2⟩
   exact iMs
    (((h r hr).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (eF fun _=>sq0 _)
    (eF c1)
  rw[<-iO (by linarith:-T<=T)] at h1;exact h1.trans d2
 have d4:((R1 r)^(-h6))^2=(R1 r)^(-2*h6):=by rw[<-rN,<-rM o.le];congr 1;push_cast;ring
 calc
  ∫ t in A,‖D1 r t*Q1 r t‖^2
    <= ∫ t in A,(R1 r)^(-2*h6)*‖Q1 r t‖^2:=by
     refine iS
      (e ((((h5 r hr).mul (h r hr)).norm).pow 2))
      (e (continuous_const.mul (((h r hr).norm).pow 2))) h9 fun t ht=>?_
     rw[nMl,mPw,<-d4];exact mR (pL (nNn _) (c3 t ht r hr) 2) (sq0 _)
  _=(R1 r)^(-2*h6)*∫ t in A,‖Q1 r t‖^2:=iM _ _
  _<=(R1 r)^(-2*h6)*6400:=by gcongr
  _=6400*(R1 r)^(-2*h6):=mCm _ _
lemma w7 {X M1 M2:J} {δ T1 T o h4:V} {R1 R2:J->V} {I1:J->Fs J} {D1 D2 Q2:J->V->I} {w2:J->I} {A:Set V} (d4:MS A) (c8:A⊆SI T1 T) (hX:64<=X) (g9:0<δ) (g8:δ<=1/4) (g4:4<=R1 0) (c3:∀ r,R1 (r+1)=(1+δ)*R1 r) (g3:4<=R2 0) (c2:∀ r,R2 (r+1)=(1+δ)*R2 r) (g2:R2 M2<=(X:V)/4) (f3:∀ e∈Rg M1,∀ r2∈Rg M2,R1 e<=R2 r2) (m3:0<T1) (k1:T1<=T) (n1:T<=(X:V)) (m9:0<o) (d5:∀ e∈Rg M1,∀ p∈I1 e,p.Prime/\4<=p/\R1 e<(p:V)/\(p:V)<=R1 (e+1)) (d3:∀ e∈Rg M1,∀ t:V,D1 e t=∑ p∈I1 e,((p:I)⁻¹)*ep t p) (c4:∀ r2∈Rg M2,Ct (D2 r2)) (d1:∀ r2∈Rg M2,∀ t:V, Q2 r2 t=∑ m∈Io ⌊(X:V)/R2 (r2+1)⌋₊ ⌊4*(X:V)/R2 r2⌋₊, w2 m*((m:I)⁻¹)*ep t m) (m0:∀ m,‖w2 m‖<=1) (e9:∀ t∈A,∃ e∈Rg M1,(R1 e)^(-o)<‖D1 e t‖) (f0:∀ t∈A,∀ r2∈Rg M2,‖D2 r2 t‖<=(R2 r2)^(-h4)) : ∫ t in A,‖∑ r2∈Rg M2,D2 r2 t*Q2 r2 t‖^2 <= (M2:V)*∑ r2∈Rg M2,∑ e∈Rg M1, 400000*(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o) * (8*(⌈l (R2 r2)/l (R1 e)⌉₊:V))^⌈l (R2 r2)/l (R1 e)⌉₊:=by
 have f5:0<T:=ltL m3 k1
 have c5:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h9:∀ r,4<=R1 r:=(by intro r;induction r with | zero=>exact g4 | succ r ih=>rw[c3];nlinarith);have h8:∀ r,4<=R2 r:=(by intro r;induction r with | zero=>exact g3 | succ r ih=>rw[c2];nlinarith)
 have e3:∀ e r2,e<=r2->R2 e<=R2 r2:=by
  intro e r2 m5;induction r2,m5 using Nat.le_induction with
  | base=>exact le_rfl
  | succ r2 _ ih=>rw[c2];nlinarith[h8 r2]
 have c6:∀ e∈Rg M1,Ct (D1 e):=by
  intro e a1;rw[show D1 e=fun t=>∑ p∈I1 e,((p:I)⁻¹)*ep t p from funext (d3 e a1)]
  refine kS _ fun p _=>continuous_const.mul (cCe.comp
   ((continuous_const.mul cCo).mul kC))
 have h7:∀ r2∈Rg M2,Ct (Q2 r2):=by
  intro r2 h6;rw[show Q2 r2=fun t=>∑ m∈Io ⌊(X:V)/R2 (r2+1)⌋₊ ⌊4*(X:V)/R2 r2⌋₊,w2 m*((m:I)⁻¹)*ep t m from funext (d1 r2 h6)]
  refine kS _ fun m _=>continuous_const.mul (cCe.comp
   ((continuous_const.mul cCo).mul kC))
 have f7:A⊆SI (-T) T:=c8.trans (sIs (by linarith) le_rfl)
 have c1:∀ {f:V->V},Ct f->IO0 f A:=fun hf =>
  (hf.continuousOn.integrableOn_Icc (a:=-T) (b:=T)).mono_set f7
 have m4:∫ t in A,‖∑ r2∈Rg M2,D2 r2 t*Q2 r2 t‖^2 <=(M2:V)*∑ r2∈Rg M2,∫ t in A,‖D2 r2 t*Q2 r2 t‖^2:=by
  have m1:∀ t,‖∑ r2∈Rg M2,D2 r2 t*Q2 r2 t‖^2 <=(M2:V)*∑ r2∈Rg M2,‖D2 r2 t*Q2 r2 t‖^2:=fun t=>by
   simpa using qv (Rg M2) (fun r2=>D2 r2 t*Q2 r2 t)
  calc
   ∫ t in A,‖∑ r2∈Rg M2,D2 r2 t*Q2 r2 t‖^2
     <= ∫ t in A,(M2:V)*∑ r2∈Rg M2,‖D2 r2 t*Q2 r2 t‖^2 :=iS
       (c1 (((kS _ fun r2 h6=>(c4 r2 h6).mul (h7 r2 h6)).norm).pow 2))
       (c1 (continuous_const.mul (kS _ fun r2 h6 =>
        (((c4 r2 h6).mul (h7 r2 h6)).norm).pow 2))) d4 fun t _=>m1 t
   _=(M2:V)*∑ r2∈Rg M2,∫ t in A,‖D2 r2 t*Q2 r2 t‖^2:=by
      rw[iM];congr 1
      exact iFs _ fun r2 h6 =>
       c1 ((((c4 r2 h6).mul (h7 r2 h6)).norm).pow 2)
 refine m4.trans (mL (sls fun r2 h6=>?_) (cNn M2))
 have f4:∀ t∈A,‖D2 r2 t*Q2 r2 t‖^2 <=∑ e∈Rg M1,
    let k:=⌈l (R2 r2)/l (R1 e)⌉₊
    (R2 r2)^(-2*(h4-o))*(R1 e)^(2*o)*‖(D1 e t)^k*Q2 r2 t‖^2:=by
  intro t ht;obtain⟨e,a1,f6⟩:=e9 t ht;set k:J:=⌈l (R2 r2)/l (R1 e)⌉₊;have h0:0<R1 e:=(by linarith[h9 e]);have h3:0<R2 r2:=(by linarith[h8 r2]);have h5:0<l (R1 e):=lP (by linarith[h9 e])
  have c7:1<=k:=by
   have h1:1<=l (R2 r2)/l (R1 e) :=(oLd h5).mpr (lL h0 (f3 e a1 r2 h6))
   exact lCl _ |> fun h=>by exact_mod_cast (h1.trans h)
  have e2:(R1 e)^k<=R2 r2*R1 e:=by
   have g1:(k:V)<l (R2 r2)/l (R1 e)+1 :=cl1 (div_nonneg (lN (by linarith[h8 r2])) h5.le);have d0:(k:V)*l (R1 e)<=l (R2 r2)+l (R1 e):=(by have:=mul_lt_mul_of_pos_right g1 h5;rw[add_mul,dMc _ h5.ne',one_mul] at this;exact this.le);rw[<-lMl h3.ne' h0.ne'] at d0;rw[<-rN,rDf h0,mCm]
   calc
    Ex ((k:V)*l (R1 e))
      <= Ex (l (R2 r2*R1 e)):=eLe.mpr d0
    _=R2 r2*R1 e:=eLg (mPs h3 h0)
  have k7:(1:V)<=(R1 e)^(2*o*(k:V))*‖(D1 e t)^k‖^2:=by
   have k0:(1:V)<=(R1 e)^o*‖D1 e t‖:=(by have:=mL f6.le (rp0 h0 o).le;rw[<-rA h0,add_neg_cancel,rZ] at this;exact this);have f2:=pL (by norm_num) k0 (2*k);rw[one_pow,mPw,<-rN ((R1 e)^o),<-rM h0.le,mCm 2 k,pow_mul,<-nPw] at f2
   convert f2 using 2
   congr 1;push_cast;ring
  have k3:(R2 r2)^(-2*h4)*(R1 e)^(2*o*(k:V)) <=(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o):=by
   have h1:(R1 e)^(2*o*(k:V))<=(R2 r2)^(2*o)*(R1 e)^(2*o):=by rw[<-mRp h3.le h0.le,mCm (2*o) (k:V),rM h0.le,rN];exact rL (by positivity) e2 (by positivity)
   calc
    (R2 r2)^(-2*h4)*(R1 e)^(2*o*(k:V))
      <= (R2 r2)^(-2*h4)*((R2 r2)^(2*o)*(R1 e)^(2*o)):=by gcongr
    _=((R2 r2)^(-2*h4)*(R2 r2)^(2*o))*(R1 e)^(2*o):=by ring
    _=(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o):=by rw[<-rA h3];congr 2;ring
  have d7:‖D2 r2 t*Q2 r2 t‖^2 <=(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o)*‖(D1 e t)^k*Q2 r2 t‖^2:=by
   have m7:‖D2 r2 t‖^2<=(R2 r2)^(-2*h4):=by
    have h1:=pL (nNn _) (f0 t ht r2 h6) 2
    rw[<-rN ((R2 r2)^(-h4)),<-rM h3.le,show (-h4)*((2:J):V)=-2*h4 by push_cast;ring] at h1
    exact h1
   calc
    ‖D2 r2 t*Q2 r2 t‖^2=‖D2 r2 t‖^2*‖Q2 r2 t‖^2:=by rw[nMl,mPw]
    _<=(R2 r2)^(-2*h4)*‖Q2 r2 t‖^2:=by gcongr
    _=(R2 r2)^(-2*h4)*1*‖Q2 r2 t‖^2:=by ring
    _<=(R2 r2)^(-2*h4)*((R1 e)^(2*o*(k:V))*‖(D1 e t)^k‖^2)*‖Q2 r2 t‖^2:=by gcongr
    _=((R2 r2)^(-2*h4)*(R1 e)^(2*o*(k:V)))*‖(D1 e t)^k*Q2 r2 t‖^2:=by rw[nMl,mPw];ring
    _<=((R2 r2)^(-2*(h4-o))*(R1 e)^(2*o))*‖(D1 e t)^k*Q2 r2 t‖^2:=by gcongr
  exact d7.trans (Finset.single_le_sum (f:=fun r1' =>
   (R2 r2)^(-2*(h4-o))*(R1 r1')^(2*o) *‖(D1 r1' t)^⌈l (R2 r2)/l (R1 r1')⌉₊*Q2 r2 t‖^2)
   (fun r1' _=>mNn (mNn (rNn (by linarith[h8 r2]) _)
    (rNn (by linarith[h9 r1']) _)) (sq0 _)) a1)
 have d8:∫ t in A,‖D2 r2 t*Q2 r2 t‖^2 <=∑ e∈Rg M1,(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o) *∫ t in (-T)..T,‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2:=by
  have h1:∫ t in A,‖D2 r2 t*Q2 r2 t‖^2 <=∫ t in A,∑ e∈Rg M1,(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o) *‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2 :=iS
    (c1 ((((c4 r2 h6).mul (h7 r2 h6)).norm).pow 2))
    (c1 (kS _ fun e a1 =>
     continuous_const.mul (((((c6 e a1).pow ⌈l (R2 r2)/l (R1 e)⌉₊).mul
      (h7 r2 h6)).norm).pow 2)))
    d4 f4
  have e4:∫ t in A,∑ e∈Rg M1,(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o) *‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2 =∑ e∈Rg M1,∫ t in A,(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o) *‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2 :=iFs _ fun e a1 =>
    c1 (continuous_const.mul (((((c6 e a1).pow ⌈l (R2 r2)/l (R1 e)⌉₊).mul
     (h7 r2 h6)).norm).pow 2))
  rw[e4] at h1;refine h1.trans (sls fun e a1=>?_);rw[iM]
  refine mL ?_
   (mNn (rNn (by linarith[h8 r2]) _)
    (rNn (by linarith[h9 e]) _))
  have d9:A⊆SO (-T) T:=fun t ht =>
   ⟨ltL (by linarith) (c8 ht).1,(c8 ht).2⟩
  have h2:∫ t in A,‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2 <=∫ t in SO (-T) T,‖(D1 e t)^⌈l (R2 r2)/l (R1 e)⌉₊*Q2 r2 t‖^2 :=iMs
    ((((((c6 e a1).pow _).mul (h7 r2 h6)).norm).pow 2).continuousOn.integrableOn_Icc.mono_set
     Set.Ioc_subset_Icc_self)
    (eF fun _=>sq0 _)
    (eF d9)
  rwa[<-iO (by linarith:-T<=T)] at h2
 refine d8.trans (sls fun e a1=>?_);set k:J:=⌈l (R2 r2)/l (R1 e)⌉₊;have h0:0<R1 e:=(by linarith[h9 e]);have h3:0<R2 r2:=(by linarith[h8 r2]);have a2:0<R2 (r2+1):=(by linarith[h8 (r2+1)]);have h5:0<l (R1 e):=lP (by linarith[h9 e]);have c7:1<=k:=(by have h1:1<=l (R2 r2)/l (R1 e) :=(oLd h5).mpr (lL h0 (f3 e a1 r2 h6));exact_mod_cast (h1.trans (lCl _)))
 have c9:R2 r2<=(R1 e)^k:=by
  have h1:l (R2 r2)<=(k:V)*l (R1 e):=(by have:=(dLv h5).mp (lCl (l (R2 r2)/l (R1 e)));exact this);rw[<-rN,rDf h0,mCm]
  calc
   R2 r2=Ex (l (R2 r2)):=(eLg h3).symm
   _<=Ex ((k:V)*l (R1 e)):=eLe.mpr h1
 have n0:r2<M2:=mr.mp h6;have k5:R2 (r2+1)<=(X:V)/4:=(e3 (r2+1) M2 (by omega)).trans g2;set Mlo:J:=⌊(X:V)/R2 (r2+1)⌋₊;set Mhi:J:=⌊4*(X:V)/R2 r2⌋₊;have g7:0<R1 (e+1):=(by linarith[h9 (e+1)]);have g5:1<=Mlo:=lfl (by norm_num;rw[lDv a2];linarith)
 have e6:Mlo<=Mhi:=fMn (by
  rw[div_le_div_iff₀ a2 h3,c2];nlinarith[mPs c5 h3])
 have e7:(X:V)/(4*R2 r2)<=(Mlo:V):=by
  have m6:4<=(X:V)/R2 (r2+1):=(by rw[lDv a2];linarith);have h1:(X:V)/R2 (r2+1)/2<=(Mlo:V):=(by linarith[sf1 ((X:V)/R2 (r2+1))])
  have h2:(X:V)/(4*R2 r2)<=(X:V)/R2 (r2+1)/2:=by rw[div_div,c2];exact dL c5.le (by positivity) (by nlinarith)
  linarith
 have d2:(Mhi:V)<=4*(X:V)/R2 r2:=flL (by positivity);set Llo:J:=⌊(R1 e)^k*((X:V)/R2 (r2+1))⌋₊;set Lhi:J:=⌊(R1 (e+1))^k*(4*(X:V)/R2 r2)⌋₊
 have g6:1<=Llo:=by refine lfl ?_;have h1:(4:V)<=(R1 e)^k:=(h8 r2).trans c9;have h2:(4:V)<=(X:V)/R2 (r2+1):=(by rw[lDv a2];linarith);norm_num;nlinarith
 have e8:Llo<=Lhi:=by refine fMn ?_;have h1:(R1 e)^k<=(R1 (e+1))^k :=pL h0.le (by rw[c3];nlinarith) k;have h2:(X:V)/R2 (r2+1)<=4*(X:V)/R2 r2:=(by rw[div_le_div_iff₀ a2 h3,c2];nlinarith[mPs c5 h3]);exact mLm h1 h2 (by positivity) (by positivity)
 have f8:∀(g:Fin k->J),(∀ i,g i∈I1 e)->∀ m∈Io Mlo Mhi,(∏ i:Fin k,g i)*m∈Io Llo Lhi:=by
  intro g hg m hm;simp only[mo] at hm ⊢
  have e1:(R1 e)^k<((∏ i:Fin k,g i:J):V):=by
   rw[Nat.cast_prod];have h1:(R1 e)^k=∏ _i:Fin k,R1 e:=(by simp);rw[h1]
   exact Finset.prod_lt_prod_of_nonempty (fun _ _=>h0) (fun i _=>(d5 e a1 (g i) (hg i)).2.2.1)
    ⟨⟨0,c7⟩,Finset.mem_univ _⟩
  have e0:((∏ i:Fin k,g i:J):V)<=(R1 (e+1))^k:=by
   rw[Nat.cast_prod]
   calc
    ∏ i:Fin k,(g i:V)<=∏ _i:Fin k,R1 (e+1) :=Finset.prod_le_prod (fun i _=>cNn _) (fun i _=>(d5 e a1 (g i) (hg i)).2.2.2)
    _=(R1 (e+1))^k:=by simp
  have g0:(X:V)/R2 (r2+1)<(m:V):=by have h1:(Mlo:V)+1<=(m:V):=(by exact_mod_cast hm.1);linarith[sf2 ((X:V)/R2 (r2+1))]
  have f9:(m:V)<=4*(X:V)/R2 r2 :=(by exact_mod_cast hm.2:(m:V)<=(Mhi:V)).trans d2;refine⟨?_,lfl ?_⟩
  . have e5:(R1 e)^k*((X:V)/R2 (r2+1))<((∏ i:Fin k,g i)*m:J):=by
     rw[cMl];exact mul_lt_mul'' e1 g0 (by positivity) (by positivity)
    exact_mod_cast (lt_of_le_of_lt (flL (by positivity)) e5)
  . rw[cMl];exact mLm e0 f9 (by positivity) (by positivity)
 have ⟨hI1_sum,hI1_sq⟩:=wp (Iset:=I1 e) (h9 e) g9 g8
  (fun p hp=>by have h:=(d5 e a1 p hp).2.2;rwa[c3] at h)
 have f1:=w0 (I1:=I1 e) (k:=k) (Mlo:=Mlo) (Mhi:=Mhi) (Llo:=Llo) (Lhi:=Lhi) (w:=w2)
  (fun p hp=>⟨(d5 e a1 p hp).1,(d5 e a1 p hp).2.1⟩) hI1_sum c7 g5 e6 m0 f8
 dsimp only at f1
 have k4:∫ t in (-T)..T,‖(D1 e t)^k*Q2 r2 t‖^2<=400000*(8*(k:V))^k:=by
  have m2:∀ t,(D1 e t)^k*Q2 r2 t=∑ n∈Io Llo Lhi,(((n:I)⁻¹)*∑ g∈Fintype.piFinset (fun _:Fin k=>I1 e),∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then w2 m else 0)*ep t n:=(by intro t;rw[d3 e a1,d1 r2 h6];exact f1.1 t);simp_rw[m2]
  have hm:=qu (A:=Llo) (B:=Lhi) (T:=T)
   (a:=fun n=>((n:I)⁻¹)*∑ g∈Fintype.piFinset (fun _:Fin k=>I1 e),∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then w2 m else 0) g6 e8 f5
  have k6:(Mhi:V)/((Mlo:V)^2)<=64*R2 r2/(X:V):=by
   calc
    (Mhi:V)/((Mlo:V)^2)
      <= (4*(X:V)/R2 r2)/(((X:V)/(4*R2 r2))^2) :=d0v (by positivity) d2 (by positivity) (pL (by positivity) e7 2)
    _=64*R2 r2/(X:V):=by field_simp[c5.ne',h3.ne'];ring
  have d6:∑ n∈Io Llo Lhi,‖(((n:I)⁻¹)*∑ g∈Fintype.piFinset (fun _:Fin k=>I1 e),∑ m∈Io Mlo Mhi,if (∏ i:Fin k,g i)*m=n then w2 m else 0)‖^2 <=3584*(4*(k:V))^k*(R2 r2/((R1 e)^k*(X:V))):=by
   calc
    _<=56*(4*(k:V))^k*(∑ p∈I1 e,(1:V)/((p:V)^2))^k*((Mhi:V)/((Mlo:V)^2)):=f1.2
    _<=56*(4*(k:V))^k*((1/R1 e)^k)*(64*R2 r2/(X:V)):=by gcongr
    _=3584*(4*(k:V))^k*(R2 r2/((R1 e)^k*(X:V))):=by rw[one_div_pow];ring
  have k9:(Lhi:V)<=(1+δ)^k*(R1 e)^k*(4*(X:V)/R2 r2):=by
   calc
    (Lhi:V)<=(R1 (e+1))^k*(4*(X:V)/R2 r2):=flL (by positivity)
    _=(1+δ)^k*(R1 e)^k*(4*(X:V)/R2 r2):=by rw[c3,mPw]
  have n2:(1+δ)^k<=(2:V)^k:=pL (by linarith) (by linarith) k;have m8:(4*(k:V))^k<=(8*(k:V))^k:=pL (by positivity) (by linarith) k;have k2:(4*(k:V))^k*(2:V)^k=(8*(k:V))^k:=(by rw[<-mPw];congr 1;ring);have k8:R2 r2/(R1 e)^k<=1:=(dL1 (by positivity)).mpr c9
  calc
   ∫ t in (-T)..T,‖∑ n∈Io Llo Lhi,_‖^2
     <= 20*(T+(Lhi:V))*(3584*(4*(k:V))^k*(R2 r2/((R1 e)^k*(X:V)))) :=hm.trans (mL d6 (by positivity))
   _<=20*((X:V)+(1+δ)^k*(R1 e)^k*(4*(X:V)/R2 r2)) *(3584*(4*(k:V))^k*(R2 r2/((R1 e)^k*(X:V)))):=by gcongr
   _=71680*(4*(k:V))^k*(R2 r2/(R1 e)^k) +286720*((4*(k:V))^k*(1+δ)^k):=by field_simp[c5.ne',h3.ne',(pPs h0 k).ne'];ring
   _<=71680*(8*(k:V))^k*1+286720*((4*(k:V))^k*(2:V)^k):=by gcongr
   _=358400*(8*(k:V))^k:=by rw[k2];ring
   _<=400000*(8*(k:V))^k:=by
      have:(0:V)<=(8*(k:V))^k:=by positivity
      linarith
 calc
  (R2 r2)^(-2*(h4-o))*(R1 e)^(2*o)*∫ t in (-T)..T,‖(D1 e t)^k*Q2 r2 t‖^2
    <= (R2 r2)^(-2*(h4-o))*(R1 e)^(2*o)*(400000*(8*(k:V))^k):=by gcongr
  _=400000*(R2 r2)^(-2*(h4-o))*(R1 e)^(2*o)*(8*(k:V))^k:=by ring
lemma yq {X:J} {T1 T:V} {h4:Set V} {f:V->V} (hX:1<=X) (f5:0<=T1) (g0:T1<=T) (d9:MS h4) (h6:h4⊆SI T1 T) (h8:Ct f) (h9:∀ t,0<=f t) (e5:∀ t∈SI T1 T,f t<=9) : ∃ R0 R1 R2:Fs V, (∀ t∈R0,t∈h4)/\(∀ s∈R0,∀ t∈R0,s≠t->1<=|s-t|) /\ (∀ t∈R1,t∈h4)/\(∀ s∈R1,∀ t∈R1,s≠t->1<=|s-t|) /\ (∀ t∈R2,t∈h4)/\(∀ s∈R2,∀ t∈R2,s≠t->1<=|s-t|) /\ ∫ t in h4,f t <= (T+3)/((X:V)^2)+(∑ t∈R0,f t)+(∑ t∈R1,f t)+(∑ t∈R2,f t):=by
 have g6:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 set Mlo:J:=⌊T1⌋₊;set Mhi:J:=⌈T⌉₊;set f6:=Ic Mlo Mhi;let e:J->Set V:=fun m=>h4∩SI (m:V) ((m:V)+1);have h0:∀ m,MS (e m):=fun m=>d9.inter measurableSet_Icc
 have c4:∀ m:J,(e m).Nonempty ->∃ t∈e m,∀ x∈e m,f x<=f t+1/((X:V)^2):=by
  intro m h5;have f9:BddAbove (f '' e m):=⟨9,by rintro _ ⟨x,hx,rfl⟩;exact e5 x (h6 hx.1)⟩;have d7:(f '' e m).Nonempty:=h5.image f
  have f4:sSup (f '' e m)-1/((X:V)^2)<sSup (f '' e m):=by
   have:(0:V)<1/((X:V)^2):=by positivity
   linarith
  obtain⟨y,⟨t,ht,rfl⟩,hy⟩:=exists_lt_of_lt_csSup d7 f4;refine⟨t,ht,fun x hx=>?_⟩;have g7:f x<=sSup (f '' e m):=le_csSup f9 ⟨x,hx,rfl⟩;linarith
 let o:=f6.filter (fun m=>(e m).Nonempty);let tf:J->V:=fun m=>if h:(e m).Nonempty then (c4 m h).choose else (m:V)
 have h7:∀ m∈o,tf m∈e m:=fun m hm=>by
  have h5:(e m).Nonempty:=(mf.mp hm).2;dsimp only[tf];rw[dif_pos h5];exact (c4 m h5).choose_spec.1
 have d5:∀ m∈o,∀ x∈e m,f x<=f (tf m)+1/((X:V)^2):=fun m hm=>by
  have h5:(e m).Nonempty:=(mf.mp hm).2;dsimp only[tf];rw[dif_pos h5];exact (c4 m h5).choose_spec.2
 have f8:h4⊆⋃ m∈o,e m:=by
  intro t ht;have e0:=h6 ht;set m:J:=⌊t⌋₊;have e3:m∈f6:=(by refine mi.mpr ⟨fMn e0.1,?_⟩;exact (fMn e0.2).trans (Nat.floor_le_ceil T));have a1:t∈e m :=⟨ht,flL (f5.trans e0.1),(sf2 t).le⟩;exact Set.mem_biUnion (mf.mpr ⟨e3,⟨t,a1⟩⟩) a1
 have e4:∫ t in h4,f t<=∑ m∈o,(f (tf m)+1/((X:V)^2)):=by
  have c2:IO0 f (⋃ m∈o,e m):=by have d0:(⋃ m∈o,e m)⊆SI T1 T :=Set.iUnion₂_subset fun m _ t ht=>h6 ht.1;exact h8.continuousOn.integrableOn_Icc.mono_set d0
  have h1:∫ t in h4,f t<=∫ t in (⋃ m∈o,e m),f t :=iMs c2
    (eF h9) (eF f8)
  have h2:∫ t in (⋃ m∈o,e m),f t<=∑ m∈o,∫ t in e m,f t:=by
   have c3:MS (⋃ m∈o,e m) :=Finset.measurableSet_biUnion o fun m _=>h0 m
   have a2:∀ m∈o,Ig (Set.indicator (e m) f):=fun m _ =>
    (h8.continuousOn.integrableOn_Icc.mono_set (fun t ht=>h6 ht.1)).integrable_indicator (h0 m)
   rw[<-MeasureTheory.integral_indicator c3]
   have d6:∀ t:V,Set.indicator (⋃ m∈o,e m) f t <=∑ m∈o,Set.indicator (e m) f t:=by
    intro t
    by_cases ht:t∈⋃ m∈o,e m
    . rw[Set.indicator_of_mem ht]
      rcases Set.mem_iUnion₂.mp ht with ⟨m0,hm0,htm0⟩
      calc
       f t=Set.indicator (e m0) f t:=(Set.indicator_of_mem htm0 f).symm
       _<=∑ m∈o,Set.indicator (e m) f t :=Finset.single_le_sum (fun m _=>Set.indicator_nonneg (fun x _=>h9 x) t) hm0
    . rw[Set.indicator_of_notMem ht];exact snn fun m _=>Set.indicator_nonneg (fun x _=>h9 x) t
   calc
    ∫ t,Set.indicator (⋃ m∈o,e m) f t
      <= ∫ t,∑ m∈o,Set.indicator (e m) f t :=MeasureTheory.integral_mono (c2.integrable_indicator c3)
        (MeasureTheory.integrable_finsetSum o a2) d6
    _=∑ m∈o,∫ t,Set.indicator (e m) f t:=iFs o a2
    _=∑ m∈o,∫ t in e m,f t:=sc rfl fun m _ =>
       MeasureTheory.integral_indicator (h0 m)
  have h3:∀ m∈o,∫ t in e m,f t<=f (tf m)+1/((X:V)^2):=by
   intro m hm;have c8:e m⊆SI (m:V) ((m:V)+1):=Set.inter_subset_right
   have d4:(volume (e m)).toReal<=1:=by have f3:volume (e m)<=volume (SI (m:V) ((m:V)+1)):=measure_mono c8;have g1:volume (SI (m:V) ((m:V)+1))=ENNReal.ofReal 1:=(by rw[Real.volume_Icc];norm_num);rw[g1] at f3;have:=ENNReal.toReal_mono ENNReal.ofReal_ne_top f3;simpa using this
   calc
    ∫ t in e m,f t
      <= ∫ _t in e m,(f (tf m)+1/((X:V)^2)) :=iS
        (h8.continuousOn.integrableOn_Icc.mono_set (fun t ht=>h6 ht.1))
        (integrableOn_const (hs:=(lt_of_le_of_lt (measure_mono c8) (by
         rw[Real.volume_Icc];exact ENNReal.ofReal_lt_top)).ne))
        (h0 m) (d5 m hm)
    _=(volume (e m)).toReal*(f (tf m)+1/((X:V)^2)):=by rw[MeasureTheory.setIntegral_const,smul_eq_mul];rfl
    _<=1*(f (tf m)+1/((X:V)^2)) :=mR d4 (by linarith[h9 (tf m),show (0:V)<=1/((X:V)^2) by positivity])
    _=f (tf m)+1/((X:V)^2):=one_mul _
  exact h1.trans (h2.trans (sls h3))
 let M0:=o.filter (fun m=>m % 3=0);let M1:=o.filter (fun m=>m % 3=1);let M2:=o.filter (fun m=>m % 3=2)
 have c1:∀(r:J) (m1 m2:J),m1∈o.filter (fun m=>m % 3=r) ->m2∈o.filter (fun m=>m % 3=r)->m1≠m2->1<=|tf m1-tf m2|:=by
  intro r m1 m2 c7 c6 h5;have h1:=(mf.mp c7);have h2:=(mf.mp c6);have d3:=(h7 m1 h1.1).2;have d2:=(h7 m2 h2.1).2
  have e1:(3:V)<=|(m1:V)-(m2:V)|:=by
   rcases lt_or_gt_of_ne h5 with f4 | hgt
   . have:m1+3<=m2:=by omega
     have:(m1:V)+3<=(m2:V):=by exact_mod_cast this
     rw[abs_sub_comm,aN (by linarith)];linarith
   . have:m2+3<=m1:=by omega
     have:(m2:V)+3<=(m1:V):=by exact_mod_cast this
     rw[aN (by linarith)];linarith
  rcases le_total (m1:V) (m2:V) with hle | hle
  . rw[abs_sub_comm,aN (by linarith)] at e1;rw[abs_sub_comm,aN (by linarith[d3.2,d2.1])];linarith[d3.2,d2.1]
  . rw[aN (by linarith)] at e1;rw[aN (by linarith[d3.1,d2.2])];linarith[d3.1,d2.2]
 have c9:∀(r:J),let Mr:=o.filter (fun m=>m % 3=r)
   (∀ t∈Mr.image tf,t∈h4) /\
   (∀ s∈Mr.image tf,∀ t∈Mr.image tf,s≠t->1<=|s-t|) /\
   ∑ m∈Mr,f (tf m)=∑ t∈Mr.image tf,f t:=by
  intro r Mr
  have f7:Set.InjOn tf (Mr:Set J):=by
   intro m1 c7 m2 c6 g2
   by_contra h5
   have h1:=c1 r m1 m2 c7 c6 h5;rw[g2,sub_self,abs_zero] at h1;linarith
  refine⟨?_,?_,(Finset.sum_image f7).symm⟩
  . intro t ht;rcases Finset.mem_image.mp ht with ⟨m,hm,rfl⟩;exact (h7 m (mf.mp hm).1).1
  . intro s hs t ht h5
    rcases Finset.mem_image.mp hs with ⟨m1,c7,rfl⟩
    rcases Finset.mem_image.mp ht with ⟨m2,c6,rfl⟩
    exact c1 r m1 m2 c7 c6 (fun h=>h5 (h ▸ rfl))
 obtain⟨g5,f1,f0⟩:=c9 0;obtain⟨g4,e9,e8⟩:=c9 1;obtain⟨g3,e7,e6⟩:=c9 2;refine⟨M0.image tf,M1.image tf,M2.image tf,g5,f1,g4,e9,g3,e7,?_⟩
 have c5:∑ m∈o,f (tf m) =(∑ m∈M0,f (tf m))+(∑ m∈M1,f (tf m))+(∑ m∈M2,f (tf m)):=by
  have d8:Disjoint M0 M1:=dLf.mpr fun m h1 h2=>by
   have:=(mf.mp h1).2;have:=(mf.mp h2).2;omega
  have d1:Disjoint (M0∪M1) M2:=dLf.mpr fun m h1 h2=>by
   have g9:=(mf.mp h2).2
   rcases mUn.mp h1 with ha | hb
   . have:=(mf.mp ha).2;omega
   . have:=(mf.mp hb).2;omega
  have e2:o=(M0∪M1)∪M2:=by
   ext m;simp only[M0,M1,M2,mUn,mf];constructor
   . intro hm;have:m % 3=0\/m % 3=1\/m % 3=2:=by omega
     rcases this with h | h | h
     . left;left;exact⟨hm,h⟩
     . left;right;exact⟨hm,h⟩
     . right;exact⟨hm,h⟩
   . rintro ((⟨hm,_⟩ | ⟨hm,_⟩) | ⟨hm,_⟩) <;> exact hm
  rw[e2,sUn d1,sUn d8]
 have f2:(o.card:V)<=T+3:=by have h1:o.card<=Mhi+1 :=(cl (fs _ _)).trans (by rw[nIc];omega);have h2:(Mhi:V)<T+1:=cl1 (f5.trans g0);have h3:(o.card:V)<=(Mhi:V)+1:=(by exact_mod_cast h1);linarith
 rw[sA,c5,f0,e8,e6] at e4;have g8:∑ _m∈o,(1:V)/((X:V)^2)<=(T+3)/((X:V)^2):=(by simp only[sCn,nsmul_eq_mul,<-mul_div_assoc,mul_one];gcongr);linarith
private lemma yc {X e h5:J} {δ h:V} {Iset:Fs J}
  (hX:10000<=X) (c5:0<δ) (d8:δ<=1/4) (e0:1<=e)
  (d1:δ*(4*(e:V))<=1/4)
  (a2:(X:V)^(1/(4*(e:V)))<=h)
  (d4:h<=(X:V)^(1/4:V))
  (hI:∀ p∈Iset,p.Prime/\h<(p:V)/\(p:V)<=(1+δ)*h)
  (h8:(h5:V)+4<=(X:V)^(1/12:V)/2) :
  let k:J:=⌊((1/3:V)*l (X:V))/l h⌋₊
  let N3:J:=⌊h^k⌋₊
  1<=k/\k<=4*e/\h5<=N3/\4<=(N3:V) /\
  (X:V)^(1/12:V)/2<=(N3:V) /\
  (N3:V)<=h^k/\h^k<=2*(N3:V)/\h^k<=(X:V)^(1/3:V) /\
  (∀(g:Fin k->J),(∀ i,g i∈Iset)->(∏ i:Fin k,g i)∈Ic N3 (4*N3)) /\
  ∑ p∈Iset,(1:V)/((p:V)^2)<=2/h:=by
 intro k N3
 have r:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have o:0<h:=ltL (rp0 r _) a2
 have c3:1<h:=by have h1:(1:V)<(X:V)^(1/(4*(e:V))) :=Real.one_lt_rpow (by exact_mod_cast (by omega:1<X)) (by positivity);linarith only[h1,a2]
 have m:0<l h:=lP c3;have c6:l (X:V)/(4*(e:V))<=l h:=(by have:=lL (rp0 r _) a2;rwa[lRp r,one_div_mul_eq_div] at this);have h9:l h<=(1/4:V)*l (X:V):=(by have:=lL o d4;rwa[lRp r] at this)
 have c2:1<=k:=lfl (by
  rw[lDv m];have:((1:J):V)=1:=c1n;linarith only[h9,m,this])
 have c7:k<=4*e:=by
  have h1:((1/3:V)*l (X:V))/l h<=4*(e:V):=by
   rw[dLv m];have h2:l (X:V)<=(4*(e:V))*l h :=(dLv (by positivity:(0:V)<4*(e:V))).mp c6 |>.trans_eq (mCm _ _)
   linarith only[h2,m,show (0:V)<=l (X:V) by exact lN (by linarith only[r,show (1:V)<=(X:V) by exact_mod_cast (by omega:1<=X)])]
  exact_mod_cast ((flL (by positivity)).trans h1)
 have c8:h^k<=(X:V)^(1/3:V):=by have c1:(k:V)*l h<=(1/3:V)*l (X:V) :=(lDv m).mp (flL (by positivity));rw[<-rN,rDf o,rDf r,mCm (l h),mCm (l (X:V))];exact eLe.mpr c1
 have c9:(X:V)^(1/12:V)<=h^k:=by
  have c1:(1/3:V)*l (X:V)-l h<=(k:V)*l h:=(by have h1:=sf1 (((1/3:V)*l (X:V))/l h);have h2:=mul_lt_mul_of_pos_right h1 m;rw[sub_mul,dMc _ m.ne',one_mul] at h2;exact h2.le);rw[<-rN,rDf o,rDf r,mCm (l h),mCm (l (X:V))];exact eLe.mpr (by linarith only[c1,h9])
 have h0:(X:V)^(1/12:V)/2<=(N3:V):=by
  have h1:h^k-1<(N3:V):=sf1 _
  have h2:(4:V)<=(X:V)^(1/12:V)/2:=by linarith only[h8,show (0:V)<=(h5:V) by positivity]
  linarith only[h1,h2,c9]
 have c4:h5<=N3:=by exact_mod_cast (by linarith only[h8,h0]:(h5:V)<=(N3:V))
 have a1:(4:V)<=(N3:V):=by linarith only[h8,h0,show (0:V)<=(h5:V) by positivity]
 have h7:(N3:V)<=h^k:=flL (by positivity);have h6:h^k<=2*(N3:V):=(by have h1:h^k-1<(N3:V):=sf1 _;linarith only[h1,a1])
 have d6:(1+δ)^k<=2:=by
  have h1:(1+δ)^k<=Ex ((k:V)*δ):=by
   calc
    (1+δ)^k<=(Ex δ)^k:=pL (by linarith) (by linarith[Real.add_one_le_exp δ]) k
    _=Ex ((k:V)*δ):=(Real.exp_nat_mul δ k).symm
  have h2:(k:V)*δ<=1/4:=by have c1:(k:V)<=4*(e:V):=(by exact_mod_cast c7);nlinarith only[c1,c5,d1]
  have h3:Ex (1/4:V)<=2:=by have e1:Ex (1/4:V)<=Ex (1/2:V):=eLe.mpr (by norm_num);have h4:Ex (1/2:V)^2=Ex 1:=(by rw[<-Real.exp_nat_mul];norm_num);nlinarith only[e1,h4,Real.exp_one_lt_d9,eP (1/2:V)]
  exact h1.trans ((eLe.mpr h2).trans h3)
 have d2:∀(g:Fin k->J),(∀ i,g i∈Iset)->(∏ i:Fin k,g i)∈Ic N3 (4*N3):=by
  intro g hg;refine mi.mpr ⟨?_,?_⟩
  . have e4:h^k<((∏ i:Fin k,g i:J):V):=by
     rw[Nat.cast_prod,show h^k=∏ _i:Fin k,h by simp]
     exact Finset.prod_lt_prod_of_nonempty (fun _ _=>o)
      (fun i _=>(hI (g i) (hg i)).2.1) ⟨⟨0,c2⟩,Finset.mem_univ _⟩
    exact_mod_cast (h7.trans e4.le)
  . have d0:((∏ i:Fin k,g i:J):V)<=(4*N3:J):=by
     rw[Nat.cast_prod,cMl,cOf]
     calc
      ∏ i:Fin k,(g i:V)<=∏ _i:Fin k,((1+δ)*h) :=Finset.prod_le_prod (fun i _=>cNn _) (fun i _=>(hI (g i) (hg i)).2.2)
      _=(1+δ)^k*h^k:=by rw[Finset.prod_const,Finset.card_univ,Fintype.card_fin,mPw]
      _<=2*(2*(N3:V)):=mLm d6 h6 (by positivity) (by norm_num)
      _=4*(N3:V):=by ring
    exact_mod_cast d0
 have d5:∑ p∈Iset,(1:V)/((p:V)^2)<=2/h:=by
  have d9:Iset⊆Io ⌊h⌋₊ ⌊(1+δ)*h⌋₊:=fun p hp=>by
   have d7:=hI p hp;refine mo.mpr ⟨?_,lfl d7.2.2⟩;exact_mod_cast (lt_of_le_of_lt (flL o.le) d7.2.1)
  have d3:(Iset.card:V)<=2*h:=by
   have h1:Iset.card<=⌊(1+δ)*h⌋₊ - ⌊h⌋₊:=by have:=cl d9;rwa[nIo] at this
   have d0:=fMn (show h<=(1+δ)*h by nlinarith only[c5,o])
   have h2:(Iset.card:V)<=(⌊(1+δ)*h⌋₊:V)-(⌊h⌋₊:V):=(by rw[<-cSb d0];exact_mod_cast h1);have e3:=flL (by positivity:0<=(1+δ)*h);have e2:=sf1 h;nlinarith only[h2,e3,e2,c3,c5,d8]
  calc
   ∑ p∈Iset,(1:V)/((p:V)^2)
     <= ∑ _p∈Iset,(1:V)/(h^2):=sls fun p hp =>
      oD (sqP o) (pL o.le (hI p hp).2.1.le 2)
   _=(Iset.card:V)/(h^2):=by simp[dMi]
   _<=(2*h)/(h^2):=dR d3 (sq0 _)
   _=2/h:=by rw[sq,mul_div_mul_right _ _ o.ne']
 exact⟨c2,c7,c4,a1,h0,h7,h6,c8,d2,d5⟩
private lemma y2 {X c9 e:J} {δ T h o h0:V} {Iset:Fs J} {D:V->I} {Ur:Fs V} (hX:10000<=X) (f9:0<δ) (f8:δ<=1/4) (c4:0<h) (h4:h<=1/100000) (g5:0<o) (f7:T<=(X:V)) (h8:1<=e) (e1:δ*(4*(e:V))<=1/4) (c8:(X:V)^(1/(4*(e:V)))<=h0) (f1:h0<=(X:V)^(1/4:V)) (hI:∀ p∈Iset,p.Prime/\h0<(p:V)/\(p:V)<=(1+δ)*h0) (e6:∀ t:V,D t=∑ p∈Iset,((p:I)⁻¹)*ep t p) (d7:∀ s∈Ur,∀ t∈Ur,s≠t->1<=|s-t|) (h5:∀ t∈Ur,0<=t/\t<=T) (e4:∀ t∈Ur,h0^(-h)<‖D t‖) (d6:(c9:V)+4<=(X:V)^(1/12:V)/2) (d5:4*o*((8*(e:V))^(4*e)) <= ((X:V)^(1/12:V)/2)^(1/32768-2*h)) (d4:(2*(X:V))<=((X:V)^(1/12:V)/2)^(25/2:V)) (f3:∀(N:J),c9<=N->∀(R':Fs V), (∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) -> (∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((12:V)+1/2)) -> ∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+o*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(12:J)))) * ∑ n∈Ic N (4*N),‖a n‖^2) : (Ur.card:V)<=52*(10:V)^6*((8*(e:V))^(4*e))*4*(X:V)^(2*h/3):=by
 have a1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have a2:0<h0:=ltL (rp0 a1 _) c8;set k:J:=⌊((1/3:V)*l (X:V))/l h0⌋₊;set m:J:=⌊h0^k⌋₊;obtain⟨e2,c7,c2,d8,h2,h3,h7,d1,e8,f2⟩ :=yc hX f9 f8 h8 e1 c8 f1 hI d6;have r:(0:V)<(m:V):=(by linarith only[d8]);have c3:=ws (I3:=Iset) (k:=k) (N:=m) (fun p hp=>(hI p hp).1) e2 e8;dsimp only at c3
 have c6:∀ s∈Ur,∀ t∈Ur,|s-t|<=(m:V)^((12:V)+1/2):=by
  intro s hs t ht;have f6:=h5 s hs;have f5:=h5 t ht;have g1:|s-t|<=2*(X:V):=abs_le.mpr ⟨by linarith only[f6.1,f5.2,f7],by linarith only[f6.2,f5.1,f7]⟩
  have h9:((X:V)^(1/12:V)/2)^(25/2:V)<=(m:V)^((12:V)+1/2):=by
   rw[show ((12:V)+1/2)=(25/2:V) by norm_num]
   exact rL (by positivity) h2 (by norm_num)
  exact g1.trans (d4.trans h9)
 have g3:=f3 m c2 Ur d7 c6
  (fun n=>((n:I)⁻¹)*((Fintype.piFinset (fun _:Fin k=>Iset)).filter (fun g=>(∏ i:Fin k,g i)=n)).card)
 have g0:(Ur.card:V)*(2*(m:V))^(-2*h)<=∑ t∈Ur,‖(D t)^k‖^2:=by
  calc
   (Ur.card:V)*(2*(m:V))^(-2*h)
     = ∑ _t∈Ur,(2*(m:V))^(-2*h):=by simp
   _<=∑ t∈Ur,‖(D t)^k‖^2:=by
      refine sls fun t ht=>?_;have h1:(h0^(-h))^(2*k)<=‖D t‖^(2*k) :=pL (by positivity) (e4 t ht).le (2*k);rw[nPw,<-pow_mul,mCm k 2];refine lTr ?_ h1
      rw[<-rN,<-rM a2.le,show -h*((2*k:J):V)=(k:V)*(-2*h) by push_cast;ring,rM a2.le,rN]
      exact rP (by positivity) h7 (by linarith only[c4])
 set Ck:V:=(8*(e:V))^(4*e)
 have c1:∑ n∈Ic m (4*m),‖(((n:I)⁻¹) *((Fintype.piFinset (fun _:Fin k=>Iset)).filter (fun g=>(∏ i:Fin k,g i)=n)).card)‖^2 <=Ck/(m:V):=by
  have e7:(2*(k:V))^k<=Ck:=by
   have g2:(k:V)<=4*(e:V):=by exact_mod_cast c7
   have g4:(1:V)<=8*(e:V):=by
    have:(1:V)<=(e:V):=by exact_mod_cast h8
    linarith only[this]
   calc
    (2*(k:V))^k<=(8*(e:V))^k:=pL (by positivity) (by linarith only[g2]) k
    _<=(8*(e:V))^(4*e):=pR g4 c7
  calc
   _<=((k:V)^k)*(∑ p∈Iset,(1:V)/((p:V)^2))^k:=c3.2
   _<=((k:V)^k)*(2/h0)^k :=mL (pL (snn fun _ _=>by positivity) f2 k) (by positivity)
   _=(2*(k:V))^k/h0^k:=by rw[dPw,<-mul_div_assoc,<-mPw,mCm (k:V)]
   _<=Ck/(m:V):=d0v (by positivity) e7 r h3
 have d0:∑ t∈Ur,‖(D t)^k‖^2 =∑ t∈Ur,‖∑ n∈Ic m (4*m),(((n:I)⁻¹)*((Fintype.piFinset (fun _:Fin k=>Iset)).filter (fun g=>(∏ i:Fin k,g i)=n)).card) *ep t n‖^2:=sc rfl fun t _=>by rw[e6 t,c3.1 t]
 have e9:(Ur.card:V)*(2*(m:V))^(-2*h) <=13*(10:V)^6*Ck+o*Ck*(Ur.card:V)*(m:V)^(-(1/32768:V)):=by
  have h1:=g0.trans (d0 ▸ g3.trans (mL c1 (by positivity)))
  have d2:(13*(10:V)^6*(m:V)+o*(Ur.card:V)*(m:V)^(1-1/(8*(2:V)^(12:J)))) *(Ck/(m:V)) =13*(10:V)^6*Ck+o*Ck*(Ur.card:V)*(m:V)^(-(1/32768:V)):=by
   have c5:(m:V)^(1-1/(8*(2:V)^(12:J)))/(m:V)=(m:V)^(-(1/32768:V)):=by
    conv_lhs=>arg 2;rw[<-rp1 (m:V)]
    rw[<-rSb r];congr 1;norm_num
   rw[<-c5];field_simp[r.ne']
  linarith only[h1,d2]
 have d3:o*Ck*(m:V)^(-(1/32768:V))<=(1/2:V)*(2*(m:V))^(-2*h):=by
  have f4:(1/2:V)<=(2:V)^(-2*h):=by
   calc
    (1/2:V)=(2:V)^(-1:V):=by norm_num
    _<=(2:V)^(-2*h):=rE (by norm_num) (by linarith only[h4])
  rw[mRp (by norm_num) r.le];have h9:4*o*Ck<=(m:V)^(1/32768-2*h) :=d5.trans (rL (by positivity) h2 (by linarith only[h4]));have e0:=mR h9 (rp0 r (-(1/32768:V))).le
  rw[<-rA r,show (1/32768-2*h)+-(1/32768:V)=-2*h by ring] at e0
  have h1:o*Ck*(m:V)^(-(1/32768:V))<=(1/4:V)*(m:V)^(-2*h):=(by linarith only[e0]);nlinarith only[h1,f4,rp0 r (-2*h)]
 have f0:(1/2:V)*(Ur.card:V)*(2*(m:V))^(-2*h)<=13*(10:V)^6*Ck:=by have:=mL d3 (cNn Ur.card);linarith only[e9,this]
 have e5:(2*(m:V))^(2*h)<=4*(X:V)^(2*h/3):=by
  have d9:2*(m:V)<=2*(X:V)^(1/3:V):=by linarith only[h3,d1]
  calc
   (2*(m:V))^(2*h)<=(2*(X:V)^(1/3:V))^(2*h) :=rL (by positivity) d9 (by positivity)
   _=(2:V)^(2*h)*((X:V)^(1/3:V))^(2*h):=mRp (by norm_num) (by positivity)
   _<=4*(X:V)^(2*h/3):=by
      rw[<-rM a1.le,show (1/3:V)*(2*h)=2*h/3 by ring]
      gcongr
      calc
       (2:V)^(2*h)<=(2:V)^(2:V):=rE (by norm_num) (by linarith only[h4])
       _=4:=by norm_num
 have h6:=mR f0 (rp0 (by positivity:0<2*(m:V)) (2*h)).le
 rw[mAs ((1/2:V)*(Ur.card:V)),<-rA (by positivity:0<2*(m:V)),show -2*h+2*h=0 by ring,rZ,mul_one] at h6
 have e3:(Ur.card:V)<=26*(10:V)^6*Ck*(2*(m:V))^(2*h):=by linarith only[h6]
 calc
  (Ur.card:V)<=26*(10:V)^6*Ck*(4*(X:V)^(2*h/3)) :=e3.trans (mL e5 (by positivity))
  _<=52*(10:V)^6*Ck*4*(X:V)^(2*h/3):=by
     have:0<=(10:V)^6*Ck*(X:V)^(2*h/3):=by positivity
     linarith only[this]
lemma za {X M3:J} {δ T o r:V} {R3:J->V} {I3:J->Fs J} {D3:J->V->I} {R:Fs V} {h4:J} {e:J} (hX:10000<=X) (d0:0<δ) (c9:δ<=1/4) (h1:0<o) (h5:o<=1/100000) (c6:0<r) (_hT_pos:0<T) (d4:T<=(X:V)) (d6:(M3:V)<=l (X:V)/δ) (c4:∀ m∈Rg M3,(X:V)^(1/(4*(e:V)))<=R3 m) (c5:∀ m∈Rg M3,R3 m<=(X:V)^(1/4:V)) (h3:∀ m,R3 (m+1)=(1+δ)*R3 m) (h9:1<=e) (a2:δ*(4*(e:V))<=1/4) (d5:∀ m∈Rg M3,∀ p∈I3 m,p.Prime/\R3 m<(p:V)/\(p:V)<=R3 (m+1)) (a1:∀ m∈Rg M3,∀ t:V,D3 m t=∑ p∈I3 m,((p:I)⁻¹)*ep t p) (c3:∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) (h2:∀ t∈R,0<=t/\t<=T) (c7:∀ t∈R,∃ m∈Rg M3,(R3 m)^(-o)<‖D3 m t‖) (h8:(h4:V)+4<=(X:V)^(1/12:V)/2) (h7:4*r*((8*(e:V))^(4*e)) <= ((X:V)^(1/12:V)/2)^(1/32768-2*o)) (d2:(l (X:V)/δ)*(52*(10:V)^6*((8*(e:V))^(4*e))*4) <= (X:V)^(o/3)) (h6:(2*(X:V))<=((X:V)^(1/12:V)/2)^(25/2:V)) (c8:∀(N:J),h4<=N->∀(R':Fs V), (∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) -> (∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((12:V)+1/2)) -> ∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+r*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(12:J)))) * ∑ n∈Ic N (4*N),‖a n‖^2) : (R.card:V)<=(X:V)^o:=by
 have c1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have d1:R⊆(Rg M3).biUnion (fun m=>R.filter (fun t=>(R3 m)^(-o)<‖D3 m t‖)):=by intro t ht;obtain⟨m,h0,d3⟩:=c7 t ht;exact mBu.mpr ⟨m,h0,mf.mpr ⟨ht,d3⟩⟩
 have c2:∀ m∈Rg M3,((R.filter (fun t=>(R3 m)^(-o)<‖D3 m t‖)).card:V) <=52*(10:V)^6*((8*(e:V))^(4*e))*4*(X:V)^(2*o/3):=fun m h0 =>
  y2 hX d0 c9 h1 h5 c6 d4 h9 a2 (c4 m h0) (c5 m h0)
   (fun p hp=>by have h:=d5 m h0 p hp;rwa[h3] at h) (a1 m h0)
   (fun s hs t ht=>c3 s (mf.mp hs).1 t (mf.mp ht).1)
   (fun t ht=>h2 t (mf.mp ht).1)
   (fun t ht=>(mf.mp ht).2)
   h8 h7 h6 c8
 calc
  (R.card:V)
    <= (((Rg M3).biUnion (fun m=>R.filter (fun t=>(R3 m)^(-o)<‖D3 m t‖))).card:V):=by exact_mod_cast cl d1
  _<=∑ m∈Rg M3,((R.filter (fun t=>(R3 m)^(-o)<‖D3 m t‖)).card:V):=by exact_mod_cast cBu
  _<=∑ _r3∈Rg M3,(52*(10:V)^6*((8*(e:V))^(4*e))*4*(X:V)^(2*o/3)) :=sls c2
  _=(M3:V)*(52*(10:V)^6*((8*(e:V))^(4*e))*4)*(X:V)^(2*o/3):=by simp;ring
  _<=(l (X:V)/δ)*(52*(10:V)^6*((8*(e:V))^(4*e))*4)*(X:V)^(2*o/3):=by gcongr
  _<=(X:V)^(o/3)*(X:V)^(2*o/3):=by gcongr
  _=(X:V)^o:=by rw[<-rA c1];congr 1;ring
lemma y0 {R:Fs V} {T1:V} (d1:2<=T1) (e:∀ t∈R,T1<=t) (a1:∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) : ∑ t∈R,(1:V)/t^2<=4/T1:=by
 have h7:0<T1:=(by linarith);set h:J:=⌊T1⌋₊;have h6:2<=h:=lfl (by norm_num;exact d1)
 have o:(0:V)<(h:V):=by exact_mod_cast (by omega:0<h)
 have c4:Set.InjOn (fun t:V=>⌊t⌋₊) (R:Set V):=by
  intro s hs t ht d0
  by_contra hne
  have d3:=a1 s hs t ht hne;have c9:0<=s:=(by linarith[e s hs]);have c8:0<=t:=(by linarith[e t ht]);have d7:=flL c9;have d6:=sf2 s;have d5:=flL c8;have d4:=sf2 t;have d8:(⌊s⌋₊:V)=(⌊t⌋₊:V):=(by exact_mod_cast d0);have:|s-t|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩;linarith
 let h0:=R.image (fun t=>⌊t⌋₊);set K:J:=h0.sup id+h
 have c3:h0⊆Ic h K:=by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨t,ht,rfl⟩
  refine mi.mpr ⟨fMn (e t ht),?_⟩;exact (Finset.le_sup (f:=id) hn).trans (Nat.le_add_right _ _)
 have c1:∑ n∈Ic h K,(1:V)/((n:V)^2)<=2/(h:V):=by
  have a2:∀ n∈Ic h K,(1:V)/((n:V)^2)<=1/((n-1:J):V)-1/(n:V):=by
   intro n hn;simp only[mi] at hn
   have h3:(0:V)<(n:V):=by exact_mod_cast (by omega:0<n)
   have m:(0:V)<((n-1:J):V):=by exact_mod_cast (by omega:0<n-1)
   have c2:((n-1:J):V)=(n:V)-1:=by rw[cSb (by omega:1<=n),c1n]
   rw[c2] at m ⊢;have h4:1/((n:V)-1)-1/(n:V)=1/(((n:V)-1)*(n:V)):=(by field_simp[h3.ne',m.ne'];ring);rw[h4];exact oD (mPs m h3) (by nlinarith)
  have h8:∀ M':J,h<=M' ->∑ n∈Ic h M',(1/((n-1:J):V)-1/(n:V)) =1/((h-1:J):V)-1/(M':V):=by
   intro M' d2
   induction M',d2 using Nat.le_induction with
   | base=>simp
   | succ M' hM'' ih =>
    have c5:Ic h (M'+1)=insert (M'+1) (Ic h M'):=(by ext n;simp only[mi,mIn];omega);rw[c5,sIn (by simp only[mi];omega),ih]
    have:M'+1-1=M':=by omega
    rw[this];ring
  have h1:=(sls a2).trans (le_of_eq (h8 K (Nat.le_add_left _ _)))
  have h2:1/((h-1:J):V)<=2/(h:V):=by
   have h5:(0:V)<((h-1:J):V):=by exact_mod_cast (by omega:0<h-1)
   rw[div_le_div_iff₀ h5 o,cSb (by omega:1<=h),c1n]
   have:(2:V)<=(h:V):=by exact_mod_cast h6
   linarith
  have:0<=1/(K:V):=by positivity
  linarith
 have c7:T1/2<=(h:V):=(by linarith[sf1 T1]);have c6:2/(h:V)<=4/T1:=(by rw[div_le_div_iff₀ o h7];linarith)
 calc
  ∑ t∈R,(1:V)/t^2
    <= ∑ t∈R,(1:V)/((⌊t⌋₊:V)^2):=by
     refine sls fun t ht=>?_;have h9:(h:V)<=(⌊t⌋₊:V):=(by exact_mod_cast fMn (e t ht));have r:(0:V)<(⌊t⌋₊:V):=ltL o h9
     exact oD (sqP r)
      (pL r.le (flL (by linarith[e t ht])) 2)
  _=∑ n∈h0,(1:V)/((n:V)^2) :=(Finset.sum_image (f:=fun n:J=>(1:V)/((n:V)^2)) c4).symm
  _<=∑ n∈Ic h K,(1:V)/((n:V)^2) :=ssn c3 fun _ _ _=>by positivity
  _<=2/(h:V):=c1
  _<=4/T1:=c6
lemma wh {d X y a2 r6 c5:J} {ρ h T1 T h8 c7 h6 d7 e:V} {S r:Fs J} {R:Fs V} (hd:2<=d) (t3:0<ρ) (hX:10000<=X) (r9:2<=y) (hK:4*X<y^(d+1)) (n5:(X:V)^((2:V)/(d:V))<=(y:V)) (n4:0<h) (n3:h<=1/(8*(d:V))) (s3:2<=T1) (t5:T1<=T) (s2:T<=(X:V)) (r4:0<h8) (p1:0<c7) (p0:0<h6) (_hα3_pos:0<d7) (p2:0<e) (f8:e<=h/2) (r7:e<=h/(8*(2:V)^a2)) (e7:S⊆(Io X (4*X)).filter (q4 y)) (c3:r=((Io X (4*X)).filter (q4 y)) \ S) (n0:(r.card:V)<=(ρ^3/(10:V)^15)*(X:V)) (f4:∑ p∈(Io y (4*X)).filter Pr,(1:V)/(p:V)<=l h8) (d8:(R.card:V)<=(X:V)^d7) (c1:∀ t∈R,T1<=t/\t<=T) (f1:∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) (e6:h<=ρ^3/((10:V)^16*(d:V)*(4:V)^d)) (k0:1600*h8^2/T1<=ρ^3/(10:V)^7) (m8:r6<=X/\c7*(X:V)^d7*(X:V)^(1-1/(8*(2:V)^(1:J)))<=(X:V)) (g9:2*(X:V)<=(X:V)^((1:V)+1/2)) (e3:(c5:V)+4<=(X:V)^h/2) (n9:(X:V)<=((X:V)^h/2)^((a2:V)+1/2)) (g8:Ex (16*(d:V))<=(X:V)) (g7:Ex (3/h)<=(X:V)) (d5:(X:V)^d7*((10+2*h6)*h8)^2*(X:V)^(-2*e)<=ρ^3/(10:V)^7) (f6:∀(A B:J),c5<=A->A<=B->B<=5*A -> ∀(t:V),(A:V)^(2/5:V)<=|t|->|t|<=(A:V)^((a2:V)+1/2) -> ‖∑ n∈Io A B,((n:I)⁻¹*ep t n)‖<=h6*(A:V)^(-(1/(8*(2:V)^a2)))) (r3:∀(R':Fs V),(∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) -> (∀ s∈R',∀ t∈R',|s-t|<=(X:V)^((1:V)+1/2)) -> ∀ a:J->I,∑ t∈R',‖∑ n∈Ic X (4*X),a n*ep t n‖^2 <= (13*(10:V)^6*(X:V)+c7*(R'.card:V)*(X:V)^(1-1/(8*(2:V)^(1:J)))) * ∑ n∈Ic X (4*X),‖a n‖^2) : ∑ t∈R,‖dirS S t‖^2<=ρ^3/100000:=by
 have h3:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have d3:(1:V)<=(X:V):=by exact_mod_cast (by omega:1<=X)
 set h9:=(Io X (4*X)).filter (q4 y);set o:=(Io y (4*X)).filter Pr
 have k1:∀ s∈R,∀ t∈R,|s-t|<=(X:V)^((1:V)+1/2):=by intro s hs t ht;have t8:=c1 s hs;have t7:=c1 t ht;exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans g9
 have e8:13*(10:V)^6*(X:V)+c7*(R.card:V)*(X:V)^(1-1/(8*(2:V)^(1:J))) <=14*(10:V)^6*(X:V):=by have h1:c7*(R.card:V)*(X:V)^(1-1/(8*(2:V)^(1:J)))<=(X:V) :=(mR (mL d8 p1.le) (by positivity)).trans m8.2;linarith
 have e0:∀ a:J->I,∑ t∈R,‖∑ n∈Io X (4*X),a n*ep t n‖^2 <=14*(10:V)^6*(X:V)*∑ n∈Io X (4*X),‖a n‖^2:=by intro a;have h1:=y3 (a:=a) (r3 R f1 k1);exact h1.trans (mR e8 (snn fun _ _=>sq0 _))
 have g4:∀ t:V,dirS S t=dirS h9 t-dirS r t:=by intro t;have m2:S∪r=h9:=(by rw[c3,Finset.union_sdiff_of_subset e7]);have n8:Disjoint S r:=(by rw[c3];exact disjoint_sdiff_self_right);have m1:=sUn n8 (f:=fun n:J=>((n:I)⁻¹)*ep t n);rw[m2] at m1;dsimp only[dirS];rw[m1];ring
 have g1:∑ t∈R,‖dirS r t‖^2<=ρ^3/(10:V)^7:=by
  let ab:J->I:=fun n=>if n∈r then ((n:I)⁻¹) else 0;have c4:r⊆Io X (4*X):=(by rw[c3];exact Finset.sdiff_subset.trans (fs _ _))
  have k9:∀ t,dirS r t=∑ n∈Io X (4*X),ab n*ep t n:=by
   intro t;dsimp only[dirS,ab];rw[<-sSb c4]
   . refine sc rfl fun n hn=>by simp[hn]
   . intro n _ hn;simp[hn]
  simp_rw[k9]
  have t0:∑ n∈Io X (4*X),‖ab n‖^2<=(r.card:V)/((X:V)^2):=by
   rw[<-sSb c4]
   . calc
      ∑ n∈r,‖ab n‖^2<=∑ _n∈r,(1:V)/((X:V)^2):=by
         refine sls fun n hn=>?_;have k6:=mo.mp (c4 hn);dsimp only[ab];rw[if_pos hn,nIv,cN,iPw,oDv];exact iAn (sqP h3) (pL h3.le (by exact_mod_cast k6.1.le) 2)
      _=(r.card:V)/((X:V)^2):=by simp[dMi]
   . intro n _ hn;dsimp only[ab];simp[hn]
  calc
   ∑ t∈R,‖∑ n∈Io X (4*X),ab n*ep t n‖^2
     <= 14*(10:V)^6*(X:V)*∑ n∈Io X (4*X),‖ab n‖^2:=e0 ab
   _<=14*(10:V)^6*(X:V)*((r.card:V)/((X:V)^2)):=by gcongr
   _<=14*(10:V)^6*(X:V)*(((ρ^3/(10:V)^15)*(X:V))/((X:V)^2)):=by gcongr
   _=14*(10:V)^6*(ρ^3/(10:V)^15):=by field_simp[h3.ne']
   _<=ρ^3/(10:V)^7:=by
      have:0<=ρ^3:=by positivity
      linarith
 let cA:J->I:=fun n =>
  ∑ j∈Rg (d+1),((-1:I)^j) *∑ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),if (∏ p∈Tset,p)∣n then (1:I) else 0
 let cB:J->I:=fun n =>
  ∑ j∈Rg (d+1),((-1:I)^j) *∑ Tset∈(o.powersetCard j).filter (fun Tset=>(X:V)^(1-h)<((∏ p∈Tset,p:J):V)),if (∏ p∈Tset,p)∣n then (1:I) else 0
 let FA:V->I:=fun t=>∑ n∈Io X (4*X),(cA n*((n:I)⁻¹))*ep t n;let FB:V->I:=fun t=>∑ n∈Io X (4*X),(cB n*((n:I)⁻¹))*ep t n
 have g3:∀ t:V,dirS h9 t=FA t+FB t:=by
  intro t
  have h1:dirS h9 t=∑ n∈Io X (4*X),(if q4 y n then (1:I) else 0)*((n:I)⁻¹)*ep t n:=by
   dsimp only[dirS,h9];rw[sF]
   refine sc rfl fun n _=>by split_ifs <;> ring
  rw[h1];dsimp only[FA,FB];rw[<-sA];refine sc rfl fun n hn=>?_
  have m3:cA n+cB n=if q4 y n then (1:I) else 0:=by
   rw[y5 r9 hK hn (by omega)];dsimp only[cA,cB];rw[<-sA];refine sc rfl fun j _=>?_;rw[<-mul_add];congr 1
   have d2:=Finset.sum_filter_add_sum_filter_not (o.powersetCard j)
    (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h))
    (fun Tset=>if (∏ p∈Tset,p)∣n then (1:I) else 0)
   have f5:(o.powersetCard j).filter (fun Tset=>¬(((∏ p∈Tset,p:J):V)<=(X:V)^(1-h))) =(o.powersetCard j).filter (fun Tset=>(X:V)^(1-h)<((∏ p∈Tset,p:J):V)):=(by ext Tset;simp only[mf,not_le]);rwa[f5] at d2
  rw[<-m3];ring
 have k2:∑ t∈R,‖FB t‖^2<=3*(ρ^3/(10:V)^7):=by
  set d0:=(Io X (4*X)).filter (fun n =>
   ∃ Tset∈o.powerset,(X:V)^(1-h)<((∏ p∈Tset,p:J):V)/\(∏ p∈Tset,p)∣n)
  have f9:∀ n∈Io X (4*X),n∉d0->cB n=0:=by
   intro n hn e2;dsimp only[cB];refine sZ fun j _=>?_;have h0:∑ Tset∈(o.powersetCard j).filter (fun Tset=>(X:V)^(1-h)<((∏ p∈Tset,p:J):V)),(if (∏ p∈Tset,p)∣n then (1:I) else 0)=0:=(by refine sZ fun Tset hT=>?_;rw[if_neg];intro d1;simp only[mf,mPc] at hT;exact e2 (mf.mpr ⟨hn,Tset,mPs2.mpr hT.1.1,hT.2,d1⟩));rw[h0,mul_zero]
  have g0:∀ n∈Io X (4*X),‖cB n‖<=(2:V)^d:=by
   intro n hn;simp only[mo] at hn;have s0:n≠0:=(by omega);set Q:=n.primeFactors.filter (y<·)
   have d9:Q.card<=d:=by
    by_contra hgt;push Not at hgt
    obtain⟨q,hq⟩:=Finset.card_pos.mp (by omega:0<Q.card)
    have t4:y^Q.card<∏ p∈Q,p:=by
     have m7:y^(Q.erase q).card<=∏ p∈Q.erase q,p:=by
      calc
       y^(Q.erase q).card=∏ _p∈Q.erase q,y:=(Finset.prod_const y).symm
       _<=∏ p∈Q.erase q,p:=Finset.prod_le_prod' fun p hp=>(mf.mp (Finset.mem_erase.mp hp).2).2.le
     have f7:Q.card=(Q.erase q).card+1:=(Finset.card_erase_add_one hq).symm;rw[f7,pow_succ',<-Finset.mul_prod_erase Q (fun p=>p) hq];exact Nat.mul_lt_mul_of_lt_of_le' (mf.mp hq).2 m7 (pPs (by omega) _)
    have t1:y^(d+1)<=y^Q.card:=nPr (by omega) (by omega);have d1:(∏ p∈Q,p)∣n :=(Finset.prod_dvd_prod_of_subset _ _ _ (fs _ _)).trans (Nat.prod_primeFactors_dvd n);have k8:=lD (by omega) d1;omega
   have m4:∀ j Tset,Tset∈o.powersetCard j->(∏ p∈Tset,p)∣n->Tset∈Q.powersetCard j:=by intro j Tset hT d1;rw[mPc] at hT ⊢;refine⟨fun p hp=>?_,hT.2⟩;have k5:=hT.1 hp;simp only[o,mf,mo] at k5;exact mf.mpr ⟨nPf.mpr ⟨k5.2,(Finset.dvd_prod_of_mem _ hp).trans d1,s0⟩,k5.1.1⟩
   calc
    ‖cB n‖<=∑ j∈Rg (d+1),‖((-1:I)^j)*∑ Tset∈(o.powersetCard j).filter (fun Tset=>(X:V)^(1-h)<((∏ p∈Tset,p:J):V)),if (∏ p∈Tset,p)∣n then (1:I) else 0‖:=nSm _ _
    _<=∑ j∈Rg (d+1),((Q.powersetCard j).card:V):=by
       refine sls fun j _=>?_;rw[nMl,nPw,norm_neg,norm_one,one_pow,one_mul]
       calc
        ‖∑ Tset∈(o.powersetCard j).filter _,if (∏ p∈Tset,p)∣n then (1:I) else 0‖
          <= ∑ Tset∈(o.powersetCard j).filter _,‖if (∏ p∈Tset,p)∣n then (1:I) else 0‖:=nSm _ _
        _<=∑ Tset∈o.powersetCard j,if (∏ p∈Tset,p)∣n then (1:V) else 0:=by
           refine (ssn (fs _ _) fun _ _ _=>nNn _).trans_eq ?_
           refine sc rfl fun _ _=>by split_ifs <;> simp
        _=(((o.powersetCard j).filter (fun Tset=>(∏ p∈Tset,p)∣n)).card:V):=by rw[<-sF];simp
        _<=((Q.powersetCard j).card:V):=by
           exact_mod_cast cl fun Tset hT =>
            m4 j Tset (mf.mp hT).1 (mf.mp hT).2
    _<=(Q.powerset.card:V):=by
       have h1:∑ j∈Rg (d+1),(Q.powersetCard j).card<=Q.powerset.card:=by
        have r0:=(Finset.sum_fiberwise_of_maps_to (s:=Q.powerset) (t:=Rg (d+1))
         (g:=Finset.card) (fun T hT=>mr.mpr (Nat.lt_succ_of_le
          ((cl (mPs2.mp hT)).trans d9))) (fun _=>(1:J))).symm
        have p9:∀ j,(Q.powersetCard j).card=∑ _T∈Q.powerset with _T.card=j,1:=fun j=>by
         rw[sCn,smul_eq_mul,mul_one];congr 1;ext T;simp[mPc]
        simp_rw[p9];rw[<-r0];simp
       exact_mod_cast h1
    _=(2:V)^Q.card:=by rw[Finset.card_powerset];push_cast;rfl
    _<=(2:V)^d:=pR (by norm_num) d9
  have s6:=wt hd n4 n3 hX n5 g8 g7
  have r8:∑ n∈Io X (4*X),‖cB n*((n:I)⁻¹)‖^2 <=(4:V)^d*(d0.card:V)/((X:V)^2):=by
   have c6:d0⊆Io X (4*X):=fs _ _;rw[<-sSb c6]
   . calc
      ∑ n∈d0,‖cB n*((n:I)⁻¹)‖^2
        <= ∑ _n∈d0,((4:V)^d/((X:V)^2)):=by
         refine sls fun n hn=>?_;have k6:=mo.mp (c6 hn);rw[nMl,nIv,cN,mPw,iPw,<-dMi];have hc:=pL (nNn _) (g0 n (c6 hn)) 2;have s5:((2:V)^d)^2=(4:V)^d:=(by rw[<-pow_mul,mCm,pow_mul];norm_num);rw[s5] at hc
         exact d0v (by positivity) hc (sqP h3)
          (pL h3.le (by exact_mod_cast k6.1.le) 2)
      _=(4:V)^d*(d0.card:V)/((X:V)^2):=by simp;ring
   . intro n hn e2;rw[f9 n hn e2,zero_mul,norm_zero,zero_pow (by norm_num)]
  calc
   ∑ t∈R,‖FB t‖^2
     <= 14*(10:V)^6*(X:V)*∑ n∈Io X (4*X),‖cB n*((n:I)⁻¹)‖^2 :=e0 (fun n=>cB n*((n:I)⁻¹))
   _<=14*(10:V)^6*(X:V)*((4:V)^d*(d0.card:V)/((X:V)^2)):=by gcongr
   _<=14*(10:V)^6*(X:V)*((4:V)^d*(160*(d:V)*h*(X:V))/((X:V)^2)):=by gcongr
   _=2240*(10:V)^6*((d:V)*(4:V)^d*h):=by field_simp[h3.ne'];ring
   _<=2240*(10:V)^6*(ρ^3/(10:V)^16):=by gcongr;have h1:=(lDv (by positivity:(0:V)<(10:V)^16*(d:V)*(4:V)^d)).mp e6;rw[lDv (by positivity:(0:V)<(10:V)^16)];linarith only[h1]
   _<=3*(ρ^3/(10:V)^7):=by have f0:0<=ρ^3:=(by positivity);have r1:2240*(10:V)^6*(ρ^3/(10:V)^16)=(2240/(10:V)^3)*(ρ^3/(10:V)^7):=(by ring);rw[r1];nlinarith only[f0]
 have d6:∀ t:V,FA t =∑ j∈Rg (d+1),((-1:I)^j) *∑ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),(((∏ p∈Tset,p:J):I)⁻¹)*ep t (∏ p∈Tset,p) *∑ m∈Io (X/(∏ p∈Tset,p)) ((4*X)/(∏ p∈Tset,p)),((m:I)⁻¹)*ep t m:=by
  intro t;dsimp only[FA,cA]
  have e9:∀ n∈Io X (4*X),(∑ j∈Rg (d+1),((-1:I)^j) *∑ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),if (∏ p∈Tset,p)∣n then (1:I) else 0)*((n:I)⁻¹)*ep t n =∑ j∈Rg (d+1),((-1:I)^j) *∑ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),if (∏ p∈Tset,p)∣n then ((n:I)⁻¹)*ep t n else 0:=by
   intro n _;rw[sm,sm];refine sc rfl fun j _=>?_;rw[mAs,mAs];congr 1;rw[sm]
   refine sc rfl fun Tset _=>by split_ifs <;> ring
  rw[sc rfl e9,sC];refine sc rfl fun j _=>?_;rw[<-ms];congr 1;rw[sC];refine sc rfl fun Tset hT=>?_;set D:J:=∏ p∈Tset,p
  have h5:0<D:=pPr fun p hp =>
   (mf.mp ((mPc.mp (mf.mp hT).1).1 hp)).2.pos
  rw[<-sF,ms];refine Finset.sum_bij (fun n _=>n/D) ?_ ?_ ?_ ?_
  . intro n hn;simp only[mf,mo] at hn ⊢
    rcases hn.2 with ⟨m,rfl⟩
    rw[Nat.mul_div_cancel_left m h5];refine⟨?_,(Nat.le_div_iff_mul_le h5).mpr (by rw[mCm];exact hn.1.2)⟩
    by_contra k8;push Not at k8
    have:D*m<=X:=by have:=Nat.mul_le_mul_left D k8;exact this.trans (Nat.mul_div_le X D)
    omega
  . intro n1 p4 n2 p3 k9;simp only[mf] at p4 p3;rw[<-Nat.mul_div_cancel' p4.2,<-Nat.mul_div_cancel' p3.2,k9]
  . intro m hm;simp only[mo] at hm;refine⟨D*m,?_,Nat.mul_div_cancel_left m h5⟩;simp only[mf,mo];refine⟨⟨?_,?_⟩,dvd_mul_right _ _⟩
    . have h1:X<D*(X/D+1):=by
       have:=Nat.div_add_mod X D;have:=Nat.mod_lt X h5;nlinarith
      exact ltL h1 (Nat.mul_le_mul_left D hm.1)
    . exact (Nat.mul_le_mul_left D hm.2).trans (Nat.mul_div_le (4*X) D)
  . intro n hn;simp only[mf,mo] at hn
    rcases hn.2 with ⟨m,rfl⟩
    have m5:0 < m:=by
     by_contra h0
     have s1:m=0:=(by omega);subst s1;simp at hn
    rw[Nat.mul_div_cancel_left m h5];dsimp only[ep];rw[cMl,cMl,mul_inv,lMl (by exact_mod_cast h5.ne') (by exact_mod_cast m5.ne'),Complex.ofReal_add,mul_add,Complex.exp_add];ring
 have f3:∑ j∈Rg (d+1),∑ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),(1:V)/((∏ p∈Tset,p:J):V)<=h8:=by
  calc
   _<=∑ j∈Rg (d+1),∑ Tset∈o.powersetCard j,(1:V)/((∏ p∈Tset,p:J):V) :=sls fun j _=>ssn (fs _ _) fun _ _ _=>by positivity
   _<=Ex (∑ p∈o,(1:V)/(p:V)):=vi o d
   _<=Ex (l h8):=eLe.mpr f4
   _=h8:=eLg r4
 have c9:∀ j∈Rg (d+1),∀ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),
    let D:=∏ p∈Tset,p;let AT:=X/D;let BT:=(4*X)/D
    (X:V)^h/2<=(AT:V)/\c5<=AT/\4<=AT/\AT<=BT/\BT<=5*AT:=by
  intro j _ Tset hT D AT BT;have t2:(D:V)<=(X:V)^(1-h):=(mf.mp hT).2
  have h5:0<D:=pPr fun p hp =>
   (mf.mp ((mPc.mp (mf.mp hT).1).1 hp)).2.pos
  have g2:(X:V)^h<=(X:V)/(D:V):=by
   rw[lDv (by exact_mod_cast h5)]
   calc
    (X:V)^h*(D:V)<=(X:V)^h*(X:V)^(1-h):=by gcongr
    _=(X:V):=by rw[<-rA h3,show h+(1-h)=1 by ring,rp1]
  have a1:(X:V)^h/2<=(AT:V):=by
   have g6:(X:V)/(D:V)-1<(AT:V):=by
    have h1:X<(AT+1)*D:=(by dsimp only[AT];have m0:=Nat.div_add_mod X D;have k7:=Nat.mod_lt X h5;nlinarith only[m0,k7]);have h2:(X:V)<((AT:V)+1)*(D:V):=(by exact_mod_cast h1);rw[sub_lt_iff_lt_add,div_lt_iff₀ (by exact_mod_cast h5)];linarith only[h2]
   have h4:(4:V)<=(X:V)^h/2:=by linarith only[e3,show (0:V)<=(c5:V) by positivity]
   linarith only[g2,g6,h4]
  have d4:c5<=AT:=by exact_mod_cast (by linarith only[e3,a1]:(c5:V)<=(AT:V))
  have e5:4<=AT:=by exact_mod_cast (by linarith only[e3,a1,show (0:V)<=(c5:V) by positivity]:(4:V)<=(AT:V))
  have c2:AT<=BT:=Nat.div_le_div_right (by omega)
  have e4:BT<=5*AT:=by
   have h1:4*X<4*((AT+1)*D):=(by dsimp only[AT];have m0:=Nat.div_add_mod X D;have k7:=Nat.mod_lt X h5;nlinarith only[m0,k7]);have h2:(4*X)/D<=4*(AT+1):=(Nat.div_le_iff_le_mul_add_pred h5).mpr (by nlinarith only[h1,h5]);dsimp only[BT];omega
  exact⟨a1,d4,e5,c2,e4⟩
 have c8:∀(t:V) (Mval:V),0<=Mval ->(∀ j∈Rg (d+1),∀ Tset∈(o.powersetCard j).filter (fun Tset=>((∏ p∈Tset,p:J):V)<=(X:V)^(1-h)),‖∑ m∈Io (X/(∏ p∈Tset,p)) ((4*X)/(∏ p∈Tset,p)),((m:I)⁻¹)*ep t m‖<=Mval) ->‖FA t‖<=Mval*h8:=by
  intro t Mval s4 m6;rw[d6 t]
  calc
   ‖∑ j∈Rg (d+1),((-1:I)^j)*_‖
     <= ∑ j∈Rg (d+1),‖((-1:I)^j)*∑ Tset∈(o.powersetCard j).filter _,_‖:=nSm _ _
   _<=∑ j∈Rg (d+1),∑ Tset∈(o.powersetCard j).filter _,Mval*((1:V)/((∏ p∈Tset,p:J):V)):=by
      refine sls fun j hj=>?_;rw[nMl,nPw,norm_neg,norm_one,one_pow,one_mul];refine (nSm _ _).trans (sls fun Tset hT=>?_);rw[nMl,nMl,nIv,cN]
      have r2:‖ep t (∏ p∈Tset,p)‖=1:=by
       dsimp only[ep]
       have:-Ci*(t:I)*(l ((∏ p∈Tset,p:J):V):I) =(((-(t*l ((∏ p∈Tset,p:J):V)):V):I)*Ci):=by push_cast;ring
       rw[this,nE]
      rw[r2,mul_one,mCm Mval,oDv];exact mL (m6 j hj Tset hT) (by positivity)
   _=Mval*∑ j∈Rg (d+1),∑ Tset∈(o.powersetCard j).filter _,(1:V)/((∏ p∈Tset,p:J):V):=by rw[ms];refine sc rfl fun j _=>(ms _ _ _).symm
   _<=Mval*h8:=mL f3 s4
 set R1:=R.filter (fun t=>t<=(X:V)^(h/2));set R2:=R.filter (fun t=>(X:V)^(h/2)<t)
 have s8:∑ t∈R1,‖FA t‖^2<=ρ^3/(10:V)^7:=by
  have e9:∀ t∈R1,‖FA t‖<=(20*h8)/t:=by
   intro t ht;have s9:=(c1 t (mf.mp ht).1).1;have n6:t<=(X:V)^(h/2):=(mf.mp ht).2;have h7:0<t:=(by linarith)
   have h1:=c8 t (20/t) (by positivity) fun j hj Tset hT=>by
    obtain⟨a1,_,e5,c2,_⟩:=c9 j hj Tset hT;have he:=uu (by omega) c2 h7.ne';rw[aPs h7] at he
    have p7:t^2<=(X:V)^h:=by
     have:=pL h7.le n6 2
     rwa[<-rN ((X:V)^(h/2)),<-rM h3.le,show h/2*((2:J):V)=h by push_cast;ring] at this
    have r5:2*(1+t)/((X/∏ p∈Tset,p:J):V)<=18/t:=by
     have e1:(0:V)<((X/∏ p∈Tset,p:J):V):=by exact_mod_cast (by omega:0<X/∏ p∈Tset,p)
     calc
      2*(1+t)/((X/∏ p∈Tset,p:J):V)
        <= 2*(2*t)/((X:V)^h/2):=d0v (by positivity) (by linarith) (by positivity) a1
      _=8*t/(X:V)^h:=by ring
      _<=8*t/t^2:=dL (by positivity) (sqP h7) p7
      _=8/t:=by field_simp[h7.ne']
      _<=18/t:=dR (by norm_num) h7.le
    calc
     ‖∑ m∈Io (X/∏ p∈Tset,p) ((4*X)/∏ p∈Tset,p),((m:I)⁻¹)*ep t m‖
       <= 2/t+2*(1+t)/((X/∏ p∈Tset,p:J):V):=he
     _<=2/t+18/t:=aLa le_rfl r5
     _=20/t:=by ring
   linarith[show (20/t)*h8=(20*h8)/t by ring]
  calc
   ∑ t∈R1,‖FA t‖^2
     <= ∑ t∈R1,((20*h8)/t)^2:=sls fun t ht =>
      pL (nNn _) (e9 t ht) 2
   _=400*h8^2*∑ t∈R1,(1:V)/t^2:=by rw[ms];refine sc rfl fun t _=>by ring
   _<=400*h8^2*(4/T1):=by
      gcongr
      exact y0 s3 (fun t ht=>(c1 t (mf.mp ht).1).1)
       (fun s hs t ht=>f1 s (mf.mp hs).1 t (mf.mp ht).1)
   _=1600*h8^2/T1:=by ring
   _<=ρ^3/(10:V)^7:=k0
 have s7:∑ t∈R2,‖FA t‖^2<=ρ^3/(10:V)^7:=by
  have e9:∀ t∈R2,‖FA t‖<=(10+2*h6)*h8*(X:V)^(-e):=by
   intro t ht;have p8:=c1 t (mf.mp ht).1;have g5:(X:V)^(h/2)<t:=(mf.mp ht).2;have h7:0<t:=ltL (rp0 h3 _) g5.le
   have h1:=c8 t ((10+2*h6)*(X:V)^(-e)) (by positivity) fun j hj Tset hT=>by
    obtain⟨a1,d4,e5,c2,e4⟩:=c9 j hj Tset hT;set AT:=X/∏ p∈Tset,p
    have e1:(0:V)<(AT:V):=by exact_mod_cast (by omega:0<AT)
    by_cases hcase:t<=(AT:V)^(2/5:V)
    . have he:=uu (by omega) c2 h7.ne';rw[aPs h7] at he
      have u1:2/t<=2*(X:V)^(-e):=by
       rw[dMi,Real.rpow_neg h3.le];gcongr
       calc
        (X:V)^e<=(X:V)^(h/2):=rE d3 f8
        _<=t:=g5.le
      have t9:2*(1+t)/(AT:V)<=8*(X:V)^(-e):=by
       have t6:(1:V)<=(AT:V)^(2/5:V):=Real.one_le_rpow (by exact_mod_cast (by omega:1<=AT)) (by norm_num)
       calc
        2*(1+t)/(AT:V)<=2*(2*(AT:V)^(2/5:V))/(AT:V):=by gcongr;linarith
        _=4*(AT:V)^(-(3/5:V)):=by
           rw[show (2:V)*(2*(AT:V)^(2/5:V))/(AT:V)=4*((AT:V)^(2/5:V)/(AT:V)) by ring]
           congr 1;conv_lhs=>arg 2;rw[<-rp1 (AT:V)]
           rw[<-rSb e1];norm_num
        _<=4*((X:V)^h/2)^(-(3/5:V)) :=mL (rP (by positivity) a1 (by norm_num)) (by norm_num)
        _=4*((2:V)^(3/5:V)*(X:V)^(-(3/5*h))):=by
           rw[dRp (by positivity) (by norm_num),Real.rpow_neg (by norm_num:(0:V)<=2),div_inv_eq_mul,<-rM h3.le,show h*-(3/5:V)=-(3/5*h) by ring]
           ring
        _<=4*(2*(X:V)^(-e)):=by
           have p6:(2:V)^(3/5:V)<=2:=by
            calc
             (2:V)^(3/5:V)<=(2:V)^(1:V):=rE (by norm_num) (by norm_num)
             _=2:=rp1 2
           have p5:(X:V)^(-(3/5*h))<=(X:V)^(-e) :=rE d3 (by linarith);gcongr
        _=8*(X:V)^(-e):=by ring
      have f0:0<=2*h6*(X:V)^(-e):=(by positivity);linarith
    . push Not at hcase
      have n7:|t|<=(AT:V)^((a2:V)+1/2):=by
       rw[aPs h7]
       calc
        t<=(X:V):=p8.2.trans s2
        _<=((X:V)^h/2)^((a2:V)+1/2):=n9
        _<=(AT:V)^((a2:V)+1/2):=rL (by positivity) a1 (by positivity)
      have hv:=f6 AT ((4*X)/∏ p∈Tset,p) d4 c2 e4 t (by rw[aPs h7];exact hcase.le) n7
      have k4:(AT:V)^(-(1/(8*(2:V)^a2)))<=2*(X:V)^(-e):=by
       calc
        (AT:V)^(-(1/(8*(2:V)^a2)))
          <= ((X:V)^h/2)^(-(1/(8*(2:V)^a2))) :=rP (by positivity) a1 (neg_nonpos.mpr (by positivity))
        _=((X:V)^h)^(-(1/(8*(2:V)^a2)))/(2:V)^(-(1/(8*(2:V)^a2))) :=dRp (by positivity) (by norm_num) _
        _=(2:V)^(1/(8*(2:V)^a2))*(X:V)^(-(h/(8*(2:V)^a2))):=by rw[Real.rpow_neg (by norm_num:(0:V)<=2),div_inv_eq_mul,mCm,<-rM h3.le];congr 2;ring
        _<=2*(X:V)^(-e):=by
           have p6:(2:V)^(1/(8*(2:V)^a2))<=2:=by
            calc
             (2:V)^(1/(8*(2:V)^a2))<=(2:V)^(1:V) :=rE (by norm_num) (by
                 rw[dL1 (by positivity)];have:(1:V)<=(2:V)^a2:=one_le_pow₀ (by norm_num);linarith)
             _=2:=rp1 2
           have p5:(X:V)^(-(h/(8*(2:V)^a2)))<=(X:V)^(-e) :=rE d3 (by linarith);exact mLm p6 p5 (by positivity) (by norm_num)
      have h1:=hv.trans (mL k4 p0.le);have f0:0<=10*(X:V)^(-e):=(by positivity);linarith
   linarith[show (10+2*h6)*(X:V)^(-e)*h8=(10+2*h6)*h8*(X:V)^(-e) by ring]
  calc
   ∑ t∈R2,‖FA t‖^2
     <= ∑ _t∈R2,(((10+2*h6)*h8*(X:V)^(-e))^2) :=sls fun t ht=>pL (nNn _) (e9 t ht) 2
   _=(R2.card:V)*(((10+2*h6)*h8)^2*(X:V)^(-2*e)):=by
      simp only[sCn,nsmul_eq_mul,mPw]
      rw[<-rN ((X:V)^(-e)),<-rM h3.le,show -e*((2:J):V)=-2*e by push_cast;ring]
   _<=(X:V)^d7*((10+2*h6)*h8)^2*(X:V)^(-2*e):=by have m9:(R2.card:V)<=(X:V)^d7 :=(by exact_mod_cast cl (fs _ R):(R2.card:V)<=(R.card:V)).trans d8;rw[mAs];exact mR m9 (by positivity)
   _<=ρ^3/(10:V)^7:=d5
 have k3:∑ t∈R,‖FA t‖^2<=2*(ρ^3/(10:V)^7):=by have d2:=Finset.sum_filter_add_sum_filter_not R (fun t=>t<=(X:V)^(h/2)) (fun t=>‖FA t‖^2);have f5:R.filter (fun t=>¬(t<=(X:V)^(h/2)))=R2:=(by ext t;simp[R2,not_le]);rw[f5] at d2;linarith
 have f2:∑ t∈R,‖dirS h9 t‖^2<=2*(∑ t∈R,‖FA t‖^2)+2*(∑ t∈R,‖FB t‖^2):=by
  calc
   ∑ t∈R,‖dirS h9 t‖^2
     <= ∑ t∈R,(2*‖FA t‖^2+2*‖FB t‖^2):=sls fun t _=>by
      rw[g3 t];have h1:=pL (nNn _) (nAd (FA t) (FB t)) 2;nlinarith only[h1,sq0 (‖FA t‖ - ‖FB t‖)]
   _=2*(∑ t∈R,‖FA t‖^2)+2*(∑ t∈R,‖FB t‖^2):=by rw[sA,<-ms,<-ms]
 calc
  ∑ t∈R,‖dirS S t‖^2
    <= ∑ t∈R,(2*‖dirS h9 t‖^2+2*‖dirS r t‖^2):=sls fun t _=>by
     rw[g4 t];have h1:=pL (nNn _) (nSb (dirS h9 t) (dirS r t)) 2;nlinarith only[h1,sq0 (‖dirS h9 t‖ - ‖dirS r t‖)]
  _=2*(∑ t∈R,‖dirS h9 t‖^2)+2*(∑ t∈R,‖dirS r t‖^2):=by rw[sA,<-ms,<-ms]
  _<=22*(ρ^3/(10:V)^7):=by linarith only[f2,k3,k2,g1]
  _<=ρ^3/100000:=by have f0:0<=ρ^3:=(by positivity);nlinarith only[f0]
  _<=ρ^3/100000:=by
     have:0<=ρ^3:=by positivity
     linarith
lemma wj {X y h:J} {o r e:V} {S h0:Fs J} (hX:10000<=X) (hh:4<=h) (d2:0<o) (d0:r=(h:V)/(16*(X:V))) (m3:r<=1/2) (h7:0<e) (m2:e<=1/100) (e0:S⊆(Io X (4*X)).filter (q4 y)) (c2:h0=((Io X (4*X)).filter (q4 y)) \ S) (g5:(h0.card:V)<=(o^2/100000)*(X:V)) (g3:∀ Z:V,(X:V)<=Z->Z<=4*(X:V) -> o*(e/4)*Z<=(((Io ⌊Z⌋₊ ⌊(1+e/4)*Z⌋₊).filter (q4 y)).card:V)) (p6:∫ u:V,‖∑ n∈S,((n:I)⁻¹) * ((((1/r)*q3 ((u-l (n:V))/r):V):I) - (((1/e)*q3 ((u-l (n:V))/e):V):I))‖^2<=o^3/10000) (d1:Ig (fun u:V=>‖∑ n∈S,((n:I)⁻¹) * ((((1/r)*q3 ((u-l (n:V))/r):V):I) - (((1/e)*q3 ((u-l (n:V))/e):V):I))‖^2)) : (((Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k)).card:V) <= (o/8)*(X:V):=by
 have c7:Ig q3:=u4.continuous.integrable_of_hasCompactSupport qn
 have c1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have a1:0<r:=(by rw[d0];positivity);set d5:=(Io X (4*X)).filter (q4 y);set h6:=(Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k);let A1:V->V:=fun u=>∑ n∈S,(1/(n:V))*((1/r)*q3 ((u-l (n:V))/r));let A2:V->V:=fun u=>∑ n∈S,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e));let h9:V->V:=fun u=>∑ n∈d5,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e));let m:V->V:=fun u=>∑ n∈h0,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e))
 have e4:∀ u:V,h9 u-A2 u=m u:=by intro u;have g2:S∪h0=d5:=(by rw[c2,Finset.union_sdiff_of_subset e0]);have d4:Disjoint S h0:=(by rw[c2];exact disjoint_sdiff_self_right);have k5:=sUn d4 (f:=fun n:J=>(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)));rw[g2] at k5;dsimp only[h9,A2,m];linarith
 have c8:∀ u:V,0<=m u:=fun u =>
  snn fun n _=>mNn (by positivity) (mNn (by positivity) (qw _))
 have d7:∀ u∈SI (l (X:V)) (l (3*(X:V))),o/8<=h9 u:=by
  intro u hu;set Z:V:=Ex (u+e/4)
  have f1:(X:V)<=Z:=by
   dsimp only[Z]
   calc
    (X:V)=Ex (l (X:V)):=(eLg c1).symm
    _<=Ex (u+e/4):=eLe.mpr (by linarith[hu.1])
  have f6:Z<=4*(X:V):=by
   have p2:Ex (e/4)<=4/3:=by
    have h1:Ex (e/4)<=Ex (1/400:V):=eLe.mpr (by linarith)
    have h2:Ex (1/400:V)<=4/3:=by have h4:=Real.exp_bound (x:=(1/400:V)) (by rw[aPs (by norm_num)];norm_num) (n:=1) (by norm_num);simp at h4;linarith[(abs_le.mp h4).2]
    exact h1.trans h2
   dsimp only[Z];rw[eAd]
   have k3:Ex u<=3*(X:V):=by
    calc
     Ex u<=Ex (l (3*(X:V))):=eLe.mpr hu.2
     _=3*(X:V):=eLg (by positivity)
   nlinarith[eP u,eP (e/4)]
  have c6:0<Z:=eP _;set JJ:=(Io ⌊Z⌋₊ ⌊(1+e/4)*Z⌋₊).filter (q4 y)
  have g4:JJ⊆d5:=by
   intro n hn;have d8:=mo.mp (mf.mp hn).1;have e9:=(mf.mp hn).2;refine mf.mpr ⟨mo.mpr ⟨?_,?_⟩,e9⟩
   . have g0:Z<(n:V):=ltL (sf2 Z) (by exact_mod_cast d8.1);exact_mod_cast (lt_of_le_of_lt f1 g0)
   . have k2:(n:V)<=(1+e/4)*Z :=(by exact_mod_cast d8.2:(n:V)<=(⌊(1+e/4)*Z⌋₊:V)).trans (flL (by positivity));have n5:1+e/4<=Ex (e/4):=(by linarith[Real.add_one_le_exp (e/4)])
     have k3:Ex u<=3*(X:V):=by
      calc
       Ex u<=Ex (l (3*(X:V))):=eLe.mpr hu.2
       _=3*(X:V):=eLg (by positivity)
     have g7:Ex (e/2)<=4/3:=by have h1:Ex (e/2)<=Ex (1/200:V):=eLe.mpr (by linarith);have h2:=Real.exp_bound (x:=(1/200:V)) (by rw[aPs (by norm_num)];norm_num) (n:=1) (by norm_num);simp at h2;linarith[(abs_le.mp h2).2]
     have n8:(1+e/4)*Z<=4*(X:V):=by
      calc
       (1+e/4)*Z<=Ex (e/4)*Ex (u+e/4):=by gcongr
       _=Ex u*Ex (e/2):=by rw[<-eAd,<-eAd];congr 1;ring
       _<=(3*(X:V))*(4/3):=mLm k3 g7 (eP _).le (by positivity)
       _=4*(X:V):=by ring
     have k9:(n:V)<=((4*X:J):V):=(by push_cast;linarith);exact_mod_cast k9
  have f7:∀ n∈JJ,1/(2*Z*e)<=(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)):=by
   intro n hn;have d8:=mo.mp (mf.mp hn).1;have d3:Z<(n:V):=ltL (sf2 Z) (by exact_mod_cast d8.1);have f0:(n:V)<=(1+e/4)*Z :=(by exact_mod_cast d8.2:(n:V)<=(⌊(1+e/4)*Z⌋₊:V)).trans (flL (by positivity));have m7:u+e/4<=l (n:V):=(by have:=lL c6 d3.le;rwa[lEx] at this)
   have m8:l (n:V)<=u+(3/4:V)*e:=by
    have h1:(1+e/4)*Z<=Ex (u+(3/4:V)*e):=by
     have n5:1+e/4<=Ex (e/4):=by linarith[Real.add_one_le_exp (e/4)]
     calc
      (1+e/4)*Z<=Ex (e/4)*Ex (u+e/4):=by gcongr
      _=Ex (u+e/2):=by rw[<-eAd];congr 1;ring
      _<=Ex (u+(3/4:V)*e):=eLe.mpr (by linarith)
    have:=lL (lt_trans c6 d3) (f0.trans h1);rwa[lEx] at this
   have f4:-(3/4:V)<=(u-l (n:V))/e:=(by rw[lDv h7];linarith);have f5:(u-l (n:V))/e<=-(1/4:V):=(by rw[dLv h7];linarith);have p5:1<=q3 ((u-l (n:V))/e):=wz f4 f5;have m6:(n:V)<=2*Z:=f0.trans (by nlinarith)
   calc
    1/(2*Z*e)=(1/(2*Z))*((1/e)*1):=by ring
    _<=(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)):=by gcongr;exact lt_trans c6 d3
  calc
   o/8=(o*(e/4)*Z)*(1/(2*Z*e)):=by field_simp[c6.ne',h7.ne'];ring
   _<=(JJ.card:V)*(1/(2*Z*e)):=by gcongr;exact g3 Z f1 f6
   _=∑ _n∈JJ,(1/(2*Z*e)):=by simp
   _<=∑ n∈JJ,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)):=sls f7
   _<=h9 u:=ssn g4 fun _ _ _ =>
      mNn (by positivity) (mNn (by positivity) (qw _))
 have a2:Ig m:=by
  refine MeasureTheory.integrable_finsetSum h0 fun n _=>?_;have h1:Ig (fun u:V=>q3 ((u-l (n:V))/e)):=(by have n2:Ig (fun u:V=>q3 (e⁻¹*u)) :=c7.comp_mul_left' (iNz h7.ne');have f9:=n2.comp_sub_right (l (n:V));refine f9.congr (eF fun u=>?_);dsimp only;rw[div_eq_inv_mul]);have h2:=(h1.const_mul (1/e)).const_mul (1/(n:V));exact h2
 have k4:∫ u:V,m u<=o^2/100000:=by
  have g8:∀ n∈h0,∫ u:V,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)) =1/(n:V):=by
   intro n _;rw[iM,iM];have f9:∫ u:V,q3 ((u-l (n:V))/e)=∫ u:V,q3 (e⁻¹*u):=(by have h:=MeasureTheory.integral_sub_right_eq_self (μ:=volume) (fun u:V=>q3 (e⁻¹*u)) (l (n:V));simpa[div_eq_inv_mul] using h);rw[f9,Measure.integral_comp_mul_left q3 (e⁻¹),inv_inv,aPs h7,smul_eq_mul,u3,mul_one,one_div_mul_cancel h7.ne',mul_one]
  have e2:h0⊆Io X (4*X):=by rw[c2];exact Finset.sdiff_subset.trans (fs _ _)
  calc
   ∫ u:V,m u
     = ∑ n∈h0,∫ u:V,(1/(n:V))*((1/e)*q3 ((u-l (n:V))/e)):=by
      refine iFs h0 fun n _=>?_
      have h1:Ig (fun u:V=>q3 ((u-l (n:V))/e)) :=((c7.comp_mul_left' (iNz h7.ne')).comp_sub_right (l (n:V))).congr
        (eF fun u=>by dsimp only;rw[div_eq_inv_mul])
      exact (h1.const_mul (1/e)).const_mul (1/(n:V))
   _=∑ n∈h0,(1:V)/(n:V):=sc rfl g8
   _<=∑ _n∈h0,(1:V)/(X:V):=sls fun n hn =>
      oD c1 (by exact_mod_cast (mo.mp (e2 hn)).1.le)
   _=(h0.card:V)/(X:V):=by simp[dMi]
   _<=((o^2/100000)*(X:V))/(X:V):=by gcongr
   _=o^2/100000:=by field_simp[c1.ne']
 let h8:V->V:=fun u=>‖∑ n∈S,((n:I)⁻¹) *((((1/r)*q3 ((u-l (n:V))/r):V):I) -
    (((1/e)*q3 ((u-l (n:V))/e):V):I))‖^2
 have d6:∀ u:V,h8 u=(A1 u-A2 u)^2:=by
  intro u
  have e1:(∑ n∈S,((n:I)⁻¹) *((((1/r)*q3 ((u-l (n:V))/r):V):I) -
     (((1/e)*q3 ((u-l (n:V))/e):V):I)))=((A1 u-A2 u:V):I):=by
   dsimp only[A1,A2];rw[<-sS,Complex.ofReal_sum];refine sc rfl fun n _=>?_;push_cast;ring
  dsimp only[h8];rw[e1,cR,rNa,sq_abs]
 let h5:V->V:=fun u=>(16/o)*m u+(256/o^2)*h8 u
 have e6:∀ u,0<=h5 u:=fun u =>
  add_nonneg (mNn (by positivity) (c8 u)) (mNn (by positivity) (sq0 _))
 have c3:Ig h5:=(a2.const_mul _).add (d1.const_mul _)
 have f8:∀ z∈h6,∀ u∈SO (l (z:V)) (l ((z+1:J):V)),1<=h5 u:=by
  intro z hz u hu;have g9:=mi.mp (mf.mp hz).1;have g1:=(mf.mp hz).2
  have c5:(0:V)<(z:V):=by exact_mod_cast (by omega:0<z)
  have g6:u∈SI (l (X:V)) (l (3*(X:V))):=by
   refine⟨(lL c1 (by exact_mod_cast g9.1)).trans hu.1.le,hu.2.trans ?_⟩;refine lL (by positivity) ?_
   have:z+1<=3*X:=by omega
   exact_mod_cast this
  have e8:A1 u=0:=by
   refine sZ fun n hn=>?_;have e9:q4 y n:=(mf.mp (e0 hn)).2;have d9:(0:V)<(n:V):=(by exact_mod_cast e9.1)
   have e5:(u-l (n:V))/r<=-1\/0<=(u-l (n:V))/r:=by
    by_contra hnot;push Not at hnot
    have k7:u<l (n:V):=(by have:=(div_lt_iff₀ a1).mp hnot.2;linarith);have p0:l (n:V)<u+r:=(by have:=(lt_div_iff₀ a1).mp hnot.1;linarith);have m9:z<n:=(by have h1:l (z:V)<l (n:V):=lt_trans hu.1 k7;exact_mod_cast ((Real.log_lt_log_iff c5 d9).mp h1))
    have e3:n<=z+h:=by
     have n7:(n:V)<((z+1:J):V)*Ex r:=by
      have h1:l (n:V)<l (((z+1:J):V)*Ex r):=by rw[lMl (by positivity) (eP _).ne',lEx];linarith[hu.2]
      exact (Real.log_lt_log_iff d9 (by positivity)).mp h1
     have f3:Ex r<=1+2*r:=by have hb:=Real.exp_bound (x:=r) (by rw[aPs a1];linarith) (n:=1) (by norm_num);simp only[Finset.sum_range_one,pow_zero,Nat.factorial_zero,c1n,div_one,pow_one,Nat.factorial_one,mul_one,aPs a1] at hb;norm_num at hb;linarith[(abs_le.mp hb).2]
     have n6:((z+1:J):V)<=3*(X:V):=by exact_mod_cast (by omega:z+1<=3*X)
     have h2:((z+1:J):V)*Ex r<=(z:V)+1+(3/8:V)*(h:V):=by
      calc
       ((z+1:J):V)*Ex r<=((z+1:J):V)*(1+2*r) :=mL f3 (by positivity)
       _=(z:V)+1+((z+1:J):V)*(2*r):=by push_cast;ring
       _<=(z:V)+1+(3*(X:V))*(2*((h:V)/(16*(X:V)))):=by rw[<-d0];gcongr
       _=(z:V)+1+(3/8:V)*(h:V):=by field_simp[c1.ne'];ring
     have p4:(4:V)<=(h:V):=(by exact_mod_cast hh);have k6:(n:V)<((z+h:J):V):=(by push_cast;linarith);exact_mod_cast k6.le
    exact g1 n (mo.mpr ⟨m9,e3⟩) e9
   rw[uc e5,mul_zero,mul_zero]
  have p1:=d7 u g6;have n4:=e4 u;have m5:o/8<=(h9 u-A2 u)+|A1 u-A2 u|:=(by rw[e8,zero_sub,aNg];linarith[le_abs_self (A2 u)]);dsimp only[h5]
  by_cases hcase:o/16<=h9 u-A2 u
  . have h1:1<=(16/o)*m u:=by
     rw[<-n4,mCm,mul_div_assoc',lDv d2];linarith
    linarith[show 0<=(256/o^2)*h8 u by positivity]
  . have h2:o/16<=|A1 u-A2 u|:=by linarith
    have p3:(o/16)^2<=h8 u:=by rw[d6 u,<-sq_abs (A1 u-A2 u)];exact pL (by positivity) h2 2
    have h3:1<=(256/o^2)*h8 u:=by
     have:(256/o^2)*(o/16)^2=1:=by field_simp[d2.ne'];ring
     nlinarith[show (0:V)<=256/o^2 by positivity]
    linarith[show 0<=(16/o)*m u by exact mNn (by positivity) (c8 u)]
 let Iz:J->Set V:=fun z=>SO (l (z:V)) (l ((z+1:J):V))
 have d4:Set.PairwiseDisjoint (h6:Set J) Iz:=by
  intro z1 n1 z2 n0 n3;dsimp only[Function.onFun,Iz];rw[Set.disjoint_left];intro u k1 k0
  have c4:(0:V)<(z1:V):=by exact_mod_cast (show 0<z1 by have:=(mi.mp (mf.mp n1).1).1;omega)
  have m4:(0:V)<(z2:V):=by exact_mod_cast (show 0<z2 by have:=(mi.mp (mf.mp n0).1).1;omega)
  rcases lt_or_gt_of_ne n3 with hlt | g0
  . have k2:l ((z1+1:J):V)<=l (z2:V) :=lL (by positivity) (by exact_mod_cast hlt);linarith[k1.2,k0.1]
  . have k2:l ((z2+1:J):V)<=l (z1:V) :=lL (by positivity) (by exact_mod_cast g0);linarith[k0.2,k1.1]
 have k8:∀ z∈h6,1/(3*(X:V))<=(volume (Iz z)).toReal:=by
  intro z hz;have g9:=mi.mp (mf.mp hz).1
  have c5:(0:V)<(z:V):=by exact_mod_cast (by omega:0<z)
  have c4:(0:V)<((z+1:J):V):=by positivity
  have f2:1/(3*(X:V))<=l ((z+1:J):V)-l (z:V):=by
   have h1:=lSb1 (dPs c5 c4);rw[lDv2 c5.ne' c4.ne'] at h1
   have h2:1-(z:V)/((z+1:J):V)=1/((z+1:J):V):=by push_cast;field_simp[show ((z:V)+1)≠0 by positivity];ring
   have h3:1/(3*(X:V))<=1/((z+1:J):V) :=oD c4 (by exact_mod_cast (by omega:z+1<=3*X));linarith
  dsimp only[Iz]
  rw[Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith[show (0:V)<=1/(3*(X:V)) by positivity])]
  exact f2
 have c9:(h6.card:V)*(1/(3*(X:V)))<=∫ u:V,h5 u:=by
  have h1:(h6.card:V)*(1/(3*(X:V)))<=∑ z∈h6,∫ u in Iz z,h5 u:=by
   calc
    (h6.card:V)*(1/(3*(X:V)))=∑ _z∈h6,(1/(3*(X:V))):=by simp
    _<=∑ z∈h6,∫ u in Iz z,h5 u:=by
       refine sls fun z hz=>?_;have m0:volume (Iz z)≠⊤:=(by dsimp only[Iz];rw[Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
       calc
        1/(3*(X:V))<=(volume (Iz z)).toReal*1:=by rw[mul_one];exact k8 z hz
        _=∫ _u in Iz z,(1:V):=by rw[MeasureTheory.setIntegral_const,smul_eq_mul];rfl
        _<=∫ u in Iz z,h5 u :=iS (integrableOn_const m0) c3.integrableOn
            measurableSet_Ioc (f8 z hz)
  have h2:∑ z∈h6,∫ u in Iz z,h5 u=∫ u in (⋃ z∈h6,Iz z),h5 u :=(MeasureTheory.integral_biUnion_finset h6 (fun _ _=>measurableSet_Ioc) d4
    (fun _ _=>c3.integrableOn)).symm
  have h3:∫ u in (⋃ z∈h6,Iz z),h5 u<=∫ u:V,h5 u :=MeasureTheory.setIntegral_le_integral c3 (eF e6);linarith
 have e7:∫ u:V,h5 u<=(2576/100000:V)*o:=by
  have m1:∫ u:V,h5 u=(16/o)*(∫ u:V,m u)+(256/o^2)*(∫ u:V,h8 u):=(by dsimp only[h5];rw[iAd (a2.const_mul _) (d1.const_mul _),iM,iM]);rw[m1]
  have h1:(16/o)*(∫ u:V,m u)<=(16/100000:V)*o:=by
   calc
    (16/o)*(∫ u:V,m u)<=(16/o)*(o^2/100000):=by gcongr
    _=(16/100000:V)*o:=by field_simp[d2.ne']
  have h2:(256/o^2)*(∫ u:V,h8 u)<=(2560/100000:V)*o:=by
   calc
    (256/o^2)*(∫ u:V,h8 u)<=(256/o^2)*(o^3/10000):=by gcongr
    _=(2560/100000:V)*o:=by field_simp[d2.ne'];ring
  linarith
 have n9:(h6.card:V)<=(3*(X:V))*((2576/100000:V)*o):=by have h1:(h6.card:V)*(1/(3*(X:V)))<=(2576/100000:V)*o:=c9.trans e7;rw[mul_one_div,dLv (by positivity:(0:V)<3*(X:V))] at h1;linarith
 nlinarith
lemma vq {P Q h:V} (hP:4<=P) (d1:P<=Q) (c5:0<h) (d2:h<=1/4) :
  let R:J->V:=fun r=>(1+h)^r*P
  let M:J:=⌈l (Q/P)/l (1+h)⌉₊+1
  R 0=P/\(∀ r,R (r+1)=(1+h)*R r)/\(∀ r,P<=R r) /\
  Q<=R M/\R M<=2*Q/\1<=M/\(M:V)<=2*l (Q/P)/h+2 /\
  (∀ p∈(Io ⌊R 0⌋₊ ⌊R M⌋₊).filter Pr,p.Prime/\R 0<(p:V)/\(p:V)<=R M):=by
 intro R M;have o:0<P:=(by linarith);have h9:1<1+h:=(by linarith);have e:0<l (1+h):=lP h9
 have h4:h/2<=l (1+h):=by
  have h1:=lSb1 (show 0<1/(1+h) by positivity)
  rw[lDv2 one_ne_zero (by linarith),l1,zero_sub] at h1
  have h2:1-1/(1+h)=h/(1+h):=by field_simp[show (1+h)≠0 by linarith];ring
  have h3:h/2<=h/(1+h):=dL c5.le (by linarith) (by linarith);linarith
 have c7:1<=Q/P:=(oLd o).mpr d1;have m:0<=l (Q/P):=lN c7;have d0:R 0=P:=(by simp[R])
 have h8:∀ r,R (r+1)=(1+h)*R r:=fun r=>by dsimp only[R];rw[pow_succ'];ring
 have h5:∀ r,P<=R r:=fun r=>by
  dsimp only[R];have h1:(1:V)<=(1+h)^r:=one_le_pow₀ (by linarith);nlinarith
 have a2:Q<=R M:=by
  dsimp only[R]
  have h1:l (Q/P)<=((M:J):V)*l (1+h):=by have c1:=lCl (l (Q/P)/l (1+h));have c9:(⌈l (Q/P)/l (1+h)⌉₊:V)<=(M:V):=(by dsimp only[M];push_cast;linarith);exact (dLv e).mp (c1.trans c9)
  have h0:=eLe.mpr h1;rw[eLg (by positivity),Real.exp_nat_mul,eLg (by linarith)] at h0;exact (dLv o).mp h0
 have a1:R M<=2*Q:=by
  dsimp only[R];have h6:(M:V)<l (Q/P)/l (1+h)+2:=(by have:=cl1 (div_nonneg m e.le);dsimp only[M];push_cast;linarith);have h7:(M:V)*l (1+h)<=l (Q/P)+2*l (1+h):=(by have:=mul_lt_mul_of_pos_right h6 e;rw[add_mul,dMc _ e.ne'] at this;exact this.le);have h0:=eLe.mpr h7
  rw[Real.exp_nat_mul,eLg (by linarith),eAd,eLg (by positivity),show Ex (2*l (1+h))=(1+h)^2 by rw[show (2:V)*l (1+h)=((2:J):V)*l (1+h) by norm_num,Real.exp_nat_mul,eLg (by linarith)]] at h0
  have c8:(1+h)^2<=2:=(by nlinarith);have c6:=mR (h0.trans (mL c8 (by positivity))) o.le
  calc
   (1+h)^M*P<=Q/P*2*P:=c6
   _=2*Q:=by field_simp[o.ne']
 have c3:(M:V)<=2*l (Q/P)/h+2:=by
  have h6:(M:V)<l (Q/P)/l (1+h)+2:=by have:=cl1 (div_nonneg m e.le);dsimp only[M];push_cast;linarith
  have d3:l (Q/P)/l (1+h)<=2*l (Q/P)/h:=by
   calc
    l (Q/P)/l (1+h)
      <= l (Q/P)/(h/2):=dL m (by positivity) h4
    _=2*l (Q/P)/h:=by ring
  linarith
 have c2:∀ p∈(Io ⌊R 0⌋₊ ⌊R M⌋₊).filter Pr,p.Prime/\R 0<(p:V)/\(p:V)<=R M:=by
  intro p hp;have c4:=mo.mp (mf.mp hp).1;refine⟨(mf.mp hp).2,?_,?_⟩
  . have h1:(⌊R 0⌋₊:V)+1<=(p:V):=by exact_mod_cast c4.1
    linarith[sf2 (R 0)]
  . exact (by exact_mod_cast c4.2:(p:V)<=(⌊R M⌋₊:V)).trans (flL (by linarith[h5 M]))
 exact⟨d0,h8,h5,a2,a1,by dsimp only[M];omega,c3,c2⟩
lemma ur {X M:J} {δ T h2:V} {R:J->V} {S o:Fs J}
  {H:J->Prop} [DecidablePred H]
  (hX:64<=X) (c4:0<δ) (c3:δ<=1/4)
  (d0:4<=R 0) (h5:∀ r,R (r+1)=(1+δ)*R r) (a1:R M<=(X:V)/4)
  (c8:0<T) (d2:T<=(X:V))
  (h9:S⊆Io X (4*X))
  (h4:∀ p∈o,p.Prime/\R 0<(p:V)/\(p:V)<=R M)
  (h3:∀ n∈S,∃ p∈o,p∣n)
  (c9:∀ p∈o,∀ m:J,1<=m->((p*m∈Io X (4*X)/\H m)<->p*m∈S))
  (h6:720*(20*δ+16/R 0+16/(X:V))<=h2) :
  let ω:J->J:=fun n=>(o.filter (·∣n)).card
  let Ir:J->Fs J:=fun r=>o.filter (fun p=>R r<(p:V)/\(p:V)<=R (r+1))
  let Dr:J->V->I:=fun r t=>∑ p∈Ir r,((p:I)⁻¹)*ep t p
  let Qr:J->V->I:=fun r t =>
   ∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,(if H m then (((ω m+1:J):I)⁻¹) else 0)*((m:I)⁻¹)*ep t m
  ∃ E:V->I,Ct E /\(∀ t:V,dirS S t=(∑ r∈Rg M,Dr r t*Qr r t)+E t) /\∫ t in (-T)..T,‖E t‖^2<=h2:=by
 intro ω Ir Dr Qr;obtain⟨e,c1,c2,c5⟩:=yg hX c4 c3 d0 h5 a1 h9 h4 h3 c9;let E:V->I:=fun t=>∑ n∈Io (X/2) (8*X),e n*((n:I)⁻¹)*ep t n
 refine⟨E,?_,fun t=>by have:=c1 t;dsimp only[dirS,E];linear_combination this,?_⟩
 . refine kS _ fun n _=>continuous_const.mul (cCe.comp
    ((continuous_const.mul cCo).mul kC))
 . have h8:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
   have d1:(X:V)/2<=((X/2:J):V)+1:=by
    have:X<=2*(X/2)+1:=by omega
    have:(X:V)<=2*((X/2:J):V)+1:=by exact_mod_cast this
    linarith
   have hm:=qu (A:=X/2) (B:=8*X) (T:=T) (a:=fun n=>e n*((n:I)⁻¹))
    (by omega) (by omega) c8
   set h:=(Io (X/2) (8*X)).filter (fun n=>e n≠0)
   have h7:∑ n∈Io (X/2) (8*X),‖e n*((n:I)⁻¹)‖^2 <=4*(h.card:V)/((X:V)^2):=by
    rw[<-sSb (fs (fun n=>e n≠0) (Io (X/2) (8*X)))]
    . calc
       ∑ n∈h,‖e n*((n:I)⁻¹)‖^2
         <= ∑ _n∈h,(4/((X:V)^2)):=sls fun n hn=>by
          have c7:=mo.mp (mf.mp hn).1
          have a2:(X:V)/2<=(n:V):=by have h1:((X/2:J):V)+1<=(n:V):=(by exact_mod_cast c7.1);linarith
          rw[nMl,nIv,cN,mPw,iPw,<-dMi]
          calc
           ‖e n‖^2/(n:V)^2<=1/((X:V)/2)^2 :=d0v (by positivity) (by nlinarith[c2 n,nNn (e n)]) (by positivity)
               (pL (by positivity) a2 2)
           _=4/((X:V)^2):=by ring
       _=4*(h.card:V)/((X:V)^2):=by simp;ring
    . intro n hn c6
      have h0:e n=0:=by
       by_contra hne;exact c6 (mf.mpr ⟨hn,hne⟩)
      simp[h0]
   have hB:20*(T+((8*X:J):V))<=180*(X:V):=by push_cast;linarith
   calc
    ∫ t in (-T)..T,‖E t‖^2
      <= 20*(T+((8*X:J):V))*∑ n∈Io (X/2) (8*X),‖e n*((n:I)⁻¹)‖^2:=hm
    _<=(180*(X:V))*(4*(h.card:V)/((X:V)^2)) :=mLm hB h7 (snn fun _ _=>sq0 _) (by positivity)
    _<=(180*(X:V))*(4*(20*δ*(X:V)+16*(X:V)/R 0+16)/((X:V)^2)):=by gcongr
    _=720*(20*δ+16/R 0+16/(X:V)):=by field_simp[h8.ne',(show R 0≠0 by linarith)];ring
    _<=h2:=h6
lemma vx {T1 T:V} {f:V->V} {E1 E2 E3:Set V}
  (a1:T1<=T) (h5:Ct f)
  (e:MS E1) (m:MS E2) (h9:MS E3) :
  let A:=SI T1 T
  let Set1:=A \ E1
  let Set2:=(A∩E1) \ E2
  let Set3:=(A∩E1∩E2) \ E3
  let SetU:=A∩E1∩E2∩E3
  MS Set1/\MS Set2/\MS Set3/\MS SetU /\
  ∫ t in T1..T,f t =(∫ t in Set1,f t)+(∫ t in Set2,f t)+(∫ t in Set3,f t)+(∫ t in SetU,f t):=by
 intro A Set1 Set2 Set3 SetU;have o:MS A:=measurableSet_Icc;have h1:MS Set1:=o.diff e;have h2:MS Set2:=(o.inter e).diff m;have h3:MS Set3:=((o.inter e).inter m).diff h9;have hU:MS SetU:=((o.inter e).inter m).inter h9;refine⟨h1,h2,h3,hU,?_⟩
 have h:∀ s:Set V,s⊆A->IO0 f s:=fun s hs =>
  h5.continuousOn.integrableOn_Icc.mono_set hs
 have a2:∫ t in T1..T,f t=∫ t in A,f t:=(by rw[iO a1];exact (MeasureTheory.integral_Icc_eq_integral_Ioc (μ:=volume) (f:=f)).symm);have h4:A=Set1∪(A∩E1):=(by ext t;simp only[sMu,sMs,sMn,Set1];tauto);have h8:Disjoint Set1 (A∩E1):=Set.disjoint_left.mpr fun t ht1 ht2=>ht1.2 ht2.2;have h0:A∩E1=Set2∪(A∩E1∩E2):=(by ext t;simp only[sMu,sMs,sMn,Set2];tauto);have h7:Disjoint Set2 (A∩E1∩E2):=Set.disjoint_left.mpr fun t ht1 ht2=>ht1.2 ht2.2;have r:A∩E1∩E2=Set3∪SetU:=(by ext t;simp only[sMu,sMs,sMn,Set3,SetU];tauto);have h6:Disjoint Set3 SetU:=Set.disjoint_left.mpr fun t ht1 ht2=>ht1.2 ht2.2
 rw[a2,h4,MeasureTheory.setIntegral_union h8 (o.inter e)
  (h Set1 sSs) (h (A∩E1) sIl)]
 rw[h0,MeasureTheory.setIntegral_union h7 ((o.inter e).inter m)
  (h Set2 (sSs.trans sIl))
  (h _ (sIl.trans sIl))]
 rw[r,MeasureTheory.setIntegral_union h6 hU
  (h Set3 (sSs.trans (sIl.trans sIl)))
  (h SetU (sIl.trans (sIl.trans sIl)))]
 ring
lemma uv {T1 T B1 B2:V} {A:Set V} {F G E:V->I} (c1:0<T1) (a1:T1<=T) (h4:MS A) (e:A⊆SI T1 T) (h3:Ct F) (h2:Ct G) (o:Ct E) (h5:∀ t:V,F t=G t+E t) (h9:∫ t in A,‖G t‖^2<=B1) (h7:∫ t in (-T)..T,‖E t‖^2<=B2) : ∫ t in A,‖F t‖^2<=2*B1+2*B2:=by
 have h6:A⊆SI (-T) T:=e.trans (sIs (by linarith) le_rfl)
 have h:∀ {f:V->V},Ct f->IO0 f A:=fun hf =>
  (hf.continuousOn.integrableOn_Icc (a:=-T) (b:=T)).mono_set h6
 have h8:∀ t:V,‖F t‖^2<=2*‖G t‖^2+2*‖E t‖^2:=fun t=>by
  rw[h5 t];have h1:=pL (nNn _) (nAd (G t) (E t)) 2;nlinarith only[h1,sq0 (‖G t‖ - ‖E t‖)]
 have a2:∫ t in A,‖E t‖^2<=B2:=by
  have h0:A⊆SO (-T) T:=fun t ht =>
   ⟨ltL (by linarith) (e ht).1,(e ht).2⟩
  have h1:∫ t in A,‖E t‖^2<=∫ t in SO (-T) T,‖E t‖^2 :=iMs
    (((o.norm).pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (eF fun _=>sq0 _) (eF h0)
  rw[<-iO (by linarith:-T<=T)] at h1;exact h1.trans h7
 have m:IO0 (fun t=>2*‖G t‖^2) A :=h (continuous_const.mul ((h2.norm).pow 2));have r:IO0 (fun t=>2*‖E t‖^2) A :=h (continuous_const.mul ((o.norm).pow 2))
 calc
  ∫ t in A,‖F t‖^2
    <= ∫ t in A,(2*‖G t‖^2+2*‖E t‖^2) :=iS (h ((h3.norm).pow 2))
      (m.add r) h4 fun t _=>h8 t
  _=2*(∫ t in A,‖G t‖^2)+2*(∫ t in A,‖E t‖^2):=by rw[iAd m r,iM,iM]
  _<=2*B1+2*B2:=by linarith
lemma vw {M1 M2:J} {P1 Q1 P2 Q2 h e:V} {R1 R2:J->V} (e0:4<=P1) (d6:P1<=Q1) (d4:2*Q1<=P2) (d5:P2<=Q2) (d8:0<h) (d7:h<e) (c5:∀ r1∈Rg M1,P1<=R1 r1) (c7:∀ r1∈Rg M1,R1 r1<=2*Q1) (a2:∀ r2∈Rg M2,P2<=R2 r2) (c2:∀ r2∈Rg M2,R2 r2<=2*Q2) (h6:16*l (2*Q2)/l P1<=P1^((e-h)/2)) : (M2:V)*∑ r2∈Rg M2,∑ r1∈Rg M1, 400000*(R2 r2)^(-2*(e-h))*(R1 r1)^(2*h) * (8*(⌈l (R2 r2)/l (R1 r1)⌉₊:V))^⌈l (R2 r2)/l (R1 r1)⌉₊ <= 400000*(M2:V)^2*(M1:V)*(2*Q1)^(2*h)*P2^(-(e-h)):=by
 have h4:0<P1:=(by linarith);have h0:0<l P1:=lP (by linarith);have a1:0<P2:=(by linarith)
 have c9:∀ r2∈Rg M2,∀ r1∈Rg M1,400000*(R2 r2)^(-2*(e-h))*(R1 r1)^(2*h) *(8*(⌈l (R2 r2)/l (R1 r1)⌉₊:V))^⌈l (R2 r2)/l (R1 r1)⌉₊ <=400000*(2*Q1)^(2*h)*P2^(-(e-h)):=by
  intro r2 h8 r1 h9;set k:J:=⌈l (R2 r2)/l (R1 r1)⌉₊;have h5:P1<=R1 r1:=c5 r1 h9;have c6:R1 r1<=2*Q1:=c7 r1 h9;have c3:P2<=R2 r2:=a2 r2 h8;have c1:R2 r2<=2*Q2:=c2 r2 h8;have r:0<R1 r1:=(by linarith);have o:0<R2 r2:=(by linarith);have h3:l P1<=l (R1 r1):=lL h4 h5;have m:0<l (R1 r1):=ltL h0 h3;have d2:1<=l (R2 r2)/l (R1 r1) :=(oLd m).mpr (lL r (by linarith))
  have d0:(k:V)<=2*l (R2 r2)/l (R1 r1):=by have h1:(k:V)<l (R2 r2)/l (R1 r1)+1 :=cl1 (by linarith);have h2:2*l (R2 r2)/l (R1 r1)=2*(l (R2 r2)/l (R1 r1)):=(by ring);linarith
  have c8:8*(k:V)<=(R1 r1)^((e-h)/2):=by
   have d1:l (R2 r2)<=l (2*Q2):=lL o c1
   calc
    8*(k:V)<=8*(2*l (R2 r2)/l (R1 r1)):=by linarith
    _=16*l (R2 r2)/l (R1 r1):=by ring
    _<=16*l (2*Q2)/l P1 :=d0v (mNn (by norm_num) (lN (by linarith))) (by linarith) h0 h3
    _<=P1^((e-h)/2):=h6
    _<=(R1 r1)^((e-h)/2):=rL h4.le h5 (by linarith)
  have d9:(8*(k:V))^k<=(R2 r2)^(e-h):=by
   calc
    (8*(k:V))^k<=((R1 r1)^((e-h)/2))^k :=pL (by positivity) c8 k
    _=(R1 r1)^((k:V)*((e-h)/2)):=by rw[<-rN,<-rM r.le,mCm]
    _<=(R2 r2)^(e-h):=by
       rw[rDf r,rDf o];refine eLe.mpr ?_;have d3:(k:V)*l (R1 r1)<=2*l (R2 r2):=(by have:=mR d0 m.le;rwa[dMc _ m.ne'] at this)
       nlinarith[show 0<e-h by linarith]
  have h7:(R2 r2)^(-2*(e-h))*(8*(k:V))^k<=P2^(-(e-h)):=by
   calc
    (R2 r2)^(-2*(e-h))*(8*(k:V))^k
      <= (R2 r2)^(-2*(e-h))*(R2 r2)^(e-h):=by gcongr
    _=(R2 r2)^(-(e-h)):=by rw[<-rA o];congr 1;ring
    _<=P2^(-(e-h)):=rP a1 c3 (by linarith)
  have c4:(R1 r1)^(2*h)<=(2*Q1)^(2*h) :=rL r.le c6 (by linarith)
  calc
   400000*(R2 r2)^(-2*(e-h))*(R1 r1)^(2*h)*(8*(k:V))^k
     = 400000*(R1 r1)^(2*h)*((R2 r2)^(-2*(e-h))*(8*(k:V))^k):=by ring
   _<=400000*(2*Q1)^(2*h)*P2^(-(e-h)) :=mLm (mL c4 (by norm_num)) h7
       (mNn (rNn o.le _) (by positivity))
       (mNn (by norm_num) (rNn (by linarith) _))
 calc
  (M2:V)*∑ r2∈Rg M2,∑ r1∈Rg M1,_
    <= (M2:V)*∑ r2∈Rg M2,∑ _r1∈Rg M1,(400000*(2*Q1)^(2*h)*P2^(-(e-h))) :=mL (sls fun r2 h8=>sls fun r1 h9=>c9 r2 h8 r1 h9)
      (cNn M2)
  _=400000*(M2:V)^2*(M1:V)*(2*Q1)^(2*h)*P2^(-(e-h)):=by simp;ring
lemma wg {X y:J} {e P1 Q1 P2 Q2 P3 Q3 m:V} {h:J}
  (hX:10000<=X) (e4:0<e) (g4:e<=1)
  (d4:12*(10:V)^15/e^3<=l (h:V)/24-1/4)
  (g6:100<=m)
  (h7:∀ a b:V,m<=a->64*a<=b ->l (l b/l a)/24-1/4 <=∑ p∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/(p:V))
  (h1:m<=P1/\64*P1<=Q1/\P1^h<=Q1/\Q1<=(X:V)^(1/4:V))
  (h2:m<=P2/\64*P2<=Q2/\P2^h<=Q2/\Q2<=(X:V)^(1/4:V))
  (h3:m<=P3/\64*P3<=Q3/\P3^h<=Q3/\Q3<=(X:V)^(1/4:V))
  (g2:144*(X:V)^(1/2:V)<=(e^3/(10:V)^15)*(X:V))
  {M1 M2 M3:J} {R1 R2 R3:J->V}
  (c6:R1 0=P1/\Q1<=R1 M1/\R1 M1<=2*Q1)
  (c5:R2 0=P2/\Q2<=R2 M2/\R2 M2<=2*Q2)
  (c4:R3 0=P3/\Q3<=R3 M3/\R3 M3<=2*Q3) :
  let P1set:=(Io ⌊R1 0⌋₊ ⌊R1 M1⌋₊).filter Pr
  let P2set:=(Io ⌊R2 0⌋₊ ⌊R2 M2⌋₊).filter Pr
  let P3set:=(Io ⌊R3 0⌋₊ ⌊R3 M3⌋₊).filter Pr
  let S_all:=(Io X (4*X)).filter (q4 y)
  let S:=S_all.filter (fun n=>(∃ p∈P1set,p∣n)/\(∃ p∈P2set,p∣n)/\(∃ p∈P3set,p∣n))
  (((S_all \ S).card:V)<=(e^3/(10:V)^15)*(X:V)):=by
 intro P1set P2set P3set S_all S
 have d1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have d2:(1:V)<=(X:V):=by exact_mod_cast (by omega:1<=X)
 have h9:∀ {P Q RM:V},m<=P->64*P<=Q->P^h<=Q->Q<=(X:V)^(1/4:V) ->Q<=RM->RM<=2*Q ->(((Io X (4*X)).filter (fun n =>
     ∀ p∈(Io ⌊P⌋₊ ⌊RM⌋₊).filter Pr,¬(p∣n))).card:V) <=
    ((1/3:V)*(e^3/(10:V)^15))*(X:V):=by
  intro P Q RM f4 k5 f5 k4 e9 g3;set c7:=(Io ⌊P⌋₊ ⌊RM⌋₊).filter Pr;set L:V:=∑ p∈c7,(1:V)/(p:V);have d3:0<P:=(by linarith);have h8:0<l P:=lP (by linarith);have c2:1<=⌊RM⌋₊:=lfl (by norm_num;linarith)
  have a2:12*(10:V)^15/e^3<=L:=by
   have g0:=h7 P RM f4 (by linarith);have c8:(h:V)<=l RM/l P:=(by rw[lDv h8];have e6:=lL (pPs d3 h) (f5.trans e9);rwa[lPw] at e6)
   have d9:(0:V)<(h:V):=by
    by_contra h0;push Not at h0
    have f7:h=0:=(by exact_mod_cast lAs h0 (cNn h));rw[f7,c0,Real.log_zero] at d4
    have:(0:V)<12*(10:V)^15/e^3:=by positivity
    linarith
   have e3:l (h:V)<=l (l RM/l P) :=lL d9 c8;linarith
  have h5:0<L:=ltL (by positivity) a2
  have d5:1<=L:=by
   have f0:e^3<=1:=by nlinarith[sq0 e]
   have h1:1<=12*(10:V)^15/e^3:=by rw[oLd (by positivity)];linarith
   linarith
  have c3:=w4 ⌊P⌋₊ ⌊RM⌋₊ X (4*X) (by omega) c2;dsimp only at c3
  have f8:((4*X-X:J):V)=3*(X:V):=by rw[show 4*X-X=3*X by omega,cMl,cOf]
  rw[f8] at c3;have d0:(⌊RM⌋₊:V)<=2*(X:V)^(1/4:V):=(flL (by linarith)).trans (by linarith);have f2:(X:V)^(1/4:V)<=(X:V)^(1/2:V) :=rE d2 (by norm_num);have c1:((X:V)^(1/4:V))^2=(X:V)^(1/2:V):=(by rw[<-rN,<-rM d1.le];norm_num)
  have f9:(⌊RM⌋₊:V)^2<=4*(X:V)^(1/2:V):=by
   calc
    (⌊RM⌋₊:V)^2<=(2*(X:V)^(1/4:V))^2:=pL (cNn _) d0 2
    _=4*((X:V)^(1/4:V))^2:=by ring
    _=4*(X:V)^(1/2:V):=by rw[c1]
  have g1:(((Io X (4*X)).filter (fun n=>∀ p∈c7,¬(p∣n))).card:V) <=3*(X:V)/L+2*(⌊RM⌋₊:V)/L+2*(⌊RM⌋₊:V)^2/L^2:=by have h1:(3*(X:V)/L+2*(⌊RM⌋₊:V)/L+2*(⌊RM⌋₊:V)^2/L^2)*L^2 =3*(X:V)*L+2*(⌊RM⌋₊:V)*L+2*(⌊RM⌋₊:V)^2:=(by field_simp[h5.ne']);exact le_of_mul_le_mul_right (by rw[h1];exact c3) (sqP h5)
  have g9:3*(X:V)/L<=(1/4:V)*(e^3/(10:V)^15)*(X:V):=by rw[dLv h5];have g5:=mL a2 (by positivity:(0:V)<=(1/4:V)*(e^3/(10:V)^15)*(X:V));have k0:(1/4:V)*(e^3/(10:V)^15)*(X:V)*(12*(10:V)^15/e^3)=3*(X:V):=(by field_simp[e4.ne'];norm_num);linarith
  have g8:2*(⌊RM⌋₊:V)/L<=4*(X:V)^(1/2:V):=by
   calc
    2*(⌊RM⌋₊:V)/L<=2*(⌊RM⌋₊:V)/1:=dL (by positivity) zero_lt_one d5
    _=2*(⌊RM⌋₊:V):=div_one _
    _<=4*(X:V)^(1/2:V):=by linarith
  have g7:2*(⌊RM⌋₊:V)^2/L^2<=8*(X:V)^(1/2:V):=by
   have f6:1<=L^2:=by nlinarith
   calc
    2*(⌊RM⌋₊:V)^2/L^2<=2*(⌊RM⌋₊:V)^2/1:=dL (by positivity) zero_lt_one f6
    _=2*(⌊RM⌋₊:V)^2:=div_one _
    _<=8*(X:V)^(1/2:V):=by linarith
  linarith
 set r:=(Io X (4*X)).filter (fun n=>∀ p∈P1set,¬(p∣n));set o:=(Io X (4*X)).filter (fun n=>∀ p∈P2set,¬(p∣n));set B3:=(Io X (4*X)).filter (fun n=>∀ p∈P3set,¬(p∣n))
 have e5:S_all \ S⊆r∪o∪B3:=by
  intro n hn;have h6:n∈S_all:=(mSd.mp hn).1;have c9:n∉S:=(mSd.mp hn).2;have h4:n∈Io X (4*X):=(mf.mp h6).1;have a1:¬((∃ p∈P1set,p∣n)/\(∃ p∈P2set,p∣n)/\(∃ p∈P3set,p∣n)):=(by intro f3;exact c9 (mf.mpr ⟨h6,f3⟩));simp only[mUn,r,o,B3,mf];push Not at a1
  by_cases h1e:∃ p∈P1set,p∣n
  . by_cases h2e:∃ p∈P2set,p∣n
    . right;exact⟨h4,a1 h1e h2e⟩
    . left;right;push Not at h2e;exact⟨h4,h2e⟩
  . left;left;push Not at h1e;exact⟨h4,h1e⟩
 have f1:((S_all \ S).card:V)<=(r.card:V)+(o.card:V)+(B3.card:V):=by have e8:(S_all \ S).card<=(r∪o∪B3).card:=cl e5;have e7:(r∪o∪B3).card<=r.card+o.card+B3.card :=(cUn (r∪o) B3).trans (Nat.add_le_add_right (cUn r o) _);exact_mod_cast (e8.trans e7)
 have k3:(r.card:V)<=((1/3:V)*(e^3/(10:V)^15))*(X:V):=by
  have d8:P1set=(Io ⌊P1⌋₊ ⌊R1 M1⌋₊).filter Pr:=by dsimp only[P1set];rw[c6.1]
  have e2:r=(Io X (4*X)).filter (fun n =>
    ∀ p∈(Io ⌊P1⌋₊ ⌊R1 M1⌋₊).filter Pr,¬(p∣n)):=by ext n;simp only[r,mf,d8]
  rw[e2];exact h9 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 c6.2.1 c6.2.2
 have k2:(o.card:V)<=((1/3:V)*(e^3/(10:V)^15))*(X:V):=by
  have d7:P2set=(Io ⌊P2⌋₊ ⌊R2 M2⌋₊).filter Pr:=by dsimp only[P2set];rw[c5.1]
  have e1:o=(Io X (4*X)).filter (fun n =>
    ∀ p∈(Io ⌊P2⌋₊ ⌊R2 M2⌋₊).filter Pr,¬(p∣n)):=by ext n;simp only[o,mf,d7]
  rw[e1];exact h9 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 c5.2.1 c5.2.2
 have k1:(B3.card:V)<=((1/3:V)*(e^3/(10:V)^15))*(X:V):=by
  have d6:P3set=(Io ⌊P3⌋₊ ⌊R3 M3⌋₊).filter Pr:=by dsimp only[P3set];rw[c4.1]
  have e0:B3=(Io X (4*X)).filter (fun n =>
    ∀ p∈(Io ⌊P3⌋₊ ⌊R3 M3⌋₊).filter Pr,¬(p∣n)):=by ext n;simp only[B3,mf,d6]
  rw[e0];exact h9 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 c4.2.1 c4.2.2
 linarith
private lemma qe {a:V} (h:0<a) (C:V) : ∃ T0:V,1<=T0/\∀ t:V,T0<=t->C<=t^a:=by set M:=max C 1;have m:1<=M:=mxR _ _;have o:0<M:=(by linarith);refine⟨M^(1/a),Real.one_le_rpow m (by positivity),fun t ht=>?_⟩;have e:=rL (by positivity) ht h.le;rw[<-rM o.le,one_div_mul_cancel h.ne',rp1] at e;exact (mxL C 1).trans e
private lemma qd {A a b:V} (_hA:0<=A) (r:a<b) : ∃ e:V,1<=e/\∀ t:V,e<=t->A*t^a<=t^b:=by
 obtain⟨e,o,m⟩:=qe (show 0<b-a by linarith) A
 refine⟨e,o,fun t ht=>?_⟩;have h:0<t:=(by linarith)
 calc
  A*t^a<=t^(b-a)*t^a:=mR (m t ht) (by positivity)
  _=t^b:=by rw[<-rA h,sub_add_cancel]
private lemma ux {A a:V} (hA:0<=A) (ha:0<a) : ∃ e:V,1<=e/\∀ t:V,e<=t->A*l t<=t^a:=by
 obtain⟨e,h0,r⟩:=qd (A:=A*(2/a)) (a:=a/2) (b:=a)
  (by positivity) (by linarith)
 refine⟨e,h0,fun t ht=>?_⟩;have h:0<t:=(by linarith)
 have m:l t<=(2/a)*t^(a/2):=by
  have h1:=lSb1 (rp0 h (a/2));rw[lRp h] at h1;have h2:(a/2)*l t<=t^(a/2):=(by linarith)
  have o:=mL h2 (show (0:V)<=2/a by positivity)
  rw[<-mAs,show (2/a)*(a/2)=1 by field_simp[ha.ne'],one_mul] at o
  exact o
 calc
  A*l t<=A*((2/a)*t^(a/2)):=mL m hA
  _=(A*(2/a))*t^(a/2):=by ring
  _<=t^a:=r t ht
private lemma u9 {A B c ε:V} (hA:0<=A) (hc:0<c) (h0:0<ε) : ∃ T0:V,1<=T0/\∀ t:V,T0<=t->A*t^B*Ex (-c*t)<=ε:=by
 set n:J:=⌈max B 0⌉₊+1;have h5:1<=n:=(by dsimp only[n];omega);have h6:B+1<=(n:V):=(by have h1:max B 0<=(⌈max B 0⌉₊:V):=lCl _;have h2:B<=max B 0:=mxL _ _;dsimp only[n];push_cast;linarith);set m:V:=A*(n.factorial:V)/c^n;refine⟨max 1 (m/ε),mxL _ _,fun t ht=>?_⟩;have h4:1<=t:=(mxL _ _).trans ht;have h:0<t:=(by linarith);have o:(c*t)^n/(n.factorial:V)<=Ex (c*t) :=Real.pow_div_factorial_le_exp (c*t) (by positivity) n;have r:(0:V)<(n.factorial:V):=(by exact_mod_cast Nat.factorial_pos n)
 have e:Ex (-c*t)<=(n.factorial:V)/((c*t)^n):=by
  rw[neg_mul,eNg]
  calc
   (Ex (c*t))⁻¹<=((c*t)^n/(n.factorial:V))⁻¹ :=iAn (by positivity) o
   _=(n.factorial:V)/(c*t)^n:=inv_div _ _
 have h3:t^B/(t^n)<=1/t:=by rw[<-rN t n,<-rSb h,oDv,<-Real.rpow_neg_one t];exact rE h4 (by linarith)
 calc
  A*t^B*Ex (-c*t)
    <= A*t^B*((n.factorial:V)/(c*t)^n) :=mL e (by positivity)
  _=m*(t^B/t^n):=by dsimp only[m];rw[mPw];ring
  _<=m*(1/t):=mL h3 (by positivity)
  _=m/t:=by ring
  _<=ε:=by rw[dLv h];have h2:m/ε<=t:=(mxR _ _).trans ht;linarith[(dLv h0).mp h2]
private lemma q6 {P:V->Prop} (h:∃ T0:V,∀ t:V,T0<=t->P t) : ∀ᶠ X:J in aT,P (X:V):=by
 rcases h with ⟨T0,hT0⟩
 rw[eAt]
 exact⟨⌈max T0 0⌉₊,fun X hX=>hT0 (X:V) ((mxL T0 0).trans
  ((lCl _).trans (by exact_mod_cast hX)))⟩
private lemma q8 {P:V->Prop} (h:∃ T0:V,∀ t:V,T0<=t->P t) : ∀ᶠ X:J in aT,P (l (X:V)):=by
 rcases h with ⟨T0,hT0⟩
 rw[eAt];refine⟨⌈Ex (max T0 1)⌉₊+1,fun X hX=>hT0 (l (X:V)) ?_⟩
 have e:Ex (max T0 1)<=(X:V) :=(lCl _).trans (by exact_mod_cast (show ⌈Ex (max T0 1)⌉₊<=X by omega))
 have m:=lL (eP _) e;rw[lEx] at m;exact (mxL T0 1).trans m
structure ut where
 d:J
 a0:J
 a3:J
 a4:J
 a5:J
 a6:J
 a7:J
 ρ:V
 ε0:V
 Y0:V
 a8:V
 a9:V
 T1:V
 δ2:V
 W0:V
 δB:V
 a10:V
 a11:V
 a12:V
 a13:V
 α1:V
 α2:V
 α3:V
 β1:V
 δ_geo:V
structure v6 (p:ut) (X:J):Prop where
 b0:10000<=X
 b1:4<=⌊Sq (p.ε0*l (X:V))⌋₊
 hδ1_le_δ2:(⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V))<=p.δ2
 b2:max p.Y0 (1024/p.δ2^2)<=(X:V)^((2:V)/(p.d:V))
 hX_δ2:16/p.δ2<=(X:V)
 b3:4*(X:V)^(1/(4*(p.d:V)))<=(X:V)^((2:V)/(p.d:V))
 b4:p.T1<=p.W0/((⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V)))
 b5:(p.W0/((⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V)))) *(2*((l (X:V))^(1/(4*(p.a0:V))))^p.a0)<=(X:V)
 b6:p.a8<=(l (X:V))^(1/(4*(p.a0:V)))
 b7:64*(l (X:V))^(1/(4*(p.a0:V))) <=((l (X:V))^(1/(4*(p.a0:V))))^p.a0
 b8:2*((l (X:V))^(1/(4*(p.a0:V))))^p.a0 <=Ex (((l (X:V))^(1/(4*(p.a0:V))))^p.β1)
 b9:2*(Ex (((l (X:V))^(1/(4*(p.a0:V))))^p.β1))^p.a0 <=(X:V)^(1/(4*(p.a3:V)))
 b10:2*((X:V)^(1/(4*(p.a3:V))))^p.a0<=(X:V)^(1/4:V)
 b11:144*(X:V)^(1/2:V)<=(p.ρ^3/(10:V)^15)*(X:V)
 b12:720*(20*p.δ_geo+16/((l (X:V))^(1/(4*(p.a0:V))))+16/(X:V)) <=p.ρ^3/(10:V)^9
 b13:let P1:=(l (X:V))^(1/(4*(p.a0:V)))
  let Q1:=P1^p.a0
  6400*(2*l (Q1/P1)/p.δ_geo+2)^2*P1^(-2*p.α1)<=p.ρ^3/(10:V)^8
 b14:let P1:=(l (X:V))^(1/(4*(p.a0:V)))
  let Q2:=(Ex (P1^p.β1))^p.a0
  16*l (2*Q2)/l P1<=P1^((p.α2-p.α1)/2)
 b15:let P1:=(l (X:V))^(1/(4*(p.a0:V)))
  let Q1:=P1^p.a0
  let P2:=Ex (P1^p.β1)
  let Q2:=P2^p.a0
  400000*(2*l (Q2/P2)/p.δ_geo+2)^2*(2*l (Q1/P1)/p.δ_geo+2) *(2*Q1)^(2*p.α1)*P2^(-(p.α2-p.α1))<=p.ρ^3/(10:V)^8
 b16:let P1:=(l (X:V))^(1/(4*(p.a0:V)))
  let P2:=Ex (P1^p.β1)
  let Q3:=((X:V)^(1/(4*(p.a3:V))))^p.a0
  16*l (2*Q3)/l P2<=P2^((p.α3-p.α2)/2)
 b17:let P1:=(l (X:V))^(1/(4*(p.a0:V)))
  let P2:=Ex (P1^p.β1)
  let Q2:=P2^p.a0
  let P3:=(X:V)^(1/(4*(p.a3:V)))
  let Q3:=P3^p.a0
  400000*(2*l (Q3/P3)/p.δ_geo+2)^2*(2*l (Q2/P2)/p.δ_geo+2) *(2*Q2)^(2*p.α2)*P3^(-(p.α3-p.α2))<=p.ρ^3/(10:V)^8
 b18:let P3:=(X:V)^(1/(4*(p.a3:V)))
  let Q3:=P3^p.a0
  2*l (Q3/P3)/p.δ_geo+2<=l (X:V)/p.δ_geo
 b19:(p.a6:V)+4<=(X:V)^(1/12:V)/2
 b20:4*p.a12*((8*(p.a3:V))^(4*p.a3)) <=((X:V)^(1/12:V)/2)^(1/32768-2*p.α3)
 b21:(l (X:V)/p.δ_geo) *(52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4)<=(X:V)^(p.α3/3)
 b22:2*(X:V)<=((X:V)^(1/12:V)/2)^(25/2:V)
 b23:p.a5<=X/\p.a11*(X:V)^p.α3*(X:V)^(1-1/(8*(2:V)^(1:J)))<=(X:V)
 b24:2*(X:V)<=(X:V)^((1:V)+1/2)
 b25:(p.a7:V)+4<=(X:V)^p.δB/2
 b26:(X:V)<=((X:V)^p.δB/2)^((p.a4:V)+1/2)
 b27:Ex (16*(p.d:V))<=(X:V)
 b28:Ex (3/p.δB)<=(X:V)
 b29:(X:V)^p.α3*((10+2*p.a10)*p.a9)^2*(X:V)^(-2*p.a13) <=p.ρ^3/(10:V)^7
 b30:((X:V)+3)/((X:V)^2)<=p.ρ^3/(10:V)^7
private lemma zo (p:ut)
  (hd:2<=p.d) (d1:2<=p.a0) (f8:p.a3=p.d*p.a0)
  (f9:0<p.ρ) (c4:0<p.ε0) (g0:0<p.δ2) (m1:1<=p.W0)
  (g7:0<p.α3) (g9:p.α3<=1/100000)
  (k9:p.α2=(2/3:V)*p.α3) (m0:p.α1=(1/3:V)*p.α3)
  (k8:p.β1=(p.α2-p.α1)/8) :
  let P1f:J->V:=fun X=>(l (X:V))^(1/(4*(p.a0:V)))
  let Q1f:J->V:=fun X=>(P1f X)^p.a0
  let P2f:J->V:=fun X=>Ex ((P1f X)^p.β1)
  let Q2f:J->V:=fun X=>(P2f X)^p.a0
  let P3f:J->V:=fun X=>(X:V)^(1/(4*(p.a3:V)))
  let Q3f:J->V:=fun X=>(P3f X)^p.a0
  ∀ᶠ X:J in aT,(10000<=X/\25/p.ε0<=l (X:V)/\1<=l (X:V) /\max p.Y0 (1024/p.δ2^2)<=(X:V)^((2:V)/(p.d:V)) /\16/p.δ2<=(X:V) /\4*(X:V)^(1/(4*(p.d:V)))<=(X:V)^((2:V)/(p.d:V)) /\144*(X:V)^(1/2:V)<=(p.ρ^3/(10:V)^15)*(X:V)) /\((⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V))<=p.δ2 /\p.T1<=p.W0/((⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V))) /\(p.W0/((⌊Sq (p.ε0*l (X:V))⌋₊:V)/(16*(X:V))))*(2*Q1f X)<=(X:V) /\max p.a8 (Ex 1)<=P1f X/\64*P1f X<=Q1f X /\2*Q1f X<=P2f X/\2*Q2f X<=P3f X/\2*Q3f X<=(X:V)^(1/4:V)):=by
 intro P1f Q1f P2f Q2f P3f Q3f
 have c6:(0:V)<(p.d:V):=by exact_mod_cast (by omega:0<p.d)
 have c3:(0:V)<(p.a0:V):=by exact_mod_cast (by omega:0<p.a0)
 have d8:1<=p.a3:=(by rw[f8];nlinarith);have g8:(0:V)<(p.a3:V):=(by exact_mod_cast d8);have c9:0<p.β1:=(by linarith);set r:V:=p.β1/(4*(p.a0:V));have c1:0<r:=(by positivity)
 have d3:r<1:=by dsimp only[r];rw[dLt (by positivity)];have e:(2:V)<=(p.a0:V):=(by exact_mod_cast d1);linarith
 have f0:∀ X:J,2<=X->Q1f X=(l (X:V))^(1/4:V):=fun X hX=>by
  have hL:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));dsimp only[Q1f,P1f];rw[<-rN,<-rM hL.le];congr 1;field_simp[c3.ne']
 have e9:∀ X:J,1<=X->Q3f X=(X:V)^(1/(4*(p.d:V))):=fun X hX=>by
  have k3:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  dsimp only[Q3f,P3f];rw[<-rN,<-rM k3.le,f8,cMl];congr 1;field_simp[c6.ne',c3.ne']
 have h9:∀ X:J,2<=X->(P1f X)^p.β1=(l (X:V))^r:=fun X hX=>by
  have hL:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));dsimp only[P1f,r];rw[<-rM hL.le];congr 1;ring
 have d0:∀ᶠ X:J in aT,10000<=X/\25/p.ε0<=l (X:V)/\1<=l (X:V) /\max p.Y0 (1024/p.δ2^2)<=(X:V)^((2:V)/(p.d:V)) /\16/p.δ2<=(X:V) /\4*(X:V)^(1/(4*(p.d:V)))<=(X:V)^((2:V)/(p.d:V)) /\144*(X:V)^(1/2:V)<=(p.ρ^3/(10:V)^15)*(X:V):=by
  have e1:∀ᶠ X:J in atTop,10000<=X:=Filter.eventually_ge_atTop 10000;have e2:∀ᶠ X:J in atTop,max (25/p.ε0) 1<=l (X:V) :=q8 ⟨max (25/p.ε0) 1,fun _ ht=>ht⟩
  have e3:∀ᶠ X:J in atTop,max p.Y0 (1024/p.δ2^2)<=(X:V)^((2:V)/(p.d:V)):=by
   obtain⟨m,_,h⟩:=qe (show 0<(2:V)/(p.d:V) by positivity) (max p.Y0 (1024/p.δ2^2))
   exact q6 ⟨m,h⟩
  have e4:∀ᶠ X:J in atTop,16/p.δ2<=(X:V):=q6 ⟨16/p.δ2,fun _ ht=>ht⟩
  have e5:∀ᶠ X:J in atTop,4*(X:V)^(1/(4*(p.d:V)))<=(X:V)^((2:V)/(p.d:V)):=by
   obtain⟨m,_,h⟩:=qd (A:=4) (by norm_num:(0:V)<=4)
    (show 1/(4*(p.d:V))<(2:V)/(p.d:V) by rw[div_lt_div_iff₀ (by positivity) c6];linarith)
   exact q6 ⟨m,h⟩
  have e6:∀ᶠ X:J in atTop,144*(X:V)^(1/2:V)<=(p.ρ^3/(10:V)^15)*(X:V):=by
   obtain⟨m,_,h⟩:=qd (A:=144*(10:V)^15/p.ρ^3) (a:=1/2) (b:=1)
    (by positivity) (by norm_num)
   refine (q6 ⟨m,h⟩).mono fun X hX=>?_;rw[rp1] at hX
   have e:=mL hX (show (0:V)<=p.ρ^3/(10:V)^15 by positivity)
   have a1:p.ρ^3/(10:V)^15*(144*(10:V)^15/p.ρ^3*(X:V)^(1/2:V)) =144*(X:V)^(1/2:V):=(by field_simp[f9.ne']);linarith
  filter_upwards [e1,e2,e3,e4,e5,e6] with X e h2 h3 h4 h5 h6
  exact⟨e,(mxL _ _).trans h2,(mxR _ _).trans h2,h3,h4,h5,h6⟩
 have f1:∀ᶠ X:J in atTop,(max (Sq p.ε0/(16*p.δ2)) (max p.T1 0*Sq p.ε0/(16*p.W0)))*l (X:V) <=(X:V)^(1:V):=by
  obtain⟨m,_,h⟩:=ux
   (A:=max (Sq p.ε0/(16*p.δ2)) (max p.T1 0*Sq p.ε0/(16*p.W0)))
   (a:=1) (by positivity) zero_lt_one
  exact q6 ⟨m,h⟩
 have f7:∀ᶠ X:J in atTop,(64*p.W0/Sq p.ε0)*(l (X:V))^(1/4:V) <=(l (X:V))^(1/2:V):=by
  obtain⟨m,_,h⟩:=qd (A:=64*p.W0/Sq p.ε0)
   (a:=1/4) (b:=1/2) (by positivity) (by norm_num)
  exact q8 ⟨m,h⟩
 have e0:∀ᶠ X:J in atTop,max (max p.a8 (Ex 1)) 64<=P1f X:=by
  obtain⟨m,_,h⟩:=qe (show 0<1/(4*(p.a0:V)) by positivity)
   (max (max p.a8 (Ex 1)) 64)
  exact q8 ⟨m,h⟩
 have f3:∀ᶠ X:J in atTop,2*Q1f X<=P2f X:=by
  obtain⟨m,_,k0⟩:=u9 (A:=2) (B:=(p.a0:V)/p.β1) (c:=1) (ε:=1)
   (by norm_num) zero_lt_one zero_lt_one
  obtain⟨k7,_,k2⟩:=qe c1 m;refine (Filter.eventually_ge_atTop 2).and (q8 ⟨k7,k2⟩) |>.mono fun X ⟨hX2,ht⟩=>?_;have hL:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));have d7:0<P1f X:=rp0 hL _;have e:=k0 ((P1f X)^p.β1) ((h9 X hX2) ▸ ht);have c8:((P1f X)^p.β1)^((p.a0:V)/p.β1)=Q1f X:=(by dsimp only[Q1f];rw[<-rM d7.le,mDc _ c9.ne',rN]);rw[c8,neg_one_mul,eNg,mul_inv_le_iff₀ (eP _),one_mul] at e;exact e
 have f2:∀ᶠ X:J in atTop,2*Q2f X<=P3f X:=by
  obtain⟨m,_,e7⟩:=qd (A:=4*(p.a3:V)*((p.a0:V)+1)) (a:=r) (b:=1)
   (by positivity) d3
  have k6:∀ᶠ X:J in atTop,max m 1<=l (X:V):=q8 ⟨max m 1,fun _ ht=>ht⟩;refine (Filter.eventually_ge_atTop 2).and k6 |>.mono fun X ⟨hX2,hL⟩=>?_;have a2:1<=l (X:V):=(mxR _ _).trans hL;have f6:1<=(l (X:V))^r:=Real.one_le_rpow a2 c1.le;have e:=e7 (l (X:V)) ((mxL _ _).trans hL);rw[rp1] at e
  have f4:l 2<=1:=by linarith[lSb1 (by norm_num:(0:V)<2)]
  have h7:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  have d5:2*Q2f X=Ex (l 2+(p.a0:V)*(l (X:V))^r):=by dsimp only[Q2f,P2f];rw[eAd,eLg (by norm_num),<-Real.exp_nat_mul,h9 X hX2]
  have d6:P3f X=Ex ((1/(4*(p.a3:V)))*l (X:V)):=(by dsimp only[P3f];rw[rDf h7,mCm]);rw[d5,d6];refine eLe.mpr ?_;have h2:l 2+(p.a0:V)*(l (X:V))^r<=((p.a0:V)+1)*(l (X:V))^r:=(by nlinarith only[f4,f6])
  have h3:((p.a0:V)+1)*(l (X:V))^r<=(1/(4*(p.a3:V)))*l (X:V):=by rw[one_div_mul_eq_div,lDv (by positivity)];linarith only[e]
  exact h2.trans h3
 have d9:∀ᶠ X:J in atTop,2*Q3f X<=(X:V)^(1/4:V):=by
  have g4:1/(4*(p.d:V))<1/4:=by rw[div_lt_div_iff₀ (by positivity) (by norm_num)];have g6:(2:V)<=(p.d:V):=(by exact_mod_cast hd);linarith only[g6]
  obtain⟨m,_,e7⟩:=qd (A:=2) (by norm_num:(0:V)<=2) g4;refine (Filter.eventually_ge_atTop 1).and (q6 ⟨m,e7⟩) |>.mono fun X ⟨hX1,hX⟩=>?_;rw[e9 X hX1];exact hX
 filter_upwards [d0,f1,f7,e0,f3,f2,d9] with X hb hlx htq hp1 hq12 hq23 hq3
 have h7:(0:V)<(X:V):=by exact_mod_cast (show 0<X by omega)
 have a2:1<=l (X:V):=hb.2.2.1;have k5:25<=p.ε0*l (X:V):=(by have:=(dLv c4).mp hb.2.1;linarith only[this])
 have o:5<=Sq (p.ε0*l (X:V)):=by
  rw[show (5:V)=Sq 25 by rw[show (25:V)=5^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  exact sqL k5
 set h:=⌊Sq (p.ε0*l (X:V))⌋₊;have e8:(4:V)<=(h:V):=(by have:=sf1 (Sq (p.ε0*l (X:V)));linarith only[this,o]);have h0:(0:V)<(h:V):=(by linarith only[e8]);have h8:(h:V)<=Sq (p.ε0*l (X:V)):=flL (by positivity)
 have c2:Sq (p.ε0*l (X:V))<=Sq p.ε0*l (X:V):=by
  rw[sqM c4.le]
  have e:Sq (l (X:V))<=l (X:V):=by
   have k1:=Real.mul_self_sqrt (show 0<=l (X:V) by linarith only[a2])
   have g3:1<=Sq (l (X:V)):=(by rw[<-Real.sqrt_one];exact sqL a2);nlinarith only[k1,g3]
  exact mL e (sqN _)
 rw[rp1] at hlx
 have d2:(h:V)/(16*(X:V))<=p.δ2:=by
  rw[dLv (by positivity)];have e:(Sq p.ε0/(16*p.δ2))*l (X:V)<=(X:V) :=(mR (mxL _ _) (by linarith only[a2])).trans hlx
  have h2:=mL e (show (0:V)<=16*p.δ2 by positivity)
  have a1:16*p.δ2*(Sq p.ε0/(16*p.δ2)*l (X:V)) =Sq p.ε0*l (X:V):=(by field_simp[g0.ne']);linarith only[h2,a1,h8,c2]
 have f5:p.T1<=p.W0/((h:V)/(16*(X:V))):=by
  rw[div_div_eq_mul_div,lDv h0];have e:(max p.T1 0*Sq p.ε0/(16*p.W0))*l (X:V)<=(X:V) :=(mR (mxR _ _) (by linarith only[a2])).trans hlx
  have h2:=mL e (show (0:V)<=16*p.W0 by positivity)
  have a1:16*p.W0*(max p.T1 0*Sq p.ε0/(16*p.W0)*l (X:V)) =max p.T1 0*(Sq p.ε0*l (X:V)):=by field_simp[show p.W0≠0 by linarith]
  have h3:p.T1*(h:V)<=max p.T1 0*(Sq p.ε0*l (X:V)) :=mLm (mxL _ _) (h8.trans c2) h0.le (mxR _ _);linarith only[h2,a1,h3]
 have d4:(p.W0/((h:V)/(16*(X:V))))*(2*Q1f X)<=(X:V):=by
  rw[f0 X (by omega),div_div_eq_mul_div];have c5:(1/2:V)*(Sq p.ε0*(l (X:V))^(1/2:V))<=(h:V):=(by have e:Sq (p.ε0*l (X:V))-1<(h:V):=sf1 _;rw[sqM c4.le,Real.sqrt_eq_rpow (l (X:V))] at e o;linarith only[e,o]);have a1:p.W0*(16*(X:V))/(h:V)*(2*(l (X:V))^(1/4:V)) =(X:V)*(32*p.W0*(l (X:V))^(1/4:V)/(h:V)):=(by ring);rw[a1];refine mul_le_of_le_one_right h7.le ?_;rw[dL1 h0];have g1:0<Sq p.ε0:=sqP0.mpr c4
  have g2:=mL htq (show (0:V)<=(1/2:V)*Sq p.ε0 by positivity)
  have g5:(1/2:V)*Sq p.ε0*(64*p.W0/Sq p.ε0*(l (X:V))^(1/4:V)) =32*p.W0*(l (X:V))^(1/4:V):=(by field_simp[g1.ne'];ring);linarith only[g2,g5,c5]
 have k4:64*P1f X<=Q1f X:=by have c7:64<=P1f X:=(mxR _ _).trans hp1;dsimp only[Q1f];have c8:(P1f X)^2<=(P1f X)^p.a0:=pR (by linarith only[c7]) d1;nlinarith only[c7,c8]
 exact⟨hb,⟨d2,f5,d4,(mxL _ _).trans hp1,k4,hq12,hq23,hq3⟩⟩
private lemma zk (p:ut)
  (_hd:2<=p.d) (a2:2<=p.a0) (_hK3:p.a3=p.d*p.a0)
  (c3:0<p.ρ) (f3:0<p.α3) (f6:p.α3<=1/100000)
  (g9:p.α2=(2/3:V)*p.α3) (k0:p.α1=(1/3:V)*p.α3)
  (g8:p.β1=(p.α2-p.α1)/8)
  (h0:0<p.δ_geo) (a1:p.δ_geo<=p.ρ^3/(10:V)^14) :
  let P1f:J->V:=fun X=>(l (X:V))^(1/(4*(p.a0:V)))
  let Q1f:J->V:=fun X=>(P1f X)^p.a0
  let P2f:J->V:=fun X=>Ex ((P1f X)^p.β1)
  let Q2f:J->V:=fun X=>(P2f X)^p.a0
  ∀ᶠ X:J in aT,720*(20*p.δ_geo+16/P1f X+16/(X:V))<=p.ρ^3/(10:V)^9 /\6400*(2*l (Q1f X/P1f X)/p.δ_geo+2)^2*(P1f X)^(-2*p.α1)<=p.ρ^3/(10:V)^8 /\16*l (2*Q2f X)/l (P1f X)<=(P1f X)^((p.α2-p.α1)/2) /\400000*(2*l (Q2f X/P2f X)/p.δ_geo+2)^2*(2*l (Q1f X/P1f X)/p.δ_geo+2) *(2*Q1f X)^(2*p.α1)*(P2f X)^(-(p.α2-p.α1))<=p.ρ^3/(10:V)^8:=by
 intro P1f Q1f P2f Q2f
 have d0:(0:V)<(p.a0:V):=by exact_mod_cast (by omega:0<p.a0)
 have c4:0<p.α1:=(by linarith);have c2:0<p.α2-p.α1:=(by linarith);have h8:0<p.β1:=(by linarith);have c8:p.β1<(p.α2-p.α1)/2:=(by linarith);set γ:V:=p.β1/(4*(p.a0:V));have c7:0<γ:=(by positivity)
 have h9:∀ X:J,2<=X->(P1f X)^p.β1=(l (X:V))^γ:=fun X hX=>by
  have hL:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));dsimp only[P1f,γ];rw[<-rM hL.le];congr 1;ring
 have e6:∀ᶠ X:J in atTop,720*(20*p.δ_geo+16/P1f X+16/(X:V))<=p.ρ^3/(10:V)^9:=by
  set B:=720*16*(10:V)^10/p.ρ^3
  obtain⟨T0,_,h7⟩:=qe (show 0<1/(4*(p.a0:V)) by positivity) (max B 1)
  have e1:∀ᶠ X:J in atTop,max B 1<=P1f X:=q8 ⟨T0,h7⟩;have e2:∀ᶠ X:J in atTop,max B 1<=(X:V):=q6 ⟨max B 1,fun _ h=>h⟩
  filter_upwards [e1,e2] with X h1 h2
  have g7:0<B:=(by positivity);have e:0<P1f X:=ltL (by positivity) ((mxR _ _).trans h1);have d8:(0:V)<(X:V):=ltL (by positivity) ((mxR _ _).trans h2)
  have e4:720*(16/P1f X)<=p.ρ^3/(10:V)^10:=by
   rw[mul_div_assoc',dLv e]
   have d6:=mL ((mxL _ _).trans h1) (show (0:V)<=p.ρ^3/(10:V)^10 by positivity)
   have e8:p.ρ^3/(10:V)^10*B=720*16:=(by dsimp only[B];field_simp[c3.ne']);linarith
  have e3:720*(16/(X:V))<=p.ρ^3/(10:V)^10:=by
   rw[mul_div_assoc',dLv d8]
   have d6:=mL ((mxL _ _).trans h2) (show (0:V)<=p.ρ^3/(10:V)^10 by positivity)
   have e8:p.ρ^3/(10:V)^10*B=720*16:=(by dsimp only[B];field_simp[c3.ne']);linarith
  have d3:0<=p.ρ^3:=(by positivity);nlinarith only[a1,e4,e3,d3]
 have f2:∀ᶠ X:J in atTop,6400*(2*l (Q1f X/P1f X)/p.δ_geo+2)^2*(P1f X)^(-2*p.α1)<=p.ρ^3/(10:V)^8:=by
  obtain⟨T0,f9,f0⟩:=ux (A:=2*(p.a0:V)/p.δ_geo+2) (a:=p.α1/2)
   (by positivity) (by positivity)
  obtain⟨g4,_,e9⟩:=qe c4 (6400*(10:V)^8/p.ρ^3)
  obtain⟨TL,_,hL⟩:=qe (show 0<1/(4*(p.a0:V)) by positivity) (max (max T0 g4) (Ex 1))
  refine (q8 ⟨TL,hL⟩).mono fun X h7=>?_;have m:Ex 1<=P1f X:=(mxR _ _).trans h7;have e:0<P1f X:=ltL (eP 1) m;have r:1<=l (P1f X):=(by have:=lL (eP 1) m;rwa[lEx] at this);have g5:l (Q1f X/P1f X)<=(p.a0:V)*l (P1f X):=(by dsimp only[Q1f];rw[lDv2 (pPs e _).ne' e.ne',lPw];linarith)
  have f1:2*l (Q1f X/P1f X)/p.δ_geo+2<=(P1f X)^(p.α1/2):=by
   have h1:2*l (Q1f X/P1f X)/p.δ_geo+2 <=(2*(p.a0:V)/p.δ_geo+2)*l (P1f X):=by
    have h2:2*l (Q1f X/P1f X)/p.δ_geo<=(2*(p.a0:V)/p.δ_geo)*l (P1f X):=by
     calc
      2*l (Q1f X/P1f X)/p.δ_geo
        <= 2*((p.a0:V)*l (P1f X))/p.δ_geo:=dR (by linarith) h0.le
      _=(2*(p.a0:V)/p.δ_geo)*l (P1f X):=by ring
    linarith
   exact h1.trans (f0 (P1f X) ((mxL _ _).trans ((mxL _ _).trans h7)))
  have k3:(2*l (Q1f X/P1f X)/p.δ_geo+2)^2<=(P1f X)^p.α1:=by
   have d3:0<=2*l (Q1f X/P1f X)/p.δ_geo+2:=by
    have:0<=l (Q1f X/P1f X):=by
     dsimp only[Q1f];rw[lDv2 (pPs e _).ne' e.ne',lPw]
     have:(2:V)<=(p.a0:V):=by exact_mod_cast a2
     nlinarith
    positivity
   calc
    _<=((P1f X)^(p.α1/2))^2:=pL d3 f1 2
    _=(P1f X)^p.α1:=by rw[<-rN,<-rM e.le];congr 1;push_cast;ring
  have e5:6400*(10:V)^8/p.ρ^3<=(P1f X)^p.α1 :=e9 (P1f X) ((mxR _ _).trans ((mxL _ _).trans h7))
  calc
   6400*(2*l (Q1f X/P1f X)/p.δ_geo+2)^2*(P1f X)^(-2*p.α1)
     <= 6400*(P1f X)^p.α1*(P1f X)^(-2*p.α1):=by gcongr
   _=6400*(P1f X)^(-p.α1):=by rw[mAs,<-rA e];congr 2;ring
   _=6400/(P1f X)^p.α1:=by rw[Real.rpow_neg e.le,dMi]
   _<=p.ρ^3/(10:V)^8:=by
      rw[dLv (rp0 e _)]
      have d6:=mL e5 (show (0:V)<=p.ρ^3/(10:V)^8 by positivity)
      have e8:p.ρ^3/(10:V)^8*(6400*(10:V)^8/p.ρ^3)=6400:=(by field_simp[c3.ne']);linarith
 have e7:∀ᶠ X:J in atTop,16*l (2*Q2f X)/l (P1f X)<=(P1f X)^((p.α2-p.α1)/2):=by
  obtain⟨T0,_,f8⟩:=qd (A:=16*((p.a0:V)+1)) (a:=p.β1) (b:=(p.α2-p.α1)/2)
   (by positivity) c8
  obtain⟨TL,_,hL⟩:=qe (show 0<1/(4*(p.a0:V)) by positivity) (max T0 (Ex 1))
  refine (q8 ⟨TL,hL⟩).mono fun X h7=>?_;have m:Ex 1<=P1f X:=(mxR _ _).trans h7;have h6:1<=P1f X:=lTr (by linarith[Real.add_one_le_exp (1:V)]) m;have r:1<=l (P1f X):=(by have:=lL (eP 1) m;rwa[lEx] at this)
  have g6:l (2*Q2f X)<=((p.a0:V)+1)*(P1f X)^p.β1:=by
   dsimp only[Q2f,P2f];rw[lMl (by norm_num) (pPs (eP _) _).ne',lPw,lEx]
   have h1:l 2<=1:=by linarith[lSb1 (by norm_num:(0:V)<2)]
   have h2:1<=(P1f X)^p.β1:=Real.one_le_rpow h6 h8.le;nlinarith
  calc
   16*l (2*Q2f X)/l (P1f X)
     <= 16*l (2*Q2f X)/1:=dL
      (mNn (by norm_num) (lN (by
       dsimp only[Q2f,P2f];have:(1:V)<=Ex ((P1f X)^p.β1):=Real.one_le_exp (by positivity);have:(1:V)<=(Ex ((P1f X)^p.β1))^p.a0:=one_le_pow₀ this;linarith)))
      zero_lt_one r
   _=16*l (2*Q2f X):=div_one _
   _<=16*((p.a0:V)+1)*(P1f X)^p.β1:=by nlinarith
   _<=(P1f X)^((p.α2-p.α1)/2):=f8 (P1f X) ((mxL _ _).trans h7)
 have d2:∀ᶠ X:J in atTop,400000*(2*l (Q2f X/P2f X)/p.δ_geo+2)^2*(2*l (Q1f X/P1f X)/p.δ_geo+2) *(2*Q1f X)^(2*p.α1)*(P2f X)^(-(p.α2-p.α1))<=p.ρ^3/(10:V)^8:=by
  set d5:V:=400000*(2*(p.a0:V)/p.δ_geo+2)^3*(2:V)^(2*p.α1);set c6:V:=2+(1+2*p.α1*(p.a0:V))/p.β1
  obtain⟨T0,f9,f7⟩:=u9 (A:=d5) (B:=c6) (c:=p.α2-p.α1)
   (ε:=p.ρ^3/(10:V)^8) (by positivity) c2 (by positivity)
  obtain⟨g3,_,g1⟩:=qe c7 (max T0 1)
  obtain⟨g2,_,g0⟩:=qe (show 0<1/(4*(p.a0:V)) by positivity) (Ex 1)
  refine (Filter.eventually_ge_atTop 2).and ((q8 ⟨g3,g1⟩).and
   (q8 ⟨g2,g0⟩)) |>.mono fun X ⟨hX2,ht_ge,m⟩=>?_
  have e:0<P1f X:=ltL (eP 1) m;set t:V:=(P1f X)^p.β1;have c5:T0<=t:=(by dsimp only[t];rw[h9 X hX2];exact (mxL _ _).trans ht_ge);have d7:1<=t:=(by dsimp only[t];rw[h9 X hX2];exact (mxR _ _).trans ht_ge);have o:0<t:=(by linarith);have c1:P1f X=t^(1/p.β1):=(by dsimp only[t];rw[<-rM e.le,mul_one_div_cancel h8.ne',rp1])
  have f4:2*l (Q2f X/P2f X)/p.δ_geo+2<=(2*(p.a0:V)/p.δ_geo+2)*t:=by
   have h1:l (Q2f X/P2f X)<=(p.a0:V)*t:=by dsimp only[Q2f,P2f,t];rw[lDv2 (pPs (eP _) _).ne' (eP _).ne',lPw,lEx];linarith
   have h2:2*l (Q2f X/P2f X)/p.δ_geo<=(2*(p.a0:V)/p.δ_geo)*t:=by
    calc
     2*l (Q2f X/P2f X)/p.δ_geo
       <= 2*((p.a0:V)*t)/p.δ_geo:=dR (by linarith) h0.le
     _=(2*(p.a0:V)/p.δ_geo)*t:=by ring
   nlinarith only[h2,d7]
  have f5:2*l (Q1f X/P1f X)/p.δ_geo+2<=(2*(p.a0:V)/p.δ_geo+2)*t^(1/p.β1):=by
   have c9:l (P1f X)<=P1f X:=lTr (lSb1 e) (by linarith)
   have h1:l (Q1f X/P1f X)<=(p.a0:V)*P1f X:=by dsimp only[Q1f];rw[lDv2 (pPs e _).ne' e.ne',lPw];have h5:0<=l (P1f X):=lN (lTr (by linarith[Real.add_one_le_exp (1:V)]) m);nlinarith only[c9,h5,d0]
   have h2:2*l (Q1f X/P1f X)/p.δ_geo<=(2*(p.a0:V)/p.δ_geo)*P1f X:=by
    calc
     2*l (Q1f X/P1f X)/p.δ_geo
       <= 2*((p.a0:V)*P1f X)/p.δ_geo:=dR (by linarith) h0.le
     _=(2*(p.a0:V)/p.δ_geo)*P1f X:=by ring
   rw[<-c1];have h6:1<=P1f X:=lTr (by linarith[Real.add_one_le_exp (1:V)]) m;nlinarith only[h2,h6]
  have d1:(2*Q1f X)^(2*p.α1)=(2:V)^(2*p.α1)*t^(2*p.α1*(p.a0:V)/p.β1):=by rw[mRp (by norm_num) (by dsimp only[Q1f];positivity)];congr 1;dsimp only[Q1f];rw[c1,<-rN,<-rM o.le,<-rM o.le];congr 1;ring
  have d9:(P2f X)^(-(p.α2-p.α1))=Ex (-(p.α2-p.α1)*t):=by dsimp only[P2f,t];rw[rDf (eP _),lEx];ring_nf
  have k2:0<=2*l (Q2f X/P2f X)/p.δ_geo+2:=by
   have:0<=l (Q2f X/P2f X):=by dsimp only[Q2f,P2f];rw[lDv2 (pPs (eP _) _).ne' (eP _).ne',lPw,lEx];have d4:(2:V)<=(p.a0:V):=(by exact_mod_cast a2);nlinarith only[d4,o]
   positivity
  have k1:0<=2*l (Q1f X/P1f X)/p.δ_geo+2:=by
   have:0<=l (Q1f X/P1f X):=by dsimp only[Q1f];rw[lDv2 (pPs e _).ne' e.ne',lPw];have h5:0<=l (P1f X):=lN (lTr (by linarith[Real.add_one_le_exp (1:V)]) m);have d4:(2:V)<=(p.a0:V):=(by exact_mod_cast a2);nlinarith only[d4,h5]
   positivity
  calc
   400000*(2*l (Q2f X/P2f X)/p.δ_geo+2)^2*(2*l (Q1f X/P1f X)/p.δ_geo+2) *(2*Q1f X)^(2*p.α1)*(P2f X)^(-(p.α2-p.α1))
     <= 400000*((2*(p.a0:V)/p.δ_geo+2)*t)^2*((2*(p.a0:V)/p.δ_geo+2)*t^(1/p.β1)) *((2:V)^(2*p.α1)*t^(2*p.α1*(p.a0:V)/p.β1))*Ex (-(p.α2-p.α1)*t):=by rw[d1,d9];gcongr
   _=d5*t^c6*Ex (-(p.α2-p.α1)*t):=by
      have e0:t^2*t^(1/p.β1)*t^(2*p.α1*(p.a0:V)/p.β1)=t^c6:=(by rw[<-rN t 2,<-rA o,<-rA o];congr 1;dsimp only[c6];push_cast;ring);dsimp only[d5]
      calc
       400000*((2*(p.a0:V)/p.δ_geo+2)*t)^2*((2*(p.a0:V)/p.δ_geo+2)*t^(1/p.β1)) *((2:V)^(2*p.α1)*t^(2*p.α1*(p.a0:V)/p.β1))*Ex (-(p.α2-p.α1)*t)
         = (400000*(2*(p.a0:V)/p.δ_geo+2)^3*(2:V)^(2*p.α1)) *(t^2*t^(1/p.β1)*t^(2*p.α1*(p.a0:V)/p.β1))*Ex (-(p.α2-p.α1)*t):=by ring
       _=_:=by rw[e0]
   _<=p.ρ^3/(10:V)^8:=f7 t c5
 filter_upwards [e6,f2,e7,d2] with X h1 h2 h3 h4
 exact⟨h1,h2,h3,h4⟩
private lemma zj (p:ut)
  (hd:2<=p.d) (h8:2<=p.a0) (d9:p.a3=p.d*p.a0)
  (f5:0<p.ρ) (e6:0<p.α3) (f1:p.α3<=1/100000)
  (f7:p.α2=(2/3:V)*p.α3) (f8:p.α1=(1/3:V)*p.α3)
  (f6:p.β1=(p.α2-p.α1)/8) (h0:0<p.δ_geo) :
  let P1f:J->V:=fun X=>(l (X:V))^(1/(4*(p.a0:V)))
  let P2f:J->V:=fun X=>Ex ((P1f X)^p.β1)
  let Q2f:J->V:=fun X=>(P2f X)^p.a0
  let P3f:J->V:=fun X=>(X:V)^(1/(4*(p.a3:V)))
  let Q3f:J->V:=fun X=>(P3f X)^p.a0
  ∀ᶠ X:J in aT,16*l (2*Q3f X)/l (P2f X)<=(P2f X)^((p.α3-p.α2)/2) /\400000*(2*l (Q3f X/P3f X)/p.δ_geo+2)^2*(2*l (Q2f X/P2f X)/p.δ_geo+2) *(2*Q2f X)^(2*p.α2)*(P3f X)^(-(p.α3-p.α2))<=p.ρ^3/(10:V)^8:=by
 intro P1f P2f Q2f P3f Q3f
 have d2:(0:V)<(p.d:V):=by exact_mod_cast (by omega:0<p.d)
 have h7:(0:V)<(p.a0:V):=by exact_mod_cast (by omega:0<p.a0)
 have c6:1<=p.a3:=(by rw[d9];nlinarith);have f0:(0:V)<(p.a3:V):=(by exact_mod_cast c6);have e1:0<p.α3-p.α2:=(by linarith);have e5:0<p.β1:=(by linarith);set o:V:=p.β1/(4*(p.a0:V));have h3:0<o:=(by positivity)
 have h4:o<1:=by dsimp only[o];rw[dLt (by positivity)];have h1:(2:V)<=(p.a0:V):=(by exact_mod_cast h8);linarith
 have h9:∀ X:J,1<=X->Q3f X=(X:V)^(1/(4*(p.d:V))):=fun X hX=>by
  have f2:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  dsimp only[Q3f,P3f];rw[<-rN,<-rM f2.le,d9,cMl];congr 1;field_simp[d2.ne',h7.ne']
 have m:∀ X:J,2<=X->(P1f X)^p.β1=(l (X:V))^o:=fun X hX=>by
  have hL:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));dsimp only[P1f,o];rw[<-rM hL.le];congr 1;ring
 have d7:∀ᶠ X:J in atTop,16*l (2*Q3f X)/l (P2f X)<=(P2f X)^((p.α3-p.α2)/2):=by
  obtain⟨T0,_,c8⟩:=u9 (A:=32) (B:=1/o) (c:=(p.α3-p.α2)/2) (ε:=1)
   (by norm_num) (by positivity) zero_lt_one
  obtain⟨TL,_,hL⟩:=qe h3 (max T0 1);refine (Filter.eventually_ge_atTop 4).and (q8 ⟨TL,hL⟩) |>.mono fun X ⟨hX4,ht⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  have a1:0<l (X:V):=lP (by exact_mod_cast (by omega:1<X));set t:V:=(l (X:V))^o;have c2:T0<=t:=(mxL _ _).trans ht;have d0:1<=t:=(mxR _ _).trans ht;have f3:0<t:=(by linarith);have d4:l (X:V)=t^(1/o):=(by dsimp only[t];rw[<-rM a1.le,mul_one_div_cancel h3.ne',rp1])
  have d1:l (P2f X)=t:=by dsimp only[P2f,t];rw[lEx,m X (by omega)]
  have f4:l (2*Q3f X)<=2*l (X:V):=by
   rw[h9 X (by omega),lMl (by norm_num) (rp0 e _).ne',lRp e];have h1:l 2<=l (X:V):=lL (by norm_num) (by exact_mod_cast (by omega:2<=X));have c1:(2:V)<=(p.d:V):=(by exact_mod_cast hd)
   have h2:1/(4*(p.d:V))<=1:=by rw[dL1 (by positivity)];linarith only[c1]
   nlinarith only[h1,h2,a1]
  have h1:=c8 t c2;rw[neg_mul,eNg,mul_inv_le_iff₀ (eP _),one_mul] at h1
  have c5:(P2f X)^((p.α3-p.α2)/2)=Ex (((p.α3-p.α2)/2)*t):=by dsimp only[P2f,t];rw[rDf (eP _),lEx,m X (by omega),mCm]
  rw[d1,c5]
  calc
   16*l (2*Q3f X)/t<=16*(2*l (X:V))/1 :=d0v (by positivity) (by linarith) zero_lt_one d0
   _=32*t^(1/o):=by rw[div_one,d4];ring
   _<=Ex (((p.α3-p.α2)/2)*t):=h1
 have c7:∀ᶠ X:J in atTop,400000*(2*l (Q3f X/P3f X)/p.δ_geo+2)^2*(2*l (Q2f X/P2f X)/p.δ_geo+2) *(2*Q2f X)^(2*p.α2)*(P3f X)^(-(p.α3-p.α2))<=p.ρ^3/(10:V)^8:=by
  set c3:V:=(p.α3-p.α2)/(8*(p.a3:V));have r:0<c3:=(by positivity);have e7:0<p.α2:=(by linarith)
  obtain⟨T0,_,c9⟩:=qd (A:=2*p.α2*(p.a0:V)/c3) (a:=o) (b:=1)
   (by positivity) h4
  set A3:V:=400000*(2/p.δ_geo+2)^2*(2*(p.a0:V)/p.δ_geo+2)*(2:V)^(2*p.α2)
  obtain⟨e0,_,c8⟩:=u9 (A:=A3) (B:=3) (c:=c3) (ε:=p.ρ^3/(10:V)^8)
   (by positivity) r (by positivity)
  refine (Filter.eventually_ge_atTop 4).and (q8 ⟨max (max T0 e0) 1,fun _ h=>h⟩) |>.mono
   fun X ⟨hX4,hL_ge⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  have d8:1<=l (X:V):=(mxR _ _).trans hL_ge;have d6:T0<=l (X:V):=(mxL _ _).trans ((mxL _ _).trans hL_ge);have d5:e0<=l (X:V):=(mxR _ _).trans ((mxL _ _).trans hL_ge)
  have a2:(l (X:V))^o<=l (X:V):=by
   calc
    (l (X:V))^o<=(l (X:V))^(1:V):=rE d8 h4.le
    _=l (X:V):=rp1 _
  have e8:2*l (Q3f X/P3f X)/p.δ_geo+2<=(2/p.δ_geo+2)*l (X:V):=by
   have h1:l (Q3f X/P3f X)<=l (X:V):=by
    rw[h9 X (by omega)];dsimp only[P3f];rw[lDv2 (rp0 e _).ne' (rp0 e _).ne',lRp e,lRp e];have c1:(2:V)<=(p.d:V):=(by exact_mod_cast hd)
    have g1:1/(4*(p.d:V))<=1:=by rw[dL1 (by positivity)];linarith only[c1]
    nlinarith[show (0:V)<=1/(4*(p.a3:V))*l (X:V) by positivity]
   have h2:2*l (Q3f X/P3f X)/p.δ_geo<=(2/p.δ_geo)*l (X:V):=by rw[div_mul_eq_mul_div];exact dR (by linarith) h0.le
   nlinarith
  have e9:2*l (Q2f X/P2f X)/p.δ_geo+2<=(2*(p.a0:V)/p.δ_geo+2)*l (X:V):=by
   have h1:l (Q2f X/P2f X)<=(p.a0:V)*l (X:V):=by dsimp only[Q2f,P2f];rw[lDv2 (pPs (eP _) _).ne' (eP _).ne',lPw,lEx,m X (by omega)];have d3:0<=(l (X:V))^o:=(by positivity);nlinarith only[a2,h7,d3]
   have h2:2*l (Q2f X/P2f X)/p.δ_geo<=(2*(p.a0:V)/p.δ_geo)*l (X:V):=by
    calc
     2*l (Q2f X/P2f X)/p.δ_geo
       <= 2*((p.a0:V)*l (X:V))/p.δ_geo:=dR (by linarith) h0.le
     _=(2*(p.a0:V)/p.δ_geo)*l (X:V):=by ring
   nlinarith only[h2,d8]
  have e2:(2*Q2f X)^(2*p.α2)*(P3f X)^(-(p.α3-p.α2)) <=(2:V)^(2*p.α2)*Ex (-c3*l (X:V)):=by
   rw[mRp (by norm_num) (by dsimp only[Q2f,P2f];positivity),mAs];refine mL ?_ (by positivity)
   have e3:(Q2f X)^(2*p.α2)=Ex (2*p.α2*(p.a0:V)*(l (X:V))^o):=by dsimp only[Q2f,P2f];rw[rDf (pPs (eP _) _),lPw,lEx,m X (by omega)];ring_nf
   have e4:(P3f X)^(-(p.α3-p.α2))=Ex (-2*c3*l (X:V)):=(by dsimp only[P3f,c3];rw[<-rM e.le,rDf e];congr 1;ring);rw[e3,e4,<-eAd];refine eLe.mpr ?_;have h1:=c9 (l (X:V)) d6;rw[rp1] at h1;have h2:=mL h1 r.le;have g2:c3*(2*p.α2*(p.a0:V)/c3*(l (X:V))^o) =2*p.α2*(p.a0:V)*(l (X:V))^o:=(by field_simp[r.ne']);linarith
  have g0:0<=2*l (Q3f X/P3f X)/p.δ_geo+2:=by
   have:0<=l (Q3f X/P3f X):=by
    dsimp only[Q3f];rw[lDv2 (pPs (rp0 e _) _).ne'
     (rp0 e _).ne',lPw]
    have c4:1<=P3f X:=Real.one_le_rpow (by exact_mod_cast (by omega:1<=X)) (by positivity)
    have:(2:V)<=(p.a0:V):=by exact_mod_cast h8
    nlinarith[lN c4]
   positivity
  have f9:0<=2*l (Q2f X/P2f X)/p.δ_geo+2:=by
   have:0<=l (Q2f X/P2f X):=by
    dsimp only[Q2f,P2f];rw[lDv2 (pPs (eP _) _).ne' (eP _).ne',lPw,lEx]
    have:(2:V)<=(p.a0:V):=by exact_mod_cast h8
    nlinarith[rNn (show 0<=P1f X by positivity) p.β1]
   positivity
  calc
   400000*(2*l (Q3f X/P3f X)/p.δ_geo+2)^2*(2*l (Q2f X/P2f X)/p.δ_geo+2) *(2*Q2f X)^(2*p.α2)*(P3f X)^(-(p.α3-p.α2))
     = 400000*(2*l (Q3f X/P3f X)/p.δ_geo+2)^2*(2*l (Q2f X/P2f X)/p.δ_geo+2) *((2*Q2f X)^(2*p.α2)*(P3f X)^(-(p.α3-p.α2))):=by ring
   _<=400000*((2/p.δ_geo+2)*l (X:V))^2 *((2*(p.a0:V)/p.δ_geo+2)*l (X:V)) *((2:V)^(2*p.α2)*Ex (-c3*l (X:V))):=by gcongr
   _=A3*(l (X:V))^(3:V)*Ex (-c3*l (X:V)):=by rw[show (l (X:V))^(3:V)=(l (X:V))^(3:J) from rN _ 3];dsimp only[A3];ring
   _<=p.ρ^3/(10:V)^8:=c8 (l (X:V)) d5
 filter_upwards [d7,c7] with X h5 h6
 exact⟨h5,h6⟩
private lemma zn (p:ut)
 (hd:2<=p.d) (f0:2<=p.a0) (c8:p.a3=p.d*p.a0)
 (c1:0<p.ρ) (c2:0<p.δB) (e0:(2:V)/p.δB<=(p.a4:V))
 (f2:0<p.a9) (e9:0<p.a10) (c5:0<p.a11) (_hChm12:0<p.a12)
  (_hcvdc:0<p.a13) (d5:0<p.α3) (d7:p.α3<=1/100000)
  (c9:p.α3<=p.a13/10) (h0:0<p.δ_geo) :
  let P3f:J->V:=fun X=>(X:V)^(1/(4*(p.a3:V)))
  let Q3f:J->V:=fun X=>(P3f X)^p.a0
  ∀ᶠ X:J in aT,2*l (Q3f X/P3f X)/p.δ_geo+2<=l (X:V)/p.δ_geo /\(p.a6:V)+4<=(X:V)^(1/12:V)/2 /\4*p.a12*((8*(p.a3:V))^(4*p.a3)) <=((X:V)^(1/12:V)/2)^(1/32768-2*p.α3) /\(l (X:V)/p.δ_geo)*(52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4) <=(X:V)^(p.α3/3) /\2*(X:V)<=((X:V)^(1/12:V)/2)^(25/2:V) /\(p.a5<=X/\p.a11*(X:V)^p.α3*(X:V)^(1-1/(8*(2:V)^(1:J)))<=(X:V)) /\2*(X:V)<=(X:V)^((1:V)+1/2) /\(p.a7:V)+4<=(X:V)^p.δB/2 /\(X:V)<=((X:V)^p.δB/2)^((p.a4:V)+1/2) /\Ex (16*(p.d:V))<=(X:V) /\Ex (3/p.δB)<=(X:V) /\(X:V)^p.α3*((10+2*p.a10)*p.a9)^2*(X:V)^(-2*p.a13)<=p.ρ^3/(10:V)^7 /\((X:V)+3)/((X:V)^2)<=p.ρ^3/(10:V)^7:=by
 intro P3f Q3f
 have c3:(0:V)<(p.d:V):=by exact_mod_cast (by omega:0<p.d)
 have a2:(0:V)<(p.a0:V):=by exact_mod_cast (by omega:0<p.a0)
 have a1:1<=p.a3:=(by rw[c8];nlinarith);have d6:(0:V)<(p.a3:V):=(by exact_mod_cast a1)
 have c4:∀ X:J,1<=X->Q3f X=(X:V)^(1/(4*(p.d:V))):=fun X hX=>by
  have d9:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  dsimp only[Q3f,P3f];rw[<-rN,<-rM d9.le,c8,cMl];congr 1;field_simp[c3.ne',a2.ne']
 have e6:∀ᶠ X:J in atTop,2*l (Q3f X/P3f X)/p.δ_geo+2<=l (X:V)/p.δ_geo:=by
  refine (Filter.eventually_ge_atTop 2).and (q8 ⟨4*p.δ_geo,fun _ h=>h⟩) |>.mono
   fun X ⟨hX2,hL⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  have f1:l (Q3f X/P3f X)<=(1/4:V)*l (X:V):=by
   rw[c4 X (by omega)];dsimp only[P3f];rw[lDv2 (rp0 e _).ne' (rp0 e _).ne',lRp e,lRp e]
   have r:1/(4*(p.d:V))<=1/4:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];have d1:(2:V)<=(p.d:V):=(by exact_mod_cast hd);linarith only[d1]
   nlinarith[lN (by exact_mod_cast (by omega:1<=X):(1:V)<=(X:V)),show (0:V)<=1/(4*(p.a3:V))*l (X:V) by exact mNn (by positivity) (lN (by exact_mod_cast (by omega:1<=X):(1:V)<=(X:V)))]
  have r:2*l (Q3f X/P3f X)/p.δ_geo<=(1/2:V)*(l (X:V)/p.δ_geo):=by
   rw[show (1/2:V)*(l (X:V)/p.δ_geo)=((1/2:V)*l (X:V))/p.δ_geo by ring]
   exact dR (by linarith) h0.le
  have h2:2<=(1/2:V)*(l (X:V)/p.δ_geo):=by rw[show (1/2:V)*(l (X:V)/p.δ_geo)=l (X:V)/(2*p.δ_geo) by ring,lDv (by positivity)];linarith
  linarith
 have e4:∀ᶠ X:J in atTop,(p.a6:V)+4<=(X:V)^(1/12:V)/2:=by
  obtain⟨m,_,h⟩:=qe (show (0:V)<1/12 by norm_num) (2*((p.a6:V)+4))
  exact (q6 ⟨m,h⟩).mono fun X hX=>by linarith
 have e3:∀ᶠ X:J in atTop,4*p.a12*((8*(p.a3:V))^(4*p.a3)) <=((X:V)^(1/12:V)/2)^(1/32768-2*p.α3):=by
  have o:0<1/32768-2*p.α3:=(by linarith);obtain⟨m,_,r⟩:=qe o (4*p.a12*((8*(p.a3:V))^(4*p.a3)))
  obtain⟨e8,_,h2⟩:=qe (show (0:V)<1/12 by norm_num) (2*m)
  refine (q6 ⟨e8,h2⟩).mono fun X hX=>r _ (by linarith)
 have e2:∀ᶠ X:J in atTop,(l (X:V)/p.δ_geo)*(52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4) <=(X:V)^(p.α3/3):=by
  obtain⟨m,_,h⟩:=ux
   (A:=(52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4)/p.δ_geo)
   (a:=p.α3/3) (by positivity) (by positivity)
  refine (q6 ⟨m,h⟩).mono fun X hX=>by linarith[show (l (X:V)/p.δ_geo) *(52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4) =((52*(10:V)^6*((8*(p.a3:V))^(4*p.a3))*4)/p.δ_geo)*l (X:V) by ring]
 have e1:∀ᶠ X:J in atTop,2*(X:V)<=((X:V)^(1/12:V)/2)^(25/2:V):=by
  obtain⟨m,_,h⟩:=qd (A:=2*(2:V)^(25/2:V)) (a:=1) (b:=25/24)
   (by positivity) (by norm_num)
  refine (Filter.eventually_ge_atTop 1).and (q6 ⟨m,h⟩) |>.mono fun X ⟨hX1,hX⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  rw[rp1] at hX
  rw[dRp (by positivity) (by norm_num),<-rM e.le,show (1/12:V)*(25/2:V)=25/24 by norm_num,lDv (by positivity)]
  linarith only[hX,show 2*(X:V)*(2:V)^(25/2:V)=2*(2:V)^(25/2:V)*(X:V) by ring]
 have d3:∀ᶠ X:J in atTop,p.a5<=X /\p.a11*(X:V)^p.α3*(X:V)^(1-1/(8*(2:V)^(1:J)))<=(X:V):=by
  obtain⟨m,_,h⟩:=qd (A:=p.a11) (a:=p.α3+(1-1/16)) (b:=1)
   c5.le (by linarith)
  refine (Filter.eventually_ge_atTop (max p.a5 1)).and (q6 ⟨m,h⟩) |>.mono
   fun X ⟨hXn,hX⟩=>⟨(mxL _ _).trans hXn,?_⟩
  have e:(0:V)<(X:V):=(by exact_mod_cast (ltL zero_lt_one ((mxR _ _).trans hXn)));rw[rp1] at hX
  rw[mAs,<-rA e,show p.α3+(1-1/(8*(2:V)^(1:J)))=p.α3+(1-1/16) by norm_num]
  exact hX
 have c7:∀ᶠ X:J in atTop,2*(X:V)<=(X:V)^((1:V)+1/2):=by
  obtain⟨m,_,h⟩:=qd (by norm_num:(0:V)<=2) (show (1:V)<1+1/2 by norm_num)
  exact (q6 ⟨m,h⟩).mono fun X hX=>by rwa[rp1] at hX
 have e7:∀ᶠ X:J in atTop,(p.a7:V)+4<=(X:V)^p.δB/2:=by
  obtain⟨m,_,h⟩:=qe c2 (2*((p.a7:V)+4))
  exact (q6 ⟨m,h⟩).mono fun X hX=>by linarith
 have e5:∀ᶠ X:J in atTop,(X:V)<=((X:V)^p.δB/2)^((p.a4:V)+1/2):=by
  have o:(1:V)<p.δB*((p.a4:V)+1/2):=by have r:(2:V)<=p.δB*(p.a4:V):=(by have:=(dLv c2).mp e0;linarith);linarith
  obtain⟨m,_,h⟩:=qd (A:=(2:V)^((p.a4:V)+1/2)) (a:=1)
   (b:=p.δB*((p.a4:V)+1/2)) (by positivity) o
  refine (Filter.eventually_ge_atTop 1).and (q6 ⟨m,h⟩) |>.mono fun X ⟨hX1,hX⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  rw[rp1] at hX;rw[dRp (by positivity) (by norm_num),<-rM e.le,lDv (by positivity)];linarith only[hX,mCm (X:V) ((2:V)^((p.a4:V)+1/2))]
 have d4:∀ᶠ X:J in atTop,Ex (16*(p.d:V))<=(X:V)/\Ex (3/p.δB)<=(X:V) :=(q6 ⟨max (Ex (16*(p.d:V))) (Ex (3/p.δB)),fun _ h=>h⟩).mono
   fun _ h=>⟨(mxL _ _).trans h,(mxR _ _).trans h⟩
 have d2:∀ᶠ X:J in atTop,(X:V)^p.α3*((10+2*p.a10)*p.a9)^2*(X:V)^(-2*p.a13)<=p.ρ^3/(10:V)^7:=by
  have o:0<2*p.a13-p.α3:=(by linarith);obtain⟨m,_,h⟩:=qe o (((10+2*p.a10)*p.a9)^2*(10:V)^7/p.ρ^3);refine (Filter.eventually_ge_atTop 1).and (q6 ⟨m,h⟩) |>.mono fun X ⟨hX1,hX⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  calc
   (X:V)^p.α3*((10+2*p.a10)*p.a9)^2*(X:V)^(-2*p.a13)
     = ((10+2*p.a10)*p.a9)^2*((X:V)^p.α3*(X:V)^(-2*p.a13)):=by ring
   _=((10+2*p.a10)*p.a9)^2/(X:V)^(2*p.a13-p.α3):=by rw[<-rA e,show p.α3+-2*p.a13=-(2*p.a13-p.α3) by ring,Real.rpow_neg e.le,dMi]
   _<=p.ρ^3/(10:V)^7:=by
      rw[dLv (rp0 e _)]
      have d0:=mL hX (show (0:V)<=p.ρ^3/(10:V)^7 by positivity)
      have d8:p.ρ^3/(10:V)^7*(((10+2*p.a10)*p.a9)^2*(10:V)^7/p.ρ^3) =((10+2*p.a10)*p.a9)^2:=(by field_simp[c1.ne']);linarith
 have c6:∀ᶠ X:J in atTop,((X:V)+3)/((X:V)^2)<=p.ρ^3/(10:V)^7:=by
  refine (Filter.eventually_ge_atTop 10).and (q6 ⟨2*(10:V)^7/p.ρ^3,fun _ h=>h⟩) |>.mono
   fun X ⟨hX10,hX⟩=>?_
  have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
  have r:((X:V)+3)/((X:V)^2)<=2/(X:V):=by
   rw[div_le_div_iff₀ (sqP e) e]
   have:(10:V)<=(X:V):=by exact_mod_cast hX10
   nlinarith
  refine r.trans ?_;rw[dLv e]
  have d0:=mL hX (show (0:V)<=p.ρ^3/(10:V)^7 by positivity)
  have d8:p.ρ^3/(10:V)^7*(2*(10:V)^7/p.ρ^3)=2:=(by field_simp[c1.ne']);linarith
 filter_upwards [e6,e4,e3,e2,e1,d3,c7,e7,e5,d4,d2,c6] with
  X r h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
 exact⟨r,h2,h3,h4,h5,h6,h7,h8,h9,h10.1,h10.2,h11,h12⟩
lemma yi (p:ut) (hd:2<=p.d) (o:2<=p.a0) (h6:p.a3=p.d*p.a0) (h0:0<p.ρ) (h7:0<p.ε0) (_hx0:100<=p.a8) (c2:0<p.δ2) (c6:1<=p.W0) (c1:0<p.δB) (c7:(2:V)/p.δB<=(p.a4:V)) (c8:0<p.a9) (a1:0<p.a10) (a2:0<p.a11) (h8:0<p.a12) (h9:0<p.a13) (h:0<p.α3) (e:p.α3<=1/100000) (h2:p.α3<=p.a13/10) (h4:p.α2=(2/3:V)*p.α3) (h5:p.α1=(1/3:V)*p.α3) (h3:p.β1=(p.α2-p.α1)/8) (m:0<p.δ_geo) (r:p.δ_geo<=p.ρ^3/(10:V)^14) : ∃ X0:J,10000<=X0/\∀ X:J,X0<=X->v6 p X:=by
 have d0:=zo p hd o h6 h0 h7 c2 c6 h e h4 h5 h3;have c4:=zk p hd o h6 h0 h e h4 h5 h3 m r;have c3:=zj p hd o h6 h0 h e h4 h5 h3 m;have c9:=zn p hd o h6 h0 c1 c7 c8 a1 a2 h8 h9 h e h2 m
 have h1:∀ᶠ X:J in aT,v6 p X:=by
  filter_upwards [d0,c4,c3,c9] with X ⟨hb,hr⟩ hd1 hd2 hu
  have c5:4<=⌊Sq (p.ε0*l (X:V))⌋₊:=by
   refine lfl ?_
   rw[show ((4:J):V)=Sq 16 by rw[show (16:V)=4^2 by norm_num,Real.sqrt_sq (by norm_num)];norm_num]
   exact sqL (by have:=(dLv h7).mp hb.2.1;linarith only[this])
  exact⟨hb.1,c5,hr.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,hr.2.1,hr.2.2.1,(mxL _ _).trans hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2,hb.2.2.2.2.2.2,hd1.1,hd1.2.1,hd1.2.2.1,hd1.2.2.2,hd2.1,hd2.2,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2.1,hu.2.2.2.2.2.1,hu.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.2.2.2.2.2⟩
 rw[eAt] at h1
 rcases h1 with ⟨X0,hX0⟩
 exact⟨max X0 10000,mxR _ _,fun X hX=>hX0 X ((mxL _ _).trans hX)⟩
private lemma yy {X y:J} {P1 P2 P3:Fs J}
  (h6:∀ p∈P1,p.Prime/\p<=y)
  (h5:∀ p∈P2,p.Prime/\p<=y)
  (h4:∀ p∈P3,p.Prime/\p<=y)
  (h9:Disjoint P1 P2) (h7:Disjoint P2 P3) (h8:Disjoint P1 P3) :
  let S_all:=(Io X (4*X)).filter (q4 y)
  let S:=S_all.filter (fun n=>(∃ p∈P1,p∣n)/\(∃ p∈P2,p∣n)/\(∃ p∈P3,p∣n))
  let H1:J->Prop:=fun m=>q4 y m/\(∃ q∈P2,q∣m)/\(∃ q∈P3,q∣m)
  let H2:J->Prop:=fun m=>q4 y m/\(∃ q∈P1,q∣m)/\(∃ q∈P3,q∣m)
  let H3:J->Prop:=fun m=>q4 y m/\(∃ q∈P1,q∣m)/\(∃ q∈P2,q∣m)
  (∀ p∈P1,∀ m:J,1<=m->((p*m∈Io X (4*X)/\H1 m)<->p*m∈S)) /\
  (∀ p∈P2,∀ m:J,1<=m->((p*m∈Io X (4*X)/\H2 m)<->p*m∈S)) /\
  (∀ p∈P3,∀ m:J,1<=m->((p*m∈Io X (4*X)/\H3 m)<->p*m∈S)):=by
 intro S_all S H1 H2 H3
 have step:∀ {Pa Pb Pc:Fs J},(∀ p∈Pa,p.Prime/\p<=y)->(∀ q∈Pb,q.Prime)->(∀ q∈Pc,q.Prime) ->Disjoint Pa Pb->Disjoint Pa Pc ->∀ p∈Pa,∀ m:J,1<=m ->((p*m∈Io X (4*X)/\q4 y m/\(∃ q∈Pb,q∣m)/\(∃ q∈Pc,q∣m)) <->(p*m∈Io X (4*X)/\q4 y (p*m) /\(∃ q∈Pa,q∣p*m)/\(∃ q∈Pb,q∣p*m)/\(∃ q∈Pc,q∣p*m))):=by
  intro Pa Pb Pc c7 c6 c5 c9 c8 p h m hm;have r:p.Prime:=(c7 p h).1;have a2:q4 y p:=qk r.pos (c7 p h).2;constructor
  . rintro⟨hI,c4,⟨qb,o,h2⟩,⟨qc,e,h1⟩⟩;exact⟨hI,vk a2 c4,⟨p,h,dvd_mul_right p m⟩,⟨qb,o,dvd_mul_of_dvd_right h2 p⟩,⟨qc,e,dvd_mul_of_dvd_right h1 p⟩⟩
  . rintro⟨hI,a1,_,⟨qb,o,h2⟩,⟨qc,e,h1⟩⟩;refine⟨hI,⟨hm,fun q hq hqm=>a1.2 q hq (dvd_mul_of_dvd_right hqm p)⟩,?_,?_⟩
    . rcases (c6 qb o).dvd_mul.mp h2 with hqp | hqm
      . exfalso;have h3:=(Nat.prime_dvd_prime_iff_eq (c6 qb o) r).mp hqp;subst h3;exact dLf.mp c9 h o
      . exact⟨qb,o,hqm⟩
    . rcases (c5 qc e).dvd_mul.mp h1 with hqp | hqm
      . exfalso;have h3:=(Nat.prime_dvd_prime_iff_eq (c5 qc e) r).mp hqp;subst h3;exact dLf.mp c8 h e
      . exact⟨qc,e,hqm⟩
 have h0:∀ n:J,n∈S <->n∈Io X (4*X)/\q4 y n /\(∃ q∈P1,q∣n)/\(∃ q∈P2,q∣n)/\(∃ q∈P3,q∣n):=(by intro n;simp only[S,S_all,mf,and_assoc]);refine⟨fun p h m hm=>?_,fun p h m hm=>?_,fun p h m hm=>?_⟩
 . rw[h0];exact step h6 (fun q hq=>(h5 q hq).1) (fun q hq=>(h4 q hq).1) h9 h8 p h m hm
 . rw[h0]
   exact (step h5 (fun q hq=>(h6 q hq).1) (fun q hq=>(h4 q hq).1) h9.symm h7 p h m hm).trans
    ⟨fun ⟨a,b,c2,c1,c3⟩=>⟨a,b,c1,c2,c3⟩,fun ⟨a,b,c1,c2,c3⟩=>⟨a,b,c2,c1,c3⟩⟩
 . rw[h0]
   exact (step h4 (fun q hq=>(h6 q hq).1) (fun q hq=>(h5 q hq).1) h8.symm h7.symm p h m hm).trans
    ⟨fun ⟨a,b,c3,c1,c2⟩=>⟨a,b,c1,c2,c3⟩,fun ⟨a,b,c1,c2,c3⟩=>⟨a,b,c3,c1,c2⟩⟩
private lemma ug {M:J} {R:J->V} {D:J->V->I} {h:V} (m:∀ r∈Rg M,Ct (D r)) : MS {t:V | ∃ r∈Rg M,(R r)^(-h)<‖D r t‖}:=by
 have e:{t:V | ∃ r∈Rg M,(R r)^(-h)<‖D r t‖} =⋃ r∈(Rg M:Set J),{t:V | (R r)^(-h)<‖D r t‖}:=(by ext t;simp only[Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_coe,exists_prop]);rw[e]
 exact MeasurableSet.biUnion (Finset.countable_toSet _) fun r hr =>
  measurableSet_lt measurable_const (m r hr).norm.measurable
private lemma wi {X:J} {S:Fs J} (hX:1<=X) (r:S⊆Io X (4*X)) (t:V) : ‖dirS S t‖^2<=9:=by
 have h:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have e:‖dirS S t‖<=3:=by
  calc
   ‖dirS S t‖<=∑ n∈S,‖((n:I)⁻¹)*ep t n‖:=nSm _ _
   _<=∑ _n∈S,(1:V)/(X:V):=sls fun n hn=>by
      have o:=mo.mp (r hn);rw[nMl,nIv,cN]
      have m:‖ep t n‖=1:=by
       dsimp only[ep]
       have:-Ci*(t:I)*(l (n:V):I) =(((-(t*l (n:V)):V):I)*Ci):=by push_cast;ring
       rw[this,nE]
      rw[m,mul_one,oDv];exact iAn h (by exact_mod_cast o.1.le)
   _=(S.card:V)/(X:V):=by simp[dMi]
   _<=((Io X (4*X)).card:V)/(X:V):=by gcongr
   _=3:=by
      rw[nIo,show 4*X-X=3*X by omega,cMl,cOf]
      field_simp[h.ne']
 have:=pL (nNn _) e 2;linarith only[this]
private lemma zs {X M1:J} {ρ δ T1 T P1 Q1 h:V} {R1:J->V} {S:Fs J} {D1 e:J->V->I} {w1:J->I} {o:V->I} {h3:Set V} (hX:64<=X) (e1:0<ρ) (d4:0<δ) (d3:δ<=1/4) (d2:4<=P1) (d5:0<h) (d1:0<T1) (c2:T1<=T) (d0:R1 0=P1) (h5:∀ r,R1 (r+1)=(1+δ)*R1 r) (c4:∀ r,P1<=R1 r) (c9:R1 M1<=(X:V)/4) (c8:T*R1 M1<=(X:V)) (e0:(M1:V)<=2*l (Q1/P1)/δ+2) (c1:6400*(2*l (Q1/P1)/δ+2)^2*P1^(-2*h)<=ρ^3/(10:V)^8) (h9:MS h3) (h2:h3⊆SI T1 T) (h4:Ct (dirS S)) (h0:∀ r∈Rg M1,Ct (D1 r)) (h6:∀ r∈Rg M1,Ct (e r)) (a1:∀ r∈Rg M1,∀ t,e r t = ∑ m∈Io ⌊(X:V)/R1 (r+1)⌋₊ ⌊4*(X:V)/R1 r⌋₊,w1 m*((m:I)⁻¹)*ep t m) (d7:∀ m,‖w1 m‖<=1) (c3:∀ t∈h3,∀ r∈Rg M1,‖D1 r t‖<=(R1 r)^(-h)) (h8:Ct o) (c6:∀ t,dirS S t=(∑ r∈Rg M1,D1 r t*e r t)+o t) (c7:∫ t in (-T)..T,‖o t‖^2<=ρ^3/(10:V)^9) : ∫ t in h3,‖dirS S t‖^2<=ρ^3/(10:V)^7:=by
 have d9:=zb h9 h2 hX d4 d3 (by linarith only[d2,d0]) h5 c9
  d1 c2 c8 h0 a1 d7 c3
 have c5:(M1:V)*∑ r∈Rg M1,6400*(R1 r)^(-2*h)<=ρ^3/(10:V)^8:=by
  have a2:0<P1:=by linarith only[d2]
  have h1:∑ r∈Rg M1,6400*(R1 r)^(-2*h)<=(M1:V)*(6400*P1^(-2*h)):=by
   calc
    ∑ r∈Rg M1,6400*(R1 r)^(-2*h)
      <= ∑ _r∈Rg M1,(6400*P1^(-2*h)):=sls fun r _ =>
       mL (rP a2 (c4 r) (by linarith only[d5])) (by norm_num)
    _=(M1:V)*(6400*P1^(-2*h)):=by simp
  calc
   (M1:V)*∑ r∈Rg M1,6400*(R1 r)^(-2*h)
     <= (M1:V)*((M1:V)*(6400*P1^(-2*h))):=mL h1 (cNn M1)
   _=6400*(M1:V)^2*P1^(-2*h):=by ring
   _<=6400*(2*l (Q1/P1)/δ+2)^2*P1^(-2*h):=by gcongr
   _<=ρ^3/(10:V)^8:=c1
 have h7:Ct (fun t=>∑ r∈Rg M1,D1 r t*e r t) :=kS (Rg M1) fun r hr=>(h0 r hr).mul (h6 r hr)
 have d6:=uv d1 c2 h9 h2 h4
  h7 h8 c6 (d9.trans c5) c7
 have d8:0<=ρ^3:=(by positivity);linarith only[d6,d8]
private lemma wv {X Ma Mb:J} {ρ δ T1 T Pa Qa Pb Qb h e:V} {Ra Rb:J->V} {Ia:J->Fs J} {S:Fs J} {Da Db o:J->V->I} {wb:J->I} {h1:V->I} {h0:Set V} (hX:64<=X) (f7:0<ρ) (e6:0<δ) (e5:δ<=1/4) (c2:4<=Pa) (h5:Pa<=Qa) (h4:2*Qa<=Pb) (e0:Pb<=Qb) (c7:0<h) (d5:h<e) (e4:0<T1) (c8:T1<=T) (f0:T<=(X:V)) (d8:Ra 0=Pa) (a1:∀ r,Ra (r+1)=(1+δ)*Ra r) (d1:∀ r,Pa<=Ra r) (h8:∀ r∈Rg Ma,Ra r<=2*Qa) (d7:Rb 0=Pb) (h9:∀ r,Rb (r+1)=(1+δ)*Rb r) (h7:∀ r,Pb<=Rb r) (d0:∀ r∈Rg Mb,Rb r<=2*Qb) (d6:Rb Mb<=(X:V)/4) (f6:(Ma:V)<=2*l (Qa/Pa)/δ+2) (f5:(Mb:V)<=2*l (Qb/Pb)/δ+2) (f1:16*l (2*Qb)/l Pa<=Pa^((e-h)/2)) (e1:400000*(2*l (Qb/Pb)/δ+2)^2*(2*l (Qa/Pa)/δ+2) * (2*Qa)^(2*h)*Pb^(-(e-h))<=ρ^3/(10:V)^8) (c3:MS h0) (h3:h0⊆SI T1 T) (f2:∀ r∈Rg Ma,∀ q∈Ia r,q.Prime/\4<=q/\Ra r<(q:V)/\(q:V)<=Ra (r+1)) (c6:∀ r∈Rg Ma,∀ t,Da r t=∑ q∈Ia r,((q:I)⁻¹)*ep t q) (h6:Ct (dirS S)) (h2:∀ r∈Rg Mb,Ct (Db r)) (a2:∀ r∈Rg Mb,Ct (o r)) (c4:∀ r∈Rg Mb,∀ t,o r t = ∑ m∈Io ⌊(X:V)/Rb (r+1)⌋₊ ⌊4*(X:V)/Rb r⌋₊,wb m*((m:I)⁻¹)*ep t m) (e8:∀ m,‖wb m‖<=1) (d9:∀ t∈h0,∃ r∈Rg Ma,(Ra r)^(-h)<‖Da r t‖) (e3:∀ t∈h0,∀ r∈Rg Mb,‖Db r t‖<=(Rb r)^(-e)) (c1:Ct h1) (d3:∀ t,dirS S t=(∑ r∈Rg Mb,Db r t*o r t)+h1 t) (d4:∫ t in (-T)..T,‖h1 t‖^2<=ρ^3/(10:V)^9) : ∫ t in h0,‖dirS S t‖^2<=ρ^3/(10:V)^7:=by
 have c9:4<=Pb:=by linarith only[c2,h5,h4]
 have hG:=w7 c3 h3 hX e6 e5
  (by linarith only[c2,d8]) a1 (by linarith only[c9,d7]) h9 d6
  (fun ra hra rb _=>(h8 ra hra).trans (h4.trans (h7 rb)))
  e4 c8 f0 c7 f2 c6 h2 c4 e8 d9 e3
 have d2:=vw c2 h5 h4 e0 c7 d5
  (fun ra _=>d1 ra) h8 (fun rb _=>h7 rb) d0 f1
 have e2:400000*(Mb:V)^2*(Ma:V)*(2*Qa)^(2*h)*Pb^(-(e-h)) <=ρ^3/(10:V)^8:=by
  have f3:0<=(2*Qa)^(2*h):=rNn (by linarith only[c2,h5]) _;have f4:0<=Pb^(-(e-h)):=rNn (by linarith only[c9]) _
  calc
   400000*(Mb:V)^2*(Ma:V)*(2*Qa)^(2*h)*Pb^(-(e-h))
     <= 400000*(2*l (Qb/Pb)/δ+2)^2*(2*l (Qa/Pa)/δ+2) *(2*Qa)^(2*h)*Pb^(-(e-h)):=by gcongr
   _<=ρ^3/(10:V)^8:=e1
 have c5:Ct (fun t=>∑ r∈Rg Mb,Db r t*o r t) :=kS (Rg Mb) fun r hr=>(h2 r hr).mul (a2 r hr)
 have e7:=uv e4 c8 c3 h3 h6
  c5 c1 d3 (hG.trans (d2.trans e2)) d4
 have e9:0<=ρ^3:=(by positivity);linarith only[e7,e9]
private lemma zr (p:ut) {y X M3:J} {T:V} {R3:J->V} {I3:J->Fs J} {D3:J->V->I} {S:Fs J} {r:Set V} (hd:2<=p.d) (g9:2<=p.a0) (g7:p.a3=p.d*p.a0) (f7:0<p.ρ) (g2:0<p.a9) (c3:2<=p.T1) (c8:1600*p.a9^2/p.T1<=p.ρ^3/(10:V)^7) (e7:0<p.δB) (e6:p.δB<=1/(8*(p.d:V))) (h4:p.δB<=p.ρ^3/((10:V)^16*(p.d:V)*(4:V)^p.d)) (f4:0<p.a10) (f5:0<p.a11) (e4:0<p.a12) (d7:0<p.a13) (d6:p.a13<=p.δB/2) (d5:p.a13<=p.δB/(8*(2:V)^p.a4)) (h2:0<p.α3) (c7:p.α3<=1/100000) (c6:0<p.δ_geo) (c5:p.δ_geo<=1/4) (h8:p.δ_geo*(4*(p.a3:V))<=1/4) (h:v6 p X) (a1:p.T1<=T) (d4:T<=(X:V)) (c4:(X:V)^((2:V)/(p.d:V))<=(y:V)) (f6:2<=y) (h9:∑ q∈(Io y (4*X)).filter Pr,(1:V)/(q:V)<=l p.a9) (m:S⊆(Io X (4*X)).filter (q4 y)) (h3:((((Io X (4*X)).filter (q4 y)) \ S).card:V)<=(p.ρ^3/(10:V)^15)*(X:V)) (h5:Ct (dirS S)) (e9:MS r) (e:r⊆SI p.T1 T) (e0:∀ t∈r,∃ r3∈Rg M3,(R3 r3)^(-p.α3)<‖D3 r3 t‖) (e3:(M3:V)<=l (X:V)/p.δ_geo) (e1:∀ r3∈Rg M3,(X:V)^(1/(4*(p.a3:V)))<=R3 r3) (e2:∀ r3∈Rg M3,R3 r3<=(X:V)^(1/4:V)) (c2:∀ r3,R3 (r3+1)=(1+p.δ_geo)*R3 r3) (g8:∀ r3∈Rg M3,∀ q∈I3 r3,q.Prime/\R3 r3<(q:V)/\(q:V)<=R3 (r3+1)) (d3:∀ r3∈Rg M3,∀ t,D3 r3 t=∑ q∈I3 r3,((q:I)⁻¹)*ep t q) (a2:∀(A B:J),p.a7<=A->A<=B->B<=5*A -> ∀(t:V),(A:V)^(2/5:V)<=|t|->|t|<=(A:V)^((p.a4:V)+1/2) -> ‖∑ n∈Io A B,((n:I)⁻¹*ep t n)‖<=p.a10*(A:V)^(-(1/(8*(2:V)^p.a4)))) (g1:∀(N:J),p.a5<=N->∀(R':Fs V), (∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) -> (∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((1:V)+1/2)) -> ∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+p.a11*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(1:J)))) * ∑ n∈Ic N (4*N),‖a n‖^2) (f3:∀(N:J),p.a6<=N->∀(R':Fs V), (∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) -> (∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((12:V)+1/2)) -> ∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <= (13*(10:V)^6*(N:V)+p.a12*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(12:J)))) * ∑ n∈Ic N (4*N),‖a n‖^2) : ∫ t in r,‖dirS S t‖^2<=p.ρ^3/(10:V)^7+3*(p.ρ^3/100000):=by
 have o:=h.b0
 have d8:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h7:(0:V)<(p.d:V):=by exact_mod_cast (by omega:0<p.d)
 have d9:0<T:=ltL (by linarith only[c3]) a1;have d2:1<=p.a3:=(by rw[g7];nlinarith);have h6:S⊆Io X (4*X):=m.trans (fs _ _)
 obtain⟨Ra,Rb,Rc,f2,d1,f1,d0,f0,c9,c1⟩ :=yq (X:=X) (f:=fun t=>‖dirS S t‖^2) (by omega) (by linarith only[c3]) a1 e9 e ((h5.norm).pow 2) (fun _=>sq0 _)
   (fun t _=>wi (by omega) h6 t)
 have e5:4*X<y^(p.d+1):=by
  have f8:(X:V)^2<=(y:V)^p.d:=by have h1:=rL (by positivity) c4 h7.le;rw[<-rM d8.le,dMc _ h7.ne',rN,show (X:V)^(2:V)=(X:V)^(2:J) from rN _ 2] at h1;exact h1
  have h1:((4*X:J):V)<((y^(p.d+1):J):V):=by push_cast;rw[pSc];have g0:(10000:V)<=(X:V):=(by exact_mod_cast o);have f9:(2:V)<=(y:V):=(by exact_mod_cast f6);nlinarith only[f8,g0,f9]
  exact_mod_cast h1
 have h0:∀ R:Fs V,(∀ t∈R,t∈r)->(∀ s∈R,∀ t∈R,s≠t->1<=|s-t|) ->∑ t∈R,‖dirS S t‖^2<=p.ρ^3/100000:=fun R hRU hRsep=>by
  have e8:(R.card:V)<=(X:V)^p.α3 :=za o c6 c5 h2 c7 e4 d9 d4 e3
    e1 e2 c2 d2 h8 g8 d3 hRsep
    (fun t ht=>⟨by linarith only[c3,(e (hRU t ht)).1],(e (hRU t ht)).2⟩)
    (fun t ht=>e0 t (hRU t ht)) h.b19 h.b20 h.b21 h.b22 f3
  exact wh hd f7 o f6 e5 c4 e7 e6 c3 a1 d4
   g2 f5 f4 h2 d7 d6 d5 m rfl h3 h9 e8
   (fun t ht=>e (hRU t ht)) hRsep h4 c8 h.b23 h.b24 h.b25
   h.b26 h.b27 h.b28 h.b29 a2 (g1 X h.b23.1)
 have g3:(T+3)/((X:V)^2)<=p.ρ^3/(10:V)^7:=by
  calc
   (T+3)/((X:V)^2)<=((X:V)+3)/((X:V)^2):=dR (by linarith only[d4]) (sq0 _)
   _<=p.ρ^3/(10:V)^7:=h.b30
 have g6:=h0 Ra f2 d1;have g5:=h0 Rb f1 d0;have g4:=h0 Rc f0 c9;linarith only[c1,g3,g6,g5,g4]
lemma yd (p:ut) {y X:J}
  (hd:2<=p.d) (f8:2<=p.a0) (t8:p.a3=p.d*p.a0)
  (e6:0<p.ρ) (u1:p.ρ<=1/2) (t7:100<=p.a8) (x5:0<p.a9)
  (g3:2<=p.T1) (n6:1600*p.a9^2/p.T1<=p.ρ^3/(10:V)^7)
  (s5:0<p.δB) (s4:p.δB<=1/(8*(p.d:V)))
  (g0:p.δB<=p.ρ^3/((10:V)^16*(p.d:V)*(4:V)^p.d))
  (t1:0<p.a10) (t2:0<p.a11) (s2:0<p.a12)
  (p9:0<p.a13) (p8:p.a13<=p.δB/2) (p7:p.a13<=p.δB/(8*(2:V)^p.a4))
  (c1:0<p.α3) (m9:p.α3<=1/100000)
  (k4:p.α2=(2/3:V)*p.α3) (k5:p.α1=(1/3:V)*p.α3)
  (h4:0<p.δ_geo) (h6:p.δ_geo<=1/4) (k1:p.δ_geo*(4*(p.a3:V))<=1/4)
  (r5:12*(10:V)^15/p.ρ^3<=l (p.a0:V)/24-1/4)
  (e:v6 p X)
  (m7:(X:V)^((2:V)/(p.d:V))<=(y:V))
  (k3:∑ q∈(Io y (4*X)).filter Pr,(1:V)/(q:V)<=l p.a9)
  (x7:∀ a b:V,p.a8<=a->64*a<=b ->l (l b/l a)/24-1/4 <=∑ q∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/(q:V))
  (k8:∀(A B:J),p.a7<=A->A<=B->B<=5*A ->∀(t:V),(A:V)^(2/5:V)<=|t|->|t|<=(A:V)^((p.a4:V)+1/2) ->‖∑ n∈Io A B,((n:I)⁻¹*ep t n)‖<=p.a10*(A:V)^(-(1/(8*(2:V)^p.a4))))
  (x4:∀(N:J),p.a5<=N->∀(R':Fs V),(∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) ->(∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((1:V)+1/2)) ->∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <=(13*(10:V)^6*(N:V)+p.a11*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(1:J)))) *∑ n∈Ic N (4*N),‖a n‖^2)
  (t0:∀(N:J),p.a6<=N->∀(R':Fs V),(∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) ->(∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((12:V)+1/2)) ->∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <=(13*(10:V)^6*(N:V)+p.a12*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(12:J)))) *∑ n∈Ic N (4*N),‖a n‖^2) :
  let h:=⌊Sq (p.ε0*l (X:V))⌋₊
  let t6:=(h:V)/(16*(X:V))
  let T:=p.W0/t6
  ∃ S:Fs J,S⊆(Io X (4*X)).filter (q4 y) /\((((Io X (4*X)).filter (q4 y)) \ S).card:V)<=(p.ρ^3/(10:V)^15)*(X:V) /\∫ t in p.T1..T,‖dirS S t‖^2<=4*(p.ρ^3/(10:V)^7)+3*(p.ρ^3/100000):=by
 intro h t6 T;have f6:=e.b0
 have e8:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have p6:(0:V)<(p.d:V):=by exact_mod_cast (by omega:0<p.d)
 have n9:(0:V)<(p.a0:V):=by exact_mod_cast (by omega:0<p.a0)
 set P1:V:=(l (X:V))^(1/(4*(p.a0:V)));set Q1:V:=P1^p.a0;set P2:V:=Ex (P1^p.β1);set Q2:V:=P2^p.a0;set P3:V:=(X:V)^(1/(4*(p.a3:V)));set Q3:V:=P3^p.a0;have h0:100<=P1:=t7.trans e.b6;have a1:P1<=Q1:=(by linarith only[h0,e.b7]);have o:100<=P2:=(by linarith only[h0,a1,e.b8])
 have k0:64*P2<=Q2:=by dsimp only[Q2];have k6:P2^2<=P2^p.a0:=pR (by linarith only[o]) f8;nlinarith only[o,k6]
 have h5:P2<=Q2:=(by linarith only[o,k0]);have h3:100<=P3:=(by linarith only[o,h5,e.b9])
 have g9:64*P3<=Q3:=by dsimp only[Q3];have k6:P3^2<=P3^p.a0:=pR (by linarith only[h3]) f8;nlinarith only[h3,k6]
 have h7:P3<=Q3:=(by linarith only[h3,g9]);have r4:Q3=(X:V)^(1/(4*(p.d:V))):=(by dsimp only[Q3,P3];rw[<-rN,<-rM e8.le,t8,cMl];congr 1;field_simp[p6.ne',n9.ne']);have e2:Q3<=(X:V)^(1/4:V):=(by linarith only[e.b10,h3,h7]);have e3:Q2<=(X:V)^(1/4:V):=(by linarith only[e.b9,h7,e2,o,h5]);have g1:Q1<=(X:V)^(1/4:V):=(by linarith only[e.b8,h5,e3,h0,a1])
 have h8:2*Q3<=(X:V)/4:=by
  have x0:(X:V)^(1/4:V)<=(X:V)/4:=by
   have h1:(4:V)<=(X:V)^(3/4:V):=by
    have s3:(10000:V)^(3/4:V)=1000:=by rw[show (10000:V)=(10:V)^(4:V) by norm_num,<-rM (by norm_num)];norm_num
    have h2:=rL (by norm_num) (by exact_mod_cast f6:(10000:V)<=(X:V)) (by norm_num:(0:V)<=3/4);linarith only[s3,h2]
   have u2:(X:V)^(1/4:V)*(X:V)^(3/4:V)=(X:V):=(by rw[<-rA e8];norm_num);nlinarith only[h1,u2,rp0 e8 (1/4:V)]
  linarith only[e.b10,x0]
 have c6:2*Q3<=(y:V):=by rw[r4];have p0:(0:V)<=(X:V)^(1/(4*(p.d:V))):=(by positivity);linarith only[e.b3,m7,p0]
 have x6:2<=y:=by have h2:(2:V)<=(y:V):=(by linarith only[h3,h7,c6]);exact_mod_cast h2
 set R1:J->V:=fun r=>(1+p.δ_geo)^r*P1;set M1:J:=⌈l (Q1/P1)/l (1+p.δ_geo)⌉₊+1;obtain⟨e0,d4,f1,f7,h9,_hM1_ge1,g8,c9⟩ :=vq (by linarith only[h0]) a1 h4 h6;set R2:J->V:=fun r=>(1+p.δ_geo)^r*P2;set M2:J:=⌈l (Q2/P2)/l (1+p.δ_geo)⌉₊+1;obtain⟨d1,d3,f0,n8,c2,_hM2_ge1,g7,c8⟩ :=vq (by linarith only[o]) h5 h4 h6;set R3:J->V:=fun r=>(1+p.δ_geo)^r*P3;set M3:J:=⌈l (Q3/P3)/l (1+p.δ_geo)⌉₊+1;obtain⟨d9,d2,e9,n7,d0,_hM3_ge1,g6,c7⟩ :=vq (by linarith only[h3]) h7 h4 h6
 have e4:∀(R:J->V),(∀ r,R (r+1)=(1+p.δ_geo)*R r)->(∀ r,0<=R r) ->∀ r1 r2,r1<=r2->R r1<=R r2:=fun R hst p0 r1 r2 h12=>by
  induction r2,h12 using Nat.le_induction with
  | base=>exact le_rfl
  | succ r2 _ ih=>rw[hst];nlinarith only[ih,p0 r2,h4]
 have d8:0<T:=ltL (by linarith only[g3]) e.b4;have m8:T*R1 M1<=(X:V):=(mL h9 d8.le).trans e.b5
 have f5:T<=(X:V):=by have h1:1<=R1 M1:=(by linarith only[h0,a1,f7]);nlinarith only[h1,m8,d8]
 set c5:=(Io ⌊R1 0⌋₊ ⌊R1 M1⌋₊).filter Pr;set c4:=(Io ⌊R2 0⌋₊ ⌊R2 M2⌋₊).filter Pr;set c3:=(Io ⌊R3 0⌋₊ ⌊R3 M3⌋₊).filter Pr;set f9:=(Io X (4*X)).filter (q4 y);set S:=f9.filter (fun n=>(∃ q∈c5,q∣n)/\(∃ q∈c4,q∣n)/\(∃ q∈c3,q∣n));have d5:S⊆f9:=fs _ _;have d6:S⊆Io X (4*X):=d5.trans (fs _ _)
 have e1:((f9 \ S).card:V)<=(p.ρ^3/(10:V)^15)*(X:V) :=wg f6 e6 (by linarith only[u1]) r5 t7 x7
   ⟨e.b6,e.b7,le_rfl,g1⟩
   ⟨by linarith only[e.b6,a1,e.b8,h0],k0,le_rfl,e3⟩
   ⟨by linarith only[e.b6,a1,e.b8,h5,e.b9,h0,o],g9,le_rfl,e2⟩
   e.b11 ⟨e0,f7,h9⟩ ⟨d1,n8,c2⟩ ⟨d9,n7,d0⟩
 refine⟨S,d5,e1,?_⟩
 have n5:Disjoint c5 c4:=dLf.mpr fun q hq1 hq2=>by
  have h1:=(c9 q hq1).2.2;have h2:=(c8 q hq2).2.1;linarith only[h1,h2,h9,d1,e.b8]
 have n3:Disjoint c4 c3:=dLf.mpr fun q hq2 hq3=>by
  have h1:=(c8 q hq2).2.2;have h2:=(c7 q hq3).2.1;linarith only[h1,h2,c2,d9,e.b9]
 have n4:Disjoint c5 c3:=dLf.mpr fun q hq1 hq3=>by
  have h1:=(c9 q hq1).2.2;have h2:=(c7 q hq3).2.1;linarith only[h1,h2,h9,d9,e.b8,h5,e.b9,o]
 have m2:∀ q∈c5,q.Prime/\q<=y:=fun q hq=>by
  have g2:(q:V)<=(y:V):=(c9 q hq).2.2.trans
   (by linarith only[h9,e.b8,h5,e.b9,h7,c6,o,h3])
  exact⟨(c9 q hq).1,by exact_mod_cast g2⟩
 have m1:∀ q∈c4,q.Prime/\q<=y:=fun q hq=>by
  have g2:(q:V)<=(y:V):=(c8 q hq).2.2.trans
   (by linarith only[c2,e.b9,h7,c6,h3])
  exact⟨(c8 q hq).1,by exact_mod_cast g2⟩
 have m0:∀ q∈c3,q.Prime/\q<=y:=fun q hq=>by
  have g2:(q:V)<=(y:V):=(c7 q hq).2.2.trans (d0.trans c6);exact⟨(c7 q hq).1,by exact_mod_cast g2⟩
 let H1:J->Prop:=fun m=>q4 y m/\(∃ q∈c4,q∣m)/\(∃ q∈c3,q∣m);let H2:J->Prop:=fun m=>q4 y m/\(∃ q∈c5,q∣m)/\(∃ q∈c3,q∣m);let H3:J->Prop:=fun m=>q4 y m/\(∃ q∈c5,q∣m)/\(∃ q∈c4,q∣m);obtain⟨x3,x2,x1⟩:=yy (X:=X) m2 m1 m0 n5 n3 n4;have n2:720*(20*p.δ_geo+16/R1 0+16/(X:V))<=p.ρ^3/(10:V)^9:=(by rw[show R1 0=P1 from e0];exact e.b12)
 have n1:720*(20*p.δ_geo+16/R2 0+16/(X:V))<=p.ρ^3/(10:V)^9:=by
  rw[show R2 0=P2 from d1]
  have k7:16/P2<=16/P1:=dL (by norm_num) (by linarith only[h0])
   (by linarith only[h0,a1,e.b8])
  linarith only[k7,e.b12]
 have n0:720*(20*p.δ_geo+16/R3 0+16/(X:V))<=p.ρ^3/(10:V)^9:=by
  rw[show R3 0=P3 from d9]
  have k7:16/P3<=16/P1:=dL (by norm_num) (by linarith only[h0])
   (by linarith only[h0,a1,e.b8,o,h5,e.b9])
  linarith only[k7,e.b12]
 let t5:J->J:=fun n=>(c5.filter (·∣n)).card;let I1:J->Fs J:=fun r=>c5.filter (fun q=>R1 r<(q:V)/\(q:V)<=R1 (r+1));let D1:J->V->I:=fun r t=>∑ q∈I1 r,((q:I)⁻¹)*ep t q;let w1:J->I:=fun m=>if H1 m then (((t5 m+1:J):I)⁻¹) else 0
 let hg:J->V->I:=fun r t =>
  ∑ m∈Io ⌊(X:V)/R1 (r+1)⌋₊ ⌊4*(X:V)/R1 r⌋₊,w1 m*((m:I)⁻¹)*ep t m
 obtain⟨hc,m5,s0,s1⟩:=ur (by omega) h4 h6
  (by linarith only[h0,e0]) d4
  (by linarith only[h9,e.b8,o,h5,e.b9,h3,h7,h8])
  d8 f5 d6 c9 (fun n hn=>(mf.mp hn).2.1) x3 n2
 let t4:J->J:=fun n=>(c4.filter (·∣n)).card;let I2:J->Fs J:=fun r=>c4.filter (fun q=>R2 r<(q:V)/\(q:V)<=R2 (r+1));let D2:J->V->I:=fun r t=>∑ q∈I2 r,((q:I)⁻¹)*ep t q;let w2:J->I:=fun m=>if H2 m then (((t4 m+1:J):I)⁻¹) else 0
 let hf:J->V->I:=fun r t =>
  ∑ m∈Io ⌊(X:V)/R2 (r+1)⌋₊ ⌊4*(X:V)/R2 r⌋₊,w2 m*((m:I)⁻¹)*ep t m
 obtain⟨hb,m4,r8,r9⟩:=ur (by omega) h4 h6
  (by linarith only[o,d1]) d3
  (by linarith only[c2,e.b9,h3,h7,h8])
  d8 f5 d6 c8 (fun n hn=>(mf.mp hn).2.2.1) x2 n1
 let t3:J->J:=fun n=>(c3.filter (·∣n)).card;let I3:J->Fs J:=fun r=>c3.filter (fun q=>R3 r<(q:V)/\(q:V)<=R3 (r+1));let D3:J->V->I:=fun r t=>∑ q∈I3 r,((q:I)⁻¹)*ep t q;let w3:J->I:=fun m=>if H3 m then (((t3 m+1:J):I)⁻¹) else 0
 let he:J->V->I:=fun r t =>
  ∑ m∈Io ⌊(X:V)/R3 (r+1)⌋₊ ⌊4*(X:V)/R3 r⌋₊,w3 m*((m:I)⁻¹)*ep t m
 obtain⟨ha,m3,r6,r7⟩:=ur (by omega) h4 h6
  (by linarith only[h3,d9]) d2 (d0.trans h8)
  d8 f5 d6 c7 (fun n hn=>(mf.mp hn).2.2.2) x1 n0
 have a2:Ct (dirS S):=kS S fun n _ =>
  continuous_const.mul (cCe.comp ((continuous_const.mul cCo).mul kC))
 have f4:∀ r∈Rg M1,Ct (D1 r):=fun r _=>kS _ fun q _ =>
  continuous_const.mul (cCe.comp ((continuous_const.mul cCo).mul kC))
 have f3:∀ r∈Rg M2,Ct (D2 r):=fun r _=>kS _ fun q _ =>
  continuous_const.mul (cCe.comp ((continuous_const.mul cCo).mul kC))
 have f2:∀ r∈Rg M3,Ct (D3 r):=fun r _=>kS _ fun q _ =>
  continuous_const.mul (cCe.comp ((continuous_const.mul cCo).mul kC))
 have e5:∀(R:J->V) (w:J->I) (r:J),Ct (fun t=>∑ m∈Io ⌊(X:V)/R (r+1)⌋₊ ⌊4*(X:V)/R r⌋₊,w m*((m:I)⁻¹)*ep t m) :=fun _ _ _=>kS _ fun _ _ =>
   continuous_const.mul (cCe.comp ((continuous_const.mul cCo).mul kC))
 have e7:∀(H:J->Prop) [DecidablePred H] (ω:J->J) (m:J),‖if H m then (((ω m+1:J):I)⁻¹) else 0‖<=1:=fun H _ ω m=>by
  split_ifs
  . rw[nIv,cN];exact iL1 (by exact_mod_cast (sPs (ω m)))
  . simp
 let m6:Set V:={t:V | ∃ r∈Rg M1,(R1 r)^(-p.α1)<‖D1 r t‖};let p1:Set V:={t:V | ∃ r∈Rg M2,(R2 r)^(-p.α2)<‖D2 r t‖};let t9:Set V:={t:V | ∃ r∈Rg M3,(R3 r)^(-p.α3)<‖D3 r t‖}
 obtain⟨s9,s8,s7,s6,k9⟩:=vx (f:=fun t=>‖dirS S t‖^2) e.b4 ((a2.norm).pow 2)
  (ug f4) (ug f3) (ug f2)
 set A:=SI p.T1 T;set p5:=A \ m6;set p4:=(A∩m6) \ p1;set p3:=(A∩m6∩p1) \ t9;set p2:=A∩m6∩p1∩t9
 have r0:∀ r1∈Rg M1,R1 r1<=2*Q1:=fun r1 hr1 =>
  (e4 R1 d4 (fun r=>by linarith only[h0,f1 r]) r1 M1 (mr.mp hr1).le).trans h9
 have g5:∀ r2∈Rg M2,R2 r2<=2*Q2:=fun r2 hr2 =>
  (e4 R2 d3 (fun r=>by linarith only[o,f0 r]) r2 M2 (mr.mp hr2).le).trans c2
 have g4:∀ r3∈Rg M3,R3 r3<=2*Q3:=fun r3 hr3 =>
  (e4 R3 d2 (fun r=>by linarith only[h3,e9 r]) r3 M3 (mr.mp hr3).le).trans d0
 have z2:∫ t in p5,‖dirS S t‖^2<=p.ρ^3/(10:V)^7 :=zs (by omega) e6 h4 h6 (by linarith only[h0]) (by linarith only[k5,c1])
   (by linarith only[g3]) e.b4 e0 d4 f1
   (by linarith only[h9,e.b8,o,h5,e.b9,h3,h7,h8])
   m8 g8 e.b13 s9 sSs a2 f4
   (fun r _=>e5 R1 w1 r) (fun _ _ _=>rfl) (e7 H1 t5)
   (fun t ht r hr=>by have d7:¬(∃ r'∈Rg M1,(R1 r')^(-p.α1)<‖D1 r' t‖):=ht.2;push Not at d7;exact d7 r hr)
   m5 s0 s1
 have z1:∫ t in p4,‖dirS S t‖^2<=p.ρ^3/(10:V)^7 :=wv (by omega) e6 h4 h6 (by linarith only[h0]) a1 e.b8 h5
   (by linarith only[k5,c1]) (by linarith only[k5,k4,c1]) (by linarith only[g3]) e.b4 f5
   e0 d4 f1 r0 d1 d3 f0 g5
   (by linarith only[c2,e.b9,h3,h7,h8])
   g8 g7 e.b14 e.b15 s8 (sSs.trans sIl)
   (fun _ _ q hq=>by
    have h1:=mf.mp hq;have h2:=c9 q h1.1;exact⟨h2.1,by exact_mod_cast (by linarith only[h0,e0,h2.2.1]:(4:V)<=(q:V)),h1.2.1,h1.2.2⟩)
   (fun _ _ _=>rfl) a2 f3 (fun r _=>e5 R2 w2 r) (fun _ _ _=>rfl) (e7 H2 t4)
   (fun _ ht=>ht.1.2)
   (fun t ht r hr=>by have d7:¬(∃ r'∈Rg M2,(R2 r')^(-p.α2)<‖D2 r' t‖):=ht.2;push Not at d7;exact d7 r hr)
   m4 r8 r9
 have x9:∫ t in p3,‖dirS S t‖^2<=p.ρ^3/(10:V)^7 :=wv (by omega) e6 h4 h6 (by linarith only[o]) h5 e.b9 h7
   (by linarith only[k4,c1]) (by linarith only[k4,c1]) (by linarith only[g3]) e.b4 f5
   d1 d3 f0 g5 d9 d2 e9 g4 (d0.trans h8)
   g7 g6 e.b16 e.b17 s7 (sSs.trans (sIl.trans sIl))
   (fun _ _ q hq=>by
    have h1:=mf.mp hq;have h2:=c8 q h1.1;exact⟨h2.1,by exact_mod_cast (by linarith only[o,d1,h2.2.1]:(4:V)<=(q:V)),h1.2.1,h1.2.2⟩)
   (fun _ _ _=>rfl) a2 f2 (fun r _=>e5 R3 w3 r) (fun _ _ _=>rfl) (e7 H3 t3)
   (fun _ ht=>ht.1.2)
   (fun t ht r hr=>by have d7:¬(∃ r'∈Rg M3,(R3 r')^(-p.α3)<‖D3 r' t‖):=ht.2;push Not at d7;exact d7 r hr)
   m3 r6 r7
 have x8:∫ t in p2,‖dirS S t‖^2<=p.ρ^3/(10:V)^7+3*(p.ρ^3/100000) :=zr p hd f8 t8 e6 x5 g3 n6 s5 s4 g0 t1 t2 s2
   p9 p8 p7 c1 m9 h4 h6 k1 e e.b4 f5 m7 x6
   k3 d5 e1 a2 s6
   (sIl.trans (sIl.trans sIl))
   (fun _ ht=>ht.2) (g6.trans e.b18) (fun r3 _=>e9 r3)
   (fun r3 hr3=>(g4 r3 hr3).trans e.b10) d2
   (fun _ _ q hq=>by have h1:=mf.mp hq;exact⟨(c7 q h1.1).1,h1.2.1,h1.2.2⟩)
   (fun _ _ _=>rfl) k8 x4 t0
 have k2:∫ t in p.T1..T,‖dirS S t‖^2 =(∫ t in p5,‖dirS S t‖^2)+(∫ t in p4,‖dirS S t‖^2) +(∫ t in p3,‖dirS S t‖^2)+(∫ t in p2,‖dirS S t‖^2):=k9;rw[k2];linarith only[z2,z1,x9,x8]
private lemma zp (p:ut) {e:V} {y X:J}
  (hd:2<=p.d) (f3:2<=p.a0) (k1:p.a3=p.d*p.a0)
  (c1:0<p.ρ) (d5:p.ρ<=1/2) (f6:100<=p.a8) (g5:0<p.a9)
  (d4:2<=p.T1) (d1:1600*p.a9^2/p.T1<=p.ρ^3/(10:V)^7)
  (h3:0<p.δ2) (h6:p.δ2<=1/100)
  (c7:36*p.T1^3*p.δ2^2<=p.ρ^3/(10:V)^7)
  (f5:0<e) (g2:∀ ξ:V,ξ≠0->‖𝓕 q0 ξ‖<=e/ξ^2)
  (e2:3000*e^2*(2*Pi)^4/p.W0^4<=p.ρ^3/(10:V)^7)
  (e7:0<p.δB) (e6:p.δB<=1/(8*(p.d:V)))
  (h7:p.δB<=p.ρ^3/((10:V)^16*(p.d:V)*(4:V)^p.d))
  (f2:0<p.a10) (f4:0<p.a11) (e5:0<p.a12)
  (e0:0<p.a13) (d9:p.a13<=p.δB/2) (d8:p.a13<=p.δB/(8*(2:V)^p.a4))
  (c2:0<p.α3) (c8:p.α3<=1/100000)
  (f8:p.α2=(2/3:V)*p.α3) (f9:p.α1=(1/3:V)*p.α3)
  (c6:0<p.δ_geo) (c5:p.δ_geo<=1/4) (h9:p.δ_geo*(4*(p.a3:V))<=1/4)
  (e4:12*(10:V)^15/p.ρ^3<=l (p.a0:V)/24-1/4)
  (o:v6 p X)
  (e9:(X:V)^((2:V)/(p.d:V))<=(y:V))
  (a2:∑ q∈(Io y (4*X)).filter Pr,(1:V)/(q:V)<=l p.a9)
  (f0:∀ Z:V,(X:V)<=Z->Z<=4*(X:V) ->p.ρ*(p.δ2/4)*Z<=(((Io ⌊Z⌋₊ ⌊(1+p.δ2/4)*Z⌋₊).filter (q4 y)).card:V))
  (g6:∀ a b:V,p.a8<=a->64*a<=b ->l (l b/l a)/24-1/4 <=∑ q∈(Io ⌊a⌋₊ ⌊b⌋₊).filter Pr,(1:V)/(q:V))
  (c3:∀(A B:J),p.a7<=A->A<=B->B<=5*A ->∀(t:V),(A:V)^(2/5:V)<=|t|->|t|<=(A:V)^((p.a4:V)+1/2) ->‖∑ n∈Io A B,((n:I)⁻¹*ep t n)‖<=p.a10*(A:V)^(-(1/(8*(2:V)^p.a4))))
  (g4:∀(N:J),p.a5<=N->∀(R':Fs V),(∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) ->(∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((1:V)+1/2)) ->∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <=(13*(10:V)^6*(N:V)+p.a11*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(1:J)))) *∑ n∈Ic N (4*N),‖a n‖^2)
  (f1:∀(N:J),p.a6<=N->∀(R':Fs V),(∀ s∈R',∀ t∈R',s≠t->1<=|s-t|) ->(∀ s∈R',∀ t∈R',|s-t|<=(N:V)^((12:V)+1/2)) ->∀ a:J->I,∑ t∈R',‖∑ n∈Ic N (4*N),a n*ep t n‖^2 <=(13*(10:V)^6*(N:V)+p.a12*(R'.card:V)*(N:V)^(1-1/(8*(2:V)^(12:J)))) *∑ n∈Ic N (4*N),‖a n‖^2) :
  let h:=⌊Sq (p.ε0*l (X:V))⌋₊
  (((Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k)).card:V) <=(p.ρ/8)*(X:V):=by
 intro h;set m:V:=(h:V)/(16*(X:V));set T:V:=p.W0/m;have d0:=o.b0;have g7:4<=h:=o.b1
 have e1:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have k2:(0:V)<(h:V):=by exact_mod_cast (by omega:0<h)
 have r:0 < m:=(by positivity);have hδ1_le_δ2:m<=p.δ2:=o.hδ1_le_δ2;have e3:0<T:=ltL (by linarith only[d4]) o.b4
 have g8:T<=(X:V):=by set P1:V:=(l (X:V))^(1/(4*(p.a0:V)));have g9:100<=P1:=f6.trans o.b6;have h1:1<=2*P1^p.a0:=(by linarith only[g9,o.b7]);have g3:T*(2*P1^p.a0)<=(X:V):=o.b5;nlinarith only[h1,g3,e3]
 obtain⟨S,h0,h5,d3⟩:=yd p hd f3 k1 c1 d5 f6 g5
  d4 d1 e7 e6 h7 f2 f4 e5 e0 d9 d8 c2 c8 f8 f9
  c6 c5 h9 e4 o e9 a2 g6 c3 g4 f1
 have h8:S⊆Io X (4*X):=h0.trans (fs _ _)
 have f7:=uz (by omega) h8 r hδ1_le_δ2
  (by linarith only[d4]) o.b4 g8 f5 g2
 have e8:m*T=p.W0:=mDc _ r.ne';rw[e8] at f7;have c4:∫ t in p.T1..T,‖dirS S t‖^2<=4*(p.ρ^3/(10:V)^7)+3*(p.ρ^3/100000):=d3
 have g0:∫ u:V,‖∑ n∈S,((n:I)⁻¹) *((((1/m)*q3 ((u-l (n:V))/m):V):I) -
    (((1/p.δ2)*q3 ((u-l (n:V))/p.δ2):V):I))‖^2 <=
   (1/Pi)*(36*p.T1^3*p.δ2^2+4*(∫ t in p.T1..T,‖dirS S t‖^2) +3000*e^2*(2*Pi)^4/p.W0^4):=f7
 have k0:∫ u:V,‖∑ n∈S,((n:I)⁻¹) *((((1/m)*q3 ((u-l (n:V))/m):V):I) -
    (((1/p.δ2)*q3 ((u-l (n:V))/p.δ2):V):I))‖^2<=p.ρ^3/10000:=by
  have d6:36*p.T1^3*p.δ2^2+4*(∫ t in p.T1..T,‖dirS S t‖^2) +3000*e^2*(2*Pi)^4/p.W0^4<=(18/(10:V)^7+12/100000)*p.ρ^3:=(by linarith only[c7,c4,e2]);have c9:0<=∫ t in p.T1..T,‖dirS S t‖^2 :=intervalIntegral.integral_nonneg o.b4 fun _ _=>sq0 _
  have a1:0<=36*p.T1^3*p.δ2^2+4*(∫ t in p.T1..T,‖dirS S t‖^2) +3000*e^2*(2*Pi)^4/p.W0^4:=by have h1:0<=36*p.T1^3*p.δ2^2:=(by positivity);have h2:0<=3000*e^2*(2*Pi)^4/p.W0^4:=(by positivity);linarith only[h1,h2,c9]
  have g1:(1:V)/Pi<=1/3 :=oD (by norm_num) Real.pi_gt_three.le
  calc
   _<=(1/Pi)*(36*p.T1^3*p.δ2^2+4*(∫ t in p.T1..T,‖dirS S t‖^2) +3000*e^2*(2*Pi)^4/p.W0^4):=g0
   _<=(1/3)*((18/(10:V)^7+12/100000)*p.ρ^3) :=mLm g1 d6 a1 (by norm_num)
   _<=p.ρ^3/10000:=by
      have:0<=p.ρ^3:=by positivity
      linarith only[this]
 have d2:Ig (fun u:V=>‖∑ n∈S,((n:I)⁻¹) *((((1/m)*q3 ((u-l (n:V))/m):V):I) -
    (((1/p.δ2)*q3 ((u-l (n:V))/p.δ2):V):I))‖^2):=by
  let f:SchwartzMap V I:=∑ n∈S,((n:I)⁻¹) •
   (q7 m (l (n:V)) r-q7 p.δ2 (l (n:V)) h3)
  have hC:∀ u:V,‖f u‖<=SchwartzMap.seminorm V 0 0 f:=fun u=>by
   simpa using SchwartzMap.le_seminorm V 0 0 f u
  have d7:Ig (fun u:V=>‖f u‖^2) :=((f.integrable.norm).const_mul (SchwartzMap.seminorm V 0 0 f)).mono'
    ((f.continuous.norm).pow 2).aestronglyMeasurable
    (eF fun u=>by
     rw[Real.norm_of_nonneg (sq0 _),sq];exact mR (hC u) (nNn _))
  refine d7.congr (eF fun u=>?_);dsimp only[f];simp only[sum_apply,smul_apply,sub_apply,smul_eq_mul,v2]
 have h4:((((Io X (4*X)).filter (q4 y)) \ S).card:V)<=(p.ρ^2/100000)*(X:V):=by refine h5.trans (mR ?_ e1.le);have h1:p.ρ^3<=p.ρ^2:=(by nlinarith only[c1,d5]);have h2:0<=p.ρ^2:=sq0 p.ρ;linarith only[h1,h2]
 exact wj d0 g7 c1 rfl (hδ1_le_δ2.trans (by linarith only[h6]))
  h3 h6 h0 rfl h4 f0 k0 d2
private lemma vv {d y X:J} {c6 ρ Y0 h:V} (hd:2<=d) (h7:10000<=X) (h3:ρ<=c6) (c3:1000<=Y0) (o:0<h) (h6:h<=1/100) (d2:max Y0 (1024/h^2)<=(X:V)^((2:V)/(d:V))) (d3:16/h<=(X:V)) (h8:(X:V)^((2:V)/(d:V))<=(y:V)) (d5:y<4*X) (d6:∀(η:V),0<η->η<=1/2->∀(y':J),max Y0 (64/η^2)<=(y':V) -> ∀(Z:V),4/η<=Z->Z<=((y':V)/2)*(y':V)^(((10000*d:J):V)/10000) -> c6*η*Z<=(((Io ⌊Z⌋₊ ⌊(1+η)*Z⌋₊).filter (q4 y')).card:V)) : (∀ Z:V,(X:V)<=Z->Z<=4*(X:V) -> ρ*(h/4)*Z<=(((Io ⌊Z⌋₊ ⌊(1+h/4)*Z⌋₊).filter (q4 y)).card:V)) /\ (∑ q∈(Io y (4*X)).filter Pr,(1:V)/(q:V)<=l (Ex (6*l (d:V)+10))) /\ (ρ/4)*(X:V)<=(((Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊).filter (q4 y)).card:V):=by
 have e:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h0:(0:V)<(d:V):=by exact_mod_cast (by omega:0<d)
 have r:max Y0 (1024/h^2)<=(y:V):=d2.trans h8;have m:(1000:V)<=(y:V):=c3.trans ((mxL _ _).trans r)
 have h5:4*(X:V)<=((y:V)/2)*(y:V)^(((10000*d:J):V)/10000):=by
  have d9:(((10000*d:J):V)/10000)=(d:V):=(by push_cast;ring);rw[d9,rN]
  have e3:(X:V)^2<=(y:V)^d:=by have h1:=rL (by positivity) h8 h0.le;rw[<-rM e.le,dMc _ h0.ne',rN,show (X:V)^(2:V)=(X:V)^(2:J) from rN _ 2] at h1;exact h1
  have c1:(10000:V)<=(X:V):=(by exact_mod_cast h7);nlinarith only[e3,c1,m]
 refine⟨?_,?_,?_⟩
 . intro Z d7 e0;have c8:0<h/4:=(by positivity);have d8:h/4<=1/2:=(by linarith only[h6])
   have d4:max Y0 (64/(h/4)^2)<=(y:V):=by have c7:64/(h/4)^2=1024/h^2:=(by field_simp[o.ne'];ring);rw[c7];exact r
   have h9:4/(h/4)<=Z:=by have c7:4/(h/4)=16/h:=(by ring);rw[c7];exact d3.trans d7
   have h1:=d6 (h/4) c8 d8 y d4 Z h9 (e0.trans h5);have e2:0<=Z:=(by linarith only[e,d7]);have h2:ρ*(h/4)*Z<=c6*(h/4)*Z :=mR (mR h3 c8.le) e2;exact h2.trans h1
 . have c5:Io y (4*X)=Io ⌊(y:V)⌋₊ ⌊((4*X:J):V)⌋₊:=by
    rw[Nat.floor_natCast,Nat.floor_natCast]
   rw[c5,lEx];have h1:=yb (a:=(y:V)) (b:=((4*X:J):V)) (by linarith only[m]) (by exact_mod_cast d5.le);have h4:0<l (y:V):=lP (by linarith only[m])
   have a1:l ((4*X:J):V)/l (y:V)<=(d:V):=by
    rw[dLv h4];have c2:((2:V)/(d:V))*l (X:V)<=l (y:V):=(by have:=lL (rp0 e _) h8;rwa[lRp e] at this)
    have d0:l ((4*X:J):V)<=2*l (X:V):=by rw[cMl,cOf,lMl (by norm_num) e.ne'];have:l 4<=l (X:V):=lL (by norm_num) (by exact_mod_cast (by omega:4<=X));linarith only[this]
    have c9:=mL c2 h0.le;rw[<-mAs,mDc _ h0.ne'] at c9;linarith only[d0,c9]
   have a2:l (l ((4*X:J):V)/l (y:V))<=l (d:V) :=lL (dPs (lP (by exact_mod_cast (by omega:1<4*X))) h4) a1;linarith only[h1,a2]
 . have c4:max Y0 (64/(1/2:V)^2)<=(y:V):=by
    have e1:64/(1/2:V)^2<=1024/h^2:=by have h1:h^2<=(1/100:V)^2:=pL o.le h6 2;rw[div_le_div_iff₀ (by norm_num) (sqP o)];nlinarith only[h1]
    exact (max_le_max_left Y0 e1).trans r
   have h9:4/(1/2:V)<=(X:V)/2:=by have c1:(10000:V)<=(X:V):=(by exact_mod_cast h7);linarith only[c1]
   have hU:=d6 (1/2) (by norm_num) le_rfl y c4 ((X:V)/2) h9 (by linarith only[h5,e]);have d1:(1+(1/2:V))*((X:V)/2)=(3/4:V)*(X:V):=(by ring);rw[d1] at hU;nlinarith only[hU,h3,e]
lemma vh (d:J) (hd:2<=d) (e9:V) (m0:0<e9) :
  ∃(e:V) (X0:J),0<e/\e<=1/2/\10000<=X0 /\∀(y' X':J),X0<=X'->(X':V)^((2:V)/(d:V))<=(y':V) ->
    let h':J:=⌊Sq (e9*l (X':V))⌋₊
    let BadZ:=(Ic X' (3*X'-1)).filter (fun z=>∀ k∈Io z (z+h'),¬q4 y' k)
    (BadZ.card:V)<=(e/8)*(X':V) /\
    (e/4)*(X':V)<=(((Io ⌊(X':V)/2⌋₊ ⌊(3/4:V)*(X':V)⌋₊).filter (q4 y')).card:V):=by
 obtain⟨k6,Y0,e5,e7,n1⟩:=yp (10000*d);obtain⟨k9,d2,n2⟩:=ve;obtain⟨h7,c5,m3⟩:=v9;set e:V:=min k6 (1/2);have h0:0<e:=ltM e5 (by norm_num);have o:e<=1/2:=mnR _ _;have d7:e<=k6:=mnL _ _;set c7:V:=Ex (6*l (d:V)+10);have d4:0<c7:=eP _;set T1:V:=max 2 (1600*c7^2*(10:V)^7/e^3);have a1:2<=T1:=mxL _ _
 have f7:1600*c7^2/T1<=e^3/(10:V)^7:=by
  rw[dLv (by linarith only[a1]:0<T1)];have h1:1600*c7^2*(10:V)^7/e^3<=T1:=mxR _ _
  have m2:=mL h1 (show (0:V)<=e^3/(10:V)^7 by positivity)
  have n5:e^3/(10:V)^7*(1600*c7^2*(10:V)^7/e^3)=1600*c7^2:=(by field_simp[h0.ne']);linarith only[m2,n5]
 set c6:V:=min (1/100) (Sq (e^3/((10:V)^7*36*T1^3)));have h3:0<c6:=ltM (by norm_num) (sqP0.mpr (by positivity));have d1:c6<=1/100:=mnL _ _
 have f1:36*T1^3*c6^2<=e^3/(10:V)^7:=by
  have h1:c6^2<=e^3/((10:V)^7*36*T1^3):=by
   calc
    c6^2<=(Sq (e^3/((10:V)^7*36*T1^3)))^2 :=pL h3.le (mnR _ _) 2
    _=e^3/((10:V)^7*36*T1^3):=sSq (by positivity)
  calc
   36*T1^3*c6^2<=36*T1^3*(e^3/((10:V)^7*36*T1^3)) :=mL h1 (by positivity)
   _=e^3/(10:V)^7:=by field_simp[show T1≠0 by linarith only[a1]]
 set a2:V:=3000*h7^2*(2*Pi)^4*(10:V)^7/e^3;have d5:0<a2:=(by positivity);set W0:V:=max 1 (a2^(1/4:V));have f5:1<=W0:=mxL _ _
 have g4:3000*h7^2*(2*Pi)^4/W0^4<=e^3/(10:V)^7:=by
  have f4:a2<=W0^4:=by
   calc
    a2=a2^((1/4:V)*(4:J)):=by norm_num
    _=(a2^(1/4:V))^4:=by rw[rM d5.le,rN]
    _<=W0^4:=pL (by positivity) (mxR _ _) 4
  have f3:0<=3000*h7^2*(2*Pi)^4:=by positivity
  calc
   3000*h7^2*(2*Pi)^4/W0^4
     <= 3000*h7^2*(2*Pi)^4/a2:=dL f3 d5 f4
   _=e^3/(10:V)^7:=by dsimp only[a2];field_simp[h0.ne',c5.ne',pP.ne']
 set h5:V:=min (1/(8*(d:V))) (e^3/((10:V)^16*(d:V)*(4:V)^d));have h6:0<h5:=ltM (by positivity) (by positivity);have c8:h5<=1/(8*(d:V)):=mnL _ _;have d9:h5<=e^3/((10:V)^16*(d:V)*(4:V)^d):=mnR _ _;set e1:J:=⌈(2:V)/h5⌉₊
 have f8:1<=e1:=by
  have h1:(1:V)<=(2:V)/h5:=by
   rw[oLd h6]
   have n6:h5<=1/16:=c8.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];have m4:(2:V)<=(d:V):=(by exact_mod_cast hd);linarith only[m4])
   linarith only[n6]
  exact_mod_cast (h1.trans (lCl _))
 have g5:(2:V)/h5<=(e1:V):=lCl _;obtain⟨g0,c2,m8,_,e6⟩:=w6 e1 f8;obtain⟨k5,c4,m7,_,m6⟩:=uw 1 le_rfl;obtain⟨g7,h9,k4,_,k2⟩:=uw 12 (by norm_num);set d6:V:=min (h5/2) (h5/(8*(2:V)^e1));have c1:0<d6:=ltM (by positivity) (by positivity);set f0:V:=min (1/100000) (d6/10);have c9:0<f0:=ltM (by norm_num) (by positivity);set k7:V:=(2/3:V)*f0;set k8:V:=(1/3:V)*f0;set m9:V:=(k7-k8)/8;set h4:J:=max 2 (⌈Ex (24*(12*(10:V)^15/e^3+1/4))⌉₊);have c3:2<=h4:=mxL _ _
 have g6:12*(10:V)^15/e^3<=l (h4:V)/24-1/4:=by have m1:⌈Ex (24*(12*(10:V)^15/e^3+1/4))⌉₊<=h4:=mxR _ _;have h1:Ex (24*(12*(10:V)^15/e^3+1/4))<=(h4:V) :=(lCl _).trans (by exact_mod_cast m1);have h2:=lL (eP _) h1;rw[lEx] at h2;linarith only[h2]
 set m:J:=d*h4;have f9:1<=m:=(by dsimp only[m];nlinarith);set r:V:=min (min (1/4) (e^3/(10:V)^14)) (1/(16*(m:V)));have h8:0<r:=ltM (ltM (by norm_num) (by positivity)) (by positivity);have d8:r<=1/4:=(mnL _ _).trans (mnL _ _);have d0:r<=e^3/(10:V)^14:=(mnL _ _).trans (mnR _ _)
 have e2:r*(4*(m:V))<=1/4:=by
  have e8:(0:V)<(m:V):=by exact_mod_cast f9
  calc
   r*(4*(m:V))<=(1/(16*(m:V)))*(4*(m:V)) :=mR (mnR _ _) (by positivity)
   _=1/4:=by field_simp[e8.ne'];ring
 let p:ut:=⟨d,h4,m,e1,m7,k4,m8,e,e9,Y0,k9,c7,T1,c6,W0,h5,g0,k5,g7,d6,k8,k7,f0,m9,r⟩
 obtain⟨X0,e3,f6⟩:=yi p hd c3 rfl h0 m0 d2 h3 f5
  h6 g5 d4 c2 c4 h9 c1 c9 (mnL _ _)
  (mnR _ _) rfl rfl rfl h8 d0
 refine⟨e,X0,h0,o,e3,fun y X hX_ge hy_ge=>?_⟩;have e0:=f6 X hX_ge;have d3:10000<=X:=e0.b0
 have g3:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 set h:J:=⌊Sq (e9*l (X:V))⌋₊;have n8:4<=h:=e0.b1
 by_cases hy_big:4*X<=y
 . refine⟨?_,?_⟩
   . have g2:(Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k)=∅:=by
      rw[Finset.filter_eq_empty_iff];intro z hz;push Not;have n7:=mi.mp hz;exact⟨z+1,mo.mpr ⟨by omega,by omega⟩,qk (by omega) (by omega)⟩
     rw[g2,cEm,c0];positivity
   . have k0:(Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊).filter (q4 y) =Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊:=by
      rw[Finset.filter_eq_self];intro u hu;have n0:=mo.mp hu;have g8:(u:V)<=(3/4:V)*(X:V) :=(by exact_mod_cast n0.2:(u:V)<=(⌊(3/4:V)*(X:V)⌋₊:V)).trans (flL (by positivity));have k3:(4*X:V)<=(y:V):=(by exact_mod_cast hy_big)
      have f2:u<=y:=by exact_mod_cast (by linarith only[g8,k3,g3]:(u:V)<=(y:V))
      exact qk (by omega) f2
     rw[k0,nIo];have g1:⌊(X:V)/2⌋₊<=⌊(3/4:V)*(X:V)⌋₊:=fMn (by linarith);rw[cSb g1];have n4:=sf1 ((3/4:V)*(X:V))
     have n3:=flL (show (0:V)<=(X:V)/2 by positivity)
     have m5:(10000:V)<=(X:V):=(by exact_mod_cast d3);nlinarith only[n4,n3,m5,o]
 . push Not at hy_big
   obtain⟨g9,e4,k1⟩:=vv hd d3 d7 e7
    h3 d1 e0.b2 e0.hX_δ2 hy_ge hy_big n1
   exact⟨zp p hd c3 rfl h0 o d2 d4 a1 f7
    h3 d1 f1 c5 m3 g4 h6 c8 d9 c2 c4 h9
    c1 (mnL _ _) (mnR _ _) c9 (mnL _ _) rfl rfl
    h8 d8 e2 g6 e0 hy_ge e4 g9 n2 e6
    (by simpa using m6) (by simpa using k2),k1⟩
lemma vo {y:J} {Y h m:V} (hY:10000<=Y) (d7:Y<=(y:V)^2/4) (d9:0<h) (hC:0 < m) (h7:∀ k:J,1<=k->(k.divisors.card:V)<=m*(k:V)^h) : (Sq Y/8)/(m*(2*Y)^h) <= (((Io ⌊Y⌋₊ ⌊Y+Sq Y⌋₊).filter (q4 y)).card:V):=by
 have h0:0<Y:=by linarith
 have d1:100<=Sq Y:=by
  rw[show (100:V)=Sq 10000 by norm_num]
  exact sqL hY
 have d3:2*Sq Y<=(y:V):=by
  have h1:Sq (4*Y)<=(y:V):=by have:Sq (4*Y)<=Sq ((y:V)^2):=sqL (by linarith);rwa[Real.sqrt_sq (cNn y)] at this
  rw[sqM (by norm_num),show Sq 4=2 by norm_num] at h1
  exact h1
 let e:=Ic ⌈(3/4:V)*Sq Y⌉₊ ⌊Sq Y⌋₊;let r:=(Io ⌊Y⌋₊ ⌊Y+Sq Y⌋₊).filter (q4 y);let f:J->J:=fun a=>a*(⌊Y/(a:V)⌋₊+1)
 have d2:Sq Y/8<=(e.card:V):=by
  have c1:⌈(3/4:V)*Sq Y⌉₊<=⌊Sq Y⌋₊:=by have h1:(⌈(3/4:V)*Sq Y⌉₊:V)<(3/4:V)*Sq Y+1 :=cl1 (by positivity);have h2:Sq Y-1<(⌊Sq Y⌋₊:V):=sf1 _;exact_mod_cast (by linarith:(⌈(3/4:V)*Sq Y⌉₊:V)<=(⌊Sq Y⌋₊:V))
  have hc:e.card=⌊Sq Y⌋₊+1-⌈(3/4:V)*Sq Y⌉₊:=nIc _ _
  have e0:(e.card:V)=(⌊Sq Y⌋₊:V)+1-(⌈(3/4:V)*Sq Y⌉₊:V):=by rw[hc,cSb (by omega:⌈(3/4:V)*Sq Y⌉₊<=⌊Sq Y⌋₊+1)];push_cast;ring
  have h1:(⌈(3/4:V)*Sq Y⌉₊:V)<(3/4:V)*Sq Y+1 :=cl1 (by positivity);have h2:Sq Y-1<(⌊Sq Y⌋₊:V):=sf1 _;linarith
 have h4:∀ a∈e,f a∈r:=by
  intro a ha;simp only[e,mi] at ha;have d5:(3/4:V)*Sq Y<=(a:V) :=(lCl _).trans (by exact_mod_cast ha.1);have d6:(a:V)<=Sq Y :=(by exact_mod_cast ha.2:(a:V)<=(⌊Sq Y⌋₊:V)).trans (flL (by positivity));have o:(0:V)<(a:V):=(by linarith)
  have a2:1<=a:=by exact_mod_cast (by linarith:(1:V)<=(a:V))
  have h6:a<=y:=by exact_mod_cast (by linarith:(a:V)<=(y:V))
  have h5:⌊Y/(a:V)⌋₊+1<=y:=by
   have h7:Y/(a:V)<=(4/3:V)*Sq Y:=(by rw[dLv o];have c4:Sq Y*Sq Y=Y:=Real.mul_self_sqrt h0.le;nlinarith);have c9:(⌊Y/(a:V)⌋₊:V)<=Y/(a:V):=flL (by positivity);have c7:((⌊Y/(a:V)⌋₊+1:J):V)<=(y:V):=(by push_cast;linarith);exact_mod_cast c7
  have c5:q4 y (f a) :=vk (qk a2 h6) (qk (sPs _) h5);have a1:Y<(f a:V):=(by dsimp only[f];rw[cMl,cAd,c1n];have c6:Y/(a:V)<(⌊Y/(a:V)⌋₊:V)+1:=sf2 _;have:=mul_lt_mul_of_pos_left c6 o;rwa[mDc _ o.ne'] at this)
  have h9:(f a:V)<=Y+Sq Y:=by dsimp only[f];rw[cMl,cAd,c1n];have c9:(⌊Y/(a:V)⌋₊:V)<=Y/(a:V):=flL (by positivity);have h1:(a:V)*((⌊Y/(a:V)⌋₊:V)+1)<=(a:V)*(Y/(a:V)+1) :=mL (by linarith) o.le;have h2:(a:V)*(Y/(a:V)+1)=Y+(a:V):=(by rw[mul_add,mDc _ o.ne',mul_one]);linarith
  refine mf.mpr ⟨mo.mpr ⟨?_,lfl h9⟩,c5⟩;have c3:(⌊Y⌋₊:V)<=Y:=flL h0.le;exact_mod_cast (lt_of_le_of_lt c3 a1)
 have d8:(e.card:V)<=(r.card:V)*(m*(2*Y)^h):=by
  have h3:(e.card:V)=∑ k∈r,((e.filter (fun a=>f a=k)).card:V):=(by have h1:=(Finset.sum_fiberwise_of_maps_to (s:=e) (t:=r) (g:=f) h4 (fun _=>(1:V))).symm;simpa using h1);rw[h3]
  calc
   ∑ k∈r,((e.filter (fun a=>f a=k)).card:V)
     <= ∑ _k∈r,(m*(2*Y)^h):=by
      refine sls fun k hk=>?_;have h8:=mo.mp (mf.mp hk).1;have c8:1<=k:=(mf.mp hk).2.1
      have c2:e.filter (fun a=>f a=k)⊆k.divisors:=by intro a ha;have d0:f a=k:=(mf.mp ha).2;exact Nat.mem_divisors.mpr ⟨⟨⌊Y/(a:V)⌋₊+1,d0.symm⟩,by omega⟩
      have d4:(k:V)<=2*Y:=by
       have h1:(k:V)<=Y+Sq Y :=(by exact_mod_cast h8.2:(k:V)<=(⌊Y+Sq Y⌋₊:V)).trans (flL (by positivity));have h2:Sq Y<=Y:=(by have c4:Sq Y*Sq Y=Y:=Real.mul_self_sqrt h0.le;nlinarith);linarith
      calc
       ((e.filter (fun a=>f a=k)).card:V)
         <= (k.divisors.card:V):=by exact_mod_cast cl c2
       _<=m*(k:V)^h:=h7 k c8
       _<=m*(2*Y)^h:=by gcongr
   _=(r.card:V)*(m*(2*Y)^h):=by simp
 rw[dLv (by positivity)];linarith
private lemma yo {y h X:J} {ρ Y:V}
  (c8:10000<=X) (e:0<Y) (c1:X=⌊Sq Y⌋₊)
  (c9:(((Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k)).card:V) <=(ρ/8)*(X:V))
  (e1:(ρ/4)*(X:V) <=(((Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊).filter (q4 y)).card:V)) :
  let U:=(Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊).filter (q4 y)
  let BadZ:=(Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k)
  (∀ u∈U,⌊Y/(u:V)⌋₊∈Ic X (3*X-1)) /\
  (ρ/8)*(X:V)<=((U.filter (fun(u:J)=>⌊Y/(u:V)⌋₊∉BadZ)).card:V):=by
 intro U BadZ
 have h5:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have c6:(X:V)<=Sq Y:=by rw[c1];exact flL (by positivity)
 have c5:Sq Y<(X:V)+1:=(by rw[c1];exact sf2 _);have h7:0<Sq Y:=sqP0.mpr e;have h9:(X:V)^2<=Y:=(by have:=pL h5.le c6 2;rwa[sSq e.le] at this);let m:J->J:=fun u=>⌊Y/(u:V)⌋₊
 have h6:∀ u∈U,m u∈Ic X (3*X-1):=by
  intro u hu;have h4:=mo.mp (mf.mp hu).1
  have d4:(X:V)/2<(u:V):=by have h1:(⌊(X:V)/2⌋₊:V)+1<=(u:V):=(by exact_mod_cast h4.1);linarith[sf2 ((X:V)/2)]
  have d3:(u:V)<=(3/4:V)*(X:V) :=(by exact_mod_cast h4.2:(u:V)<=(⌊(3/4:V)*(X:V)⌋₊:V)).trans (flL (by positivity));have h3:(0:V)<(u:V):=(by linarith);refine mi.mpr ⟨?_,?_⟩
  . refine lfl ?_;rw[lDv h3];have h1:(X:V)*(u:V)<=(3/4:V)*(X:V)^2:=(by nlinarith only[d3,h5]);nlinarith only[h1,h9]
  . have a2:Y/(u:V)<=((3*X-1:J):V):=by
     rw[dLv h3]
     have e0:Y<((X:V)+1)^2:=by have:=pow_lt_pow_left₀ c5 h7.le (by norm_num:2≠0);rwa[sSq e.le] at this
     have a1:(10000:V)<=(X:V):=(by exact_mod_cast c8);rw[cSb (by omega:1<=3*X),cMl,cOf,c1n];nlinarith only[e0,d4,a1]
    exact Nat.floor_le_of_le a2
 have c2:Set.InjOn m (U:Set J):=by
  intro u1 e3 u2 e2 e4
  by_contra hne
  wlog a2:u1<u2 generalizing u1 u2
  . exact this e2 e3 e4.symm (Ne.symm hne) (by omega)
  have h0:=mo.mp (mf.mp e3).1;have c4:=mo.mp (mf.mp e2).1
  have d1:(u1:V)<=(3/4:V)*Sq Y :=((by exact_mod_cast h0.2:(u1:V)<=(⌊(3/4:V)*(X:V)⌋₊:V)).trans
    (flL (by positivity))).trans (by linarith)
  have d0:(u2:V)<=(3/4:V)*Sq Y :=((by exact_mod_cast c4.2:(u2:V)<=(⌊(3/4:V)*(X:V)⌋₊:V)).trans
    (flL (by positivity))).trans (by linarith)
  have r:(0:V)<(u1:V):=by
   have:(X:V)/2<(u1:V):=by
    have:(⌊(X:V)/2⌋₊:V)+1<=(u1:V):=by exact_mod_cast h0.1
    linarith[sf2 ((X:V)/2)]
   linarith
  have o:(0:V)<(u2:V):=by linarith[show (u1:V)<(u2:V) by exact_mod_cast a2]
  have d8:1<Y/(u1:V)-Y/(u2:V):=by
   have c7:Y/(u1:V)-Y/(u2:V)=Y*((u2:V)-(u1:V))/((u1:V)*(u2:V)):=(by field_simp[r.ne',o.ne']);rw[c7,lt_div_iff₀ (mPs r o)]
   have c3:(1:V)<=(u2:V)-(u1:V):=by
    have:u1+1<=u2:=a2
    have:(u1:V)+1<=(u2:V):=by exact_mod_cast this
    linarith
   have d5:(u1:V)*(u2:V)<=(9/16:V)*Y:=by have h1:(u1:V)*(u2:V)<=((3/4:V)*Sq Y)*((3/4:V)*Sq Y) :=mLm d1 d0 o.le (by positivity);have e9:Sq Y*Sq Y=Y:=Real.mul_self_sqrt e.le;nlinarith only[h1,e9]
   nlinarith only[d5,c3,e]
  have e7:Y/(u1:V)-1<(m u1:V):=sf1 _;have e6:(m u2:V)<=Y/(u2:V):=flL (by positivity);have e8:(m u1:V)=(m u2:V):=(by exact_mod_cast e4);linarith only[d8,e7,e6,e8]
 refine⟨h6,?_⟩;set h2:=U.filter (fun u=>m u∉BadZ)
 have d6:U.card=h2.card+(U.filter (fun u=>m u∈BadZ)).card:=by have h1:=Finset.card_filter_add_card_filter_not (s:=U) (p:=fun u=>m u∉BadZ);have e5:U.filter (fun u=>¬(m u∉BadZ))=U.filter (fun u=>m u∈BadZ):=(by ext u;simp);rw[e5] at h1;dsimp only[h2];omega
 have h8:(U.filter (fun u=>m u∈BadZ)).card<=BadZ.card:=by
  have d7:Set.InjOn m (U.filter (fun u=>m u∈BadZ):Set J) :=c2.mono (by exact_mod_cast fs _ U);rw[<-Finset.card_image_of_injOn d7];refine cl fun z hz=>?_
  rcases Finset.mem_image.mp hz with ⟨u,hu,rfl⟩
  exact (mf.mp hu).2
 have d2:(U.card:V)=(h2.card:V)+((U.filter (fun u=>m u∈BadZ)).card:V):=(by exact_mod_cast d6);have d9:((U.filter (fun u=>m u∈BadZ)).card:V)<=(BadZ.card:V):=(by exact_mod_cast h8);linarith only[e1,c9,d2,d9]
lemma vn {d y X0:J} {ρ Y h9 m r:V}
  (hd:2<=d) (k0:0<ρ) (g6:10000<=X0)
  (e9:0<h9) (d1:h9<=1/4) (f3:0 < m) (g8:0<r)
  (e7:(y:V)^2/4<Y) (c9:Y<=(y:V)^d)
  (d0:X0<=⌊Sq Y⌋₊)
  (g7:∀(y' X':J),X0<=X'->(X':V)^((2:V)/(d:V))<=(y':V) ->
   let h':J:=⌊Sq (h9*l (X':V))⌋₊
   let c1:=(Ic X' (3*X'-1)).filter (fun z=>∀ k∈Io z (z+h'),¬q4 y' k)
   (c1.card:V)<=(ρ/8)*(X':V) /\
   (ρ/4)*(X':V)<=(((Io ⌊(X':V)/2⌋₊ ⌊(3/4:V)*(X':V)⌋₊).filter (q4 y')).card:V))
  (f1:∀ k:J,1<=k->(k.divisors.card:V)<=r*(k:V)^m) :
  let X:J:=⌊Sq Y⌋₊
  let h:J:=⌊Sq (h9*l (X:V))⌋₊
  ((ρ/16)*Sq Y)/(r*(2*Y)^m) <=(((Io ⌊Y⌋₊ ⌊Y+(h:V)*Sq Y⌋₊).filter (q4 y)).card:V):=by
 intro X h;have a2:10000<=X:=g6.trans d0
 have h7:(0:V)<(X:V):=by exact_mod_cast (by omega:0<X)
 have h4:0<Y:=lt_of_le_of_lt (by positivity) e7;have d2:(X:V)<=Sq Y:=flL (by positivity);have f4:Sq Y<(X:V)+1:=sf2 _;have c4:0<Sq Y:=sqP0.mpr h4;have h8:(X:V)^2<=Y:=(by have:=pL h7.le d2 2;rwa[sSq h4.le] at this)
 have c5:(X:V)^((2:V)/(d:V))<=(y:V):=by
  have d7:(0:V)<(y:V):=by
   have:(0:V)<(y:V)^d:=ltL h4 c9
   by_contra h0;push Not at h0
   have f6:y=0:=by exact_mod_cast lAs h0 (cNn y)
   subst f6;simp[show d≠0 by omega] at this
  have e0:(0:V)<(d:V):=by exact_mod_cast (by omega:0<d)
  have h1:(X:V)^(2:V)<=(y:V)^(d:V):=by have h2:(X:V)^(2:V)=(X:V)^(2:J):=rN _ 2;have h3:(y:V)^(d:V)=(y:V)^d:=rN _ d;rw[h2,h3];exact h8.trans c9
  have h2:=rL (by positivity) h1 (show (0:V)<=1/(d:V) by positivity)
  rw[<-rM h7.le,<-rM d7.le,mul_one_div,mul_one_div_cancel e0.ne',rp1] at h2;exact h2
 obtain⟨d6,e8⟩:=g7 y X d0 c5;set U:=(Io ⌊(X:V)/2⌋₊ ⌊(3/4:V)*(X:V)⌋₊).filter (q4 y);set c1:=(Ic X (3*X-1)).filter (fun z=>∀ k∈Io z (z+h),¬q4 y k);let zf:J->J:=fun u=>⌊Y/(u:V)⌋₊;obtain⟨c3,f2⟩:=yo a2 h4 rfl d6 e8;set o:=U.filter (fun u=>zf u∉c1)
 have e:∀ u∈o,∃ v∈Io (zf u) (zf u+h),q4 y v:=by
  intro u hu;have c6:u∈U:=(mf.mp hu).1;have d3:zf u∉c1:=(mf.mp hu).2;have d4:=c3 u c6
  by_contra hnone
  push Not at hnone;exact d3 (mf.mpr ⟨d4,hnone⟩)
 let vf:J->J:=fun u=>if hu:u∈o then (e u hu).choose else 1;let h6:=(Io ⌊Y⌋₊ ⌊Y+(h:V)*Sq Y⌋₊).filter (q4 y)
 have e4:∀ u∈o,u*vf u∈h6:=by
  intro u hu;have c8:=(e u hu).choose_spec;have e2:vf u=(e u hu).choose:=dif_pos hu;rw[e2];have c2:=mo.mp c8.1;have e1:q4 y (e u hu).choose:=c8.2;have c6:u∈U:=(mf.mp hu).1;have c7:q4 y u:=(mf.mp c6).2;have d8:=mo.mp (mf.mp c6).1;have h5:(0:V)<(u:V):=(by exact_mod_cast c7.1)
  have e3:(u:V)<=Sq Y :=((by exact_mod_cast d8.2:(u:V)<=(⌊(3/4:V)*(X:V)⌋₊:V)).trans
    (flL (by positivity))).trans (by linarith)
  have g3:Y<((u*(e u hu).choose:J):V):=by rw[cMl];have f7:(zf u:V)+1<=((e u hu).choose:V):=(by exact_mod_cast c2.1);have g0:Y/(u:V)<((e u hu).choose:V):=ltL (sf2 _) f7;have:=mul_lt_mul_of_pos_left g0 h5;rwa[mDc _ h5.ne'] at this
  have g1:((u*(e u hu).choose:J):V)<=Y+(h:V)*Sq Y:=by rw[cMl];have k2:((e u hu).choose:V)<=(zf u:V)+(h:V):=(by exact_mod_cast c2.2);have k3:(zf u:V)<=Y/(u:V):=flL (by positivity);have h1:(u:V)*((e u hu).choose:V)<=(u:V)*(Y/(u:V)+(h:V)) :=mL (by linarith) h5.le;rw[mul_add,mDc _ h5.ne'] at h1;have h2:(u:V)*(h:V)<=(h:V)*Sq Y:=(by rw[mCm];exact mL e3 (cNn h));linarith
  refine mf.mpr ⟨mo.mpr ⟨?_,lfl g1⟩,vk c7 e1⟩;exact_mod_cast (lt_of_le_of_lt (flL h4.le) g3)
 have e6:(h:V)<=Sq Y:=by
  have h1:(h:V)<=Sq (h9*l (X:V)):=flL (by positivity);have e5:l (X:V)<=(X:V):=lTr (lSb1 h7) (by linarith)
  have h2:Sq (h9*l (X:V))<=Sq Y:=by
   refine sqL ?_
   have g4:(X:V)<=Y:=by
    have g5:(1:V)<=(X:V):=by exact_mod_cast (by omega:1<=X)
    nlinarith only[g5,h8]
   have d5:0<=l (X:V) :=lN (by exact_mod_cast (by omega:1<=X):(1:V)<=(X:V));nlinarith only[e5,e9,d1,d5,g4]
  exact h1.trans h2
 have k1:(o.card:V)<=(h6.card:V)*(r*(2*Y)^m):=by
  have a1:=(Finset.sum_fiberwise_of_maps_to (s:=o) (t:=h6) (g:=fun u=>u*vf u)
   e4 (fun _=>(1:V))).symm
  simp only[sCn,nsmul_eq_mul,mul_one] at a1;rw[a1]
  calc
   ∑ k∈h6,(({x∈o | x*vf x=k}).card:V)
     <= ∑ _k∈h6,(r*(2*Y)^m):=by
      refine sls fun k hk=>?_;have d9:=mo.mp (mf.mp hk).1;have g2:1<=k:=(mf.mp hk).2.1
      have f0:{x∈o | x*vf x=k}⊆k.divisors:=by intro u hu;have f8:u*vf u=k:=(mf.mp hu).2;exact Nat.mem_divisors.mpr ⟨⟨vf u,f8.symm⟩,by omega⟩
      have g9:(k:V)<=2*Y:=by
       have h1:(k:V)<=Y+(h:V)*Sq Y :=(by exact_mod_cast d9.2:(k:V)<=(⌊Y+(h:V)*Sq Y⌋₊:V)).trans
         (flL (by positivity))
       have h2:(h:V)*Sq Y<=Y:=(by have f9:Sq Y*Sq Y=Y:=Real.mul_self_sqrt h4.le;nlinarith only[e6,f9,c4]);linarith only[h1,h2]
      calc
       (({x∈o | x*vf x=k}).card:V)
         <= (k.divisors.card:V):=by exact_mod_cast cl f0
       _<=r*(k:V)^m:=f1 k g2
       _<=r*(2*Y)^m:=by gcongr
   _=(h6.card:V)*(r*(2*Y)^m):=by simp
 have f5:Sq Y/2<=(X:V):=by
  have:(10000:V)<=(X:V):=by exact_mod_cast a2
  linarith
 rw[dLv (by positivity)];nlinarith
private lemma wr
  {d y n r X0:J} {ρ e m h3:V}
  (g7:2<=d) (f9:0<ρ) (f8:10000<=X0)
  (h6:0<e) (c3:e<=1/4) (c2:0 < m) (c7:0<h3)
  (e1:20000<=y) (g1:4*X0<=y) (f0:1024<=r) (a1:r<=y^d)
  (c1:(y:V)^2/4<(r:V)/2)
  (f1:∀ {k:J},q4 y k->k<=y^d->k∣n)
  (g3:∀ k:J,1<=k->(k.divisors.card:V)<=h3*(k:V)^m)
  (g8:∀(y' X':J),X0<=X'->(X':V)^((2:V)/(d:V))<=(y':V) ->
   let h':J:=⌊Sq (e*l (X':V))⌋₊
   let BadZ:=(Ic X' (3*X'-1)).filter (fun z=>∀ k∈Io z (z+h'),¬q4 y' k)
   (BadZ.card:V)<=(ρ/8)*(X':V) /\
   (ρ/4)*(X':V)<=(((Io ⌊(X':V)/2⌋₊ ⌊(3/4:V)*(X':V)⌋₊).filter (q4 y')).card:V)) :
  (ρ*Ex (-12)/(256*h3))*(r:V)^(-m-3*e) <=∑ k∈(Ic 1 r).filter (·∣n),((r-1).choose (k-1):V)/(2:V)^r:=by
 have h5:(1024:V)<=(r:V):=(by exact_mod_cast f0);set Y:V:=(r:V)/2;have o:0<Y:=(by dsimp only[Y];linarith);have h4:2*Y=(r:V):=(by dsimp only[Y];ring);have e2:Sq Y*Sq 2=Sq (r:V):=(by rw[<-sqM o.le,mCm,h4])
 have e3:Sq 2<=2:=by rw[show (2:V)=Sq 4 by norm_num];exact sqL (by norm_num)
 have f7:Y<=(y:V)^d:=by have k2:(r:V)<=(y:V)^d:=(by exact_mod_cast a1);dsimp only[Y];linarith
 set X:J:=⌊Sq Y⌋₊
 have e0:X0<=X:=by
  have g9:(y:V)/2<Sq Y:=by
   have h1:Sq ((y:V)^2/4)<Sq Y:=Real.sqrt_lt_sqrt (by positivity) c1
   have h2:Sq ((y:V)^2/4)=(y:V)/2:=by rw[Real.sqrt_div (by positivity),Real.sqrt_sq (cNn y),show Sq 4=2 by norm_num]
   linarith
  have k0:(X0:V)<=(y:V)/4:=by
   have:(4*X0:V)<=(y:V):=by exact_mod_cast g1
   linarith
  have k3:Sq Y-1<(X:V):=sf1 _
  have:(20000:V)<=(y:V):=by exact_mod_cast e1
  exact_mod_cast (by linarith:(X0:V)<=(X:V))
 have d1:=vn g7 f9 f8 h6 c3 c2 c7
  c1 f7 e0 g8 g3
 dsimp only at d1;rw[h4] at d1;set h:J:=⌊Sq (e*l (X:V))⌋₊;set K3:=(Io ⌊Y⌋₊ ⌊Y+(h:V)*Sq Y⌋₊).filter (q4 y);set Δ:V:=(h:V)*Sq Y
 have h0:(0:V)<(X:V):=by exact_mod_cast (show 0<X by omega)
 have h8:(10000:V)<=(X:V):=(by exact_mod_cast (f8.trans e0));have h9:(X:V)<=Sq Y:=flL (by positivity);have d6:0<=l (X:V):=lN (by linarith);have a2:(h:V)<=Sq (e*l (X:V)):=flL (by positivity)
 have c6:Δ<=(r:V)/32:=by
  have e5:l (X:V)<=4*(X:V)^(1/4:V):=by have h1:=lSb1 (rp0 h0 (1/4:V));rw[lRp h0] at h1;linarith
  have g4:(X:V)^(1/4:V)<=(X:V)/1000:=by
   have h1:(1000:V)<=(X:V)^(3/4:V):=by
    have k1:(10000:V)^(3/4:V)<=(X:V)^(3/4:V) :=rL (by norm_num) h8 (by norm_num)
    have k4:(10000:V)^(3/4:V)=1000:=by
     rw[show (10000:V)=(10:V)^(4:V) by norm_num,<-rM (by norm_num)]
     norm_num
    linarith
   have g2:(X:V)^(1/4:V)*(X:V)^(3/4:V)=(X:V):=(by rw[<-rA h0];norm_num);nlinarith only[h1,g2,rp0 h0 (1/4:V)]
  have c9:(h:V)<=Sq Y/16:=by
   have e9:e*l (X:V)<=(Sq Y/16)^2:=by have d7:(X:V)^2<=Y:=(by have:=pL h0.le h9 2;rwa[sSq o.le] at this);have e8:Sq Y^2=Y:=sSq o.le;rw[dPw,e8];nlinarith only[e5,g4,c3,h6,d6,d7,h8]
   exact a2.trans ((sqL e9).trans (by rw[Real.sqrt_sq (by positivity)]))
  have e8:Sq Y*Sq Y=Y:=Real.mul_self_sqrt o.le;dsimp only[Δ,Y] at *
  nlinarith only[c9,e8,sqN Y]
 have e7:K3⊆(Ic 1 r).filter (·∣n):=by
  intro k hk;have h7:=mo.mp (mf.mp hk).1;have d9:=(mf.mp hk).2
  have c4:k<=r:=by have h1:(k:V)<=Y+Δ :=(by exact_mod_cast h7.2:(k:V)<=(⌊Y+(h:V)*Sq Y⌋₊:V)).trans (flL (by positivity));exact_mod_cast (by linarith only[h1,c6,h4,h5]:(k:V)<=(r:V))
  exact mf.mpr ⟨mi.mpr ⟨d9.1,c4⟩,f1 d9 (c4.trans a1)⟩
 have e6:Ex (-12)*(r:V)^(-3*e)<=Ex (-6*(Δ+1)^2/(r:V)):=by
  have d0:(X:V)<=(r:V)^(1/2:V):=by have h1:Sq Y<=Sq (r:V):=sqL (by dsimp only[Y];linarith only[h5]);rw[Real.sqrt_eq_rpow (r:V)] at h1;exact h9.trans h1
  have c8:l (X:V)<=(1/2:V)*l (r:V):=by have:=lL h0 d0;rwa[lRp (by linarith only[h5])] at this
  have g0:Δ^2<=e*l (X:V)*((r:V)/2):=by
   dsimp only[Δ];rw[mPw,sSq o.le]
   have g6:(h:V)^2<=e*l (X:V):=by have:=pL (cNn h) a2 2;rwa[sSq (by positivity)] at this
   exact mR g6 o.le
  have d4:(r:V)^(-3*e)=Ex ((-3*e)*l (r:V)):=by rw[rDf (by linarith only[h5]),mCm]
  rw[d4,<-eAd];refine eLe.mpr ?_;rw[lDv (by linarith only[h5]:(0:V)<(r:V))];have h1:(Δ+1)^2<=2*Δ^2+2:=(by nlinarith only[sq0 (Δ - 1)]);have g5:(1:V)<=(r:V):=(by linarith only[h5])
  have f3:12*Δ^2<=3*e*l (r:V)*(r:V):=by
   have d5:=mL c8
    (mPs h6 (by linarith only[h5]:(0:V)<(r:V)/2)).le
   linarith only[g0,d5]
  linarith only[h1,f3,g5]
 have d8:∀ k∈K3,(1/(8*Sq (r:V)))*(Ex (-12)*(r:V)^(-3*e)) <=((r-1).choose (k-1):V)/(2:V)^r:=by
  intro k hk;have h7:=mo.mp (mf.mp hk).1;have f5:Y<(k:V):=ltL (sf2 Y) (by exact_mod_cast h7.1);have f4:(k:V)<=Y+Δ :=(by exact_mod_cast h7.2:(k:V)<=(⌊Y+(h:V)*Sq Y⌋₊:V)).trans (flL (by positivity));have c5:0<=Δ:=(by positivity);have f6:|(k:V)-(r:V)/2|<=Δ :=abs_le.mpr ⟨by linarith only[f5,h4,c5],by linarith only[f4,h4]⟩
  exact (mL e6 (by positivity)).trans
   (uh (by omega) c5 c6 f6).2.2
 calc
  (ρ*Ex (-12)/(256*h3))*(r:V)^(-m-3*e)
    <= (((ρ/16)*Sq Y)/(h3*(r:V)^m)) *((1/(8*Sq (r:V)))*(Ex (-12)*(r:V)^(-3*e))):=by
     have d2:0<Sq Y:=sqP0.mpr o;have d3:0<Sq 2:=sqP0.mpr (by norm_num);have e4:0<(r:V)^m:=rp0 (by linarith only[h5]) _
     have f2:(r:V)^(-m-3*e)=((r:V)^m)⁻¹*(r:V)^(-3*e):=by rw[sub_eq_add_neg,rA (by linarith only[h5]),Real.rpow_neg (by linarith only[h5]),neg_mul]
     rw[f2,<-e2];have hl:((ρ/16)*Sq Y)/(h3*(r:V)^m) *(1/(8*(Sq Y*Sq 2))*(Ex (-12)*(r:V)^(-3*e))) =(ρ*Ex (-12)/(128*Sq 2*h3)) *(((r:V)^m)⁻¹*(r:V)^(-3*e)):=(by field_simp[d2.ne',d3.ne',c7.ne',e4.ne'];ring);rw[hl];gcongr;linarith only[e3]
  _<=(K3.card:V)*((1/(8*Sq (r:V)))*(Ex (-12)*(r:V)^(-3*e))) :=mR d1 (by positivity)
  _=∑ _k∈K3,((1/(8*Sq (r:V)))*(Ex (-12)*(r:V)^(-3*e))):=by simp
  _<=∑ k∈K3,((r-1).choose (k-1):V)/(2:V)^r:=sls d8
  _<=_:=ssn e7 fun _ _ _=>by positivity
end S3b
end MO362458
open MO362458 Filter BigOperators
open scoped Classical
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362458.main) := by
 rintro⟨R,a,c,K,C,ha,hc,hK,hC,k2,n4⟩;set d:J:=max 2 (⌈a⌉₊+1);have n5:2<=d:=mxL _ _
 have p2:a<(d:V):=by have h1:a<=(⌈a⌉₊:V):=lCl a;have h2:(⌈a⌉₊:V)+1<=(d:V):=(by exact_mod_cast mxR 2 (⌈a⌉₊+1));linarith
 set e:V:=c/4;set c3:V:=min (1/4:V) (c/12);have o:0<e:=(by positivity);have c1:0<c3:=ltM (by norm_num) (by positivity);have g0:c3<=1/4:=mnL _ _;have f9:e+3*c3<=c/2:=(by have:c3<=c/12:=mnR _ _;dsimp only[e];linarith);obtain⟨h0,d5,k5⟩:=y4 o;obtain⟨ρ,X0,n7,_hρ1,r1,r4⟩:=vh d n5 c3 c1
 set h:V:=min ((1:V)/(2:V)^1024)
  (min ((1/32:V)*Ex (-24))
   (min (Ex (-24)/(128*h0)) (ρ*Ex (-12)/(256*h0))))
 have h7:0<h:=by refine ltM (by positivity) (ltM (by positivity) (ltM (by positivity) (by positivity)))
 rw[eAt] at n4;obtain⟨N1,r3⟩:=n4;have e0:Tendsto (fun n:J=>(R n:V)^(c/2)) atTop atTop :=(tendsto_rpow_atTop (by positivity:0<c/2)).comp (tendsto_natCast_atTop_atTop.comp k2);obtain⟨N2,r2⟩:=(eAt.mp (e0.eventually_gt_atTop (C/h)))
 have d9:∃ Y1:J,20000<=Y1/\4*X0<=Y1/\2*max N1 N2<=Y1 /\∀ y:J,Y1<=y->K*((d:V)*(y:V)*l (y:V))^a<=(y:V)^d:=by
  set h3:V:=(d:V)-a;have r8:0<h3:=(by dsimp only[h3];linarith);have h1:Tendsto (fun x:V=>l x/x^(h3/(2*a))) atTop (nhds 0) :=isLittleO_log_rpow_atTop (by positivity:0<h3/(2*a)) |>.tendsto_div_nhds_zero;obtain⟨M1,r6⟩:=eAt.mp (h1.eventually (gt_mem_nhds (by norm_num:(0:V)<1)));have h2:Tendsto (fun x:V=>x^(h3/2)) atTop atTop :=tendsto_rpow_atTop (by positivity:0<h3/2);obtain⟨M2,r5⟩:=eAt.mp (h2.eventually_ge_atTop (K*(d:V)^a));set Y1:J:=max (max 20000 (4*X0)) (max (2*max N1 N2) (max ⌈max M1 M2⌉₊ 2));refine⟨Y1,lTr (mxL _ _) (mxL _ _),lTr (mxR _ _) (mxL _ _),lTr (mxL _ _) (mxR _ _),fun y hy=>?_⟩
  have g3:M1<=(y:V):=(mxL M1 M2).trans ((lCl _).trans
   (by exact_mod_cast (lTr (lTr (mxL _ _) (mxR _ _)) (lTr (mxR _ _) hy))))
  have g2:M2<=(y:V):=(mxR M1 M2).trans ((lCl _).trans
   (by exact_mod_cast (lTr (lTr (mxL _ _) (mxR _ _)) (lTr (mxR _ _) hy))))
  have h8:(0:V)<(y:V):=by exact_mod_cast (show 0<y by omega)
  have g9:l (y:V)<=(y:V)^(h3/(2*a)):=(by have n1:=r6 (y:V) g3;rw[dLt (rp0 h8 _)] at n1;exact n1.le);have r7:K*(d:V)^a<=(y:V)^(h3/2):=r5 (y:V) g2
  have m1:(d:V)*(y:V)*l (y:V)<=(d:V)*(y:V)^(1+h3/(2*a)):=by
   rw[rA h8,rp1]
   have m2:(0:V)<(d:V):=by exact_mod_cast (by omega:0<d)
   have:=mL g9 (mPs m2 h8).le;linarith
  have g7:((d:V)*(y:V)*l (y:V))^a <=(d:V)^a*(y:V)^(a+h3/2):=by
   have g8:0<=(d:V)*(y:V)*l (y:V):=by
    have:(1:V)<=(y:V):=by exact_mod_cast (show 1<=y by omega)
    have:=lN this;positivity
   calc
    ((d:V)*(y:V)*l (y:V))^a
      <= ((d:V)*(y:V)^(1+h3/(2*a)))^a:=rL g8 m1 ha.le
    _=(d:V)^a*((y:V)^(1+h3/(2*a)))^a:=mRp (by positivity) (by positivity)
    _=(d:V)^a*(y:V)^(a+h3/2):=by rw[<-rM h8.le];congr 2;field_simp[ha.ne']
  calc
   K*((d:V)*(y:V)*l (y:V))^a
     <= K*((d:V)^a*(y:V)^(a+h3/2)):=mL g7 hK.le
   _=(K*(d:V)^a)*(y:V)^(a+h3/2):=by ring
   _<=(y:V)^(h3/2)*(y:V)^(a+h3/2):=by gcongr
   _=(y:V)^(d:V):=by rw[<-rA h8];congr 1;dsimp only[h3];ring
   _=(y:V)^d:=rN _ d
 obtain⟨y,e1,n8,s0,g1⟩:=d9;have f0:=g1 y le_rfl;set B:J:=y^d;set n:J:=ua y B;have d3:0<n:=vd y B;have m9:y<=B:=Nat.le_self_pow (by omega:d≠0) y
 have f6:max N1 N2<=n:=by have h1:=zi (y:=y) (B:=B) (by omega);omega
 obtain⟨c7,e6,k7⟩:=r3 n (lTr (mxL _ _) f6);have e5:C/h<(R n:V)^(c/2):=r2 n (lTr (mxR _ _) f6)
 have d8:R n<=B:=by
  have e9:(n:V)<=((B:V)^y):=by exact_mod_cast z7 y B (Nat.one_le_pow d y (by omega))
  have m0:l (n:V)<=(d:V)*(y:V)*l (y:V):=by
   calc
    l (n:V)<=l ((B:V)^y):=lL (by exact_mod_cast d3) e9
    _=(y:V)*l (B:V):=lPw _ y
    _=(y:V)*l ((y:V)^d):=by dsimp only[B];push_cast;rfl
    _=(d:V)*(y:V)*l (y:V):=by rw[lPw];ring
  have h1:(R n:V)<=K*((d:V)*(y:V)*l (y:V))^a:=by refine e6.trans (mL ?_ hK.le);exact rL (lN (by exact_mod_cast d3)) m0 ha.le
  have h2:(R n:V)<=(B:V):=(by dsimp only[B];rw[cPw];exact h1.trans f0);exact_mod_cast h2
 have k9:∀(r:J) (c4:0<r),r<=R n ->h*(R n:V)^(-(c/2)) <=OMA.S_mo_362458.eventProbability (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) c4):=by
  intro r c4 e3;have p4:1<=r:=c4;have h6:(0:V)<(R n:V):=(by exact_mod_cast c7);have c8:(1:V)<=(R n:V):=(by exact_mod_cast c7)
  have a2:(R n:V)^(-(c/2))<=1:=by
   calc
    (R n:V)^(-(c/2))<=(R n:V)^(0:V) :=rE c8 (by linarith)
    _=1:=rZ _
  have d1:=u7 d3 c4
  by_cases hr1024:r<1024
  ·
   have m3:1∈(Ic 1 r).filter (·∣n) :=mf.mpr ⟨mi.mpr ⟨le_rfl,p4⟩,one_dvd n⟩
   have n9:(1:V)/(2:V)^1024<=∑ k∈(Ic 1 r).filter (·∣n),((r-1).choose (k-1):V)/(2:V)^r:=by
    calc
     (1:V)/(2:V)^1024<=(1:V)/(2:V)^r :=oD (by positivity) (pR (by norm_num) (by omega))
     _=((r-1).choose (1-1):V)/(2:V)^r:=by simp
     _<=∑ k∈(Ic 1 r).filter (·∣n),((r-1).choose (k-1):V)/(2:V)^r :=Finset.single_le_sum (f:=fun k=>((r-1).choose (k-1):V)/(2:V)^r)
         (fun _ _=>by positivity) m3
   have r0:h<=(1:V)/(2:V)^1024:=mnL _ _
   calc
    h*(R n:V)^(-(c/2))<=h*1:=mL a2 h7.le
    _=h:=mul_one _
    _<=(1:V)/(2:V)^1024:=r0
    _<=_:=n9.trans d1
  push Not at hr1024;have d2:(1024:V)<=(r:V):=(by exact_mod_cast hr1024);have h4:0<Sq (r:V):=sqP0.mpr (by linarith)
  have d6:Sq (r:V)<=(r:V)/32:=by
   have h1:(32:V)<=Sq (r:V):=by rw[show (32:V)=Sq 1024 by norm_num];exact sqL d2
   have p3:Sq (r:V)*Sq (r:V)=(r:V):=Real.mul_self_sqrt (by linarith);nlinarith
  have e7:Ex (-24)<=Ex (-6*(Sq (r:V)+1)^2/(r:V)):=by
   refine eLe.mpr ?_;rw[lDv (by linarith:(0:V)<(r:V))]
   have h1:(1:V)<=Sq (r:V):=by rw[<-Real.sqrt_one];exact sqL (by linarith)
   have p3:Sq (r:V)*Sq (r:V)=(r:V):=Real.mul_self_sqrt (by linarith);nlinarith
  by_cases hr2y:r<=2*y
  ·
   set m:J:=⌊Sq (r:V)/4⌋₊;set K1:=Ic (r/2-m) (r/2);have m6:(m:V)<=Sq (r:V)/4:=flL (by positivity)
   have n0:m<r/2:=by
    have h1:(m:V)<(r:V)/2-1:=by linarith
    have h2:((r/2:J):V)>=(r:V)/2-1:=by
     have:2*(r/2)+1>=r:=by omega
     have:2*((r/2:J):V)+1>=(r:V):=by exact_mod_cast this
     linarith
    exact_mod_cast (by linarith:(m:V)<((r/2:J):V))
   have k4:K1⊆(Ic 1 r).filter (·∣n):=by intro k hk;simp only[K1,mi] at hk;have n3:1<=k:=(by omega);have n2:k<=y:=(by omega);exact mf.mpr ⟨mi.mpr ⟨n3,by omega⟩,qz (qk n3 n2) (n2.trans m9)⟩
   have f5:∀ k∈K1,(1/(8*Sq (r:V)))*Ex (-24) <=((r-1).choose (k-1):V)/(2:V)^r:=by
    intro k hk;simp only[K1,mi] at hk
    have e4:|(k:V)-(r:V)/2|<=Sq (r:V):=by
     have p5:(r:V)/2-1 - (m:V)<=(k:V):=by
      have h1:((r/2-m:J):V)<=(k:V):=(by exact_mod_cast hk.1);rw[cSb (by omega:m<=r/2)] at h1
      have:2*(r/2)+1>=r:=by omega
      have:2*((r/2:J):V)+1>=(r:V):=by exact_mod_cast this
      linarith
     have p6:(k:V)<=(r:V)/2:=by
      have h1:(k:V)<=((r/2:J):V):=by exact_mod_cast hk.2
      have:2*(r/2)<=r:=by omega
      have:2*((r/2:J):V)<=(r:V):=by exact_mod_cast this
      linarith
     have m5:(32:V)<=Sq (r:V):=by rw[show (32:V)=Sq 1024 by norm_num];exact sqL d2
     exact abs_le.mpr ⟨by linarith only[p5,m6,m5],by linarith only[p6,h4]⟩
    have hb:=(uh (by omega) h4.le d6 e4).2.2;exact (mL e7 (by positivity)).trans hb
   have p1:Sq (r:V)/4<=(K1.card:V):=by have hc:K1.card=m+1:=(by dsimp only[K1];rw[nIc];omega);rw[hc,cAd,c1n];exact (sf2 _).le
   have h5:(1/32:V)*Ex (-24) <=∑ k∈(Ic 1 r).filter (·∣n),((r-1).choose (k-1):V)/(2:V)^r:=by
    calc
     (1/32:V)*Ex (-24)
       = (Sq (r:V)/4)*((1/(8*Sq (r:V)))*Ex (-24)):=by field_simp[h4.ne'];ring
     _<=(K1.card:V)*((1/(8*Sq (r:V)))*Ex (-24)):=by gcongr
     _=∑ _k∈K1,((1/(8*Sq (r:V)))*Ex (-24)):=by simp
     _<=∑ k∈K1,((r-1).choose (k-1):V)/(2:V)^r:=sls f5
     _<=_:=ssn k4 fun _ _ _=>by positivity
   have p9:h<=(1/32:V)*Ex (-24):=(mnR _ _).trans (mnL _ _)
   calc
    h*(R n:V)^(-(c/2))<=h*1:=mL a2 h7.le
    _=h:=mul_one _
    _<=(1/32:V)*Ex (-24):=p9
    _<=_:=h5.trans d1
  push Not at hr2y;set Y:V:=(r:V)/2;have d4:0<Y:=(by dsimp only[Y];linarith)
  have f8:10000<=Y:=by
   have:(20000:V)<=(y:V):=by exact_mod_cast e1
   have:(2*(y:V))<(r:V):=by exact_mod_cast hr2y
   dsimp only[Y];linarith
  have h9:2*Y=(r:V):=(by dsimp only[Y];ring);have g4:Sq Y*Sq 2=Sq (r:V):=(by rw[<-sqM d4.le,mCm,h9])
  have g5:Sq 2<=2:=by rw[show (2:V)=Sq 4 by norm_num];exact sqL (by norm_num)
  by_cases hY_case1:Y<=(y:V)^2/4
  ·
   have k6:=vo f8 hY_case1 o d5 k5;rw[h9] at k6;set K2:=(Io ⌊Y⌋₊ ⌊Y+Sq Y⌋₊).filter (q4 y)
   have k3:K2⊆(Ic 1 r).filter (·∣n):=by
    intro k hk;have c5:=mo.mp (mf.mp hk).1;have f7:=(mf.mp hk).2
    have e2:k<=r:=by
     have h1:(k:V)<=Y+Sq Y :=(by exact_mod_cast c5.2:(k:V)<=(⌊Y+Sq Y⌋₊:V)).trans (flL (by positivity))
     have m4:(1:V)<=Sq Y:=by rw[<-Real.sqrt_one];exact sqL (by linarith only[f8])
     have h2:Sq Y<=Y:=(by nlinarith only[Real.mul_self_sqrt d4.le,m4]);exact_mod_cast (by linarith only[h1,h2,h9]:(k:V)<=(r:V))
    exact mf.mpr ⟨mi.mpr ⟨f7.1,e2⟩,qz f7 (e2.trans (e3.trans d8))⟩
   have f4:∀ k∈K2,(1/(8*Sq (r:V)))*Ex (-24) <=((r-1).choose (k-1):V)/(2:V)^r:=by
    intro k hk;have c5:=mo.mp (mf.mp hk).1;have m8:Y<(k:V):=ltL (sf2 Y) (by exact_mod_cast c5.1);have m7:(k:V)<=Y+Sq Y :=(by exact_mod_cast c5.2:(k:V)<=(⌊Y+Sq Y⌋₊:V)).trans (flL (by positivity))
    have e4:|(k:V)-(r:V)/2|<=Sq (r:V):=by have k8:Sq Y<=Sq (r:V):=sqL (by dsimp only[Y];linarith only[d2]);exact abs_le.mpr ⟨by linarith only[m8,h9,h4],by linarith only[m7,h9,k8]⟩
    exact (mL e7 (by positivity)).trans
     (uh (by omega) h4.le d6 e4).2.2
   have a1:(R n:V)^(-(c/2))<=(r:V)^(-e):=by
    calc
     (R n:V)^(-(c/2))<=(R n:V)^(-e) :=rE c8 (by dsimp only[e];linarith only[hc])
     _<=(r:V)^(-e) :=rP (by linarith only[d2]) (by exact_mod_cast e3) (by linarith only[o])
   have p8:h<=Ex (-24)/(128*h0) :=((mnR _ _).trans (mnR _ _)).trans (mnL _ _)
   have h5:(Ex (-24)/(128*h0))*(r:V)^(-e) <=∑ k∈(Ic 1 r).filter (·∣n),((r-1).choose (k-1):V)/(2:V)^r:=by
    calc
     (Ex (-24)/(128*h0))*(r:V)^(-e)
       <= ((Sq Y/8)/(h0*(r:V)^e)) *((1/(8*Sq (r:V)))*Ex (-24)):=by rw[Real.rpow_neg (by linarith only[d2]:(0:V)<=(r:V)),<-g4];have f1:0<Sq Y:=sqP0.mpr d4;have f2:0<Sq 2:=sqP0.mpr (by norm_num);have g6:0<(r:V)^e:=rp0 (by linarith only[d2]) _;have hl:(Sq Y/8)/(h0*(r:V)^e) *(1/(8*(Sq Y*Sq 2))*Ex (-24)) =(Ex (-24)/(64*Sq 2*h0))*((r:V)^e)⁻¹:=(by field_simp[f1.ne',f2.ne',d5.ne',g6.ne'];ring);rw[hl];gcongr;linarith only[g5]
     _<=(K2.card:V)*((1/(8*Sq (r:V)))*Ex (-24)) :=mR k6 (by positivity)
     _=∑ _k∈K2,((1/(8*Sq (r:V)))*Ex (-24)):=by simp
     _<=∑ k∈K2,((r-1).choose (k-1):V)/(2:V)^r:=sls f4
     _<=_:=ssn k3 fun _ _ _=>by positivity
   calc
    h*(R n:V)^(-(c/2))
      <= (Ex (-24)/(128*h0))*(r:V)^(-e) :=mLm p8 a1 (by positivity) (by positivity)
    _<=_:=h5.trans d1
  ·
   push Not at hY_case1
   have a1:(R n:V)^(-(c/2))<=(r:V)^(-e-3*c3):=by
    calc
     (R n:V)^(-(c/2))<=(R n:V)^(-e-3*c3) :=rE c8 (by linarith only[f9])
     _<=(r:V)^(-e-3*c3) :=rP (by linarith only[d2]) (by exact_mod_cast e3)
         (by linarith only[o,c1])
   have p7:h<=ρ*Ex (-12)/(256*h0) :=((mnR _ _).trans (mnR _ _)).trans (mnR _ _)
   have h5:=wr n5 n7 r1 c1 g0 o d5
    e1 n8 hr1024 (e3.trans d8) hY_case1
    (fun hsm hle=>qz hsm hle) k5 r4
   calc
    h*(R n:V)^(-(c/2))
      <= (ρ*Ex (-12)/(256*h0))*(r:V)^(-e-3*c3) :=mLm p7 a1 (by positivity) (by positivity)
    _<=_:=h5.trans d1
 obtain⟨c6,d7,d0,f3,e8⟩:=k7 (fun _:Fin n=>false);set c2:=OMA.S_mo_362458.periodMixture c6 (fun _ hr=>OMA.S_mo_362458.Finishes (fun _:Fin n=>false) hr);set c9:=OMA.S_mo_362458.periodMixture c6 (fun _ hr=>OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) hr)
 have p0:c2<=1:=by
  calc
   c2=∑ i:Fin (R n),c6 i*OMA.S_mo_362458.eventProbability
       (OMA.S_mo_362458.Finishes (fun _:Fin n=>false) (sPs i.val)):=rfl
   _<=∑ i:Fin (R n),c6 i*1:=sls fun i _ =>
      mL (wk _) (d7 i)
   _=1:=by simp[d0]
 have n6:h*(R n:V)^(-(c/2))<=c9:=by
  calc
   h*(R n:V)^(-(c/2))
     = ∑ i:Fin (R n),c6 i*(h*(R n:V)^(-(c/2))):=by rw[<-sm,d0,one_mul]
   _<=∑ i:Fin (R n),c6 i*OMA.S_mo_362458.eventProbability
       (OMA.S_mo_362458.AlignedFinish (fun _:Fin n=>false) (sPs i.val)) :=
      sls fun i _=>mL
       (k9 (i.val+1) (sPs i.val) i.isLt) (d7 i)
   _=c9:=rfl
 have k0:h*(R n:V)^(-(c/2))<=c9/c2:=by rw[lDv f3];have s1:0<=h*(R n:V)^(-(c/2)):=(by positivity);nlinarith
 have k1:h*(R n:V)^(-(c/2))<=C/(R n:V)^c:=k0.trans e8;have h6:(0:V)<(R n:V):=(by exact_mod_cast c7)
 have r9:h*(R n:V)^(c/2)<=C:=by
  have h1:=mR k1 (rp0 h6 c).le
  rw[dMc _ (rp0 h6 c).ne',mAs,<-rA h6,show -(c/2)+c=c/2 by ring] at h1
  exact h1
 rw[div_lt_iff₀ h7] at e5;linarith
