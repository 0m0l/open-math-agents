import FormalConjectures.ErdosProblems.«65»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace Erdos65LM
open Classical SimpleGraph Finset
open scoped Finset
open Real (log exp sqrt rpow_add rpow_mul add_one_le_exp rpow_def_of_pos log_exp exp_log exp_nat_mul rpow_pos_of_pos exp_add log_mul exp_lt_exp sq_sqrt one_le_exp)
open Nat (floor ceil mod_lt factorial ceil_lt_add_one find find_spec find_min' add_mod_right)
open Filter (atTop)
open Fin (lastCases snoc_castSucc snoc_last lastCases_castSucc lastCases_last)
open Function (Injective update_of_ne)
open SimpleGraph.Walk (support_copy take_spec support_cons support_concat support_reverse length_cons support_append eq_of_length_eq_zero support_nil length_bypass_le_length support_takeUntil_subset_support cons_tail_support length_nil length_concat)
open List (nodup_cons getElem_append_left mem_append length_pos_of_ne_nil concat_eq_append mem_reverse getElem_mem length_dropLast dropLast_append_getLast toFinset_card_le getElem_of_mem getLast_eq_getElem nodup_append)
abbrev O:=ℝ
abbrev FS:=Finset
abbrev SG:=SimpleGraph
lemma lT {α} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<=c):a<=c:=le_trans h1 h2
lemma lL2 {α} [Preorder α] {a b c:α} (h1:a<b) (h2:b<=c):a<c:=lt_of_lt_of_le h1 h2
lemma lL3 {α} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<c):a<c:=lt_of_le_of_lt h1 h2
lemma lOf {α} [Preorder α] {a b:α} (h:a<b):a<=b:=le_of_lt h
lemma mS {α} [DecidableEq α] {a:α} {s t:FS α}:a∈s \ t↔a∈s/\a∉t:=Finset.mem_sdiff
lemma pS {α} [DecidableEq α] {a:α} {s t:FS α} (h:a∈s \ t):a∈s/\a∉t:=Finset.mem_sdiff.mp h
lemma rS {α} [DecidableEq α] {a:α} {s t:FS α} (h:a∈s/\a∉t):a∈s \ t:=Finset.mem_sdiff.mpr h
lemma mUl {α} [DecidableEq α] {a:α} {s:FS α} (t:FS α) (h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma mUr {α} [DecidableEq α] {a:α} (s:FS α) {t:FS α} (h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma dL {α} {s t:FS α}:Disjoint s t↔∀⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
lemma pD {α} {s t:FS α} (h:Disjoint s t):∀⦃a⦄,a∈s->a∉t:=Finset.disjoint_left.mp h
lemma rD {α} {s t:FS α} (h:∀⦃a⦄,a∈s->a∉t):Disjoint s t:=Finset.disjoint_left.mpr h
lemma dR {α} {s t:FS α}:Disjoint s t↔∀⦃a⦄,a∈t->a∉s:=Finset.disjoint_right
lemma mU {α} [DecidableEq α] {a:α} {s t:FS α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
lemma pU {α} [DecidableEq α] {a:α} {s t:FS α} (h:a∈s∪t):a∈s\/a∈t:=Finset.mem_union.mp h
lemma sS {α} [DecidableEq α] {s t:FS α}:s \ t⊆s:=Finset.sdiff_subset
lemma cL {α} {s t:FS α} (h:s⊆t):s.card<=t.card:=Finset.card_le_card h
lemma mF {α} {s:FS α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma pF {α} {s:FS α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s/\p a:=Finset.mem_filter.mp h
lemma rF {α} {s:FS α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s/\p a):a∈s.filter p:=Finset.mem_filter.mpr h
lemma mI {α} [DecidableEq α] {a:α} {s t:FS α}:a∈s∩t↔a∈s/\a∈t:=Finset.mem_inter
lemma pI {α} [DecidableEq α] {a:α} {s t:FS α} (h:a∈s∩t):a∈s/\a∈t:=Finset.mem_inter.mp h
lemma rI {α} [DecidableEq α] {a:α} {s t:FS α} (h:a∈s/\a∈t):a∈s∩t:=Finset.mem_inter.mpr h
lemma cUl {α} [DecidableEq α] (s t:FS α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cBu {α β} [DecidableEq β] {s:FS α} {t:α->FS β}:(s.biUnion t).card<=∑ a∈s,(t a).card:=Finset.card_biUnion_le
lemma mB {α β} [DecidableEq β] {s:FS α} {t:α->FS β} {b:β}:b∈s.biUnion t↔∃a∈s,b∈t a:=Finset.mem_biUnion
lemma mSg {α} {a b:α}:a∈({b}:FS α)↔a=b:=Finset.mem_singleton
lemma pSg {α} {a b:α} (h:a∈({b}:FS α)):a=b:=Finset.mem_singleton.mp h
lemma nSg {α} {a b:α}:a∉({b}:FS α)↔a≠b:=Finset.notMem_singleton
lemma rG {α} {a b:α} (h:a≠b):a∉({b}:FS α):=Finset.notMem_singleton.mpr h
lemma sSm {α} {a:α} {s:FS α} (h:a∈s):({a}:FS α)⊆s:=Finset.singleton_subset_iff.mpr h
lemma sUl {α} [DecidableEq α] {s t:FS α}:s⊆s∪t:=Finset.subset_union_left
lemma sUr {α} [DecidableEq α] {s t:FS α}:t⊆s∪t:=Finset.subset_union_right
lemma uS {α} [DecidableEq α] {s1 s2 t:FS α} (h1:s1⊆t) (h2:s2⊆t):s1∪s2⊆t:=Finset.union_subset h1 h2
lemma sSs {α} [DecidableEq α] {s1 s2 t1 t2:FS α} (h1:s1⊆s2) (h2:t2⊆t1):s1 \ t1⊆s2 \ t2:=Finset.sdiff_subset_sdiff h1 h2
lemma mT {α} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
lemma pTf {α} [DecidableEq α] {a:α} {l:List α} (h:a∈l.toFinset):a∈l:=List.mem_toFinset.mp h
lemma rT {α} [DecidableEq α] {a:α} {l:List α} (h:a∈l):a∈l.toFinset:=List.mem_toFinset.mpr h
lemma mlL {a b c:O} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
lemma mlR {a b c:O} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma pLl {a b:O} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma pLr {a:O} (ha:1<=a) {m n:ℕ} (h:m<=n):a^m<=a^n:=pow_le_pow_right₀ ha h
lemma lLl {x y:O} (hx:0<x) (h:x<=y):log x<=log y:=Real.log_le_log hx h
lemma lNn {x:O} (hx:1<=x):0<=log x:=Real.log_nonneg hx
lemma lPs {x:O} (hx:1<x):0<log x:=Real.log_pos hx
lemma lIe {x y:O} (hy:0<y):x<=log y↔exp x<=y:=Real.le_log_iff_exp_le hy
lemma lIt {x y:O} (hy:0<y):x<log y↔exp x<y:=Real.lt_log_iff_exp_lt hy
lemma eGe {α} [Preorder α] (a:α):∀ᶠ x in atTop,a<=x:=Filter.eventually_ge_atTop a
lemma tL:Filter.Tendsto log atTop atTop:=Real.tendsto_log_atTop
lemma lGe (a:O):∀ᶠ x in atTop,a<=log x:=Real.tendsto_log_atTop.eventually_ge_atTop a
lemma nCn {α} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n:ℕ):(0:α)<=(n:α):=Nat.cast_nonneg n
lemma nFl {a:O} (ha:0<=a):(floor a:O)<=a:=Nat.floor_le ha
lemma nLf {a:O} {n:ℕ} (h:(n:O)<=a):n<=floor a:=Nat.le_floor h
lemma nL1 (a:O):a<(floor a:O)+1:=Nat.lt_floor_add_one a
lemma nLc (a:O):a<=(ceil a:O):=Nat.le_ceil a
lemma oLp {a:O} (ha:1<=a) {n:ℕ}:1<=a^n:=one_le_pow₀ ha
lemma eLe {a b:O}:exp a<=exp b↔a<=b:=Real.exp_le_exp
lemma ePp (a:O):0<exp a:=Real.exp_pos a
lemma rNn {a:O} (ha:0<=a) (b:O):0<=a^b:=Real.rpow_nonneg ha b
lemma rLl {x y z:O} (hx:0<=x) (hxy:x<=y) (hz:0<=z):x^z<=y^z:=Real.rpow_le_rpow hx hxy hz
lemma rLe {x y z:O} (hx:1<=x) (hyz:y<=z):x^y<=x^z:=Real.rpow_le_rpow_of_exponent_le hx hyz
lemma dLr {a b c:O} (h:a<=b) (hc:0<=c):a / c<=b / c:=div_le_div_of_nonneg_right h hc
lemma dLl {a b c:O} (ha:0<=a) (hc:0<c) (h:c<=b):a / b<=a / c:=div_le_div_of_nonneg_left ha hc h
lemma mLm {a b c d:O} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):a*c<=b*d:=mul_le_mul h1 h2 hc hb
lemma wLa {V} {G:SG V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w):(p.append q).length=p.length+q.length:=Walk.length_append p q
lemma wLr {V} {G:SG V} {u v:V} (p:G.Walk u v):p.reverse.length=p.length:=Walk.length_reverse p
lemma wSa {V} {G:SG V} {u v w x:V} {p:G.Walk u v} {q:G.Walk v w}:x∈(p.append q).support↔x∈p.support\/x∈q.support:=Walk.mem_support_append_iff p q
lemma wSm {V} {G:SG V} {u v:V} (p:G.Walk u v):u∈p.support:=Walk.start_mem_support p
lemma wEm {V} {G:SG V} {u v:V} (p:G.Walk u v):v∈p.support:=Walk.end_mem_support p
lemma wSn {V} {G:SG V} {u v:V} (p:G.Walk u v):p.support≠[] :=Walk.support_ne_nil p
lemma wLs {V} {G:SG V} {u v:V} (p:G.Walk u v):p.support.length=p.length+1:=Walk.length_support p
lemma wIp {V} {G:SG V} {u v:V} {p:G.Walk u v}:p.IsPath↔p.support.Nodup:=Walk.isPath_def p
lemma wGl {V} {G:SG V} {u v:V} (p:G.Walk u v):p.support.getLast (Walk.support_ne_nil p)=v:=Walk.getLast_support p
lemma cSd {α} [DecidableEq α] (s t:FS α):(s \ t).card+(s∩t).card=s.card:=Finset.card_sdiff_add_card_inter s t
lemma mSs {α} (a:α):a∈({a}:FS α):=Finset.mem_singleton_self a
lemma mUv {α} [Fintype α] (a:α):a∈(Finset.univ:FS α):=Finset.mem_univ a
lemma sR {α} {s:FS α}:s⊆s:=Finset.Subset.rfl
lemma lMl {α} [LinearOrder α] (a b:α):a<=max a b:=le_max_left a b
lemma lMr {α} [LinearOrder α] (a b:α):b<=max a b:=le_max_right a b
lemma lDi {a b c:O} (hc:0<c):a<=b / c↔a*c<=b:=le_div_iff₀ hc
lemma dLi {a b c:O} (hb:0<b):a / b<=c↔a<=c*b:=div_le_iff₀ hb
lemma dLs {a b:O} (ha:0<=a) (hb:1<=b):a / b<=a:=div_le_self ha hb
lemma nSl (n m:ℕ):n - m<=n:=Nat.sub_le n m
lemma nMo {a b:ℕ} (h:a<b):a % b=a:=Nat.mod_eq_of_lt h
lemma nMm {a b c d:ℕ} (h1:a<=b) (h2:c<=d):a*c<=b*d:=Nat.mul_le_mul h1 h2
lemma nMl (a:ℕ) {b c:ℕ} (h:b<=c):a*b<=a*c:=Nat.mul_le_mul_left a h
lemma nMr (c:ℕ) {a b:ℕ} (h:a<=b):a*c<=b*c:=Nat.mul_le_mul_right c h
lemma nPl {a b:ℕ} (h:a<=b) (n:ℕ):a^n<=b^n:=Nat.pow_le_pow_left h n
lemma nAa {a b c d:ℕ} (h1:a<=b) (h2:c<=d):a+c<=b+d:=Nat.add_le_add h1 h2
lemma r1 (x:O):x^(1:O)=x:=Real.rpow_one x
lemma rN (x:O) (n:ℕ):x^(n:O)=x^n:=Real.rpow_natCast x n
lemma lP (x:O) (n:ℕ):log (x^n)=n*log x:=Real.log_pow x n
lemma e1l:exp 1<2.7182818286:=Real.exp_one_lt_d9
lemma e1g:2.7182818283<exp 1:=Real.exp_one_gt_d9
def q3 {V:Type*} (G:SG V) (S:FS V):SG V where
 Adj u v:=G.Adj u v/\u∈S/\v∈S
 symm:=⟨λ _ _ h=>⟨h.1.symm,h.2.2,h.2.1⟩⟩
 loopless:=⟨λ _ h=>G.loopless.irrefl _ h.1⟩
lemma q4 {V:Type*} {G H:SG V} (h:H<=G) : H.cycleLengths⊆G.cycleLengths:=by rintro m ⟨a,w,hw,rfl⟩;exact ⟨a,w.mapLe h,hw.mapLe h,by simp⟩
def CF {V:Type*} [Fintype V] (G:SG V):FS ℕ:=(range (Fintype.card V+1)).filter (·∈G.cycleLengths)
lemma q6 {V:Type*} [Fintype V] (G:SG V) : (CF G:Set ℕ)=G.cycleLengths:=by
 ext m;simp only[CF,coe_filter,mem_range,Set.mem_ofPred_eq]
 exact ⟨λ h=>h.2,λ h=>⟨Nat.lt_succ_of_le (by obtain ⟨_,w,hw,rfl⟩:=h;have:=hw.support_nodup.length_le_card;rwa[List.length_tail,wLs,Nat.add_sub_cancel] at this),h⟩⟩
def W {V:Type*} [Fintype V] (G:SG V):O:=∑ a∈CF G,(1:O)/a
lemma q7 {V:Type*} [Fintype V] (G:SG V) : (∑ᶠ a∈G.cycleLengths,(1:O)/a)=W G:=by rw[<- q6,finsum_mem_coe_finset];rfl
def dS {V:Type*} (G:SG V) (S:FS V) (v:V):ℕ:=#(S.filter (G.Adj v))
lemma q8 {V:Type*} (G:SG V) (S:FS V) {v:V} (hv:v∈S) : ∑ u∈S,dS G S u=∑ u∈S.erase v,dS G (S.erase v) u+2*dS G S v:=by
 rw[<- add_sum_erase S _ hv]
 have key:∀ u∈S.erase v,dS G S u=dS G (S.erase v) u+if G.Adj u v then 1 else 0:=λ u _=>by
  unfold dS;conv_lhs=>rw[<- insert_erase hv]
  rw[filter_insert];split_ifs
  . rw[card_insert_of_notMem (by simp)]
  . rfl
 rw[sum_congr rfl key,sum_add_distrib]
 have h2:∑ u∈S.erase v,(if G.Adj u v then 1 else 0)=dS G S v:=by
  rw[sum_boole];unfold dS;simp only[Nat.cast_id];congr 1;ext u;simp only[mF,mem_erase]
  exact ⟨λ⟨⟨_,hu⟩,ha⟩=>⟨hu,ha.symm⟩,λ⟨hu,ha⟩=>⟨⟨λ h=>G.loopless.irrefl _ (h ▸ ha),hu⟩,ha.symm⟩⟩
 rw[h2];ring
lemma qa {V:Type*} {G:SG V} {x y:V} (p:G.Walk x y) (hp:p.IsPath) (h0:2<=p.length) (h5:G.Adj y x) : p.length+1∈G.cycleLengths:=by
 refine ⟨y,Walk.cons h5 p,?_,by simp⟩;rw[Walk.cons_isCycle_iff];refine ⟨hp,λ h3=>?_⟩
 cases p with
 | nil=>simp at h0
 | @cons _ z _ _ p'=>
   have h2:=hp.support_nodup;simp only[support_cons,nodup_cons] at h2
   simp only[Walk.edges_cons,List.mem_cons] at h3
   rcases h3 with h6 | hmem'
   . rw[Sym2.eq_iff] at h6
     rcases h6 with ⟨h1,_⟩ | ⟨h1,_⟩
     . exact G.loopless.irrefl _ (h1.symm ▸ h5)
     . subst h1;cases p' with | nil=>simp at h0 | cons _ p''=>have h2':=hp.support_nodup;simp only[support_cons,nodup_cons] at h2';exact h2'.2.1 (wEm p'')
   . exact h2.1 (Walk.snd_mem_support_of_mem_edges p' hmem')
def qb {V:Type*} (G:SG V) (S:FS V) (col:V->Bool) (v:V):ℕ :=
 #(S.filter (λ u=>G.Adj v u/\col u≠col v))
lemma qh {V:Type*} [Fintype V] (G:SG V) (S:FS V) : ∃ col:V->Bool,∀ v∈S,dS G S v<=2*qb G S col v:=by
 obtain ⟨col,_,h5⟩:=exists_max_image (univ:FS (V->Bool)) (λ col=>∑ w∈S,qb G S col w) Finset.univ_nonempty
 refine ⟨col,λ v hv=>?_⟩;by_contra h6;push Not at h6
 set h0:=Function.update col v (!col v)
 let qc:=#(S.filter (λ u=>G.Adj v u/\col u=col v))
 have hcs:qb G S col v+qc=dS G S v:=by
  unfold qb dS;rw[<- card_union_of_disjoint (rD λ u h1 h2=>(pF h1).2.2 (pF h2).2.2)];congr 1;ext u;simp only[mU,mF];tauto
 have hqe:qb G S h0 v=qc:=by
  unfold qb;congr 1;ext u;simp only[mF,h0,Function.update_self]
  constructor <;> (rintro ⟨hu,ha,hc⟩;have hne:u≠v:=λ h=>G.loopless.irrefl _ (h ▸ ha);rw[update_of_ne hne] at *;refine ⟨hu,ha,?_⟩;cases h1:col u <;> cases h2:col v <;> simp_all)
 have hqf:∀ (P:V->Prop) [DecidablePred P],#(S.filter P)=#((S.erase v).filter P)+(if P v then 1 else 0):=λ P _=>by
  conv_lhs=>rw[<- insert_erase hv]
  rw[filter_insert];split_ifs with hP
  . rw[card_insert_of_notMem (by simp)]
  . simp
 have hqg:∀ w∈S.erase v,(qb G S h0 w:ℤ)=qb G S col w+(if G.Adj w v/\col v=col w then 1 else 0) - (if G.Adj w v/\col v≠col w then 1 else 0):=λ w hw=>by
  have hne:w≠v:=Finset.ne_of_mem_erase hw;unfold qb;rw[hqf,hqf]
  have h3:(S.erase v).filter (λ u=>G.Adj w u/\h0 u≠h0 w)=(S.erase v).filter (λ u=>G.Adj w u/\col u≠col w):=by
   ext u;simp only[mF,mem_erase];constructor <;> (rintro ⟨⟨huv,hu⟩,h⟩;dsimp only[h0] at *;rw[update_of_ne huv,update_of_ne hne] at *;exact ⟨⟨huv,hu⟩,h⟩)
  rw[h3];simp only[h0,Function.update_self,update_of_ne hne]
  by_cases ha:G.Adj w v <;> cases h1:col v <;> cases h2:col w <;> simp[ha]
 have h4:(∑ w∈S,(qb G S h0 w:ℤ))=∑ w∈S,(qb G S col w:ℤ)+2*((qc:ℤ) - qb G S col v):=by
  rw[<- add_sum_erase S _ hv,<- add_sum_erase S (λ w=>(qb G S col w:ℤ)) hv,hqe,sum_congr rfl hqg,Finset.sum_sub_distrib,sum_add_distrib]
  have e1:∑ w∈S.erase v,(if G.Adj w v/\col v=col w then (1:ℤ) else 0)=qc:=by
   rw[sum_boole];congr 2;ext u;simp only[mF,mem_erase];exact ⟨λ⟨⟨_,hu⟩,h2,h3⟩=>⟨hu,h2.symm,h3.symm⟩,λ⟨hu,h2,h3⟩=>⟨⟨λ h=>G.loopless.irrefl _ (h ▸ h2),hu⟩,h2.symm,h3.symm⟩⟩
  have e2:∑ w∈S.erase v,(if G.Adj w v/\col v≠col w then (1:ℤ) else 0)=qb G S col v:=by
   rw[sum_boole];unfold qb;congr 2;ext u;simp only[mF,mem_erase];exact ⟨λ⟨⟨_,hu⟩,h2,h3⟩=>⟨hu,h2.symm,Ne.symm h3⟩,λ⟨hu,h2,h3⟩=>⟨⟨λ h=>G.loopless.irrefl _ (h ▸ h2),hu⟩,h2.symm,Ne.symm h3⟩⟩
  rw[e1,e2];ring
 have h7:(∑ w∈S,(qb G S h0 w:ℤ))<=∑ w∈S,(qb G S col w:ℤ):=by exact_mod_cast h5 h0 (mUv _)
 have:(dS G S v:ℤ)=qb G S col v+qc:=by exact_mod_cast hcs.symm
 have:(2*qb G S col v:ℤ) < dS G S v:=by exact_mod_cast h6
 linarith
def bip {V:Type*} (G:SG V) (col:V->Bool):SG V where
 Adj u v:=G.Adj u v/\col u≠col v
 symm:=⟨λ _ _ h=>⟨h.1.symm,Ne.symm h.2⟩⟩
 loopless:=⟨λ _ h=>G.loopless.irrefl _ h.1⟩
lemma qi {V:Type*} (G:SG V) (col:V->Bool):bip G col<=G :=
 λ _ _ h=>h.1
lemma qj {V:Type*} (G:SG V) (S:FS V) (h0:V->Bool) (v:V) : dS (bip G h0) S v=qb G S h0 v:=by
 unfold dS qb;congr 1;ext u;simp only[mF];constructor
 . rintro ⟨hu,h⟩;exact ⟨hu,h.1,Ne.symm h.2⟩
 . rintro ⟨hu,h1,h2⟩;exact ⟨hu,h1,Ne.symm h2⟩
def qk {V:Type*} (G:SG V) (col:V->Bool):Prop :=
 ∀ u v,G.Adj u v->col u≠col v
lemma ql {V:Type*} (G:SG V) (col:V->Bool) :
 qk (bip G col) col:=λ _ _ h=>h.2
lemma qm {V:Type*} {G:SG V} {h0:V->Bool} (h1:qk G h0) {u v:V} (p:G.Walk u v) : Even p.length↔h0 u=h0 v:=by
 induction p with
 | nil=>simp
 | @cons a b c hab p' ih =>
  have hne:h0 a≠h0 b:=h1 a b hab;simp only[length_cons,Nat.even_add_one,ih]
  cases ha:h0 a <;> cases hb:h0 b <;> cases hc:h0 c <;> simp_all
def qn {V:Type*} (G:SG V) (S X:FS V):FS V :=
 (S \ X).filter (λ v=>∃ u∈X,G.Adj u v)
lemma qo {V:Type*} (G:SG V) (S X:FS V) (v:V) : v∈qn G S X↔v∈S/\v ∉ X/\∃ u∈X,G.Adj u v:=by simp only[qn,mem_filter,mem_sdiff,and_assoc]
lemma qq {V:Type*} (G:SG V) (S X:FS V) :
 qn G S X⊆S:=λ _ hv=>(qo G S X _).mp hv |>.1
lemma qr {V:Type*} (G:SG V) (S X:FS V) : Disjoint X (qn G S X):=by rw[dL];intro v hvX hvN;exact ((qo G S X v).mp hvN).2.1 hvX
def qs {V:Type*} (G:SG V) (S:FS V):ℕ->FS V->FS V
 | 0,X=>X∩S
 | r+1,X=>qs G S r X∪qn G S (qs G S r X)
lemma qt {V:Type*} (G:SG V) (S:FS V) (r:ℕ) (X:FS V) : qs G S r X⊆S:=by
 induction r with
 | zero=>exact inter_subset_right
 | succ r ih=>exact uS ih (qq G S _)
lemma qu {V:Type*} (G:SG V) (S:FS V) {r₁ r2:ℕ} (h:r₁<=r2) (X:FS V):qs G S r₁ X⊆qs G S r2 X:=by
 induction h with
 | refl=>exact sR
 | step _ ih=>exact ih.trans sUl
lemma qv {V:Type*} (G:SG V) (S:FS V) (r:ℕ) {X Y:FS V} (hXY:X⊆Y):qs G S r X⊆qs G S r Y:=by
 induction r with
 | zero=>exact inter_subset_inter_right hXY
 | succ r ih =>
  intro v hv
  rcases mem_union.mp hv with h1 | h2
  . exact mUl _ (ih h1)
  .
   by_cases h0:v∈qs G S r Y
   . exact mUl _ h0
   . obtain ⟨hvS,_,u,hu,huv⟩:=(qo G S _ v).mp h2;exact mUr _ ((qo G S _ v).mpr ⟨hvS,h0,u,ih hu,huv⟩)
lemma qw {V:Type*} (G:SG V) {S T:FS V} (h3:S⊆T) (r:ℕ) (X:FS V):qs G S r X⊆qs G T r X:=by
 induction r with
 | zero=>exact inter_subset_inter_left h3
 | succ r ih =>
  intro v hv
  rcases mem_union.mp hv with h1 | h2
  . exact mUl _ (ih h1)
  .
   by_cases h0:v∈qs G T r X
   . exact mUl _ h0
   . obtain ⟨hvS,_,u,hu,huv⟩:=(qo G S _ v).mp h2;exact mUr _ ((qo G T _ v).mpr ⟨h3 hvS,h0,u,ih hu,huv⟩)
lemma qx {V:Type*} (G:SG V) (S:FS V) (r:ℕ) (X:FS V) :
  #(qs G S (r+1) X)=#(qs G S r X)+#(qn G S (qs G S r X)) :=
 card_union_of_disjoint (qr G S _)
lemma qy {V:Type*} (G:SG V) (S:FS V) (r₁ r2:ℕ) (X:FS V) : qs G S (r₁+r2) X=qs G S r2 (qs G S r₁ X):=by
 induction r2 with
 | zero =>
  simp only[Nat.add_zero,qs];exact (inter_eq_left.mpr (qt G S r₁ X)).symm
 | succ r2 ih =>
  rw[<- Nat.add_assoc];simp only[qs,ih]
lemma qz {V ι:Type*} (G:SG V) (S:FS V) (r:ℕ) (I:FS ι) (f:ι->FS V) : qs G S r (I.biUnion f)=I.biUnion (λ i=>qs G S r (f i)):=by
 induction r with
 | zero =>
  ext v;simp only[qs,mem_inter,mB]
  exact ⟨λ⟨⟨i,hi,hv⟩,hvS⟩=>⟨i,hi,hv,hvS⟩,λ⟨i,hi,hv,hvS⟩=>⟨⟨i,hi,hv⟩,hvS⟩⟩
 | succ r ih =>
  ext v
  simp only[qs,mem_union,ih,mB,qo];constructor
  .
   rintro (⟨i,hi,hv⟩ | ⟨hvS,hnot,u,⟨i,hi,hu⟩,huv⟩)
   . exact ⟨i,hi,Or.inl hv⟩
   . exact ⟨i,hi,Or.inr ⟨hvS,λ h=>hnot ⟨i,hi,h⟩,u,hu,huv⟩⟩
  .
   rintro ⟨i,hi,hv | ⟨hvS,_,u,hu,huv⟩⟩
   . exact Or.inl ⟨i,hi,hv⟩
   .
    by_cases h0:∃ j∈I,v∈qs G S r (f j)
    . exact Or.inl h0
    . exact Or.inr ⟨hvS,h0,u,⟨i,hi,hu⟩,huv⟩
lemma qA {V:Type*} {G:SG V} {S X:FS V} {u v:V} (h0:u∈X) (h2:u∈S) (p:(q3 G S).Walk u v) : v∈qs G S p.length X:=by
 induction p generalizing X with
 | nil=>exact rI ⟨h0,h2⟩
 | @cons a b c hab p' ih =>
  have h4:b∈S:=hab.2.2
  have hb1:b∈qs G S 1 X:=by
   by_cases h5:b∈X∩S
   . exact mUl _ h5
   .
    exact mUr _ ((qo G S _ b).mpr
     ⟨h4,h5,a,rI ⟨h0,h2⟩,hab.1⟩)
  have h1:=qv G S p'.length (sSm hb1);have hc:c∈qs G S p'.length {b}:=ih (mSs b) h4;have h3:=h1 hc;rw[<- qy] at h3;simpa [Nat.add_comm] using h3
lemma qB {V:Type*} {G:SG V} {S X:FS V} {r:ℕ} {v:V} (hv:v∈qs G S r X) : ∃ u∈X∩S,∃ p:(q3 G S).Walk u v,p.IsPath/\p.length<=r /\ ∀ w∈p.support,w∈qs G S r X:=by
 induction r generalizing v with
 | zero =>
  exact ⟨v,hv,Walk.nil,Walk.IsPath.nil,le_rfl,λ w hw=>by
   simp only[support_nil,List.mem_singleton] at hw;subst hw;exact hv⟩
 | succ r ih =>
  rcases mem_union.mp hv with hv0 | h6
  . obtain ⟨u,hu,p,hp,h4,h1⟩:=ih hv0;exact ⟨u,hu,p,hp,by omega,λ w hw=>mUl _ (h1 w hw)⟩
  .
   obtain ⟨hvS,h3,w,hw,hwv⟩:=(qo G S _ v).mp h6;obtain ⟨u,hu,p,hp,h4,h1⟩:=ih hw;have hwS:w∈S:=qt G S r X hw;have h5:(q3 G S).Adj w v:=⟨hwv,hwS,hvS⟩;let q:(q3 G S).Walk u v:=p.concat h5;have h0:v ∉ p.support:=λ hm=>h3 (h1 v hm)
   have h2:q.IsPath:=by
    rw[wIp,support_concat,<- concat_eq_append];exact hp.support_nodup.concat h0
   refine ⟨u,hu,q,h2,by simp [q];omega,λ z hz=>?_⟩
   rw[support_concat,mem_append,List.mem_singleton] at hz
   rcases hz with hz1 | rfl
   . exact mUl _ (h1 z hz1)
   . exact mUr _ h6
lemma qC {V:Type*} (G:SG V) (S Y X:FS V) (r:ℕ) (h0:Disjoint (qs G S r X) Y) : qs G (S \ Y) r X=qs G S r X:=by
 induction r with
 | zero =>
  ext v;simp only[qs,mem_inter,mem_sdiff]
  constructor
  . rintro ⟨hvX,hvS,_⟩;exact ⟨hvX,hvS⟩
  . rintro ⟨hvX,hvS⟩;exact ⟨hvX,hvS,pD h0 (mem_inter.mpr ⟨hvX,hvS⟩)⟩
 | succ r ih =>
  have h2:Disjoint (qs G S r X) Y :=
   h0.mono_left (qu G S (Nat.le_succ r) X)
  have ihr:=ih h2
  ext v
  simp only[qs,ihr,mem_union,qo,mem_sdiff];constructor
  .
   rintro (h1 | ⟨⟨hvS,_⟩,hnot,u,hu,huv⟩)
   . exact Or.inl h1
   . exact Or.inr ⟨hvS,hnot,u,hu,huv⟩
  .
   rintro (h1 | ⟨hvS,hnot,u,hu,huv⟩)
   . exact Or.inl h1
   . refine Or.inr ⟨⟨hvS,?_⟩,hnot,u,hu,huv⟩;exact pD h0 (mUr _ ((qo G S _ v).mpr ⟨hvS,hnot,u,hu,huv⟩))
lemma qD {V:Type*} (G:SG V) (S X:FS V) (D_:ℕ) (hD_:∀ v∈S,dS G S v<=D_) (r:ℕ) : #(qs G S r X)<=(D_+1)^r*#(X∩S):=by
 induction r with
 | zero=>simp [qs]
 | succ r ih =>
  rw[qx]
  have hnb:#(qn G S (qs G S r X))<=D_*#(qs G S r X):=by
   have h0:qn G S (qs G S r X)⊆(qs G S r X).biUnion (λ u=>S.filter (G.Adj u)):=by
    intro v hv;obtain ⟨hvS,_,u,hu,huv⟩:=(qo G S _ v).mp hv;exact mB.mpr ⟨u,hu,mem_filter.mpr ⟨hvS,huv⟩⟩
   calc
    #(qn G S (qs G S r X))
     <= #((qs G S r X).biUnion (λ u=>S.filter (G.Adj u))):=cL h0
    _<=∑ u∈qs G S r X,#(S.filter (G.Adj u)):=cBu
    _<=∑ _u∈qs G S r X,D_:=sum_le_sum λ u hu=>hD_ u (qt G S r X hu)
    _=#(qs G S r X)*D_:=by simp
    _=D_*#(qs G S r X):=mul_comm _ _
  calc
   #(qs G S r X)+#(qn G S (qs G S r X))
    <= (D_+1)*#(qs G S r X):=by rw[Nat.add_mul,one_mul];omega
   _<=(D_+1)*((D_+1)^r*#(X∩S)):=nMl _ ih
   _=(D_+1)^(r+1)*#(X∩S):=by rw[pow_succ'];ring
lemma qE {V:Type*} {G:SG V} {S A B:FS V} {r:ℕ} (_hAS:A⊆S) (_hBS:B⊆S) (j2:∃ a∈A,∃ b∈B,∃ p:(q3 G S).Walk a b,p.length<=r) : ∃ (a:V) (b:V) (_:a∈A) (_:b∈B) (p:(q3 G S).Walk a b), p.IsPath/\p.length<=r/\(∀ w∈p.support,w∈A->w=a)/\(∀ w∈p.support,w∈B->w=b)/\(∀ (a':V) (b':V),a'∈A->b'∈B->∀ q:(q3 G S).Walk a' b',p.length<=q.length):=by
 let P:ℕ->Prop:=λ L=>∃ a∈A,∃ b∈B,∃ p:(q3 G S).Walk a b,p.length=L
 have hP:∃ L,P L:=by obtain ⟨a,ha,b,hb,p,_⟩:=j2;exact ⟨p.length,a,ha,b,hb,p,rfl⟩
 obtain ⟨a,ha,b,hb,p0,h7⟩:=find_spec hP;let p:=p0.bypass
 have h0:p.length<=find hP:=(length_bypass_le_length p0).trans_eq h7
 have h3:find hP<=r:=by obtain ⟨a',ha',b',hb',q,hq⟩:=j2;exact (find_min' hP ⟨a',ha',b',hb',q,rfl⟩).trans hq
 have h5:∀ a' b',a'∈A->b'∈B->∀ q:(q3 G S).Walk a' b',p.length<=q.length:=λ a' b' ha' hb' q=>h0.trans (find_min' hP ⟨a',ha',b',hb',q,rfl⟩)
 refine ⟨a,b,ha,hb,p,p0.bypass_isPath,h0.trans h3,?_,?_,h5⟩
 . intro w hw hwA;by_contra hwa;have h2:(p.takeUntil w hw).length+(p.dropUntil w hw).length=p.length:=by rw[<- wLa,take_spec p hw]
   have h9:0 < (p.takeUntil w hw).length:=Nat.pos_of_ne_zero λ h=>hwa (eq_of_length_eq_zero h).symm
   have:=h5 w b hwA hb (p.dropUntil w hw);omega
 . intro w hw hwB;by_contra hwb;have h2:(p.takeUntil w hw).length+(p.dropUntil w hw).length=p.length:=by rw[<- wLa,take_spec p hw]
   have h9:0 < (p.dropUntil w hw).length:=Nat.pos_of_ne_zero λ h=>hwb (eq_of_length_eq_zero h)
   have:=h5 a w ha hwB (p.takeUntil w hw);omega

lemma qG {V:Type*} [Fintype V] (G:SG V) {L:O} (hL:exp 2000000<=L) (ja:∀ m:ℕ,Even m->(log L)^8<=(m:O)->(m:O)<=L->m∈G.cycleLengths) : (1/2:O)*(log L - 8*log (log L) - 5)<=W G:=by
 have h3:0 < L:=lL2 (ePp 2000000) hL
 have h9:2000000<=log L:=by have:=lLl (ePp 2000000) hL;rwa[log_exp] at this
 let a:ℕ:=ceil ((log L)^8/2);let b:ℕ:=floor (L/2)
 have h4:1<=a:=Nat.one_le_iff_ne_zero.mpr λ h0=>by
  have hle:=nLc ((log L)^8/2);rw[show (ceil ((log L)^8/2):O)=0 by exact_mod_cast h0] at hle
  have:(0:O) < (log L)^8/2:=by positivity
  linarith
 have j3:(a:O)<=(log L)^8:=by have h2:(2:O)<=(log L)^8:=(by norm_num:(2:O)<=2000000^8).trans (pLl (by norm_num) h9 8);linarith only[ceil_lt_add_one (show (0:O)<=(log L)^8/2 by positivity),h2]
 have hlog8:(log L)^8<=L/4:=by
  set t:=log L
  have j6:t^9/362880<=L:=by
   rw[<- exp_log h3,show (362880:O)=(factorial 9:O) by norm_num[factorial]]
   exact (Finset.single_le_sum (f:=λ i=>t^i/(factorial i:O)) (λ _ _=>by positivity) (mem_range.mpr (by omega:9 < 10))).trans (Real.sum_le_exp_of_nonneg (by linarith) 10)
  have h4t:4*t^8<=t^9/362880:=by rw[lDi (by norm_num)];have:=mlR (show (4*362880:O)<=t by linarith) (show (0:O)<=t^8 by positivity);linarith only[this,show (4*362880:O)*t^8=4*t^8*362880 by ring,show t*t^8=t^9 by ring]
  linarith only[j6,h4t]
 have hab:a<=b:=by
  have hN:a < b+1:=by exact_mod_cast (show (a:O) < (b:O)+1 by linarith only[j3,hlog8,nL1 (L/2)])
  omega
 let J:FS ℕ:=Finset.Icc a b
 have jb:J.image (λ j=>2*j)⊆CF G:=λ m hm=>by
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hm;obtain ⟨haj,hjb⟩:=Finset.mem_Icc.mp hj
  have h8:2*j∈G.cycleLengths:=ja (2*j) ⟨j,by ring⟩ (by have h1:=nLc ((log L)^8/2);have h2:(a:O)<=(j:O):=(by exact_mod_cast haj);push_cast;linarith) (by have h1:(j:O)<=(b:O):=(by exact_mod_cast hjb);have h2:=nFl (show (0:O)<=L/2 by positivity);push_cast;linarith)
  rw[<- q6 G] at h8;exact h8
 have j4:∑ j∈J,(1:O)/((2*j:ℕ):O)<=W G:=
  (Finset.sum_image (f:=λ m:ℕ=>(1:O)/(m:O)) (g:=λ j=>2*j) (λ _ _ _ _ h=>by dsimp at h;omega)).symm.le.trans (sum_le_sum_of_subset_of_nonneg jb (λ _ _ _=>by positivity))
 have hsum_lb:(1/2:O)*(log ((b+1:ℕ):O) - log (a:O))<=W G:=by
  rw[<- Finset.sum_Ico_sub (f:=λ k:ℕ=>log (k:O)) (by omega:a<=b+1),Finset.mul_sum]
  refine (sum_le_sum (s:=Finset.Ico a (b+1)) λ j hj=>?_).trans j4
  have hj1:1<=j:=lT h4 (Finset.mem_Ico.mp hj).1;have j0:(0:O) < (j:O):=by exact_mod_cast (show 0 < j by omega)
  have j7:log ((j+1:ℕ):O) - log (j:O)<=1/(j:O):=by
   rw[<- Real.log_div (by positivity) j0.ne',show ((j+1:ℕ):O)/(j:O)=1+1/(j:O) by push_cast;field_simp]
   exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw[show (1:O)/((2*j:ℕ):O)=(1/2:O)*(1/(j:O)) by push_cast;ring];exact mlL j7 (by norm_num)
 have hlogb:log L - 1<=log ((b+1:ℕ):O):=by
  have h1:log (L/2)<=log ((b+1:ℕ):O):=lLl (by positivity) (by push_cast;exact (nL1 (L/2)).le)
  rw[Real.log_div h3.ne' (by norm_num)] at h1
  have hlog2:log 2<=1:=by rw[Real.log_le_iff_le_exp (by norm_num)];linarith[add_one_le_exp (1:O)]
  linarith
 have hloga:log (a:O)<=8*log (log L):=by have h1:=lLl (show (0:O) < (a:O) by exact_mod_cast (show 0 < a by omega)) j3;rwa[lP] at h1
 linarith

def qH {V:Type*} (G:SG V) (S:FS V) (r:ℕ):Prop:=
 ∃ (A:FS V) (mid:Sym2 V->V), A⊆S/\#A=r/\
  (∀ u∈A,∀ v∈A,u≠v->mid s(u,v)∈S/\mid s(u,v) ∉ A/\G.Adj u (mid s(u,v))/\G.Adj v (mid s(u,v)))/\
  (∀ u1∈A,∀ v1∈A,u1≠v1->∀ u2∈A,∀ v2∈A,u2≠v2->mid s(u1,v1)=mid s(u2,v2)->s(u1,v1)=s(u2,v2))

lemma qI {V:Type*} {G:SG V} {S:FS V} {r:ℕ} (ji:qH G S r) (_hr:3<=r) : ∀ m:ℕ,Even m->6<=m->m<=2*r->m∈G.cycleLengths:=by
 obtain ⟨A,jg,_,jc,j9,h8⟩:=ji;intro m ⟨t,hm⟩ hm6 hmr;subst hm
 obtain ⟨B,hBA,jb⟩:=exists_subset_card_eq (jc ▸ (by omega:t<=r))
 let e:Fin t ≃ B:=(Fintype.equivFinOfCardEq (by simp[jb])).symm;let a:Fin t->V:=λ i=>(e i).1
 have h5:∀ i,a i∈A:=λ i=>hBA (e i).2
 have h0:Injective a:=λ i j h=>e.injective (Subtype.ext h)
 have hne:∀ {i j:Fin t},i.val≠j.val->a i≠a j:=λ h heq=>h (congrArg Fin.val (h0 heq))
 have hmid_eq:∀ {x y p q:Fin t},x.val≠y.val->p.val≠q.val->jg s(a x,a y)=jg s(a p,a q)->(x.val=p.val/\y.val=q.val)\/(x.val=q.val/\y.val=p.val):=λ {x y p q} hxy hpq heq=>by
  have jf:=h8 (a x) (h5 x) (a y) (h5 y) (hne hxy) (a p) (h5 p) (a q) (h5 q) (hne hpq) heq
  rw[Sym2.eq_iff] at jf;rcases jf with ⟨h1,h2⟩ | ⟨h1,h2⟩;exact Or.inl ⟨congrArg Fin.val (h0 h1),congrArg Fin.val (h0 h2)⟩;exact Or.inr ⟨congrArg Fin.val (h0 h1),congrArg Fin.val (h0 h2)⟩
 have jd:∀ k (hk:k < t),∃ p:G.Walk (a ⟨0,by omega⟩) (a ⟨k,hk⟩),p.IsPath/\p.length=2*k/\
   (∀ v∈p.support,(∃ i:Fin t,i.val<=k/\v=a i)\/(∃ i:Fin t,∃ hi:i.val < k,v=jg s(a i,a ⟨i.val+1,lL3 hi hk⟩))):=λ k=>by
  induction k with
  | zero=>exact λ hk=>⟨.nil,Walk.IsPath.nil,rfl,λ v hv=>by simp only[support_nil,List.mem_singleton] at hv;exact Or.inl ⟨⟨0,hk⟩,le_rfl,hv⟩⟩
  | succ k ih=>
   intro hk;obtain ⟨p,hp,ja,h6⟩:=ih (by omega);let i0:Fin t:=⟨k,by omega⟩;let i1:Fin t:=⟨k+1,hk⟩
   have hw:=j9 (a i0) (h5 i0) (a i1) (h5 i1) (hne (by simp[i0,i1]))
   have h4:jg s(a i0,a i1) ∉ p.support:=λ j5=>by
    rcases h6 _ j5 with ⟨j,_,hj⟩ | ⟨j,je,hj⟩;exact hw.2.1 (hj ▸ h5 j)
    rcases hmid_eq (by simp[i0,i1]) (by simp) hj with ⟨h1,_⟩ | ⟨_,h2⟩ <;> simp[i0,i1] at * <;> omega
   have j2:a i1 ∉ p.support:=λ j5=>by
    rcases h6 _ j5 with ⟨j,je,hj⟩ | ⟨j,je,hj⟩;have:=congrArg Fin.val (h0 hj);simp[i1] at this;omega
    exact (j9 (a j) (h5 j) (a ⟨j.val+1,by omega⟩) (h5 _) (hne (by simp))).2.1 (hj ▸ h5 i1)
   let p1:=p.concat hw.2.2.1;let p2:=p1.concat hw.2.2.2.symm
   have j4:p1.IsPath:=by rw[wIp,support_concat,<- concat_eq_append];exact hp.support_nodup.concat h4
   have h9:a i1 ∉ p1.support:=by rw[support_concat,mem_append,List.mem_singleton];rintro (h | h);exact j2 h;exact hw.2.1 (h ▸ h5 i1)
   refine ⟨p2,by rw[wIp,support_concat,<- concat_eq_append];exact j4.support_nodup.concat h9,by simp[p2,p1,ja];omega,λ v hv=>?_⟩
   rw[support_concat,mem_append,List.mem_singleton,support_concat,mem_append,List.mem_singleton] at hv
   rcases hv with (hv | rfl) | rfl
   . rcases h6 v hv with ⟨j,je,hj⟩ | ⟨j,je,hj⟩;exact Or.inl ⟨j,by omega,hj⟩;exact Or.inr ⟨j,by omega,hj⟩
   . exact Or.inr ⟨i0,by simp[i0],rfl⟩
   . exact Or.inl ⟨i1,le_rfl,rfl⟩
 obtain ⟨p,hp,ja,h6⟩:=jd (t - 1) (by omega);let i0:Fin t:=⟨0,by omega⟩;let h3:Fin t:=⟨t - 1,by omega⟩
 have hw:=j9 (a h3) (h5 h3) (a i0) (h5 i0) (hne (by simp[h3,i0];omega))
 have h4:jg s(a h3,a i0) ∉ p.support:=λ j5=>by
  rcases h6 _ j5 with ⟨j,_,hj⟩ | ⟨j,je,hj⟩;exact hw.2.1 (hj ▸ h5 j)
  rcases hmid_eq (by simp[h3,i0];omega) (by simp) hj with ⟨h1,_⟩ | ⟨h1,h2⟩ <;> simp[h3,i0] at * <;> omega
 let q:=p.concat hw.2.2.1
 have jj:=qa q (by rw[wIp,support_concat,<- concat_eq_append];exact hp.support_nodup.concat h4) (by simp[q,ja];omega) hw.2.2.2.symm
 rwa[show q.length+1=t+t by simp[q,ja];omega] at jj

lemma qJ {V:Type*} {G:SG V} {S U W:FS V} {r:ℕ} (hUS:U⊆S) (hWS:W⊆S) (jl:Disjoint U W) (jn:U.Nonempty) (jm:#W^2<=#U) (js:∀ u∈U,r<=#(W.filter (G.Adj u))) : qH G S r:=by
 let h0:FS (Sym2 V):=W.offDiag.image (λ p=>s(p.1,p.2))
 let j0:FS (Sym2 V)->Prop:=λ I=>I⊆h0/\∃ f:Sym2 V->V,Set.InjOn f (I:Set (Sym2 V))/\∀ e∈I,f e∈U/\∀ x∈e,G.Adj (f e) x
 obtain ⟨I,jd,je⟩:=exists_max_image (h0.powerset.filter j0) Finset.card ⟨∅,rF ⟨mem_powerset.mpr (empty_subset _),empty_subset _,λ _=>jn.choose,by simp,by simp⟩⟩
 obtain ⟨h3,f,j9,h6⟩:=(pF jd).2
 have h9:#I < #U:=by
  have h1:#I<=#W*#W - #W:=(cL h3).trans (card_image_le.trans (by rw[Finset.offDiag_card]))
  by_cases hW:#W=0
  . have:=jn.card_pos;rw[hW] at h1;omega
  . rw[sq] at jm;have:0 < #W:=by omega
    have:#W<=#W*#W:=Nat.le_mul_self #W;omega
 have j3:(U \ I.image f).Nonempty:=card_pos.mp (by rw[card_sdiff_of_subset (λ x hx=>by obtain ⟨e,he,rfl⟩:=mem_image.mp hx;exact (h6 e he).1)];have:=card_image_le (s:=I) (f:=f);omega)
 obtain ⟨u0,hu0⟩:=j3;obtain ⟨jj,j1⟩:=pS hu0
 obtain ⟨A,jh,jg⟩:=exists_subset_card_eq (js u0 jj);have jo:A⊆W:=jh.trans (filter_subset _ _)
 have h4:∀ x∈A,∀ y∈A,x≠y->s(x,y)∈I:=λ x hx y hy ji=>by
  by_contra h8;let I':=insert s(x,y) I;let f':Sym2 V->V:=Function.update f s(x,y) u0
  have j2:s(x,y)∈h0:=mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨jo hx,jo hy,ji⟩,rfl⟩
  have hneI:∀ {e},e∈I->e≠s(x,y):=λ he h=>h8 (h ▸ he)
  have j4:j0 I':=⟨Finset.insert_subset j2 h3,f',λ e1 he1 e2 he2 j6=>by
   dsimp only[f'] at j6;rcases mem_insert.mp he1 with rfl | he1' <;> rcases mem_insert.mp he2 with rfl | he2'
   . rfl
   . rw[Function.update_self,update_of_ne (hneI he2')] at j6;exact absurd (mem_image.mpr ⟨e2,he2',j6.symm⟩) j1
   . rw[update_of_ne (hneI he1'),Function.update_self] at j6;exact absurd (mem_image.mpr ⟨e1,he1',j6⟩) j1
   . rw[update_of_ne (hneI he1'),update_of_ne (hneI he2')] at j6;exact j9 he1' he2' j6,
   λ e he=>by
    dsimp only[f'];rcases mem_insert.mp he with rfl | he'
    . rw[Function.update_self];exact ⟨jj,λ z hz=>by rcases Sym2.mem_iff.mp hz with rfl | rfl;exact (pF (jh hx)).2;exact (pF (jh hy)).2⟩
    . rw[update_of_ne (hneI he')];exact h6 e he'⟩
  have hle:=je I' (rF ⟨mem_powerset.mpr j4.1,j4⟩);rw[card_insert_of_notMem h8] at hle;omega
 exact ⟨A,f,jo.trans hWS,jg,λ x hx y hy ji=>by have hp:=h6 s(x,y) (h4 x hx y hy ji);exact ⟨hUS hp.1,λ hm=>pD jl hp.1 (jo hm),(hp.2 x (Sym2.mem_mk_left x y)).symm,(hp.2 y (Sym2.mem_mk_right x y)).symm⟩,
  λ u1 hu1 v1 hv1 h1 u2 hu2 v2 hv2 h2=>j9 (h4 u1 hu1 v1 hv1 h1) (h4 u2 hu2 v2 hv2 h2)⟩

def qK (e1 k x:O):O:=if x < k/5 then 0 else e1/(log (15*x/k))^2
lemma qL {e1 k x:O} (hx:k/5<=x) : qK e1 k x=e1/(log (15*x/k))^2:=by unfold qK;rw[if_neg (not_lt.mpr hx)]
lemma qM:(2:O) < log (15/2):=by
 rw[lIt (by norm_num)];have he:exp 1 < 2.72:=by linarith[e1l]
 calc exp 2=exp 1*exp 1:=by rw[<- exp_add];norm_num
  _ < 2.72*2.72:=mul_lt_mul he he.le (ePp 1) (by norm_num)
  _ < 15/2:=by norm_num
lemma qN:(1/3:O) < log (8/5):=by
 rw[lIt (by norm_num)]
 have hpow:(exp (1/3))^3 < (8/5:O)^3:=by rw[<- exp_nat_mul,show ((3:ℕ):O)*(1/3:O)=1 by norm_num];linarith[e1l]
 nlinarith[ePp (1/3),sq_nonneg (exp (1/3) - 8/5)]
lemma qO {e1 k x y:O} (hε:0<=e1) (hk:0 < k) (hx:k/5<=x) (hxy:x<=y) : qK e1 k y<=qK e1 k x:=by
 rw[qL hx,qL (hx.trans hxy)]
 have hx0:0 < x:=by linarith
 have h2:0 < log (15*x/k):=lPs (by rw[lt_div_iff₀ hk];linarith)
 exact dLl hε (sq_pos_of_pos h2) (pLl h2.le (lLl (by positivity) (dLr (by linarith) hk.le)) 2)
lemma qP {e1 k x y:O} (hε:0<=e1) (hk:0 < k) (hx:k/2<=x) (hxy:x<=y) : x*qK e1 k x<=y*qK e1 k y:=by
 rw[qL (by linarith:k/5<=x),qL (by linarith:k/5<=y)]
 have h0:0 < x:=by linarith
 have hy0:0 < y:=by linarith
 have hux:2 < log (15*x/k):=qM.trans_le (lLl (by norm_num) (by rw[div_le_div_iff₀ (by norm_num) hk];linarith))
 have huy:log (15*x/k)<=log (15*y/k):=lLl (by positivity) (dLr (by linarith) hk.le)
 have hux0:0 < log (15*x/k):=by linarith
 have huy0:0 < log (15*y/k):=by linarith
 have hsq:log (15*y/k)<=log (15*x/k)*sqrt (y/x):=by
  rw[show 15*y/k=(15*x/k)*(y/x) by field_simp,log_mul (by positivity) (by positivity)]
  set t:=sqrt (y/x)
  have ht1:1<=t:=by rw[Real.le_sqrt (by norm_num) (by positivity),one_pow];exact (one_le_div h0).mpr hxy
  have hlog_yx:log (y/x)<=2*(t - 1):=by rw[<- sq_sqrt (show (0:O)<=y/x by positivity),lP];push_cast;linarith[Real.log_le_sub_one_of_pos (by linarith:0 < t)]
  nlinarith
 have h6:(log (15*y/k))^2<=(log (15*x/k))^2*(y/x):=by have h1:=pLl (by linarith) hsq 2;rwa[mul_pow,sq_sqrt (by positivity)] at h1
 have h4:x/(log (15*x/k))^2<=y/(log (15*y/k))^2:=by rw[div_le_div_iff₀ (by positivity) (by positivity)];have h2:=mlL h6 h0.le;linarith[show x*((log (15*x/k))^2*(y/x))=y*(log (15*x/k))^2 by field_simp]
 rw[show x*(e1/(log (15*x/k))^2)=e1*(x/(log (15*x/k))^2) by ring,show y*(e1/(log (15*y/k))^2)=e1*(y/(log (15*y/k))^2) by ring];exact mlL h4 hε

def qQ {V:Type*} (G:SG V) (S:FS V) (e1 k:O):Prop:=∀ X⊆S,k/2<=(#X:O)->2*#X<=#S->qK e1 k (#X:O)*(#X:O)<=(#(qn G S X):O)

set_option maxHeartbeats 400000 in
lemma qU {V:Type*} (G:SG V) (S0:FS V) {d0 k:O} (k2:0 < d0) (hk:0 < k) (hS0:S0.Nonempty) (jv:d0*(#S0:O)<=∑ u∈S0,(dS G S0 u:O)) : ∃ S⊆S0,S.Nonempty/\qQ G S (1/100) k/\(∀ v∈S,d0/4<=(dS G S v:O)):=by
 let g:O->O:=λ x=>if x < k/5 then 1 - 1/(4*log 3) else 1 - 1/(4*log (15*x/k))
 have jb:1 < log 3:=by rw[lIt (by norm_num)];linarith[e1l]
 have h4:∀ x:O,3/4<=g x/\g x<=1:=λ x=>by
  dsimp only[g];split_ifs with h
  . exact ⟨by linarith[one_div_le_one_div_of_le (by norm_num:(0:O) < 4) (by linarith:4<=4*log 3)],by have:(0:O)<=1/(4*log 3):=(by positivity);linarith⟩
  . push Not at h;have jj:1 < log (15*x/k):=jb.trans_le (lLl (by norm_num) (by rw[lDi hk];linarith))
    exact ⟨by linarith[one_div_le_one_div_of_le (by norm_num:(0:O) < 4) (by linarith:4<=4*log (15*x/k))],by have:(0:O)<=1/(4*log (15*x/k)):=(by positivity);linarith⟩
 have j5:∀ x y:O,x<=y->g x<=g y:=λ x y hxy=>by
  dsimp only[g];split_ifs with hx hy hy
  . exact le_rfl
  . push Not at hy;have:=one_div_le_one_div_of_le (by linarith:(0:O) < 4*log 3) (show 4*log 3<=4*log (15*y/k) by linarith[lLl (by norm_num) (show 3<=15*y/k by rw[lDi hk];linarith)]);linarith
  . linarith
  . push Not at hx hy;have hx0:0 < x:=by linarith
    have jj:1 < log (15*x/k):=jb.trans_le (lLl (by norm_num) (by rw[lDi hk];linarith))
    have:=one_div_le_one_div_of_le (by linarith:(0:O) < 4*log (15*x/k)) (show 4*log (15*x/k)<=4*log (15*y/k) by linarith[lLl (by positivity) (dLr (by linarith:15*x<=15*y) hk.le)]);linarith
 let h8:FS V->Prop:=λ S=>S.Nonempty/\d0*g (#S:O)*(#S:O)<=∑ u∈S,(dS G S u:O)
 have j4:h8 S0:=⟨hS0,(show d0*g (#S0:O)*(#S0:O)<=d0*(#S0:O) by have:=mlR (mlL (h4 (#S0:O)).2 k2.le) (nCn (α:=O) #S0);linarith).trans jv⟩
 obtain ⟨S,j3,h7⟩:=Finset.exists_min_image (S0.powerset.filter h8) Finset.card ⟨S0,rF ⟨mem_powerset.mpr sR,j4⟩⟩
 have j6:S⊆S0:=mem_powerset.mp (pF j3).1;have h3:h8 S:=(pF j3).2
 have hmin:∀ T⊆S,T.Nonempty->#T < #S->∑ w∈T,(dS G T w:O) < d0*g (#T:O)*(#T:O):=λ T hTS hTne hTlt=>by
  by_contra jd;push Not at jd;exact absurd (h7 T (rF ⟨mem_powerset.mpr (hTS.trans j6),hTne,jd⟩)) (not_le.mpr hTlt)
 refine ⟨S,j6,h3.1,?_,?_⟩
 . intro X jo hXk hX2;by_contra js;push Not at js
   set x:O:=(#X:O);set y:O:=(#(qn G S X):O);set m:O:=(#S:O);set u:O:=log (15*x/k)
   have h9:0 < x:=by linarith
   have jm:X.Nonempty:=card_pos.mp (by dsimp only[x] at h9;exact_mod_cast h9)
   have hu2:2 < u:=qM.trans_le (lLl (by norm_num) (by rw[div_le_div_iff₀ (by norm_num) hk];linarith))
   rw[qL (by linarith:k/5<=x)] at js
   have hy_lt_x4:y < x/4:=by
    have h1:(1/100:O)/u^2 < 1/4:=by rw[div_lt_iff₀ (by positivity)];nlinarith
    have:=mul_lt_mul_of_pos_right h1 h9;linarith
   let S1:FS V:=X∪qn G S X;let S2:FS V:=S \ X
   have j9:(#S1:O)=x+y:=by rw[card_union_of_disjoint (qr G S X)];push_cast;rfl
   have j7:(#S2:O)=m - x:=by rw[card_sdiff_of_subset jo,Nat.cast_sub (cL jo)]
   have jr:2*x<=m:=by dsimp only[x,m];exact_mod_cast hX2
   have ja:=hmin S1 (uS jo (qq G S X)) (jm.mono sUl) (by exact_mod_cast (show (#S1:O) < (#S:O) by dsimp only[m] at *;linarith))
   have j8:=hmin S2 sS (card_pos.mp (by rw[card_sdiff_of_subset jo];have:=jm.card_pos;omega)) (by exact_mod_cast (show (#S2:O) < (#S:O) by dsimp only[m] at *;linarith))
   have h6:∑ w∈S,dS G S w<=∑ w∈S1,dS G S1 w+∑ w∈S2,dS G S2 w:=by
    have h5:∀ T:FS V,∑ w∈T,dS G T w=#((T ×ˢ T).filter (λ p=>G.Adj p.1 p.2)):=λ T=>by rw[card_filter,Finset.sum_product];exact sum_congr rfl λ _ _=>by rw[<- card_filter];rfl
    rw[h5 S,h5 S1,h5 S2]
    refine (cL λ p hp=>?_).trans (cUl _ _)
    obtain ⟨hpS,j2⟩:=pF hp;obtain ⟨k0,jz⟩:=Finset.mem_product.mp hpS
    by_cases h1:p.1∈X
    . refine mUl _ (rF ⟨mem_product.mpr ⟨mUl _ h1,?_⟩,j2⟩);by_cases h2:p.2∈X;exact mUl _ h2;exact mUr _ ((qo G S X p.2).mpr ⟨jz,h2,p.1,h1,j2⟩)
    . by_cases h2:p.2∈X;exact mUl _ (rF ⟨mem_product.mpr ⟨mUr _ ((qo G S X p.1).mpr ⟨k0,h1,p.2,h2,j2.symm⟩),mUl _ h2⟩,j2⟩)
      exact mUr _ (rF ⟨mem_product.mpr ⟨rS ⟨k0,h1⟩,rS ⟨jz,h2⟩⟩,j2⟩)
   have hedge_R:(∑ w∈S,(dS G S w:O))<=∑ w∈S1,(dS G S1 w:O)+∑ w∈S2,(dS G S2 w:O):=by exact_mod_cast h6
   rw[j9] at ja;rw[j7] at j8
   have hpot:g m*m < g (x+y)*(x+y)+g (m - x)*(m - x):=lt_of_mul_lt_mul_left (by linarith[h3.2]) k2.le
   -- Inline qR potential inequality
   have hy0:0<=y:=nCn _
   have h5:1/(48*u^2)<=g m - g (x+y):=by
    rw[show g (x+y)=1 - 1/(4*log (15*(x+y)/k)) by dsimp only[g];rw[if_neg (not_lt.mpr (by linarith))],
     show g m=1 - 1/(4*log (15*m/k)) by dsimp only[g];rw[if_neg (not_lt.mpr (by linarith))]]
    set t:=log (15*(x+y)/k);set s:=log (15*m/k)
    have ht2:2 < t:=hu2.trans_le (lLl (by positivity) (dLr (by linarith) hk.le))
    have hst:t+1/3<=s:=by
     have hxy0:0 < x+y:=by linarith
     have h15m:15*m/k=(15*(x+y)/k)*(m/(x+y)):=by field_simp
     have hs_eq:s=t+log (m/(x+y)):=by dsimp only[s,t];rw[h15m,log_mul (by positivity) (by positivity)]
     have:=qN.trans_le (lLl (by norm_num) (show 8/5<=m/(x+y) by rw[div_le_div_iff₀ (by norm_num) hxy0];linarith))
     linarith
    have h54:t<=5/4*u:=by
     have hxy0:0 < x+y:=by linarith only[h9,hy0]
     have h15xy:15*(x+y)/k=(15*x/k)*((x+y)/x):=by rw[<- mul_div_mul_comm,mul_assoc,mul_comm x (x+y),<- mul_assoc,mul_div_mul_right _ _ h9.ne']
     have ht_eq:t=u+log ((x+y)/x):=by dsimp only[t,u];rw[h15xy,log_mul (div_pos (mul_pos (by norm_num) h9) hk).ne' (div_pos hxy0 h9).ne']
     have hxy_le:(x+y)/x<=5/4:=by rw[div_le_div_iff₀ h9 (by norm_num)];linarith only[hy_lt_x4]
     linarith only[ht_eq,hxy_le,hu2,Real.log_le_sub_one_of_pos (div_pos hxy0 h9)]
    have ht_pos:0 < t:=by linarith only[ht2]
    have hu_pos:0 < u:=by linarith only[hu2]
    have hs_pos:0 < s:=by linarith only[ht2,hst]
    have hst_eq:1 - 1/(4*s) - (1 - 1/(4*t))=(s - t)/(4*t*s):=by rw[sub_sub_sub_cancel_left,div_sub_div _ _ (mul_ne_zero (by norm_num) ht_pos.ne') (mul_ne_zero (by norm_num) hs_pos.ne')];ring
    rw[hst_eq]
    by_cases j2:2*t<=s
    . exact (one_div_le_one_div_of_le (mul_pos (by norm_num) ht_pos) (by nlinarith only[h54,hu2]:8*t<=48*u^2)).trans (by rw[div_le_div_iff₀ (mul_pos (by norm_num) ht_pos) (mul_pos (mul_pos (by norm_num) ht_pos) hs_pos)];nlinarith only[j2,ht_pos,hs_pos])
    . exact (one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos ht_pos 2)) (by nlinarith only[h54,ht_pos,hu2]:24*t^2<=48*u^2)).trans (by rw[div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos ht_pos 2)) (mul_pos (mul_pos (by norm_num) ht_pos) hs_pos)];nlinarith only[j2,hst,ht_pos,hs_pos])
   have hy_small:y < x*(1/(48*u^2)):=by
    have hu2p:0 < u^2:=pow_pos (by linarith only[hu2]) 2
    have h1:(1/100:O)/u^2 < 1/(48*u^2):=by rw[div_lt_div_iff₀ hu2p (mul_pos (by norm_num) hu2p)];nlinarith only[hu2p]
    nlinarith only[js,h1,h9]
   have h1:g (m - x)*(m - x)<=g m*(m - x):=mlR (j5 _ _ (by linarith only[h9])) (by linarith only[jr,h9])
   have h2:=mlL h5 h9.le;have hg1:=(h4 (x+y)).2;nlinarith only[hpot,h1,h2,hy_small,hg1,hy0,h9]
 . intro v hv;have hcast:(∑ u∈S,(dS G S u:O))=∑ u∈S.erase v,(dS G (S.erase v) u:O)+2*(dS G S v:O):=by exact_mod_cast q8 G S hv
   by_cases k1:(S.erase v).Nonempty
   . have hlt_er:=hmin (S.erase v) (Finset.erase_subset v S) k1 (by rw[card_erase_of_mem hv];have:=h3.1.card_pos;omega)
     have hc:(#(S.erase v):O)=(#S:O) - 1:=by rw[card_erase_of_mem hv,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h3.1.card_pos.ne')];simp
     have je:=j5 (#(S.erase v):O) (#S:O) (by linarith);have jk:=(h4 (#S:O)).1
     have j1:0<=(#S:O) - 1:=by have:(1:O)<=(#S:O):=(by exact_mod_cast h3.1.card_pos);linarith
     have h1:d0*g (#(S.erase v):O)*(#(S.erase v):O)<=d0*g (#S:O)*((#S:O) - 1):=by rw[hc] at je ⊢;exact mlR (mlL je k2.le) j1
     nlinarith[h3.2]
   . have hS1:S={v}:=by have:=insert_erase hv;rw[not_nonempty_iff_eq_empty.mp k1] at this;exact this.symm
     have jc:=h3.2;rw[hS1] at jc
     have h0:dS G {v} v=0:=by unfold dS;rw[Finset.filter_singleton,if_neg (G.loopless.irrefl v)];rfl
     rw[Finset.sum_singleton,card_singleton,h0,Nat.cast_zero,Nat.cast_one,mul_one] at jc;nlinarith[(h4 1).1]

lemma qV {V:Type*} [Fintype V] (G:SG V) (S0:FS V) {d:ℕ} {e2:O} (hd:1<=d) (he2:0 < e2) (hS0:S0.Nonempty) (havg:8*(d:O)*(#S0:O)<=∑ u∈S0,(dS G S0 u:O)) : ∃ (H:SG V) (S:FS V) (h0:V->Bool), H<=G/\S⊆S0/\S.Nonempty/\qk H h0/\qQ H S (1/100) (e2*(d:O))/\(∀ v∈S,d<=dS H S v):=by
 obtain ⟨h0,h6⟩:=qh G S0;let B:=bip G h0
 have h3:4*(d:O)*(#S0:O)<=∑ u∈S0,(dS B S0 u:O):=by
  have hsum:∑ u∈S0,(dS G S0 u:O)<=2*∑ u∈S0,(dS B S0 u:O):=by rw[Finset.mul_sum];exact sum_le_sum λ u hu=>by exact_mod_cast (show dS G S0 u<=2*dS B S0 u by rw[qj];exact h6 u hu)
  linarith
 have hd_pos:(0:O) < (d:O):=by exact_mod_cast (show 0 < d by omega)
 obtain ⟨S,h8,h7,h4,h5⟩:=qU B S0 (d0:=4*(d:O)) (k:=e2*(d:O)) (by positivity) (by positivity) hS0 h3
 exact ⟨B,S,h0,qi G h0,h8,h7,ql G h0,h4,λ v hv=>by exact_mod_cast (show (d:O)<=(dS B S v:O) by linarith[h5 v hv])⟩

lemma qW {t:O} (ht0:0<=t) (ht1:t<=1) : exp (t/2)<=1+t:=by
 have h2:(1:O)<=(1+t)*exp (-(t/2)):=by nlinarith[add_one_le_exp (-(t/2))]
 rwa[Real.exp_neg,<- div_eq_mul_inv,one_le_div (ePp _)] at h2

lemma qX {α:O} (hα:1<=α) : (log α)^5<=3125*α:=by
 have h2:=pLl (show (0:O)<=log α/5 by have:=lNn hα;positivity) (show log α/5<=exp (log α/5) by linarith[add_one_le_exp (log α/5)]) 5
 rw[<- exp_nat_mul,show ((5:ℕ):O)*(log α/5)=log α by norm_num;ring,exp_log (by linarith:0 < α),div_pow,show (5:O)^5=3125 by norm_num,dLi (by norm_num:(0:O) < 3125)] at h2;linarith

lemma qY {t:O} (ht0:0<=t) (ht1:t<=1) : exp t - 1<=2*t:=by
 have h0:exp t<=(1 - t)*exp 0+t*exp 1:=by simpa using convexOn_exp.2 (Set.mem_univ (0:O)) (Set.mem_univ (1:O)) (by linarith:0<=1 - t) ht0 (by ring)
 rw[Real.exp_zero] at h0;nlinarith[e1l]

lemma qZ_gen {k:ℕ} (hk:1<=k) {x y:O} (hx:exp (k:O)<=x) (h6:x<=y) : x/(log x)^k<=y/(log y)^k:=by
 have h0:0 < x:=lL2 (ePp _) hx;have h4:0 < y:=lL2 h0 h6;have hk0:(0:O) < (k:O):=by exact_mod_cast (show 0 < k by omega)
 have ha:(k:O)<=log x:=by have:=lLl (ePp _) hx;rwa[log_exp] at this
 have hab:log x<=log y:=lLl h0 h6
 have hlogx:0 < log x:=by linarith
 have hlogy:0 < log y:=by linarith
 have h5:log y/log x<=exp ((log y - log x)/(k:O)):=by
  have h1:log y/log x=1+(log y - log x)/log x:=by field_simp;ring
  have h2:=dLl (by linarith:(0:O)<=log y - log x) hk0 ha
  linarith[add_one_le_exp ((log y - log x)/(k:O))]
 have h3:=pLl (by positivity) h5 k
 rw[<- exp_nat_mul,mul_div_cancel₀ _ hk0.ne',Real.exp_sub,exp_log h4,exp_log h0,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at h3
 rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith

lemma qZ {x y:O} (hx:exp 10<=x) (h6:x<=y) : x/(log x)^10<=y/(log y)^10:=qZ_gen (k:=10) (by omega) (by norm_num;exact hx) h6
lemma q00 {C α β:O} (hβ:0 < β) : ∀ᶠ x:O in atTop,C*(log x)^α<=x^β:=by
 have hlo:=isLittleO_log_rpow_rpow_atTop α hβ;have hbd:=hlo.bound (show (0:O) < (max |C| 1)⁻¹ by positivity)
 filter_upwards [hbd,eGe (1:O)] with x hx hx1
 rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rNn (lNn hx1) _),
  abs_of_nonneg (rNn (by linarith) _)] at hx
 have hC:C<=max |C| 1:=(le_abs_self C).trans (lMl _ _);have h0:0 < max |C| 1:=lL2 (by norm_num) (lMr _ _)
 calc
  C*(log x)^α<=max |C| 1*(log x)^α :=
   mlR hC (rNn (lNn hx1) _)
  _<=max |C| 1*((max |C| 1)⁻¹*x^β):=mlL hx h0.le
  _=x^β:=by field_simp
lemma q01 {C:O} (a:ℕ) {β:O} (hβ:0 < β) : ∀ᶠ x:O in atTop,C*(log x)^a<=x^β:=by
 filter_upwards [q00 (C:=C) (α:=(a:O)) hβ,
  eGe (1:O)] with x hx _
 rwa [rN] at hx
lemma q02 {C:O} (a:ℕ) {β:O} (hβ:0 < β) :
  ∀ᶠ n:O in atTop,C*(log (log n))^a<=(log n)^β :=
 tL.eventually (q01 (C:=C) a hβ)
lemma q03 {C:O} (a:ℕ) {β:O} (hβ:0 < β) : ∀ᶠ n:O in atTop,exp (C*(log (log n))^a)<=n^β:=by
 filter_upwards [q02 (C:=C/β) a (β:=1) (by norm_num),
  eGe (1:O)] with n hn hn1
 rw[r1] at hn;rw[rpow_def_of_pos (by linarith:0 < n)];apply eLe.mpr
 have h1:C*(log (log n))^a<=β*log n:=by
  have:=mlL hn hβ.le
  have heq:β*(C/β*(log (log n))^a)=C*(log (log n))^a:=by field_simp
  linarith
 linarith
lemma q04 {C K:O} : ∀ᶠ n:O in atTop,C*(log n)^K<=exp ((log (log n))^2):=by
 have h2:Filter.Tendsto (λ n:O=>log (log n)) atTop atTop :=
  tL.comp tL
 filter_upwards [h2.eventually_ge_atTop (max (|K| + 2) (log (max C 1)+2)),
  lGe 1] with n hn hln
 set t:=log (log n);have ht1:|K| + 2<=t:=lT (lMl _ _) hn;have ht2:log (max C 1)+2<=t:=lT (lMr _ _) hn
 have h1:0 < t:=by linarith [abs_nonneg K]
 have h3:max C 1*(log n)^K<=exp (t^2):=by
  have h0:max C 1*(log n)^K=exp (log (max C 1)+K*t):=by
   rw[exp_add,exp_log (lL2 (by norm_num) (lMr C 1)),
    rpow_def_of_pos (by linarith:0 < log n)]
   congr 1;dsimp only[t];ring
  rw[h0];apply eLe.mpr;have hKt:K*t <= |K| * t:=mlR (le_abs_self K) h1.le;nlinarith
 have hC:C<=max C 1:=lMl _ _
 calc
  C*(log n)^K<=max C 1*(log n)^K :=
    mlR hC (rNn (by linarith) _)
  _<=exp (t^2):=h3
lemma ev_d0 {P:O->Prop} (h:∀ᶠ x:O in atTop,P x) : ∃ d0:ℕ,100<=d0/\∀ x:O,(d0:O)<=x->P x:=by
 obtain ⟨B,hB⟩:=Filter.eventually_atTop.mp h
 exact ⟨max 100 (ceil B),lMl _ _,λ x hx=>hB x ((nLc B).trans ((Nat.cast_le.mpr (lMr 100 (ceil B))).trans hx))⟩
lemma ev_ll (a:O) : ∀ᶠ x:O in atTop,a<=log (log x) := (tL.comp tL).eventually_ge_atTop a
lemma ev_lin {C c:O} (hc:0 < c) : ∀ᶠ x:O in atTop,C<=c*x := by
 filter_upwards [eGe (C/c)] with x hx;have:=mlL hx hc.le;rwa [mul_div_cancel₀ _ hc.ne'] at this
lemma ev_rp {C a b:O} (h:a < b) : ∀ᶠ x:O in atTop,C*x^a<=x^b := by
 have hba:0 < b - a:=by linarith
 filter_upwards [eGe (max 1 ((max C 1)^(1/(b - a))))] with x hx
 have h1:1<=x:=lT (lMl _ _) hx
 have hC:C<=x^(b - a):=by
  have h3:=rLl (by positivity) (lT (lMr _ _) hx) hba.le
  rw[<- rpow_mul (by linarith [lMr C 1]),one_div_mul_cancel hba.ne',r1] at h3
  exact (lMl C 1).trans h3
 calc C*x^a<=x^(b - a)*x^a:=mlR hC (rNn (by linarith) a)
  _=x^b:=by rw[<- rpow_add (by linarith)];ring_nf
lemma ev_lrp {C a b:O} (h:a < b) : ∀ᶠ x:O in atTop,C*(log x)^a<=(log x)^b := tL.eventually (ev_rp h)
lemma ev_llp {C a b:O} (h:a < b) : ∀ᶠ x:O in atTop,C*(log (log x))^a<=(log (log x))^b := tL.eventually (ev_lrp h)
lemma ev_lp {C:O} {a b:ℕ} (h:a < b) : ∀ᶠ x:O in atTop,C*(log x)^a<=(log x)^b := by
 filter_upwards [ev_lrp (C:=C) (a:=a) (b:=b) (by exact_mod_cast h)] with x hx;rwa [rN,rN] at hx
lemma ev_lln {C:O} {a b:ℕ} (h:a < b) : ∀ᶠ x:O in atTop,C*(log (log x))^a<=(log (log x))^b := tL.eventually (ev_lp h)
lemma ev_q1 {C:O} (a:ℕ) : ∀ᶠ x:O in atTop,C*(log x)^a<=x := by
 filter_upwards [q01 (C:=C) a (β:=1) one_pos] with x hx;rwa [r1] at hx
lemma ev_q2 {C:O} (a b:ℕ) (hb:0 < b) : ∀ᶠ x:O in atTop,C*(log (log x))^a<=(log x)^b := by
 filter_upwards [q02 (C:=C) a (β:=(b:O)) (by exact_mod_cast hb)] with x hx;rwa [rN] at hx
lemma ev_q4 {C:O} (k:ℕ) : ∀ᶠ x:O in atTop,C*(log x)^k<=exp ((log (log x))^2) := by
 filter_upwards [q04 (C:=C) (K:=(k:O))] with x hx;rwa [rN] at hx
lemma ev_pow_ll {C1 C2:O} (h1:0<=C1) (h2:0<=C2) (a b:ℕ) {β:O} (hβ:0 < β) :
  ∀ᶠ x:O in atTop,(C1*(log x)^a+1)^(C2*(log (log x))^b)<=x^β := by
 filter_upwards [eGe 2,lGe 2,ev_ll 1,q02 (C:=C2*(a+1:O)/β) (b+1) (β:=1) one_pos,
  ev_lp (C:=C1+1) (a:=a) (b:=a+1) (by omega)] with x hx hl hll hq hlp
 rw[r1] at hq
 have hbp:0 < C1*(log x)^a+1:=by positivity
 have hbase:C1*(log x)^a+1<=(log x)^(a+1):=by have:(1:O)<=(log x)^a:=oLp (by linarith);linarith
 have hlogb:log (C1*(log x)^a+1)<=((a+1:ℕ):O)*log (log x):=by have:=lLl hbp hbase;rwa [lP] at this
 rw[rpow_def_of_pos hbp,rpow_def_of_pos (by linarith:0 < x)];apply eLe.mpr
 have hmul:=mlL hlogb (show (0:O)<=C2*(log (log x))^b by positivity)
 have hq2:C2*(a+1:O)*(log (log x))^(b+1)<=β*log x:=by
  have:=mlL hq hβ.le;have heq:β*(C2*(a+1:O)/β*(log (log x))^(b+1))=C2*(a+1:O)*(log (log x))^(b+1):=by field_simp
  linarith
 have hrew:log (C1*(log x)^a+1)*(C2*(log (log x))^b)=C2*(log (log x))^b*log (C1*(log x)^a+1):=by ring
 have hrew2:C2*(log (log x))^b*(((a+1:ℕ):O)*log (log x))=C2*(a+1:O)*(log (log x))^(b+1):=by push_cast;ring
 linarith [show log x*β=β*log x by ring]
lemma q05 {V:Type*} (U:FS V) (s:ℕ) : #(U.powerset.filter (λ Z=>#Z<=s))<=(#U+1)^s:=by
 let f:(Fin s->Option U)->FS V:=λ g=>(univ:FS (Fin s)).biUnion λ i=>match g i with | none=>∅ | some x=>{x.1}
 refine (cL λ Z hZ=>?_).trans ((card_image_le (s:=(univ:FS (Fin s->Option U))) (f:=f)).trans (by simp [Fintype.card_pi,Fintype.card_option]))
 obtain ⟨hZU,hZs⟩:=pF hZ;let e:Fin #Z ≃ Z:=(Fintype.equivFinOfCardEq (by simp)).symm
 refine mem_image.mpr ⟨λ i=>if hi:i.val < #Z then some ⟨(e ⟨i.val,hi⟩).1,mem_powerset.mp hZU (e ⟨i.val,hi⟩).2⟩ else none,mUv _,?_⟩
 ext v;simp only[f,mB,mUv,true_and]
 exact ⟨λ⟨i,hv⟩=>by split_ifs at hv with hi;simpa using (pSg hv ▸ (e ⟨i.val,hi⟩).2);simp at hv,
  λ hv=>let h1:=e.symm ⟨v,hv⟩;⟨⟨h1.val,lL2 h1.isLt hZs⟩,by rw[dif_pos h1.isLt];simp [h1]⟩⟩
def q06 {V:Type*} (H:SG V) (S A Z:FS V) (k:ℕ):Prop :=
 ∀ i:ℕ,1<=i->#(qn H S (qs H (S \ Z) (i - 1) A)∩Z)<=k*i
def q07 {V:Type*} (H:SG V) (S A Y Z:FS V) (k:ℕ):Prop :=
 ∀ i:ℕ,1<=i->#(qn H S (qs H (S \ (Y∪Z)) (i - 1) A)∩Z)<=k*i
lemma q08 {V:Type*} (H:SG V) (S Z:FS V) {B B':FS V} (h0:B⊆B') (h1:Disjoint B' Z) : qn H S B∩Z⊆qn H S B'∩Z:=by
 intro v hv;obtain ⟨hvN,h2⟩:=pI hv;obtain ⟨hvS,_,u,huB,huv⟩:=(qo H S B v).mp hvN
 exact rI ⟨(qo H S B' v).mpr ⟨hvS,dR.mp h1 h2,u,h0 huB,huv⟩,h2⟩
lemma q0c {e1 e2 d b r:O} (h8:0 < e1) (he11:e1 < 1) (he20:0 < e2) (hd:0 < d) (hr:1<=r) (hb:e2*d/2<=b) (h2:(1+qK e1 (e2*d) b/4)^r<=b/(e2*d/2)) : r+1<=(50000*15/(e2*d*e1^2))*(b*qK e1 (e2*d) b):=by
 have h0:0 < e2*d:=by positivity
 set α:=15*b/(e2*d)
 have hα:15/2<=α:=by rw[div_le_div_iff₀ (by norm_num) h0];linarith
 have hlog2:2 < log α:=qM.trans_le (lLl (by norm_num) hα)
 rw[qL (by linarith:e2*d/5<=b)] at h2 ⊢
 have h5:exp (e1/(8*(log α)^2))<=1+e1/(log α)^2/4:=by
  have ht1:e1/(4*(log α)^2)<=1:=by rw[div_le_one (by positivity)];nlinarith
  have h1:=qW (by positivity) ht1
  rwa[show e1/(4*(log α)^2)/2=e1/(8*(log α)^2) by ring,show e1/(4*(log α)^2)=e1/(log α)^2/4 by ring] at h1
 have h3:exp (r*(e1/(8*(log α)^2)))<=α:=((by rw[<- Real.exp_mul,mul_comm]:exp (r*(e1/(8*(log α)^2)))=(exp (e1/(8*(log α)^2)))^r) ▸ rLl (ePp _).le h5 (by linarith)).trans (h2.trans (by dsimp only[α];rw[div_le_div_iff₀ (by positivity) h0];nlinarith))
 have h4:r*(e1/(8*(log α)^2))<=log α:=by have:=lLl (ePp _) h3;rwa[log_exp] at this
 have hr_ub:r<=8*(log α)^3/e1:=by rw[lDi h8];have:=mlR h4 (show (0:O)<=8*(log α)^2 by positivity);have:r*(e1/(8*(log α)^2))*(8*(log α)^2)=r*e1:=(by field_simp);linarith[show log α*(8*(log α)^2)=8*(log α)^3 by ring]
 have hlog5:(log α)^5<=3125*α:=qX (by linarith)
 have h1:16*(log α)^5/(e1*(log α)^2)=2*(8*(log α)^3/e1):=by field_simp;ring
 have h2':16*(log α)^5/(e1*(log α)^2)<=50000*α/(e1*(log α)^2):=dLr (by linarith) (by positivity)
 have h3':50000*α/(e1*(log α)^2)=(50000*15/(e2*d*e1^2))*(b*(e1/(log α)^2)):=by dsimp only[α];field_simp
 linarith
lemma q12 {e1 e2:O} {d n:ℕ} {x:O} (h5:0 < e1) (h4:0 < e2) (h3:15/e2<=(d:O)) (_hn:100<=n) (hx_lb:e2*(d:O)/2<=x) (hx_ub:x<=(n:O)) : e1/(log (n:O))^2<=qK e1 (e2*(d:O)) x:=by
 have hd_pos:(0:O) < (d:O):=lL2 (by positivity) h3
 have h15:15<=e2*(d:O):=by rw[dLi h4] at h3;linarith only[h3]
 have h1:1 < 15*x/(e2*(d:O)):=by rw[one_lt_div (by positivity)];linarith only[hx_lb,h15]
 have h0:0 < log (15*x/(e2*(d:O))):=lPs h1
 rw[qL (by linarith only[hx_lb,show 0 < e2*(d:O) by positivity])]
 exact dLl h5.le (pow_pos h0 2) (pLl h0.le (lLl (by linarith only[h1]) (by rw[dLi (by positivity)];nlinarith only[h15,hx_ub,show (0:O)<=x by linarith only[hx_lb,h15]])) 2)

lemma q13 {V:Type*} {G:SG V} {x y:V} (q:G.Walk x y) (T:FS V) (hy:y∈T) :
  ∃ (e0:V) (_:e0∈T) (p:G.Walk x e0), p.IsPath/\p.length<=q.length/\(∀ w∈p.support,w∈q.support)/\(∀ w∈p.support,w∈T->w=e0):=by
 suffices ∀ {u v:V} (p:G.Walk u v),p.IsPath->v∈T->∃ (e0:V) (_:e0∈T) (r:G.Walk u e0),r.IsPath/\r.length<=p.length/\(∀ w∈r.support,w∈p.support)/\(∀ w∈r.support,w∈T->w=e0) by
  obtain ⟨e0,he,r,hr,hl,hs,ht⟩:=this q.bypass q.bypass_isPath hy
  exact ⟨e0,he,r,hr,hl.trans (length_bypass_le_length q),λ w hw=>Walk.support_bypass_subset_support q (hs w hw),ht⟩
 intro u v p;induction p with
 | @nil u'=>exact λ _ hv=>⟨u',hv,.nil,Walk.IsPath.nil,le_rfl,λ _ h=>h,λ _ h _=>by simpa using h⟩
 | @cons u' _ _ hadj p' ih=>
   intro hp hv;by_cases hu:u'∈T
   . exact ⟨u',hu,.nil,Walk.IsPath.nil,Nat.zero_le _,λ _ h=>by simp only[support_nil,List.mem_singleton] at h;rw[h];exact wSm _,λ _ h _=>by simpa using h⟩
   . obtain ⟨e0,he,r,hr,hln,hs,ht⟩:=ih hp.of_cons hv
     exact ⟨e0,he,.cons hadj r,Walk.IsPath.cons hr (λ h=>(nodup_cons.mp hp.support_nodup).1 (hs u' h)),by simp;omega,
      λ w hw=>by simp only[support_cons,List.mem_cons] at hw ⊢;exact hw.imp id (hs w),
      λ w hw hwT=>by simp only[support_cons,List.mem_cons] at hw;rcases hw with rfl | h;exact absurd hwT hu;exact ht w h hwT⟩

lemma q14 {V:Type*} {S A B:FS V} (hAS:A⊆S) (hBS:B⊆S) (hA:#S < 2*#A) (hB:#S < 2*#B) : (A∩B).Nonempty:=by
 by_contra h0;rw[not_nonempty_iff_eq_empty] at h0;have h1:=Finset.card_union_add_card_inter A B;rw[h0,card_empty,add_zero] at h1;have:=cL (uS hAS hBS);omega

set_option maxHeartbeats 400000 in
lemma q0f {e1 e2:O} {k:ℕ} (h3:0 < e1) (h8:e1 < 1) (h2:0 < e2) (_he21:e2 < 1) (hk:1<=k) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S A X Y Z:FS V) (d:ℕ),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->A⊆S->X⊆S \ A->Y⊆S \ A->Z⊆S \ A->
   e2*(d:O)/2<=(#A:O)->(#X:O)<=(#A:O)*qK e1 (e2*(d:O)) (#A:O)/4->
   Disjoint (qs H (S \ (X∪Z)) (floor ((log (log (#S:O)))^5)) A) Y->
   (#Y:O)<=(18/e1*(log (#S:O))^3)^(300*k)->q07 H S A Y Z k->
   let m:=floor (18/e1*(log (#S:O))^3);let l0:=floor ((log (log (#S:O)))^5)
   (18/e1*(log (#S:O))^3)^(400*k) < (#(qs H (S \ (X∪Y∪Z)) l0 A):O)/\#S < 2*#(qs H (S \ (X∪Y∪Z)) m A):=by
 have h15l:0 < log (15/2):=lPs (by norm_num)
 let C0:O:=max (log (15/e2*(18/e1)^(400*k))) 0+1200*(k:O)+1
 let C1:O:=max (log ((18/e1)^(400*k))) 0+1200*(k:O)+2
 obtain ⟨d0,hd0,hB⟩:=ev_d0 (
  (eGe (max (15/e2) 2)).and <| (ev_lin (C:=4*(k:O)*(2*(log (15/2))^2)) (c:=e1*e2) (by positivity)).and <|
  (ev_lin (C:=4*(k:O)*50000*15+1) (c:=e2*e1^2) (by positivity)).and <| (ev_ll 2).and <|
  (lGe (max 4 (4*(k:O)+1))).and <| (ev_llp (C:=2*C0/sqrt e1) (a:=1) (b:=3/2) (by norm_num)).and <|
  (ev_lln (C:=4*C1) (a:=1) (b:=2) (by omega)).and <| (ev_q2 (C:=4) 5 3 (by omega)).and <|
  ev_q1 (C:=3*(18/e1)^(400*k)) (1200*k))
 refine ⟨d0,hd0,λ{V} H S A X Y Z d hd hdn hexp hAS hXS hYS hZS hAcard hXcard hYdisj hYcard hZlc=>?_⟩
 set n:O:=(#S:O);set M:O:=18/e1*(log n)^3;set L:O:=(log (log n))^5;set m:=floor M;set l0:=floor L
 obtain ⟨hd15,hlin1,hlin2,_⟩:=hB (d:O) (by exact_mod_cast hd)
 obtain ⟨hn2,_,_,hll2,hl,hll32,hll2b,hL_le,hM_lt⟩:=hB n (by dsimp only[n];exact_mod_cast hd.trans hdn)
 rw[r1] at hll32;rw[pow_one] at hll2b
 have hx2:2<=n:=lT (lMr _ _) hn2;have hl4:4<=log n:=lT (lMl _ _) hl;have h4kl:4*(k:O)+1<=log n:=lT (lMr _ _) hl
 have h18:18<=18/e1:=by rw[lDi h3];linarith only[h3,h8]
 have hl3:(1:O)<=(log n)^3:=oLp (by linarith only[hl4])
 have hM4:4<=M:=by dsimp only[M];nlinarith only[h18,hl3]
 have hMpow:M^(400*k)=(18/e1)^(400*k)*(log n)^(1200*k):=by dsimp only[M];rw[mul_pow,<- pow_mul];congr 2;ring
 have hLM4:L<=M/4:=by dsimp only[L,M];nlinarith only[hL_le,h18,hl3]
 have ke:15/e2<=(d:O):=lT (lMl _ _) hd15
 have jj:(0:O) < (d:O):=by exact_mod_cast (show 0 < d by omega)
 have h5:0 < e2*(d:O):=by positivity
 have h15:15<=e2*(d:O):=by rw[dLi h2] at ke;linarith only[ke]
 have h4k:4*(k:O)<=e1*e2*(d:O)/(2*(log (15/2))^2):=by rw[lDi (by positivity)];linarith only[hlin1]
 have kd:(k:O)*(50000*15/(e2*(d:O)*e1^2))<=1/4:=by rw[mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only[hlin2,nCn (α:=O) k]
 have hMn2:M^(400*k) < n/2:=by rw[hMpow];have hp:0 < (18/e1)^(400*k)*(log n)^(1200*k):=(by positivity);linarith only[hM_lt,hp,show 3*(18/e1)^(400*k)*(log n)^(1200*k)=3*((18/e1)^(400*k)*(log n)^(1200*k)) by ring]
 have hA1:(1:O)<=(#A:O):=by linarith only[hAcard,h15]
 have hgrow:∀ {F:FS V} {a N:ℕ} {c:O},0<=c->(∀ j,j < N->c*(#(qs H F (a+j) A):O)<=(#(qn H F (qs H F (a+j) A)):O))->
   ∀ j,j<=N->(#(qs H F a A):O)*(1+c)^j<=(#(qs H F (a+j) A):O):=λ {F a N c} hc hstep j=>by
  induction j with
  | zero=>intro _;simp
  | succ j ih=>
    intro hj;have h1:=hstep j (by omega)
    have h2:(#(qs H F (a+(j+1)) A):O)=(#(qs H F (a+j) A):O)+(#(qn H F (qs H F (a+j) A)):O):=by rw[show a+(j+1)=(a+j)+1 by omega];exact_mod_cast qx H F (a+j) A
    calc (#(qs H F a A):O)*(1+c)^(j+1)=(#(qs H F a A):O)*(1+c)^j*(1+c):=by rw[pow_succ];ring
     _<=(#(qs H F (a+j) A):O)*(1+c):=mlR (ih (by omega)) (by linarith only[hc])
     _<=(#(qs H F (a+(j+1)) A):O):=by linarith only[h1,h2]
 have hFsub:S \ (X∪Y∪Z)⊆S \ (Y∪Z):=λ v hv=>rS ⟨(pS hv).1,λ h=>(pS hv).2 (by rcases pU h with hy | hz;exact mUl _ (mUr _ hy);exact mUr _ hz)⟩
 have hZbd_gen:∀ {F:FS V} (r:ℕ),qs H F r A⊆qs H (S \ (Y∪Z)) r A->#(qn H S (qs H F r A)∩Z)<=k*(r+1):=λ r hsub=>by
  have h1:=q08 H S Z hsub (rD λ v hv hz=>(pS (qt H _ r A hv)).2 (mUr _ hz))
  have h2:=hZlc (r+1) (by omega);simp only[Nat.add_sub_cancel] at h2;exact (cL h1).trans h2
 have hpart1:M^(400*k) < (#(qs H (S \ (X∪Y∪Z)) l0 A):O):=by
  have jz:S \ (X∪Y∪Z)=(S \ (X∪Z)) \ Y:=by ext v;simp only[mS,mU];tauto
  have h6:∀ r,r<=l0->qs H (S \ (X∪Y∪Z)) r A=qs H (S \ (X∪Z)) r A:=λ r hr=>by rw[jz];exact qC H (S \ (X∪Z)) Y A r (hYdisj.mono_left (qu H _ hr A))
  rw[h6 l0 le_rfl];by_contra k6;push Not at k6
  let F:=S \ (X∪Z)
  have kc:A⊆F:=λ v hv=>rS ⟨hAS hv,λ h=>by rcases pU h with hx | hz;exact (pS (hXS hx)).2 hv;exact (pS (hZS hz)).2 hv⟩
  have h0A:qs H F 0 A=A:=inter_eq_left.mpr kc
  have h4:∀ r,A⊆qs H F r A:=λ r=>(le_of_eq h0A.symm).trans (qu H F (Nat.zero_le r) A)
  have jp:∀ r,r<=l0->(#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)<=(#(qn H S (qs H F r A)):O):=λ r hr=>by
   rw[mul_comm];exact hexp _ ((qt H F r A).trans sS) (hAcard.trans (by exact_mod_cast cL (h4 r)))
    (by have h1:(#(qs H F r A):O)<=(#(qs H F l0 A):O):=(by exact_mod_cast cL (qu H F hr A));exact_mod_cast (show ((2*#(qs H F r A):ℕ):O)<=(#S:O) by push_cast;dsimp only[n] at k6 hMn2;linarith only[h1,k6,hMn2]))
  have j2:∀ r,r<=l0->#(qn H S (qs H F r A))<=#(qn H F (qs H F r A))+#X+k*(r+1):=λ r hr=>by
   have k3:qn H S (qs H F r A)⊆qn H F (qs H F r A)∪X∪(qn H S (qs H F r A)∩Z):=λ v hv=>by
    obtain ⟨hvS,jq,u,hu,huv⟩:=(qo H S _ v).mp hv
    by_cases kf:v∈F;exact mUl _ (mUl _ ((qo H F _ v).mpr ⟨kf,jq,u,hu,huv⟩))
    have k2:v∈X∪Z:=by by_contra h;exact kf (rS ⟨hvS,h⟩)
    rcases pU k2 with hx | hz;exact mUl _ (mUr _ hx);exact mUr _ (rI ⟨hv,hz⟩)
   have h1:=cL k3;have h2:=cUl (qn H F (qs H F r A)∪X) (qn H S (qs H F r A)∩Z);have h3:=cUl (qn H F (qs H F r A)) X
   have hZ:=hZbd_gen (F:=F) r (by rw[<- h6 r hr];exact qw H hFsub r A);omega
  have jk:∀ r,r < l0->(#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)/4<=(#(qn H F (qs H F r A)):O):=λ r=>by
   induction r using Nat.strong_induction_on with
   | _ r ih=>
    intro hr;have h9:(#A:O)<=(#(qs H F r A):O):=by exact_mod_cast cL (h4 r)
    have h8':e2*(d:O)/2<=(#(qs H F r A):O):=hAcard.trans h9
    have hX_le:(#X:O)<=(#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)/4:=by linarith only[hXcard,qP h3.le h5 hAcard h9]
    have hZ_le:(k:O)*((r+1:ℕ):O)<=(#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)/4:=by
     rcases Nat.eq_zero_or_pos r with rfl | jr
     . simp only[zero_add,Nat.cast_one,mul_one];have hm:=qP h3.le h5 (le_refl (e2*(d:O)/2)) h8'
       have ja:qK e1 (e2*(d:O)) (e2*(d:O)/2)=e1/(log (15/2))^2:=by rw[qL (by linarith only[h5])];congr 2;field_simp
       rw[ja] at hm;linarith only[hm,h4k,show e2*(d:O)/2*(e1/(log (15/2))^2)=e1*e2*(d:O)/(2*(log (15/2))^2) by ring]
     . have hqKnn:0<=qK e1 (e2*(d:O)) (#(qs H F r A):O):=by rw[qL (by linarith only[h8',h5])];positivity
       have hgr:=hgrow (F:=F) (a:=0) (N:=r) (c:=qK e1 (e2*(d:O)) (#(qs H F r A):O)/4) (by positivity) (λ j hj=>by
        rw[zero_add];have hs:=ih j hj (by omega);have hjA:(#A:O)<=(#(qs H F j A):O):=(by exact_mod_cast cL (h4 j))
        have hjr:(#(qs H F j A):O)<=(#(qs H F r A):O):=(by exact_mod_cast cL (qu H F (by omega) A))
        have jb:=mlL (qO h3.le h5 (by linarith only[hAcard,hjA,h5]) hjr) (nCn #(qs H F j A));linarith only[hs,jb,show qK e1 (e2*(d:O)) (#(qs H F r A):O)/4*(#(qs H F j A):O)=(#(qs H F j A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)/4 by ring]) r le_rfl
       rw[h0A,zero_add] at hgr
       have jc:(1+qK e1 (e2*(d:O)) (#(qs H F r A):O)/4)^(r:O)<=(#(qs H F r A):O)/(e2*(d:O)/2):=by
        rw[rN];exact ((lDi (by linarith only[hA1])).mpr (by linarith only[hgr])).trans (dLl (nCn _) (by positivity) hAcard)
       have jy:=mlL (q0c h3 h8 h2 jj (by exact_mod_cast jr) h8' jc) (nCn k)
       have h3':=mlR kd (show 0<=(#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O) by positivity)
       push_cast;linarith only[jy,h3',show (k:O)*(50000*15/(e2*(d:O)*e1^2)*((#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)))=((k:O)*(50000*15/(e2*(d:O)*e1^2)))*((#(qs H F r A):O)*qK e1 (e2*(d:O)) (#(qs H F r A):O)) by ring]
    have hnbR:(#(qn H S (qs H F r A)):O)<=(#(qn H F (qs H F r A)):O)+(#X:O)+(k:O)*((r+1:ℕ):O):=by exact_mod_cast j2 r (by omega)
    linarith only[jp r (by omega),hnbR,hX_le,hZ_le]
  have hM_ge:e2*(d:O)/2<=M^(400*k):=hAcard.trans ((show (#A:O)<=(#(qs H F l0 A):O) by exact_mod_cast cL (h4 l0)).trans k6)
  have jt:log (15*M^(400*k)/(e2*(d:O)))<=(sqrt e1/2)*(log (log n))^(3/2:O):=by
   have hd1:(1:O)<=(d:O):=by exact_mod_cast (show 1<=d by omega)
   refine (lLl (by positivity) (dLl (by positivity) h2 (by nlinarith only[hd1,h2]))).trans ?_
   rw[show 15*M^(400*k)/e2=(15/e2*(18/e1)^(400*k))*(log n)^(1200*k) by rw[hMpow];ring,log_mul (by positivity) (by positivity),lP (log n)];push_cast
   have h2':log (15/e2*(18/e1)^(400*k))+1200*(k:O)*log (log n)<=C0*log (log n):=by dsimp only[C0];nlinarith only[lMl (log (15/e2*(18/e1)^(400*k))) 0,lMr (log (15/e2*(18/e1)^(400*k))) 0,hll2]
   have h3':=mlL hll32 (show (0:O)<=sqrt e1/2 by positivity)
   have h4':(sqrt e1/2)*(2*C0/sqrt e1*log (log n))=C0*log (log n):=by have:sqrt e1≠0:=(Real.sqrt_pos.mpr h3).ne';field_simp
   linarith only[h2',h3',h4']
  have ju:4/(log (log n))^3<=qK e1 (e2*(d:O)) (M^(400*k)):=by
   rw[qL (by linarith only[hM_ge,h5])]
   have j8:0 < log (15*M^(400*k)/(e2*(d:O))):=lt_trans (by norm_num) (qM.trans_le (lLl (by norm_num) (by rw[div_le_div_iff₀ (by norm_num) h5];linarith only[hM_ge])))
   have hsq:(log (15*M^(400*k)/(e2*(d:O))))^2<=(e1/4)*(log (log n))^3:=(pLl j8.le jt 2).trans_eq (by rw[mul_pow,div_pow,sq_sqrt h3.le,<- rN ((log (log n))^(3/2:O)) 2,<- rpow_mul (by linarith only[hll2])];norm_num)
   rw[div_le_div_iff₀ (by positivity) (by positivity)];linarith only[hsq]
  have hgr2:=hgrow (F:=F) (a:=0) (N:=l0) (c:=1/(log (log n))^3) (by positivity) (λ j hj=>by
   rw[zero_add];have hcl:=jk j hj;have jd:(#A:O)<=(#(qs H F j A):O):=(by exact_mod_cast cL (h4 j))
   have j6:(#(qs H F j A):O)<=M^(400*k):=(show (#(qs H F j A):O)<=(#(qs H F l0 A):O) by exact_mod_cast cL (qu H F (by omega) A)).trans k6
   have ji:=mlL (ju.trans (qO h3.le h5 (by linarith only[hAcard,jd,h5]) j6)) (nCn #(qs H F j A))
   linarith only[hcl,ji,show (#(qs H F j A):O)*(4/(log (log n))^3)/4=1/(log (log n))^3*(#(qs H F j A):O) by ring]) l0 le_rfl
  rw[h0A,zero_add] at hgr2
  have j4:exp (1/(2*(log (log n))^3))<=1+1/(log (log n))^3:=by
   have ht1:1/(log (log n))^3<=1:=by rw[div_le_one (by positivity)];exact (by norm_num:(1:O)<=2^3).trans (pLl (by norm_num) hll2 3)
   simpa only[show 1/(log (log n))^3/2=1/(2*(log (log n))^3) by ring] using qW (by positivity) ht1
  have hpow:exp ((L - 1)/(2*(log (log n))^3))<=(1+1/(log (log n))^3)^l0:=
   (eLe.mpr (by rw[div_eq_mul_one_div];exact mlR (by linarith only[nL1 L]) (by positivity))).trans ((exp_nat_mul _ l0).symm ▸ pLl (ePp _).le j4 l0)
  have hfin:exp ((L - 1)/(2*(log (log n))^3))<=(#(qs H F l0 A):O):=lT (by simpa only[one_mul] using mlR hA1 (ePp _).le) ((mlL hpow (nCn #A)).trans hgr2)
  have hM_exp:M^(400*k) < exp ((L - 1)/(2*(log (log n))^3)):=by
   rw[<- Real.log_lt_iff_lt_exp (by positivity),hMpow,log_mul (by positivity) (by positivity),lP (log n)];push_cast
   have hlogM:log ((18/e1)^(400*k))+1200*(k:O)*log (log n)<=C1*log (log n):=by dsimp only[C1];nlinarith only[lMl (log ((18/e1)^(400*k))) 0,lMr (log ((18/e1)^(400*k))) 0,hll2]
   have h1:(L - 1)/(2*(log (log n))^3)=((log (log n))^2 - 1/(log (log n))^3)/2:=by dsimp only[L];have:(log (log n))≠0:=(by linarith only[hll2]);field_simp
   have h2':1/(log (log n))^3<=1:=by rw[dLi (by positivity),one_mul];exact oLp (by linarith only[hll2]:1<=log (log n))
   have h4':2<=C1:=by dsimp only[C1];linarith only[lMr (log ((18/e1)^(400*k))) 0,nCn (α:=O) k]
   nlinarith only[hlogM,h1,h2',h4',hll2,hll2b]
  linarith only[hM_exp,hfin,k6]
 refine ⟨hpart1,?_⟩;by_contra j2;push Not at j2
 let F':=S \ (X∪Y∪Z)
 have jt':A⊆F':=λ v hv=>rS ⟨hAS hv,λ h=>by rcases pU h with jo | hz;rcases pU jo with hx | hy;exact (pS (hXS hx)).2 hv;exact (pS (hYS hy)).2 hv;exact (pS (hZS hz)).2 hv⟩
 have h0A':qs H F' 0 A=A:=inter_eq_left.mpr jt'
 have j3:l0<=m:=Nat.floor_mono (by linarith only[hLM4,hM4])
 have h1M:1/M<=e1/(log n)^2:=by rw[div_le_div_iff₀ (by positivity) (by positivity)];have he:18*(log n)^3=e1*M:=(by dsimp only[M];field_simp);have hp:(log n)^2<=(log n)^3:=pLr (by linarith only[hl4]) (by omega);nlinarith only[he,hp,hl3]
 have h4kM:4*(k:O)*M^(300*k+1)<=M^(400*k):=by
  have hM1:4*(k:O)<=M:=by have:log n<=(log n)^3:=lT (pow_one _).symm.le (pLr (by linarith only[hl4]) (by omega));dsimp only[M];nlinarith only[h4kl,h18,this]
  exact (mlR (hM1.trans (lT (pow_one _).symm.le (pLr (by linarith only[hM4]) (show 1<=100*k - 1 by omega)))) (by positivity)).trans_eq (by rw[<- pow_add];congr 1;omega)
 have hgr3:=hgrow (F:=F') (a:=l0) (N:=m - l0) (c:=e1/(4*(log n)^2)) (by positivity) (λ j hj=>by
  set r:=l0+j;set Ar:=qs H F' r A
  have j0':M^(400*k) < (#Ar:O):=lL2 hpart1 (by exact_mod_cast cL (qu H F' (by omega) A))
  have h7:(#A:O)<=(#Ar:O):=by exact_mod_cast cL ((le_of_eq h0A'.symm).trans (qu H F' (Nat.zero_le r) A))
  have j7:2*#Ar<=#S:=(nMl 2 (cL (qu H F' (by omega) A))).trans j2
  have j4:e1/(log n)^2<=qK e1 (e2*(d:O)) (#Ar:O):=q12 (n:=#S) h3 h2 ke (by omega) (hAcard.trans h7) (by exact_mod_cast cL ((qt H F' r A).trans sS))
  have hquart:(k:O)*M^(300*k)<=(#Ar:O)*qK e1 (e2*(d:O)) (#Ar:O)/4:=by
   have h2':=mLm j0'.le (h1M.trans j4) (by positivity) (by positivity)
   have h3':(k:O)*M^(300*k)<=M^(400*k)/(4*M):=by rw[lDi (by positivity)];linarith only[h4kM,show (k:O)*M^(300*k)*(4*M)=4*(k:O)*M^(300*k+1) by rw[pow_succ];ring]
   linarith only[h2',h3',show M^(400*k)*(1/M)=M^(400*k)/M by ring,show M^(400*k)/(4*M)=M^(400*k)/M/4 by ring]
  have hX_bd:(#X:O)<=(#Ar:O)*qK e1 (e2*(d:O)) (#Ar:O)/4:=by linarith only[hXcard,qP h3.le h5 hAcard h7]
  have hY_bd:(#Y:O)<=(#Ar:O)*qK e1 (e2*(d:O)) (#Ar:O)/4:=by have:(1:O)<=(k:O):=(by exact_mod_cast hk);nlinarith only[hYcard,hquart,this,show (0:O)<=M^(300*k) by positivity]
  have hZ_bd:(#(qn H S Ar∩Z):O)<=(#Ar:O)*qK e1 (e2*(d:O)) (#Ar:O)/4:=by
   have hZ1:(#(qn H S Ar∩Z):O)<=(k:O)*((r+1:ℕ):O):=by exact_mod_cast hZbd_gen r (qw H hFsub r A)
   have hrM:((r+1:ℕ):O)<=M^(300*k):=((by exact_mod_cast (show r+1<=m by omega):((r+1:ℕ):O)<=(m:O)).trans (nFl (by positivity))).trans (lT (pow_one M).symm.le (pLr (by linarith only[hM4]) (by omega)))
   linarith only[hZ1,mlL hrM (nCn k),hquart]
  have h8n:#(qn H S Ar)<=#(qn H F' Ar)+#X+#Y+#(qn H S Ar∩Z):=by
   have jc:qn H S Ar⊆qn H F' Ar∪X∪Y∪(qn H S Ar∩Z):=λ v hv=>by
    obtain ⟨hvS,jh,u,hu,huv⟩:=(qo H S _ v).mp hv
    by_cases hvF':v∈F';exact mUl _ (mUl _ (mUl _ ((qo H F' _ v).mpr ⟨hvF',jh,u,hu,huv⟩)))
    have ji:v∈X∪Y∪Z:=by by_contra h;exact hvF' (rS ⟨hvS,h⟩)
    rcases pU ji with jo | hz;rcases pU jo with hx | hy;exact mUl _ (mUl _ (mUr _ hx));exact mUl _ (mUr _ hy);exact mUr _ (rI ⟨hv,hz⟩)
   have h1:=cL jc;have h2:=cUl (qn H F' Ar∪X∪Y) (qn H S Ar∩Z);have h3:=cUl (qn H F' Ar∪X) Y;have h4:=cUl (qn H F' Ar) X;omega
  have hexpAr:(#Ar:O)*qK e1 (e2*(d:O)) (#Ar:O)<=(#(qn H S Ar):O):=by rw[mul_comm];exact hexp Ar ((qt H F' r A).trans sS) (hAcard.trans h7) j7
  have hnbR:(#(qn H S Ar):O)<=(#(qn H F' Ar):O)+(#X:O)+(#Y:O)+(#(qn H S Ar∩Z):O):=by exact_mod_cast h8n
  have h1':=mlL j4 (nCn #Ar);linarith only[hexpAr,hnbR,hX_bd,hY_bd,hZ_bd,h1',show (e1/(4*(log n)^2))*(#Ar:O)=(#Ar:O)*(e1/(log n)^2)/4 by ring]) (m - l0) le_rfl
 rw[show l0+(m - l0)=m by omega] at hgr3
 have h9:exp (e1/(8*(log n)^2))<=1+e1/(4*(log n)^2):=by
  have he1:e1/(4*(log n)^2)<=1:=by rw[dLi (by positivity)];have:(1:O)<=(log n)^2:=oLp (by linarith only[hl4]);linarith only[h8,this]
  simpa only[show e1/(4*(log n)^2)/2=e1/(8*(log n)^2) by ring] using qW (by positivity) he1
 have hml:M - 1 - L<=((m - l0:ℕ):O):=by rw[Nat.cast_sub j3];linarith only[nL1 M,nFl (show (0:O)<=L by positivity)]
 have jb:exp (e1*(M - 1 - L)/(8*(log n)^2))<=(1+e1/(4*(log n)^2))^(m - l0):=
  (eLe.mpr (by rw[show e1*(M - 1 - L)/(8*(log n)^2)=(M - 1 - L)*(e1/(8*(log n)^2)) by ring];exact mlR hml (by positivity))).trans ((exp_nat_mul _ (m - l0)).symm ▸ pLl (ePp _).le h9 (m - l0))
 have je:n/2 < exp (e1*(M - 1 - L)/(8*(log n)^2)):=by
  rw[<- Real.log_lt_iff_lt_exp (by positivity)]
  have h1:log (n/2)<=log n:=lLl (by positivity) (by linarith only[hx2])
  have h2':e1*(M/2)/(8*(log n)^2)<=e1*(M - 1 - L)/(8*(log n)^2):=dLr (mlL (by linarith only[hLM4,hM4]) h3.le) (by positivity)
  have h3':e1*(M/2)/(8*(log n)^2)=9/8*log n:=by dsimp only[M];have:log n≠0:=(by linarith only[hl4]);field_simp;ring
  linarith only[h1,h2',h3',hl4]
 have j9:(1:O)<=(#(qs H F' l0 A):O):=lT (oLp (by linarith only[hM4])) hpart1.le
 have hbm:n/2 < (#(qs H F' m A):O):=lt_of_lt_of_le je (lT (by simpa only[one_mul] using mlR j9 (ePp _).le) ((mlL jb (nCn _)).trans hgr3))
 have hbm_le:2*(#(qs H F' m A):O)<=n:=by dsimp only[n];exact_mod_cast j2
 linarith only[hbm,hbm_le]
lemma q0g {e1 e2:O} (j3:0 < e1) (jz:e1 < 1) (jn:0 < e2) (jy:e2 < 1) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S A B W:FS V) (d:ℕ) (x:O),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->(∀ v∈S,d - 1<=dS H S v)->
   A⊆S->B⊆S->W⊆S \ (A∪B)->1<=x->x<=(#A:O)->x<=(#B:O)->(#W:O)*(log (#S:O))^3<=10*x->
   ∃ (a:V) (b:V) (_:a∈A) (_:b∈B) (p:(q3 H (S \ W)).Walk a b),
    p.IsPath/\(p.length:O)<=40/e1*(log (#S:O))^3/\(∀ w∈p.support,w∈A->w=a)/\(∀ w∈p.support,w∈B->w=b):=by
 obtain ⟨d1,j4,k6⟩:=q0f j3 jz jn jy (k:=1) le_rfl
 obtain ⟨d2,_,hB⟩:=ev_d0 ((eGe (max 100 (15/e2))).and (lGe (max (40/e1) 4)))
 refine ⟨max d1 d2,lT j4 (lMl _ _),
  λ{V} H S A B W d x hd hdn hexp hmindeg hAS hBS hWS hx1 hxA hxB hW=>?_⟩
 have k8:d1<=d:=lT (lMl _ _) hd;have hd100:100<=d:=j4.trans k8
 have ⟨hxd,_⟩:=hB (d:O) (by exact_mod_cast (lMr _ _).trans hd)
 have ⟨_,hln⟩:=hB (#S:O) (by exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 have k4:15/e2<=(d:O):=lT (lMr _ _) hxd;have h5:40/e1<=log (#S:O):=lT (lMl _ _) hln;have jx:4<=log (#S:O):=lT (lMr _ _) hln
 set n:O:=(#S:O);set m:=floor (18/e1*(log n)^3)
 have hl64:(64:O)<=(log n)^3:=calc (64:O)=4^3:=by norm_num
  _<=(log n)^3:=pLl (by norm_num) jx 3
 have h0:∀ A' B':FS V,A'⊆S->B'⊆S->W⊆S \ (A'∪B')->e2*(d:O)/2<=(#A':O)->e2*(d:O)/2<=(#B':O)->
   (#W:O)*(log n)^3<=10*(#A':O)->(#W:O)*(log n)^3<=10*(#B':O)->
   ∃ a'∈A',∃ b'∈B',∃ p:(q3 H (S \ W)).Walk a' b',p.length<=2*m:=by
  intro A' B' ju js jv j6 j5 hWA' hWB'
  have j7:∀ C:FS V,C⊆S->e2*(d:O)/2<=(#C:O)->(#W:O)*(log n)^3<=10*(#C:O)->(#W:O)<=(#C:O)*qK e1 (e2*(d:O)) (#C:O)/4:=λ C hCS hCd hWC=>by
   have hks:=q12 (n:=#S) j3 jn k4 (by omega) hCd (by exact_mod_cast cL hCS)
   have h10:10/(log n)^3<=e1/(4*(log n)^2):=by rw[div_le_div_iff₀ (by positivity) (by positivity)];have:40<=e1*log n:=(by rw[dLi j3] at h5;linarith only[h5]);nlinarith only[this,show (0:O)<=(log n)^2 by positivity]
   have jh:(#W:O)<=(#C:O)*(10/(log n)^3):=by rw[mul_div_assoc',lDi (by positivity)];linarith only[hWC]
   have hm:=mlL hks (nCn #C)
   linarith only[jh,mlL h10 (nCn #C),hm,show (#C:O)*(e1/(4*(log n)^2))=(#C:O)*(e1/(log n)^2)/4 by ring]
  have jr:=(k6 H S A' W ∅ ∅ d k8 hdn hexp ju (λ v hv=>rS ⟨(pS (jv hv)).1,λ h=>(pS (jv hv)).2 (mUl _ h)⟩) (empty_subset _) (empty_subset _) j6 (j7 A' ju j6 hWA') (disjoint_empty_right _) (by simp;positivity) (λ _ _=>by simp)).2
  have jq:=(k6 H S B' W ∅ ∅ d k8 hdn hexp js (λ v hv=>rS ⟨(pS (jv hv)).1,λ h=>(pS (jv hv)).2 (mUr _ h)⟩) (empty_subset _) (empty_subset _) j5 (j7 B' js j5 hWB') (disjoint_empty_right _) (by simp;positivity) (λ _ _=>by simp)).2
  simp only[union_empty] at jr jq
  obtain ⟨w,hw⟩:=q14 ((qt H (S \ W) m A').trans sS) ((qt H (S \ W) m B').trans sS) jr jq
  obtain ⟨a',ha',p1,_,hl1,_⟩:=qB (pI hw).1;obtain ⟨b',hb',p2,_,hl2,_⟩:=qB (pI hw).2
  exact ⟨a',(pI ha').1,b',(pI hb').1,p1.append p2.reverse,by rw[wLa,wLr];omega⟩
 have jt:A⊆S \ W:=λ v hv=>rS ⟨hAS hv,λ hw=>(pS (hWS hw)).2 (mUl _ hv)⟩
 have jp:B⊆S \ W:=λ v hv=>rS ⟨hBS hv,λ hw=>(pS (hWS hw)).2 (mUr _ hv)⟩
 have hex:∃ a∈A,∃ b∈B,∃ p:(q3 H (S \ W)).Walk a b,p.length<=2*m+2:=by
  by_cases h4:e2*(d:O)/2<=x
  . obtain ⟨a,ha,b,hb,p,hlen⟩:=h0 A B hAS hBS hWS (h4.trans hxA) (h4.trans hxB) (by linarith only[hW,hxA]) (by linarith only[hW,hxB])
    exact ⟨a,ha,b,hb,p,by omega⟩
  . push Not at h4;let A':=qs H (S \ W) 1 A;let B':=qs H (S \ W) 1 B
    have hW_le_d4:(#W:O)<=(d:O)/4:=by
     have h1:(#W:O)<=10/(log n)^3*x:=by rw[div_mul_eq_mul_div,lDi (by positivity)];linarith only[hW]
     have h2:10/(log n)^3<=1/4:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hl64]
     nlinarith only[h1,h2,h4,jy,nCn (α:=O) d,hx1]
    have h3:∀ C:FS V,C⊆S \ W->C.Nonempty->e2*(d:O)/2<=(#(qs H (S \ W) 1 C):O):=λ C hCSW ⟨c,hc⟩=>by
     have j2:(S.filter (H.Adj c)) \ W⊆qs H (S \ W) 1 C:=λ v hv=>by
      obtain ⟨hv1,hvW⟩:=pS hv;obtain ⟨hvS,hcv⟩:=pF hv1
      by_cases k5:v∈C∩(S \ W);exact mUl _ k5
      exact mUr _ ((qo H (S \ W) _ v).mpr ⟨rS ⟨hvS,hvW⟩,k5,c,rI ⟨hc,hCSW hc⟩,hcv⟩)
     have hnat:d - 1<=#(qs H (S \ W) 1 C)+#W:=by
      have:=hmindeg c (pS (hCSW hc)).1;have:=cSd (S.filter (H.Adj c)) W;have:=cL (inter_subset_right (s₁:=S.filter (H.Adj c)) (s₂:=W));have:=cL j2;unfold dS at *;omega
     have hR:(d:O) - 1<=(#(qs H (S \ W) 1 C):O)+(#W:O):=by rw[<- Nat.cast_one,<- Nat.cast_sub (by omega:1<=d)];exact_mod_cast hnat
     have hd100R:(100:O)<=(d:O):=by exact_mod_cast hd100
     nlinarith only[hR,hW_le_d4,hd100R,jy]
    have j6:=h3 A jt (card_pos.mp (by exact_mod_cast (show (0:O) < (#A:O) by linarith only[hx1,hxA])))
    have j5:=h3 B jp (card_pos.mp (by exact_mod_cast (show (0:O) < (#B:O) by linarith only[hx1,hxB])))
    have j9:A'⊆S \ W:=qt H _ 1 A;have j8:B'⊆S \ W:=qt H _ 1 B
    obtain ⟨a',ha',b',hb',q,hqlen⟩:=h0 A' B' (j9.trans sS) (j8.trans sS)
     (λ v hv=>rS ⟨(pS (hWS hv)).1,λ h=>by rcases pU h with ha' | hb';exact (pS (j9 ha')).2 hv;exact (pS (j8 hb')).2 hv⟩)
     j6 j5 (by linarith only[hW,h4,j6]) (by linarith only[hW,h4,j5])
    obtain ⟨a,ha,pa,_,hpalen,_⟩:=qB ha';obtain ⟨b,hb,pb,_,hpblen,_⟩:=qB hb'
    exact ⟨a,(pI ha).1,b,(pI hb).1,(pa.append q).append pb.reverse,by rw[wLa,wLa,wLr];omega⟩
 obtain ⟨a,b,ha,hb,p,j1,jm,jb,ja,_⟩:=qE jt jp hex
 have k3:((2*m+2:ℕ):O)<=40/e1*(log n)^3:=by
  have h4e1:4<=4/e1:=by rw[lDi j3];linarith only[j3,jz]
  push_cast;nlinarith only[nFl (show (0:O)<=18/e1*(log n)^3 by positivity),h4e1,hl64,show 2*(18/e1*(log n)^3)+4/e1*(log n)^3=40/e1*(log n)^3 by ring]
 exact ⟨a,b,ha,hb,p,j1,(by exact_mod_cast jm:(p.length:O)<=((2*m+2:ℕ):O)).trans k3,jb,ja⟩
lemma hpig {ι β:Type*} [DecidableEq β] (A:FS ι) (B:FS β) (f:ι->β) (hf:∀ i∈A,f i∈B) (hB:B.Nonempty) : ∃ b∈B,#A<=#B*#(A.filter (λ i=>f i=b)):=by
 obtain ⟨b,hb,hmax⟩:=exists_max_image B (λ b=>#(A.filter (λ i=>f i=b))) hB
 have hsum:∑ b'∈B,#(A.filter (λ i=>f i=b'))=#A:=by
  rw[<- card_biUnion (λ b1 _ b2 _ hne=>rD λ i h1 h2=>hne ((pF h1).2.symm.trans (pF h2).2))]
  congr 1;ext i;simp only[mB,mF];exact ⟨λ⟨_,_,hi,_⟩=>hi,λ hi=>⟨f i,hf i hi,hi,rfl⟩⟩
 exact ⟨b,hb,by rw[<- hsum];exact (sum_le_sum (g:=λ _=>#(A.filter (λ i=>f i=b))) λ b' hb'=>hmax b' hb').trans_eq (by simp)⟩

set_option maxHeartbeats 400000 in
lemma q0k {e1 e2:O} (h9:0 < e1) (_he11:e1 < 1) (h8:0 < e2) (_he21:e2 < 1) :
  ∃ d0:ℕ,100<=d0/\∀ {V ι:Type*} (H:SG V) (S U:FS V) (d:ℕ) (I:FS ι) (Vs:ι->FS V),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->U⊆S->(#U:O)<=exp ((log (log (#S:O)))^2)->
   (∀ i∈I,Vs i⊆S \ U)->(∀ i∈I,∀ j∈I,i≠j->Disjoint (Vs i) (Vs j))->
   (∀ i∈I,e2*(d:O)<=(#(Vs i):O)/\(#(Vs i):O)<=exp ((log (log (#S:O)))^2))->
   (∀ i∈I,(#(qn H (S \ U) (Vs i)):O)<=5*(#(Vs i):O)/(log (#(Vs i):O))^10)->
   (∀ i∈I,∀ v∈Vs i,(#(U.filter (H.Adj v)):O)<=(d:O)/2)->
   ((#(I.biUnion Vs):O) < (#S:O)^(1/8:O)):=by
 obtain ⟨R0,_,hR0⟩:=ev_d0 ((eGe (2:O)).and <| (lGe 2).and <| (ev_q1 (C:=19/(e1*e2)) 2).and <| ev_lp (C:=91/e1) (a:=2) (b:=10) (by omega))
 obtain ⟨d0,h3,hB⟩:=ev_d0 (
  (eGe (max (max (15/e2) ((R0:O)/e2)) 2)).and <| (lGe 2).and <| (ev_ll 4).and <|
  (q03 (C:=3) 2 (β:=1/16) (by norm_num)).and <| (ev_rp (C:=8) (a:=1/16) (b:=1/8) (by norm_num)).and <|
  (ev_q4 (C:=33/e1) 4).and <| (ev_lln (C:=161*(10:O)^10/e1) (a:=4) (b:=10) (by omega)).and <|
  (q00 (C:=8) (α:=1/5) (β:=1/72) (by norm_num)).and <| (ev_lrp (C:=1/e2) (a:=1/5) (b:=1/4) (by norm_num)).and <|
  (q02 (C:=200) 2 (β:=1/4) (by norm_num)).and <| (q00 (C:=1) (α:=1/5) (β:=1/10) (by norm_num)).and <|
  q00 (C:=2) (α:=3/10) (β:=1) one_pos)
 refine ⟨d0,h3,λ{V ι} H S U d I Vs hd hdn hexp _ hUcard hVsub hVdisj hVsize hVnb hVdeg=>?_⟩
 set n:O:=(#S:O);set D:O:=exp ((log (log n))^2)
 obtain ⟨hd0',_⟩:=hB (d:O) (by exact_mod_cast hd)
 obtain ⟨hx,hl,hll4,hD3,h8r,hD4,h510,h15a,h14,hDpow,h15b,h310⟩:=hB n (by dsimp only[n];exact_mod_cast hd.trans hdn)
 have hx2:2<=n:=lT (lMr _ _) hx;have jr:15/e2<=(d:O):=lT (lMl _ _) (lT (lMl _ _) hd0')
 have hd100:100<=d:=h3.trans hd
 have h6:0 < e2*(d:O):=by have:(0:O)<(d:O):=(by exact_mod_cast (show 0 < d by omega));positivity
 have h15:15<=e2*(d:O):=by rw[dLi h8] at jr;linarith only[jr]
 have hD1:1<=D:=one_le_exp (by positivity)
 have h8n:0 < n:=by linarith only[hx2]
 have hln_pos:1 < log n:=by linarith only[hl]
 by_contra hge;push Not at hge
 let I1:=I.filter (λ i=>(log n)^(1/10:O)<=(#(Vs i):O));let I2:=I \ I1
 have h2:I1⊆I:=filter_subset _ _;have h0:I2⊆I:=sS
 have h4:#(I.biUnion Vs)=#(I1.biUnion Vs)+#(I2.biUnion Vs):=by
  have hu:I.biUnion Vs=I1.biUnion Vs∪I2.biUnion Vs:=by
   ext v;simp only[mB,mU,I2,mS];exact ⟨λ⟨i,hi,hv⟩=>by by_cases h:i∈I1;exact Or.inl ⟨i,h,hv⟩;exact Or.inr ⟨i,⟨hi,h⟩,hv⟩,λ h=>by rcases h with ⟨i,hi,hv⟩ | ⟨i,⟨hi,_⟩,hv⟩;exact ⟨i,h2 hi,hv⟩;exact ⟨i,hi,hv⟩⟩
  rw[hu];exact card_union_of_disjoint (rD λ v hv1 hv2=>by obtain ⟨i,je,hvi⟩:=mB.mp hv1;obtain ⟨j,jd,hvj⟩:=mB.mp hv2;exact pD (hVdisj i (h2 je) j (h0 jd) (λ h=>by subst h;exact (pS jd).2 je)) hvi hvj)
 have hR:(#(I.biUnion Vs):O)=(#(I1.biUnion Vs):O)+(#(I2.biUnion Vs):O):=by exact_mod_cast h4
 by_cases j0:n^(1/8:O)/2<=(#(I1.biUnion Vs):O)
 . have hD3eq:D^3=exp (3*(log (log n))^2):=by dsimp only[D];rw[<- exp_nat_mul];norm_num
   have h8D3:8*D^3<=n^(1/8:O):=(mlL (hD3eq ▸ hD3) (by norm_num)).trans h8r
   have hD3_n18:2*D^3+2*D<=n^(1/8:O)/2:=by have:D<=D^3:=lT (pow_one D).symm.le (pLr hD1 (by omega));linarith only[this,h8D3]
   have h4D3_n:4*D^3<=n:=by have:n^(1/8:O)<=n:=(rLe (by linarith only[hx2]) (by norm_num)).trans (r1 n).le;linarith only[h8D3,this,show (0:O)<=D^3 by positivity]
   have j3:2*D^3<=exp (4*(log (log n))^2):=by
    rw[hD3eq];have h2e:(2:O)<=exp ((log (log n))^2):=(by linarith only[e1g]:(2:O)<=exp 1).trans (eLe.mpr (by nlinarith only[hll4]))
    have hmul:=mlR h2e (ePp (3*(log (log n))^2)).le;rwa[<- exp_add,show (log (log n))^2+3*(log (log n))^2=4*(log (log n))^2 by ring] at hmul
   have h1D_lt:1/D < e1/(32*(log (log n))^4):=by
    rw[div_lt_div_iff₀ (ePp _) (by positivity),one_mul]
    have h4':33/e1*(log (log n))^4<=D:=(mlL (pLl (by linarith only[hll4]) ((Real.log_le_sub_one_of_pos (by linarith only[hl])).trans (by linarith only[hl])) 4) (by positivity)).trans hD4
    have h33:33*(log (log n))^4<=e1*D:=by have:=mlL h4' h9.le;have:e1*(33/e1*(log (log n))^4)=33*(log (log n))^4:=(by field_simp);linarith only[this,‹_<=e1*D›]
    linarith only[h33,show (0:O) < (log (log n))^4 by positivity]
   have h510_lt:5*(10:O)^10/(log (log n))^10 < e1/(32*(log (log n))^4):=by
    rw[div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1:161*(10:O)^10*(log (log n))^4<=e1*(log (log n))^10:=by have:=mlL h510 h9.le;have:e1*(161*(10:O)^10/e1*(log (log n))^4)=161*(10:O)^10*(log (log n))^4:=(by field_simp);linarith only[this,‹_<=e1*(log (log n))^10›]
    nlinarith only[h1,show (0:O) < (log (log n))^4 by positivity]
   have hI1_sum:(#(I1.biUnion Vs):O)<=(#I1:O)*D:=(by exact_mod_cast cBu:(#(I1.biUnion Vs):O)<=∑ i∈I1,(#(Vs i):O)).trans ((sum_le_sum λ i hi=>(hVsize i (h2 hi)).2).trans_eq (by simp))
   let t0:ℕ:=ceil (D^2)
   have h7:t0<=#I1:=by
    have h1:(t0:O)*D<=2*D^3+2*D:=by nlinarith only[ceil_lt_add_one (show (0:O)<=D^2 by positivity),hD1]
    exact_mod_cast le_of_mul_le_mul_right (by linarith only[h1,hD3_n18,j0,hI1_sum]:(t0:O)*D<=(#I1:O)*D) (by positivity)
   obtain ⟨I0,h0',h4'⟩:=exists_subset_card_eq h7;let W:=I0.biUnion Vs
   have h3':#W=∑ i∈I0,#(Vs i):=card_biUnion (λ i hi j hj hij=>hVdisj i (h2 (h0' hi)) j (h2 (h0' hj)) hij)
   have hW_ge_D2:D^2<=(#W:O):=lT (nLc _) (by change (t0:O)<=(#W:O);rw[<- h4',h3'];push_cast;rw[show (#I0:O)=∑ _i∈I0,(1:O) by simp];exact sum_le_sum λ i hi=>by linarith only[(hVsize i (h2 (h0' hi))).1,h15])
   have h8':(#W:O)<=2*D^3:=by
    have h1:(#W:O)<=(#I0:O)*D:=by rw[h3'];push_cast;exact (sum_le_sum λ i hi=>(hVsize i (h2 (h0' hi))).2).trans_eq (by simp)
    rw[h4'] at h1;nlinarith only[h1,ceil_lt_add_one (show (0:O)<=D^2 by positivity),hD1]
   have j2:e2*(d:O)/2<=(#W:O):=by
    obtain ⟨i0,jf⟩:=card_pos.mp (show 0 < #I0 by rw[h4'];exact_mod_cast lL2 (by positivity:(0:O) < D^2) (nLc (D^2)))
    have h1:(#(Vs i0):O)<=(#W:O):=by exact_mod_cast cL (Finset.subset_biUnion_of_mem Vs jf)
    linarith only[(hVsize i0 (h2 (h0' jf))).1,h1,h6]
   have j5:qn H S W⊆U∪I0.biUnion (λ i=>qn H (S \ U) (Vs i)):=λ v hv=>by
    obtain ⟨hvS,hvW,u,huW,huv⟩:=(qo H S W v).mp hv;by_cases js:v∈U;exact mUl _ js
    obtain ⟨i,jf,hui⟩:=mB.mp huW;exact mUr _ (mB.mpr ⟨i,jf,(qo H (S \ U) (Vs i) v).mpr ⟨rS ⟨hvS,js⟩,λ hvi=>hvW (mB.mpr ⟨i,jf,hvi⟩),u,hui,huv⟩⟩)
   have hnb_ub:(#(qn H S W):O)<=D+(5*(10:O)^10/(log (log n))^10)*(#W:O):=by
    have h1R:(#(qn H S W):O)<=(#U:O)+∑ i∈I0,(#(qn H (S \ U) (Vs i)):O):=by exact_mod_cast (cL j5).trans ((cUl _ _).trans (Nat.add_le_add_left cBu _))
    have hsum:∑ i∈I0,(#(qn H (S \ U) (Vs i)):O)<=(5*(10:O)^10/(log (log n))^10)*(#W:O):=by
     rw[h3',Nat.cast_sum,Finset.mul_sum];refine sum_le_sum λ i jf=>?_
     have j7:log (log n)/10<=log (#(Vs i):O):=by have h:=lLl (rpow_pos_of_pos (by linarith only[hln_pos]) _) (pF (h0' jf)).2;rw[Real.log_rpow (by linarith only[hln_pos])] at h;linarith only[h]
     have jd:(log (log n))^10/(10:O)^10<=(log (#(Vs i):O))^10:=by rw[<- div_pow];exact pLl (by positivity) j7 10
     have ji:=one_div_le_one_div_of_le (by positivity) jd;rw[one_div_div] at ji
     have hm:=mlL ji (show (0:O)<=5*(#(Vs i):O) by positivity)
     exact (hVnb i (h2 (h0' jf))).trans (by linarith only[hm,show 5*(#(Vs i):O)*(1/(log (#(Vs i):O))^10)=5*(#(Vs i):O)/(log (#(Vs i):O))^10 by ring,show 5*(#(Vs i):O)*((10:O)^10/(log (log n))^10)=5*(10:O)^10/(log (log n))^10*(#(Vs i):O) by ring])
    linarith only[h1R,hUcard,hsum]
   have j1:(0:O) < (#W:O):=by linarith only[j2,h6]
   have je:e1/(16*(log (log n))^4)<=qK e1 (e2*(d:O)) (#W:O):=by
    rw[qL (by linarith only[j2,h6])]
    have j8:15*(#W:O)/(e2*(d:O))<=exp (4*(log (log n))^2):=(by rw[dLi h6];nlinarith only[h15,nCn (α:=O) #W]:15*(#W:O)/(e2*(d:O))<=(#W:O)).trans (h8'.trans j3)
    have h9':0 < log (15*(#W:O)/(e2*(d:O))):=lt_trans (by norm_num) (qM.trans_le (lLl (by norm_num) (by rw[div_le_div_iff₀ (by norm_num) h6];linarith only[j2])))
    have j6:log (15*(#W:O)/(e2*(d:O)))<=4*(log (log n))^2:=by have:=lLl (by positivity) j8;rwa[log_exp] at this
    exact dLl h9.le (by positivity) (by have:=pLl h9'.le j6 2;linarith only[this,show (4*(log (log n))^2)^2=16*(log (log n))^4 by ring])
   have hDW:D<=(1/D)*(#W:O):=by rw[one_div_mul_eq_div,lDi (by positivity)];nlinarith only[hW_ge_D2]
   have hexpW:=hexp W (biUnion_subset.mpr λ i hi=>(hVsub i (h2 (h0' hi))).trans sS) j2 (by exact_mod_cast (show ((2*#W:ℕ):O)<=(#S:O) by push_cast;dsimp only[n] at h4D3_n;linarith only[h8',h4D3_n]))
   have hstr:=mul_lt_mul_of_pos_right (show 1/D+5*(10:O)^10/(log (log n))^10 < e1/(16*(log (log n))^4) by linarith only[h1D_lt,h510_lt,show e1/(32*(log (log n))^4)+e1/(32*(log (log n))^4)=e1/(16*(log (log n))^4) by ring]) j1
   have hks:=mlL je j1.le;linarith only[hnb_ub,hDW,hexpW,hstr,hks]
 . have hcase2:n^(1/8:O)/2<=(#(I2.biUnion Vs):O):=by linarith only[hge,hR,j0]
   have jj:∀ i∈I2,(#(Vs i):O) < (log n)^(1/10:O):=λ i hi=>by by_contra h;push Not at h;exact (pS hi).2 (rF ⟨h0 hi,h⟩)
   let R:ℕ:=floor ((log n)^(1/10:O));have jc:∀ i∈I2,#(Vs i)<=R:=λ i hi=>nLf (jj i hi).le
   have hI2_sum:(#(I2.biUnion Vs):O)<=(#I2:O)*(log n)^(1/10:O):=(by exact_mod_cast cBu:(#(I2.biUnion Vs):O)<=∑ i∈I2,(#(Vs i):O)).trans ((sum_le_sum λ i hi=>(jj i hi).le).trans_eq (by simp))
   obtain ⟨r,jm,hrpig⟩:=hpig I2 (range (R+1)) (λ i=>#(Vs i)) (λ i hi=>mem_range.mpr (Nat.lt_succ_of_le (jc i hi))) ⟨0,mem_range.mpr (Nat.zero_lt_succ R)⟩
   let I3:=I2.filter (λ i=>#(Vs i)=r)
   have hpig1:2*(log n)^(1/10:O)*((log n)^(1/10:O)+1)*n^(1/9:O)<=n^(1/8:O)/2:=by
    have h1:(1:O)<=(log n)^(1/10:O):=Real.one_le_rpow (by linarith only[hl]) (by norm_num)
    have h2':2*(log n)^(1/10:O)*((log n)^(1/10:O)+1)<=4*(log n)^(1/5:O):=by have:(log n)^(1/10:O)*(log n)^(1/10:O)=(log n)^(1/5:O):=(by rw[<- rpow_add (by linarith only[hl])];norm_num);nlinarith only[this,h1]
    have h3':=mlR (h2'.trans (by linarith only[h15a,rNn (by linarith only[hl]:0<=log n) (1/5:O)]:4*(log n)^(1/5:O)<=n^(1/72:O)/2)) (rNn h8n.le (1/9:O))
    have h4':n^(1/72:O)*n^(1/9:O)=n^(1/8:O):=by rw[<- rpow_add h8n];norm_num
    linarith only[h3',h4',show n^(1/72:O)/2*n^(1/9:O)=n^(1/72:O)*n^(1/9:O)/2 by ring]
   have jw:n^(1/9:O)<=(#I3:O):=by
    have kj:(#I2:O)<=((log n)^(1/10:O)+1)*(#I3:O):=(by rw[card_range] at hrpig;exact_mod_cast hrpig:(#I2:O)<=((R:O)+1)*(#I3:O)).trans (mlR (by linarith only[nFl (show (0:O)<=(log n)^(1/10:O) by positivity)]) (nCn _))
    have hm:=mlR kj (rNn (by linarith only[hln_pos]) (1/10:O))
    by_contra k7;push Not at k7;have:=mul_lt_mul_of_pos_left k7 (show 0 < (log n)^(1/10:O)*((log n)^(1/10:O)+1) by positivity)
    linarith only[hcase2,hI2_sum,hm,hpig1,this,show ((log n)^(1/10:O)+1)*(#I3:O)*(log n)^(1/10:O)=(log n)^(1/10:O)*((log n)^(1/10:O)+1)*(#I3:O) by ring]
   obtain ⟨k8,jp⟩:=card_pos.mp (show 0 < #I3 by exact_mod_cast lL2 (rpow_pos_of_pos h8n _) jw)
   have j6:e2*(d:O)<=(r:O):=by have:=(hVsize k8 (h0 (pF jp).1)).1;rwa[(pF jp).2] at this
   have h4':(r:O)<=(log n)^(1/10:O):=(by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp jm):(r:O)<=(R:O)).trans (nFl (by positivity))
   have j5:1<=r:=by exact_mod_cast (show (1:O)<=(r:O) by linarith only[j6,h15])
   have hr2_le:(r:O)^2<=(log n)^(1/5:O):=by have h:=pLl (nCn r) h4' 2;rw[<- rN ((log n)^(1/10:O)),<- rpow_mul (by linarith only[hln_pos])] at h;norm_num at h;exact h
   let s:ℕ:=floor ((log n)^(1/4:O));let f:ι->FS V:=λ i=>qn H S (Vs i)∩U;let h5:=U.powerset.filter (λ Z=>#Z<=s)
   have h6':∀ i∈I3,(#(f i):O)<=(r:O)^2/e2:=λ i hi=>by
    have h1:(#(f i):O)<=∑ v∈Vs i,(#(U.filter (H.Adj v)):O):=by exact_mod_cast (cL λ u hu=>by obtain ⟨huN,huU⟩:=pI hu;obtain ⟨_,_,v,hv,hvu⟩:=(qo H S (Vs i) u).mp huN;exact mB.mpr ⟨v,hv,rF ⟨huU,hvu⟩⟩).trans cBu
    have h2:∑ v∈Vs i,(#(U.filter (H.Adj v)):O)<=(r:O)*((d:O)/2):=(sum_le_sum λ v hv=>hVdeg i (h0 (pF hi).1) v hv).trans_eq (by rw[sum_const,nsmul_eq_mul,(pF hi).2])
    have jf:(d:O)<=(r:O)/e2:=(lDi h8).mpr (by linarith only[j6])
    have:=mlL jf (nCn r);linarith only[h1,h2,this,show (r:O)*((r:O)/e2)=(r:O)^2/e2 by ring,show (0:O)<=(r:O)*(d:O) by positivity]
   have j9:∀ i∈I3,f i∈h5:=λ i hi=>rF ⟨mem_powerset.mpr inter_subset_right,nLf ((h6' i hi).trans ((dLr hr2_le h8.le).trans (by linarith only[h14,show 1/e2*(log n)^(1/5:O)=(log n)^(1/5:O)/e2 by ring])))⟩
   have kh:(D+1)^((log n)^(1/4:O))<=n^(1/100:O):=by
    have hDp:0 < D+1:=by positivity
    rw[rpow_def_of_pos hDp,rpow_def_of_pos h8n];apply eLe.mpr
    have hlogD:log (D+1)<=2*(log (log n))^2:=by
     have h2D:D+1<=D*D:=by have:(2:O)<=D:=(by linarith only[add_one_le_exp ((log (log n))^2),show (1:O)<=(log (log n))^2 by nlinarith only[hll4]]);nlinarith only[this]
     have h:=lLl hDp h2D;rw[log_mul (ePp _).ne' (ePp _).ne',log_exp] at h;linarith only[h]
    have hmul:=mlR hlogD (rNn (by linarith only[hl]:0<=log n) (1/4:O))
    have h2':=mlR hDpow (rNn (by linarith only[hl]:0<=log n) (1/4:O))
    have h3':(log n)^(1/4:O)*(log n)^(1/4:O)=(log n)^(1/2:O):=by rw[<- rpow_add (by linarith only[hl])];norm_num
    have h4':(log n)^(1/2:O)<=log n:=(rLe (by linarith only[hl]) (by norm_num)).trans (r1 _).le
    linarith only[hmul,h2',h3',h4']
   have hFams:(#h5:O)<=n^(1/100:O):=(by exact_mod_cast q05 U s:(#h5:O)<=((#U:O)+1)^s).trans ((pLl (by positivity) (show (#U:O)+1<=D+1 by linarith only[hUcard]) s).trans (by rw[<- rN];exact (rLe (by linarith only[hD1]) (nFl (by positivity))).trans kh))
   obtain ⟨Z,_,hZpig⟩:=hpig I3 h5 f j9 ⟨f k8,j9 k8 jp⟩
   let IZ:=I3.filter (λ i=>f i=Z)
   have hpig2:(log n)^(1/5:O)*n^(1/100:O)<=n^(1/9:O):=by rw[one_mul] at h15b;exact (mlR h15b (rNn h8n.le (1/100:O))).trans (by rw[<- rpow_add h8n];exact rLe (by linarith only[hx2]) (by norm_num))
   have j3':r^2<=#IZ:=by
    have kj:(#I3:O)<=(#h5:O)*(#IZ:O):=by exact_mod_cast hZpig
    exact_mod_cast (show ((r^2:ℕ):O)<=(#IZ:O) by
     by_contra k7;push Not at k7;push_cast at k7
     have h1:(#h5:O)*(#IZ:O) < n^(1/100:O)*(r:O)^2:=by nlinarith only[hFams,k7,nCn (α:=O) #IZ,nCn (α:=O) #h5,rpow_pos_of_pos h8n (1/100:O)]
     have h2:=mlR hr2_le (rNn h8n.le (1/100:O));linarith only[kj,jw,hpig2,h1,h2,show (log n)^(1/5:O)*n^(1/100:O)=n^(1/100:O)*(log n)^(1/5:O) by ring])
   obtain ⟨I4,h9',h7'⟩:=exists_subset_card_eq j3';have j0':I4⊆I3:=h9'.trans (filter_subset _ _);have j1':I4⊆I2:=λ i hi=>(pF (j0' hi)).1
   let Y:=I4.biUnion Vs
   have h0Y:#Y=r^3:=by rw[card_biUnion (λ i hi j hj hij=>hVdisj i (h0 (j1' hi)) j (h0 (j1' hj)) hij),sum_congr rfl (λ i hi=>(pF (j0' hi)).2),sum_const,smul_eq_mul,h7'];ring
   have hr3_ge:(r:O)<=(r:O)^3:=lT (pow_one _).symm.le (pLr (by exact_mod_cast j5) (by omega))
   have jb:e2*(d:O)/2<=(#Y:O):=by rw[h0Y];push_cast;linarith only[hr3_ge,j6,h6]
   have ji:2*#Y<=#S:=by
    have hr3:(r:O)^3<=(log n)^(3/10:O):=by have h:=pLl (nCn r) h4' 3;rw[<- rN ((log n)^(1/10:O)),<- rpow_mul (by linarith only[hln_pos])] at h;norm_num at h;exact h
    rw[r1] at h310;exact_mod_cast (show ((2*#Y:ℕ):O)<=(#S:O) by rw[h0Y];push_cast;dsimp only[n] at h310;linarith only[hr3,h310])
   have hZ_card:(#Z:O)<=(r:O)^2/e2:=by obtain ⟨i0,kp⟩:=card_pos.mp (show 0 < #I4 by rw[h7'];exact Nat.pow_pos (by omega));rw[<- (pF (h9' kp)).2];exact h6' i0 (j0' kp)
   have j7:qn H S Y⊆Z∪I4.biUnion (λ i=>qn H (S \ U) (Vs i)):=λ v hv=>by
    obtain ⟨km,hvY,u,huY,kn⟩:=(qo H S Y v).mp hv;obtain ⟨i,kc,ko⟩:=mB.mp huY;have jz:v ∉ Vs i:=λ h=>hvY (mB.mpr ⟨i,kc,h⟩)
    by_cases kl:v∈U;exact mUl _ ((pF (h9' kc)).2 ▸ rI ⟨(qo H S (Vs i) v).mpr ⟨km,jz,u,ko,kn⟩,kl⟩)
    exact mUr _ (mB.mpr ⟨i,kc,(qo H (S \ U) (Vs i) v).mpr ⟨rS ⟨km,kl⟩,jz,u,ko,kn⟩⟩)
   have hnbY:(#(qn H S Y):O)<=(r:O)^2/e2+(r:O)^2*(5*(r:O)/(log (r:O))^10):=by
    have kj:(#(qn H S Y):O)<=(#Z:O)+∑ i∈I4,(#(qn H (S \ U) (Vs i)):O):=by exact_mod_cast (cL j7).trans ((cUl _ _).trans (Nat.add_le_add_left cBu _))
    have k0:∑ i∈I4,(#(qn H (S \ U) (Vs i)):O)<=(r:O)^2*(5*(r:O)/(log (r:O))^10):=(sum_le_sum (g:=λ _=>5*(r:O)/(log (r:O))^10) λ i hi=>by have:=hVnb i (h0 (j1' hi));rwa[(pF (j0' hi)).2] at this).trans_eq (by rw[sum_const,nsmul_eq_mul,h7'];push_cast;rfl)
    linarith only[kj,hZ_card,k0]
   have kb:e1/(9*(log (r:O))^2)<=qK e1 (e2*(d:O)) (#Y:O):=by
    rw[qL (by linarith only[jb,h6]),h0Y];push_cast
    have j8:0 < log (15*(r:O)^3/(e2*(d:O))):=lt_trans (by norm_num) (qM.trans_le (lLl (by norm_num) (by rw[div_le_div_iff₀ (by norm_num) h6];linarith only[j6,hr3_ge])))
    have je:log (15*(r:O)^3/(e2*(d:O)))<=3*log (r:O):=by have h1:=lLl (by positivity) (show 15*(r:O)^3/(e2*(d:O))<=(r:O)^3 by rw[dLi h6];nlinarith only[h15,show (0:O)<=(r:O)^3 by positivity]);rwa[lP,Nat.cast_ofNat] at h1
    exact dLl h9.le (by positivity) (by have:=pLl j8.le je 2;linarith only[this,show (3*log (r:O))^2=9*(log (r:O))^2 by ring])
   obtain ⟨hr2a,hrl,h1r,h2r⟩:=hR0 (r:O) ((by have:=mlL (lT (lMr _ _) (lT (lMl _ _) hd0')) h8.le;rwa[mul_div_cancel₀ _ h8.ne'] at this:(R0:O)<=e2*(d:O)).trans j6)
   have k6:1/(e2*(r:O)) < e1/(18*(log (r:O))^2):=by have:=mlL h1r (show (0:O)<=e1*e2 by positivity);have heq:e1*e2*(19/(e1*e2)*(log (r:O))^2)=19*(log (r:O))^2:=(by field_simp);rw[div_lt_div_iff₀ (by positivity) (by positivity)];nlinarith only[this,heq,show (0:O) < (log (r:O))^2 by positivity]
   have hr2:5/(log (r:O))^10 < e1/(18*(log (r:O))^2):=by have:=mlL h2r h9.le;have heq:e1*(91/e1*(log (r:O))^2)=91*(log (r:O))^2:=(by field_simp);rw[div_lt_div_iff₀ (by positivity) (by positivity)];nlinarith only[this,heq,show (0:O) < (log (r:O))^2 by positivity]
   have hexpY:=hexp Y (biUnion_subset.mpr λ i hi=>(hVsub i (h0 (j1' hi))).trans sS) jb ji
   have h1:(r:O)^2/e2+(r:O)^2*(5*(r:O)/(log (r:O))^10)=(1/(e2*(r:O))+5/(log (r:O))^10)*(r:O)^3:=by have:(r:O)≠0:=(by positivity);field_simp
   have hstr:=mul_lt_mul_of_pos_right (show 1/(e2*(r:O))+5/(log (r:O))^10 < e1/(9*(log (r:O))^2) by linarith only[k6,hr2,show e1/(18*(log (r:O))^2)+e1/(18*(log (r:O))^2)=e1/(9*(log (r:O))^2) by ring]) (show (0:O) < (r:O)^3 by positivity)
   have hks:=mlR kb (show (0:O)<=(#Y:O) by positivity);rw[h0Y] at hks hexpY;push_cast at hks hexpY;linarith only[hnbY,hexpY,h1,hstr,hks]
lemma q0l (i:ℕ) {l:O} (hℓ:1<=l) : l^((1/2:O)^i) - (l - 1)^((1/2:O)^i)<=l^(-1+(1/2:O)^i):=by
 induction i with
 | zero=>simp
 | succ i ih=>
   set p:O:=(1/2:O)^(i+1);have h3:0 < p:=by positivity
   have h9:p+p=(1/2:O)^i:=by dsimp only[p];rw[pow_succ];ring
   set a:=l^p;set b:=(l - 1)^p;have h4:0 < a:=rpow_pos_of_pos (by linarith) p;have hb:0<=b:=rNn (by linarith) p;have hba:b<=a:=rLl (by linarith) (by linarith) h3.le
   have ha2:a*a=l^((1/2:O)^i):=by dsimp only[a];rw[<- rpow_add (by linarith),h9]
   have hb2:b*b=(l - 1)^((1/2:O)^i):=by
    rcases eq_or_lt_of_le (show (0:O)<=l - 1 by linarith) with h0 | h7
    . dsimp only[b];rw[<- h0,Real.zero_rpow h3.ne',Real.zero_rpow (by positivity),mul_zero]
    . dsimp only[b];rw[<- rpow_add h7,h9]
   have h8:a - b<=l^(-1+(1/2:O)^i)/a:=(le_div_iff₀' h4).mpr (by nlinarith)
   rwa[show l^(-1+(1/2:O)^i)/a=l^(-1+p) by dsimp only[a];rw[<- Real.rpow_sub (by linarith)];congr 1;linarith] at h8
lemma q0n {e1 e2:O} {k:ℕ} (kp:0 < e1) (ko:e1 < 1) (k9:0 < e2) (kn:e2 < 1/5) :
  ∃ d0:ℕ,100<=d0/\∀ {V ι:Type*} (H:SG V) (S U:FS V) (d:ℕ) (I:FS ι) (As Bs Cs:ι->FS V),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->(∀ v∈S,d<=dS H S v)->
   U⊆S->(#U:O)<=exp ((log (log (#S:O)))^2)->(#S:O)^(1/8:O)<=(#I:O)->
   let l0:=floor ((log (log (#S:O)))^20)
   (∀ i∈I,d0<=#(As i))->
   (∀ i∈I,As i⊆S \ U/\Bs i⊆S \ U/\Cs i⊆S \ U/\Disjoint (Bs i∪Cs i) (As i))->
   (∀ i∈I,(#(Bs i):O)<=(#(As i):O)/(log (#(As i):O))^10)->
   (∀ i∈I,q06 H (S \ (U∪Bs i)) (As i) (Cs i) 4)->
   (∀ i∈I,∀ v∈qs H (S \ (U∪Bs i∪Cs i)) l0 (As i),(#(U.filter (H.Adj v)):O)<=(d:O)/2)->
   (∀ i∈I,∀ j∈I,i≠j->Disjoint (qs H (S \ (U∪Bs i∪Cs i)) l0 (As i)) (qs H (S \ (U∪Bs j∪Cs j)) l0 (As j)))->
   ∃ i∈I,(log (#S:O))^k<=(#(qs H (S \ (U∪Bs i∪Cs i)) l0 (As i)):O):=by
 obtain ⟨d1,jt,hnb⟩:=q0k kp ko k9 (by linarith only[kn])
 obtain ⟨d2,_,hB⟩:=ev_d0 (
  (eGe (max (exp 10) (4/(1/2 - 11/10*e2)+1))).and <| (lGe 2).and <| (ev_ll 2).and <|
  (ev_q1 (C:=8) 26).and <| (ev_q4 (C:=1) k).and <| ev_llp (C:=2*((k:O)+1)) (a:=1) (b:=5/4) (by norm_num))
 have jg:exp 10<=(d2:O):=lT (lMl _ _) (hB _ le_rfl).1
 have jv:∀ x:O,(d2:O)<=x->4*((log x)^16+1)<=x/(log x)^10/\(10:O)<=(log x)^10:=λ x hx=>by
  obtain ⟨_,hl,_,h26,_⟩:=hB x hx
  have h10:10<=(log x)^10:=(by norm_num:(10:O)<=2^10).trans (pLl (by norm_num) hl 10)
  refine ⟨?_,h10⟩;rw[lDi (by positivity)]
  have hm:=mlR (show 4*((log x)^16+1)<=8*(log x)^16 by linarith only[oLp (by linarith only[hl]:1<=log x) (n:=16)]) (by positivity:(0:O)<=(log x)^10)
  linarith only[hm,h26,show 8*(log x)^16*(log x)^10=8*(log x)^26 by ring]
 refine ⟨max d1 d2,lT jt (lMl _ _),λ{V ι} H S U d I As Bs Cs hd hdn hexp hmindeg hUS hUcard hIcard hA_d0 hABC hB_bd hC_lc hU_deg hBalls_disj=>?_⟩
 set l0:=floor ((log (log (#S:O)))^20)
 have hd1:d1<=d:=lT (lMl _ _) hd;have hd2:d2<=d:=lT (lMr _ _) hd
 obtain ⟨_,hl,hll,_,js,hll54⟩:=hB (#S:O) (by exact_mod_cast hd2.trans hdn)
 obtain ⟨hxd,_⟩:=hB (d:O) (by exact_mod_cast hd2)
 rw[r1] at hll54;rw[one_mul] at js
 have h20:(2:O)<=(log (log (#S:O)))^20:=(by norm_num:(2:O)<=2^20).trans (pLl (by norm_num) hll 20)
 have jf:1<=l0:=nLf (by push_cast;linarith only[h20])
 have j0:(log (#S:O))^k < exp ((l0:O)^(1/16:O)):=by
  refine lt_of_lt_of_le (b:=exp (((log (log (#S:O)))^20 - 1)^(1/16:O))) ?_ (eLe.mpr (rLl (by linarith only[h20]) (by linarith only[nL1 ((log (log (#S:O)))^20)]) (by norm_num)))
  rw[<- Real.log_lt_iff_lt_exp (by positivity),lP]
  have h2:((log (log (#S:O)))^(5/4:O))/2<=((log (log (#S:O)))^20/2)^(1/16:O):=by
   rw[Real.div_rpow (by positivity) (by norm_num),<- rN,<- rpow_mul (by linarith only[hll]),show ((20:ℕ):O)*(1/16:O)=5/4 by norm_num]
   exact dLl (by positivity) (by positivity) ((rLe (by norm_num) (by norm_num)).trans (r1 2).le)
  have h3:=rLl (by positivity) (show (log (log (#S:O)))^20/2<=(log (log (#S:O)))^20 - 1 by linarith only[h20]) (by norm_num:(0:O)<=1/16)
  linarith only[hll54,h2,h3,hll]
 have hdeg_e2:e2*(d:O)<=(d:O) - (d:O)/2 - e2*(d:O)/10 - 4:=by
  have hpos:0 < 1/2 - 11/10*e2:=by linarith only[kn]
  have h1:=mlL (lT (lMr _ _) hxd) hpos.le;rw[mul_add,mul_div_cancel₀ _ hpos.ne',mul_one] at h1;linarith only[h1,hpos]
 by_contra je;push Not at je
 let F:ι->FS V:=λ i=>S \ (U∪Bs i∪Cs i)
 have hF_eq:∀ i,(S \ (U∪Bs i)) \ Cs i=F i:=λ i=>by ext v;simp only[F,mS,mU];tauto
 have hAsF:∀ i∈I,As i⊆F i:=λ i hi v hv=>by
  obtain ⟨hA,_,_,h6⟩:=hABC i hi
  exact rS ⟨(pS (hA hv)).1,λ h=>by rcases pU h with h1 | hc;rcases pU h1 with hu | hb;exact (pS (hA hv)).2 hu;exact pD h6 (mUl _ hb) hv;exact pD h6 (mUr _ hc) hv⟩
 have h0F:∀ i∈I,qs H (F i) 0 (As i)=As i:=λ i hi=>inter_eq_left.mpr (hAsF i hi)
 have hsub0:∀ i∈I,∀ r,As i⊆qs H (F i) r (As i):=λ i hi r=>(le_of_eq (h0F i hi).symm).trans (qu H (F i) (Nat.zero_le r) _)
 let P:ι->ℕ->Prop:=λ i l=>1<=l/\(#(qs H (F i) l (As i)):O)<=exp ((l:O)^(1/16:O))
 have j4:∀ i∈I,∃ l,P i l:=λ i hi=>⟨l0,jf,(je i hi).le.trans j0.le⟩
 let l:ι->ℕ:=λ i=>if hi:i∈I then find (j4 i hi) else 1
 let Vs:ι->FS V:=λ i=>qs H (F i) (l i - 1) (As i)
 have j5:∀ i∈I,1<=l i/\l i<=l0/\(#(qs H (F i) (l i) (As i)):O)<=exp ((l i:O)^(1/16:O)):=λ i hi=>by
  have kv:=find_spec (j4 i hi);have kh:=find_min' (j4 i hi) ⟨jf,(je i hi).le.trans j0.le⟩;dsimp only[l];rw[dif_pos hi];exact ⟨kv.1,kh,kv.2⟩
 have j8:∀ i∈I,2<=l i:=λ i hi=>by
  obtain ⟨h1,_,kw⟩:=j5 i hi;by_contra ke;push Not at ke;have km:l i=1:=by omega
  rw[km,Nat.cast_one,Real.one_rpow] at kw
  have hA_le:(#(As i):O)<=exp 1:=(show (#(As i):O)<=(#(qs H (F i) 1 (As i)):O) by exact_mod_cast cL (hsub0 i hi 1)).trans kw
  have h7:(d2:O)<=(#(As i):O):=by exact_mod_cast (lMr d1 d2).trans (hA_d0 i hi)
  have:exp 1 < exp 10:=exp_lt_exp.mpr (by norm_num);linarith only[hA_le,h7,jg,this]
 have ji:∀ i∈I,exp (((l i - 1:ℕ):O)^(1/16:O)) < (#(Vs i):O):=λ i hi=>by
  have h2:=j8 i hi;have hli:l i=find (j4 i hi):=dif_pos hi
  have jy:=Nat.find_min (j4 i hi) (show l i - 1 < find (j4 i hi) by omega);dsimp only[P] at jy;push Not at jy;exact jy (by omega)
 have h8:∀ i∈I,As i⊆Vs i:=λ i hi=>hsub0 i hi (l i - 1)
 have h3:∀ i∈I,Vs i⊆qs H (F i) l0 (As i):=λ i hi=>qu H _ (by have:=(j5 i hi).2.1;omega) _
 have jo:∀ i∈I,Vs i⊆S \ U:=λ i _=>(qt H _ _ _).trans (λ v hv=>rS ⟨(pS hv).1,λ hu=>(pS hv).2 (mUl _ (mUl _ hu))⟩)
 have jp:∀ i∈I,∀ j∈I,i≠j->Disjoint (Vs i) (Vs j):=λ i hi j hj hij=>(hBalls_disj i hi j hj hij).mono (h3 i hi) (h3 j hj)
 have jz:∀ i∈I,e2*(d:O)<=(#(Vs i):O)/\(#(Vs i):O)<=exp ((log (log (#S:O)))^2):=λ i hi=>⟨by
  by_cases jq:e2*(d:O)<=(#(As i):O)
  . exact jq.trans (by exact_mod_cast cL (h8 i hi))
  . push Not at jq;have h2:=j8 i hi;have ju:qs H (F i) 1 (As i)⊆Vs i:=qu H _ (by omega) _
    obtain ⟨a,ha⟩:=card_pos.mp (show 0 < #(As i) by have:=hA_d0 i hi;omega)
    have ky:a∈S:=(pS ((hABC i hi).1 ha)).1;have hC4:#(qn H (S \ (U∪Bs i)) (As i)∩Cs i)<=4:=by
     have k8:=hC_lc i hi 1 le_rfl;simp only[Nat.sub_self,mul_one,hF_eq,h0F i hi] at k8;exact k8
    have jx:S.filter (H.Adj a)⊆Vs i∪U.filter (H.Adj a)∪Bs i∪(qn H (S \ (U∪Bs i)) (As i)∩Cs i):=λ v hv=>by
     obtain ⟨k3,kx⟩:=pF hv
     by_cases k2:v∈U;exact mUl _ (mUl _ (mUr _ (rF ⟨k2,kx⟩)))
     by_cases k1:v∈Bs i;exact mUl _ (mUr _ k1)
     by_cases kd:v∈Cs i
     . exact mUr _ (rI ⟨(qo H (S \ (U∪Bs i)) (As i) v).mpr ⟨rS ⟨k3,λ h=>by rcases pU h with h' | h';exact k2 h';exact k1 h'⟩,λ ha'=>pD (hABC i hi).2.2.2 (mUr _ kd) ha',a,ha,kx⟩,kd⟩)
     . have hvF:v∈F i:=rS ⟨k3,λ h=>by rcases pU h with h1 | hc;rcases pU h1 with hu | hb;exact k2 hu;exact k1 hb;exact kd hc⟩
       exact mUl _ (mUl _ (mUl _ (ju (by by_cases k4:v∈As i∩F i;exact mUl _ k4;exact mUr _ ((qo H (F i) _ v).mpr ⟨hvF,k4,a,rI ⟨ha,hAsF i hi ha⟩,kx⟩)))))
    have hdegR:(d:O)<=(#(Vs i):O)+(#(U.filter (H.Adj a)):O)+(#(Bs i):O)+(#(qn H (S \ (U∪Bs i)) (As i)∩Cs i):O):=by
     exact_mod_cast (hmindeg a ky).trans ((cL jx).trans ((cUl _ _).trans (Nat.add_le_add_right ((cUl _ _).trans (Nat.add_le_add_right (cUl _ _) _)) _)))
    have hB_le:(#(Bs i):O)<=e2*(d:O)/10:=(hB_bd i hi).trans ((dLl (nCn _) (by norm_num) (jv (#(As i):O) (by exact_mod_cast (lMr d1 d2).trans (hA_d0 i hi))).2).trans (by linarith only[jq]))
    have hUa:=hU_deg i hi a (h3 i hi (h8 i hi ha));have hCR:(#(qn H (S \ (U∪Bs i)) (As i)∩Cs i):O)<=4:=by exact_mod_cast hC4
    linarith only[hdegR,hUa,hB_le,hCR,hdeg_e2],
  (show (#(Vs i):O)<=(#(qs H (F i) l0 (As i)):O) by exact_mod_cast cL (h3 i hi)).trans ((je i hi).le.trans js)⟩
 have kq:∀ i∈I,(#(qn H (S \ U) (Vs i)):O)<=5*(#(Vs i):O)/(log (#(Vs i):O))^10:=λ i hi=>by
  have h2:=j8 i hi;have j1:=j5 i hi;have jw:=ji i hi
  set v:O:=(#(Vs i):O)
  have j6:(#(As i):O)<=v:=by dsimp only[v];exact_mod_cast cL (h8 i hi)
  have h7:(d2:O)<=(#(As i):O):=by exact_mod_cast (lMr d1 d2).trans (hA_d0 i hi)
  have j3:exp 10<=v:=jg.trans (h7.trans j6);have jb:0 < v:=lL2 (ePp 10) j3
  have hlogV:10<=log v:=by have:=lLl (ePp 10) j3;rwa[log_exp] at this
  have hpart1:(#(qn H (F i) (Vs i)):O)<=2*v/(log v)^10:=by
   have k5:(#(qs H (F i) (l i) (As i)):O)=v+(#(qn H (F i) (Vs i)):O):=by have h:=qx H (F i) (l i - 1) (As i);rw[show l i - 1+1=l i by omega] at h;dsimp only[v];exact_mod_cast h
   have j9:(1:O)<=(l i:O):=by exact_mod_cast (show 1<=l i by omega)
   have j2:((l i - 1:ℕ):O)=(l i:O) - 1:=by rw[Nat.cast_sub (by omega:1<=l i),Nat.cast_one]
   have hpe:=q0l 4 j9;rw[show (1/2:O)^(4:ℕ)=1/16 by norm_num] at hpe
   have jm:(l i:O)^(1/16:O) - ((l i - 1:ℕ):O)^(1/16:O)<=1/((l i:O)^(1/16:O))^10:=by
    rw[j2];exact hpe.trans ((rLe j9 (show (-1+1/16:O)<=-10/16 by norm_num)).trans_eq (by rw[<- rN,<- rpow_mul (by linarith only[j9]),one_div,<- Real.rpow_neg (by linarith only[j9])];congr 1;norm_num))
   have jl:0<=(l i:O)^(1/16:O) - ((l i - 1:ℕ):O)^(1/16:O):=sub_nonneg.mpr (rLl (nCn _) (by rw[j2];linarith) (by norm_num))
   have jh:(l i:O)^(1/16:O) - ((l i - 1:ℕ):O)^(1/16:O)<=1:=jm.trans ((div_le_one (by positivity)).mpr (oLp (Real.one_le_rpow j9 (by norm_num))))
   have hexp_diff:exp ((l i:O)^(1/16:O))/exp (((l i - 1:ℕ):O)^(1/16:O)) - 1<=2/((l i:O)^(1/16:O))^10:=by
    rw[<- Real.exp_sub];exact (qY jl jh).trans (by have:=mlL jm (by norm_num:(0:O)<=2);rwa[mul_one_div] at this)
   have jk:log v<=(l i:O)^(1/16:O):=by have:=lLl jb (show v<=exp ((l i:O)^(1/16:O)) by linarith only[nCn (α:=O) #(qn H (F i) (Vs i)),k5,j1.2.2]);rwa[log_exp] at this
   have k6:(#(qs H (F i) (l i) (As i)):O)/v - 1<=2/(log v)^10:=by
    have h1:=div_le_div₀ (ePp _).le j1.2.2 (ePp _) jw.le
    have h2:=dLl (by norm_num:(0:O)<=2) (by positivity) (pLl (by linarith only[hlogV]) jk 10)
    linarith only[h1,hexp_diff,h2]
   have kg:=mlR k6 jb.le
   rw[show ((#(qs H (F i) (l i) (As i)):O)/v - 1)*v=(#(qn H (F i) (Vs i)):O) by rw[sub_mul,div_mul_cancel₀ _ jb.ne',one_mul,k5];ring] at kg
   linarith only[kg,show 2/(log v)^10*v=2*v/(log v)^10 by ring]
  have hpart2:(#(qn H (S \ (U∪Bs i)) (Vs i)∩Cs i):O)<=v/(log v)^10:=by
   have k8:=hC_lc i hi (l i) (by omega);rw[hF_eq] at k8
   have hl_ub:(l i:O)<=(log v)^16+1:=by
    have h1:((l i - 1:ℕ):O)^(1/16:O)<=log v:=by have:=lLl (ePp _) jw.le;rwa[log_exp] at this
    have h2:=pLl (rNn (nCn _) _) h1 16;rw[<- rN,<- rpow_mul (nCn _)] at h2;norm_num at h2;rw[Nat.cast_sub (by omega:1<=l i),Nat.cast_one] at h2;linarith only[h2]
   exact (show (#(qn H (S \ (U∪Bs i)) (Vs i)∩Cs i):O)<=4*(l i:O) by exact_mod_cast k8).trans ((by linarith only[hl_ub]:4*(l i:O)<=4*((log v)^16+1)).trans (jv v (h7.trans j6)).1)
  have hpart3:(#(Bs i):O)<=v/(log v)^10:=(hB_bd i hi).trans (qZ (jg.trans h7) j6)
  have jx:qn H (S \ U) (Vs i)⊆qn H (F i) (Vs i)∪Bs i∪(qn H (S \ (U∪Bs i)) (Vs i)∩Cs i):=λ u hu=>by
   obtain ⟨kf,h9,w,hw,ku⟩:=(qo H (S \ U) (Vs i) u).mp hu;obtain ⟨k3,k2⟩:=pS kf
   by_cases k1:u∈Bs i;exact mUl _ (mUr _ k1)
   by_cases kd:u∈Cs i
   . exact mUr _ (rI ⟨(qo H (S \ (U∪Bs i)) (Vs i) u).mpr ⟨rS ⟨k3,λ h=>by rcases pU h with h' | h';exact k2 h';exact k1 h'⟩,h9,w,hw,ku⟩,kd⟩)
   . exact mUl _ (mUl _ ((qo H (F i) (Vs i) u).mpr ⟨rS ⟨k3,λ h=>by rcases pU h with h1 | hc;rcases pU h1 with hu' | hb';exact k2 hu';exact k1 hb';exact kd hc⟩,h9,w,hw,ku⟩))
  have hcardR:(#(qn H (S \ U) (Vs i)):O)<=(#(qn H (F i) (Vs i)):O)+(#(Bs i):O)+(#(qn H (S \ (U∪Bs i)) (Vs i)∩Cs i):O):=by
   exact_mod_cast (cL jx).trans ((cUl _ _).trans (Nat.add_le_add_right (cUl _ _) _))
  have hnn:0<=v/(log v)^10:=div_nonneg jb.le (by positivity)
  linarith only[hcardR,hpart1,hpart2,hpart3,hnn,show 5*v/(log v)^10=2*v/(log v)^10+v/(log v)^10+v/(log v)^10+v/(log v)^10 by ring]
 have ke:=hnb H S U d I Vs hd1 hdn hexp hUS hUcard jo jp jz kq (λ i hi v hv=>hU_deg i hi v (h3 i hi hv))
 have hIR:(#I:O)<=(#(I.biUnion Vs):O):=by
  exact_mod_cast (show #I<=#(I.biUnion Vs) by rw[card_biUnion (λ i hi j hj hij=>jp i hi j hj hij),show #I=∑ _i∈I,1 by simp];exact sum_le_sum λ i hi=>(show 1<=#(As i) by have:=hA_d0 i hi;omega).trans (cL (h8 i hi)))
 linarith only[hIcard,hIR,ke]
lemma q0o {V:Type*} {G:SG V} {T:FS V} {u v:V}
 (h:G.Adj u v) (hu:u∈T) (hv:v∈T):(q3 G T).Adj u v:=⟨h,hu,hv⟩
lemma q0p {V:Type*} {G:SG V} {u v u' v':V} {p:G.Walk u v} (hp:p.IsPath) (hu:u=u') (hv:v=v'):(p.copy hu hv).IsPath:=by rw[wIp,support_copy];exact hp.support_nodup
lemma q0q {V:Type*} {G:SG V} {u v w:V} {p:G.Walk u v} : w∈p.reverse.support↔w∈p.support:=by rw[support_reverse,mem_reverse]
def q0r {V:Type*} {G:SG V} {S T:FS V} {u v:V}
  (p:(q3 G S).Walk u v) (h:∀ w∈p.support,w∈T):(q3 G T).Walk u v :=
 match p with
 | .nil => .nil
 | .cons hadj p' =>
  .cons (q0o hadj.1 (h _ (by simp)) (h _ (by simp)))
   (q0r p' (λ w hw=>h w (by simp [hw])))
lemma q0s {V:Type*} {G:SG V} {S T:FS V} {u v:V} (p:(q3 G S).Walk u v) (h:∀ w∈p.support,w∈T) : (q0r p h).support=p.support:=by
 induction p with
 | nil=>rfl
 | cons hadj p' ih=>simp only[q0r,support_cons];rw[ih]
lemma q0t {V:Type*} {G:SG V} {S T:FS V} {u v:V} (p:(q3 G S).Walk u v) (h:∀ w∈p.support,w∈T) : (q0r p h).length=p.length:=by
 induction p with
 | nil=>rfl
 | cons hadj p' ih=>simp only[q0r,length_cons];rw[ih]
lemma q0v {V:Type*} {G:SG V} {S T:FS V} {u v:V} (p:(q3 G S).Walk u v) (h:∀ w∈p.support,w∈T) (hp:p.IsPath) : (q0r p h).IsPath:=by rw[wIp,q0s];exact hp.support_nodup
lemma q0w {V:Type*} {G:SG V} {S:FS V} {u v:V} (p:(q3 G S).Walk u v) (hu:u∈S) : ∀ w∈p.support,w∈S:=by
 induction p with
 | nil=>intro w hw;simp at hw;subst hw;exact hu
 | cons hadj p' ih =>
  intro w hw;simp only[support_cons,List.mem_cons] at hw
  rcases hw with rfl | hw'
  . exact hadj.2.1
  . exact ih hadj.2.2 w hw'
lemma q0x {V:Type*} {G:SG V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) (hp:p.IsPath) (hq:q.IsPath) (h2:∀ z∈p.support,z∈q.support->z=v) : (p.append q).IsPath:=by
 rw[wIp,support_append,nodup_append];have h0:q.support=v :: q.support.tail:=(cons_tail_support q).symm;have h1:=hq.support_nodup;rw[h0,nodup_cons] at h1;refine ⟨hp.support_nodup,h1.2,λ a ha b hb hab=>?_⟩
 subst hab;have hav:a=v:=h2 a ha (by rw[h0];exact List.mem_cons_of_mem v hb);exact h1.1 (hav ▸ hb)
lemma q0y {V:Type*} {G:SG V} {u v:V} (p:G.Walk u v):p.support.toFinset.card<=p.length+1:=by
 calc
  p.support.toFinset.card<=p.support.length:=toFinset_card_le _
  _=p.length+1:=wLs p
def q0z {V:Type*} (H:SG V) (S:FS V)
  (v:V) (D m:ℕ) (F:FS V):Prop :=
 F⊆S/\v∈F/\#F=D/\F⊆qs H F m {v}
lemma q0A {V:Type*} {H:SG V} {S S':FS V}
  {v:V} {D m:ℕ} {F:FS V} (h:q0z H S v D m F) (hSS':S⊆S') :
  q0z H S' v D m F :=
 ⟨h.1.trans hSS',h.2.1,h.2.2.1,h.2.2.2⟩
lemma q0B {V:Type*} {H:SG V} {S:FS V}
  {v:V} {D m m':ℕ} {F:FS V} (h:q0z H S v D m F) (hmm':m<=m') :
  q0z H S v D m' F :=
 ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (qu H F hmm' {v})⟩
lemma q0C {V:Type*} {H:SG V} {S:FS V} {v:V} {D m:ℕ} {F:FS V} (h:q0z H S v D m F) {u:V} (hu:u∈F) : ∃ p:(q3 H F).Walk v u,p.IsPath/\p.length<=m:=by obtain ⟨a,ha,p,hp,h0,_⟩:=qB (h.2.2.2 hu);have hav:a=v:=pSg (pI ha).1;subst hav;exact ⟨p,hp,h0⟩
lemma q0D {V:Type*} (H:SG V) (S:FS V) (r:ℕ) {v:V} (hv:v∈S) : q0z H S v #(qs H S r {v}) r (qs H S r {v}):=by
 refine ⟨qt H S r {v},?_,rfl,?_⟩
 . have h0:v∈qs H S 0 {v}:=rI ⟨mSs v,hv⟩;exact qu H S (Nat.zero_le r) {v} h0
 . intro u hu;obtain ⟨a,ha,p,_,h3,h1⟩:=qB hu;have hav:a=v:=pSg (pI ha).1;subst hav;let hq:=q0r p h1;have h2:=qA (mSs a) (h1 a (wSm p)) hq;dsimp only[hq] at h2;rw[q0t] at h2;exact qu H _ h3 _ h2
lemma q0E {V:Type*} {H:SG V} {S:FS V} {v:V} {D m:ℕ} {F:FS V} (h:q0z H S v D m F) {D':ℕ} (hD'1:1<=D') (hD'le:D'<=D) : ∃ F'⊆F,q0z H S v D' m F':=by
 suffices hstep:∀ k:ℕ,∀ F0:FS V,q0z H S v (D'+k) m F0->∃ F'⊆F0,q0z H S v D' m F' by
  rw[show D=D'+(D - D') by omega] at h;exact hstep (D - D') F h
 intro k;induction k with
 | zero=>exact λ F0 jd=>⟨F0,sR,Nat.add_zero D' ▸ jd⟩
 | succ k ih=>
  intro F0 ⟨jg,h5,j2,h7⟩
  have h9:∀ u∈F0,∃ r,u∈qs H F0 r {v}:=λ u hu=>⟨m,h7 hu⟩
  let h3:V->ℕ:=λ u=>if hu:u∈F0 then find (h9 u hu) else 0
  have h2:∀ u∈F0,u∈qs H F0 (h3 u) {v}:=λ u hu=>by dsimp only[h3];rw[dif_pos hu];exact find_spec (h9 u hu)
  have h1:∀ u∈F0,∀ r,u∈qs H F0 r {v}->h3 u<=r:=λ u hu r hr=>by dsimp only[h3];rw[dif_pos hu];exact find_min' (h9 u hu) hr
  obtain ⟨w,j9,j3⟩:=exists_max_image F0 h3 ⟨v,h5⟩
  have jh:w≠v:=λ heq=>by
   obtain ⟨u,hu⟩:=card_pos.mp (show 0 < #(F0.erase v) by rw[card_erase_of_mem h5];omega)
   obtain ⟨huv,h8⟩:=mem_erase.mp hu
   have hdw0:h3 w=0:=by rw[heq];exact Nat.eq_zero_of_le_zero (h1 v h5 0 (rI ⟨mSs v,h5⟩))
   have hdu:h3 u=0:=by have:=j3 u h8;omega
   have ji:=h2 u h8;rw[hdu] at ji;exact huv (pSg (pI ji).1)
  let F1:=F0.erase w
  have j1:q0z H S v (D'+k) m F1:=⟨(Finset.erase_subset w F0).trans jg,mem_erase.mpr ⟨jh.symm,h5⟩,by rw[card_erase_of_mem j9,j2];omega,λ u hu=>by
   obtain ⟨huw,h8⟩:=mem_erase.mp hu;obtain ⟨a,ha,p,_,jb,j4⟩:=qB (h2 u h8);have hav:a=v:=pSg (pI ha).1;subst hav
   have h4:w ∉ p.support:=λ j8=>by
    have hadd:(p.takeUntil w j8).length+(p.dropUntil w j8).length=p.length:=by rw[<- wLa,take_spec p j8]
    have hpos:0 < (p.dropUntil w j8).length:=Nat.pos_of_ne_zero λ h0=>huw.symm (eq_of_length_eq_zero h0)
    have:=h1 w j9 (p.takeUntil w j8).length (qA (mSs a) h5 (p.takeUntil w j8));have:=j3 u h8;omega
   have j6:=qA (mSs a) (mem_erase.mpr ⟨jh.symm,h5⟩) (q0r p (λ z hz=>mem_erase.mpr ⟨λ h=>h4 (h ▸ hz),qt H F0 (h3 u) {a} (j4 z hz)⟩))
   rw[q0t] at j6;exact qu H F1 (jb.trans (h1 u h8 m (h7 h8))) {a} j6⟩
  obtain ⟨F',jc,j7⟩:=ih F1 j1;exact ⟨F',jc.trans (Finset.erase_subset w F0),j7⟩

lemma q0F {V:Type*} {H:SG V} {S F:FS V} {v w:V} {m1 m2:ℕ} (p:(q3 H S).Walk v w) (hvS:v∈S) (hp:p.length<=m1) (hFS:F⊆S) (hwF:w∈F) (h2:F⊆qs H F m2 {w}) : q0z H S v #(p.support.toFinset∪F) (m1+m2) (p.support.toFinset∪F):=by
 let T:=p.support.toFinset∪F;have h4:v∈T:=mUl _ (rT (wSm p))
 refine ⟨uS (λ z hz=>q0w p hvS z (pTf hz)) hFS,h4,rfl,λ u hu=>?_⟩
 rcases pU hu with hup | huF
 . have h1:u∈p.support:=pTf hup;have hadd:(p.takeUntil u h1).length+(p.dropUntil u h1).length=p.length:=by rw[<- wLa,take_spec p h1]
   have h0:=qA (mSs v) h4 (q0r (p.takeUntil u h1) (λ z hz=>mUl _ (rT (support_takeUntil_subset_support p h1 hz))));rw[q0t] at h0;exact qu H T (by omega) {v} h0
 . obtain ⟨a,ha,q,_,h3,_⟩:=qB (h2 huF);have haw:a=w:=pSg (pI ha).1;subst haw
   have h0:=qA (mSs v) h4 ((q0r p (λ z hz=>mUl _ (rT hz))).append (q0r q (λ z hz=>mUr _ (q0w q hwF z hz))))
   rw[wLa,q0t,q0t] at h0;exact qu H T (by omega) {v} h0

lemma cyc_card_le {V:Type*} {G:SG V} {x:V} (c:G.Walk x x) (hc:c.IsCycle) : c.support.toFinset.card<=c.length:=by
 have hsub:c.support.toFinset⊆c.support.tail.toFinset:=λ w hw=>by
  rw[mT] at hw ⊢;cases c with
  | nil=>exact absurd rfl hc.ne_nil
  | cons _ p=>rw[support_cons,List.mem_cons] at hw;rw[support_cons,List.tail_cons];rcases hw with rfl | hp;exact wEm p;exact hp
 exact (cL hsub).trans ((toFinset_card_le _).trans (by rw[List.length_tail,wLs];simp))

def q0G {V:Type*} (H:SG V) (S:FS V) (x:V) (c:(q3 H S).Walk x x):Prop:=c.IsCycle/\∀ (y:V) (c':(q3 H S).Walk y y),c'.IsCycle->c.length<=c'.length

lemma q0H {V:Type*} {H:SG V} {S T:FS V} {x:V} {c:(q3 H S).Walk x x} (hc:q0G H S x c) (h7:T⊆S) (h2:∀ w∈c.support,w∈T) : q0G H T x (q0r c h2):=by
 have he:∀ {T1 T2:FS V} {u v:V} (p:(q3 H T1).Walk u v) (hp:∀ z∈p.support,z∈T2),(q0r p hp).edges=p.edges:=λ p=>by induction p with | nil=>intro _;rfl | cons _ _ ih=>intro hp;simp only[q0r,Walk.edges_cons];rw[ih]
 have hcyc:∀ {T1 T2:FS V} {y:V} (w:(q3 H T1).Walk y y) (hw:∀ z∈w.support,z∈T2),w.IsCycle->(q0r w hw).IsCycle:=λ w hw hwc=>by
  rw[Walk.isCycle_def];refine ⟨by rw[Walk.isTrail_def,he];exact hwc.edges_nodup,
   λ h0=>by have:w.length=0:=(q0t w hw).symm.trans (congrArg Walk.length h0);have:=hwc.three_le_length;omega,
   by rw[congrArg List.tail (q0s w hw)];exact hwc.support_nodup⟩
 refine ⟨hcyc c h2 hc.1,λ y c' hc'=>?_⟩
 have h3:y∈T:=by cases c' with | nil=>exact absurd rfl hc'.ne_nil | cons hadj _=>exact hadj.2.1
 have h8:=hc.2 y _ (hcyc c' (λ w hw=>h7 (q0w c' h3 w hw)) hc');rw[q0t] at h8 ⊢;exact h8

lemma q0I {V:Type*} {G:SG V} {a z:V} (s1 s2:G.Walk a z) (jc:s1.IsPath) (jd:s2.IsPath) (h1:1<=s1.length) (h2:1<=s2.length) (h3:3<=s1.length+s2.length) (h8:∀ w∈s1.support,w∈s2.support->w=a\/w=z) : (s1.append s2.reverse).IsCycle:=by
 have haz:a≠z:=λ j5=>by subst j5;cases s1 with | nil=>simp at h1 | cons _ p'=>exact (nodup_cons.mp jc.support_nodup).1 (wEm p')
 have h6:(s1.append s2.reverse).support.tail.Nodup:=by
  rw[support_append];cases hs1eq:s1 with
  | nil=>simp[hs1eq] at h1
  | @cons _ u1 _ h1' p1'=>
   rw[support_cons,List.cons_append,List.tail_cons,nodup_append]
   have j2:(a :: p1'.support).Nodup:=by rw[<- support_cons h1' p1',<- hs1eq];exact jc.support_nodup
   have h7:s2.reverse.support=z :: s2.reverse.support.tail:=(cons_tail_support s2.reverse).symm
   have h5:s2.reverse.support.Nodup:=by rw[support_reverse];exact List.nodup_reverse.mpr jd.support_nodup
   rw[h7,nodup_cons] at h5
   refine ⟨(nodup_cons.mp j2).2,h5.2,λ w hw1 w' hw2 j5=>?_⟩;subst j5
   rcases h8 w (by rw[hs1eq,support_cons];exact List.mem_cons_of_mem a hw1) (by rw[<- q0q,h7];exact List.mem_cons_of_mem z hw2) with rfl | rfl
   exact (nodup_cons.mp j2).1 hw1;exact h5.1 hw2
 have j4:s1.append s2.reverse≠Walk.nil:=λ h=>by have h0:=congrArg Walk.length h;rw[wLa,wLr] at h0;simp only[length_nil] at h0;omega
 have h4:∀ (p:G.Walk a z),p.IsPath->s(a,z)∈p.edges->p.length=1:=λ p hp j3=>by
  cases p with
  | nil=>simp at j3
  | @cons _ w _ _ p'=>
   simp only[Walk.edges_cons,List.mem_cons] at j3
   rcases j3 with j5 | jf
   . have hwz:w=z:=by rw[Sym2.eq_iff] at j5;rcases j5 with ⟨_,h⟩ | ⟨_,h⟩;exact h.symm;exact absurd h.symm haz
     subst hwz;cases p' with | nil=>rfl | cons _ p''=>exact absurd (wEm p'') (nodup_cons.mp (nodup_cons.mp hp.support_nodup).2).1
   . exact absurd (Walk.fst_mem_support_of_mem_edges p' jf) (nodup_cons.mp hp.support_nodup).1
 rw[Walk.isCycle_def];refine ⟨?_,j4,h6⟩;rw[Walk.isTrail_def,Walk.edges_append,nodup_append]
 refine ⟨jc.edges_nodup,by rw[Walk.edges_reverse];exact List.nodup_reverse.mpr jd.edges_nodup,λ e j7 e' j6 j5=>?_⟩
 subst j5;rw[Walk.edges_reverse,mem_reverse] at j6;obtain ⟨u,v,rfl⟩:∃ u v,e=s(u,v):=Sym2.exists.mp ⟨e,rfl⟩
 have j1:u≠v:=G.ne_of_adj (Walk.adj_of_mem_edges s1 j7)
 have ja:s(u,v)=s(a,z):=by
  rcases h8 u (Walk.fst_mem_support_of_mem_edges s1 j7) (Walk.fst_mem_support_of_mem_edges s2 j6) with rfl | rfl <;>
  rcases h8 v (Walk.snd_mem_support_of_mem_edges s1 j7) (Walk.snd_mem_support_of_mem_edges s2 j6) with rfl | rfl
  exact absurd rfl j1;rfl;exact Sym2.eq_swap;exact absurd rfl j1
 rw[ja] at j7 j6;have:=h4 s1 jc j7;have:=h4 s2 jd j6;omega

lemma q0J {V:Type*} {G:SG V} {u v:V} (p1 p2:G.Walk u v) (hp1:p1.IsPath) (hp2:p2.IsPath) (hne:p1≠p2) : ∃ (y:V) (c:G.Walk y y),c.IsCycle/\c.length<=p1.length+p2.length:=by
 suffices h:∀ N:ℕ,∀ (a b:V) (q1 q2:G.Walk a b),q1.length+q2.length<=N->q1.IsPath->q2.IsPath->q1≠q2->∃ (y:V) (c:G.Walk y y),c.IsCycle/\c.length<=q1.length+q2.length from
  h (p1.length+p2.length) u v p1 p2 le_rfl hp1 hp2 hne
 intro N;induction N using Nat.strong_induction_on with
 | _ N ih=>
  intro a b q1 q2 hN j6 j9 j5
  cases q1 with
  | nil=>cases q2 with | nil=>exact absurd rfl j5 | cons _ q2'=>exact absurd (wEm q2') (by simpa using (nodup_cons.mp j9.support_nodup).1)
  | @cons _ u1 _ h₁ q1'=>
   cases q2 with
   | nil=>exact absurd (wEm q1') (by simpa using (nodup_cons.mp j6.support_nodup).1)
   | @cons _ u2 _ h₂ q2'=>
    by_cases hu:u1=u2
    . subst hu;obtain ⟨y,c,hc,hclen⟩:=ih (q1'.length+q2'.length) (by simp at hN;omega) u1 b q1' q2' le_rfl j6.of_cons j9.of_cons (λ h=>j5 (by rw[h]))
      exact ⟨y,c,hc,by simp;omega⟩
    . obtain ⟨z,hz2,r1,hr1,hl1,hs1,honly⟩:=q13 q1' q2'.support.toFinset (rT (wEm q2'))
      have j3:z∈q2'.support:=pTf hz2
      let s1:G.Walk a z:=.cons h₁ r1;let s2:G.Walk a z:=.cons h₂ (q2'.takeUntil z j3)
      have h9:s1.IsPath:=Walk.IsPath.cons hr1 (λ h=>(nodup_cons.mp j6.support_nodup).1 (hs1 a h))
      have h8:s2.IsPath:=Walk.IsPath.cons (j9.of_cons.takeUntil j3) (λ h=>(nodup_cons.mp j9.support_nodup).1 (support_takeUntil_subset_support q2' j3 h))
      have h7:∀ w∈s1.support,w∈s2.support->w=a\/w=z:=λ w jf je=>by
       simp only[s1,s2,support_cons,List.mem_cons] at jf je
       rcases jf with rfl | h1;exact Or.inl rfl;rcases je with rfl | h2;exact Or.inl rfl
       exact Or.inr (honly w h1 (rT (support_takeUntil_subset_support q2' j3 h2)))
      have hs3:3<=s1.length+s2.length:=by
       by_contra ja;push Not at ja
       have h1:r1.length=0:=by simp only[s1,s2,length_cons] at ja;omega
       have h2:(q2'.takeUntil z j3).length=0:=by simp only[s1,s2,length_cons] at ja;omega
       exact hu ((eq_of_length_eq_zero h1).trans (eq_of_length_eq_zero h2).symm)
      have hlt2:(q2'.takeUntil z j3).length<=q2'.length:=by have h:=congrArg Walk.length (take_spec q2' j3);rw[wLa] at h;omega
      exact ⟨a,s1.append s2.reverse,q0I s1 s2 h9 h8 (by simp[s1]) (by simp[s2]) hs3 h7,by rw[wLa,wLr];simp only[s1,s2,length_cons];omega⟩

lemma q0K {V:Type*} (H:SG V) (S:FS V) (jp:S.Nonempty) (jo:∀ v∈S,2<=dS H S v) : ∃ (x:V) (c:(q3 H S).Walk x x),q0G H S x c:=by
 have h7:∃ L:ℕ,∃ (x:V) (c:(q3 H S).Walk x x),c.IsCycle/\c.length=L:=by
  let P:ℕ->Prop:=λ k=>∃ (u v:V) (_:u∈S) (p:(q3 H S).Walk u v),p.IsPath/\p.length=k
  have jq:∀ k,P k->k<=#S:=λ k ⟨u,_,hu,p,hp,hl⟩=>by have h1:=List.toFinset_card_of_nodup hp.support_nodup;have h2:=wLs p;have h3:=cL (λ w hw=>q0w p hu w (pTf hw));omega
  let h9:=(range (#S+1)).filter P
  have h5:h9.Nonempty:=by obtain ⟨u,hu⟩:=jp;exact ⟨0,rF ⟨mem_range.mpr (Nat.zero_lt_succ _),u,u,hu,.nil,Walk.IsPath.nil,rfl⟩⟩
  let j3:=h9.max' h5;obtain ⟨u,v,js,p,j0,je⟩:=(pF (max'_mem h9 h5)).2
  have hmax:∀ {u' v':V} (_:u'∈S) (q:(q3 H S).Walk u' v'),q.IsPath->q.length<=j3:=by intro u' v' hu' q hq;exact le_max' h9 q.length (rF ⟨mem_range.mpr (by have:=jq q.length ⟨_,v',hu',q,hq,rfl⟩;omega),_,v',hu',q,hq,rfl⟩)
  cases p with
  | nil=>
   obtain ⟨w,hw⟩:=card_pos.mp (show 0 < #(S.filter (H.Adj u)) by have h:=jo u js;unfold dS at h;omega)
   obtain ⟨hwS,hadj⟩:=pF hw;have hne:w≠u:=(H.ne_of_adj hadj).symm
   have h1:=hmax hwS (.cons (q0o hadj.symm hwS js) .nil) (Walk.IsPath.cons Walk.IsPath.nil (by simp[hne]))
   dsimp only[j3] at h1;rw[<- je] at h1;simp at h1
  | @cons _ a _ ha p'=>
   obtain ⟨w,hw⟩:=card_pos.mp (show 0 < #((S.filter (H.Adj u)).erase a) by have h:=jo u js;unfold dS at h;by_cases hm:a∈S.filter (H.Adj u);rw[card_erase_of_mem hm];omega;rw[Finset.erase_eq_of_notMem hm];omega)
   obtain ⟨hwa,hw'⟩:=mem_erase.mp hw;obtain ⟨hwS,jj⟩:=pF hw';have j8:(q3 H S).Adj u w:=⟨jj,js,hwS⟩
   have h4:w∈(Walk.cons ha p').support:=by
    by_contra jd;have h1:=hmax hwS (.cons j8.symm (.cons ha p')) (Walk.IsPath.cons j0 jd);simp only[length_cons] at h1 je;omega
   let sub:=(Walk.cons ha p').takeUntil w h4
   have hsub2:2<=sub.length:=by
    by_contra hlt;push Not at hlt
    rcases (show sub.length=0\/sub.length=1 by omega) with h0 | h1
    . exact H.ne_of_adj jj (eq_of_length_eq_zero h0)
    . have hsp:=take_spec (Walk.cons ha p') h4;change sub.append _=_ at hsp
      cases hsub:sub with
      | nil=>simp[hsub] at h1
      | cons _ sub'=>cases sub' with
       | nil=>rw[hsub] at hsp;simp only[Walk.cons_append,Walk.nil_append] at hsp
              have h9:=congrArg (λ q=>q.support.tail.head?) hsp
              simp only[support_cons,List.tail_cons,List.head?_eq_getElem?,List.getElem?_eq_getElem (length_pos_of_ne_nil (wSn _)),Option.some.injEq] at h9
              have hs0:∀ {u1 v1:V} (q:(q3 H S).Walk u1 v1),q.support[0]'(length_pos_of_ne_nil (wSn q))=u1:=λ q=>by cases q <;> rfl
              rw[hs0,hs0] at h9;exact hwa h9
       | cons _ _=>simp[hsub] at h1
   have hc:(sub.append (Walk.cons j8 .nil).reverse).IsCycle:=
    q0I sub (.cons j8 .nil) (j0.takeUntil h4) (Walk.IsPath.cons Walk.IsPath.nil (by simp[H.ne_of_adj jj])) (by omega) (by simp) (by simp;omega) (λ z _ hz2=>by simp[support_cons] at hz2;exact hz2)
   exact ⟨_,u,_,hc,rfl⟩
 obtain ⟨x,c,hc,jh⟩:=find_spec h7;exact ⟨x,c,hc,λ y c' hc'=>jh.symm ▸ find_min' h7 ⟨y,c',hc',rfl⟩⟩

lemma q0L {V:Type*} {H:SG V} {S:FS V} {x:V} {c:(q3 H S).Walk x x} (hc:q0G H S x c) {d':ℕ} (hd':3<=d') (k5:∀ v∈S,d'<=dS H S v) : (c.length:O)<=2*log (#S:O)/log ((d' - 1:ℕ):O)+2:=by
 have jr:x∈S:=by cases c with | nil=>exact absurd rfl hc.1.ne_nil | cons hadj _=>exact hadj.2.1
 let g:=c.length;let r:=(g - 1)/2;have hg3:3<=g:=hc.1.three_le_length
 let L:ℕ->FS V:=λ i=>if i=0 then {x} else qs H S i {x} \ qs H S (i - 1) {x}
 have h4:∀ i,L i⊆qs H S i {x}:=λ i=>by dsimp only[L];split_ifs with h0;subst h0;exact sSm (rI ⟨mSs x,jr⟩);exact sS
 have j1:∀ i,L i⊆S:=λ i=>(h4 i).trans (qt H S i {x})
 have h6:∀ i,i < r->∀ u∈qs H S (i+1) {x} \ qs H S i {x},#((qs H S i {x}).filter (H.Adj u))<=1:=λ i hi u hu=>by
  obtain ⟨jy,j7⟩:=pS hu;have js:u∈S:=qt H S (i+1) {x} jy;by_contra kn;push Not at kn
  obtain ⟨y1,hy1,y2,hy2,kb⟩:=one_lt_card.mp kn;obtain ⟨ju,ke⟩:=pF hy1;obtain ⟨jt,kd⟩:=pF hy2
  obtain ⟨a1,kk,p1,kg,k4,jj⟩:=qB ju;obtain ⟨a2,kj,p2,kf,k3,ji⟩:=qB jt
  rcases (pSg (pI kk).1).symm with rfl;rcases (pSg (pI kj).1).symm with rfl
  let q1:(q3 H S).Walk x u:=p1.concat (q0o ke.symm (qt H S i {x} ju) js)
  let q2:(q3 H S).Walk x u:=p2.concat (q0o kd.symm (qt H S i {x} jt) js)
  have h5:q1.IsPath:=by dsimp only[q1];rw[wIp,support_concat,<- concat_eq_append];exact kg.support_nodup.concat (λ hm=>j7 (jj u hm))
  have j8:q2.IsPath:=by dsimp only[q2];rw[wIp,support_concat,<- concat_eq_append];exact kf.support_nodup.concat (λ hm=>j7 (ji u hm))
  have jl:q1≠q2:=λ ki=>by
   have h9:=congrArg (λ w=>w.support.reverse) ki;simp only[q1,q2,support_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at h9
   have j9:=congrArg List.head? h9.2;simp only[List.head?_reverse,List.getLast?_eq_some_getLast (wSn _),wGl,Option.some.injEq] at j9;exact kb j9
  obtain ⟨y,c',hc',k6⟩:=q0J q1 q2 h5 j8 jl;have:=hc.2 y c' hc';simp only[q1,q2,length_concat] at k6;omega
 have j0:∀ i,1<=i->i < r->∀ u∈L i,∀ v∈L i,¬ H.Adj u v:=λ i ka hir u hu v hv ja=>by
  have km:u∈qs H S i {x}:=h4 i hu;have jx:v∈qs H S i {x}:=h4 i hv
  obtain ⟨a1,kk,p1,kg,k4,_⟩:=qB km;obtain ⟨a2,kj,p2,kf,k3,_⟩:=qB jx
  rcases (pSg (pI kk).1).symm with rfl;rcases (pSg (pI kj).1).symm with rfl
  have h7:v ∉ qs H S (i - 1) {x}:=by dsimp only[L] at hv;rw[if_neg (by omega)] at hv;exact (pS hv).2
  have h8:u ∉ qs H S (i - 1) {x}:=by dsimp only[L] at hu;rw[if_neg (by omega)] at hu;exact (pS hu).2
  have j2:v ∉ p1.support:=λ k9=>by
   have hadd:(p1.takeUntil v k9).length+(p1.dropUntil v k9).length=p1.length:=by rw[<- wLa,take_spec p1 k9]
   have hpos:0 < (p1.dropUntil v k9).length:=Nat.pos_of_ne_zero λ h0=>(H.ne_of_adj ja).symm (eq_of_length_eq_zero h0)
   exact h7 (qu H S (by omega) {x} (qA (mSs x) jr (p1.takeUntil v k9)))
  have hlen1:p1.length=i:=by by_contra hne;exact h8 (qu H S (by omega:p1.length<=i - 1) {x} (qA (mSs x) jr p1))
  let q1:(q3 H S).Walk x v:=p1.concat (q0o ja (qt H S i {x} km) (qt H S i {x} jx))
  have h5:q1.IsPath:=by dsimp only[q1];rw[wIp,support_concat,<- concat_eq_append];exact kg.support_nodup.concat j2
  obtain ⟨y,c',hc',k6⟩:=q0J q1 p2 h5 kf (λ ki=>by have:=congrArg Walk.length ki;simp only[q1,length_concat] at this;omega)
  have:=hc.2 y c' hc';simp only[q1,length_concat] at k6;omega
 have jg:∀ i,1<=i->i<=r->(d' - 1)^i<=#(L i):=λ i=>by
  induction i with
  | zero=>intro h _;omega
  | succ i ih=>
   intro _ hir;rcases Nat.eq_zero_or_pos i with rfl | ka
   . have jk:S.filter (H.Adj x)⊆L 1:=λ v hv=>by
      obtain ⟨jw,kl⟩:=pF hv;dsimp only[L];rw[if_neg (by omega)]
      have j4:v ∉ qs H S 0 {x}:=λ h=>H.ne_of_adj kl (pSg (pI h).1).symm
      exact rS ⟨mUr _ ((qo H S _ v).mpr ⟨jw,j4,x,rI ⟨mSs x,jr⟩,kl⟩),j4⟩
     have h1:d'<=#(S.filter (H.Adj x)):=k5 x jr;have h2:=cL jk;simp only[Nat.zero_add,pow_one];omega
   . let E:=(L i ×ˢ L (i+1)).filter (λ p=>H.Adj p.1 p.2)
     have k8:#(L i)*(d' - 1)<=#E:=by
      rw[card_filter,Finset.sum_product,show #(L i)*(d' - 1)=∑ _u∈L i,(d' - 1) by simp]
      refine sum_le_sum λ u hu=>?_
      rw[<- card_filter]
      have je:S.filter (H.Adj u)⊆(qs H S (i - 1) {x}).filter (H.Adj u)∪(L (i+1)).filter (H.Adj u):=λ v hv=>by
       obtain ⟨jw,ja⟩:=pF hv
       by_cases jx:v∈qs H S (i - 1) {x};exact mUl _ (rF ⟨jx,ja⟩)
       by_cases jh:v∈qs H S i {x};exact absurd ja (j0 i ka (by omega) u hu v (by dsimp only[L];rw[if_neg (by omega)];exact rS ⟨jh,jx⟩))
       exact mUr _ (rF ⟨by dsimp only[L];rw[if_neg (by omega),Nat.add_sub_cancel];exact rS ⟨mUr _ ((qo H S _ v).mpr ⟨jw,jh,u,h4 i hu,ja⟩),jh⟩,ja⟩)
      have h1:=(cL je).trans (cUl _ _)
      have h2:=h6 (i - 1) (by omega) u (by rw[Nat.sub_add_cancel ka];dsimp only[L] at hu;rw[if_neg (by omega)] at hu;exact hu)
      have h3:d'<=#(S.filter (H.Adj u)):=k5 u (j1 i hu);change d' - 1<=#((L (i+1)).filter (H.Adj u));omega
     have k7:#E<=#(L (i+1)):=by
      rw[card_filter,Finset.sum_product_right]
      exact (sum_le_sum (g:=λ _=>1) λ v hv=>by
       rw[<- card_filter]
       have j5:v∈qs H S (i+1) {x} \ qs H S i {x}:=by dsimp only[L] at hv;rw[if_neg (by omega),Nat.add_sub_cancel] at hv;exact hv
       exact (cL λ u hu=>rF ⟨h4 i (pF hu).1,(pF hu).2.symm⟩).trans (h6 i (by omega) v j5)).trans_eq (by simp)
     exact (pow_succ (d' - 1) i).symm ▸ (nMr (d' - 1) (ih ka (by omega))).trans (k8.trans k7)
 have jo:(0:O) < ((d' - 1:ℕ):O):=by exact_mod_cast (show 0 < d' - 1 by omega)
 have j3:0 < log ((d' - 1:ℕ):O):=lPs (by exact_mod_cast (show 1 < d' - 1 by omega))
 rcases Nat.eq_zero_or_pos r with hr0 | hr1
 . have hg2:(c.length:O)<=2:=by exact_mod_cast (show g<=2 by omega)
   have h1:0<=log (#S:O):=lNn (by exact_mod_cast card_pos.mpr ⟨x,jr⟩)
   have h2:0<=2*log (#S:O)/log ((d' - 1:ℕ):O):=by positivity
   linarith
 . have jd:(((d' - 1:ℕ):O)^r)<=(#S:O):=by have h1:(((d' - 1)^r:ℕ):O)<=(#S:O):=(by exact_mod_cast (jg r hr1 le_rfl).trans (cL (j1 r)));rwa[Nat.cast_pow] at h1
   have hr_le:(r:O)<=log (#S:O)/log ((d' - 1:ℕ):O):=(lDi j3).mpr (by have h:=lLl (pow_pos jo r) jd;rwa[lP] at h)
   have hg_le:(c.length:O)<=2*(r:O)+2:=by exact_mod_cast (show g<=2*r+2 by omega)
   rw[mul_div_assoc];linarith

lemma q0M {V:Type*} {G:SG V} {u v:V} (q:G.Walk u v) : q.support.IsChain G.Adj:=by
 induction q with | nil=>simp | cons hadj p ih=>rw[support_cons];cases p with | nil=>simp[hadj] | cons _ _=>exact List.IsChain.cons_cons hadj ih

lemma q0O {V:Type*} {G:SG V} {x:V} (c:G.Walk x x) (hc:c.IsCycle) :
  let g:=c.length
  ∃ a:Fin g->V, Injective a/\(univ.image a=c.support.toFinset)/\
   (∀ i j:Fin g,i.val < j.val->
    ∃ (p1 p2:G.Walk (a i) (a j)), p1.IsPath/\p2.IsPath/\
     p1.length=j.val - i.val/\p2.length=g - (j.val - i.val)/\
     (∀ w∈p1.support,w∈c.support)/\(∀ w∈p2.support,w∈c.support)/\
     (∀ w∈p1.support,w∈p2.support->w=a i\/w=a j)/\
     (p1.support.toFinset∪p2.support.toFinset=c.support.toFinset)):=by
 intro g;have hg3:3<=g:=hc.three_le_length
 let L:=c.support.dropLast
 have jz:L.length=g:=by rw[length_dropLast,wLs];simp[g]
 have h6:c.support=L ++ [x]:=(dropLast_append_getLast (wSn c)).symm.trans (by rw[wGl c])
 have k1:L.Nodup:=by
  have h1:(L ++ [x]).Perm (x :: L):=List.perm_append_singleton x L
  rw[<- h6,(cons_tail_support c).symm] at h1;exact ((List.perm_cons x).mp h1.symm).nodup_iff.mpr hc.support_nodup
 let idx:ℕ->Fin g:=λ k=>⟨k % g,mod_lt _ (by omega)⟩
 let a:Fin g->V:=λ i=>L[i.val]'(by omega)
 have h7:Injective a:=λ i j h=>Fin.ext ((List.Nodup.getElem_inj_iff k1).mp h)
 have hget:∀ m (hm:m < c.support.length),c.support[m]'hm=if h:m < g then a ⟨m,h⟩ else x:=by
  have j8:∀ (M:List V),M=L ++ [x]->∀ m (hm:m < M.length),M[m]'hm=if h:m < g then a ⟨m,h⟩ else x:=by
   rintro _ rfl m hm;by_cases k2:m < g;rw[dif_pos k2,getElem_append_left (by omega)]
   rw[dif_neg k2,List.getElem_append_right (by omega)];simp[show m - L.length=0 by rw[List.length_append,List.length_singleton] at hm;omega]
  exact j8 c.support h6
 have ha0:a ⟨0,by omega⟩=x:=by have h0:=hget 0 (length_pos_of_ne_nil (wSn c));rw[dif_pos (by omega)] at h0;exact h0.symm.trans (by cases c <;> rfl)
 have j1:univ.image a=c.support.toFinset:=by
  ext v;simp only[mem_image,mUv,true_and,mT];constructor
  . rintro ⟨i,rfl⟩;exact List.dropLast_subset _ (getElem_mem _)
  . intro hv;rw[h6,mem_append,List.mem_singleton] at hv
    rcases hv with h1 | rfl;obtain ⟨i,hi,rfl⟩:=getElem_of_mem h1;exact ⟨⟨i,by omega⟩,rfl⟩;exact ⟨⟨0,by omega⟩,ha0⟩
 have j2:∀ k (hk:k < g),G.Adj (a ⟨k,hk⟩) (a (idx (k+1))):=λ k hk=>by
  have hkr:k+1 < c.support.length:=by rw[wLs];omega
  have h4:=List.isChain_iff_getElem.mp (q0M c) k (by omega)
  rw[hget k (by omega),dif_pos hk,hget (k+1) hkr] at h4
  by_cases k0:k+1 < g;rw[dif_pos k0] at h4;simpa[idx,nMo k0] using h4
  rw[dif_neg k0] at h4;simpa[idx,show k+1=g by omega,Nat.mod_self,ha0] using h4
 have j9:∀ d (hd:d < g) (i:Fin g),∃ p:G.Walk (a i) (a (idx (i.val+d))),p.length=d/\p.support=(List.range (d+1)).map (λ t=>a (idx (i.val+t))):=λ d=>by
  induction d with
  | zero=>intro _ i;have ja:a i=a (idx (i.val+0)):=congrArg a (Fin.ext (by simp[idx,nMo i.isLt]));exact ⟨Walk.copy .nil rfl ja,by simp,by simp[List.range_succ,ja]⟩
  | succ d ih=>
   intro hd i;let i1:=idx (i.val+1);obtain ⟨p',jj,je⟩:=ih (by omega) i1
   have jf:a (idx (i1.val+d))=a (idx (i.val+(d+1))):=congrArg a (Fin.ext (by dsimp only[idx,i1];rw[Nat.mod_add_mod];congr 1;omega))
   refine ⟨Walk.cons (j2 i.val i.isLt) (Walk.copy p' rfl jf),by simp[jj],?_⟩
   rw[support_cons,support_copy,je];conv_rhs=>rw[List.range_succ_eq_map,List.map_cons,List.map_map]
   refine congrArg₂ List.cons (congrArg a (Fin.ext (by simp[idx,nMo i.isLt]))) (List.map_congr_left λ t _=>congrArg a (Fin.ext (by simp only[Function.comp_apply,idx,i1,Nat.mod_add_mod];congr 1;omega)))
 have hmod:∀ n,n < 2*g->n % g=if n < g then n else n - g:=λ n hn=>by split_ifs with h;exact nMo h;rw[Nat.mod_eq_sub_mod (by omega),nMo (by omega)]
 refine ⟨a,h7,j1,λ i j hij=>?_⟩
 let d1:=j.val - i.val;let d2:=g - d1
 obtain ⟨q1,jc,j4⟩:=j9 d1 (by omega) i;obtain ⟨q2,jb,j3⟩:=j9 d2 (by omega) j
 have hm1:a (idx (i.val+d1))=a j:=congrArg a (Fin.ext (by dsimp only[idx,d1];rw[Nat.add_sub_of_le (lOf hij),nMo j.isLt]))
 have hm2:a (idx (j.val+d2))=a i:=congrArg a (Fin.ext (by dsimp only[idx,d2,d1];rw[show j.val+(g - (j.val - i.val))=i.val+g by omega,add_mod_right,nMo i.isLt]))
 let p1:G.Walk (a i) (a j):=Walk.copy q1 rfl hm1;let jq:G.Walk (a j) (a i):=Walk.copy q2 rfl hm2;let p2:G.Walk (a i) (a j):=jq.reverse
 have h3:p1.support=(List.range (d1+1)).map (λ t=>a (idx (i.val+t))):=by simp[p1,j4]
 have h2:jq.support=(List.range (d2+1)).map (λ t=>a (idx (j.val+t))):=by simp[jq,j3]
 have hnod:∀ (s:Fin g) (d:ℕ),d < g->((List.range (d+1)).map (λ t=>a (idx (s.val+t)))).Nodup:=λ s d hd=>
  List.Nodup.map_on (λ t1 h1' t2 h2' heq=>by
   simp only[List.mem_range] at h1' h2';have h1:=congrArg Fin.val (h7 heq);dsimp only[idx] at h1
   rw[hmod (s.val+t1) (by omega),hmod (s.val+t2) (by omega)] at h1;split_ifs at h1 <;> omega) List.nodup_range
 have h8:∀ k:Fin g,a k∈c.support:=λ k=>pTf (j1 ▸ mem_image.mpr ⟨k,mUv k,rfl⟩)
 refine ⟨p1,p2,by rw[wIp,h3];exact hnod i d1 (by omega),by rw[wIp,support_reverse,List.nodup_reverse,h2];exact hnod j d2 (by omega),
  by simp[p1,jc,d1],by simp[p2,jq,jb,d2,d1],
  λ w hw=>by rw[h3,List.mem_map] at hw;obtain ⟨_,_,rfl⟩:=hw;exact h8 _,
  λ w hw=>by rw[support_reverse,mem_reverse,h2,List.mem_map] at hw;obtain ⟨_,_,rfl⟩:=hw;exact h8 _,
  λ w js jr=>by
   rw[h3,List.mem_map] at js;rw[support_reverse,mem_reverse,h2,List.mem_map] at jr
   obtain ⟨t1,ji,rfl⟩:=js;obtain ⟨t2,jh,ja⟩:=jr;simp only[List.mem_range] at ji jh
   have j0:=congrArg Fin.val (h7 ja);dsimp only[idx] at j0
   rw[nMo (by omega:i.val+t1 < g),hmod (j.val+t2) (by omega)] at j0
   split_ifs at j0 with jg
   . right;exact congrArg a (Fin.ext (by dsimp only[idx];rw[nMo (by omega)];omega))
   . left;exact congrArg a (Fin.ext (by dsimp only[idx];rw[nMo (by omega)];omega)),
  by rw[<- j1];ext w;simp only[mU,mT,mem_image,mUv,true_and];constructor
     . rintro (js | jr);rw[h3,List.mem_map] at js;obtain ⟨t,_,rfl⟩:=js;exact ⟨_,rfl⟩
       rw[support_reverse,mem_reverse,h2,List.mem_map] at jr;obtain ⟨t,_,rfl⟩:=jr;exact ⟨_,rfl⟩
     . rintro ⟨k,rfl⟩
       by_cases hk:i.val<=k.val/\k.val<=j.val
       . left;rw[h3,List.mem_map];exact ⟨k.val - i.val,List.mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[Nat.add_sub_of_le hk.1,nMo k.isLt]))⟩
       . right;rw[support_reverse,mem_reverse,h2,List.mem_map]
         by_cases hkj:j.val<=k.val
         exact ⟨k.val - j.val,List.mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[Nat.add_sub_of_le hkj,nMo k.isLt]))⟩
         exact ⟨g - j.val+k.val,List.mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[show j.val+(g - j.val+k.val)=k.val+g by omega,add_mod_right,nMo k.isLt]))⟩⟩

lemma q0P {V:Type*} {H:SG V} {S:FS V} {x:V} {c:(q3 H S).Walk x x} (hc:q0G H S x c) (v:V) (l:ℕ) : #(qs H S l {v}∩c.support.toFinset)<=4*l+1:=by
 let g:=c.length;have hg3:3<=g:=hc.1.three_le_length;obtain ⟨a,jb,h5,jh⟩:=q0O c hc.1
 let h2:Fin g->Fin g->ℕ:=λ i j=>min (if i.val<=j.val then j.val - i.val else i.val - j.val) (g - (if i.val<=j.val then j.val - i.val else i.val - j.val))
 have h3:∀ i j,h2 i j=h2 j i:=λ i j=>by dsimp only[h2];split_ifs <;> omega
 have h4:∀ i k j:Fin g,h2 i j<=h2 i k+h2 k j:=λ i k j=>by dsimp only[h2];have:=i.isLt;have:=k.isLt;have:=j.isLt;split_ifs <;> omega
 have jf:∀ N:ℕ,∀ (i j:Fin g) (p:(q3 H S).Walk (a i) (a j)),p.length<=N->h2 i j<=p.length:=λ N=>by
  induction N using Nat.strong_induction_on with
  | _ N ih=>
   intro i j p jp;by_cases jx:p.length < h2 i j;swap;omega
   exfalso;have hij:i≠j:=λ h=>by subst h;simp[h2] at jx
   let q:=p.bypass;have h6:q.IsPath:=p.bypass_isPath;have h8:q.length < h2 i j:=(length_bypass_le_length p).trans_lt jx
   by_cases j4:∃ w∈q.support,w∈c.support.toFinset/\w≠a i/\w≠a j
   . obtain ⟨w,ji,jv,j2,j3⟩:=j4;rw[<- h5,mem_image] at jv;obtain ⟨k,_,rfl⟩:=jv
     have hadd:(q.takeUntil (a k) ji).length+(q.dropUntil (a k) ji).length=q.length:=by rw[<- wLa,take_spec q ji]
     have hpos1:0 < (q.takeUntil (a k) ji).length:=Nat.pos_of_ne_zero λ h0=>j2 (eq_of_length_eq_zero h0).symm
     have hpos2:0 < (q.dropUntil (a k) ji).length:=Nat.pos_of_ne_zero λ h0=>j3 (eq_of_length_eq_zero h0)
     have hqN:q.length<=N:=(length_bypass_le_length p).trans jp
     have hd1:=ih _ (by omega) i k (q.takeUntil (a k) ji) le_rfl
     have hd2:=ih _ (by omega) k j (q.dropUntil (a k) ji) le_rfl
     have:=h4 i k j;omega
   . push Not at j4
     have j5:∀ (i' j':Fin g) (q':(q3 H S).Walk (a i') (a j')),i'.val < j'.val->q'.IsPath->q'.length < h2 i' j'->(∀ w∈q'.support,w∈c.support.toFinset->w=a i'\/w=a j')->False:=λ i' j' q' hij' jd hq'len h9=>by
      obtain ⟨r₁,r2,jn,jl,hr1l,hr2l,jo,jm,_,_⟩:=jh i' j' hij'
      have je:1<=q'.length:=Nat.pos_of_ne_zero λ h0=>(Fin.ne_of_lt hij') (jb (eq_of_length_eq_zero h0))
      have jy:h2 i' j'=min (j'.val - i'.val) (g - (j'.val - i'.val)):=by dsimp only[h2];rw[if_pos (lOf hij')]
      have hfin:∀ (r:(q3 H S).Walk (a i') (a j')),r.IsPath->q'.length < r.length->q'.length+r.length < g->(∀ w∈r.support,w∈c.support)->False:=λ r hr hqr hlt hsub=>by
       have j8:=hc.2 (a i') (q'.append r.reverse) (q0I q' r jd hr je (by omega) (by omega) (λ w j2 j3=>h9 w j2 (rT (hsub w j3))));rw[wLa,wLr] at j8;omega
      by_cases j7:j'.val - i'.val<=g - (j'.val - i'.val)
      . rw[jy,min_eq_left j7] at hq'len;exact hfin r₁ jn (by omega) (by omega) jo
      . rw[jy,min_eq_right (by omega)] at hq'len;exact hfin r2 jl (by omega) (by omega) jm
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij' | hji'
     . exact j5 i j q hij' h6 h8 (λ w j2 j3=>if h1:w=a i then Or.inl h1 else Or.inr (j4 w j2 j3 h1))
     . exact j5 j i q.reverse hji' h6.reverse (by rw[wLr,h3];exact h8) (λ w j2 j3=>by rw[support_reverse,mem_reverse] at j2;exact if h1:w=a i then Or.inr h1 else Or.inl (j4 w j2 j3 h1))
 by_cases j0:(qs H S l {v}∩c.support.toFinset).Nonempty
 . obtain ⟨u0,hu0⟩:=j0;obtain ⟨jj,jc⟩:=pI hu0;rw[<- h5,mem_image] at jc;obtain ⟨i0,_,rfl⟩:=jc
   let idx:ℕ->Fin g:=λ k=>⟨k % g,mod_lt _ (by omega)⟩
   have jk:qs H S l {v}∩c.support.toFinset⊆((range (2*l+1)).image (λ t=>a (idx (i0.val+t))))∪((range (2*l)).image (λ t=>a (idx (i0.val+g - (t+1) % g)))):=λ u hu=>by
    obtain ⟨huB,jw⟩:=pI hu;rw[<- h5,mem_image] at jw;obtain ⟨j,_,rfl⟩:=jw
    obtain ⟨b1,hb1,p1,_,hlen1,_⟩:=qB jj;obtain ⟨b2,hb2,p2,_,hlen2,_⟩:=qB huB
    rcases (pSg (pI hb1).1).symm with rfl;rcases (pSg (pI hb2).1).symm with rfl
    have j6:=jf (p1.reverse.append p2).length i0 j (p1.reverse.append p2) le_rfl;rw[wLa,wLr] at j6
    have j1:h2 i0 j<=2*l:=by omega
    dsimp only[h2] at j1
    by_cases jq:i0.val<=j.val
    . rw[if_pos jq] at j1;rcases min_le_iff.mp j1 with jr | jg
      . exact mUl _ (mem_image.mpr ⟨j.val - i0.val,mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[Nat.add_sub_of_le jq,nMo j.isLt]))⟩)
      . refine mUr _ (mem_image.mpr ⟨g - (j.val - i0.val) - 1,mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[show g - (j.val - i0.val) - 1+1=g - (j.val - i0.val) by omega];by_cases js:j.val=i0.val;simp only[js,Nat.sub_self,Nat.sub_zero,Nat.mod_self,add_mod_right];exact nMo i0.isLt;rw[nMo (by omega:g - (j.val - i0.val) < g),show i0.val+g - (g - (j.val - i0.val))=j.val by omega,nMo j.isLt]))⟩)
    . rw[if_neg jq] at j1;rcases min_le_iff.mp j1 with jg | jr
      . exact mUr _ (mem_image.mpr ⟨i0.val - j.val - 1,mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[show i0.val - j.val - 1+1=i0.val - j.val by omega,nMo (by omega:i0.val - j.val < g),show i0.val+g - (i0.val - j.val)=j.val+g by omega,add_mod_right,nMo j.isLt]))⟩)
      . exact mUl _ (mem_image.mpr ⟨g - (i0.val - j.val),mem_range.mpr (by omega),congrArg a (Fin.ext (by dsimp only[idx];rw[show i0.val+(g - (i0.val - j.val))=j.val+g by omega,add_mod_right,nMo j.isLt]))⟩)
   exact (cL jk).trans ((cUl _ _).trans ((nAa card_image_le card_image_le).trans (by simp;omega)))
 . rw[not_nonempty_iff_eq_empty.mp j0];simp

lemma q0Q {V:Type*} {G:SG V} {u v:V} (p:G.Walk u v) (E:FS V) (l:ℕ) (h:∀ (w:V) (hw:w∈p.support),w∈E->(p.takeUntil w hw).length<=l) : #(E∩p.support.toFinset)<=l+1:=by
 have h6:E∩p.support.toFinset⊆(p.support.take (l+1)).toFinset:=λ w hw=>by
  obtain ⟨hwE,hwp⟩:=pI hw;have h0:w∈p.support:=pTf hwp;have hlen:=h w h0 hwE
  have h1:(p.takeUntil w h0).support ++ (p.dropUntil w h0).support.tail=p.support:=by rw[<- support_append,take_spec p h0]
  rw[mT,<- h1,List.take_append];exact List.mem_append_left _ (by rw[List.take_of_length_le (by rw[wLs];omega)];exact wEm _)
 exact (cL h6).trans ((toFinset_card_le _).trans (List.length_take_le _ _))
structure Q0R {V:Type*} (H:SG V) (S_in C X:FS V) (s r' m3 q:ℕ) (T:Fin r'->FS V) where
 st:Fin q->V
 tg:Fin q->Fin r'
 en:Fin q->V
 p:∀ a:Fin q,(q3 H S_in).Walk (st a) (en a)
 hst:∀ a,st a∈X
 hen:∀ a,en a∈T (tg a)
 htg:Injective tg
 hp:∀ a,(p a).IsPath/\(p a).length<=m3
 hCX:∀ a,∀ w∈(p a).support,w∈C∪X->w=st a
 hT:∀ a,∀ j:Fin r',∀ w∈(p a).support,w∈T j->j=tg a/\w=en a
 hdisj:∀ a b,a≠b->∀ w∈(p a).support,w∈(p b).support->w=st a/\w=st b
 hcnt:∀ x∈X,#(univ.filter (λ a=>st a=x))<=s

set_option maxHeartbeats 400000 in
lemma q0W {V:Type*} (H:SG V) (S S_in C X:FS V)
  (s r':ℕ) (T:Fin r'->FS V) (m3:ℕ) (hXS:X⊆S_in) (hr':r'=#X*s)
  (ja:∀ (q:ℕ) (_:q < r') (R:Q0R H S_in C X s r' m3 q T)
   (x:V) (_:x∈X) (_:#(univ.filter (λ a=>R.st a=x)) < s)
   (j0:Fin r') (_:∀ a,R.tg a≠j0),
   let U:FS V:=((S \ S_in)∪X∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C) \ {x}
   let V_tg:FS V:=univ.biUnion T
   (∀ a,∀ l:ℕ,1<=l ->
    #(qn H S (qs H (S \ (V_tg∪U)) (l - 1) {x})∩(R.p a).support.toFinset)<=l+1) ->
   ∃ (e0:V) (_:e0∈T j0) (p0:(q3 H S_in).Walk x e0),
    p0.IsPath/\p0.length<=m3 /\
    (∀ w∈p0.support,w∈C∪X->w=x) /\
    (∀ j:Fin r',∀ w∈p0.support,w∈T j->j=j0/\w=e0) /\
    (∀ a,∀ w∈p0.support,w∈(R.p a).support->w=x/\w=R.st a)) :
  ∃ R:Q0R H S_in C X s r' m3 r' T,∀ x∈X,#(univ.filter (λ a=>R.st a=x))=s:=by
 have hsum:∀ {q:ℕ} (R:Q0R H S_in C X s r' m3 q T),∑ y∈X,#(univ.filter (λ a:Fin q=>R.st a=y))=q:=λ {q} R=>by
  rw[<- card_biUnion (λ x1 _ x2 _ hne=>rD λ a h1 h2=>hne ((pF h1).2.symm.trans (pF h2).2))]
  have:X.biUnion (λ y=>univ.filter (λ a:Fin q=>R.st a=y))=univ:=by ext a;simp only[mB,mF,mUv,true_and,iff_true];exact ⟨R.st a,R.hst a,rfl⟩
  rw[this];simp
 let Pq:ℕ->Prop:=λ q=>∃ L:ℕ,∃ R:Q0R H S_in C X s r' m3 q T,∑ a:Fin q,(R.p a).length=L
 have hV0:Pq 0:=⟨0,⟨Fin.elim0,Fin.elim0,Fin.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ a=>a.elim0,λ _ _=>by simp⟩,by simp⟩
 let Qs:=(range (r'+1)).filter Pq
 have j7:Qs.Nonempty:=⟨0,rF ⟨mem_range.mpr (Nat.zero_lt_succ _),hV0⟩⟩
 let q:=Qs.max' j7;have j3:q∈Qs:=max'_mem Qs j7;have jk:q<=r':=Nat.lt_succ_iff.mp (mem_range.mp (pF j3).1)
 have jf:Pq q:=(pF j3).2;obtain ⟨R,jj⟩:=find_spec jf
 have jl:q=r':=by
  by_contra js;have je:q < r':=lt_of_le_of_ne jk js
  have jo:∃ x∈X,#(univ.filter (λ a:Fin q=>R.st a=x)) < s:=by
   by_contra jq;push Not at jq
   have:#X*s<=q:=calc #X*s=∑ _x∈X,s:=by simp
    _<=∑ x∈X,#(univ.filter (λ a:Fin q=>R.st a=x)):=sum_le_sum jq
    _=q:=hsum R
   omega
  obtain ⟨x,jh,h6⟩:=jo
  have jp:∃ j0:Fin r',∀ a:Fin q,R.tg a≠j0:=by
   have h9:#(univ.image R.tg) < #(univ:FS (Fin r')):=by have:=card_image_le (s:=univ) (f:=R.tg);simp at this ⊢;omega
   obtain ⟨j0,_,jc⟩:=exists_mem_notMem_of_card_lt_card h9;exact ⟨j0,λ a h=>jc (mem_image.mpr ⟨a,mUv a,h⟩)⟩
  obtain ⟨j0,ju⟩:=jp
  have jn:∀ a:Fin q,∀ l:ℕ,1<=l->#(qn H S (qs H (S \ (univ.biUnion T∪(((S \ S_in)∪X∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C) \ {x}))) (l - 1) {x})∩(R.p a).support.toFinset)<=l+1:=by
   let U:FS V:=((S \ S_in)∪X∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C) \ {x};let V_tg:FS V:=univ.biUnion T
   intro a l hl1;apply q0Q (R.p a) _ l;intro w j6 hwN;by_contra k0;push Not at k0
   obtain ⟨_,_,u,jx,huw⟩:=(qo H S _ w).mp hwN;obtain ⟨x',hx',j0',_,h8,h0⟩:=qB jx
   have ji:x'=x:=pSg (pI hx').1;rcases ji.symm with rfl
   have j4:S \ (V_tg∪U)⊆S_in:=λ z hz=>by
    obtain ⟨hzS,jr⟩:=pS hz;by_contra jn
    by_cases j9:z=x;exact jn (j9 ▸ hXS jh)
    exact jr (mUr _ (rS ⟨mUl _ (mUl _ (mUl _ (rS ⟨hzS,jn⟩))),rG j9⟩))
   have je':w∈S_in:=q0w (R.p a) (hXS (R.hst a)) w j6;have jf':u∈S_in:=j4 (qt H _ _ _ jx)
   have h9:∀ z∈j0'.support,z∈S_in:=λ z hz=>j4 (qt H _ _ _ (h0 z hz))
   have h4:∀ z∈j0'.support,z ∉ U:=λ z hz hzu=>(pS (qt H _ _ _ (h0 z hz))).2 (mUr _ hzu)
   have h5:∀ z∈j0'.support,z ∉ V_tg:=λ z hz hzv=>(pS (qt H _ _ _ (h0 z hz))).2 (mUl _ hzv)
   let h5w:(q3 H S_in).Walk x w:=(q0r j0' h9).concat (q0o huw jf' je')
   let h0w:(q3 H S_in).Walk x (R.en a):=h5w.append ((R.p a).dropUntil w j6)
   let j1:=h0w.bypass
   have jc:j1.length < (R.p a).length:=by
    have h1:=length_bypass_le_length h0w;have h2:h0w.length=h5w.length+((R.p a).dropUntil w j6).length:=wLa _ _
    have h3:h5w.length=j0'.length+1:=by simp [h5w,q0t]
    have h4:((R.p a).takeUntil w j6).length+((R.p a).dropUntil w j6).length=(R.p a).length:=by rw[<- wLa,take_spec (R.p a) j6]
    dsimp only[j1];omega
   have h2:∀ z∈j1.support,z∈j0'.support\/z∈((R.p a).dropUntil w j6).support:=λ z hz=>by
    rcases wSa.mp (Walk.support_bypass_subset_support h0w hz) with h1 | h2
    . dsimp only[h5w] at h1;rw[support_concat,q0s,mem_append,List.mem_singleton] at h1
      rcases h1 with h1' | rfl;exact Or.inl h1';exact Or.inr (wSm _)
    . exact Or.inr h2
   have j5:w≠R.st a:=λ h=>by
    have jg:∀ {u v:V} (q:(q3 H S_in).Walk u v) (h:u∈q.support),(q.takeUntil u h).length=0:=λ q _=>by cases q <;> simp [Walk.takeUntil]
    subst h;have:=jg (R.p a) j6;omega
   have h3:R.st a ∉ ((R.p a).dropUntil w j6).support:=λ jo'=>by
    have jk':((R.p a).takeUntil w j6).support ++ ((R.p a).dropUntil w j6).support.tail=(R.p a).support:=by rw[<- support_append,take_spec (R.p a) j6]
    have jz:=(R.hp a).1.support_nodup;rw[<- jk',nodup_append] at jz
    rw[<- cons_tail_support _,List.mem_cons] at jo'
    rcases jo' with jh' | jj';exact j5 jh'.symm;exact jz.2.2 (R.st a) (wSm _) (R.st a) jj' rfl
   have jl':∀ z∈j1.support,z∈C∪X->z=x:=λ z hz hzCX=>by
    rcases h2 z hz with h6' | ja'
    . by_contra j9;exact h4 z h6' (rS ⟨by rcases pU hzCX with hC | hX;exact mUr _ hC;exact mUl _ (mUl _ (mUr _ hX)),rG j9⟩)
    . have hza:=R.hCX a z (Walk.support_dropUntil_subset_support (R.p a) j6 ja') hzCX;exact absurd (hza ▸ ja') h3
   have jt:∀ j:Fin r',∀ z∈j1.support,z∈T j->j=R.tg a/\z=R.en a:=λ j z hz hzT=>by
    rcases h2 z hz with h6' | ja'
    . exact absurd (mB.mpr ⟨j,mUv j,hzT⟩) (h5 z h6')
    . exact R.hT a j z (Walk.support_dropUntil_subset_support (R.p a) j6 ja') hzT
   have j7':∀ b:Fin q,b≠a->∀ z∈j1.support,z∈(R.p b).support->z=x/\z=R.st b:=λ b hba z hzq hzb=>by
    rcases h2 z hzq with h6' | ja'
    . have j9:z=x:=by by_contra j9;exact h4 z h6' (rS ⟨mUl _ (mUr _ (mB.mpr ⟨b,mUv b,rT hzb⟩)),rG j9⟩)
      exact ⟨j9,R.hCX b z hzb (mUr _ (by rwa [j9]))⟩
    . have h1:=R.hdisj a b hba.symm z (Walk.support_dropUntil_subset_support (R.p a) j6 ja') hzb;exact absurd (h1.1 ▸ ja') h3
   let h6':Fin q->V:=Function.update R.st a x
   let p':∀ b:Fin q,(q3 H S_in).Walk (h6' b) (R.en b):=λ b=>
    if h:b=a then j1.copy (by simp [h6',h]) (by simp [h]) else (R.p b).copy (by simp [h6',h]) rfl
   have hp'l:∀ b,(p' b).length=if b=a then j1.length else (R.p b).length:=λ b=>by dsimp only[p'];split_ifs with h <;> simp
   have hp's:∀ b,(p' b).support=if b=a then j1.support else (R.p b).support:=λ b=>by dsimp only[p'];split_ifs with h <;> simp
   let R':Q0R H S_in C X s r' m3 q T:=⟨h6',R.tg,R.en,p',
    λ b=>by dsimp only[h6'];by_cases h:b=a <;> simp [h,jh,R.hst b],R.hen,R.htg,
    λ b=>by dsimp only[p'];split_ifs with h;exact ⟨q0p h0w.bypass_isPath _ _,by simp;have:=(R.hp a).2;omega⟩;exact ⟨q0p (R.hp b).1 _ _,by simp [(R.hp b).2]⟩,
    λ b z hz hCX=>by rw[hp's] at hz;split_ifs at hz with h;subst h;simp only[h6',Function.update_self];exact jl' z hz hCX;simp only[h6',update_of_ne h];exact R.hCX b z hz hCX,
    λ b j z hz hT=>by rw[hp's] at hz;split_ifs at hz with h;subst h;exact jt j z hz hT;exact R.hT b j z hz hT,
    λ b1 b2 hne z h1 h2=>by
     rw[hp's] at h1 h2;by_cases e1:b1=a
     . subst e1;rw[if_pos rfl] at h1;rw[if_neg hne.symm] at h2;simp only[h6',Function.update_self,update_of_ne hne.symm];exact j7' b2 hne.symm z h1 h2
     . rw[if_neg e1] at h1;by_cases e2:b2=a
       . subst e2;rw[if_pos rfl] at h2;simp only[h6',Function.update_self,update_of_ne e1];have hm:=j7' b1 e1 z h2 h1;exact ⟨hm.2,hm.1⟩
       . rw[if_neg e2] at h2;simp only[h6',update_of_ne e1,update_of_ne e2];exact R.hdisj b1 b2 hne z h1 h2,
    λ y hyX=>by
     by_cases je':y=x
     . subst je'
       have hsub:univ.filter (λ b:Fin q=>h6' b=y)⊆insert a (univ.filter (λ b:Fin q=>R.st b=y)):=λ b hb=>by
        by_cases e:b=a;exact e ▸ mem_insert_self _ _;exact mem_insert_of_mem (rF ⟨mUv b,by simpa [h6',e] using (pF hb).2⟩)
       have:=(cL hsub).trans (card_insert_le _ _);omega
     . have hsub:univ.filter (λ b:Fin q=>h6' b=y)⊆univ.filter (λ b:Fin q=>R.st b=y):=λ b hb=>by
        by_cases e:b=a;subst e;simp [h6'] at hb;exact absurd hb.symm je';exact rF ⟨mUv b,by simpa [h6',e] using (pF hb).2⟩
       exact (cL hsub).trans (R.hcnt y hyX)⟩
   have hlt:∑ b:Fin q,(R'.p b).length < ∑ b:Fin q,(R.p b).length:=
    Finset.sum_lt_sum (λ b _=>by dsimp only[R'];rw[hp'l];split_ifs with h;exact h ▸ jc.le;exact le_rfl) ⟨a,mUv a,by dsimp only[R'];rw[hp'l,if_pos rfl];exact jc⟩
   exact Nat.find_min jf (jj ▸ hlt) ⟨R',rfl⟩
  obtain ⟨e0,he0,p0,j4,j9,jg,jm,j5⟩:=ja q je R x jh h6 j0 ju jn
  let h2:Fin (q+1)->V:=Fin.snoc R.st x;let j2:Fin (q+1)->Fin r':=Fin.snoc R.tg j0;let j3':Fin (q+1)->V:=Fin.snoc R.en e0
  let p1:∀ a:Fin (q+1),(q3 H S_in).Walk (h2 a) (j3' a):=lastCases (p0.copy (by simp [h2]) (by simp [j3'])) (λ b=>(R.p b).copy (by simp [h2]) (by simp [j3']))
  let R1:Q0R H S_in C X s r' m3 (q+1) T:=⟨h2,j2,j3',p1,
   λ a=>lastCases (by simp [h2,jh]) (λ b=>by simp [h2,R.hst b]) a,
   λ a=>lastCases (by simp [j2,j3',he0]) (λ b=>by simp [j2,j3',R.hen b]) a,
   λ a1 a2 h7=>by
    revert h7;refine lastCases ?_ ?_ a1 <;> refine lastCases ?_ ?_ a2
    . exact λ _=>rfl
    . exact λ b h=>by simp [j2] at h;exact absurd h.symm (ju b)
    . exact λ b h=>by simp [j2] at h;exact absurd h (ju b)
    . exact λ b1 b2 h=>by simp [j2] at h;exact congrArg Fin.castSucc (R.htg h),
   λ a=>lastCases (by simp only[p1,lastCases_last];exact ⟨q0p j4 _ _,by simp [j9]⟩) (λ b=>by simp only[p1,lastCases_castSucc];exact ⟨q0p (R.hp b).1 _ _,by simp [(R.hp b).2]⟩) a,
   λ a w hw h3=>by
    revert hw h3;refine lastCases ?_ ?_ a
    . exact λ hw h3=>by simp only[p1,lastCases_last,support_copy,h2,snoc_last] at hw ⊢;exact jg w hw h3
    . exact λ b hw h3=>by simp only[p1,lastCases_castSucc,support_copy,h2,snoc_castSucc] at hw ⊢;exact R.hCX b w hw h3,
   λ a j w hw hT=>by
    revert hw hT;refine lastCases ?_ ?_ a
    . exact λ hw hT=>by simp only[p1,lastCases_last,support_copy,j2,j3',snoc_last] at hw ⊢;exact jm j w hw hT
    . exact λ b hw hT=>by simp only[p1,lastCases_castSucc,support_copy,j2,j3',snoc_castSucc] at hw ⊢;exact R.hT b j w hw hT,
   λ a1 a2 hne w h6' h5'=>by
    revert hne h6' h5';refine lastCases ?_ ?_ a1 <;> refine lastCases ?_ ?_ a2
    . exact λ h _ _=>absurd rfl h
    . exact λ b _ h6' h5'=>by simp only[p1,lastCases_last,lastCases_castSucc,support_copy,h2,snoc_last,snoc_castSucc] at h6' h5' ⊢;exact j5 b w h6' h5'
    . exact λ b _ h6' h5'=>by simp only[p1,lastCases_last,lastCases_castSucc,support_copy,h2,snoc_last,snoc_castSucc] at h6' h5' ⊢;have h:=j5 b w h5' h6';exact ⟨h.2,h.1⟩
    . exact λ b1 b2 hne h6' h5'=>by simp only[p1,lastCases_castSucc,support_copy,h2,snoc_castSucc] at h6' h5' ⊢;exact R.hdisj b2 b1 (λ h=>hne (by rw[h])) w h6' h5',
   λ y hyX=>by
    have: #(univ.filter (λ a:Fin (q+1)=>h2 a=y))=#(univ.filter (λ b:Fin q=>R.st b=y))+(if x=y then 1 else 0):=by simp only[card_filter,Fin.sum_univ_castSucc,h2,snoc_castSucc,snoc_last]
    rw[this];split_ifs with hxy;subst hxy;omega;have:=R.hcnt y hyX;omega⟩
  have:=le_max' Qs (q+1) (rF ⟨mem_range.mpr (by omega),∑ a,(R1.p a).length,R1,rfl⟩);omega
 clear_value q;subst jl;refine ⟨R,λ x jh=>?_⟩
 by_contra js;have hlt:#(univ.filter (λ a:Fin q=>R.st a=x)) < s:=lt_of_le_of_ne (R.hcnt x jh) js
 have jb:=Finset.sum_lt_sum (λ y hy=>R.hcnt y hy) ⟨x,jh,hlt⟩
 rw[hsum R] at jb;simp only[sum_const,smul_eq_mul] at jb;omega
lemma q0Z {V:Type*} (m D:ℕ) (S_:Fin m->FS V) (Forb:FS V) (h9:∀ i:Fin m,#Forb+m*D<=#(S_ i)) : ∃ A:Fin m->FS V, (∀ i,A i⊆S_ i \ Forb) /\ (∀ i,#(A i)=D) /\ (∀ i j,i≠j->Disjoint (A i) (A j)):=by
 suffices h:∀ k (hk:k<=m),∃ A:Fin k->FS V,(∀ i:Fin k,A i⊆S_ ⟨i.val,by omega⟩ \ Forb)/\(∀ i,#(A i)=D)/\(∀ i j,i≠j->Disjoint (A i) (A j)) from h m le_rfl
 intro k;induction k with
 | zero=>exact λ _=>⟨Fin.elim0,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0⟩
 | succ k ih=>
   intro hk;obtain ⟨A,j0,h6,h8⟩:=ih (by omega);let h7:=Forb∪univ.biUnion A
   have hUsed:h7.card<=#Forb+k*D:=(cUl _ _).trans ((Nat.add_le_add_left cBu _).trans (by simp [h6]))
   have j3:D<=#(S_ ⟨k,by omega⟩ \ h7):=by have:=h9 ⟨k,by omega⟩;have:=cSd (S_ ⟨k,by omega⟩) h7;have:=cL (inter_subset_right (s₁:=S_ ⟨k,by omega⟩) (s₂:=h7));have:(k+1)*D<=m*D:=nMr D hk;rw[Nat.add_mul,one_mul] at this;omega
   obtain ⟨Ak,h0,h5⟩:=exists_subset_card_eq j3
   refine ⟨Fin.snoc A Ak,
    λ i=>lastCases (by simp only[snoc_last];exact λ v hv=>rS ⟨(pS (h0 hv)).1,λ hf=>(pS (h0 hv)).2 (mUl _ hf)⟩) (λ j=>by simp only[snoc_castSucc];exact j0 j) i,
    λ i=>lastCases (by simp [h5]) (λ j=>by simp [h6 j]) i,
    λ i1 i2 hne=>by
     revert hne;refine lastCases ?_ ?_ i1 <;> refine lastCases ?_ ?_ i2
     . exact λ h=>absurd rfl h
     . exact λ j _=>by simp only[snoc_last,snoc_castSucc];exact rD λ v hv1 hv2=>(pS (h0 hv1)).2 (mUr _ (mB.mpr ⟨j,mUv j,hv2⟩))
     . exact λ j _=>by simp only[snoc_last,snoc_castSucc];exact dR.mpr λ v hv1 hv2=>(pS (h0 hv1)).2 (mUr _ (mB.mpr ⟨j,mUv j,hv2⟩))
     . exact λ j1 j2 hne'=>by simp only[snoc_castSucc];exact h8 _ _ (λ h=>hne' (by rw[h]))⟩
lemma q10 {V:Type*} {H:SG V} {S Forb X:FS V} {s D m5:ℕ} {r':ℕ} (st:Fin r'->V) (Exp:Fin r'->FS V) (hst:∀ a,st a∈X) (j0:∀ x∈X,#(univ.filter (λ a=>st a=x))=s) (j3:∀ a,q0z H S (st a) D m5 (Exp a)) (h8:∀ a,Disjoint (Exp a \ {st a}) Forb) (h2:∀ a b,a≠b->Disjoint (Exp a \ {st a}) (Exp b \ {st b})) : ∃ F:V->Fin s->FS V, (∀ x∈X,∀ j:Fin s,q0z H S x D m5 (F x j)) /\ (∀ x∈X,∀ j:Fin s,Disjoint (F x j \ {x}) Forb) /\ (∀ x1∈X,∀ j1:Fin s,∀ x2∈X,∀ j2:Fin s, (x1,j1)≠(x2,j2)->Disjoint (F x1 j1 \ {x1}) (F x2 j2 \ {x2})):=by
 let h4:(x:V)->x∈X->Fin s ≃ {a:Fin r' // a∈univ.filter (λ a=>st a=x)} :=
  λ x hx=>(Fintype.equivFinOfCardEq (by simp only[Fintype.card_coe];exact j0 x hx)).symm
 let F:V->Fin s->FS V:=λ x j =>
  if hx:x∈X then Exp (h4 x hx j).1 else ∅
 have h0:∀ x (hx:x∈X) (j:Fin s),st (h4 x hx j).1=x:=λ x hx j =>
  (pF (h4 x hx j).2).2
 refine ⟨F,?_,?_,?_⟩
 .
  intro x hx j;dsimp only[F];rw[dif_pos hx]
  have:=j3 (h4 x hx j).1;rwa [h0 x hx j] at this
 .
  intro x hx j;dsimp only[F];rw[dif_pos hx]
  have:=h8 (h4 x hx j).1;rwa [h0 x hx j] at this
 .
  intro x1 h6 j1 x2 h9 j2 hne;dsimp only[F];rw[dif_pos h6,dif_pos h9]
  have h3:(h4 x1 h6 j1).1≠(h4 x2 h9 j2).1:=by
   intro j4;have h5:x1=x2:=(h0 x1 h6 j1).symm.trans (j4 ▸ h0 x2 h9 j2);subst h5;have h7:j1=j2:=(h4 x1 h6).injective (Subtype.ext j4);exact hne (by rw[h7])
  have h1:=h2 _ _ h3
  rwa [h0 x1 h6 j1,h0 x2 h9 j2] at h1
lemma q11 {V:Type*} {H:SG V} {S F:FS V} {v u:V} {D m:ℕ} (h:q0z H S v D m F) (hu:u∈F) : F⊆qs H F (2*m) {u}:=by intro w hw;obtain ⟨p1,_,hp1⟩:=q0C h hu;obtain ⟨p2,_,hp2⟩:=q0C h hw;have h0:=qA (mSs u) hu (p1.reverse.append p2);rw[wLa,wLr] at h0;exact qu H F (by omega) {u} h0
lemma q19_xball {V:Type*} {e2:O} {H:SG V} {S Ya Z:FS V} {d k0 k1:ℕ} {x:V}
  (he21:e2 < 1) (hxS:x∈S) (hxW:x ∉ Ya∪Z) (hYa:Ya⊆S) (hZ:Z⊆S)
  (hd:d - 1<=dS H S x) (hdb:k0+1<=d/2) (hk1:2*k0<=k1)
  (hdisj:Disjoint (qs H (S \ Z) 1 {x}) Ya) (hk:q07 H S {x} Ya Z k0) :
  let Ax:=qs H (S \ (Ya∪Z)) 1 {x}
  Ax=qs H (S \ Z) 1 {x} /\ e2*(d:O)/2<=(#Ax:O) /\ q07 H S Ax Ya Z k1 /\
  Ax⊆S /\ Ya⊆S \ Ax /\ Z⊆S \ Ax:=by
 intro Ax
 have hAx_sub:Ax⊆S \ (Ya∪Z):=qt H _ 1 {x}
 have hAx_eq:Ax=qs H (S \ Z) 1 {x}:=by
  have z0:S \ (Ya∪Z)=(S \ Z) \ Ya:=by ext z;simp only[mS,mU];tauto
  dsimp only[Ax];rw[z0];exact qC H (S \ Z) Ya {x} 1 hdisj
 have hAx_lb:e2*(d:O)/2<=(#Ax:O):=by
  have jz:(S.filter (H.Adj x)) \ (qn H S (qs H (S \ (Ya∪Z)) 0 {x})∩Z)⊆qs H (S \ Z) 1 {x}:=λ z hz=>by
   obtain ⟨jv,w1⟩:=pS hz;obtain ⟨kz,ws⟩:=pF jv
   have hx0:x∈qs H (S \ (Ya∪Z)) 0 {x}:=rI ⟨mSs x,rS ⟨hxS,hxW⟩⟩
   have wt:x∈qs H (S \ Z) 0 {x}:=rI ⟨mSs x,rS ⟨hxS,λ h=>hxW (mUr _ h)⟩⟩
   have jt:z ∉ Z:=λ wp=>w1 (rI ⟨(qo H S _ z).mpr ⟨kz,λ h=>(H.ne_of_adj ws).symm (pSg (pI h).1),x,hx0,ws⟩,wp⟩)
   by_cases za:z∈qs H (S \ Z) 0 {x};exact mUl _ za
   exact mUr _ ((qo H (S \ Z) _ z).mpr ⟨rS ⟨kz,jt⟩,za,x,wt,ws⟩)
  have hZ1:#(qn H S (qs H (S \ (Ya∪Z)) 0 {x})∩Z)<=k0:=by simpa using hk 1 le_rfl
  have hsdiff:=cSd (S.filter (H.Adj x)) (qn H S (qs H (S \ (Ya∪Z)) 0 {x})∩Z)
  have hinter:=cL (inter_subset_right (s₁:=S.filter (H.Adj x)) (s₂:=qn H S (qs H (S \ (Ya∪Z)) 0 {x})∩Z))
  have js:d<=2*#Ax:=by have:=cL jz;rw[<- hAx_eq] at this;unfold dS at hd;omega
  have hR:(d:O)<=2*(#Ax:O):=by exact_mod_cast js
  nlinarith only[hR,he21,nCn (α:=O) d]
 have hq07:q07 H S Ax Ya Z k1:=λ i hi1=>by
  have ks:qs H (S \ (Ya∪Z)) (i - 1) Ax=qs H (S \ (Ya∪Z)) i {x}:=by dsimp only[Ax];rw[<- qy,show 1+(i - 1)=i by omega]
  rw[ks];have h1:=hk (i+1) (by omega);simp only[Nat.add_sub_cancel] at h1;nlinarith only[h1,hk1,hi1]
 exact ⟨hAx_eq,hAx_lb,hq07,hAx_sub.trans sS,
  λ z hz=>rS ⟨hYa hz,λ h=>(pS (hAx_sub h)).2 (mUl _ hz)⟩,
  λ z hz=>rS ⟨hZ hz,λ h=>(pS (hAx_sub h)).2 (mUr _ hz)⟩⟩

set_option maxHeartbeats 600000 in
lemma q19 {e1 e2:O} {K:ℕ} (j7:0 < e1) (jf:e1 < 1) (j6:0 < e2) (ja:e2 < 1) (hK:10<=K) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S X:FS V) (d D:ℕ) (x0:V) (c:(q3 H S).Walk x0 x0),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->(∀ v∈S,d - 1<=dS H S v)->q0G H S x0 c->
   X⊆S->#X<=4->1<=D->(D:O)<=(log (#S:O))^K->
   let m:=floor (40/e1*(log (#S:O))^3)
   ∃ F:V->Fin 2->FS V,
    (∀ x∈X,∀ j:Fin 2,q0z H S x D (5*m) (F x j))/\
    (∀ x∈X,∀ j:Fin 2,Disjoint (F x j \ {x}) (c.support.toFinset∪X))/\
    (∀ x1∈X,∀ j1:Fin 2,∀ x2∈X,∀ j2:Fin 2,(x1,j1)≠(x2,j2)->Disjoint (F x1 j1 \ {x1}) (F x2 j2 \ {x2})):=by
 let jk:=max 180 (K+10);let Cu:O:=42+960/e1
 have h15l:0 < log (15/2):=lPs (by norm_num)
 obtain ⟨d1,j0,hB⟩:=ev_d0 (
  (eGe (max (15/e2) 200)).and <| (ev_lin (C:=128*(log (15/2))^2) (c:=e1*e2) (by positivity)).and <|
  (lGe 4).and <| (ev_ll 1).and <| (ev_q2 (C:=1) 5 3 (by omega)).and <|
  (ev_lp (C:=4*Cu) (a:=6) (b:=2*K) (by omega)).and <| (ev_lp (C:=4*Cu/e1) (a:=5) (b:=2*K) (by omega)).and <|
  (ev_lp (C:=64) (a:=K) (b:=2*K) (by omega)).and <| (ev_lp (C:=32) (a:=2*K) (b:=900*jk) (by dsimp only[jk];omega)).and <|
  (ev_pow_ll (C1:=4) (C2:=40) (by norm_num) (by norm_num) (2*K) 5 (β:=1/4) (by norm_num)).and <|
  (q01 (C:=17) 1 (β:=1/4) (by norm_num)).and <| (ev_rp (C:=2) (a:=1/2) (b:=1) (by norm_num)).and <| ev_q1 (C:=44) 1)
 obtain ⟨d2,_,jv⟩:=q0f j7 jf j6 ja (k:=jk) (by omega)
 obtain ⟨d3,_,hnc⟩:=q0g j7 jf j6 ja
 refine ⟨max d1 (max d2 d3),lT j0 (lMl _ _),λ{V} H S X d D x0 c hd hdn hexp hmindeg hcyc hXS hXt hD1 hDK=>?_⟩
 have jx:d1<=d:=lT (lMl _ _) hd;have jw:d2<=d:=lT (lMl _ _) (lT (lMr _ _) hd);have hd3:d3<=d:=lT (lMr _ _) (lT (lMr _ _) hd);have jd:100<=d:=j0.trans jx
 set n:O:=(#S:O);set m:=floor (40/e1*(log n)^3);set m_lc:=floor (18/e1*(log n)^3)
 set h9:=floor ((log (log n))^5);set l0:=2*h9+2;set D_big:=ceil ((log n)^K);set D_:=D_big^2
 set C:=c.support.toFinset;set Cbd:=ceil (2*log n/log ((d - 1 - 1:ℕ):O)+2);set Umax:=28+8*(3*m+1)+Cbd
 obtain ⟨hxd,hlin,_⟩:=hB (d:O) (by exact_mod_cast jx)
 obtain ⟨_,_,hl4,hll1,hll5,hCu6,hCu5,hrK,hrB,hpow,hrt,h2sq,h2r⟩:=hB n (by dsimp only[n];exact_mod_cast jx.trans hdn)
 rw[r1] at h2sq;rw[one_mul] at hll5;rw[pow_one] at hrt h2r
 have hd15:15/e2<=(d:O):=lT (lMl _ _) hxd
 have hd200:(200:O)<=(d:O):=lT (lMr _ _) hxd
 have hdbig:91<=d/2:=by have:200<=d:=(by exact_mod_cast hd200);omega
 have hceil_c:(Cbd:O)<=2*log n+3:=by
  have hld2':1 < log ((d - 1 - 1:ℕ):O):=by rw[show ((d - 1 - 1:ℕ):O)=(d:O) - 2 by rw[show d - 1 - 1=d - 2 by omega,Nat.cast_sub (by omega),Nat.cast_ofNat],lIt (by linarith only[hd200])];linarith only[hd200,e1l]
  linarith only[dLs (show (0:O)<=2*log n by positivity) hld2'.le,ceil_lt_add_one (show (0:O)<=2*log n/log ((d - 1 - 1:ℕ):O)+2 by positivity)]
 have hm_ub:(m:O)<=40/e1*(log n)^3:=nFl (by positivity)
 have hm_lb:40/e1*(log n)^3 - 1 < (m:O):=by linarith only[nL1 (40/e1*(log n)^3)]
 have hmlc_ub:(m_lc:O)<=18/e1*(log n)^3:=nFl (by positivity)
 have hl0lc_ub:(h9:O)<=(log (log n))^5:=nFl (by positivity)
 have hl1:1<=log n:=by linarith only[hl4]
 have hl3:(64:O)<=(log n)^3:=(by norm_num:(64:O)<=4^3).trans (pLl (by norm_num) hl4 3)
 have h1e1:1<=1/e1:=by rw[lDi j7];linarith only[j7,jf]
 have h1e1l:64<=(log n)^3/e1:=by rw[lDi j7];nlinarith only[hl3,jf]
 have he18:18/e1*(log n)^3=18*((log n)^3/e1):=by ring
 have he40:40/e1*(log n)^3=40*((log n)^3/e1):=by ring
 have h2mlc:2*m_lc+2<=3*m:=by exact_mod_cast (show 2*(m_lc:O)+2<=3*(m:O) by linarith only[hmlc_ub,hm_lb,h1e1l,he18,he40])
 have hmlc_m:m_lc+m+2<=3*m:=by exact_mod_cast (show (m_lc:O)+(m:O)+2<=3*(m:O) by linarith only[hmlc_ub,hm_lb,hm_ub,h1e1l,he18,he40])
 have h3m5m:3*m+2*h9+2<=5*m:=by exact_mod_cast (show 3*(m:O)+2*(h9:O)+2<=5*(m:O) by linarith only[hl0lc_ub,hm_lb,hll5,h1e1l,he40,hl3,show 40*(log n)^3<=40*((log n)^3/e1) by nlinarith only[h1e1,hl3,show (log n)^3/e1=(log n)^3*(1/e1) by ring]])
 have hUmax:(Umax:O)<=Cu*(log n)^3:=by
  have h1:(Umax:O)<=28+8*(3*(40/e1*(log n)^3)+1)+(2*log n+3):=by dsimp only[Umax];push_cast;linarith only[hm_ub,hceil_c]
  have h2:log n<=(log n)^3:=lT (pow_one _).symm.le (pLr hl1 (by omega))
  dsimp only[Cu];linarith only[h1,h2,hl3,show 8*(3*(40/e1*(log n)^3))=960/e1*(log n)^3 by ring]
 have hDbig_lb:(log n)^K<=(D_big:O):=nLc _
 have hDbig_ub:(D_big:O)<=2*(log n)^K:=by linarith only[oLp hl1 (n:=K),ceil_lt_add_one (show (0:O)<=(log n)^K by positivity)]
 have hD_lb:(log n)^(2*K)<=(D_:O):=by dsimp only[D_];push_cast;rw[mul_comm,pow_mul];exact pLl (by positivity) hDbig_lb 2
 have hD_ub:(D_:O)<=4*(log n)^(2*K):=by dsimp only[D_];push_cast;have:=pLl (nCn D_big) hDbig_ub 2;rw[mul_pow,<- pow_mul,show K*2=2*K by ring] at this;linarith only[this]
 have hU4:(Umax:O)<=(D_:O)/4:=by have:=mlL (pLr hl1 (by omega:3<=6)) (show 0<=Cu by positivity);linarith only[hUmax,this,hCu6,hD_lb]
 have h2Umax:2*Umax<=D_:=by exact_mod_cast (show (2:O)*(Umax:O)<=(D_:O) by linarith only[hU4,nCn (α:=O) Umax])
 have hDbig1:1<=D_big:=by exact_mod_cast (oLp hl1 (n:=K)).trans hDbig_lb
 have h2r_e2:16<=(e2*(d:O)/2)*(e1/(log (15/2))^2)/4:=by
  have:=dLr hlin (show (0:O)<=8*(log (15/2))^2 by positivity)
  linarith only[this,show 128*(log (15/2))^2/(8*(log (15/2))^2)=16 by field_simp;ring,show e1*e2*(d:O)/(8*(log (15/2))^2)=(e2*(d:O)/2)*(e1/(log (15/2))^2)/4 by field_simp;ring]
 have hUmax_log:(Umax:O)*(log n)^3<=10*((D_ - Umax:ℕ):O):=by
  rw[Nat.cast_sub (by omega:Umax<=D_)];have:=mlR hUmax (show (0:O)<=(log n)^3 by positivity)
  linarith only[this,hCu6,hD_lb,hU4,show Cu*(log n)^3*(log n)^3=Cu*(log n)^6 by ring]
 have hUmax_e1:(Umax:O)<=(D_:O)*(e1/(log n)^2)/4:=by
  rw[mul_div_assoc',lDi (by positivity),lDi (by positivity)]
  have h1:=mlR hUmax (show (0:O)<=(log n)^2 by positivity)
  have h2:=mlL hCu5 j7.le;have heq:e1*(4*Cu/e1*(log n)^5)=4*Cu*(log n)^5:=by field_simp
  have h3:=mlL hD_lb j7.le
  linarith only[h1,h2,h3,heq,show Cu*(log n)^3*(log n)^2=Cu*(log n)^5 by ring,show (Umax:O)*4*(log n)^2=4*((Umax:O)*(log n)^2) by ring,show (D_:O)*e1=e1*(D_:O) by ring]
 have hUmax_2r:Umax+16*D_big<=D_:=by exact_mod_cast (show (Umax:O)+16*(D_big:O)<=(D_:O) by linarith only[hDbig_ub,hU4,hrK,hD_lb])
 have hrD_le:((8*D_:ℕ):O)<=(18/e1*(log n)^3)^(300*jk):=by
  have h18pow:(log n)^(900*jk)<=(18/e1*(log n)^3)^(300*jk):=by
   rw[mul_pow,<- pow_mul,show 3*(300*jk)=900*jk by ring];simpa only[one_mul] using mlR (oLp (by linarith only[h1e1,show 18/e1=18*(1/e1) by ring]:1<=18/e1)) (show (0:O)<=(log n)^(900*jk) by positivity)
  push_cast;linarith only[hD_ub,hrB,h18pow]
 have hD_le:(D_:O)<=(18/e1*(log n)^3)^(400*jk):=(by push_cast at hrD_le;linarith only[hrD_le,nCn (α:=O) D_]:(D_:O)<=(18/e1*(log n)^3)^(300*jk)).trans (pLr (by nlinarith only[h1e1l,he18]) (by omega))
 have h2r':16+2*log n+3 < n/2:=by nlinarith only[h2r,hl4]
 have h2rC_lt:16+Cbd < #S:=by exact_mod_cast (show (16:O)+(Cbd:O) < (#S:O) by dsimp only[n] at h2r' hceil_c;linarith only[hceil_c,h2r',nCn (α:=O) #S])
 have hpow_lt:(D_+1)^(10*l0)*(12+Cbd) < #S - 16 - Cbd:=by
  have hl0_bd:((10*l0:ℕ):O)<=40*(log (log n))^5:=by dsimp only[l0];push_cast;linarith only[hl0lc_ub,oLp hll1 (n:=5)]
  have h1:((D_+1:ℕ):O)^(10*l0)<=n^(1/4:O):=(pLl (by positivity) (by push_cast;linarith only[hD_ub]:((D_+1:ℕ):O)<=4*(log n)^(2*K)+1) _).trans (by rw[<- rN];exact (rLe (by have:(0:O)<=4*(log n)^(2*K):=(by positivity);linarith only[this]) hl0_bd).trans hpow)
  have h3:=mLm h1 (show ((12+Cbd:ℕ):O)<=n^(1/4:O) by push_cast;nlinarith only[hceil_c,hrt,hl4]) (by positivity) (by positivity)
  have h4:n^(1/4:O)*n^(1/4:O)=n^(1/2:O):=by rw[<- rpow_add (by dsimp only[n];exact_mod_cast (show 0 < #S by omega))];norm_num
  have hcast:((#S - 16 - Cbd:ℕ):O)=n - 16 - (Cbd:O):=by rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp[n]
  exact_mod_cast (hcast ▸ (show (((D_+1)^(10*l0)*(12+Cbd):ℕ):O) < n - 16 - (Cbd:O) by push_cast at h3 ⊢;linarith only[h3,h4,h2sq,h2r',hceil_c]))
 let L:=S.filter (λ v=>D_<=dS H S v)
 have hD_le_big:D<=D_big:=by exact_mod_cast hDK.trans (nLc _)
 have hCS:C⊆S:=λ w hw=>q0w c (by cases c with | nil=>exact absurd rfl hcyc.1.ne_nil | cons h _=>exact h.2.1) w (pTf hw)
 have hC_card:#C<=Cbd:=by exact_mod_cast (show (#C:O)<=(Cbd:O) from (by exact_mod_cast cyc_card_le c hcyc.1:(#C:O)<=(c.length:O)).trans ((q0L hcyc (by omega) hmindeg).trans (nLc _)))
 have h2D_lt:2*D_ < #S:=by
  have h2:=nMm (Nat.le_self_pow (n:=10*l0) (by dsimp only[l0];omega) (D_+1)) (show 2<=12+Cbd by omega);rw[Nat.mul_comm] at h2;omega
 have hlc:=λ A Xa Ya Z=>jv H S A Xa Ya Z d jw hdn hexp
 have hnc':=λ A B W x=>hnc H S A B W d x hd3 hdn hexp hmindeg
 have hq07_gen:∀ {q:ℕ} (hq:q<=8) {S_in:FS V} {st en:Fin q->V} (p:∀ a:Fin q,(q3 H S_in).Walk (st a) (en a))
   (A0 X0 Ya Z:FS V) (x:V),#A0<=16->#X0<=4->(∀ a,(p a).IsPath/\(p a).length<=3*m)->
   Z⊆A0∪X0∪(univ.biUnion (λ a=>(p a).support.toFinset))∪C->
   (∀ a,∀ l:ℕ,1<=l->#(qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩(p a).support.toFinset)<=l+1)->q07 H S {x} Ya Z 90:=by
  intro q hq S_in st en p A0 X0 Ya Z x hA0 hX0 hp hZsub hball l hl1
  have hsub:qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩Z⊆A0∪X0∪(univ.biUnion (λ a:Fin q=>qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩(p a).support.toFinset))∪(qs H S l {x}∩C):=λ z hz=>by
   obtain ⟨wq,wp⟩:=pI hz
   rcases pU (hZsub wp) with h1 | hC
   . rcases pU h1 with h2 | hP
     . rcases pU h2 with hA | hX;exact mUl _ (mUl _ (mUl _ hA));exact mUl _ (mUl _ (mUr _ hX))
     . obtain ⟨a,_,ka⟩:=mB.mp hP;exact mUl _ (mUr _ (mB.mpr ⟨a,mUv a,rI ⟨wq,ka⟩⟩))
   . refine mUr _ (rI ⟨?_,hC⟩)
     obtain ⟨kz,_,u,wz,wu⟩:=(qo H S _ z).mp wq;have kp:=qw H sS (l - 1) {x} wz
     have km:z∈qs H S ((l - 1)+1) {x}:=by by_cases w2:z∈qs H S (l - 1) {x};exact mUl _ w2;exact mUr _ ((qo H S _ z).mpr ⟨kz,w2,u,kp,wu⟩)
     rwa[Nat.sub_add_cancel hl1] at km
  have hPsum:#(univ.biUnion (λ a:Fin q=>qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩(p a).support.toFinset))<=8*(l+1):=
   cBu.trans ((sum_le_sum (g:=λ _=>l+1) λ a _=>hball a l hl1).trans (by simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact nMr _ hq))
  have hCbd:=q0P hcyc x l;have h1:=cL hsub
  have h2:=cUl (A0∪X0∪univ.biUnion (λ a:Fin q=>qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩(p a).support.toFinset)) (qs H S l {x}∩C)
  have h3:=cUl (A0∪X0) (univ.biUnion (λ a:Fin q=>qn H S (qs H (S \ (Ya∪Z)) (l - 1) {x})∩(p a).support.toFinset))
  have h4:=cUl A0 X0;dsimp only[C] at *;omega
 have hPcard:∀ {q:ℕ} (hq:q<=8) {S_in:FS V} {st en:Fin q->V} (p:∀ a:Fin q,(q3 H S_in).Walk (st a) (en a)),
   (∀ a,(p a).IsPath/\(p a).length<=3*m)->#(univ.biUnion (λ a:Fin q=>(p a).support.toFinset))<=8*(3*m+1):=
  λ {_} hq {_ _ _} p hp=>cBu.trans ((sum_le_sum (g:=λ _=>3*m+1) λ a _=>(q0y (p a)).trans (Nat.add_le_add_right (hp a).2 1)).trans (by simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact nMr _ hq))
 have h0qK:∀ A:FS V,(#(∅:FS V):O)<=(#A:O)*qK e1 (e2*(d:O)) (#A:O)/4:=λ A=>by rw[card_empty,Nat.cast_zero];exact div_nonneg (mul_nonneg (nCn _) (by unfold qK;split_ifs <;> positivity)) (by norm_num)
 by_cases hLbig:16<=#(L \ C)
 . obtain ⟨Vall,hVall_sub,hVall_card⟩:=exists_subset_card_eq hLbig
   let r':=#X*2;have hr'r:r'<=8:=by omega
   have hk7:r'<=#(Vall \ X):=by have:=cSd Vall X;have:=cL (inter_subset_right (s₁:=Vall) (s₂:=X));omega
   obtain ⟨Vset,hVset_sub,hVset_card⟩:=exists_subset_card_eq hk7
   let eV:Fin r' ≃ Vset:=(Fintype.equivFinOfCardEq (by simp [hVset_card])).symm
   let v:Fin r'->V:=λ j=>(eV j).1;let T:Fin r'->FS V:=λ j=>{v j}
   have hvL:∀ j,v j∈L:=λ j=>(pS (hVall_sub (pS (hVset_sub (eV j).2)).1)).1
   have hvC:∀ j,v j ∉ C:=λ j=>(pS (hVall_sub (pS (hVset_sub (eV j).2)).1)).2
   have hvX:∀ j,v j ∉ X:=λ j=>(pS (hVset_sub (eV j).2)).2
   have hvinj:Injective v:=λ j1 j2 h=>eV.injective (Subtype.ext h)
   obtain ⟨R,hRcnt⟩:=q0W H S S C X 2 r' T (3*m) hXS rfl (λ q hq R x hxX _ j0 hj0 hball=>by
    let U:FS V:=((S \ S)∪X∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C) \ {x};let V_tg:FS V:=univ.biUnion T
    have hVtg:V_tg=Vset:=by ext z;simp only[V_tg,T,mB,mUv,true_and,mSg];exact ⟨λ⟨j,hj⟩=>hj ▸ (eV j).2,λ hz=>⟨eV.symm ⟨z,hz⟩,by simp [v]⟩⟩
    let W:=V_tg∪U
    have hWS:W⊆S:=uS (hVtg ▸ λ z hz=>by simpa [v] using (pF (hvL (eV.symm ⟨z,hz⟩))).1) (sS.trans (uS (uS (uS (by simp) hXS) (biUnion_subset.mpr λ a _ z hz=>q0w (R.p a) (hXS (R.hst a)) z (pTf hz))) hCS))
    have hxW:x ∉ W:=λ h=>by rcases pU h with hV | hU;rw[hVtg] at hV;exact hvX (eV.symm ⟨x,hV⟩) (by simpa [v] using hxX);exact (pS hU).2 (mSs x)
    have hWsub:W⊆V_tg∪X∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C:=λ z hz=>by
     rcases pU hz with hV | hU;exact mUl _ (mUl _ (mUl _ hV))
     have hU':=(pS hU).1;rw[Finset.sdiff_self,empty_union] at hU'
     rcases pU hU' with h1 | hC;rcases pU h1 with hX | hP;exact mUl _ (mUl _ (mUr _ hX));exact mUl _ (mUr _ hP);exact mUr _ hC
    have hWcard:#W<=Umax:=by
     have h1:=cL hWsub;have h2:=cUl (V_tg∪X∪univ.biUnion (λ a=>(R.p a).support.toFinset)) C
     have h3:=cUl (V_tg∪X) (univ.biUnion (λ a=>(R.p a).support.toFinset));have h4:=cUl V_tg X
     have hP:=hPcard (by omega) R.p R.hp;have hVc:#V_tg<=8:=by rw[hVtg,hVset_card];exact hr'r
     dsimp only[Umax];omega
    have hk2:q07 H S {x} ∅ W 90:=hq07_gen (by omega) R.p V_tg X ∅ W x (by rw[hVtg,hVset_card];omega) hXt R.hp hWsub (λ a l hl=>by simpa only[empty_union] using hball a l hl)
    obtain ⟨_,hAxlb,hk7,hAxS,_,hZAx⟩:=q19_xball ja (hXS hxX) (by simpa only[empty_union] using hxW) (empty_subset _) hWS (hmindeg x (hXS hxX)) hdbig (lMl _ _) (disjoint_empty_right _) hk2
    have hBx_big:#S < 2*#(qs H (S \ W) (m_lc+1) {x}):=by
     have h:=(hlc (qs H (S \ (∅∪W)) 1 {x}) ∅ ∅ W hAxS (empty_subset _) (empty_subset _) hZAx hAxlb (h0qK _) (disjoint_empty_right _) (by simp;positivity) hk7).2
     simpa only[empty_union,<- qy,add_comm 1 m_lc,m_lc,n] using h
    let Bx:=qs H (S \ W) (m_lc+1) {x};let vj:=v j0;let Nv:=(S.filter (H.Adj vj)) \ W
    have hBxs:Bx⊆S \ W:=qt H _ _ _;have hNvs:Nv⊆S \ W:=λ z hz=>rS ⟨(pF (pS hz).1).1,(pS hz).2⟩
    have hNv_card:D_ - Umax<=#Nv:=by have hdv:D_<=#(S.filter (H.Adj vj)):=(pF (hvL j0)).2;have:=cSd (S.filter (H.Adj vj)) W;have:=cL (inter_subset_right (s₁:=S.filter (H.Adj vj)) (s₂:=W));dsimp only[Nv];omega
    have hkn:(#W:O)*(log n)^3<=10*((D_ - Umax:ℕ):O):=(mlR (by exact_mod_cast hWcard) (pow_nonneg (lNn (by dsimp only[n];exact_mod_cast (show 1<=#S by omega))) 3)).trans hUmax_log
    obtain ⟨a,b,haB,hbN,je,jt,k6,kj,_⟩:=hnc' Bx Nv W ((D_ - Umax:ℕ):O) (hBxs.trans sS) (hNvs.trans sS)
     (λ z hz=>rS ⟨hWS hz,λ h=>by rcases pU h with h1 | h2;exact (pS (hBxs h1)).2 hz;exact (pS (hNvs h2)).2 hz⟩)
     (by exact_mod_cast (show 1<=D_ - Umax by dsimp only[Umax] at h2Umax ⊢;omega))
     (by exact_mod_cast (show D_ - Umax<=#Bx by dsimp only[Bx] at hBx_big ⊢;omega)) (by exact_mod_cast hNv_card) hkn
    obtain ⟨a0,ha0,q1,jn,hq1l,jm⟩:=qB haB;have w6:a0=x:=pSg (pI ha0).1;subst w6
    have jf:=q0x q1 je jn jt (λ z ku hz2=>kj z hz2 (jm z ku))
    have h8:∀ w∈(q1.append je).support,w∈S \ W:=q0w (q1.append je) (rS ⟨hXS hxX,hxW⟩)
    have jb:(q3 H S).Adj b vj:=⟨(pF (pS hbN).1).2.symm,(pS (hNvs hbN)).1,(pF (hvL j0)).1⟩
    let p0:(q3 H S).Walk a0 vj:=(q0r (q1.append je) (λ w hw=>(pS (h8 w hw)).1)).append (Walk.cons jb .nil)
    have hp0_mem:∀ w∈p0.support,w∈S \ W\/w=vj:=λ w hw=>by
     dsimp only[p0] at hw;rw[wSa,q0s] at hw;rcases hw with h1 | h2;exact Or.inl (h8 w h1)
     simp only[support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at h2;rcases h2 with rfl | rfl;exact Or.inl (hNvs hbN);exact Or.inr rfl
    refine ⟨vj,mSs vj,p0,
     q0x _ _ (q0v _ _ jf) (Walk.IsPath.cons Walk.IsPath.nil (by simp [H.ne_of_adj jb.1])) (λ w wf we=>by
      rw[q0s] at wf;simp only[support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at we
      rcases we with rfl | rfl;rfl;exact absurd (mUl _ (mB.mpr ⟨j0,mUv j0,mSs vj⟩)) (pS (h8 vj wf)).2),
     by have hql:je.length<=m:=nLf k6;dsimp only[p0];rw[wLa,q0t,wLa];simp only[length_cons,length_nil];omega,
     λ w kf kg=>by rcases hp0_mem w kf with jj | rfl
                   . by_contra kw;exact (pS jj).2 (mUr _ (rS ⟨by rcases pU kg with kz | kx;exact mUr _ kz;exact mUl _ (mUl _ (mUr _ kx)),rG kw⟩))
                   . rcases pU kg with kz | kx;exact absurd kz (hvC j0);exact absurd kx (hvX j0),
     λ j w kf wd=>by rcases hp0_mem w kf with jj | ke
                     . exact absurd (mUl _ (mB.mpr ⟨j,mUv j,wd⟩)) (pS jj).2
                     . exact ⟨hvinj ((pSg wd).symm.trans ke),ke⟩,
     λ a w kf k4=>by rcases hp0_mem w kf with jj | rfl
                     . have kw:w=a0:=by by_contra hne;exact (pS jj).2 (mUr _ (rS ⟨mUl _ (mUr _ (mB.mpr ⟨a,mUv a,rT k4⟩)),rG hne⟩))
                       subst kw;exact ⟨rfl,R.hCX a w k4 (mUr _ hxX)⟩
                     . exact absurd (R.hT a j0 vj k4 (mSs vj)).1.symm (hj0 a)⟩)
   let jy:=C∪X∪Vset∪univ.biUnion (λ a:Fin r'=>(R.p a).support.toFinset)
   have hForb:#jy<=Umax:=by
    have h1:=cUl (C∪X∪Vset) (univ.biUnion (λ a:Fin r'=>(R.p a).support.toFinset))
    have h2:=cUl (C∪X) Vset;have h3:=cUl C X;have hP:=hPcard hr'r R.p R.hp;dsimp only[jy,Umax];omega
   obtain ⟨A,hAsub,hAcard,hAdisj⟩:=q0Z r' D (λ a=>S.filter (H.Adj (R.en a))) jy (λ a=>by
    have hdeg:D_<=#(S.filter (H.Adj (R.en a))):=(pSg (R.hen a)) ▸ (pF (hvL (R.tg a))).2
    have hm1:r'*D<=8*D_big:=nMm hr'r hD_le_big;omega)
   have jj:∀ a:Fin r',∃ E⊆(R.p a).support.toFinset∪({R.en a}∪A a),q0z H S (R.st a) D (5*m) E:=λ a=>by
    let j3:={R.en a}∪A a
    have jf:j3⊆S:=uS (sSm (q0w (R.p a) (hXS (R.hst a)) (R.en a) (wEm _))) (λ z hz=>(pF (pS (hAsub a hz)).1).1)
    have hj7:j3⊆qs H j3 1 {R.en a}:=λ z hz=>by
     have jr:R.en a∈qs H j3 0 {R.en a}:=rI ⟨mSs _,mUl _ (mSs _)⟩
     rcases pU hz with h1 | h2;exact mUl _ (pSg h1 ▸ jr)
     by_cases kc:z=R.en a;exact mUl _ (kc ▸ jr)
     exact mUr _ ((qo H j3 _ z).mpr ⟨mUr _ h2,λ h=>kc (pSg (pI h).1),R.en a,jr,(pF (pS (hAsub a h2)).1).2⟩)
    obtain ⟨E,k9,ka⟩:=q0E (q0F (R.p a) (hXS (R.hst a)) (R.hp a).2 jf (mUl _ (mSs _)) hj7) hD1 ((hAcard a).symm.le.trans (cL (sUr.trans sUr)))
    exact ⟨E,k9,q0B ka (by omega)⟩
   choose Exp hExp_sub hExp_is using jj
   exact q10 R.st Exp R.hst hRcnt hExp_is
    (λ a=>rD λ z hz jn=>by
     obtain ⟨hzE,ke⟩:=pS hz
     rcases pU (hExp_sub a hzE) with hzp | hzf;exact nSg.mp ke (R.hCX a z (pTf hzp) jn)
     rcases pU hzf with kc | kh
     . have k0:z=v (R.tg a):=(pSg kc).trans (pSg (R.hen a))
       rcases pU jn with hC | hX;exact hvC (R.tg a) (k0 ▸ hC);exact hvX (R.tg a) (k0 ▸ hX)
     . exact (pS (hAsub a kh)).2 (mUl _ (mUl _ jn)))
    (λ a b kr=>rD λ z kh hzb=>by
     obtain ⟨kg,k2⟩:=pS kh;obtain ⟨kf,k1⟩:=pS hzb
     have j4:∀ c,z∈(R.p c).support.toFinset∪({R.en c}∪A c)->z∈(R.p c).support\/z∈A c:=λ c hzc=>by
      rcases pU hzc with h1 | h2;exact Or.inl (pTf h1);rcases pU h2 with h21 | h22;exact Or.inl ((pSg h21) ▸ wEm (R.p c));exact Or.inr h22
     rcases j4 a (hExp_sub a kg) with kp | ku <;> rcases j4 b (hExp_sub b kf) with ko | kt
     . exact nSg.mp k2 (R.hdisj a b kr z kp ko).1
     . exact (pS (hAsub b kt)).2 (mUr _ (mB.mpr ⟨a,mUv a,rT kp⟩))
     . exact (pS (hAsub a ku)).2 (mUr _ (mB.mpr ⟨b,mUv b,rT ko⟩))
     . exact pD (hAdisj a b kr) ku kt)
 . push Not at hLbig
   let S':=S \ L;let X':=X \ L;let r':=#X'*2
   have hr'r:r'<=8:=by have:=(cL (sS (s:=X) (t:=L))).trans hXt;dsimp only[r',X'];omega
   have hX'S':X'⊆S':=sSs hXS sR
   have hS'card:#S - 16 - Cbd<=#S':=by
    have hL:#L<=#(L \ C)+#C:=(cL λ z hz=>by by_cases hC:z∈C;exact mUr _ hC;exact mUl _ (rS ⟨hz,hC⟩)).trans (cUl _ _)
    have:=cSd S L;have:=cL (inter_subset_right (s₁:=S) (s₂:=L));dsimp only[S'];omega
   have hdegS':∀ v∈S',dS H S' v<=D_:=λ v hv=>by
    have hlt:dS H S v < D_:=by by_contra h;push Not at h;exact (pS hv).2 (rF ⟨(pS hv).1,h⟩)
    exact ((cL (filter_subset_filter _ sS)).trans hlt.le)
   have hwe:∀ k,k<=r'->∃ w:Fin k->V,(∀ j,w j∈S')/\(∀ j,Disjoint (qs H S' (5*l0) {w j}) (X'∪(C \ L)))/\
     (∀ j1 j2,j1≠j2->Disjoint (qs H S' (5*l0) {w j1}) (qs H S' (5*l0) {w j2})):=λ k=>by
    induction k with
    | zero=>exact λ _=>⟨Fin.elim0,λ j=>j.elim0,λ j=>j.elim0,λ j=>j.elim0⟩
    | succ k ih=>
      intro hk;obtain ⟨w,hwS',jw,j8⟩:=ih (by omega);let Seed:=(univ.image w)∪X'∪(C \ L)
      have hScard:#Seed<=12+Cbd:=by
       have:=cUl ((univ.image w)∪X') (C \ L);have:=cUl (univ.image w) X';have: #(univ.image w)<=k:=card_image_le.trans (by simp)
       have:#X'<=4:=(cL sS).trans hXt;have:#(C \ L)<=Cbd:=(cL sS).trans hC_card;dsimp only[Seed];omega
      have hBlt:#(qs H S' (10*l0) Seed) < #S':=
       ((qD H S' Seed D_ hdegS' (10*l0)).trans ((nMl _ (cL inter_subset_left)).trans (nMl _ hScard))).trans_lt (hpow_lt.trans_le hS'card)
      obtain ⟨z,hz⟩:=card_pos.mp (show 0 < #(S' \ qs H S' (10*l0) Seed) by have:=cSd S' (qs H S' (10*l0) Seed);have:=cL (inter_subset_right (s₁:=S') (s₂:=qs H S' (10*l0) Seed));omega)
      obtain ⟨k2,kv⟩:=pS hz
      have j3:Disjoint (qs H S' (5*l0) {z}) (qs H S' (5*l0) Seed):=rD λ u z6 hus=>by
       obtain ⟨a1,ha1,p1,_,hp1,_⟩:=qB z6;obtain ⟨a2,zv,p2,_,hp2,_⟩:=qB hus
       have wi:=qA (pI zv).1 (pI zv).2 (p2.append p1.reverse);rw[wLa,wLr] at wi
       exact kv (pSg (pI ha1).1 ▸ qu H S' (by omega) Seed wi)
      let w':Fin (k+1)->V:=Fin.snoc w z
      refine ⟨w',λ j=>lastCases (by simp [w',k2]) (λ j0=>by simp [w',hwS' j0]) j,
       λ j=>lastCases (by simp only[w',snoc_last];refine disjoint_of_subset_right (λ u hu=>qu H S' (Nat.zero_le _) Seed (rI ⟨by rcases pU hu with h1 | h2;exact mUl _ (mUr _ h1);exact mUr _ h2,by rcases pU hu with h1 | h2;exact hX'S' h1;exact (sSs hCS sR) h2⟩)) j3) (λ j0=>by simp only[w',snoc_castSucc];exact jw j0) j,
       λ j1 j2 kr=>by
        revert kr;refine lastCases ?_ ?_ j1 <;> refine lastCases ?_ ?_ j2
        . exact λ h=>absurd rfl h
        . exact λ j0 _=>by simp only[w',snoc_last,snoc_castSucc];exact disjoint_of_subset_right (qv H S' (5*l0) (sSm (mUl _ (mUl _ (mem_image_of_mem w (mUv j0)))))) j3
        . exact λ j0 _=>by simp only[w',snoc_last,snoc_castSucc];exact (disjoint_of_subset_right (qv H S' (5*l0) (sSm (mUl _ (mUl _ (mem_image_of_mem w (mUv j0)))))) j3).symm
        . exact λ j1' j2' hne=>by simp only[w',snoc_castSucc];exact j8 _ _ (λ h=>hne (by rw[h]))⟩
   obtain ⟨w,hwS',jw,j8⟩:=hwe r' le_rfl
   have wn:∀ j:Fin r',∃ Tj⊆qs H (S' \ C) (h9+1) {w j},q0z H (S' \ C) (w j) D_ (h9+1) Tj:=λ j=>by
    have ji:w j ∉ C:=λ hC=>pD (jw j) (qu H S' (Nat.zero_le _) _ (rI ⟨mSs _,hwS' j⟩)) (mUr _ (rS ⟨hC,(pS (hwS' j)).2⟩))
    let Aw:=qs H (S' \ C) 1 {w j};have jd:Aw⊆S' \ C:=qt H _ 1 _
    have jm:e2*(d:O)/2<=(#Aw:O):=by
     have k3:(S.filter (H.Adj (w j))) \ ((L \ C)∪(qs H S 1 {w j}∩C))⊆Aw:=λ z hz=>by
      obtain ⟨wd,ko⟩:=pS hz;obtain ⟨wt,zo⟩:=pF wd
      have hw0:w j∈qs H (S' \ C) 0 {w j}:=rI ⟨mSs _,rS ⟨hwS' j,ji⟩⟩
      have jg:z ∉ C:=λ kq=>ko (mUr _ (rI ⟨by by_cases zj:z=w j;rw[zj];exact qu H S (Nat.zero_le 1) _ (rI ⟨mSs _,(pS (hwS' j)).1⟩);exact mUr _ ((qo H S _ z).mpr ⟨wt,λ h=>zj (pSg (pI h).1),w j,rI ⟨mSs _,(pS (hwS' j)).1⟩,zo⟩),kq⟩))
      have k1:z ∉ L:=λ hzL=>ko (mUl _ (rS ⟨hzL,jg⟩))
      by_cases zm:z∈qs H (S' \ C) 0 {w j};exact mUl _ zm
      exact mUr _ ((qo H (S' \ C) _ z).mpr ⟨rS ⟨rS ⟨wt,k1⟩,jg⟩,zm,w j,hw0,zo⟩)
     have hC1:#(qs H S 1 {w j}∩C)<=5:=by simpa using q0P hcyc (w j) 1
     have hdw:=hmindeg (w j) (pS (hwS' j)).1;have:=cSd (S.filter (H.Adj (w j))) ((L \ C)∪(qs H S 1 {w j}∩C))
     have:=cL (inter_subset_right (s₁:=S.filter (H.Adj (w j))) (s₂:=(L \ C)∪(qs H S 1 {w j}∩C)));have:=cUl (L \ C) (qs H S 1 {w j}∩C)
     have jx':d<=2*#Aw:=by have:=cL k3;unfold dS at hdw;omega
     have hR:(d:O)<=2*(#Aw:O):=(by exact_mod_cast jx');nlinarith only[hR,ja,nCn (α:=O) d]
    have w7:(#(L \ C):O)<=(#Aw:O)*qK e1 (e2*(d:O)) (#Aw:O)/4:=by
     have h1:(#(L \ C):O)<=16:=by exact_mod_cast hLbig.le
     have ks:=qP (k:=e2*(d:O)) (x:=e2*(d:O)/2) (y:=(#Aw:O)) j7.le (by positivity) (by linarith only[show 0 < e2*(d:O) by positivity]) jm
     have ki:qK e1 (e2*(d:O)) (e2*(d:O)/2)=e1/(log (15/2))^2:=by
      rw[qL (by linarith only[show 0 < e2*(d:O) by positivity])];have kr:e2*(d:O)≠0:=by positivity
      exact congrArg (λ u=>e1/(log u)^2) (by field_simp [kr])
     rw[ki] at ks;linarith only[h1,ks,h2r_e2]
    have kz:q07 H S Aw ∅ C jk:=λ i hi1=>by
     simp only[empty_union]
     have k3:qn H S (qs H (S \ C) (i - 1) Aw)∩C⊆qs H S (i+1) {w j}∩C:=λ z hz=>by
      obtain ⟨hzN,kq⟩:=pI hz;refine rI ⟨?_,kq⟩;obtain ⟨wt,_,u,huB,z6⟩:=(qo H S _ z).mp hzN
      have zp:=qv H S (i - 1) (qw H (sS.trans sS) 1 _) (qw H sS (i - 1) Aw huB);rw[<- qy,show 1+(i - 1)=i by omega] at zp
      by_cases zk:z∈qs H S i {w j};exact mUl _ zk;exact mUr _ ((qo H S _ z).mpr ⟨wt,zk,u,zp,z6⟩)
     have hbd:=(cL k3).trans (q0P hcyc (w j) (i+1));have wj':180<=jk:=lMl _ _;nlinarith only[hbd,wj',hi1]
    have kf:S \ ((L \ C)∪∅∪C)=S' \ C:=by ext z;simp only[S',mS,mU,Finset.notMem_empty,or_false];tauto
    have w3:=(hlc Aw (L \ C) ∅ C (jd.trans (sS.trans sS)) (λ z hz=>rS ⟨(pF (pS hz).1).1,λ wc=>(pS (pS (jd wc)).1).2 (pS hz).1⟩) (empty_subset _) (λ z hz=>rS ⟨hCS hz,λ wc=>(pS (jd wc)).2 hz⟩) jm w7 (disjoint_empty_right _) (by simp;positivity) kz).1
    rw[kf,show qs H (S' \ C) h9 Aw=qs H (S' \ C) (h9+1) {w j} by dsimp only[Aw];rw[<- qy,add_comm 1 h9]] at w3
    exact q0E (q0D H (S' \ C) (h9+1) (rS ⟨hwS' j,ji⟩)) (by dsimp only[D_];nlinarith only[hDbig1]) (by exact_mod_cast (lL3 hD_le w3).le)
   choose T hT_ball hT_exp using wn
   have hT5:∀ j,T j⊆qs H S' (5*l0) {w j}:=λ j=>(hT_ball j).trans ((qw H sS (h9+1) {w j}).trans (qu H S' (by dsimp only[l0];omega) {w j}))
   obtain ⟨R,hRcnt⟩:=q0W H S S' C X' 2 r' T (3*m) hX'S' rfl (λ q hq R x hxX' _ j0 hj0 hball=>by
    let U:FS V:=((S \ S')∪X'∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C) \ {x};let V_tg:FS V:=univ.biUnion T
    have hSS':S \ S'=L:=by ext z;simp only[S',mS];exact ⟨λ⟨_,h⟩=>by by_contra hn;exact h ⟨by assumption,hn⟩,λ h=>⟨(pF h).1,λ⟨_,hn⟩=>hn h⟩⟩
    have hLU:L⊆U:=λ z hz=>rS ⟨mUl _ (mUl _ (mUl _ (hSS'.symm ▸ hz))),λ h=>(pS hxX').2 ((pSg h) ▸ hz)⟩
    have hSU':S \ U⊆S':=λ z hz=>rS ⟨(pS hz).1,λ ko=>(pS hz).2 (hLU ko)⟩
    have hUS:U⊆S:=sS.trans (uS (uS (uS sS (hX'S'.trans sS)) (biUnion_subset.mpr λ a _ z hz=>sS (q0w (R.p a) (hX'S' (R.hst a)) z (pTf hz)))) hCS)
    have hUsub:U⊆(L \ C)∪X'∪(univ.biUnion (λ a=>(R.p a).support.toFinset))∪C:=λ z hz=>by
     have jv':=(pS hz).1;rw[hSS'] at jv'
     rcases pU jv' with h1 | w5;rcases pU h1 with h2 | w4;rcases pU h2 with ko | hzX
     by_cases hC:z∈C;exact mUr _ hC;exact mUl _ (mUl _ (mUl _ (rS ⟨ko,hC⟩)));exact mUl _ (mUl _ (mUr _ hzX));exact mUl _ (mUr _ w4);exact mUr _ w5
    have hUcard:#U<=Umax:=by
     have h1:=cL hUsub;have h2:=cUl ((L \ C)∪X'∪univ.biUnion (λ a=>(R.p a).support.toFinset)) C
     have h3:=cUl ((L \ C)∪X') (univ.biUnion (λ a=>(R.p a).support.toFinset));have h4:=cUl (L \ C) X'
     have hP:=hPcard (by omega) R.p R.hp;have:#X'<=4:=(cL sS).trans hXt;dsimp only[Umax];omega
    have hVcard:#V_tg<=8*D_:=cBu.trans (by simp only[λ j=>(hT_exp j).2.2.1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact nMr D_ hr'r)
    have hVS:V_tg⊆S:=biUnion_subset.mpr λ j _=>(hT_exp j).1.trans (sS.trans sS)
    have hxBdisj:Disjoint (qs H S' (h9+1) {x}) V_tg:=rD λ z hzx wo=>by
     obtain ⟨j,_,wl⟩:=mB.mp wo;obtain ⟨a1,wg,p1,_,hp1,_⟩:=qB hzx;have kt:a1=x:=pSg (pI wg).1;subst kt
     obtain ⟨a2,ha2,p2,_,hp2,_⟩:=qB (qw H sS _ _ (hT_ball j wl));have z7:a2=w j:=pSg (pI ha2).1;subst z7
     have wc:=qA (mSs _) (hwS' j) (p2.append p1.reverse);rw[wLa,wLr] at wc
     exact pD (jw j) (qu H S' (by dsimp only[l0,h9,n] at hp1 hp2 ⊢;omega) _ wc) (mUl _ hxX')
    have hTdisj:Disjoint (qs H S' h9 (T j0)) (V_tg \ T j0):=rD λ z jv' wr=>by
     obtain ⟨wo,jk'⟩:=pS wr;obtain ⟨j,_,wl⟩:=mB.mp wo
     have h1:=qv H S' h9 (λ u hu=>qw H sS _ _ (hT_ball j0 hu)) jv';rw[<- qy] at h1
     exact pD (j8 j0 j (λ h=>jk' (h.symm ▸ wl))) (qu H S' (by dsimp only[l0];omega) _ h1) (hT5 j wl)
    have hkl:=hq07_gen (by omega) R.p (L \ C) X' V_tg U x hLbig.le ((cL sS).trans hXt) R.hp hUsub hball
    have hxW:x ∉ V_tg∪U:=λ h=>by rcases pU h with hV | hU;exact pD hxBdisj (qu H S' (Nat.zero_le _) _ (rI ⟨mSs x,hX'S' hxX'⟩)) hV;exact (pS hU).2 (mSs x)
    obtain ⟨hAxeq,hAxlb,hkq,hAxS,hVaAx,hUAx⟩:=q19_xball ja (hXS (pS hxX').1) hxW hVS hUS (hmindeg x (hXS (pS hxX').1)) hdbig (lMl _ _) (disjoint_of_subset_left ((qw H hSU' 1 {x}).trans (qu H S' (by omega) {x})) hxBdisj) hkl
    have hBx:#S < 2*#(qs H (S \ (V_tg∪U)) (m_lc+1) {x}):=by
     have ku:Disjoint (qs H (S \ (∅∪U)) h9 (qs H (S \ (V_tg∪U)) 1 {x})) V_tg:=by rw[empty_union,hAxeq,<- qy,add_comm 1 h9];exact disjoint_of_subset_left (qw H hSU' (h9+1) {x}) hxBdisj
     have h:=(hlc _ ∅ V_tg U hAxS (empty_subset _) hVaAx hUAx hAxlb (h0qK _) ku ((by exact_mod_cast hVcard:(#V_tg:O)<=((8*D_:ℕ):O)).trans hrD_le) hkq).2
     simpa only[empty_union,<- qy,add_comm 1 m_lc,m_lc,n] using h
    have hd_le_D_:d<=D_:=by have:=hmindeg (w j0) (pS (hwS' j0)).1;have hlt:dS H S (w j0) < D_:=(by by_contra h;push Not at h;exact (pS (hwS' j0)).2 (rF ⟨(pS (hwS' j0)).1,h⟩));omega
    have hTjS:T j0⊆S:=(hT_exp j0).1.trans (sS.trans sS);have hTjcard:#(T j0)=D_:=(hT_exp j0).2.2.1
    have hBT:#S < 2*#(qs H (S \ (U∪(V_tg \ T j0))) m_lc (T j0)):=by
     have jq':e2*(d:O)/2<=(#(T j0):O):=by rw[hTjcard];have:(d:O)<=(D_:O):=(by exact_mod_cast hd_le_D_);nlinarith only[this,ja,nCn (α:=O) d]
     have kv':(#U:O)<=(#(T j0):O)*qK e1 (e2*(d:O)) (#(T j0):O)/4:=by
      have h2:=q12 (n:=#S) j7 j6 hd15 (by omega) jq' (by exact_mod_cast cL hTjS)
      have h3:=mlL h2 (nCn #(T j0));rw[hTjcard] at h3 ⊢;have h1:(#U:O)<=(Umax:O):=(by exact_mod_cast hUcard);linarith only[h1,h3,hUmax_e1]
     have hUT:U⊆S \ T j0:=λ z hz=>rS ⟨hUS hz,λ hzt=>by
      have jv':=(pS hz).1;rw[hSS'] at jv';have w0:=(hT_exp j0).1 hzt
      rcases pU jv' with h1 | w5;rcases pU h1 with h2 | w4;rcases pU h2 with ko | hzX
      exact (pS (pS w0).1).2 ko;exact pD (jw j0) (hT5 j0 hzt) (mUl _ hzX)
      obtain ⟨a,_,kn⟩:=mB.mp w4;exact hj0 a (R.hT a j0 z (pTf kn) hzt).1.symm;exact (pS w0).2 w5⟩
     have h:=(hlc (T j0) U (V_tg \ T j0) ∅ hTjS hUT (λ z hz=>rS ⟨hVS (pS hz).1,(pS hz).2⟩) (empty_subset _) jq' kv' (by rw[union_empty];exact disjoint_of_subset_left (qw H hSU' h9 (T j0)) hTdisj) ((by exact_mod_cast (cL sS).trans hVcard:(#(V_tg \ T j0):O)<=((8*D_:ℕ):O)).trans hrD_le) (λ _ _=>by simp)).2
     simpa only[union_empty] using h
    obtain ⟨z,hz⟩:=q14 ((qt H _ _ _).trans sS) ((qt H _ _ _).trans sS) hBx hBT
    obtain ⟨jv',wr⟩:=pI hz;obtain ⟨a1,wg,q1,_,hq1l,_⟩:=qB jv';have kt:a1=x:=pSg (pI wg).1;subst kt;obtain ⟨t0,ht0,q2,_,hq2l,_⟩:=qB wr
    have hsub7:S \ (V_tg∪U)⊆S \ (U∪(V_tg \ T j0)):=λ u hu=>rS ⟨(pS hu).1,λ h=>by rcases pU h with hU | hV;exact (pS hu).2 (mUr _ hU);exact (pS hu).2 (mUl _ (pS hV).1)⟩
    let jo:=(q0r q1 (λ u hu=>hsub7 (q0w q1 (pI wg).2 u hu))).append q2.reverse
    obtain ⟨e0,z5,p0,k2,hp0l,ke,jr⟩:=q13 jo (T j0) (pI ht0).1
    have jb':∀ u∈p0.support,u∈S \ (U∪(V_tg \ T j0)):=λ u hu=>q0w jo (hsub7 (pI wg).2) u (ke u hu)
    refine ⟨e0,z5,q0r p0 (λ u hu=>hSU' (rS ⟨(pS (jb' u hu)).1,λ hU=>(pS (jb' u hu)).2 (mUl _ hU)⟩)),q0v _ _ k2,
     by rw[q0t];have:jo.length<=2*m_lc+1:=by dsimp only[jo];rw[wLa,q0t,wLr];omega
        omega,
     λ u hu wy=>by rw[q0s] at hu;by_contra wv;exact (pS (jb' u hu)).2 (mUl _ (rS ⟨by rcases pU wy with hC | hX;exact mUr _ hC;exact mUl _ (mUl _ (mUr _ hX)),rG wv⟩)),
     λ j u hu wx=>by rw[q0s] at hu;by_cases zc:j=j0;subst zc;exact ⟨rfl,jr u hu wx⟩;exact absurd (rS ⟨mB.mpr ⟨j,mUv j,wx⟩,pD (Disjoint.mono (hT5 j) (hT5 j0) (j8 j j0 zc)) wx⟩) (λ h=>(pS (jb' u hu)).2 (mUr _ h)),
     λ a u hu w8=>by rw[q0s] at hu;have wv:u=a1:=by by_contra hne;exact (pS (jb' u hu)).2 (mUl _ (rS ⟨mUl _ (mUr _ (mB.mpr ⟨a,mUv a,rT w8⟩)),rG hne⟩))
                     subst wv;exact ⟨rfl,R.hCX a u w8 (mUr _ hxX')⟩⟩)
   have jl:∀ a:Fin r',∃ E⊆(R.p a).support.toFinset∪T (R.tg a),q0z H S (R.st a) D (5*m) E:=λ a=>by
    let k5:(q3 H S).Walk (R.st a) (R.en a):=q0r (R.p a) (λ z hz=>sS (q0w (R.p a) (hX'S' (R.hst a)) z hz))
    have jo:=q0F (m1:=3*m) k5 (hXS (pS (R.hst a)).1) (by dsimp only[k5];rw[q0t];exact (R.hp a).2) ((hT_exp (R.tg a)).1.trans (sS.trans sS)) (R.hen a) (q11 (hT_exp (R.tg a)) (R.hen a))
    dsimp only[k5] at jo;rw[q0s] at jo
    have kk:D<=#((R.p a).support.toFinset∪T (R.tg a)):=(hD_le_big.trans (Nat.le_self_pow (by omega) D_big)).trans ((hT_exp (R.tg a)).2.2.1 ▸ cL sUr)
    obtain ⟨E,wo,wp⟩:=q0E jo hD1 kk;exact ⟨E,wo,q0B wp (by omega)⟩
   choose ExpL hExpL_sub hExpL_is using jl
   obtain ⟨F_low,ka,jk,kb⟩:=q10 (Forb:=C∪X) (X:=X') R.st ExpL R.hst hRcnt hExpL_is
    (λ a=>rD λ z hz kw=>by
     obtain ⟨zl,z1⟩:=pS hz
     have k2:z∈S':=by rcases pU (hExpL_sub a zl) with z0 | ws;exact q0w (R.p a) (hX'S' (R.hst a)) z (pTf z0);exact sS ((hT_exp (R.tg a)).1 ws)
     have kp:z∈C∪X':=by rcases pU kw with hC | hX;exact mUl _ hC;exact mUr _ (rS ⟨hX,(pS k2).2⟩)
     rcases pU (hExpL_sub a zl) with z0 | ws;exact z1 (mSg.mpr (R.hCX a z (pTf z0) kp))
     rcases pU kp with hC | hX';exact (pS ((hT_exp (R.tg a)).1 ws)).2 hC;exact pD (jw (R.tg a)) (hT5 (R.tg a) ws) (mUl _ hX'))
    (λ a b ww=>rD λ z wc hzb=>by
     obtain ⟨z3,wb⟩:=pS wc;obtain ⟨z2,_⟩:=pS hzb
     rcases pU (hExpL_sub a z3) with zr | zx <;> rcases pU (hExpL_sub b z2) with zq | zw
     . exact wb (mSg.mpr (R.hdisj a b ww z (pTf zr) (pTf zq)).1)
     . exact ww (R.htg (R.hT a (R.tg b) z (pTf zr) zw).1).symm
     . exact ww (R.htg (R.hT b (R.tg a) z (pTf zq) zx).1)
     . exact pD (Disjoint.mono (hT5 (R.tg a)) (hT5 (R.tg b)) (j8 (R.tg a) (R.tg b) (λ h=>ww (R.htg h)))) zx zw)
   let j6':=X∩L;let je:=C∪X∪(X'.biUnion λ x=>univ.biUnion λ j:Fin 2=>F_low x j)
   have hForb_hi:#je<=Cbd+4+8*D_big:=by
    have h1:=cUl (C∪X) (X'.biUnion λ x=>univ.biUnion λ j:Fin 2=>F_low x j);have h2:=cUl C X
    have h3:#(X'.biUnion λ x=>univ.biUnion λ j:Fin 2=>F_low x j)<=8*D_big:=cBu.trans ((sum_le_sum (g:=λ _=>2*D) λ x hx=>cBu.trans (by simp only[λ j=>(ka x hx j).2.2.1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact le_rfl)).trans (by simp only[sum_const,smul_eq_mul];rw[<- Nat.mul_assoc];exact nMm hr'r hD_le_big))
    dsimp only[je];omega
   let jn:Fin (j6'.card*2) ≃ j6' × Fin 2:=(Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
   let js':Fin (j6'.card*2)->V:=λ a=>(jn a).1.1
   obtain ⟨A_hi,h8,jz,jy⟩:=q0Z (j6'.card*2) (D - 1) (λ a=>S.filter (H.Adj (js' a))) je (λ a=>by
    have hdeg:D_<=#(S.filter (H.Adj (js' a))):=(pF (pI (jn a).1.2).2).2
    have z9:j6'.card*2<=8:=by have:=(cL (inter_subset_left (s₁:=X) (s₂:=L))).trans hXt;dsimp only[j6'];omega
    have hm1:j6'.card*2*(D - 1)<=8*D_big:=nMm z9 (by omega);dsimp only[Umax] at hUmax_2r;omega)
   let ke:V->Fin 2->FS V:=λ x j=>if hx:x∈j6' then {x}∪A_hi (jn.symm (⟨x,hx⟩,j)) else ∅
   let F:V->Fin 2->FS V:=λ x j=>if x∈X' then F_low x j else ke x j
   have h6:∀ x (hx:x∈j6') (j:Fin 2),ke x j \ {x}⊆A_hi (jn.symm (⟨x,hx⟩,j)):=λ x hx j z hz=>by
    dsimp only[ke] at hz;rw[dif_pos hx] at hz;obtain ⟨h1,h2⟩:=pS hz;rcases pU h1 with h11 | h12;exact absurd h11 h2;exact h12
   have hmem_hi:∀ {x:V},x∈X->x ∉ X'->x∈j6':=λ hx hx'=>rI ⟨hx,by by_contra h;exact hx' (rS ⟨hx,h⟩)⟩
   exact ⟨F,λ x hx j=>by
     dsimp only[F];split_ifs with hx';exact ka x hx' j
     have hx6:=hmem_hi hx hx';dsimp only[ke];rw[dif_pos hx6];let a:=jn.symm (⟨x,hx6⟩,j)
     have z8:js' a=x:=by simp [js',a]
     have jh:x ∉ A_hi a:=λ h=>(pS (h8 a h)).2 (mUl _ (mUr _ hx))
     refine q0B (m:=1) ⟨uS (sSm (hXS hx)) (λ z hz=>(pF (pS (h8 a hz)).1).1),mUl _ (mSs x),by rw[card_union_of_disjoint (disjoint_singleton_left.mpr jh),card_singleton,jz a];omega,λ z hz=>?_⟩ (by omega)
     have zn:x∈qs H ({x}∪A_hi a) 0 {x}:=rI ⟨mSs x,mUl _ (mSs x)⟩
     rcases pU hz with h1 | h2;rw[pSg h1];exact mUl _ zn
     exact mUr _ ((qo H ({x}∪A_hi a) _ z).mpr ⟨mUr _ h2,λ h=>jh ((pSg (pI h).1) ▸ h2),x,zn,z8 ▸ (pF (pS (h8 a h2)).1).2⟩),
    λ x hx j=>by
     dsimp only[F];split_ifs with hx';exact jk x hx' j
     exact rD λ z hz kw=>(pS (h8 _ (h6 x (hmem_hi hx hx') j hz))).2 (mUl _ kw),
    λ x1 wv j1 x2 wu j2 kr=>by
     dsimp only[F];split_ifs with h1 h2 h2
     . exact kb x1 h1 j1 x2 h2 j2 kr
     . exact rD λ z wd z4=>(pS (h8 _ (h6 x2 (hmem_hi wu h2) j2 z4))).2 (mUr _ (mB.mpr ⟨x1,h1,mB.mpr ⟨j1,mUv j1,(pS wd).1⟩⟩))
     . exact rD λ z wd z4=>(pS (h8 _ (h6 x1 (hmem_hi wv h1) j1 wd))).2 (mUr _ (mB.mpr ⟨x2,h2,mB.mpr ⟨j2,mUv j2,(pS z4).1⟩⟩))
     . exact Disjoint.mono (h6 x1 (hmem_hi wv h1) j1) (h6 x2 (hmem_hi wu h2) j2) (jy _ _ (λ heq=>kr (by have:=jn.symm.injective heq;cases this;rfl)))⟩
lemma q1b {e1 e2:O} (j9:0 < e1) (he11:e1 < 1) (ji:0 < e2) (j7:e2<=1/25) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S W:FS V) (d:ℕ),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->W⊆S->(#W:O)<=e1*(#S:O)/(100*(log (#S:O))^2)->
   let m:=floor (40/e1*(log (#S:O))^3)
   ∃ (v:V) (B:FS V),B⊆S \ W/\(#S:O)/25<=(#B:O)/\q0z H (S \ W) v #B m B:=by
 obtain ⟨d0,hd0,hB⟩:=ev_d0 ((eGe (max (15/e2) (max 1000 (exp 20)))).and (lGe (max 4 (2*e1+1))))
 refine ⟨d0,hd0,λ{V} H S W d hd hdn hexp hWS hWcard=>?_⟩
 have ⟨hxd,_⟩:=hB (d:O) (by exact_mod_cast hd)
 have ⟨hxn,hl⟩:=hB (#S:O) (by exact_mod_cast hd.trans hdn)
 have jm:15/e2<=(d:O):=lT (lMl _ _) hxd
 have j3:(1000:O)<=(#S:O):=lT (lMl _ _) (lT (lMr _ _) hxn)
 have hx20:exp 20<=(#S:O):=lT (lMr _ _) (lT (lMr _ _) hxn)
 have jh:4<=log (#S:O):=lT (lMl _ _) hl
 set n:O:=(#S:O);set m:=floor (40/e1*(log n)^3);set l0:=ceil (30/e1*(log n)^2);set R:=floor (log n);let S':=S \ W
 have hrad_le:(30/e1*(log n)^2+1)*log n<=40/e1*(log n)^3 - 1:=by
  have h10:10<=10/e1:=by rw[lDi j9];linarith only[j9,he11]
  have h3:log n<=(log n)^3:=lT (pow_one _).symm.le (pLr (by linarith only[jh]) (by omega))
  nlinarith only[h10,h3,jh,show (30/e1*(log n)^2+1)*log n=30/e1*(log n)^3+log n by ring,show 40/e1*(log n)^3=30/e1*(log n)^3+10/e1*(log n)^3 by ring]
 have h4R:n/10 < (4:O)^R:=by
  have h7:0 < n:=lL2 (ePp _) hx20
  have hlx:20<=log n:=(lIe h7).mpr hx20
  have j8:(13/10:O) < log 4:=by rw[show (4:O)=2^2 by norm_num,lP];push_cast;linarith only[Real.log_two_gt_d9]
  have hfl:log n - 1 < (R:O):=by linarith only[nL1 (log n)]
  have j5:n < exp ((R:O)*log 4):=by
   conv_lhs=>rw[<- exp_log h7]
   apply exp_lt_exp.mpr
   have hm1:=mul_lt_mul_of_pos_right hfl (by linarith only[j8]:(0:O) < log 4)
   have hm2:=mul_lt_mul_of_pos_left j8 (by linarith only[hlx]:(0:O) < log n - 1)
   linarith only[hlx,hm1,hm2,show (log n - 1)*(13/10)=13/10*log n - 13/10 by ring]
  rw[mul_comm (R:O) (log 4),<- rpow_def_of_pos (by norm_num:(0:O) < 4),rN] at j5;linarith only[j5,h7]
 have hS'_card:n/2<=(#S':O):=by
  have h1:#S'=#S - #W:=by dsimp only[S'];have ha:=cSd S W;rw[Finset.inter_eq_right.mpr hWS] at ha;omega
  have h2:e1*n/(100*(log n)^2)<=n/2:=by rw[div_le_div_iff₀ (by positivity) (by norm_num)];dsimp only[n] at jh j3 ⊢;have h16:(16:O)<=(log (#S:O))^2:=(by nlinarith only[jh]);nlinarith only[h16,he11,j3,j9]
  rw[h1,Nat.cast_sub (cL hWS)];linarith only[hWcard,h2]
 let P:ℕ->Prop:=λ r=>∃ U⊆S',(#U:O)<=1+n/(10*(4:O)^r)/\n/25<=(#(qs H S' (l0*r) U):O)
 have hP0:P 0:=by
  obtain ⟨U0,hU0S',h6⟩:=exists_subset_card_eq (show ceil (n/25)<=#S' by exact_mod_cast (show (ceil (n/25):O)<=(#S':O) by linarith only[ceil_lt_add_one (show (0:O)<=n/25 by positivity),hS'_card,j3]))
  refine ⟨U0,hU0S',by rw[pow_zero,mul_one,h6];linarith only[ceil_lt_add_one (show (0:O)<=n/25 by positivity),j3],
   by simp only[mul_zero];rw[show qs H S' 0 U0=U0 by ext z;simp only[qs,mI,and_iff_left_iff_imp];exact λ h=>hU0S' h,h6];exact nLc _⟩
 let Rs:=(range (R+1)).filter P;have j0:Rs.Nonempty:=⟨0,rF ⟨mem_range.mpr (by omega),hP0⟩⟩
 let r:=Rs.max' j0;have h8:r∈Rs:=max'_mem Rs j0;have h5:r<=R:=Nat.lt_succ_iff.mp (mem_range.mp (pF h8).1)
 obtain ⟨U,hUS',h9,h0⟩:=(pF h8).2
 have hU_le_1:#U<=1:=by
  by_contra j4;push Not at j4
  have hr_lt_R:r < R:=by
   by_contra jn;push Not at jn;rw[le_antisymm h5 jn] at h9
   have hfrac:n/(10*(4:O)^R) < 1:=by rw[div_lt_one (by positivity)];linarith only[h4R]
   have hU2:(2:O)<=(#U:O):=(by exact_mod_cast j4);linarith only[h9,hfrac,hU2]
  -- Step: shrink U by factor 4 while advancing radius by l0
  let A:=qs H S' (l0*r) U;have hAS':A⊆S':=qt H S' (l0*r) U
  have hAlarge:n/2<=(#(qs H S' l0 A):O):=by
   by_contra ju;push Not at ju
   have jn:∀ j,j<=l0->(#A:O)*(1+(j:O)*(e1/(2*(log n)^2)))<=(#(qs H S' j A):O):=λ j=>by
    induction j with
    | zero=>intro _;rw[show qs H S' 0 A=A by ext z;simp only[qs,mI,and_iff_left_iff_imp];exact λ h=>hAS' h];simp
    | succ j ih=>
      intro hj;let Bj:=qs H S' j A;have hBjS':Bj⊆S':=qt H S' j A
      have hBjl:(#Bj:O) < n/2:=lL3 (by exact_mod_cast cL (qu H S' (by omega) A)) ju
      have hABj:(#A:O)<=(#Bj:O):=by exact_mod_cast cL ((show A⊆qs H S' 0 A from λ z hz=>rI ⟨hz,hAS' hz⟩).trans (qu H S' (Nat.zero_le j) A))
      have he2Bj:e2*(d:O)/2<=(#Bj:O):=by have jb:(d:O)<=n:=(by dsimp only[n];exact_mod_cast hdn);nlinarith only[j7,ji,jb,h0,hABj,nCn (α:=O) d]
      have hks:=q12 j9 ji jm (by exact_mod_cast (by linarith only[j3]:(100:O)<=(#S:O))) he2Bj (by exact_mod_cast cL (hBjS'.trans sS))
      have j4':=hexp Bj (hBjS'.trans sS) he2Bj (by exact_mod_cast (by dsimp only[n] at hBjl;linarith only[hBjl]:2*(#Bj:O)<=(#S:O)))
      have j3':(#(qn H S Bj):O)<=(#(qn H S' Bj):O)+(#W:O):=by exact_mod_cast (cL λ z hz=>by obtain ⟨hzS,jt,u,huB,huz⟩:=(qo H S Bj z).mp hz;by_cases k2:z∈W;exact mUr _ k2;exact mUl _ ((qo H S' Bj z).mpr ⟨rS ⟨hzS,k2⟩,jt,u,huB,huz⟩)).trans (cUl _ _)
      have jr:(#W:O)<=(#Bj:O)*(e1/(4*(log n)^2)):=by have:=mlR (h0.trans hABj) (show (0:O)<=e1/(4*(log n)^2) by positivity);linarith only[hWcard,this,show e1*n/(100*(log n)^2)=(n/25)*(e1/(4*(log n)^2)) by ring]
      have je:(#Bj:O)*(e1/(2*(log n)^2))<=(#(qn H S' Bj):O):=by have h1:=mlL hks (nCn #Bj);rw[mul_comm (qK _ _ _)] at j4';linarith only[h1,j4',j3',jr,show (#Bj:O)*(e1/(log n)^2)=(#Bj:O)*(e1/(2*(log n)^2))+2*((#Bj:O)*(e1/(4*(log n)^2))) by ring]
      have jk:(#(qs H S' (j+1) A):O)=(#Bj:O)+(#(qn H S' Bj):O):=by exact_mod_cast qx H S' j A
      have h1:=mlR (ih (by omega)) (show (0:O)<=1+e1/(2*(log n)^2) by positivity)
      have h2:(0:O)<=(#A:O)*((j:O)*(e1/(2*(log n)^2))^2):=by positivity
      push_cast;linarith only[jk,je,h1,h2,show (#A:O)*(1+(j:O)*(e1/(2*(log n)^2)))*(1+e1/(2*(log n)^2))=(#A:O)*(1+((j:O)+1)*(e1/(2*(log n)^2)))+(#A:O)*((j:O)*(e1/(2*(log n)^2))^2) by ring,show (#Bj:O)*(1+e1/(2*(log n)^2))=(#Bj:O)+(#Bj:O)*(e1/(2*(log n)^2)) by ring]
   have h16:(16:O)<=1+(l0:O)*(e1/(2*(log n)^2)):=by have:=mlR (nLc (30/e1*(log n)^2)) (show (0:O)<=e1/(2*(log n)^2) by positivity);have hlogp:0 < log n:=(by linarith only[jh]);have h2:30/e1*(log n)^2*(e1/(2*(log n)^2))=15:=(by field_simp;norm_num);linarith only[this,h2]
   linarith only[jn l0 le_rfl,mLm h0 h16 (by norm_num) (nCn #A),ju,j3]
  let eU:Fin #U ≃ U:=(Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let Uq:Fin 12->FS V:=λ q=>((univ:FS (Fin #U)).filter (λ i=>i.val % 12=q.val)).image (λ i=>(eU i).1)
  have js:U=univ.biUnion Uq:=by ext z;simp only[Uq,mB,mUv,true_and,mem_image,mF];exact ⟨λ hz=>⟨⟨(eU.symm ⟨z,hz⟩).val % 12,mod_lt _ (by omega)⟩,eU.symm ⟨z,hz⟩,rfl,by simp⟩,by rintro ⟨_,i,_,rfl⟩;exact (eU i).2⟩
  have hUq_le:∀ q,#(Uq q)<=1+(#U - 1)/12:=λ q=>card_image_le.trans (by
   let f:{i:Fin #U // i.val % 12=q.val}->Fin (1+(#U - 1)/12):=λ i=>⟨i.1.val/12,by have:=i.1.isLt;omega⟩
   have hf:Injective f:=λ a b hab=>Subtype.ext (Fin.ext (by have hdiv:a.1.val/12=b.1.val/12:=congrArg Fin.val hab;have hmod:=a.2.trans b.2.symm;omega))
   simpa only[Fintype.card_subtype,Fintype.card_fin] using Fintype.card_le_of_injective f hf)
  have hsum:n/2<=∑ q:Fin 12,(#(qs H S' (l0*(r+1)) (Uq q)):O):=by
   have h1:#(qs H S' (l0*(r+1)) U)<=∑ q:Fin 12,#(qs H S' (l0*(r+1)) (Uq q)):=by (conv_lhs=>rw[js]);rw[qz];exact cBu
   rw[show qs H S' (l0*(r+1)) U=qs H S' l0 A by dsimp only[A];rw[mul_add,mul_one,qy]] at h1;exact hAlarge.trans (by exact_mod_cast h1)
  have ⟨q,hq⟩:∃ q:Fin 12,n/25<=(#(qs H S' (l0*(r+1)) (Uq q)):O):=by
   by_contra jq;push Not at jq;have h8:=Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (λ q _=>jq q)
   simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h8;linarith only[hsum,h8,j3]
  have hUq_sz:(#(Uq q):O)<=1+n/(10*(4:O)^(r+1)):=by
   have h1:(#(Uq q):O)<=1+(((#U - 1)/12:ℕ):O):=by exact_mod_cast hUq_le q
   have h2:12*(((#U - 1)/12:ℕ):O)<=((#U - 1:ℕ):O):=by exact_mod_cast Nat.mul_div_le (#U - 1) 12
   have h3:((#U - 1:ℕ):O)=(#U:O) - 1:=by rw[Nat.cast_sub (by omega),Nat.cast_one]
   have h4:(n/(10*(4:O)^r))/12<=n/(10*(4:O)^(r+1)):=by rw[pow_succ,div_div,show 10*(4:O)^r*12=3*(10*((4:O)^r*4)) by ring];exact dLl (by positivity) (by positivity) (by nlinarith [pow_pos (by norm_num:(0:O) < 4) r])
   linarith only[h1,h2,h3,h4,h9]
  have:=le_max' Rs (r+1) (rF ⟨mem_range.mpr (by omega),Uq q,λ z hz=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hz;exact hUS' (eU i).2,hUq_sz,hq⟩);omega
 have jk:U.Nonempty:=by
  by_contra j6;rw[not_nonempty_iff_eq_empty] at j6
  have jj:∀ k,qs H S' k ∅=∅:=λ k=>by induction k with | zero=>simp [qs] | succ k ih=>simp only[qs,ih,empty_union];ext z;simp [qo]
  rw[j6,jj,card_empty,Nat.cast_zero] at h0;linarith only[h0,j3]
 obtain ⟨v,jd⟩:=jk
 rw[Finset.eq_singleton_iff_unique_mem.mpr ⟨jd,λ u hu=>by by_contra huv;have:=one_lt_card.mpr ⟨u,hu,v,jd,huv⟩;omega⟩] at h0
 have jf:l0*r<=m:=by
  have h1:(l0:O)<=30/e1*(log n)^2+1:=(ceil_lt_add_one (by positivity)).le
  have h2:(r:O)<=log n:=(by exact_mod_cast h5:(r:O)<=(R:O)).trans (nFl (by linarith only[jh]))
  exact_mod_cast (show ((l0*r:ℕ):O)<=(m:O) by push_cast;linarith only[mLm h1 h2 (nCn r) (by positivity),hrad_le,nL1 (40/e1*(log n)^3)])
 exact ⟨v,qs H S' (l0*r) {v},qt H S' _ _,h0,q0B (q0D H S' (l0*r) (hUS' jd)) jf⟩
set_option maxHeartbeats 400000 in
lemma boost2 {e1 e2:O} (he10:0 < e1) (he11:e1 < 1) (he20:0 < e2) (he21:e2<=1/25) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S A:FS V) (d D m:ℕ) (v1 v2:V) (F1 F2:FS V),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->(∀ u∈S,d<=dS H S u) ->
   (log (#S:O))^10<=(D:O)->(D:O)<=(#S:O)/(log (#S:O))^10 ->
   100/e1*(log (#S:O))^3<=(m:O)->(m:O)<=1000/e1*(log (#S:O))^3 ->
   A⊆S->(#A:O)<=(D:O)/(log (#S:O))^3 ->
   q0z H (S \ A) v1 D m F1->q0z H (S \ A) v2 D m F2->Disjoint F1 F2 ->
   ∃ F1' F2':FS V,q0z H (S \ A) v1 (#S/(m^2)) (3*m) F1'/\q0z H (S \ A) v2 (#S/(m^2)) (3*m) F2'/\Disjoint F1' F2':=by
 have he2lt:e2 < 1:=by linarith
 obtain ⟨d1,hd1_100,hball0⟩:=q1b he10 he11 he20 he21;obtain ⟨d2,_,hnc0⟩:=q0g he10 he11 he20 he2lt
 let C:O:=1000/e1
 obtain ⟨d3,_,hB0⟩:=ev_d0 ((eGe 1000).and <| (lGe (max 4 (max C (max (10*(C+1)*(2*C+1)) (2*C^2+1))))).and (q01 (C:=25) 10 (β:=1) (by norm_num)))
 refine ⟨max (max d1 d2) d3,lT (lT hd1_100 (lMl _ _)) (lMl _ _),
  λ{V} H S A d D m v1 v2 F1 F2 hd hdn hexp hmindeg hDlb hDub hmlb hmub hAS hAcard hF1 hF2 hF12=>?_⟩
 have hd1:d1<=d:=lT (lMl _ _) (lT (lMl _ _) hd);have hd2:d2<=d:=lT (lMr _ _) (lT (lMl _ _) hd)
 set n:O:=(#S:O);set sz:=#S/(m^2);set m0:=floor (40/e1*(log n)^3);set N:=4*m+4
 obtain ⟨hn1000,hl,hlog10⟩:=hB0 n (by dsimp only[n];exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 rw[r1] at hlog10
 have hln4:4<=log n:=lT (lMl _ _) hl
 have h1000:C<=log n:=lT (lMl _ _) (lT (lMr _ _) hl)
 have hC1:10*(C+1)*(2*C+1)<=log n:=lT (lMl _ _) (lT (lMr _ _) (lT (lMr _ _) hl))
 have hC2:2*C^2+1<=log n:=lT (lMr _ _) (lT (lMr _ _) (lT (lMr _ _) hl))
 have hl1:1<=log n:=by linarith only[hln4]
 have hl3:(1:O)<=(log n)^3:=oLp hl1
 have hC1000:1000<=C:=by dsimp only[C];rw[lDi he10];linarith only[he10,he11]
 have hm_ge13:13<=m:=by exact_mod_cast (show (13:O)<=(m:O) by have:100<=100/e1:=(by rw[lDi he10];linarith only[he10,he11]);nlinarith only[this,hl3,hmlb])
 have hD1:1<=D:=by exact_mod_cast (oLp hl1:(1:O)<=(log n)^10).trans hDlb
 have h2D:2*D<=sz:=by
  have hm2:(m:O)^2<=(log n)^10/2:=(pLl (nCn m) hmub 2).trans (by
   rw[mul_pow,<- pow_mul]
   have h1:=mlR (lT (by linarith only[hC2]:2*C^2<=log n) (lT (pow_one _).symm.le (pLr hl1 (by omega:1<=4)))) (show (0:O)<=(log n)^6 by positivity)
   dsimp only[C] at h1;linarith only[h1,show (log n)^4*(log n)^6=(log n)^10 by ring])
  have h1:(2*D:O)*((m:O)^2)<=n:=by have:=mLm hDub hm2 (by positivity) (by positivity);have hEq:n/(log n)^10*((log n)^10/2)=n/2:=(by field_simp);linarith only[this,hEq]
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by dsimp only[n] at h1;exact_mod_cast h1)
 have hsz1:1<=sz:=by omega
 have hsz25:(sz:O)<=n/25:=by
  have h1:(sz:O)*((m:O)^2)<=n:=by dsimp only[n,sz];exact_mod_cast Nat.div_mul_le_self #S (m^2)
  have h25:(25:O)<=(m:O)^2:=by have:(5:O)<=(m:O):=(by exact_mod_cast (show 5<=m by omega));nlinarith only[this]
  nlinarith only[h1,h25,nCn (α:=O) sz]
 have hm0_le:3*m0<=2*m:=by
  have hf:=nFl (show (0:O)<=40/e1*(log n)^3 by positivity);have hnn:0<=(log n)^3/e1:=by positivity
  exact_mod_cast (show ((3*m0:ℕ):O)<=(2*m:O) by push_cast;linarith only[hmlb,hf,hnn,show 40/e1*(log n)^3=40*((log n)^3/e1) by ring,show 100/e1*(log n)^3=100*((log n)^3/e1) by ring])
 have hNsz:((N*sz:ℕ):O)<=e1*n/(10*(log n)^3):=by
  have h1:(sz:O)<=n/((m:O)^2):=by rw[lDi (by positivity)];dsimp only[n,sz];exact_mod_cast Nat.div_mul_le_self #S (m^2)
  have h2:(N:O)<=5*(m:O):=by dsimp only[N];push_cast;have:(13:O)<=(m:O):=(by exact_mod_cast hm_ge13);linarith only[this]
  have h3:(N:O)*(sz:O)<=5*n/(m:O):=by have:=mLm h2 h1 (nCn sz) (by positivity);have hEq:5*(m:O)*(n/(m:O)^2)=5*n/(m:O):=(by field_simp);linarith only[this,hEq]
  have h4:5*n/(m:O)<=e1*n/(10*(log n)^3):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)];have:=mlL hmlb (show (0:O)<=e1*n by positivity)
   have hEq:e1*n*(100/e1*(log n)^3)=100*n*(log n)^3:=(by field_simp);have hnn:(0:O)<=n*(log n)^3:=(by positivity);linarith only[this,hEq,hnn]
  push_cast;linarith only[h3,h4]
 have hNlen:((N*(m+m0+1):ℕ):O)<=(log n)^7:=by
  have h1:(N:O)<=4*(C+1)*(log n)^3:=by dsimp only[N,C];push_cast;nlinarith only[hmub,hl3]
  have h2:(m:O)+(m0:O)+1<=(2*C+1)*(log n)^3:=by have:(m0:O)<=(m:O):=(by exact_mod_cast (by omega:m0<=m));dsimp only[C];nlinarith only[hmub,this,hl3]
  have h3:=mLm h1 h2 (by positivity) (by positivity)
  have h4:=mlR (show 4*(C+1)*(2*C+1)<=log n by nlinarith only[hC1,show (0:O)<=C+1 by positivity,show (0:O)<=2*C+1 by positivity]) (show (0:O)<=(log n)^6 by positivity)
  push_cast;linarith only[h3,h4,show 4*(C+1)*(log n)^3*((2*C+1)*(log n)^3)=(4*(C+1)*(2*C+1))*(log n)^6 by ring,show log n*(log n)^6=(log n)^7 by ring]
 have hW1_bd:(#A:O)+((N*(m+m0+1):ℕ):O)<=(2:O)*(D:O)/(log n)^3:=by
  have h1:(log n)^7<=(D:O)/(log n)^3:=by rw[lDi (by positivity)];linarith only[hDlb,show (log n)^7*(log n)^3=(log n)^10 by ring]
  linarith only[hAcard,hNlen,h1,show (2:O)*(D:O)/(log n)^3=(D:O)/(log n)^3+(D:O)/(log n)^3 by ring]
 have hW_bd:4*n/(log n)^10+e1*n/(10*(log n)^3)<=e1*n/(100*(log n)^2):=by
  have h1:4*n/(log n)^10<=e1*n/(200*(log n)^2):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   have he1l:1000<=e1*log n:=by have:=mlL h1000 he10.le;dsimp only[C] at this;rwa[mul_div_cancel₀ _ he10.ne'] at this
   have h7:log n<=(log n)^7:=lT (pow_one _).symm.le (pLr hl1 (by omega))
   have h8:800<=e1*(log n)^8:=by nlinarith only[he1l,h7,hln4,he10,show (log n)^8=log n*(log n)^7 by ring]
   have hm:=mlL h8 (show (0:O)<=n*(log n)^2 by positivity)
   linarith only[hm,show 4*n*(200*(log n)^2)=n*(log n)^2*800 by ring,show e1*n*(log n)^10=n*(log n)^2*(e1*(log n)^8) by ring]
  have h2:e1*n/(10*(log n)^3)<=e1*n/(200*(log n)^2):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   have hm:=mlL (show 200*(log n)^2<=log n*(10*(log n)^2) by nlinarith only[h1000,hC1000,show (0:O)<=(log n)^2 by positivity]) (show (0:O)<=e1*n by positivity)
   linarith only[hm,show e1*n*(200*(log n)^2)=e1*n*(200*(log n)^2) by ring,show e1*n*(10*(log n)^3)=e1*n*(log n*(10*(log n)^2)) by ring]
  linarith only[h1,h2,show e1*n/(200*(log n)^2)+e1*n/(200*(log n)^2)=e1*n/(100*(log n)^2) by ring]
 have hA_le_D:(#A:O)<=(D:O):=hAcard.trans (dLs (nCn D) hl3)
 have hWball_bd:(#A:O)+((N*(m+m0+1):ℕ):O)+(D:O)+((N*sz:ℕ):O)<=e1*n/(100*(log n)^2):=by
  have hN_le_D:((N*(m+m0+1):ℕ):O)<=(D:O):=hNlen.trans ((pLr hl1 (by omega:7<=10)).trans hDlb)
  have h4D:4*(D:O)<=4*n/(log n)^10:=by have:=mlL hDub (by norm_num:(0:O)<=4);linarith only[this,show 4*(n/(log n)^10)=4*n/(log n)^10 by ring]
  linarith only[hA_le_D,hN_le_D,h4D,hNsz,hW_bd]
 have hball:=λ W hWS hWc=>hball0 H S W d hd1 hdn hexp hWS hWc
 have hnc:∀ A_nc B_nc Wq:FS V,∀ x:O,A_nc⊆S->B_nc⊆S->Wq⊆S \ (A_nc∪B_nc)->1<=x->x<=(#A_nc:O)->x<=(#B_nc:O)->(#Wq:O)*(log n)^3<=10*x->
   ∃ (a0 b0:V) (_:a0∈A_nc) (_:b0∈B_nc) (p:(q3 H (S \ Wq)).Walk a0 b0),p.IsPath/\p.length<=m0/\(∀ w∈p.support,w∈A_nc->w=a0)/\(∀ w∈p.support,w∈B_nc->w=b0):=
  λ A_nc B_nc Wq x hA' hB' hW' hx1 hxA hxB hWbd=>by
   obtain ⟨a0,b0,ha0,hb0,p,hp,hpl,hpa,hpb⟩:=hnc0 H S A_nc B_nc Wq d x hd2 hdn hexp (λ v hv=>(nSl d 1).trans (hmindeg v hv)) hA' hB' hW' hx1 hxA hxB hWbd
   exact ⟨a0,b0,ha0,hb0,p,hp,nLf hpl,hpa,hpb⟩
 let W0:=A∪(F1∪F2)
 have hW0S:W0⊆S:=uS hAS (uS (hF1.1.trans sS) (hF2.1.trans sS))
 have hW0c:(#W0:O)<=3*(D:O):=by
  have h1:#W0<=#A+D+D:=by have:=cUl A (F1∪F2);have:=cUl F1 F2;rw[hF1.2.2.1,hF2.2.2.1] at *;dsimp only[W0];omega
  have hR:(#W0:O)<=(#A:O)+(D:O)+(D:O):=(by exact_mod_cast h1);linarith only[hR,hA_le_D]
 have hBalls:∀ t,t<=N->∃ (cB:Fin t->V) (B:Fin t->FS V),(∀ k,q0z H (S \ W0) (cB k) sz m0 (B k))/\(∀ k1 k2,k1≠k2->Disjoint (B k1) (B k2)):=λ t=>by
  induction t with
  | zero=>exact λ _=>⟨Fin.elim0,Fin.elim0,λ k=>k.elim0,λ k=>k.elim0⟩
  | succ t ih=>
    intro ht;obtain ⟨cB,B,hBz,hBd⟩:=ih (by omega);let Wt:=W0∪univ.biUnion B
    have hWtc:(#Wt:O)<=e1*n/(100*(log n)^2):=by
     have h1:#(univ.biUnion B)<=N*sz:=cBu.trans (by simp only[λ k=>(hBz k).2.2.1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact nMr sz (by omega))
     have h2:(#Wt:O)<=(#W0:O)+((N*sz:ℕ):O):=by exact_mod_cast (cUl W0 (univ.biUnion B)).trans (Nat.add_le_add_left h1 _)
     have h3:3*(D:O)<=4*n/(log n)^10:=by have:=mlL hDub (by norm_num:(0:O)<=3);have hnn:(0:O)<=n/(log n)^10:=(by positivity);linarith only[this,hnn,show 3*(n/(log n)^10)=3*n/(log n)^10 by ring,show 4*n/(log n)^10=4*(n/(log n)^10) by ring]
     linarith only[h2,hW0c,h3,hNsz,hW_bd]
    obtain ⟨v0,B0,hB0sub,hB0c,hB0z⟩:=hball Wt (uS hW0S (biUnion_subset.mpr λ k _=>(hBz k).1.trans sS)) hWtc
    obtain ⟨Bk,hBksub,hBkz⟩:=q0E hB0z hsz1 (by exact_mod_cast hsz25.trans hB0c)
    refine ⟨Fin.snoc cB v0,Fin.snoc B Bk,λ k=>lastCases (by simpa using q0A hBkz (sSs sR sUl)) (λ j=>by simpa using hBz j) k,λ k1 k2 hne=>?_⟩
    revert hne;refine lastCases ?_ ?_ k1 <;> refine lastCases ?_ ?_ k2
    . exact λ h=>absurd rfl h
    . exact λ j _=>by simp only[snoc_last,snoc_castSucc];exact rD λ z hz1 hz2=>(pS (hB0sub (hBksub hz1))).2 (mUr _ (mB.mpr ⟨j,mUv j,hz2⟩))
    . exact λ j _=>by simp only[snoc_last,snoc_castSucc];exact dR.mpr λ z hz1 hz2=>(pS (hB0sub (hBksub hz1))).2 (mUr _ (mB.mpr ⟨j,mUv j,hz2⟩))
    . exact λ j1 j2 hne'=>by simp only[snoc_castSucc];exact hBd _ _ (λ h=>hne' (congrArg Fin.castSucc h))
 obtain ⟨cB,B,hB,hBdisj⟩:=hBalls N le_rfl
 have hPaths:∀ q (hq:q<=N),∃ (a b:Fin q->V) (R:∀ k:Fin q,(q3 H (S \ A)).Walk (a k) (b k)),
   (∀ k,a k∈F1∪F2)/\(∀ k,b k∈B ⟨k.val,by omega⟩)/\(∀ k,(R k).length<=m0)/\(∀ k,∀ w∈(R k).support,w∈F1∪F2->w=a k):=λ q=>by
  induction q with
  | zero=>exact λ _=>⟨Fin.elim0,Fin.elim0,λ k=>k.elim0,λ k=>k.elim0,λ k=>k.elim0,λ k=>k.elim0,λ k=>k.elim0⟩
  | succ q ih=>
    intro hq;obtain ⟨a,b,R,ha,hb,hRl,hRhit⟩:=ih (by omega);let kq:Fin N:=⟨q,by omega⟩
    let Wq:=A∪univ.biUnion (λ j:Fin q=>(R j).support.toFinset)
    have hWqS:Wq⊆S:=uS hAS (biUnion_subset.mpr λ j _ z hz=>sS (q0w (R j) (by rcases pU (ha j) with h1 | h2;exact hF1.1 h1;exact hF2.1 h2) z (pTf hz)))
    have hWqc:#Wq<=#A+N*(m+m0+1):=by
     have h1:#(univ.biUnion (λ j:Fin q=>(R j).support.toFinset))<=q*(m+m0+1):=cBu.trans ((sum_le_sum (g:=λ _=>m+m0+1) λ j _=>(q0y _).trans (by have:=hRl j;omega)).trans (by simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul];exact le_rfl))
     exact (cUl _ _).trans (Nat.add_le_add_left (h1.trans (nMr _ (by omega))) _)
    have hWqleD:#Wq<=D:=by
     have h1:(#Wq:O)<=(2:O)*(D:O)/(log n)^3:=(show (#Wq:O)<=(#A:O)+((N*(m+m0+1):ℕ):O) by exact_mod_cast hWqc).trans hW1_bd
     have h2:(2:O)/(log n)^3<=1:=by rw[dLi (by positivity)];have h64:(64:O)<=(log n)^3:=(by calc (64:O)=4^3:=by norm_num
      _<=(log n)^3:=pLl (by norm_num) hln4 3);linarith only[h64]
     have h3:(#Wq:O)<=(D:O):=h1.trans (by rw[show (2:O)*(D:O)/(log n)^3=(D:O)*(2/(log n)^3) by ring];exact mul_le_of_le_one_right (nCn D) h2)
     exact_mod_cast h3
    let Anc:=(F1∪F2) \ Wq;let Bnc:=B kq \ Wq
    have hAnc:D<=#Anc:=by have:=card_union_of_disjoint hF12;rw[hF1.2.2.1,hF2.2.2.1] at this;have:=cSd (F1∪F2) Wq;have:=cL (inter_subset_right (s₁:=F1∪F2) (s₂:=Wq));dsimp only[Anc];omega
    have hBnc:D<=#Bnc:=by have:=(hB kq).2.2.1;have:=cSd (B kq) Wq;have:=cL (inter_subset_right (s₁:=B kq) (s₂:=Wq));dsimp only[Bnc];omega
    have hWqR:(#Wq:O)*(log n)^3<=10*(D:O):=by have h1:=(lDi (by positivity:(0:O) < (log n)^3)).mp ((show (#Wq:O)<=(#A:O)+((N*(m+m0+1):ℕ):O) by exact_mod_cast hWqc).trans hW1_bd);linarith only[h1,nCn (α:=O) D]
    obtain ⟨aq,bq,haq,hbq,Rq,_,hRql,hRqa,_⟩:=hnc Anc Bnc Wq (D:O) (sS.trans (uS (hF1.1.trans sS) (hF2.1.trans sS)))
     (sS.trans ((hB kq).1.trans sS)) (λ z hz=>rS ⟨hWqS hz,λ h=>by rcases pU h with h1 | h2;exact (pS h1).2 hz;exact (pS h2).2 hz⟩)
     (by exact_mod_cast hD1) (by exact_mod_cast hAnc) (by exact_mod_cast hBnc) hWqR
    have hRqW:=q0w Rq (rS ⟨sS (by rcases pU (pS haq).1 with h1 | h2;exact hF1.1 h1;exact hF2.1 h2),(pS haq).2⟩)
    let Rq':(q3 H (S \ A)).Walk aq bq:=q0r Rq (λ w hw=>rS ⟨(pS (hRqW w hw)).1,λ hA=>(pS (hRqW w hw)).2 (mUl _ hA)⟩)
    refine ⟨Fin.snoc a aq,Fin.snoc b bq,lastCases (Rq'.copy (by simp) (by simp)) (λ j=>(R j).copy (by simp) (by simp)),
     λ k=>lastCases (by simpa using (pS haq).1) (λ j=>by simpa using ha j) k,
     λ k=>lastCases (by simpa using (pS hbq).1) (λ j=>by simpa using hb j) k,
     λ k=>lastCases (by simp [Rq',q0t,hRql]) (λ j=>by simp [hRl j]) k,
     λ k=>lastCases (λ w hw hwF=>by simp only[Fin.lastCases_last,Walk.support_copy] at hw;rw[q0s] at hw;rw[snoc_last];exact hRqa w hw (rS ⟨hwF,(pS (hRqW w hw)).2⟩))
      (λ j w hw hwF=>by simp only[Fin.lastCases_castSucc,snoc_castSucc,Walk.support_copy] at hw ⊢;exact hRhit j w hw hwF) k⟩
 obtain ⟨a,b,R,ha,hb,hRl,hRhit⟩:=hPaths N le_rfl
 have haux:∀ (u1 u2:V) (G1 G2:FS V) (I:FS (Fin N)),
   2*m+2<=#I->q0z H (S \ A) u1 D m G1->q0z H (S \ A) u2 D m G2->Disjoint G1 G2->
   (∀ k,q0z H (S \ (A∪(G1∪G2))) (cB k) sz m0 (B k))->
   (∀ k∈I,a k∈G1)->(∀ k∈I,∀ w∈(R k).support,w ∉ G2)->
   ∃ F1' F2':FS V,q0z H (S \ A) u1 sz (3*m) F1'/\q0z H (S \ A) u2 sz (3*m) F2'/\Disjoint F1' F2':=by
  intro u1 u2 G1 G2 I hI hG1 hG2 hG12 hBG ha1 hRG2
  have hP1:∀ k∈I,∃ P:(q3 H (S \ A)).Walk u1 (b k),P.length<=m+m0/\Disjoint P.support.toFinset G2:=λ k hk=>by
   obtain ⟨S1,_,hS1l⟩:=q0C hG1 (ha1 k hk)
   let P:=(q0r S1 (λ w hw=>hG1.1 (q0w S1 hG1.2.1 w hw))).append (R k)
   refine ⟨P,by dsimp only[P];rw[wLa,q0t];have:=hRl k;omega,rD λ w hwP hwG2=>by dsimp only[P] at hwP;rw[mT,wSa,q0s] at hwP;rcases hwP with h1 | h2;exact pD hG12 (q0w S1 hG1.2.1 w h1) hwG2;exact hRG2 k hk w h2 hwG2⟩
  choose P hPlen hPG2 using hP1
  let W1:=A∪I.biUnion (λ k=>if hk:k∈I then (P k hk).support.toFinset else ∅)
  have hW1S:W1⊆S:=uS hAS (biUnion_subset.mpr λ k hk=>by rw[dif_pos hk];exact λ z hz=>sS (q0w (P k hk) (hG1.1 hG1.2.1) z (pTf hz)))
  have hW1G2:Disjoint W1 G2:=rD λ z hzW hzG2=>by rcases pU hzW with hzA | hzP;exact (pS (hG2.1 hzG2)).2 hzA;obtain ⟨k,hk,hzk⟩:=mB.mp hzP;rw[dif_pos hk] at hzk;exact pD (hPG2 k hk) hzk hzG2
  have hIN:#I<=N:=(cL (subset_univ _)).trans (by simp)
  have hW1c:#W1<=#A+N*(m+m0+1):=by
   have h1:#(I.biUnion (λ k=>if hk:k∈I then (P k hk).support.toFinset else ∅))<=#I*(m+m0+1):=cBu.trans ((sum_le_sum (g:=λ _=>m+m0+1) λ k hk=>by rw[dif_pos hk];exact (q0y _).trans (by have:=hPlen k hk;omega)).trans (by simp only[sum_const,smul_eq_mul];exact le_rfl))
   exact (cUl _ _).trans (Nat.add_le_add_left (h1.trans (nMr _ hIN)) _)
  let Wb:=W1∪G2∪I.biUnion B
  have hWbc:(#Wb:O)<=e1*n/(100*(log n)^2):=by
   have hBI:#(I.biUnion B)<=N*sz:=cBu.trans (by simp only[λ k=>(hBG k).2.2.1,sum_const,smul_eq_mul];exact nMr _ hIN)
   have htot:#Wb<=#A+N*(m+m0+1)+D+N*sz:=by have:=cUl (W1∪G2) (I.biUnion B);have:=cUl W1 G2;rw[hG2.2.2.1] at *;dsimp only[Wb];omega
   exact (show (#Wb:O)<=(#A:O)+((N*(m+m0+1):ℕ):O)+(D:O)+((N*sz:ℕ):O) by exact_mod_cast htot).trans hWball_bd
  obtain ⟨c0,B0',hB0'sub,hB0'c,hB0'z⟩:=hball Wb (uS (uS hW1S (hG2.1.trans sS)) (biUnion_subset.mpr λ k _=>(hBG k).1.trans sS)) hWbc
  obtain ⟨B0,hB0sub,hB0z⟩:=q0E hB0'z hsz1 (by exact_mod_cast hsz25.trans hB0'c)
  have hB0W:B0⊆S \ Wb:=hB0sub.trans hB0'sub
  have hW1R:(#W1:O)*(log n)^3<=10*(D:O):=by have:=(lDi (by positivity:(0:O) < (log n)^3)).mp ((show (#W1:O)<=(#A:O)+((N*(m+m0+1):ℕ):O) by exact_mod_cast hW1c).trans hW1_bd);linarith only[this,nCn (α:=O) D]
  obtain ⟨a0,b0,ha0,hb0,Q0,_,hQ0m,_,_⟩:=hnc G2 B0 W1 (D:O) (hG2.1.trans sS) (hB0W.trans sS)
   (λ z hz=>rS ⟨hW1S hz,λ h=>by rcases pU h with h1 | h2;exact pD hW1G2 hz h1;exact (pS (hB0W h2)).2 (mUl _ (mUl _ hz))⟩)
   (by exact_mod_cast hD1) (by rw[hG2.2.2.1]) (by rw[hB0z.2.2.1];exact_mod_cast (by omega:D<=sz)) hW1R
  obtain ⟨S2,_,hS2l⟩:=q0C hG2 ha0
  have hQ0W:=q0w Q0 (rS ⟨sS (hG2.1 ha0),λ h=>pD hW1G2 h ha0⟩)
  let P2:=(q0r S2 (λ w hw=>hG2.1 (q0w S2 hG2.2.1 w hw))).append (q0r Q0 (λ w hw=>rS ⟨(pS (hQ0W w hw)).1,λ hA=>(pS (hQ0W w hw)).2 (mUl _ hA)⟩))
  have hP2W1:Disjoint P2.support.toFinset W1:=rD λ w hwP2 hwW1=>by
   dsimp only[P2] at hwP2;rw[mT,wSa,q0s,q0s] at hwP2;rcases hwP2 with h1 | h2;exact pD hW1G2 hwW1 (q0w S2 hG2.2.1 w h1);exact (pS (hQ0W w h2)).2 hwW1
  have hP2l:P2.length<=m+m0:=by dsimp only[P2];rw[wLa,q0t,q0t];omega
  have hEx:∃ k∈I,Disjoint P2.support.toFinset (B k):=by
   by_contra hall;push Not at hall
   have hne:∀ k∈I,(P2.support.toFinset∩B k).Nonempty:=λ k hk=>by obtain ⟨w,h1,h2⟩:=Finset.not_disjoint_iff.mp (hall k hk);exact ⟨w,rI ⟨h1,h2⟩⟩
   let f:Fin N->V:=λ k=>if hk:k∈I then (hne k hk).choose else u1
   have hfinj:Set.InjOn f I:=λ k1 hk1 k2 hk2 heq=>by
    by_contra hne12;have hk1':k1∈I:=hk1;have hk2':k2∈I:=hk2
    simp only[f,dif_pos hk1',dif_pos hk2'] at heq
    exact pD (hBdisj k1 k2 hne12) (pI (hne k1 hk1').choose_spec).2 (heq ▸ (pI (hne k2 hk2').choose_spec).2)
   have hcard:#I<=#(P2.support.toFinset):=(card_image_of_injOn hfinj).symm.le.trans (cL (image_subset_iff.mpr λ k hk=>by dsimp only[f];rw[dif_pos hk];exact (pI (hne k hk).choose_spec).1))
   have:=q0y P2;omega
  obtain ⟨ks,hksI,hP2Bks⟩:=hEx
  obtain ⟨F1',hF1'sub,hF1'z⟩:=q0E (q0F (P ks hksI) (hG1.1 hG1.2.1) (hPlen ks hksI) ((hBG ks).1.trans (sSs sR sUl)) (hb ks) (q11 (hBG ks) (hb ks))) hsz1 (by rw[<- (hBG ks).2.2.1];exact cL sUr)
  obtain ⟨F2',hF2'sub,hF2'z⟩:=q0E (q0F P2 (hG2.1 hG2.2.1) hP2l (hB0W.trans (sSs sR (sUl.trans (sUl.trans sUl)))) hb0 (q11 hB0z hb0)) hsz1 (by rw[<- hB0z.2.2.1];exact cL sUr)
  refine ⟨F1',F2',q0B hF1'z (by dsimp only[m0,n] at hm0_le ⊢;omega),q0B hF2'z (by dsimp only[m0,n] at hm0_le ⊢;omega),Disjoint.mono hF1'sub hF2'sub (rD λ z hz1 hz2=>?_)⟩
  rcases pU hz1 with h1P | h1B <;> rcases pU hz2 with h2P | h2B
  . exact pD hP2W1 h2P (mUr _ (mB.mpr ⟨ks,hksI,by rwa[dif_pos hksI]⟩))
  . exact (pS (hB0W h2B)).2 (mUl _ (mUl _ (mUr _ (mB.mpr ⟨ks,hksI,by rwa[dif_pos hksI]⟩))))
  . exact pD hP2Bks h2P h1B
  . exact (pS (hB0W h2B)).2 (mUr _ (mB.mpr ⟨ks,hksI,h1B⟩))
 let I1:=(univ:FS (Fin N)).filter (λ k=>a k∈F1);let I2:=(univ:FS (Fin N)).filter (λ k=>a k∈F2)
 have hI12:N<=#I1+#I2:=by
  have hu:(univ:FS (Fin N))⊆I1∪I2:=λ k _=>by rcases pU (ha k) with h1 | h2;exact mUl _ (rF ⟨mUv k,h1⟩);exact mUr _ (rF ⟨mUv k,h2⟩)
  have h1:=cL hu;have h2:=cUl I1 I2;simp at h1;omega
 by_cases h1:2*m+2<=#I1
 . exact haux v1 v2 F1 F2 I1 h1 hF1 hF2 hF12 hB (λ k hk=>(pF hk).2) (λ k hk w hw hwF2=>pD hF12 (pF hk).2 (hRhit k w hw (mUr _ hwF2) ▸ hwF2))
 . obtain ⟨F2',F1',h2',h1',hd'⟩:=haux v2 v1 F2 F1 I2 (by dsimp only[N] at hI12;omega) hF2 hF1 hF12.symm (λ k=>by simpa only[union_comm F2 F1] using hB k) (λ k hk=>(pF hk).2) (λ k hk w hw hwF1=>pD hF12 hwF1 (hRhit k w hw (mUl _ hwF1) ▸ (pF hk).2))
   exact ⟨F1',F2',h1',h2',hd'.symm⟩
lemma q1f {e1 e2:O} (kh:0 < e1) (wc:e1 < 1) (wb:0 < e2) (w1:e2<=1/25) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S W F1 F2:FS V) (d D m l:ℕ) (v1 v2:V),
   d0<=d->d<=#S->qQ H S e1 (e2*(d:O))->(∀ u∈S,d<=dS H S u)->
   (log (#S:O))^7<=(D:O)->(D:O)<=(#S:O)/(log (#S:O))^4->
   100/e1*(log (#S:O))^3<=(m:O)->(m:O)<=3000/e1*(log (#S:O))^3->
   W⊆S->(#W:O)<=(D:O)/(log (#S:O))^3->
   q0z H (S \ W) v1 D m F1->q0z H (S \ W) v2 D m F2->Disjoint F1 F2->
   (l:O)<=(D:O)/(log (#S:O))^3->
   ∃ p:(q3 H (S \ W)).Walk v1 v2,p.IsPath/\l<=p.length/\p.length<=l+5*m:=by
 have wr:e2 < 1:=by linarith
 obtain ⟨d1,ki,wq⟩:=q1b kh wc wb w1;obtain ⟨d2,_,wy⟩:=q0g kh wc wb wr
 obtain ⟨d3,_,hB⟩:=ev_d0 ((eGe 1000).and <| (lGe (max 4 (6000/e1+2))).and (q01 (C:=2) 4 (β:=1) (by norm_num)))
 refine ⟨max (max d1 d2) d3,lT (lT ki (lMl _ _)) (lMl _ _),
  λ{V} H S W F1 F2 d D m l v1 v2 hd hdn hexp hmindeg hDlb hDub hmlb hmub hWS hWcard hF1 hF2 hFdisj hlub=>?_⟩
 have hd1:d1<=d:=lT (lMl _ _) (lT (lMl _ _) hd);have z1:d2<=d:=lT (lMr _ _) (lT (lMl _ _) hd)
 set n:O:=(#S:O)
 obtain ⟨hn1000,hl,hlog4⟩:=hB n (by dsimp only[n];exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 rw[r1] at hlog4
 have w9:4<=log n:=lT (lMl _ _) hl;have kg:6000/e1+2<=log n:=lT (lMr _ _) hl
 have kf:(25:O)<=(log n)^4:=calc (25:O)<=4^4:=by norm_num
  _<=(log n)^4:=pLl (by norm_num) w9 4
 have w6:2*(3000/e1*(log n)^3)+2<=(log n)^4:=by
  have h1:(1:O)<=(log n)^3:=oLp (by linarith only[w9])
  have h3:=mlR kg (show (0:O)<=(log n)^3 by positivity)
  linarith only[h1,h3,show 2*(3000/e1*(log n)^3)=6000/e1*(log n)^3 by ring,show (6000/e1+2)*(log n)^3=6000/e1*(log n)^3+2*(log n)^3 by ring,show log n*(log n)^3=(log n)^4 by ring]
 have k5:5*(n/(log n)^4)+2<=e1*n/(100*(log n)^2):=by
  have wh:1000<=e1*log n:=by have:=mlL (by linarith only[kg,show 1000/e1<=6000/e1 by exact dLr (by norm_num) kh.le]:1000/e1<=log n) kh.le;rwa[mul_div_cancel₀ _ kh.ne'] at this
  have h1:6*(n/(log n)^4)<=e1*n/(100*(log n)^2):=by
   rw[show 6*(n/(log n)^4)=6*n/(log n)^4 by ring,div_le_div_iff₀ (by positivity) (by positivity)]
   have h2:600<=e1*(log n)^2:=by have:=mlR wh (by linarith only[w9]:(0:O)<=log n);nlinarith only[w9,this,show e1*log n*log n=e1*(log n)^2 by ring]
   have hm:=mlL h2 (show (0:O)<=n*(log n)^2 by positivity)
   linarith only[hm,show 6*n*(100*(log n)^2)=n*(log n)^2*600 by ring,show e1*n*(log n)^4=n*(log n)^2*(e1*(log n)^2) by ring]
  have h2:(2:O)<=n/(log n)^4:=by rw[lDi (by positivity)];linarith only[hlog4]
  linarith only[h1,h2]
 have jj:1<=D:=by exact_mod_cast (oLp (by linarith only[w9]):(1:O)<=(log n)^7).trans hDlb
 let km:ℕ->Prop:=λ L=>∃ (v3 v4:V) (F3 F4:FS V) (p1:(q3 H (S \ W)).Walk v1 v3) (p2:(q3 H (S \ W)).Walk v2 v4),
  p1.IsPath/\p2.IsPath/\p1.length+p2.length=L/\L<=l+2*m/\q0z H (S \ W) v3 D m F3/\q0z H (S \ W) v4 D m F4/\
  (∀ w∈p1.support,w∈F3->w=v3)/\(∀ w∈p2.support,w∈F4->w=v4)/\Disjoint (p1.support.toFinset∪F3) (p2.support.toFinset∪F4)
 have hnil:∀ {v:V} {F:FS V},v∈F->(Walk.nil (u:=v) (G:=q3 H (S \ W))).support.toFinset∪F=F:=λ hv=>by
  ext z;simp only[support_nil,List.toFinset_cons,List.toFinset_nil,mU,mem_insert,Finset.notMem_empty,or_false,or_iff_right_iff_imp];rintro rfl;exact hv
 have w4:km 0:=⟨v1,v2,F1,F2,.nil,.nil,Walk.IsPath.nil,Walk.IsPath.nil,rfl,Nat.zero_le _,hF1,hF2,λ w hw _=>by simpa using hw,λ w hw _=>by simpa using hw,by rw[hnil hF1.2.1,hnil hF2.2.1];exact hFdisj⟩
 let Ls:=(range (l+2*m+1)).filter km;have k6:Ls.Nonempty:=⟨0,rF ⟨mem_range.mpr (by omega),w4⟩⟩;let L:=Ls.max' k6
 obtain ⟨v3,v4,F3,F4,p1,p2,wo,wn,hL_eq,wf,h9,j2,jm,jl,h6⟩:=(pF (max'_mem Ls k6)).2
 let wi:=W∪(p1.support.toFinset \ {v3})∪(p2.support.toFinset \ {v4})
 have j5:wi⊆S:=uS (uS hWS (sS.trans λ z hz=>sS (q0w p1 (hF1.1 hF1.2.1) z (pTf hz)))) (sS.trans λ z hz=>sS (q0w p2 (hF2.1 hF2.2.1) z (pTf hz)))
 have h0:Disjoint wi (F3∪F4):=rD λ z wk wl=>by
  rcases pU wk with h1 | k8
  . rcases pU h1 with hzW' | k9
    . rcases pU wl with h3 | h4;exact (pS (h9.1 h3)).2 hzW';exact (pS (j2.1 h4)).2 hzW'
    . obtain ⟨jq,ks⟩:=pS k9;rcases pU wl with h3 | h4;exact ks (mSg.mpr (jm z (pTf jq) h3));exact pD h6 (mUl _ jq) (mUr _ h4)
  . obtain ⟨jb,ks⟩:=pS k8;rcases pU wl with h3 | h4;exact pD h6 (mUr _ h3) (mUl _ jb);exact ks (mSg.mpr (jl z (pTf jb) h4))
 have jn:(#wi:O)*(log n)^3<=10*(D:O):=by
  have h1:#wi<=#W+L+2:=by have:=cUl (W∪(p1.support.toFinset \ {v3})) (p2.support.toFinset \ {v4});have:=cUl W (p1.support.toFinset \ {v3});have:=(cL (sS (t:={v3}))).trans (q0y p1);have:=(cL (sS (t:={v4}))).trans (q0y p2);dsimp only[wi];omega
  have h2m:(2*m+2:O)<=(D:O)/(log n)^3:=lT (b:=(log n)^4) (by linarith only[hmub,w6]) (by rw[lDi (by positivity)];linarith only[hDlb,show (log n)^4*(log n)^3=(log n)^7 by ring])
  have wv:(#wi:O)<=3*((D:O)/(log n)^3):=by have h1':(#wi:O)<=(#W:O)+(L:O)+2:=(by exact_mod_cast h1);have hLR:(L:O)<=(l:O)+2*(m:O):=(by exact_mod_cast wf);linarith only[h1',hLR,hWcard,hlub,h2m]
  have wp:=mlR wv (show (0:O)<=(log n)^3 by positivity)
  rw[mul_assoc,div_mul_cancel₀ _ (by positivity)] at wp;linarith only[wp,nCn (α:=O) D]
 have h40m:∀ k:ℕ,(k:O)<=40/e1*(log n)^3->k<=m:=λ k hk=>by
  have w8:0<=(log n)^3/e1:=by positivity
  exact_mod_cast (show (k:O)<=(m:O) by linarith only[hk,hmlb,w8,show 40/e1*(log n)^3=40*((log n)^3/e1) by ring,show 100/e1*(log n)^3=100*((log n)^3/e1) by ring])
 have havoid:∀ {a b:V} (q:(q3 H (S \ wi)).Walk a b),a∈F3∪F4->
   (∀ w∈q.support,w∈S \ W)/\(∀ w∈q.support,w∈p1.support->w=v3)/\(∀ w∈q.support,w∈p2.support->w=v4):=λ q ha=>by
  have hq:=q0w q (rS ⟨sS (by rcases pU ha with h3 | h4;exact h9.1 h3;exact j2.1 h4),λ h=>pD h0 h ha⟩)
  exact ⟨λ w hw=>rS ⟨(pS (hq w hw)).1,λ hW=>(pS (hq w hw)).2 (mUl _ (mUl _ hW))⟩,
   λ w hw h1=>by by_contra kz;exact (pS (hq w hw)).2 (mUl _ (mUr _ (rS ⟨rT h1,rG kz⟩))),
   λ w hw h2=>by by_contra kz;exact (pS (hq w hw)).2 (mUr _ (rS ⟨rT h2,rG kz⟩))⟩
 have hl_le_L:l<=L:=by
  by_contra wz;push Not at wz;let jg:=W∪F3∪F4∪p1.support.toFinset∪p2.support.toFinset
  have ju:jg⊆S:=uS (uS (uS (uS hWS (h9.1.trans sS)) (j2.1.trans sS)) (λ z hz=>sS (q0w p1 (hF1.1 hF1.2.1) z (pTf hz)))) (λ z hz=>sS (q0w p2 (hF2.1 hF2.2.1) z (pTf hz)))
  have jh:(#jg:O)<=e1*n/(100*(log n)^2):=by
   have h1:#jg<=#W+D+D+(L+2):=by
    have:=cUl (W∪F3∪F4∪p1.support.toFinset) p2.support.toFinset;have:=cUl (W∪F3∪F4) p1.support.toFinset
    have:=cUl (W∪F3) F4;have:=cUl W F3;have:=q0y p1;have:=q0y p2;dsimp only[jg];rw[h9.2.2.1,j2.2.2.1] at *;omega
   have h1':(#jg:O)<=(#W:O)+2*(D:O)+(l:O)+2:=by have:(#jg:O)<=(#W:O)+(D:O)+(D:O)+((L:O)+2):=(by exact_mod_cast h1);have:(L:O)<=(l:O):=(by exact_mod_cast wz.le);linarith only[this,‹(#jg:O)<=_›]
   have wd:(#W:O)<=(D:O):=hWcard.trans (dLs (nCn D) (oLp (by linarith only[w9])))
   have wa:(l:O)<=(D:O):=hlub.trans (dLs (nCn D) (oLp (by linarith only[w9])))
   linarith only[h1',wd,wa,hDub,k5]
  obtain ⟨b0,B,h5,hB_card,w5⟩:=wq H S jg d hd1 hdn hexp ju jh
  have jo:(D:O)<=(#B:O):=lT hDub (lT (dLl (by linarith only[hn1000]) (by norm_num) kf) hB_card)
  have jd:Disjoint wi B:=rD λ z wk kv=>by have jz:=(pS (h5 kv)).2;rcases pU wk with h1 | k8;rcases pU h1 with hW | k9;exact jz (mUl _ (mUl _ (mUl _ (mUl _ hW))));exact jz (mUl _ (mUr _ (pS k9).1));exact jz (mUr _ (pS k8).1)
  obtain ⟨a,b,ko,ws,q',jc,ke,j8,kn⟩:=wy H S (F3∪F4) B wi d (D:O) z1 hdn hexp (λ u hu=>(nSl d 1).trans (hmindeg u hu))
   (uS (h9.1.trans sS) (j2.1.trans sS)) (h5.trans sS) (λ z hz=>rS ⟨j5 hz,λ h=>by rcases pU h with h1 | h2;exact pD h0 hz h1;exact pD jd hz h2⟩)
   (by exact_mod_cast jj) (by exact_mod_cast (h9.2.2.1 ▸ cL sUl:D<=#(F3∪F4))) jo jn
  have hq'_pos:1<=q'.length:=by cases q' with | nil=>exfalso;rcases pU ko with h3 | h4;exact (pS (h5 ws)).2 (mUl _ (mUl _ (mUl _ (mUr _ h3))));exact (pS (h5 ws)).2 (mUl _ (mUl _ (mUr _ h4))) | cons _ _=>simp
  have hq'_len_m:q'.length<=m:=h40m q'.length ke
  have jf:B⊆qs H B m {b}:=(q11 w5 ws).trans (qu H B (by have hf:=nFl (show (0:O)<=40/e1*(log n)^3 by positivity);have w8:0<=(log n)^3/e1:=(by positivity);exact_mod_cast (show (2*floor (40/e1*(log n)^3):O)<=(m:O) by push_cast;linarith only[hf,hmlb,w8,show 2*(40/e1*(log n)^3)=80*((log n)^3/e1) by ring,show 100/e1*(log n)^3=100*((log n)^3/e1) by ring])) {b})
  obtain ⟨F_new,h7,j9⟩:=q0E (show q0z H (S \ W) b #B m B from ⟨h5.trans (sSs sR (sUl.trans (sUl.trans (sUl.trans sUl)))),ws,rfl,jf⟩) jj (by exact_mod_cast jo)
  obtain ⟨k4,j4,j3⟩:=havoid q' ko
  have hstep:∀ {u1 u2 w3 w4:V} {G3 G4:FS V} {r1:(q3 H (S \ W)).Walk u1 w3} {r2:(q3 H (S \ W)).Walk u2 w4},
    r1.IsPath->r2.IsPath->r1.length+r2.length=L->q0z H (S \ W) w3 D m G3->q0z H (S \ W) w4 D m G4->
    (∀ w∈r1.support,w∈G3->w=w3)->(∀ w∈r2.support,w∈G4->w=w4)->
    Disjoint (r1.support.toFinset∪G3) (r2.support.toFinset∪G4)->
    G3∪G4=F3∪F4->a∈G3->(∀ w∈q'.support,w∈r1.support->w=w3)->(∀ w∈q'.support,w∈r2.support->w=w4)->
    r1.support.toFinset∪G3⊆jg->r2.support.toFinset∪G4⊆jg->
    ∃ L',L < L'/\L'<=l+2*m/\∃ (u3 u4:V) (H3 H4:FS V) (q1:(q3 H (S \ W)).Walk u1 u3) (q2:(q3 H (S \ W)).Walk u2 u4),
     q1.IsPath/\q2.IsPath/\q1.length+q2.length=L'/\L'<=l+2*m/\q0z H (S \ W) u3 D m H3/\q0z H (S \ W) u4 D m H4/\
     (∀ w∈q1.support,w∈H3->w=u3)/\(∀ w∈q2.support,w∈H4->w=u4)/\Disjoint (q1.support.toFinset∪H3) (q2.support.toFinset∪H4):=by
   intro u1 u2 w3 w4 G3 G4 r1 r2 hr1 hr2 hLr hG3 hG4 hr1G hr2G hGdisj hGeq haG hqr1 hqr2 h1jg h2jg
   obtain ⟨s1,k1,hs1l⟩:=q0C hG3 haG
   let Q:(q3 H (S \ W)).Walk w3 b:=(q0r s1 (λ w hw=>hG3.1 (q0w s1 hG3.2.1 w hw))).append (q0r q' k4)
   have ja:Q.IsPath:=q0x _ _ (q0v _ _ k1) (q0v _ _ jc) (λ w j7 j1=>by rw[q0s] at j7 j1;exact j8 w j1 (hGeq ▸ mUl _ (q0w s1 hG3.2.1 w j7)))
   have hQl:1<=Q.length/\Q.length<=2*m:=by dsimp only[Q];rw[wLa,q0t,q0t];omega
   let r1':=r1.append Q
   have jt:r1'.IsPath:=q0x r1 Q hr1 ja (λ w j7 j1=>by dsimp only[Q] at j1;rw[wSa,q0s,q0s] at j1;rcases j1 with h1 | h2;exact hr1G w j7 (q0w s1 hG3.2.1 w h1);exact hqr1 w h2 j7)
   refine ⟨L+Q.length,by omega,by omega,b,w4,F_new,G4,r1',r2,jt,hr2,by rw[wLa];omega,by omega,j9,hG4,?_,hr2G,?_⟩
   . intro w hw kw;have kx:=h7 kw;rw[wSa] at hw;rcases hw with h1 | h2
     . exact absurd (h1jg (mUl _ (rT h1))) (pS (h5 kx)).2
     . dsimp only[Q] at h2;rw[wSa,q0s,q0s] at h2;rcases h2 with kl | jy
       . exact absurd (h1jg (mUr _ (q0w s1 hG3.2.1 w kl))) (pS (h5 kx)).2
       . exact kn w jy kx
   . refine rD λ z k9 k8=>by
      rcases pU k9 with hzr1 | ku
      . rw[mT,wSa] at hzr1;rcases hzr1 with h1 | h2;exact pD hGdisj (mUl _ (rT h1)) k8
        dsimp only[Q] at h2;rw[wSa,q0s,q0s] at h2;rcases h2 with kl | jy
        . exact pD hGdisj (mUr _ (q0w s1 hG3.2.1 z kl)) k8
        . rcases pU k8 with jb | jr
          . have ka:=hqr2 z jy (pTf jb);have kt:=j8 z jy (hGeq ▸ mUr _ (ka ▸ hG4.2.1));exact pD hGdisj (mUr _ (kt ▸ haG)) (mUr _ (ka ▸ hG4.2.1))
          . have kt:=j8 z jy (hGeq ▸ mUr _ jr);exact pD hGdisj (mUr _ (kt ▸ haG)) (mUr _ jr)
      . exact (pS (h5 (h7 ku))).2 (h2jg k8)
  have h1jg:p1.support.toFinset∪F3⊆jg:=uS (sUr.trans sUl) (sUr.trans (sUl.trans (sUl.trans sUl)))
  have h2jg:p2.support.toFinset∪F4⊆jg:=uS sUr (sUr.trans (sUl.trans sUl))
  rcases pU ko with wu | wt
  . obtain ⟨L',hgt,hle,res⟩:=hstep wo wn hL_eq h9 j2 jm jl h6 rfl wu j4 j3 h1jg h2jg
    have:=le_max' Ls L' (rF ⟨mem_range.mpr (by omega),res⟩);omega
  . obtain ⟨L',hgt,hle,u3,u4,H3,H4,q1,q2,hq1,hq2,hLq,hLl,hH3,hH4,hq1H,hq2H,hHdisj⟩:=
      hstep wn wo (by omega) j2 h9 jl jm h6.symm (union_comm _ _) wt j3 j4 h2jg h1jg
    have:=le_max' Ls L' (rF ⟨mem_range.mpr (by omega),u4,u3,H4,H3,q2,q1,hq2,hq1,by omega,hLl,hH4,hH3,hq2H,hq1H,hHdisj.symm⟩);omega
 obtain ⟨r₁,r2,ky,hr2,R,kj,w2,kq,kp⟩:=wy H S F3 F4 wi d (D:O) z1 hdn hexp (λ u hu=>(nSl d 1).trans (hmindeg u hu))
  (h9.1.trans sS) (j2.1.trans sS) (λ z hz=>rS ⟨j5 hz,λ h=>pD h0 hz h⟩) (by exact_mod_cast jj) (by rw[h9.2.2.1]) (by rw[j2.2.2.1]) jn
 obtain ⟨q1,k3,hq1l⟩:=q0C h9 ky;obtain ⟨q2,k2,hq2l⟩:=q0C j2 hr2
 obtain ⟨we,jw,jv⟩:=havoid R (mUl _ ky)
 let kr:=q0r q1 (λ w hw=>h9.1 (q0w q1 h9.2.1 w hw));let w7:=q0r q2 (λ w hw=>j2.1 (q0w q2 j2.2.1 w hw))
 let R':=q0r R we;let h8:=p1.append kr;let j6:=w7.reverse.append p2.reverse
 have kk:h8.IsPath:=q0x p1 kr wo (q0v _ _ k3) (λ w j7 j1=>jm w j7 (q0w q1 h9.2.1 w (by simpa [kr,q0s] using j1)))
 have je:j6.IsPath:=q0x w7.reverse p2.reverse (q0v _ _ k2).reverse wn.reverse (λ w j7 j1=>by rw[q0q] at j7 j1;exact jl w j1 (q0w q2 j2.2.1 w (by simpa [w7,q0s] using j7)))
 have k7:(h8.append R').IsPath:=q0x h8 R' kk (q0v _ _ kj) (λ w j7 j1=>by rw[q0s] at j1;rw[wSa] at j7;rcases j7 with h1 | h2;exact kq w j1 (jw w j1 h1 ▸ h9.2.1);exact kq w j1 (q0w q1 h9.2.1 w (by simpa [kr,q0s] using h2)))
 let jp:=(h8.append R').append j6
 have ji:jp.IsPath:=q0x (h8.append R') j6 k7 je (λ w j7 j1=>by
  have jk:w∈p2.support.toFinset∪F4:=by rw[wSa,q0q,q0q] at j1;rcases j1 with kl | jy;exact mUr _ (q0w q2 j2.2.1 w (by simpa [w7,q0s] using kl));exact mUl _ (rT jy)
  rw[wSa] at j7;rcases j7 with hL | hR
  . exfalso;rw[wSa] at hL;exact pD h6 (by rcases hL with h11 | h12;exact mUl _ (rT h11);exact mUr _ (q0w q1 h9.2.1 w (by simpa [kr,q0s] using h12))) jk
  . rw[q0s] at hR;rcases pU jk with jb | jr;exact kp w hR (jv w hR (pTf jb) ▸ j2.2.1);exact kp w hR jr)
 have hRlen_m:R.length<=m:=h40m R.length w2
 exact ⟨jp,ji,by dsimp only[jp,h8,j6,kr,w7,R'];simp only[wLa,wLr,q0t];omega,by dsimp only[jp,h8,j6,kr,w7,R'];simp only[wLa,wLr,q0t];omega⟩
def q1h {V:Type*} (H:SG V) (S:FS V)
  (D m k:ℕ) (v1:V) (F1:FS V) (v2:V) (F2:FS V) (A:FS V) (l:ℕ):Prop :=
 A⊆S/\Disjoint A F1/\Disjoint A F2/\Disjoint F1 F2 /\
 q0z H S v1 D m F1/\q0z H S v2 D m F2 /\
 #A<=10*m*k /\
 ∀ i ≤ k,∃ p:(q3 H (A∪{v1,v2})).Walk v1 v2,p.IsPath/\p.length=l+2*i
lemma q1h_sub {V:Type*} {H:SG V} {S U:FS V} {D m k l:ℕ} {va vb:V} {Fa Fb A:FS V}
  (h:q1h H (S \ U) D m k va Fa vb Fb A l) : Fa∪Fb⊆S \ (U∪A):=λ z hz=>by
 rcases pU hz with h1 | h2
 . exact rS ⟨(pS (h.2.2.2.2.1.1 h1)).1,λ hu=>by rcases pU hu with hu1 | hu2;exact (pS (h.2.2.2.2.1.1 h1)).2 hu1;exact pD h.2.1 hu2 h1⟩
 . exact rS ⟨(pS (h.2.2.2.2.2.1.1 h2)).1,λ hu=>by rcases pU hu with hu1 | hu2;exact (pS (h.2.2.2.2.2.1.1 h2)).2 hu1;exact pD h.2.2.1 hu2 h2⟩
lemma q1i {V:Type*} {H:SG V} {S:FS V} {D m k l:ℕ} {v1 v2:V} {F1 F2 A:FS V} (h:q1h H S D m k v1 F1 v2 F2 A l) : q1h H S D m k v2 F2 v1 F1 A l:=by
 refine ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.1.symm,h.2.2.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1,λ i hi=>?_⟩
 obtain ⟨p,hp,h0⟩:=h.2.2.2.2.2.2.2 i hi
 have heq:A∪{v2,v1}=A∪{v1,v2}:=by
  ext z;simp only[mU,mem_insert,mSg];tauto
 refine ⟨q0r p.reverse (λ w hw=>heq.symm ▸ q0w p
  (mUr _ (mem_insert_self v1 {v2})) w (q0q.mp hw)),
  q0v _ _ hp.reverse,by rw[q0t,wLr,h0]⟩
lemma q1j {V:Type*} {H:SG V} {S S':FS V}
   {D m k l:ℕ} {v1 v2:V} {F1 F2 A:FS V}
   (h:q1h H S D m k v1 F1 v2 F2 A l) (hSS':S⊆S') :
   q1h H S' D m k v1 F1 v2 F2 A l :=
 ⟨h.1.trans hSS',h.2.1,h.2.2.1,h.2.2.2.1,q0A h.2.2.2.2.1 hSS',
  q0A h.2.2.2.2.2.1 hSS',h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
lemma q1m {V:Type*} {H1 H2:SG V} {S:FS V} {D m k l:ℕ} {v1 v2:V} {F1 F2 A:FS V} (h9:H1<=H2) (h:q1h H1 S D m k v1 F1 v2 F2 A l) : q1h H2 S D m k v1 F1 v2 F2 A l:=by
 have h3:∀ (T X:FS V) (r:ℕ),qs H1 T r X⊆qs H2 T r X:=by
  intro T X r;induction r with
  | zero=>exact sR
  | succ r ih =>
   intro z hz;rcases pU hz with h1 | h2
   . exact mUl _ (ih h1)
   .
    obtain ⟨hzT,_,u,hu,huz⟩:=(qo H1 T _ z).mp h2
    by_cases h8:z∈qs H2 T r X
    . exact mUl _ h8
    . exact mUr _ ((qo H2 T _ z).mpr ⟨hzT,h8,u,ih hu,h9 huz⟩)
 have h0:∀ v F,q0z H1 S v D m F->q0z H2 S v D m F:=λ v F hE =>
  ⟨hE.1,hE.2.1,hE.2.2.1,hE.2.2.2.trans (h3 F {v} m)⟩
 have h6:∀ (T:FS V) {u v:V} (p:(q3 H1 T).Walk u v),
   ∃ q:(q3 H2 T).Walk u v,q.support=p.support/\q.length=p.length:=by
  intro T u v p;induction p with
  | nil=>exact ⟨.nil,rfl,rfl⟩
  | cons hadj p' ih =>
   obtain ⟨q',h4,h5⟩:=ih;exact ⟨.cons (q0o (h9 hadj.1) hadj.2.1 hadj.2.2) q',by simp [h4],by simp [h5]⟩
 refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h0 v1 F1 h.2.2.2.2.1,
  h0 v2 F2 h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,λ i hi=>?_⟩
 obtain ⟨p,hp,h7⟩:=h.2.2.2.2.2.2.2 i hi;obtain ⟨q,hqs,hql⟩:=h6 (A∪{v1,v2}) p;exact ⟨q,by rw[wIp,hqs];exact hp.support_nodup,hql.trans h7⟩
lemma q1n {e1 e2:O} {K:ℕ}
  (wx:0 < e1) (ze:e1 < 1) (zd:0 < e2) (zc:e2 < 1) (hK:1<=K) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} (H:SG V) (S:FS V) (col:V->Bool)
   (d D:ℕ) (x0:V) (c:(q3 H S).Walk x0 x0) (x1 x2:V),
   d0<=d->d<=#S ->
   qk H col ->
   qQ H S e1 (e2*(d:O)) ->
   (∀ v∈S,d - 1<=dS H S v) ->
   q0G H S x0 c ->
   x1∈S->x2∈S->x1≠x2->x1 ∉ c.support.toFinset->x2 ∉ c.support.toFinset ->
   1<=D->(D:O)<=(log (#S:O))^K ->
   let m:=floor (200/e1*(log (#S:O))^3)
   ∃ (F1 F2 A:FS V) (l:ℕ),
    q1h H S D m 1 x1 F1 x2 F2 A l/\c.support.toFinset⊆A:=by
 obtain ⟨d1,jq,kq⟩:=q19 (K:=K+10) wx ze zd zc (by omega)
 obtain ⟨d2,_,hnc⟩:=q0g wx ze zd zc
 obtain ⟨d3,_,hB⟩:=ev_d0 ((eGe 100).and (lGe (max 4 ((200/e1)^3))))
 refine ⟨max (max d1 d2) d3,lT (lT jq (lMl _ _)) (lMl _ _),
  λ{V} H S col d D x0 c x1 x2 hd hdn hbip hexp hmindeg hcyc hx1S hx2S hx12 hx1C hx2C hD1 hDK=>?_⟩
 have zw:d1<=d:=lT (lMl _ _) (lT (lMl _ _) hd);have hd2:d2<=d:=lT (lMr _ _) (lT (lMl _ _) hd);have hd100:100<=d:=jq.trans zw
 set n:O:=(#S:O);set m:=floor (200/e1*(log n)^3);set m0:=floor (40/e1*(log n)^3);set C:=c.support.toFinset
 have ⟨_,hl⟩:=hB n (by dsimp only[n];exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 have hl4:4<=log n:=lT (lMl _ _) hl;have hlC:(200/e1)^3<=log n:=lT (lMr _ _) hl
 have h200:200<=200/e1:=by rw[lDi wx];linarith only[wx,ze]
 have hl3:(64:O)<=(log n)^3:=calc (64:O)=4^3:=by norm_num
  _<=(log n)^3:=pLl (by norm_num) hl4 3
 have ww:1 < log ((d - 1 - 1:ℕ):O):=by
  have hdO:(100:O)<=(d:O):=by exact_mod_cast hd100
  rw[show ((d - 1 - 1:ℕ):O)=(d:O) - 2 by rw[show d - 1 - 1=d - 2 by omega,Nat.cast_sub (by omega),Nat.cast_ofNat],lIt (by linarith only[hdO])]
  linarith only[hdO,e1l]
 have hm_lb:200/e1*(log n)^3 - 1 < (m:O):=by linarith only[nL1 (200/e1*(log n)^3)]
 have j4:5*m0<=m:=nLf (by push_cast;have:=nFl (show (0:O)<=40/e1*(log n)^3 by positivity);linarith only[this,show 5*(40/e1*(log n)^3)=200/e1*(log n)^3 by ring])
 have j8:10*(log n)^3<=(m:O):=by nlinarith only[hm_lb,h200,hl3]
 have jg:10<=m:=by exact_mod_cast (show (10:O)<=(m:O) by nlinarith only[j8,hl3])
 have jv:c.length<=m:=by
  have h1:=q0L hcyc (by omega) hmindeg;have h2:=dLs (show (0:O)<=2*log n by positivity) ww.le
  have h3:log n<=(log n)^3:=lT (pow_one _).symm.le (pLr (by linarith only[hl4]) (by omega))
  exact_mod_cast (show (c.length:O)<=(m:O) by nlinarith only[h1,h2,h3,hm_lb,h200,hl3])
 have hC_card_le_m:#C<=m:=(cyc_card_le c hcyc.1).trans jv
 have k0:Even c.length:=(qm (G:=q3 H S) (λ u v hadj=>hbip u v hadj.1) c).mpr rfl
 obtain ⟨l0,hclen_eq⟩:=k0
 have hl0_ge2:2<=l0:=by have:=hcyc.1.three_le_length;omega
 obtain ⟨a,wy,kr,zj⟩:=q0O c hcyc.1;let i0:Fin c.length:=⟨0,by omega⟩;let j0:Fin c.length:=⟨l0 - 1,by omega⟩
 obtain ⟨R1,R2,kt,ks,wf,wd,we,wc,_,_⟩:=zj i0 j0 (by dsimp [i0,j0];omega);let x3:=a i0;let x4:=a j0
 have z7:x3≠x4:=λ h=>by have:=congrArg Fin.val (wy h);dsimp [i0,j0] at this;omega
 have jp:x3∈C:=by dsimp only[C];rw[<- kr];exact mem_image_of_mem a (mUv i0)
 have jh:x4∈C:=by dsimp only[C];rw[<- kr];exact mem_image_of_mem a (mUv j0)
 have j9:C⊆S:=λ w hw=>q0w c (by cases c with | nil=>exact absurd rfl hcyc.1.ne_nil | cons h _=>exact h.2.1) w (pTf hw)
 let X:FS V:={x1,x2,x3,x4};let D1:=m^3*D;let D2:=m^2*D
 have ji:1000<=m^3:=calc 1000=10^3:=by norm_num
  _<=m^3:=nPl jg 3
 have jn:100<=m^2:=calc 100=10^2:=by norm_num
  _<=m^2:=nPl jg 2
 have k8:2<=D1:=by dsimp only[D1];nlinarith only[ji,hD1]
 have k7:2<=D2:=by dsimp only[D2];nlinarith only[jn,hD1]
 have z4:(D1:O)<=(log n)^(K+10):=by
  have zb:=nFl (show (0:O)<=200/e1*(log n)^3 by positivity)
  have h1:=mLm (pLl (nCn m) zb 3) hDK (nCn D) (by positivity)
  have h2:=mlR hlC (show (0:O)<=(log n)^9*(log n)^K by positivity)
  have h3:log n*((log n)^9*(log n)^K)=(log n)^(K+10):=by rw[<- mul_assoc,<- pow_succ',<- pow_add];congr 1;omega
  dsimp only[D1];push_cast;rw[mul_pow,<- pow_mul] at h1;linarith only[h1,h2,h3,show (200/e1)^3*(log n)^(3*3)*(log n)^K=(200/e1)^3*((log n)^9*(log n)^K) by ring]
 obtain ⟨F_all,j3,h6,h7⟩:=kq H S X d D1 x0 c zw hdn hexp hmindeg hcyc
  (λ z hz=>by simp only[X,mem_insert,mSg] at hz;rcases hz with rfl | rfl | rfl | rfl;exact hx1S;exact hx2S;exact j9 jp;exact j9 jh)
  (by have:=card_insert_le x1 ({x2,x3,x4}:FS V);have:=card_insert_le x2 ({x3,x4}:FS V);have:=card_le_two (a:=x3) (b:=x4);dsimp only[X];omega)
  (by omega) z4
 have h8:x1∈X/\x2∈X/\x3∈X/\x4∈X:=by simp [X]
 have h13:x1≠x3:=λ h=>hx1C (h ▸ jp);have h14:x1≠x4:=λ h=>hx1C (h ▸ jh)
 have h23:x2≠x3:=λ h=>hx2C (h ▸ jp);have h24:x2≠x4:=λ h=>hx2C (h ▸ jh)
 have hD21:D2<=D1:=by dsimp only[D1,D2];have:=nMr (m^2*D) (show 1<=m by omega);linarith only[this,show 1*(m^2*D)=m^2*D by ring,show m*(m^2*D)=m^3*D by ring]
 obtain ⟨F1,j7,jf⟩:=q0E (q0B (j3 x1 h8.1 0) j4) hD1 (by dsimp only[D1];nlinarith only[ji,hD1])
 obtain ⟨F2,j6,ja⟩:=q0E (q0B (j3 x2 h8.2.1 0) j4) hD1 (by dsimp only[D1];nlinarith only[ji,hD1])
 obtain ⟨F2',j1,jm⟩:=q0E (q0B (j3 x2 h8.2.1 1) j4) (by omega) hD21
 obtain ⟨F4',h9,jl⟩:=q0E (q0B (j3 x4 h8.2.2.2 0) j4) (by omega) hD21
 let F1':=F_all x1 1;let F3':=F_all x3 0;have w0:=q0B (j3 x1 h8.1 1) j4;have kz:=q0B (j3 x3 h8.2.2.1 0) j4
 have dU:∀ {a b c:FS V},Disjoint a b->Disjoint a c->Disjoint a (b∪c):=λ h1 h2=>disjoint_union_right.mpr ⟨h1,h2⟩
 have hDsub:∀ {xa xb:V} {ja' jb':Fin 2} {Fa Fb:FS V},xa∈X->xb∈X->(xa,ja')≠(xb,jb')->Fa⊆F_all xa ja'->Fb⊆F_all xb jb'->Disjoint (Fa \ {xa}) Fb:=
  λ {xa xb ja' jb' _ _} h1 h2 hne s1 s2=>rD λ z za zb=>by
   have za':=sSs s1 sR za
   by_cases h:z=xb;exact pD (h6 _ h1 ja') za' (mUr _ (h ▸ h2))
   exact pD (h7 _ h1 ja' _ h2 jb' hne) za' (rS ⟨s2 zb,rG h⟩)
 have hDfull:∀ {xa xb:V} {ja' jb':Fin 2} {Fa Fb:FS V},xa∈X->xb∈X->xa≠xb->Fa⊆F_all xa ja'->Fb⊆F_all xb jb'->Disjoint Fa Fb:=
  λ {xa xb ja' jb' _ _} h1 h2 hne s1 s2=>rD λ z za zb=>by
   by_cases h:z=xa;exact pD (hDsub h2 h1 (λ e=>hne (Prod.mk.inj e).1.symm) s2 s1) (rS ⟨zb,rG (h.symm ▸ hne)⟩) za
   exact pD (hDsub h1 h2 (λ e=>hne (Prod.mk.inj e).1) s1 s2) (rS ⟨za,rG h⟩) zb
 have hDC:∀ {x:V} {j:Fin 2} {Fa:FS V},x∈X->Fa⊆F_all x j->Disjoint (Fa \ {x}) C:=λ {x j _} hx s=>(h6 _ hx j).mono (sSs s sR) sUl
 have hDCF:∀ {x:V} {j:Fin 2} {Fa:FS V},x∈X->x ∉ C->Fa⊆F_all x j->Disjoint Fa C:=
  λ {x j _} hx hC s=>rD λ z za zc=>by by_cases h:z=x;exact hC (h ▸ zc);exact pD (hDC hx s) (rS ⟨za,rG h⟩) zc
 have je:∀ (xa xb:V) (Fa Fb Wf:FS V) (Da:ℕ),
   q0z H S xa Da m Fa->q0z H S xb Da m Fb->2<=Da->Wf⊆S->
   Disjoint (Fa \ {xa}) Wf->Disjoint (Fb \ {xb}) Wf->Disjoint Fa Fb->
   (#Wf:O)*(log n)^3<=10*((Da - 1:ℕ):O)->
   ∃ p:(q3 H S).Walk xa xb,p.IsPath/\p.length<=3*m/\(∀ w∈p.support,w∈Wf->w=xa\/w=xb):=by
  intro xa xb Fa Fb Wf Da ki wk hDa2 zz w8 zf zv wz
  have hsd:∀ {x:V} {F:FS V},q0z H S x Da m F->((Da - 1:ℕ):O)<=(#(F \ {x}):O):=λ {x F} hF=>by
   exact_mod_cast (show Da - 1<=#(F \ {x}) by rw[card_sdiff_of_subset (sSm hF.2.1),card_singleton,hF.2.2.1])
  obtain ⟨a0,b0,zl,hb0,q,_,wt,_,_⟩:=hnc H S (Fa \ {xa}) (Fb \ {xb}) Wf d ((Da - 1:ℕ):O) hd2 hdn hexp hmindeg
   (sS.trans ki.1) (sS.trans wk.1) (λ z hz=>rS ⟨zz hz,λ h=>by rcases pU h with h1 | h2;exact pD w8 h1 hz;exact pD zf h2 hz⟩)
   (by exact_mod_cast (show 1<=Da - 1 by omega)) (hsd ki) (hsd wk) wz
  have hqS:∀ w∈q.support,w∈S \ Wf:=q0w q (rS ⟨ki.1 (pS zl).1,λ h=>pD w8 zl h⟩)
  obtain ⟨a1,zk,q1r,_,ko,kn,jy⟩:=q13 (q0r q (λ w hw=>(pS (hqS w hw)).1)).reverse Fa (pS zl).1
  obtain ⟨wl,kc,hpa1_len⟩:=q0C ki zk;let q1:=q1r.reverse
  have kp:∀ w∈q1.support,w∈q.support:=λ w hw=>by have:=kn w (q0q.mp hw);rwa[q0q,q0s] at this
  obtain ⟨b1,zi,q2,kl,w7,k5,ka⟩:=q13 q1 Fb (pS hb0).1;obtain ⟨zm,kb,hpb1_len⟩:=q0C wk zi
  let wm:=((q0r wl (λ w hw=>ki.1 (q0w wl ki.2.1 w hw))).append q2).append (q0r zm (λ w hw=>wk.1 (q0w zm wk.2.1 w hw))).reverse
  have wj:=q0x (q0r wl (λ w hw=>ki.1 (q0w wl ki.2.1 w hw))) q2 (q0v _ _ kc) kl (λ w ws w5=>jy w (q0q.mp (k5 w w5)) (q0w wl ki.2.1 w (by rw[q0s] at ws;exact ws)))
  refine ⟨wm,q0x _ _ wj (q0v _ _ kb).reverse (λ w ws w5=>by
   rw[q0q,q0s] at w5;have z9:=q0w zm wk.2.1 w w5;rw[wSa] at ws
   rcases ws with z5 | h2';exact (pD zv (q0w wl ki.2.1 w (by simpa [q0s] using z5)) z9).elim;exact ka w h2' z9),?_,?_⟩
  . have hqm:q.length<=m:=nLf (wt.trans (by have:0<=(log n)^3/e1:=(by positivity);linarith only[this,show 40/e1*(log n)^3=40*((log n)^3/e1) by ring,show 200/e1*(log n)^3=200*((log n)^3/e1) by ring]))
    dsimp only[wm];simp only[wLa,wLr,q0t];have:q2.length<=q.length:=w7.trans (by rw[wLr];exact ko.trans (by rw[wLr,q0t]));omega
  . intro w hw wr;dsimp only[wm] at hw;rw[wSa,wSa,q0q,q0s,q0s] at hw
    rcases hw with (z5 | h2') | h3'
    . left;by_contra wv;exact pD w8 (rS ⟨q0w wl ki.2.1 w z5,rG wv⟩) wr
    . exact absurd wr (pS (hqS w (kp w (k5 w h2')))).2
    . right;by_contra wv;exact pD zf (rS ⟨q0w zm wk.2.1 w h3',rG wv⟩) wr
 have hWbd:∀ {W:FS V} {Da Db:ℕ},#W<=5*Db->2<=Da->Da=m*Db->(#W:O)*(log n)^3<=10*((Da - 1:ℕ):O):=by
  intro W Da Db hW hDa hEq
  have h1:=mlR (show (#W:O)<=5*(Db:O) by exact_mod_cast hW) (show (0:O)<=(log n)^3 by positivity)
  have h2:=mlL j8 (show (0:O)<=5*(Db:O) by positivity)
  have h3:(Da:O)=(m:O)*(Db:O):=by rw[hEq];push_cast;rfl
  have h4:((Da - 1:ℕ):O)=(Da:O) - 1:=by rw[Nat.cast_sub (by omega),Nat.cast_one]
  have h5:(2:O)<=(Da:O):=by exact_mod_cast hDa
  linarith only[h1,h2,h3,h4,h5,show 5*(Db:O)*(10*(log n)^3)=10*(5*(Db:O)*(log n)^3) by ring,show 5*(Db:O)*(m:O)=5*((m:O)*(Db:O)) by ring]
 let W1:=C∪F1∪F2∪F2'∪F4'
 obtain ⟨P,wh,hP_len,jk⟩:=je x1 x3 F1' F3' W1 D1 w0 kz k8 (uS (uS (uS (uS j9 jf.1) ja.1) jm.1) jl.1)
  (dU (dU (dU (dU (hDC h8.1 sR) (hDsub h8.1 h8.1 (by simp) sR j7)) (hDsub h8.1 h8.2.1 (by simp [hx12]) sR j6)) (hDsub h8.1 h8.2.1 (by simp [hx12]) sR j1)) (hDsub h8.1 h8.2.2.2 (by simp [h14]) sR h9))
  (dU (dU (dU (dU (hDC h8.2.2.1 sR) (hDsub h8.2.2.1 h8.1 (by simp [h13.symm]) sR j7)) (hDsub h8.2.2.1 h8.2.1 (by simp [h23.symm]) sR j6)) (hDsub h8.2.2.1 h8.2.1 (by simp) sR j1)) (hDsub h8.2.2.1 h8.2.2.2 (by simp [z7]) sR h9))
  (hDfull h8.1 h8.2.2.1 h13 sR sR) (hWbd (Db:=D2) (by
   have hc1:=cUl (C∪F1∪F2∪F2') F4';have hc2:=cUl (C∪F1∪F2) F2';have hc3:=cUl (C∪F1) F2;have hc4:=cUl C F1
   rw[jl.2.2.1] at hc1;rw[jm.2.2.1] at hc2;rw[ja.2.2.1] at hc3;rw[jf.2.2.1] at hc4
   have hm2:m<=m^2:=by rw[sq];exact Nat.le_mul_of_pos_right m (by omega)
   have hmD2:m<=D2:=by dsimp only[D2];nlinarith only[hm2,hD1]
   have hDD2:D<=D2:=by dsimp only[D2];nlinarith only[jn,hD1]
   dsimp only[W1];omega) k8 (by dsimp only[D1,D2];ring))
 let W2:=C∪F1∪F2∪P.support.toFinset
 have hDP:∀ {xa:V} {ja':Fin 2} {Fa:FS V},xa∈X->Fa⊆F_all xa ja'->Fa⊆W1->Disjoint (Fa \ {xa}) P.support.toFinset:=
  λ {xa ja' _} hxa sFa hW1=>rD λ z kz hp=>by
   rcases jk z (pTf hp) (hW1 (pS kz).1) with rfl | rfl <;>
    exact pD (h6 _ hxa ja') (sSs sFa sR kz) (mUr _ (by simp [X]))
 obtain ⟨Q,wg,hQ_len,k6⟩:=je x2 x4 F2' F4' W2 D2 jm jl k7 (uS (uS (uS j9 jf.1) ja.1) (λ z hz=>q0w P hx1S z (pTf hz)))
  (dU (dU (dU (hDC h8.2.1 j1) (hDsub h8.2.1 h8.1 (by simp) j1 j7)) (hDsub h8.2.1 h8.2.1 (by simp) j1 j6)) (hDP h8.2.1 j1 (sUr.trans sUl)))
  (dU (dU (dU (hDC h8.2.2.2 h9) (hDsub h8.2.2.2 h8.1 (by simp [h14.symm]) h9 j7)) (hDsub h8.2.2.2 h8.2.1 (by simp [h24.symm]) h9 j6)) (hDP h8.2.2.2 h9 sUr))
  (hDfull h8.2.1 h8.2.2.2 h24 j1 h9) (hWbd (Db:=m*D) (by
   have hc1:=cUl (C∪F1∪F2) P.support.toFinset;have hc2:=cUl (C∪F1) F2;have hc3:=cUl C F1;have hc4:=q0y P
   rw[ja.2.2.1] at hc2;rw[jf.2.2.1] at hc3;dsimp only[W2];nlinarith only[hc1,hc2,hc3,hc4,hC_card_le_m,hP_len,jg,hD1])
   k7 (by dsimp only[D2];ring))
 let A:=(P.support.toFinset∪Q.support.toFinset∪C) \ {x1,x2}
 have hDA:∀ {F:FS V},F⊆W1->F⊆W2->Disjoint F C->Disjoint A F:=λ hFW1 hFW2 hFC=>rD λ z hzA hzF=>by
  obtain ⟨zo,jd⟩:=pS hzA;have j5:z≠x1:=λ h=>jd (by simp [h]);have j2:z≠x2:=λ h=>jd (by simp [h])
  rcases pU zo with h1 | js
  . rcases pU h1 with wq | zp
    . rcases jk z (pTf wq) (hFW1 hzF) with rfl | rfl;exact j5 rfl;exact pD hFC hzF jp
    . rcases k6 z (pTf zp) (hFW2 hzF) with rfl | rfl;exact j2 rfl;exact pD hFC hzF jh
  . exact pD hFC hzF js
 have kw:∀ w∈P.support,w∈Q.support->False:=λ w w6 hwQ=>by
  rcases k6 w hwQ (mUr _ (rT w6)) with h2 | h4
  . rw[h2] at w6;rcases jk x2 w6 (mUl _ (mUl _ (mUr _ ja.2.1))) with h | h;exact hx12 h.symm;exact hx2C (h ▸ jp)
  . rw[h4] at w6;rcases jk x4 w6 (mUl _ (mUl _ (mUl _ (mUl _ jh)))) with h | h;exact hx1C (h ▸ jh);exact z7 h.symm
 have kv:∀ (R:(q3 H S).Walk x3 x4),R.IsPath->(∀ w∈R.support,w∈c.support)->
   ∃ p:(q3 H (A∪{x1,x2})).Walk x1 x2,p.IsPath/\p.length=P.length+R.length+Q.length:=by
  intro R wb jj
  have ku:=q0x P R wh wb λ w w6 z8=>by
   rcases jk w w6 (mUl _ (mUl _ (mUl _ (mUl _ (rT (jj w z8)))))) with rfl | rfl;exact absurd (rT (jj w z8)) hx1C;rfl
  have kh:=q0x (P.append R) Q.reverse ku wg.reverse λ w ws w5=>by
   rw[q0q] at w5;rw[wSa] at ws;rcases ws with w6 | z8;exact (kw w w6 w5).elim
   rcases k6 w w5 (mUl _ (mUl _ (mUl _ (rT (jj w z8))))) with rfl | rfl;exact absurd (rT (jj w z8)) hx2C;rfl
  refine ⟨q0r ((P.append R).append Q.reverse) (λ w hw=>by
   by_cases h12:w∈({x1,x2}:FS V);exact mUr _ h12
   refine mUl _ (rS ⟨?_,h12⟩);rw[wSa,wSa,q0q] at hw;rcases hw with (hP | hR) | hQ
   exact mUl _ (mUl _ (rT hP));exact mUr _ (rT (jj w hR));exact mUl _ (mUr _ (rT hQ))),
   q0v _ _ kh,by rw[q0t,wLa,wLa,wLr]⟩
 exact ⟨F1,F2,A,P.length+R1.length+Q.length,⟨sS.trans (uS (uS (λ z hz=>q0w P hx1S z (pTf hz)) (λ z hz=>q0w Q hx2S z (pTf hz))) j9),
  hDA (sUr.trans (sUl.trans (sUl.trans sUl))) (sUr.trans (sUl.trans sUl)) (hDCF h8.1 hx1C j7),
  hDA (sUr.trans (sUl.trans sUl)) (sUr.trans sUl) (hDCF h8.2.1 hx2C j6),
  hDfull h8.1 h8.2.1 hx12 j7 j6,jf,ja,
  by have:=cL (sS (s:=P.support.toFinset∪Q.support.toFinset∪C) (t:={x1,x2}));have:=cUl (P.support.toFinset∪Q.support.toFinset) C;have:=cUl P.support.toFinset Q.support.toFinset;have:=q0y P;have:=q0y Q;dsimp only[A];omega,
  λ i hi=>by
   rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
   . obtain ⟨p,hp,zu⟩:=kv R1 kt we;exact ⟨p,hp,by omega⟩
   . obtain ⟨p,hp,zu⟩:=kv R2 ks wc;have:R2.length=R1.length+2:=by dsimp [i0,j0] at wf wd;omega
     exact ⟨p,hp,by omega⟩⟩,
  λ z hz=>rS ⟨mUr _ hz,λ h=>by simp only[mem_insert,mSg] at h;rcases h with rfl | rfl;exact hx1C hz;exact hx2C hz⟩⟩
def q1o {V:Type*} (H:SG V) (S U U1 L:FS V)
  (m_rob m_min l0 q:ℕ)
  (v1 v2:Fin q->V) (F1 F2 A:Fin q->FS V) (mA lA:Fin q->ℕ):Prop :=
 (∀ i,m_min<=mA i/\mA i<=m_rob) /\
 (∀ i,q1h H (S \ U) (mA i^2) (mA i) 1 (v1 i) (F1 i) (v2 i) (F2 i) (A i) (lA i)) /\
 (∀ i,F1 i∪F2 i⊆S \ L) /\
 (∀ i,Disjoint (qs H (S \ L) (10*l0) (F1 i∪F2 i)) (U1 \ L)) /\
 (∀ i j,i≠j->Disjoint (qs H (S \ L) (5*l0) (F1 i∪F2 i)) (qs H (S \ L) (5*l0) (F1 j∪F2 j)))
lemma q1q {V:Type*} {H:SG V} {S U Forb:FS V} {v x:V} {D m_rob:ℕ} (hD1:1<=D) (hUS:U⊆S) (j1:v∈S \ U) (P:(q3 H (S \ U)).Walk v x) (j3:P.length+1<=2*m_rob) (hdeg:#Forb+D<=#(S.filter (H.Adj x))) (h7:U⊆Forb) (hP_Forb:P.support.toFinset⊆Forb) : ∃ F:FS V,q0z H (S \ U) v D (2*m_rob) F/\Disjoint F (Forb \ P.support.toFinset):=by
 have jc:D<=#((S.filter (H.Adj x)) \ Forb):=by
  have h1:=cSd (S.filter (H.Adj x)) Forb;have h2:=cL (inter_subset_right (s₁:=S.filter (H.Adj x)) (s₂:=Forb));omega
 obtain ⟨X,h6,j0⟩:=exists_subset_card_eq jc
 have j2:X⊆S \ U:=λ z hz=>by
  obtain ⟨hzN,h8⟩:=pS (h6 hz);exact rS ⟨(pF hzN).1,λ hU=>h8 (h7 hU)⟩
 let h0:={x}∪X;have ja:x∈S \ U:=q0w P j1 x (wEm P);have h5:h0⊆S \ U:=uS (sSm ja) j2
 have h3:h0⊆qs H h0 1 {x}:=λ z hz=>by
  have jb:x∈qs H h0 0 {x}:=rI ⟨mSs x,mUl _ (mSs x)⟩
  rcases pU hz with h1 | h2
  . exact mUl _ (pSg h1 ▸ jb)
  .
   by_cases j7:z=x
   . exact mUl _ (j7 ▸ jb)
   .
    exact mUr _ ((qo H h0 _ z).mpr
     ⟨mUr _ h2,λ h=>j7 (pSg (pI h).1),
      x,jb,(pF (pS (h6 h2)).1).2⟩)
 have h9:=q0F P j1 le_rfl h5 (mUl _ (mSs x)) h3
 have j6:D<=#(P.support.toFinset∪h0) :=
  j0 ▸ cL (sUr.trans sUr)
 obtain ⟨F,j4,j5⟩:=q0E h9 hD1 j6;refine ⟨F,q0B j5 j3,rD λ z hzF hzForb=>?_⟩
 obtain ⟨j9,h4⟩:=pS hzForb
 rcases pU (j4 hzF) with hzp | hzf
 . exact h4 hzp
 .
  rcases pU hzf with j7 | hzX
  . have j8:z=x:=pSg j7;rw[j8] at h4;exact h4 (rT (wEm P))
  . exact (pS (h6 hzX)).2 j9
lemma q1_G2 {V:Type*} {K:ℕ} {H:SG V} {S U B C:FS V} {D m_rob l0 mA:ℕ} {vb:V} {Fb:FS V}
  (hD1:1<=D) (hDK:(D:O)<=(log (#S:O))^K) (hln4:4<=log (#S:O)) (hl0:10*l0+2<=m_rob) (hmA:mA<=m_rob)
  (hFb:q0z H (S \ U) vb (mA^2) mA Fb) (hsub:Fb⊆S \ (U∪B∪C))
  (hsz:(log (#S:O))^(K+10)<=(#(qs H (S \ (U∪B∪C)) l0 Fb):O)) :
  ∃ G2:FS V,G2⊆qs H (S \ (U∪B∪C)) l0 Fb/\q0z H (S \ U) vb D (2*m_rob) G2/\Disjoint G2 (B∪C):=by
 let h0:=S \ (U∪B∪C)
 have hD:D<=#(qs H h0 l0 Fb):=by exact_mod_cast (hDK.trans (pLr (by linarith only[hln4]) (by omega))).trans hsz
 have jf:q0z H (S \ U) vb #(qs H h0 l0 Fb) (2*m_rob) (qs H h0 l0 Fb):=by
  have hFbB:Fb⊆qs H h0 l0 Fb:=λ w hw=>qu H h0 (Nat.zero_le l0) Fb (rI ⟨hw,hsub hw⟩)
  refine ⟨(qt H h0 l0 Fb).trans λ w hw=>rS ⟨(pS hw).1,λ hU=>(pS hw).2 (mUl _ (mUl _ hU))⟩,hFbB hFb.2.1,rfl,λ u hu=>?_⟩
  obtain ⟨b0,hb0,q0,_,hq0l,jt⟩:=qB hu;obtain ⟨s2,_,hs2l⟩:=q0C hFb (pI hb0).1
  have jh:=qA (mSs vb) (hFbB hFb.2.1) ((q0r s2 (λ w hw=>hFbB (q0w s2 hFb.2.1 w hw))).append (q0r q0 jt))
  rw[wLa,q0t,q0t] at jh;exact qu H _ (by omega) _ jh
 obtain ⟨G2,j5,h9⟩:=q0E jf hD1 hD
 refine ⟨G2,j5,h9,rD λ z hz2 hzBC=>?_⟩
 have j8:=qt H h0 l0 Fb (j5 hz2);rcases pU hzBC with hB | hC;exact (pS j8).2 (mUl _ (mUr _ hB));exact (pS j8).2 (mUr _ hC)

lemma q1_QP {V:Type*} {H:SG V} {S U:FS V} {D m k l:ℕ} {va vb a x:V} {Fa Fb A:FS V}
  (h0:q1h H (S \ U) D m k va Fa vb Fb A l) (ha:a∈Fa)
  (Q:(q3 H Fa).Walk va a) (P:(q3 H (S \ (U∪A))).Walk a x)
  (hPA:∀ w∈P.support,w∈Fa∪Fb->w=a) (B0:FS V) (hQsub:Q.support.toFinset⊆B0) :
  ∃ QP:(q3 H (S \ U)).Walk va x,QP.length<=Q.length+P.length/\
   QP.support.toFinset⊆B0∪(P.support.toFinset \ (B0∪Fb))/\Disjoint QP.support.toFinset A:=by
 have hQ:∀ w∈Q.support,w∈S \ U:=λ w hw=>h0.2.2.2.2.1.1 (q0w Q h0.2.2.2.2.1.2.1 w hw)
 have hP:∀ w∈P.support,w∈S \ (U∪A):=λ w hw=>q0w P (q1h_sub h0 (mUl _ ha)) w hw
 let QP:=(q0r Q hQ).append (q0r P (λ w hw=>rS ⟨(pS (hP w hw)).1,λ hU=>(pS (hP w hw)).2 (mUl _ hU)⟩))
 refine ⟨QP,by dsimp only[QP];rw[wLa,q0t,q0t],λ w hw=>?_,rD λ w hw hA=>?_⟩
 . dsimp only[QP] at hw;rw[mT,wSa,q0s,q0s] at hw
   rcases hw with h1 | h2;exact mUl _ (hQsub (rT h1))
   by_cases hB:w∈B0;exact mUl _ hB
   exact mUr _ (rS ⟨rT h2,λ h=>by rcases pU h with h1 | h2';exact hB h1;exact pD h0.2.2.2.1 ha (hPA w h2 (mUr _ h2') ▸ h2')⟩)
 . dsimp only[QP] at hw;rw[mT,wSa,q0s,q0s] at hw
   rcases hw with h1 | h2;exact pD h0.2.1 hA (q0w Q h0.2.2.2.2.1.2.1 w h1)
   exact (pS (hP w h2)).2 (mUr _ hA)

def q1Hnb {V:Type*} (K:ℕ) (H:SG V) (S U:FS V) (d l0 d_nb:ℕ):Prop:=
 ∀ {ι:Type} (I:FS ι) (As Bs Cs:ι->FS V),
  (#S:O)^(1/8:O)<=(#I:O)->(∀ i∈I,d_nb<=#(As i))->
  (∀ i∈I,As i⊆S \ U/\Bs i⊆S \ U/\Cs i⊆S \ U/\Disjoint (Bs i∪Cs i) (As i))->
  (∀ i∈I,(#(Bs i):O)<=(#(As i):O)/(log (#(As i):O))^10)->
  (∀ i∈I,q06 H (S \ (U∪Bs i)) (As i) (Cs i) 4)->
  (∀ i∈I,∀ v∈qs H (S \ (U∪Bs i∪Cs i)) l0 (As i),(#(U.filter (H.Adj v)):O)<=(d:O)/2)->
  (∀ i∈I,∀ j∈I,i≠j->Disjoint (qs H (S \ (U∪Bs i∪Cs i)) l0 (As i)) (qs H (S \ (U∪Bs j∪Cs j)) l0 (As j)))->
  ∃ i∈I,(log (#S:O))^(K+10)<=(#(qs H (S \ (U∪Bs i∪Cs i)) l0 (As i)):O)

lemma q1_hnb {V:Type*} {K:ℕ} {H:SG V} {S U U0 U1 L:FS V} {d m_rob m_min l0 d_nb q:ℕ}
  {v1 v2:Fin q->V} {F1 F2 A:Fin q->FS V} {mA lA:Fin q->ℕ}
  (hU0:U0=(S \ U).filter (λ v=>d/2<=#(U.filter (H.Adj v)))) (hU1:U1=U∪U0)
  (h3:q1o H S U U1 L m_rob m_min l0 q v1 v2 F1 F2 A mA lA)
  (hnb:q1Hnb K H S U d l0 d_nb)
  {ι:Type} (I:FS ι) (idx:ι->Fin q) (hinj:∀ i∈I,∀ j∈I,idx i=idx j->i=j)
  (As Bs Cs:ι->FS V)
  (hI:(#S:O)^(1/8:O)<=(#I:O)) (hAd:∀ i∈I,d_nb<=#(As i))
  (hAsub:∀ i∈I,As i⊆F1 (idx i)∪F2 (idx i)) (hBsub:∀ i∈I,Bs i⊆S \ U) (hCsub:∀ i∈I,Cs i⊆S \ U)
  (hDisj:∀ i∈I,Disjoint (Bs i∪Cs i) (As i))
  (hBsz:∀ i∈I,(#(Bs i):O)<=(#(As i):O)/(log (#(As i):O))^10)
  (hC6:∀ i∈I,q06 H (S \ (U∪Bs i)) (As i) (Cs i) 4)
  (hbal:∀ i∈I,qs H (S \ (U∪Bs i∪Cs i)) l0 (As i)⊆qs H (S \ L) l0 (F1 (idx i)∪F2 (idx i))) :
  ∃ j∈I,(log (#S:O))^(K+10)<=(#(qs H (S \ (U∪Bs j∪Cs j)) l0 (As j)):O):=by
 let S':=S \ L
 refine hnb I As Bs Cs hI hAd
  (λ i hi=>⟨(hAsub i hi).trans (uS (h3.2.1 (idx i)).2.2.2.2.1.1 (h3.2.1 (idx i)).2.2.2.2.2.1.1),hBsub i hi,hCsub i hi,hDisj i hi⟩)
  hBsz hC6 (λ i hi v hv=>?_) (λ i hi j hj hij=>rD λ v hv1 hv2=>
   pD (h3.2.2.2.2 (idx i) (idx j) (λ h=>hij (hinj i hi j hj h))) (qu H S' (show l0<=5*l0 by omega) _ (hbal i hi hv1)) (qu H S' (show l0<=5*l0 by omega) _ (hbal j hj hv2)))
 have jc:=hbal i hi hv
 have j2:v ∉ U1 \ L:=pD (h3.2.2.2.1 (idx i)) (qu H S' (show l0<=10*l0 by omega) _ jc)
 have j3:v ∉ U0:=λ hv0=>j2 (rS ⟨hU1 ▸ mUr _ hv0,(pS (qt H S' l0 _ jc)).2⟩)
 have jt:v∈S \ U:=rS ⟨(pS (qt H S' l0 _ jc)).1,λ hU=>(pS (qt H _ l0 _ hv)).2 (mUl _ (mUl _ hU))⟩
 have hlt:#(U.filter (H.Adj v)) < d/2:=by by_contra hge;push Not at hge;exact j3 (hU0 ▸ rF ⟨jt,hge⟩)
 have h1:(#(U.filter (H.Adj v)):O)<=((d/2:ℕ):O):=by exact_mod_cast hlt.le
 have h2:2*((d/2:ℕ):O)<=(d:O):=by exact_mod_cast Nat.mul_div_le d 2
 linarith only[h1,h2]

lemma q1_path_few {V:Type*} {K:ℕ} {H:SG V} {S U U0 U1 L:FS V} {d m_rob m_min l0 d_nb q plen:ℕ}
  {v1 v2:Fin q->V} {F1 F2 A:Fin q->FS V} {mA lA:Fin q->ℕ}
  (hU0:U0=(S \ U).filter (λ v=>d/2<=#(U.filter (H.Adj v)))) (hU1:U1=U∪U0)
  (hm_min1:1<=m_min) (h3:q1o H S U U1 L m_rob m_min l0 q v1 v2 F1 F2 A mA lA)
  (jmA:∀ i:Fin q,d_nb<=(mA i)^2/\(20*(mA i:O)<=((mA i^2:ℕ):O)/(log ((mA i^2:ℕ):O))^10))
  (hnb:q1Hnb K H S U d l0 d_nb)
  (I0:FS (Fin q)) (T:Fin q->FS V) (bx:V->FS V)
  (hTsub:∀ i∈I0,T i⊆S \ (U∪A i))
  (hbx:∀ i∈I0,∀ x∈T i,bx x⊆S \ U/\(bx x).card<=1/\Disjoint (bx x) (F1 i∪F2 i))
  (hbal:∀ i∈I0,∀ (va vb a x:V) (Fa Fb:FS V) (P':(q3 H (S \ (U∪A i))).Walk a x) (Q:(q3 H Fa).Walk va a),
    q1h H (S \ U) (mA i^2) (mA i) 1 va Fa vb Fb (A i) (lA i)->Fa∪Fb=F1 i∪F2 i->a∈Fa->x∈T i->
    P'.length<=plen->Q.length<=mA i->(∀ w∈P'.support,w∈Fa∪Fb->w=a)->
    qs H (S \ (U∪(A i∪Q.support.toFinset∪bx x)∪(P'.support.toFinset \ ((A i∪Q.support.toFinset∪bx x)∪Fb)))) l0 Fb⊆qs H (S \ L) l0 (F1 i∪F2 i))
  (hkill:∀ j∈I0,∀ (va vb a x:V) (Fa Fb:FS V) (P':(q3 H (S \ (U∪A j))).Walk a x) (Q:(q3 H Fa).Walk va a),
    q1h H (S \ U) (mA j^2) (mA j) 1 va Fa vb Fb (A j) (lA j)->Fa∪Fb=F1 j∪F2 j->a∈Fa->x∈T j->
    P'.length<=plen->Q.length<=mA j->(∀ w∈P'.support,w∈Fa∪Fb->w=a)->
    (log (#S:O))^(K+10)<=(#(qs H (S \ (U∪(A j∪Q.support.toFinset∪bx x)∪(P'.support.toFinset \ ((A j∪Q.support.toFinset∪bx x)∪Fb)))) l0 Fb):O)->False) :
  (#(I0.filter (λ i=>∃ a∈F1 i∪F2 i,∃ x∈T i,∃ p:(q3 H (S \ (U∪A i))).Walk a x,p.length<=plen)):O) < (#S:O)^(1/8:O):=by
 let j7:=I0.filter (λ i=>∃ a∈F1 i∪F2 i,∃ x∈T i,∃ p:(q3 H (S \ (U∪A i))).Walk a x,p.length<=plen)
 by_contra k6;push Not at k6
 have jj:∀ i∈j7,∃ (va vb a x:V) (Fa Fb:FS V) (P':(q3 H (S \ (U∪A i))).Walk a x) (Q:(q3 H Fa).Walk va a),
   q1h H (S \ U) (mA i^2) (mA i) 1 va Fa vb Fb (A i) (lA i)/\Fa∪Fb=F1 i∪F2 i/\a∈Fa/\x∈T i/\
   P'.IsPath/\P'.length<=plen/\Q.IsPath/\Q.length<=mA i/\(∀ w∈P'.support,w∈Fa∪Fb->w=a)/\
   (∀ a'∈Fa∪Fb,∀ x'∈T i,∀ r:(q3 H (S \ (U∪A i))).Walk a' x',P'.length<=r.length):=by
  intro i hi;obtain ⟨hi0,hex⟩:=pF hi
  obtain ⟨a,x,ha,hx,P',jl,jm,jn,_,j6⟩:=qE (q1h_sub (h3.2.1 i)) (hTsub i hi0) hex
  rcases pU ha with k8 | k7
  . obtain ⟨Q,k3,k4⟩:=q0C (h3.2.1 i).2.2.2.2.1 k8
    exact ⟨v1 i,v2 i,a,x,F1 i,F2 i,P',Q,h3.2.1 i,rfl,k8,hx,jl,jm,k3,k4,jn,λ a' ha' b' hb'=>j6 a' b' ha' hb'⟩
  . obtain ⟨Q,k3,k4⟩:=q0C (h3.2.1 i).2.2.2.2.2.1 k7
    exact ⟨v2 i,v1 i,a,x,F2 i,F1 i,P',Q,q1i (h3.2.1 i),union_comm _ _,k7,hx,jl,jm,k3,k4,
     λ w hw h=>jn w hw (by rwa [union_comm]),λ a' ha' b' hb'=>j6 a' b' (by rwa [union_comm]) hb'⟩
 let ι:={i:Fin q // i∈j7}
 choose va vb a x Fa Fb P' Q hadj hFeq ha hx hP'p hP'l hQp hQl hP'A hP'min using λ i:ι=>jj i.1 i.2
 let As:ι->FS V:=λ i=>Fb i
 let Bs:ι->FS V:=λ i=>A i.1∪(Q i).support.toFinset∪bx (x i)
 let Cs:ι->FS V:=λ i=>(P' i).support.toFinset \ (Bs i∪As i)
 have hFBdisj:∀ i:ι,Disjoint (Bs i) (As i):=λ i=>
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨(hadj i).2.2.1,
   disjoint_of_subset_left (λ z hz=>q0w (Q i) (hadj i).2.2.2.2.1.2.1 z (pTf hz)) (hadj i).2.2.2.1⟩,
   disjoint_of_subset_right (hFeq i ▸ sUr) (hbx i.1 (pF i.2).1 (x i) (hx i)).2.2⟩
 obtain ⟨j,_,jd⟩:=q1_hnb hU0 hU1 h3 hnb (univ:FS ι) Subtype.val (λ _ _ _ _ h=>Subtype.ext h) As Bs Cs
  (by have hcard:#(univ:FS ι)=#j7:=by simp [ι]
      rw[hcard];exact k6)
  (λ i _=>by rw[(hadj i).2.2.2.2.2.1.2.2.1];exact (jmA i.1).1)
  (λ i _=>hFeq i ▸ sUr)
  (λ i _=>uS (uS (hadj i).1 (λ z hz=>(hadj i).2.2.2.2.1.1 (q0w (Q i) (hadj i).2.2.2.2.1.2.1 z (pTf hz)))) (hbx i.1 (pF i.2).1 (x i) (hx i)).1)
  (λ i _=>sS.trans λ z hz=>let h1:=q0w (P' i) (q1h_sub (hadj i) (mUl _ (ha i))) z (pTf hz);rS ⟨(pS h1).1,λ hU=>(pS h1).2 (mUl _ hU)⟩)
  (λ i _=>disjoint_union_left.mpr ⟨hFBdisj i,rD λ z hzC hzA=>(pS hzC).2 (mUr _ hzA)⟩)
  (λ i _=>by
   rw[(hadj i).2.2.2.2.2.1.2.2.1]
   have hBc:#(Bs i)<=20*mA i.1:=by
    have hc1:=cUl (A i.1∪(Q i).support.toFinset) (bx (x i));have hc2:=cUl (A i.1) (Q i).support.toFinset
    have hc3:=q0y (Q i);have hA:=(hadj i).2.2.2.2.2.2.1;have hQ:=hQl i;have hbx1:=(hbx i.1 (pF i.2).1 (x i) (hx i)).2.1
    have hm1:1<=mA i.1:=by have:=(h3.1 i.1).1;omega
    dsimp only[Bs];omega
   exact (by exact_mod_cast hBc:(#(Bs i):O)<=20*(mA i.1:O)).trans (jmA i.1).2)
  (λ i _ l hl1=>by
   let S1:=S \ (U∪Bs i);let E:=qn H S1 (qs H (S1 \ Cs i) (l - 1) (As i))
   have h9:S1⊆S \ (U∪A i.1):=sSs sR (union_subset_union_right (sUl.trans sUl))
   have hA2:As i⊆S1:=λ z hz=>rS ⟨(pS ((hadj i).2.2.2.2.2.1.1 hz)).1,λ h=>by rcases pU h with hU | hB;exact (pS ((hadj i).2.2.2.2.2.1.1 hz)).2 hU;exact pD (hFBdisj i) hB hz⟩
   have h3:=q0Q (P' i) E l (λ w hw hwE=>by
    obtain ⟨h5,_,u,j0,huw⟩:=(qo H S1 _ w).mp hwE;obtain ⟨a0,ha0,q0,_,hq0len,_⟩:=qB (qw H sS (l - 1) (As i) j0);have h4:a0∈As i:=(pI ha0).1
    let h0:(q3 H (S \ (U∪A i.1))).Walk a0 w:=(q0r q0 λ z hz=>h9 (q0w q0 (hA2 h4) z hz)).concat (q0o huw (h9 (qt H S1 (l - 1) (As i) (qw H sS _ _ j0))) (h9 h5))
    have hle:=hP'min i a0 (mUr _ h4) (x i) (hx i) (h0.append ((P' i).dropUntil w hw))
    have hspec:((P' i).takeUntil w hw).length+((P' i).dropUntil w hw).length=(P' i).length:=by rw[<- wLa,take_spec (P' i) hw]
    have hq_len:h0.length<=l:=by dsimp only[h0];rw[length_concat,q0t];omega
    rw[wLa] at hle;omega)
   exact (cL (inter_subset_inter_left sS)).trans (h3.trans (by omega)))
  (λ i _=>hbal i.1 (pF i.2).1 (va i) (vb i) (a i) (x i) (Fa i) (Fb i) (P' i) (Q i) (hadj i) (hFeq i) (ha i) (hx i) (hP'l i) (hQl i) (hP'A i))
 exact hkill j.1 (pF j.2).1 (va j) (vb j) (a j) (x j) (Fa j) (Fb j) (P' j) (Q j) (hadj j) (hFeq j) (ha j) (hx j) (hP'l j) (hQl j) (hP'A j) jd

set_option maxHeartbeats 2000000 in
lemma q1B {e2:O} {K:ℕ} (jd:0 < e2) (kl:e2<=1/25) (hK:1<=K) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} [Fintype V] (H:SG V) (S U:FS V) (wa:V->Bool) (d D:ℕ),
   d0<=d->d<=#S->qk H wa->qQ H S (1/100) (e2*(d:O))->(∀ v∈S,d<=dS H S v)->¬ qH H S (d/2)->
   1<=D->(D:O)<=(log (#S:O))^K->U⊆S->#U<=10*D->
   let m_rob:=floor (21000*(log (#S:O))^3)
   ∃ (v1:V) (F1:FS V) (v2:V) (F2 A:FS V) (l:ℕ),q1h H (S \ U) D (2*m_rob) 1 v1 F1 v2 F2 A l:=by
 have k5:(0:O) < 1/100:=by norm_num
 have k4:(1/100:O) < 1:=by norm_num
 have wm:e2 < 1/5:=by linarith
 have j6:e2 < 1:=by linarith
 obtain ⟨kg,_,we⟩:=q1n (e1:=99/10000) (e2:=e2) (K:=7) (by norm_num) (by norm_num) jd j6 (by omega)
 obtain ⟨kf,h9,wd⟩:=q1n (e1:=1/100) (e2:=e2) (K:=1) k5 k4 jd j6 (by omega)
 obtain ⟨jp,_,wv⟩:=q0n (e1:=1/100) (e2:=e2) (k:=K+10) k5 k4 jd wm
 obtain ⟨kh,_,wl⟩:=q1b k5 k4 jd kl
 obtain ⟨w8,_,hnc⟩:=q0g k5 k4 jd j6
 -- Inline q1t asymptotics
 obtain ⟨M0,_,hM⟩:=ev_d0 ((eGe (max (sqrt (jp:O)+1) (exp 6))).and <| ev_q1 (C:=20*2^10) 10)
 let ji:ℕ:=max 100 (ceil (M0:O))
 have h15l:0 < log (15/2):=lPs (by norm_num)
 have hlog64:Filter.Tendsto (λ x:O=>log (x/64 - 2)) atTop atTop:=
  tL.comp (Filter.Tendsto.atTop_add (Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id) tendsto_const_nhds)
 obtain ⟨B0,_,hB⟩:=ev_d0 (
  (eGe (max (64*(max kg kf:O)+128) (max (64*(20000*(log (15/2))^2/e2+1)+1000) (64*(exp 2+3)+1000)))).and <|
  (hlog64.eventually_ge_atTop ((ji:O)+2)).and <| (lGe 4).and <| (ev_ll 1).and <|
  (ev_lp (C:=(200/(99/10000:O))^2) (a:=6) (b:=7) (by omega)).and <|
  (ev_q1 (C:=8) 1).and <| (ev_q1 (C:=400) (2*K)).and <| (ev_q4 (C:=10) K).and <| (ev_q2 (C:=10) 20 3 (by omega)).and <|
  (ev_lp (C:=10*21000^2) (a:=K+6) (b:=K+10) (by omega)).and <| (ev_q1 (C:=25) (K+10)).and <|
  (q01 (C:=400) (2*K) (β:=1/3) (by norm_num)).and <| (q01 (C:=6*21000^2) 6 (β:=1/12) (by norm_num)).and <|
  (ev_pow_ll (C1:=4200000) (C2:=10) (by norm_num) (by norm_num) (K+3) 20 (β:=1/4) (by norm_num)).and <|
  (q01 (C:=4200000) (K+3) (β:=1/6) (by norm_num)).and <| (ev_rp (C:=16) (a:=3/4) (b:=1) (by norm_num)).and <|
  (q01 (C:=20000) 2 (β:=1/4) (by norm_num)).and <| ev_rp (C:=4) (a:=1/8) (b:=1/4) (by norm_num))
 let w9:=max (max (max jp kh) w8) (64*B0+192)
 refine ⟨max 1000 w9,lT (by omega) (lMl _ _),λ{V} _ H S U wa d D hd hdn hbip hexp hmindeg hnoK2 hD1 hDK hUS hUcard=>?_⟩
 have j9:jp<=d:=lT (lMl _ _) (lT (lMl _ _) (lT (lMl _ _) ((lMr _ _).trans hd)))
 have jm:kh<=d:=lT (lMr _ _) (lT (lMl _ _) (lT (lMl _ _) ((lMr _ _).trans hd)))
 have js:w8<=d:=lT (lMr _ _) (lT (lMl _ _) ((lMr _ _).trans hd))
 have k7:B0<=d/64 - 1:=by have:64*B0+192<=d:=(lMr _ _).trans ((lMr _ _).trans hd);omega
 have kn:1000<=d:=lT (lMl _ _) hd
 set n:O:=(#S:O);set m_rob:=floor (21000*(log n)^3);set D_:=200*m_rob*D;set l0:=floor ((log (log n))^20)
 let L:=S.filter (λ v=>D_<=dS H S v);let S':=S \ L
 obtain ⟨hxbd,hl64d,_⟩:=hB (d:O) (by exact_mod_cast (by omega:B0<=d))
 obtain ⟨hxb,_,h6,hll,_,h2l,h2K,ks,hll20,hK10,hK10x,h2K3,h612,hpow,hK36,h16r,h20k,h4r⟩:=hB n (by dsimp only[n];exact_mod_cast (by omega:B0<=#S))
 rw[r1] at h16r;rw[pow_one] at h2l
 have w4:64*(max kg kf:O)+128<=(d:O):=lT (lMl _ _) hxbd
 have hx2d:64*(20000*(log (15/2))^2/e2+1)+1000<=(d:O):=lT (lMl _ _) (lT (lMr _ _) hxbd)
 have hx3d:64*(exp 2+3)+1000<=(d:O):=lT (lMr _ _) (lT (lMr _ _) hxbd)
 have k6:exp 2<=(d:O)/64 - 3:=by linarith only[hx3d]
 have j4:1<=(1/100:O)*(e2*((d:O)/64 - 1)/2)*((1/100:O)/(log (15/2))^2):=by
  have h2:=mlL (show 20000*(log (15/2))^2/e2<=(d:O)/64 - 1 by linarith only[hx2d]) jd.le;rw[mul_div_cancel₀ _ jd.ne'] at h2
  have h3:=dLr h2 (show (0:O)<=20000*(log (15/2))^2 by positivity)
  linarith only[h3,show 20000*(log (15/2))^2/(20000*(log (15/2))^2)=1 by field_simp,show e2*((d:O)/64 - 1)/(20000*(log (15/2))^2)=(1/100:O)*(e2*((d:O)/64 - 1)/2)*((1/100:O)/(log (15/2))^2) by field_simp;ring]
 have jl:(ji:O)+1<=200/(99/10000:O)*(log ((d:O)/64 - 2))^3:=by
  have h1:1<=log ((d:O)/64 - 2):=by linarith only[hl64d,nCn (α:=O) ji]
  have h2:=lT (pow_one _).symm.le (pLr h1 (by omega:1<=3));linarith only[hl64d,h2]
 have hx1000:1000<=n:=by have:=lT (lMr _ _) (lT (lMr _ _) hxb);linarith only[this,ePp 2]
 have hx0:0 < n:=by linarith only[hx1000]
 have hbase_eq:200*(21000*(log n)^3)*(log n)^K=4200000*(log n)^(K+3):=by rw[pow_add];ring
 have hpow_le:(200*(21000*(log n)^3)*(log n)^K+1)^(10*(log (log n))^20)<=n^(1/4:O):=by rw[hbase_eq];exact hpow
 have h3sq:n^(1/4:O)*(3*(21000*(log n)^3)^2)<=n^(1/3:O)/2:=by
  have h1:=mlL (show 3*(21000*(log n)^3)^2<=n^(1/12:O)/2 by linarith only[h612,show 3*(21000*(log n)^3)^2=3*21000^2*(log n)^6 by ring]) (rNn hx0.le (1/4:O))
  have hadd:n^(1/4:O)*n^(1/12:O)=n^(1/3:O):=by rw[<- rpow_add hx0];norm_num
  linarith only[h1,hadd,show n^(1/4:O)*(n^(1/12:O)/2)=n^(1/4:O)*n^(1/12:O)/2 by ring]
 have kr:(200*(log n)^(2*K)+n^(1/4:O)*(3*(21000*(log n)^3)^2))*(200*(21000*(log n)^3)*(log n)^K+1)^(10*(log (log n))^20)*(200*(21000*(log n)^3)*(log n)^K)<=n/16:=by
  have h1:=mLm (mLm (by linarith only[h2K3,h3sq]:200*(log n)^(2*K)+n^(1/4:O)*(3*(21000*(log n)^3)^2)<=n^(1/3:O)) hpow_le (by positivity) (by positivity)) (by rw[hbase_eq];exact hK36:200*(21000*(log n)^3)*(log n)^K<=n^(1/6:O)) (by positivity) (by positivity)
  have h2:n^(1/3:O)*n^(1/4:O)*n^(1/6:O)=n^(3/4:O):=by rw[<- rpow_add hx0,<- rpow_add hx0];norm_num
  linarith only[h1,h2,h16r]
 have kq:10*(log n)^K+n^(1/4:O)*(3*(21000*(log n)^3)^2)*(1+(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20))<=(1/100:O)*n/(100*(log n)^2):=by
  have hpow1_le:(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20)<=n^(1/4:O):=(rLe (by have:(0:O)<=200*(21000*(log n)^3)*(log n)^K:=(by positivity);linarith only[this]) (by have:(0:O)<=(log (log n))^20:=(by positivity);linarith only[this])).trans hpow_le
  have h10K:10*(log n)^K<=n^(1/3:O):=by have h1:=(pLr (by linarith only[h6]:1<=log n) (by omega:K<=2*K));have:(0:O)<=(log n)^K:=(by positivity);linarith only[h2K3,this,h1]
  have h1p:1+(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20)<=2*n^(1/4:O):=by have:(1:O)<=n^(1/4:O):=Real.one_le_rpow (by linarith only[hx1000]) (by norm_num);linarith only[hpow1_le,this]
  have hprod:=mLm h3sq h1p (by positivity) (by positivity)
  have hadd1:n^(1/3:O)*n^(1/4:O)=n^(7/12:O):=by rw[<- rpow_add hx0];norm_num
  have h1:10*(log n)^K+n^(1/4:O)*(3*(21000*(log n)^3)^2)*(1+(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20))<=2*n^(3/4:O):=by
   linarith only[h10K,hprod,hadd1,rLe (by linarith only[hx1000]) (show (7/12:O)<=3/4 by norm_num),rLe (by linarith only[hx1000]) (show (1/3:O)<=3/4 by norm_num),show n^(1/3:O)/2*(2*n^(1/4:O))=n^(1/3:O)*n^(1/4:O) by ring]
  rw[lDi (by positivity)];have:=mlL h20k (rNn hx0.le (3/4:O));have hadd2:n^(3/4:O)*n^(1/4:O)=n:=(by rw[<- rpow_add hx0];norm_num)
  have hm:=mlR h1 (show (0:O)<=100*(log n)^2 by positivity);linarith only[this,hadd2,hm,show 2*n^(3/4:O)*(100*(log n)^2)=1/100*(n^(3/4:O)*(20000*(log n)^2)) by ring]
 have k0:200*(log n)^(2*K)<=n/2:=by linarith only[h2K]
 have kx:10*(log (log n))^20+2<=21000*(log n)^3 - 2:=by linarith only[hll20,oLp (by linarith only[h6]:1<=log n) (n:=3)]
 have jh:10*(21000*(log n)^3)^2*(log n)^K<=(log n)^(K+10):=by linarith only[hK10,show 10*(21000*(log n)^3)^2*(log n)^K=10*21000^2*(log n)^(K+6) by rw[pow_add];ring]
 have jy:(log n)^(K+10)<=n/25:=by linarith only[hK10x]
 have h7:n^(1/8:O)<=n^(1/4:O)/4:=by linarith only[h4r]
 have hm_ub:(m_rob:O)<=21000*(log n)^3:=nFl (by positivity)
 have hm_lb:21000*(log n)^3 - 1 < (m_rob:O):=by linarith only[nL1 (21000*(log n)^3)]
 have hl0_ub:(l0:O)<=(log (log n))^20:=nFl (by positivity)
 have h8:10<=m_rob:=by have:(1:O)<=(log n)^3:=oLp (by linarith only[h6]);exact_mod_cast (show (10:O)<=(m_rob:O) by linarith only[hm_lb,this])
 have j3:10*l0+2<=m_rob:=by exact_mod_cast (show ((10*l0+2:ℕ):O)<=(m_rob:O) by push_cast;linarith only[hl0_ub,hm_lb,kx])
 have hD_ub:(D_:O)<=200*(21000*(log n)^3)*(log n)^K:=by dsimp only[D_];push_cast;have h:=mLm hm_ub hDK (nCn D) (by positivity);linarith only[h,show 200*(21000*(log n)^3)*(log n)^K=200*((21000*(log n)^3)*(log n)^K) by ring]
 by_contra j5
 let U0:=(S \ U).filter (λ v=>d/2<=#(U.filter (H.Adj v)));let U1:=U∪U0
 have hU0_card:#U0 < 100*D^2:=by
  by_contra kk;push Not at kk;have hU2:#U^2<=#U0:=(nPl hUcard 2).trans (by nlinarith)
  have hU0ne:U0.Nonempty:=card_pos.mp (by have:0<D^2:=Nat.pow_pos (by omega);omega)
  exact hnoK2 (qJ ((filter_subset _ _).trans sS) hUS (rD λ z hz1 hz2=>(pS (pF hz1).1).2 hz2) hU0ne hU2 (λ u hu=>(pF hu).2))
 have j7:U1⊆S:=uS hUS ((filter_subset _ _).trans sS)
 have ja:#U1<=200*D^2:=by have:=cUl U U0;nlinarith
 have jn:n*(d:O)/4<=∑ v∈S \ U,(dS H (S \ U) v:O):=by
  have jw:(#U1:O)<=n/2:=by have w7:(#U1:O)<=200*(D:O)^2:=(by exact_mod_cast ja);have h2':(D:O)^2<=(log n)^(2*K):=(by rw[mul_comm,pow_mul];exact pLl (nCn D) hDK 2);linarith only[w7,h2',k0]
  have jv:#U1<=#S:=cL j7
  have w7:(#S - #U1)*(d - (d/2 - 1))<=∑ v∈S \ U,dS H (S \ U) v:=calc
   (#S - #U1)*(d - (d/2 - 1))=#(S \ U1)*(d - (d/2 - 1)):=by rw[card_sdiff_of_subset j7]
   _=∑ _v∈S \ U1,(d - (d/2 - 1)):=by simp
   _<=∑ v∈S \ U1,dS H (S \ U) v:=sum_le_sum λ v hv=>by
    obtain ⟨wt,jq⟩:=pS hv;have wc:v∈S \ U:=rS ⟨wt,λ h=>jq (mUl _ h)⟩
    have ww:#(U.filter (H.Adj v)) < d/2:=by by_contra kk;push Not at kk;exact jq (mUr _ (rF ⟨wc,kk⟩))
    have hdv:=hmindeg v wt
    have jc:S.filter (H.Adj v)⊆(S \ U).filter (H.Adj v)∪U.filter (H.Adj v):=λ u hu=>by
     obtain ⟨huS,ws⟩:=pF hu;by_cases wu:u∈U;exact mUr _ (rF ⟨wu,ws⟩);exact mUl _ (rF ⟨rS ⟨huS,wu⟩,ws⟩)
    have h2:=(cL jc).trans (cUl _ _);unfold dS at hdv ⊢;omega
   _<=∑ v∈S \ U,dS H (S \ U) v:=sum_le_sum_of_subset_of_nonneg (sSs sR sUl) (λ _ _ _=>Nat.zero_le _)
  have w6:((#S - #U1:ℕ):O)*((d - (d/2 - 1):ℕ):O)<=∑ v∈S \ U,(dS H (S \ U) v:O):=by exact_mod_cast w7
  rw[Nat.cast_sub jv] at w6
  have je:(d:O)/2<=((d - (d/2 - 1):ℕ):O):=by have:(d:O)<=2*((d - (d/2 - 1):ℕ):O):=(by exact_mod_cast (show d<=2*(d - (d/2 - 1)) by omega));linarith only[this]
  have wj:=mLm (show n/2<=(#S:O) - (#U1:O) by dsimp only[n];linarith only[jw]) je (div_nonneg (nCn d) (by norm_num)) (by linarith only[jw,nCn (α:=O) #S])
  linarith only[wj,w6,show n/2*((d:O)/2)=n*(d:O)/4 by ring]
 let jk:ℕ->Prop:=λ q=>∃ v1 v2 F1 F2 A mA lA,q1o H S U U1 L m_rob ji l0 q v1 v2 F1 F2 A mA lA
 have jg:∀ q,jk q->q<=#S:=by
  rintro q ⟨v1,v2,F1,F2,A,mA,lA,h4⟩
  have wk:Injective v1:=λ i j hij=>by
   by_contra hne
   have mk:∀ r,v1 r∈qs H S' (5*l0) (F1 r∪F2 r):=λ r=>qu H S' (Nat.zero_le _) _ (rI ⟨mUl _ (h4.2.1 r).2.2.2.2.1.2.1,h4.2.2.1 r (mUl _ (h4.2.1 r).2.2.2.2.1.2.1)⟩)
   exact pD (h4.2.2.2.2 i j hne) (mk i) (hij ▸ mk j)
  calc q=#(univ.image v1):=by rw[card_image_of_injective _ wk];simp
   _<=#S:=cL (image_subset_iff.mpr λ i _=>sS ((h4.2.1 i).2.2.2.2.1.1 (h4.2.1 i).2.2.2.2.1.2.1))
 let Qs:=(range (#S+1)).filter jk
 have jx:Qs.Nonempty:=⟨0,rF ⟨mem_range.mpr (by omega),Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0⟩⟩
 have hqmem:=max'_mem Qs jx;set q:=Qs.max' jx
 obtain ⟨v1,v2,F1,F2,A,mA,lA,h4⟩:=(pF hqmem).2
 have ki:¬ jk (q+1):=λ h=>by have:=jg (q+1) h;have:=le_max' Qs (q+1) (rF ⟨mem_range.mpr (by omega),h⟩);omega
 clear_value q
 -- Inline q1s: show n^(1/4) <= q
 have w0:n^(1/4:O)<=(q:O):=by
  by_contra hq_lt;push Not at hq_lt
  have hd_tp1:kg<=d/64:=by have:(64*(kg:O)+128:O)<=(d:O):=lT (by gcongr;exact lMl _ _) w4;have:64*kg+128<=d:=(by exact_mod_cast this);omega
  have hd_tp2:kf<=d/64:=by have:(64*(kf:O)+128:O)<=(d:O):=lT (by gcongr;exact lMr _ _) w4;have:64*kf+128<=d:=(by exact_mod_cast this);omega
  have jb:((200*D^2+q*(3*m_rob^2))*((D_+1)^(10*l0)):O)*(D_:O)<=n*(d:O)/16:=by
   have h1:(200*(D:O)^2+(q:O)*(3*(m_rob:O)^2))<=200*(log n)^(2*K)+n^(1/4:O)*(3*(21000*(log n)^3)^2):=by
    have hD2:(D:O)^2<=(log n)^(2*K):=by rw[mul_comm,pow_mul];exact pLl (nCn D) hDK 2
    have hm2:(m_rob:O)^2<=(21000*(log n)^3)^2:=pLl (nCn m_rob) hm_ub 2
    have hqm:=mLm hq_lt.le (show 3*(m_rob:O)^2<=3*(21000*(log n)^3)^2 by linarith only[hm2]) (mul_nonneg (by norm_num) (sq_nonneg _)) (rNn hx0.le _);linarith only[hD2,hqm]
   have hpow':((D_:O)+1)^(10*l0)<=(200*(21000*(log n)^3)*(log n)^K+1)^(10*(log (log n))^20):=
    (pLl (add_nonneg (nCn D_) zero_le_one) (show (D_:O)+1<=200*(21000*(log n)^3)*(log n)^K+1 by linarith only[hD_ub]) _).trans (by rw[<- rN];exact rLe (by have:(0:O)<=200*(21000*(log n)^3)*(log n)^K:=(by positivity);linarith only[this]) (by push_cast;linarith only[hl0_ub]))
   have hLnn:0<=200*(log n)^(2*K)+n^(1/4:O)*(3*(21000*(log n)^3)^2):=add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only[h6]) _)) (mul_nonneg (rNn hx0.le _) (mul_nonneg (by norm_num) (sq_nonneg _)))
   have hpnn:0<=((D_:O)+1)^(10*l0):=pow_nonneg (add_nonneg (nCn D_) zero_le_one) _
   have hRnn:0<=(200*(log n)^(2*K)+n^(1/4:O)*(3*(21000*(log n)^3)^2))*(200*(21000*(log n)^3)*(log n)^K+1)^(10*(log (log n))^20):=
    mul_nonneg hLnn (rNn (by have:(0:O)<=200*(21000*(log n)^3)*(log n)^K:=(by positivity);linarith only[this]) _)
   have jv:=mLm (mLm h1 hpow' hpnn hLnn) hD_ub (nCn D_) hRnn
   have k2:n/16<=n*(d:O)/16:=by have hm:=mlL (show (1:O)<=(d:O) by exact_mod_cast (show 1<=d by omega)) (nCn (α:=O) #S);linarith only[hm]
   push_cast;exact jv.trans (kr.trans k2)
  have jy':1<=(1/100:O)*(e2*((d/64:ℕ):O)/2)*((1/100:O)/(log (15/2))^2):=by
   have k7':(d:O)/64 - 1<=((d/64:ℕ):O):=by have:(d:O)<=64*((d/64:ℕ):O)+64:=(by exact_mod_cast (show d<=64*(d/64)+64 by omega));linarith only[this]
   have k3:=mlR (mlL (mlL k7' jd.le) (by norm_num:(0:O)<=1/200)) (show (0:O)<=(1/100:O)/(log (15/2))^2 by positivity)
   linarith only[k3,j4,show (1/100:O)*(e2*((d:O)/64 - 1)/2)*((1/100:O)/(log (15/2))^2)=(1/200:O)*(e2*((d:O)/64 - 1))*((1/100:O)/(log (15/2))^2) by ring,show (1/100:O)*(e2*((d/64:ℕ):O)/2)*((1/100:O)/(log (15/2))^2)=(1/200:O)*(e2*((d/64:ℕ):O))*((1/100:O)/(log (15/2))^2) by ring]
  have hm_min_le:ji<=floor (200/(99/10000:O)*(log ((d/64 - 1:ℕ):O))^3):=nLf (by
   have jr':(d:O)/64 - 2<=((d/64 - 1:ℕ):O):=by have:(d:O)<=64*((d/64 - 1:ℕ):O)+128:=(by exact_mod_cast (show d<=64*(d/64 - 1)+128 by omega));linarith only[this]
   have j1:=lLl (by linarith only[k6,ePp 2]) jr'
   have jk':=pLl (lNn (by linarith only[k6,e1g,eLe.mpr (show (1:O)<=2 by norm_num)])) j1 3;linarith only[jl,jk'])
  have hj3:∀ k:ℕ,d/64 - 1<=k->k<=#S->((floor (200/(99/10000:O)*(log (k:O))^3):O)^2<=(log (k:O))^7)/\(floor (200/(99/10000:O)*(log (k:O))^3)<=m_rob)/\(2*log (k:O)/log ((d/64 - 1 - 1:ℕ):O)+6 < (k:O)):=λ k hk1 hk2=>by
   obtain ⟨_,_,jo,_,jw,jp',_⟩:=hB (k:O) (by exact_mod_cast k7.trans hk1);rw[pow_one] at jp'
   have jl':1 < log ((d/64 - 1 - 1:ℕ):O):=by
    rw[lIt (by exact_mod_cast (show 0 < d/64 - 1 - 1 by omega))]
    have h1:(d:O)/64 - 3<=((d/64 - 1 - 1:ℕ):O):=by have:(d:O)<=64*((d/64 - 1 - 1:ℕ):O)+192:=(by exact_mod_cast (show d<=64*(d/64 - 1 - 1)+192 by omega));linarith only[this]
    linarith only[h1,k6,exp_lt_exp.mpr (show (1:O) < 2 by norm_num)]
   have hkx:(1000:O)<=(k:O):=by have:=lT (lMr _ _) (lT (lMr _ _) (hB (k:O) (by exact_mod_cast k7.trans hk1)).1);linarith only[this,ePp 2]
   exact ⟨(pLl (nCn _) (nFl (by positivity)) 2).trans (by rw[mul_pow,<- pow_mul];exact jw),
    Nat.floor_mono (by have hlk:log (k:O)<=log n:=lLl (by exact_mod_cast (show 0 < k by omega)) (by dsimp only[n];exact_mod_cast hk2);have je:=pLl (by linarith only[jo]) hlk 3;have:(0:O)<=(log n)^3:=(by positivity);linarith only[je,this]),
    by linarith only[dLs (show (0:O)<=2*log (k:O) by positivity) jl'.le,jp',hkx]⟩
  let W:=(U1∪univ.biUnion (λ i:Fin q=>F1 i∪F2 i∪A i)) \ L;let W':=qs H S' (10*l0) W
  have jh':∀ v∈S',dS H S v<=D_:=λ v hv=>by by_contra zk;push Not at zk;exact (pS hv).2 (rF ⟨(pS hv).1,zk.le⟩)
  have kp:∀ v∈S',dS H S' v<=D_:=λ v hv=>(cL (filter_subset_filter _ sS)).trans (jh' v hv)
  have kk:#W<=200*D^2+q*(3*m_rob^2):=by
   have h1:#(univ.biUnion (λ i:Fin q=>F1 i∪F2 i∪A i))<=q*(3*m_rob^2):=cBu.trans ((sum_le_sum (g:=λ _=>3*m_rob^2) λ i _=>by
    have hc1:=cUl (F1 i∪F2 i) (A i);have hc2:=cUl (F1 i) (F2 i);have hi:=h4.2.1 i;have hm:=(h4.1 i).2
    rw[hi.2.2.2.2.1.2.2.1,hi.2.2.2.2.2.1.2.2.1] at hc2;have hA:=hi.2.2.2.2.2.2.1;have hsq:=nPl hm 2;nlinarith only[hc1,hc2,hA,hsq,hm,h8]).trans (by simp))
   exact (cL sS).trans ((cUl _ _).trans (nAa ja h1))
  have k6':#W'<=(D_+1)^(10*l0)*(200*D^2+q*(3*m_rob^2)):=(qD H S' W D_ kp (10*l0)).trans ((nMl _ (cL inter_subset_left)).trans (nMl _ kk))
  let S0:=S \ (U∪W')
  have ju:n*(d:O)/8<=∑ v∈S0,(dS H S0 v:O):=by
   have wn:∑ v∈S \ U,dS H (S \ U) v<=(∑ v∈S0,dS H S0 v)+2*#W'*D_:=by
    have j8':S \ U=S0∪((S \ U)∩W'):=by ext z;simp only[S0,mS,mU,mI];tauto
    rw[sum_congr j8' (λ _ _=>rfl),Finset.sum_union (rD λ z wb wa=>(pS wb).2 (mUr _ (pI wa).2))]
    have h1:∑ v∈S0,dS H (S \ U) v<=(∑ v∈S0,dS H S0 v)+∑ v∈S0,#(W'.filter (H.Adj v)):=by
     rw[<- sum_add_distrib];refine sum_le_sum λ v _=>(cL λ u hu=>?_).trans (cUl _ _)
     obtain ⟨wd',zi⟩:=pF hu;by_cases zj:u∈W';exact mUr _ (rF ⟨zj,zi⟩)
     exact mUl _ (rF ⟨rS ⟨(pS wd').1,λ h=>by rcases pU h with hU | hW;exact (pS wd').2 hU;exact zj hW⟩,zi⟩)
    have h2:∑ v∈S0,#(W'.filter (H.Adj v))<=#W'*D_:=by
     have we':∑ v∈S0,#(W'.filter (H.Adj v))=∑ u∈W',#(S0.filter (H.Adj u)):=by simp_rw[card_filter];rw[sum_comm];exact sum_congr rfl λ u _=>sum_congr rfl λ v _=>by simp only[H.adj_comm]
     rw[we'];exact (sum_le_sum (g:=λ _=>D_) λ u hu=>(cL (filter_subset_filter _ sS)).trans (jh' u (qt H S' (10*l0) W hu))).trans (by simp[W'])
    have h3:∑ v∈(S \ U)∩W',dS H (S \ U) v<=#W'*D_:=(sum_le_sum_of_subset_of_nonneg inter_subset_right (λ _ _ _=>Nat.zero_le _)).trans ((sum_le_sum (g:=λ _=>D_) λ v hv=>(cL (filter_subset_filter _ sS)).trans (jh' v (qt H S' (10*l0) W hv))).trans (by simp[W']))
    nlinarith only[h1,h2,h3]
   have w4':∑ v∈S \ U,(dS H (S \ U) v:O)<=(∑ v∈S0,(dS H S0 v:O))+2*(#W':O)*(D_:O):=by exact_mod_cast wn
   have zf:(#W':O)*(D_:O)<=n*(d:O)/16:=(mlR (by exact_mod_cast (Nat.mul_comm _ _ ▸ k6')) (nCn D_)).trans jb
   linarith only[jn,w4',zf]
  have w7:S0.Nonempty:=by by_contra wk;rw[not_nonempty_iff_eq_empty] at wk;rw[wk,sum_empty] at ju;have h1:(0:O) < n*(d:O)/8:=(by have:0 < #S:=(by omega);have:0 < d:=(by omega);positivity);linarith only[ju,h1]
  let h4d:=d/64
  have ko':8*(h4d:O)*(#S0:O)<=∑ v∈S0,(dS H S0 v:O):=by
   have h1:8*(h4d:O)<=(d:O)/8:=by have:64*(h4d:O)<=(d:O):=(by exact_mod_cast Nat.mul_div_le d 64);linarith only[this]
   have h2:(#S0:O)<=n:=by dsimp only[n];exact_mod_cast cL sS
   nlinarith only[ju,h1,h2,nCn (α:=O) #S0,nCn (α:=O) h4d]
  obtain ⟨H1,S1,_,w8',j9',jd',_,jo',j3'⟩:=qV H S0 (d:=h4d) (e2:=e2) (by dsimp only[h4d];omega) jd w7 ko'
  have jp':qk H1 wa:=λ u v z1=>hbip u v (w8' z1)
  have j7':h4d<=#S1:=by obtain ⟨u,hu⟩:=jd';exact (j3' u hu).trans (cL (filter_subset _ _))
  obtain ⟨x0,c,k4c⟩:=q0K H1 S1 jd' (λ v hv=>by have:=j3' v hv;dsimp only[h4d] at *;omega)
  let C:=c.support.toFinset
  have jv':C⊆S1:=λ w hw=>q0w c (by cases c with | nil=>exact absurd rfl k4c.1.ne_nil | cons hadj _=>exact hadj.2.1) w (pTf hw)
  have ja':(#C:O)<=2*log (#S1:O)/log ((h4d - 1:ℕ):O)+2:=(by exact_mod_cast cyc_card_le c k4c.1:(#C:O)<=(c.length:O)).trans (q0L k4c (by dsimp only[h4d];omega) j3')
  by_cases jl':#((S1 \ C)∩L)<=1
  . let h7':=S1 \ ((S1 \ C)∩L);have h6':h7'⊆S1:=sS
    have h5':h4d - 1<=h7'.card:=by have h1:=cSd S1 ((S1 \ C)∩L);have h2:=cL (inter_subset_right (s₁:=S1) (s₂:=(S1 \ C)∩L));dsimp only[h7'];omega
    have j6':h7'.card<=#S:=cL (h6'.trans (j9'.trans sS))
    have jg':∀ v∈h7',h4d - 1<=dS H1 h7' v:=λ v hv=>by
     have z8:=j3' v (h6' hv)
     have jz:S1.filter (H1.Adj v)⊆h7'.filter (H1.Adj v)∪((S1 \ C)∩L):=λ u hu=>by obtain ⟨hu1,z1⟩:=pF hu;by_cases h:u∈(S1 \ C)∩L;exact mUr _ h;exact mUl _ (rF ⟨rS ⟨hu1,h⟩,z1⟩)
     have h1:=(cL jz).trans (cUl _ _);unfold dS at z8 ⊢;omega
    have k8':qQ H1 h7' (99/10000) (e2*(h4d:O)):=λ X hXS1' wq ze=>by
     have wj:=jo' X (hXS1'.trans h6') wq (ze.trans (cL h6'))
     have kh':qn H1 S1 X⊆qn H1 h7' X∪((S1 \ C)∩L):=λ z hz=>by obtain ⟨ke,ww,u,huX,huz⟩:=(qo H1 S1 X z).mp hz;by_cases h:z∈(S1 \ C)∩L;exact mUr _ h;exact mUl _ ((qo H1 h7' X z).mpr ⟨rS ⟨ke,h⟩,ww,u,huX,huz⟩)
     have k0':(#(qn H1 S1 X):O)<=(#(qn H1 h7' X):O)+1:=by exact_mod_cast (cL kh').trans ((cUl _ _).trans (Nat.add_le_add_left jl' _))
     have js':qK (99/10000) (e2*(h4d:O)) (#X:O)=(99/100:O)*qK (1/100) (e2*(h4d:O)) (#X:O):=by unfold qK;split_ifs <;> ring
     have k3':1<=(1/100:O)*(qK (1/100) (e2*(h4d:O)) (#X:O)*(#X:O)):=by
      have hd_bar_pos:(0:O) < (h4d:O):=by exact_mod_cast (show 0 < h4d by dsimp only[h4d];omega)
      have ku:=qP (e1:=1/100) (k:=e2*(h4d:O)) (x:=e2*(h4d:O)/2) (y:=(#X:O)) (by norm_num) (by positivity) (by linarith only[show 0 < e2*(h4d:O) by positivity]) wq
      have kj:qK (1/100) (e2*(h4d:O)) (e2*(h4d:O)/2)=(1/100:O)/(log (15/2))^2:=by rw[qL (by linarith only[show 0 < e2*(h4d:O) by positivity]),show 15*(e2*(h4d:O)/2)/(e2*(h4d:O))=15/2 by have wg:e2*(h4d:O)≠0:=(by positivity);field_simp[wg]]
      rw[kj] at ku;linarith only[ku,jy',show (1/100:O)*(e2*(h4d:O)/2)*((1/100:O)/(log (15/2))^2)=(1/100:O)*((1/100:O)/(log (15/2))^2*(e2*(h4d:O)/2)) by ring]
     rw[js'];linarith only[wj,k0',k3',show (99/100:O)*qK (1/100) (e2*(h4d:O)) (#X:O)*(#X:O)+(1/100:O)*(qK (1/100) (e2*(h4d:O)) (#X:O)*(#X:O))=qK (1/100) (e2*(h4d:O)) (#X:O)*(#X:O) by ring]
    have k5':∀ w∈c.support,w∈h7':=λ w hw=>rS ⟨jv' (rT hw),λ h=>(pS (pI h).1).2 (rT hw)⟩
    have hrem2:2<=#(h7' \ C):=by
     have h1:(#C:O)+2 < (h7'.card:O):=by
      have wu:=(hj3 h7'.card h5' j6').2.2
      have ws:(#S1:O)<=(h7'.card:O)+1:=by have z9:=cSd S1 ((S1 \ C)∩L);have zn:=cL (inter_subset_right (s₁:=S1) (s₂:=(S1 \ C)∩L));exact_mod_cast (show #S1<=h7'.card+1 by dsimp only[h7'];omega)
      have jn':log (#S1:O)<=log (h7'.card:O)+1:=by
       have km:(0:O) < (h7'.card:O):=by exact_mod_cast (show 0 < h7'.card by dsimp only[h4d] at h5';omega)
       have z6:(#S1:O)<=2*(h7'.card:O):=by have w9':(1:O)<=(h7'.card:O):=(by exact_mod_cast (show 1<=h7'.card by dsimp only[h4d] at h5';omega));linarith only[ws,w9']
       have wi:log 2<=1:=by rw[Real.log_le_iff_le_exp (by norm_num)];linarith only[e1g]
       have:=lLl (by positivity) z6;rw[log_mul (by norm_num) km.ne'] at this;linarith only[this,wi]
      have wh:log ((h4d - 1 - 1:ℕ):O)<=log ((h4d - 1:ℕ):O):=lLl (by exact_mod_cast (show 0 < h4d - 1 - 1 by dsimp only[h4d];omega)) (by exact_mod_cast (show h4d - 1 - 1<=h4d - 1 by omega))
      have k2':(1:O) < log ((h4d - 1 - 1:ℕ):O):=by rw[lIt (by exact_mod_cast (show 0 < h4d - 1 - 1 by dsimp only[h4d];omega))];have zh:(10:O)<=((h4d - 1 - 1:ℕ):O):=(by exact_mod_cast (show 10<=h4d - 1 - 1 by dsimp only[h4d];omega));linarith only[zh,e1l]
      have wl':2*log (#S1:O)/log ((h4d - 1:ℕ):O)<=2*log (h7'.card:O)/log ((h4d - 1 - 1:ℕ):O)+2:=by
       have ki':0<=log (#S1:O):=lNn (by exact_mod_cast (show 1<=#S1 by dsimp only[h4d] at j7';omega))
       have w9':=div_le_div₀ (by linarith only[ki',jn']) (by linarith only[jn']:2*log (#S1:O)<=2*(log (h7'.card:O)+1)) (by linarith only[k2']) wh
       have zg:=dLs (by norm_num:(0:O)<=2) k2'.le
       linarith only[w9',zg,show 2*(log (h7'.card:O)+1)/log ((h4d - 1 - 1:ℕ):O)=2*log (h7'.card:O)/log ((h4d - 1 - 1:ℕ):O)+2/log ((h4d - 1 - 1:ℕ):O) by ring]
      dsimp only[h4d] at ja' wl';linarith only[ja',wl',wu]
     have h1N:#C+2<=h7'.card:=by exact_mod_cast h1.le
     have h2:=cSd h7' C;have h3:=cL (inter_subset_right (s₁:=h7') (s₂:=C));omega
    obtain ⟨x1,z0,x2,wy,kf'⟩:=one_lt_card.mp (by omega:1 < #(h7' \ C));obtain ⟨hx1S1',w0'⟩:=pS z0;obtain ⟨hx2S1',ky'⟩:=pS wy
    let m1:=floor (200/(99/10000:O)*(log (h7'.card:O))^3)
    have w3:ji<=m1:=hm_min_le.trans (Nat.floor_mono (mlL (pLl (lNn (by exact_mod_cast (show 1<=h4d - 1 by dsimp only[h4d];omega))) (lLl (by exact_mod_cast (show 0 < h4d - 1 by dsimp only[h4d];omega)) (by exact_mod_cast h5')) 3) (by positivity)))
    have w2:m1<=m_rob:=(hj3 h7'.card h5' j6').2.1
    have hm1_ge1:1<=m1:=by have w9':(1:O)<=log (h7'.card:O):=(by rw[lIe (by exact_mod_cast (show 0 < h7'.card by dsimp only[h4d] at h5';omega))];have zh:(10:O)<=(h7'.card:O):=(by exact_mod_cast (show 10<=h7'.card by dsimp only[h4d] at h5';omega));linarith only[zh,e1l]);exact nLf (by push_cast;linarith only[oLp w9' (n:=3)])
    have jf':h4d<=h7'.card:=by have z8:=jg' x1 hx1S1';have wu:#(h7'.filter (H1.Adj x1)) < h7'.card:=card_lt_card ⟨filter_subset _ _,λ h=>H1.loopless.irrefl x1 (pF (h hx1S1')).2⟩;unfold dS at z8;omega
    obtain ⟨G1,G2,A_new,jm',h8',j2'⟩:=we H1 h7' wa h4d (m1^2) x0 (q0r c k5') x1 x2 hd_tp1 jf' jp' k8' jg' (q0H k4c h6' k5') hx1S1' hx2S1' kf' (by simpa[q0s,C] using w0') (by simpa[q0s,C] using ky') (Nat.one_le_pow 2 m1 (by omega)) (by push_cast;exact (hj3 h7'.card h5' j6').1)
    rw[q0s] at j2';have j4':G1∪G2⊆h7':=uS h8'.2.2.2.2.1.1 h8'.2.2.2.2.2.1.1
    have jk':G1∪G2⊆S':=λ z hz=>by have kr':=j4' hz;have kw':z ∉ C:=λ hzC=>(by rcases pU hz with h1 | h2;exact pD h8'.2.1 (j2' hzC) h1;exact pD h8'.2.2.1 (j2' hzC) h2);exact rS ⟨sS (j9' (h6' kr')),λ hzL=>(pS kr').2 (rI ⟨rS ⟨h6' kr',kw'⟩,hzL⟩)⟩
    have j1':Disjoint (G1∪G2) W':=rD λ z hzG hzW'=>(pS (j9' (h6' (j4' hzG)))).2 (mUr _ hzW')
    have h9':q1h H (S \ U) (m1^2) m1 1 x1 G1 x2 G2 A_new jm':=q1m w8' (q1j h8' (h6'.trans (j9'.trans (sSs sR sUl))))
    have hdisj_new:∀ j0:Fin q,Disjoint (qs H S' (5*l0) (G1∪G2)) (qs H S' (5*l0) (F1 j0∪F2 j0)):=λ j0=>rD λ z wb wa=>by
     obtain ⟨a1,zd,p1,_,hp1,_⟩:=qB wb;obtain ⟨a2,w6,p2,_,hp2,_⟩:=qB wa
     have w5:a2∈W:=rS ⟨mUr _ (mB.mpr ⟨j0,mUv j0,mUl _ (pI w6).1⟩),(pS (h4.2.2.1 j0 (pI w6).1)).2⟩
     have k1:=qA w5 (pI w6).2 (p2.append p1.reverse);rw[wLa,wLr] at k1;exact pD j1' (pI zd).1 (qu H S' (by omega) W k1)
    refine ki ⟨Fin.snoc v1 x1,Fin.snoc v2 x2,Fin.snoc F1 G1,Fin.snoc F2 G2,Fin.snoc A A_new,Fin.snoc mA m1,Fin.snoc lA jm',
     λ i=>lastCases (by simp[w3,w2]) (λ j=>by simpa using h4.1 j) i,
     λ i=>lastCases (by simpa using h9') (λ j=>by simpa using h4.2.1 j) i,
     λ i=>lastCases (by simpa using jk') (λ j=>by simpa using h4.2.2.1 j) i,
     λ i=>lastCases (by simp only[snoc_last];refine rD λ z hzB kd=>?_;obtain ⟨a,ha,p,_,wf,_⟩:=qB hzB;exact pD j1' (pI ha).1 (qu H S' (by rw[wLr];exact wf) W (qA (rS ⟨mUl _ (pS kd).1,(pS kd).2⟩) (rS ⟨j7 (pS kd).1,(pS kd).2⟩) p.reverse))) (λ j=>by simpa using h4.2.2.2.1 j) i,?_⟩
    intro i j hij;revert hij;refine lastCases ?_ ?_ i <;> refine lastCases ?_ ?_ j
    . exact λ h=>absurd rfl h
    . exact λ j0 _=>by simp only[snoc_last,snoc_castSucc];exact hdisj_new j0
    . exact λ j0 _=>by simp only[snoc_last,snoc_castSucc];exact (hdisj_new j0).symm
    . exact λ j' i' hne'=>by simp only[snoc_castSucc];exact h4.2.2.2.2 i' j' (λ h=>hne' (congrArg Fin.castSucc h))
  . push Not at jl';obtain ⟨x1,z0,x2,wy,kf'⟩:=one_lt_card.mp jl';obtain ⟨kz,wz⟩:=pI z0;obtain ⟨kx',wx'⟩:=pI wy;obtain ⟨kt,w0'⟩:=pS kz;obtain ⟨ks',ky'⟩:=pS kx'
    obtain ⟨_,_,A_new,jm',h8',_⟩:=wd H1 S1 wa h4d 1 x0 c x1 x2 hd_tp2 j7' jp' jo' (λ v hv=>(nSl h4d 1).trans (j3' v hv)) k4c kt ks' kf' w0' ky' le_rfl (by rw[pow_one,Nat.cast_one,lIe (by exact_mod_cast (show 0 < #S1 by have:=h9.trans (hd_tp2.trans j7');omega))];have wq:(100:O)<=(#S1:O):=(by exact_mod_cast h9.trans (hd_tp2.trans j7'));linarith only[wq,e1l])
    have je:S1⊆S \ U:=j9'.trans (sSs sR sUl);have h9':=q1m w8' (q1j h8' je)
    have hm1_le:floor (200/(1/100:O)*(log (#S1:O))^3)<=m_rob:=Nat.floor_mono (by
     have h1:log (#S1:O)<=log n:=lLl (by exact_mod_cast (card_pos.mpr jd')) (by dsimp only[n];exact_mod_cast cL (je.trans sS))
     have h2:=pLl (lNn (by exact_mod_cast (card_pos.mpr jd'))) h1 3;have:(0:O)<=(log n)^3:=(by positivity)
     linarith only[h2,this,show 200/(1/100:O)*(log (#S1:O))^3=20000*(log (#S1:O))^3 by ring])
    have hA_card:#A_new<=10*m_rob:=by have:=h9'.2.2.2.2.2.2.1;omega
    have hthr:10*D+10*m_rob+2+2*D<=D_:=by dsimp only[D_];nlinarith only[h8,hD1]
    let kc':=U∪A_new∪{x1,x2}
    have ka':kc'.card+D<=#(S.filter (H.Adj x1)):=by have h1:=(pF wz).2;have z9:=cUl (U∪A_new) {x1,x2};have zn:=cUl U A_new;have hc3:=card_le_two (a:=x1) (b:=x2);unfold dS at h1;dsimp only[kc'];omega
    obtain ⟨G1,jq',jj'⟩:=q1q (m_rob:=m_rob) hD1 hUS (je kt) (Walk.nil:(q3 H (S \ U)).Walk x1 x1) (by simp only[length_nil];omega) ka' (sUl.trans sUl) (by simp[kc'])
    let kb':=kc'∪G1
    have k9':kb'.card+D<=#(S.filter (H.Adj x2)):=by have h1:=(pF wx').2;have z9:=cUl kc' G1;have z8:=cUl (U∪A_new) {x1,x2};have zn:=cUl U A_new;have hc3:=card_le_two (a:=x1) (b:=x2);rw[jq'.2.2.1] at z9;unfold dS at h1;dsimp only[kb',kc'] at *;omega
    obtain ⟨G2,kq',ji'⟩:=q1q (m_rob:=m_rob) hD1 hUS (je ks') (Walk.nil:(q3 H (S \ U)).Walk x2 x2) (by simp only[length_nil];omega) k9' (sUl.trans (sUl.trans sUl)) (by simp[kb',kc'])
    have jx':x1 ∉ A_new:=λ h=>pD h9'.2.1 h h9'.2.2.2.2.1.2.1
    have jw':x2 ∉ A_new:=λ h=>pD h9'.2.2.1 h h9'.2.2.2.2.2.1.2.1
    have jr':x2 ∉ G1:=λ h=>pD jj' h (rS ⟨mUr _ (by simp),by simp[kf'.symm]⟩)
    exact j5 ⟨x1,G1,x2,G2,A_new,jm',⟨h9'.1,
     dR.mpr λ z hzG1 hzA=>pD jj' hzG1 (rS ⟨mUl _ (mUr _ hzA),by simp;intro h;exact jx' (h ▸ hzA)⟩),
     dR.mpr λ z hzG2 hzA=>pD ji' hzG2 (rS ⟨mUl _ (mUl _ (mUr _ hzA)),by simp;intro h;exact jw' (h ▸ hzA)⟩),
     dR.mpr λ z hzG2 hzG1=>pD ji' hzG2 (rS ⟨mUr _ hzG1,by simp;intro h;exact jr' (h ▸ hzG1)⟩),
     jq',kq',by omega,h9'.2.2.2.2.2.2.2⟩⟩
 have j1:(#U:O)<=exp ((log (log n))^2):=by have h1:(#U:O)<=10*(D:O):=(by exact_mod_cast hUcard);linarith only[h1,hDK,ks]
 have jr:∀ i:Fin q,jp<=(mA i)^2/\(20*(mA i:O)<=((mA i^2:ℕ):O)/(log ((mA i^2:ℕ):O))^10)/\exp 11<=((mA i^2:ℕ):O):=λ i=>by
  obtain ⟨hxm,h10⟩:=hM (mA i:O) ((nLc (M0:O)).trans (by exact_mod_cast (lMr 100 (ceil (M0:O))).trans (h4.1 i).1))
  have h2:exp 6<=(mA i:O):=lT (lMr _ _) hxm;have hx0':0 < (mA i:O):=lL2 (ePp 6) h2;have hlx:6<=log (mA i:O):=(lIe hx0').mpr h2
  refine ⟨by exact_mod_cast (by rw[<- sq_sqrt (nCn jp)];exact pLl (Real.sqrt_nonneg _) (by linarith only[lT (lMl _ _) hxm]) 2:(jp:O)<=(mA i:O)^2),
   by push_cast;rw[lP,mul_pow,lDi (by positivity)];push_cast;have:=mlL (show 20*((2:O)^10*(log (mA i:O))^10)<=(mA i:O) by linarith only[h10,show 20*(2:O)^10*(log (mA i:O))^10=20*((2:O)^10*(log (mA i:O))^10) by ring]) hx0'.le;linarith only[this,show (mA i:O)*(20*((2:O)^10*(log (mA i:O))^10))=20*(mA i:O)*((2:O)^10*(log (mA i:O))^10) by ring,show (mA i:O)*(mA i:O)=(mA i:O)^2 by ring],
   by push_cast;exact (eLe.mpr (show (11:O)<=12 by norm_num)).trans ((by rw[<- exp_nat_mul];norm_num:exp 12=(exp 6)^2) ▸ pLl (ePp 6).le h2 2)⟩
 have hLspec:∀ z∈L,z∈S/\200*m_rob*D<=dS H S z:=λ z hz=>pF hz
 have hnb_all:q1Hnb K H S U d l0 jp:=λ{ι} I As Bs Cs=>wv H S U d I As Bs Cs j9 hdn hexp hmindeg hUS j1
 let j0:Fin q->Prop:=λ i=>∃ a∈F1 i∪F2 i,∃ x∈(L \ U) \ A i,∃ p:(q3 H (S \ (U∪A i))).Walk a x,p.length<=l0
 let h5:=(univ:FS (Fin q)).filter j0;let A1:=(univ:FS (Fin q)).filter (λ i=>¬ j0 i)
 have jo:(h5.card:O) < n^(1/8:O):=q1_path_few rfl rfl (lT (by omega) (lMl 100 _)) h4 (λ i=>⟨(jr i).1,(jr i).2.1⟩) hnb_all
  univ (λ i=>(L \ U) \ A i) (λ x=>{x})
  (λ i _ z hz=>rS ⟨(hLspec z (pS (pS hz).1).1).1,λ h=>by rcases pU h with hU | hA;exact (pS (pS hz).1).2 hU;exact (pS hz).2 hA⟩)
  (λ i _ x hx=>⟨sSm (rS ⟨(hLspec x (pS (pS hx).1).1).1,(pS (pS hx).1).2⟩),by simp,rD λ z hz1 hz2=>(pS (h4.2.2.1 i hz2)).2 (pSg hz1 ▸ (pS (pS hx).1).1)⟩)
  (λ i _ va vb a x Fa Fb P' Q hadj hFeq ha hx hPl hQl hPA=>by
   have hFbL:Fb⊆S \ L:=λ w hw=>h4.2.2.1 i (hFeq ▸ mUr _ hw)
   -- Inline q1u
   let Bs_i:=A i∪Q.support.toFinset∪{x};let Cs_i:=P'.support.toFinset \ (Bs_i∪Fb)
   have hdL:Disjoint (qs H (S \ (U∪Bs_i∪Cs_i)) l0 Fb) L:=by
    obtain ⟨QP,hQPl,je,j1u⟩:=q1_QP hadj ha Q P' hPA Bs_i (sUr.trans sUl)
    rw[dL];intro y hyB hyL;obtain ⟨b0,jru,R,_,hR_len,_⟩:=qB hyB
    have h2:∀ w∈R.support,w∈S \ (U∪Bs_i∪Cs_i):=λ w hw=>q0w R (pI jru).2 w hw
    obtain ⟨b1,jmu,R1r,_,j4u,j3u,_⟩:=q13 (q0r R (λ w hw=>rS ⟨(pS (h2 w hw)).1,λ hU=>(pS (h2 w hw)).2 (mUl _ (mUl _ hU))⟩)).reverse Fb (pI jru).1
    obtain ⟨s2,_,hs2_len⟩:=q0C hadj.2.2.2.2.2.1 jmu
    let R':(q3 H (S \ U)).Walk vb y:=(q0r s2 (λ w hw=>hadj.2.2.2.2.2.1.1 (q0w s2 hadj.2.2.2.2.2.1.2.1 w hw))).append R1r.reverse
    have hR'_len:R'.length<=mA i+l0:=by dsimp only[R'];rw[wLa,q0t,wLr];have:R1r.length<=R.length:=j4u.trans (by rw[wLr,q0t]);omega
    have h3u:Disjoint R'.support.toFinset (Bs_i∪Cs_i):=rD λ w hwR' jgu=>by
     dsimp only[R'] at hwR';rw[mT,wSa,q0s,q0q] at hwR'
     rcases hwR' with jju | jfu
     . have j7u:w∈Fb:=q0w s2 hadj.2.2.2.2.2.1.2.1 w jju
       rcases pU jgu with jlu | jku
       . rcases pU jlu with h1 | hwx
         . rcases pU h1 with hwA | hwQ;exact pD hadj.2.2.1 hwA j7u;exact pD hadj.2.2.2.1 (q0w Q hadj.2.2.2.2.1.2.1 w (pTf hwQ)) j7u
         . exact (pS (hFbL j7u)).2 (pSg hwx ▸ (pS (pS hx).1).1)
       . exact (pS jku).2 (mUr _ j7u)
     . have jqu:w∈R.support:=by have:=j3u w jfu;rwa[q0q,q0s] at this
       rcases pU jgu with jlu | jku;exact (pS (h2 w jqu)).2 (mUl _ (mUr _ jlu));exact (pS (h2 w jqu)).2 (mUr _ jku)
    let jdu:=U∪A i∪QP.support.toFinset∪R'.support.toFinset
    have jbu:jdu.card+D<=#(S.filter (H.Adj x)):=by
     have hdx:=(hLspec x (pS (pS hx).1).1).2;have hc1:=cUl (U∪A i∪QP.support.toFinset) R'.support.toFinset;have hc2:=cUl (U∪A i) QP.support.toFinset;have hc3:=cUl U (A i);have hc4:=q0y QP;have hc5:=q0y R';have hA:=hadj.2.2.2.2.2.2.1;have hmle:=(h4.1 i).2
     have jou:10*D+12*m_rob+2*l0+2+D<=200*m_rob*D:=by nlinarith only[hD1,h8,j3]
     unfold dS at hdx;dsimp only[jdu];omega
    obtain ⟨G1,j2u,h9u⟩:=q1q (m_rob:=m_rob) hD1 hUS (hadj.2.2.2.2.1.1 hadj.2.2.2.2.1.2.1) QP (by have:=(h4.1 i).2;omega) jbu (sUl.trans (sUl.trans sUl)) (sUr.trans sUl)
    have jau:(jdu∪G1).card+D<=#(S.filter (H.Adj y)):=by
     have hdy:=(hLspec y hyL).2;have hc0:=cUl jdu G1;have hc1:=cUl (U∪A i∪QP.support.toFinset) R'.support.toFinset;have hc2:=cUl (U∪A i) QP.support.toFinset;have hc3:=cUl U (A i);have hc4:=q0y QP;have hc5:=q0y R';have hA:=hadj.2.2.2.2.2.2.1;have hmle:=(h4.1 i).2;rw[j2u.2.2.1] at hc0
     have jou:10*D+12*m_rob+2*l0+2+2*D<=200*m_rob*D:=by nlinarith only[hD1,h8,j3]
     unfold dS at hdy;dsimp only[jdu] at hc0 ⊢;omega
    obtain ⟨G2,j9u,h7u⟩:=q1q (m_rob:=m_rob) hD1 hUS (hadj.2.2.2.2.2.1.1 hadj.2.2.2.2.2.1.2.1) R' (by have:=(h4.1 i).2;omega) jau (sUl.trans (sUl.trans (sUl.trans sUl))) (sUr.trans sUl)
    have j0u:Disjoint R'.support.toFinset (A i):=disjoint_of_subset_right (sUl.trans (sUl.trans sUl)) h3u
    have h6u:Disjoint R'.support.toFinset QP.support.toFinset:=disjoint_of_subset_right je h3u
    have h8u:Disjoint G1 R'.support.toFinset:=rD λ z hz1 hzR=>pD h9u hz1 (rS ⟨mUr _ hzR,λ h=>pD h6u hzR h⟩)
    exact j5 ⟨va,G1,vb,G2,A i,lA i,⟨hadj.1,dR.mpr λ z hz1 hzA=>pD h9u hz1 (rS ⟨mUl _ (mUl _ (mUr _ hzA)),λ h=>pD j1u h hzA⟩),dR.mpr λ z hz2 hzA=>pD h7u hz2 (rS ⟨mUl _ (mUl _ (mUl _ (mUr _ hzA))),λ h=>pD j0u h hzA⟩),dR.mpr λ z hz2 hz1=>pD h7u hz2 (rS ⟨mUr _ hz1,λ h=>pD h8u hz1 h⟩),j2u,j9u,by have:=hadj.2.2.2.2.2.2.1;have:=(h4.1 i).2;omega,hadj.2.2.2.2.2.2.2⟩⟩
   rw[<- qC H _ L Fb l0 hdL];exact (qw H (λ z hz=>rS ⟨(pS (pS hz).1).1,(pS hz).2⟩) l0 Fb).trans (qv H S' l0 (hFeq ▸ sUr)))
  (λ j _ va vb a x Fa Fb P' Q hadj hFeq ha hx hPl hQl hPA hsz=>by
   let Bs:=A j∪Q.support.toFinset∪{x};let Cs:=P'.support.toFinset \ (Bs∪Fb)
   have hFbL:Fb⊆S \ L:=λ w hw=>h4.2.2.1 j (hFeq ▸ mUr _ hw)
   have hFb_sub:Fb⊆S \ (U∪Bs∪Cs):=λ z hz=>rS ⟨sS (hadj.2.2.2.2.2.1.1 hz),λ h=>by
    rcases pU h with h1 | hC
    . rcases pU h1 with hU | hB;exact (pS (hadj.2.2.2.2.2.1.1 hz)).2 hU
      rcases pU hB with h2 | hzx
      . rcases pU h2 with hA | hQ;exact pD hadj.2.2.1 hA hz;exact pD hadj.2.2.2.1 (q0w Q hadj.2.2.2.2.1.2.1 z (pTf hQ)) hz
      . exact (pS (hFbL hz)).2 (pSg hzx ▸ (pS (pS hx).1).1)
    . exact (pS hC).2 (mUr _ hz)⟩
   obtain ⟨G2,_,hG2z,hG2BC⟩:=q1_G2 hD1 hDK h6 j3 (h4.1 j).2 hadj.2.2.2.2.2.1 hFb_sub hsz
   obtain ⟨QP,hQPl,hQPsub,hQPA⟩:=q1_QP hadj ha Q P' hPA Bs (sUr.trans sUl)
   have je:(U∪A j∪G2∪QP.support.toFinset).card+D<=#(S.filter (H.Adj x)):=by
    have hdx:=(hLspec x (pS (pS hx).1).1).2;have hc1:=cUl (U∪A j∪G2) QP.support.toFinset;have hc2:=cUl (U∪A j) G2;have hc3:=cUl U (A j);have hc4:=q0y QP;have hA:=hadj.2.2.2.2.2.2.1;rw[hG2z.2.2.1] at hc2
    have h10D:10*D+11*m_rob+l0+1+2*D<=200*m_rob*D:=by nlinarith only[hD1,h8,j3]
    have hmle:=(h4.1 j).2;unfold dS at hdx;omega
   obtain ⟨G1,hG1z,hG1d⟩:=q1q (m_rob:=m_rob) hD1 hUS (hadj.2.2.2.2.1.1 hadj.2.2.2.2.1.2.1) QP (by have:=(h4.1 j).2;omega) je (sUl.trans (sUl.trans sUl)) sUr
   exact j5 ⟨va,G1,vb,G2,A j,lA j,⟨hadj.1,dR.mpr λ z hz1 hA=>pD hG1d hz1 (rS ⟨mUl _ (mUl _ (mUr _ hA)),λ h=>pD hQPA h hA⟩),dR.mpr λ z hz2 hA=>pD hG2BC hz2 (mUl _ (mUl _ (mUl _ hA))),rD λ z hz1 hz2=>pD hG1d hz1 (rS ⟨mUl _ (mUr _ hz2),λ h=>pD (disjoint_of_subset_right hQPsub hG2BC) hz2 h⟩),hG1z,hG2z,by have:=hadj.2.2.2.2.2.2.1;have:=(h4.1 j).2;omega,hadj.2.2.2.2.2.2.2⟩⟩)
 have kw:n^(1/4:O)/2<=(#A1:O):=by
  have jc:q=h5.card+#A1:=by
   have hu:(univ:FS (Fin q))=h5∪A1:=by ext z;simp only[h5,A1,mUv,mU,mF,true_and];tauto
   have ke:=congrArg Finset.card hu
   rwa[card_univ,Fintype.card_fin,card_union_of_disjoint (rD λ z h1 h2=>by dsimp only[h5,A1] at h1 h2;exact (pF h2).2 (pF h1).2)] at ke
  have k2:(q:O)=(h5.card:O)+(#A1:O):=by exact_mod_cast jc
  linarith only[k2,w0,jo,h7]
 obtain ⟨A1',jz,j2⟩:=exists_subset_card_eq (show ceil (n^(1/4:O)/2)<=#A1 by exact_mod_cast Nat.ceil_le.mpr kw)
 have kc:(#A1':O)<=n^(1/4:O):=by
  rw[j2];have h1:(ceil (n^(1/4:O)/2):O) < n^(1/4:O)/2+1:=ceil_lt_add_one (div_nonneg (rNn (nCn #S) _) (by norm_num))
  have h18:(1:O)<=n^(1/8:O):=Real.one_le_rpow (by dsimp only[n];exact_mod_cast (show 1<=#S by omega)) (by norm_num)
  linarith only[h1,h18,h7]
 let h0:=A1'.biUnion (λ i=>F1 i∪F2 i∪A i);let ky:=U∪h0∪qs H S' l0 (h0 \ L)
 have ka:ky⊆S:=uS (uS hUS (biUnion_subset.mpr λ i _=>uS (uS ((h4.2.1 i).2.2.2.2.1.1.trans sS) ((h4.2.1 i).2.2.2.2.2.1.1.trans sS)) ((h4.2.1 i).1.trans sS))) ((qt H S' l0 _).trans sS)
 have jt:(ky.card:O)<=(1/100:O)*n/(100*(log n)^2):=by
  have kb:∀ v∈S',dS H S' v<=D_:=λ v hv=>(cL (filter_subset_filter _ sS)).trans (by by_contra kk;push Not at kk;exact (pS hv).2 (rF ⟨(pS hv).1,kk.le⟩))
  have ju:h0.card<=#A1'*(3*m_rob^2):=cBu.trans ((sum_le_sum (g:=λ _=>3*m_rob^2) λ i _=>by
   have wn:=cUl (F1 i∪F2 i) (A i);have wb:=cUl (F1 i) (F2 i);have hi:=h4.2.1 i;have hm:=(h4.1 i).2
   rw[hi.2.2.2.2.1.2.2.1,hi.2.2.2.2.2.1.2.2.1] at wb;have hA:=hi.2.2.2.2.2.2.1;have hsq:=nPl hm 2;nlinarith only[wn,wb,hA,hsq,hm,h8]).trans (by simp))
  have jf:#(qs H S' l0 (h0 \ L))<=(D_+1)^l0*h0.card:=(qD H S' (h0 \ L) D_ kb l0).trans (nMl _ (cL (inter_subset_left.trans sS)))
  have wf:ky.card<=10*D+h0.card*(1+(D_+1)^l0):=by have wn:=cUl (U∪h0) (qs H S' l0 (h0 \ L));have wb:=cUl U h0;dsimp only[ky];nlinarith only[wn,wb,hUcard,jf]
  have k3:((D_:O)+1)^l0<=(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20):=(pLl (by positivity) (show (D_:O)+1<=200*(21000*(log n)^3)*(log n)^K+1 by linarith only[hD_ub]) _).trans (by rw[<- rN];exact rLe (by have:(0:O)<=200*(21000*(log n)^3)*(log n)^K:=(by positivity);linarith only[this]) hl0_ub)
  have w5:(h0.card:O)<=n^(1/4:O)*(3*(21000*(log n)^3)^2):=(by exact_mod_cast ju:(h0.card:O)<=(#A1':O)*(3*(m_rob:O)^2)).trans (mLm kc (by have:=pLl (nCn m_rob) hm_ub 2;linarith only[this]) (by positivity) (rNn (nCn #S) _))
  have kz:(ky.card:O)<=10*(D:O)+(h0.card:O)*(1+((D_:O)+1)^l0):=by exact_mod_cast wf
  have w1:=mLm w5 (show 1+((D_:O)+1)^l0<=1+(200*(21000*(log n)^3)*(log n)^K+1)^((log (log n))^20) by linarith only[k3]) (by positivity) (by positivity)
  linarith only[kz,w1,hDK,kq]
 obtain ⟨_,Z,ko,k9,kp⟩:=wl H S ky d jm hdn hexp ka jt
 have k8:∀ z∈Z,Z⊆qs H Z (m_rob/2) {z}:=λ z hz=>by
  have hf:(floor (40/(1/100:O)*(log n)^3):O)<=4000*(log n)^3:=by have:=nFl (show (0:O)<=40/(1/100:O)*(log n)^3 by positivity);linarith only[this,show 40/(1/100:O)*(log n)^3=4000*(log n)^3 by ring]
  have h3N:4*floor (40/(1/100:O)*(log n)^3)+1<=m_rob:=by exact_mod_cast (show ((4*floor (40/(1/100:O)*(log n)^3)+1:ℕ):O)<=(m_rob:O) by push_cast;linarith only[hf,hm_lb,oLp (by linarith only[h6]:1<=log n) (n:=3)])
  dsimp only[n] at h3N;exact (q11 kp hz).trans (qu H Z (by omega) {z})
 have jb:∀ i∈A1,∀ (X0 E0:FS V),X0⊆F1 i∪F2 i->E0⊆S \ (U∪A i)->qs H E0 l0 X0⊆qs H S' l0 X0:=λ i hi X0 E0 hX0 wo=>by
  have km:Disjoint (qs H E0 l0 X0) L:=rD λ z wr hzL=>by
   obtain ⟨a0,wy,p0,_,wh,_⟩:=qB wr;have hzt:=wo (qt H E0 l0 X0 wr)
   exact (pF hi).2 ⟨a0,hX0 (pI wy).1,z,rS ⟨rS ⟨hzL,λ hU=>(pS hzt).2 (mUl _ hU)⟩,λ hA=>(pS hzt).2 (mUr _ hA)⟩,q0r p0 (λ w hw=>wo (q0w p0 (pI wy).2 w hw)),by rw[q0t];exact wh⟩
  rw[<- qC H E0 L X0 l0 km];exact qw H (λ z hz=>rS ⟨(pS (wo (pS hz).1)).1,(pS hz).2⟩) l0 X0
 have hZsub:∀ i∈A1',Z⊆S \ (U∪A i):=λ i hi z hz=>rS ⟨(pS (ko hz)).1,λ h=>by rcases pU h with hU | hA;exact (pS (ko hz)).2 (mUl _ (mUl _ hU));exact (pS (ko hz)).2 (mUl _ (mUr _ (mB.mpr ⟨i,hi,mUr _ hA⟩)))⟩
 let h6Z:Fin q->Prop:=λ i=>∃ a∈F1 i∪F2 i,∃ z∈Z,∃ p:(q3 H (S \ (U∪A i))).Walk a z,p.length<=m_rob/2
 let h5Z:=A1'.filter h6Z;let A2:=A1'.filter (λ i=>¬ h6Z i)
 have jdZ:(h5Z.card:O) < n^(1/8:O):=q1_path_few rfl rfl (lT (by omega) (lMl 100 _)) h4 (λ i=>⟨(jr i).1,(jr i).2.1⟩) hnb_all
  A1' (λ _=>Z) (λ _=>∅) hZsub (λ _ _ _ _=>⟨empty_subset _,by simp,disjoint_empty_left _⟩)
  (λ i hi va vb a z Fa Fb P' Q hadj hFeq ha hz hPl hQl hPA=>(jb i (jz hi) Fb _ (hFeq ▸ sUr) (λ w hw=>rS ⟨(pS hw).1,λ h=>(pS hw).2 (by rcases pU h with hU | hA;exact mUl _ (mUl _ hU);exact mUl _ (mUr _ (mUl _ (mUl _ hA))))⟩)).trans (qv H S' l0 (hFeq ▸ sUr)))
  (λ j hj va vb a z Fa Fb P Q hadj hFeq ha hz hPl hQl hPA hsz=>by
   let Bs:=A j∪Q.support.toFinset∪∅;let Cs:=P.support.toFinset \ (Bs∪Fb)
   have hFb_sub:Fb⊆S \ (U∪Bs∪Cs):=λ w hw=>rS ⟨sS (hadj.2.2.2.2.2.1.1 hw),λ h=>by
    rcases pU h with h1 | hC
    . rcases pU h1 with hU | hB;exact (pS (hadj.2.2.2.2.2.1.1 hw)).2 hU
      dsimp only[Bs] at hB;rw[union_empty] at hB;rcases pU hB with hA | hQ;exact pD hadj.2.2.1 hA hw;exact pD hadj.2.2.2.1 (q0w Q hadj.2.2.2.2.1.2.1 w (pTf hQ)) hw
    . exact (pS hC).2 (mUr _ hw)⟩
   obtain ⟨G2,hG2sub,hG2z,hG2BC⟩:=q1_G2 hD1 hDK h6 j3 (h4.1 j).2 hadj.2.2.2.2.2.1 hFb_sub hsz
   obtain ⟨QP,hQPl,hQPsub,hQPA⟩:=q1_QP hadj ha Q P hPA Bs (sUr.trans sUl)
   have hZSU:Z⊆S \ U:=ko.trans (sSs sR (sUl.trans sUl))
   have hZA:Disjoint Z (A j):=rD λ w hwZ hA=>(pS (ko hwZ)).2 (mUl _ (mUr _ (mB.mpr ⟨j,hj,mUr _ hA⟩)))
   have hG2Z:Disjoint (qs H (S \ (U∪Bs∪Cs)) l0 Fb) Z:=rD λ w hwB hwZ=>by
    have h1:=jb j (jz hj) Fb _ (hFeq ▸ sUr) (λ w hw=>rS ⟨(pS hw).1,λ h=>(pS hw).2 (by rcases pU h with hU | hA;exact mUl _ (mUl _ hU);exact mUl _ (mUr _ (mUl _ (mUl _ hA))))⟩) hwB
    have h2:qs H S' l0 Fb⊆qs H S' l0 (h0 \ L):=qv H S' l0 λ u hu=>rS ⟨mB.mpr ⟨j,hj,mUl _ (hFeq ▸ mUr _ hu)⟩,(pS (h4.2.2.1 j (hFeq ▸ mUr _ hu))).2⟩
    exact (pS (ko hwZ)).2 (mUr _ (h2 h1))
   have hG10:=q0F QP (hadj.2.2.2.2.1.1 hadj.2.2.2.2.1.2.1) (hQPl.trans (Nat.add_le_add hQl hPl)) hZSU hz (k8 z hz)
   have hD_Z:D<=#(QP.support.toFinset∪Z):=(by exact_mod_cast ((hDK.trans ((pLr (by linarith only[h6]) (by omega:K<=K+10)).trans jy)).trans k9):D<=#Z).trans (cL sUr)
   obtain ⟨G1,hG1sub,hG1z⟩:=q0E hG10 hD1 hD_Z
   exact j5 ⟨va,G1,vb,G2,A j,lA j,⟨hadj.1,dR.mpr λ w hw1 hA=>by rcases pU (hG1sub hw1) with hP | hZ;exact pD hQPA hP hA;exact pD hZA hZ hA,dR.mpr λ w hw2 hA=>pD hG2BC hw2 (mUl _ (mUl _ (mUl _ hA))),rD λ w hw1 hw2=>by rcases pU (hG1sub hw1) with hP | hZ;exact pD (disjoint_of_subset_right hQPsub hG2BC) hw2 hP;exact pD hG2Z (hG2sub hw2) hZ,q0B hG1z (by have:=(h4.1 j).2;omega),hG2z,by have:=hadj.2.2.2.2.2.2.1;have:=(h4.1 j).2;omega,hadj.2.2.2.2.2.2.2⟩⟩)
 have jxA2:n^(1/8:O)<=(#A2:O):=by
  have jw:#A1'=h5Z.card+#A2:=by rw[<- card_union_of_disjoint (rD λ z h1 h2=>by rw[mF] at h1 h2;exact h2.2 h1.2)];congr 1;ext z;simp only[h5Z,A2,mU,mF];by_cases h:h6Z z <;> simp[h]
  have jn':(#A1':O)=(h5Z.card:O)+(#A2:O):=by exact_mod_cast jw
  have jtA1:n^(1/4:O)/2<=(#A1':O):=by rw[j2];exact nLc _
  linarith only[jn',jtA1,jdZ,h7]
 obtain ⟨j,k1,jj⟩:=q1_hnb rfl rfl h4 hnb_all A2 id (λ _ _ _ _ h=>h) (λ i=>F1 i∪F2 i) (λ i=>A i) (λ _=>∅) jxA2
  (λ i _=>by have h1:=card_union_of_disjoint (h4.2.1 i).2.2.2.1;rw[(h4.2.1 i).2.2.2.2.1.2.2.1,(h4.2.1 i).2.2.2.2.2.1.2.2.1] at h1;have:=(jr i).1;omega)
  (λ _ _=>sR) (λ i _=>(h4.2.1 i).1) (λ _ _=>empty_subset _) (λ i _=>by rw[union_empty];exact disjoint_union_right.mpr ⟨(h4.2.1 i).2.1,(h4.2.1 i).2.2.1⟩)
  (λ i _=>by
   have ju:#(F1 i∪F2 i)=2*(mA i)^2:=by rw[card_union_of_disjoint (h4.2.1 i).2.2.2.1,(h4.2.1 i).2.2.2.2.1.2.2.1,(h4.2.1 i).2.2.2.2.2.1.2.2.1];ring
   have hAc:(#(A i):O)<=20*(mA i:O):=by have:=(h4.2.1 i).2.2.2.2.2.2.1;exact_mod_cast (show #(A i)<=20*mA i by omega)
   exact hAc.trans ((jr i).2.1.trans (qZ (y:=(#(F1 i∪F2 i):O)) ((eLe.mpr (by norm_num)).trans (jr i).2.2) (by rw[ju];push_cast;linarith only[sq_nonneg (mA i:O)]))))
  (λ _ _ _ _=>by simp) (λ i hi=>by rw[union_empty];exact jb i (jz (pF hi).1) (F1 i∪F2 i) (S \ (U∪A i)) sR sR)
 rw[union_empty] at jj
 let Bj:=qs H (S \ (U∪A j)) l0 (F1 j∪F2 j);let h8x:O:=(log n)^(K+10)
 have jrW:(#(U∪A j):O)*(log n)^3<=10*h8x:=by
  have h1:#(U∪A j)<=10*D+10*m_rob:=by have:=cUl U (A j);have:=(h4.2.1 j).2.2.2.2.2.2.1;have:=(h4.1 j).2;omega
  have h1R:(#(U∪A j):O)<=10*(D:O)+10*(m_rob:O):=by exact_mod_cast h1
  have ka:(1:O)<=(log n)^3:=oLp (by linarith only[h6]);have hlK:(1:O)<=(log n)^K:=oLp (by linarith only[h6])
  have j5D:(D:O)<=21000*(log n)^3*(log n)^K:=by have:=mlR (show (1:O)<=21000*(log n)^3 by linarith only[ka]) (show (0:O)<=(log n)^K by positivity);linarith only[hDK,this]
  have j4m:21000*(log n)^3<=21000*(log n)^3*(log n)^K:=by have:=mlL hlK (show (0:O)<=21000*(log n)^3 by positivity);linarith only[this]
  have jy':=mlR (show 10*(D:O)+10*(m_rob:O)<=20*(21000*(log n)^3*(log n)^K) by linarith only[hm_ub,j5D,j4m]) (show (0:O)<=(log n)^3 by positivity)
  have hnn:(0:O)<=(log n)^3*(log n)^3*(log n)^K:=by positivity
  have k9':=mlR h1R (show (0:O)<=(log n)^3 by positivity)
  dsimp only[h8x];linarith only[k9',jy',jh,hnn,show 20*(21000*(log n)^3*(log n)^K)*(log n)^3=(20*21000:O)*((log n)^3*(log n)^3*(log n)^K) by ring,show 10*(10*(21000*(log n)^3)^2*(log n)^K)=(100*21000^2:O)*((log n)^3*(log n)^3*(log n)^K) by ring]
 have jcW:U∪A j⊆S \ (Bj∪Z):=λ w hw=>rS ⟨uS hUS ((h4.2.1 j).1.trans sS) hw,λ h=>by
  rcases pU h with hB | hZ;exact (pS (qt H (S \ (U∪A j)) l0 _ hB)).2 hw
  rcases pU hw with hU | hA;exact (pS (ko hZ)).2 (mUl _ (mUl _ hU));exact (pS (ko hZ)).2 (mUl _ (mUr _ (mB.mpr ⟨j,(pF k1).1,mUr _ hA⟩)))⟩
 obtain ⟨b,z,kb,hzZ,Pz,_,jsP,_,_⟩:=hnc H S Bj Z (U∪A j) d h8x js hdn hexp (λ v hv=>(nSl d 1).trans (hmindeg v hv)) ((qt H _ _ _).trans sS) (ko.trans sS) jcW (oLp (by linarith only[h6])) jj (jy.trans k9) jrW
 obtain ⟨a0,ha0,q0,_,hq0l,_⟩:=qB kb
 have jfP:(q0.append Pz).length<=m_rob/2:=by
  rw[wLa];have kd:Pz.length<=floor (40/(1/100:O)*(log n)^3):=nLf jsP
  have hf:(floor (40/(1/100:O)*(log n)^3):O)<=4000*(log n)^3:=by have:=nFl (show (0:O)<=40/(1/100:O)*(log n)^3 by positivity);linarith only[this,show 40/(1/100:O)*(log n)^3=4000*(log n)^3 by ring]
  have hl0:(l0:O)<=(m_rob:O)/10:=by have:(10*l0:O)<=(m_rob:O):=(by exact_mod_cast (show 10*l0<=m_rob by omega));linarith only[this]
  have h1N:2*(l0+Pz.length)+1<=m_rob:=by exact_mod_cast (show ((2*(l0+Pz.length)+1:ℕ):O)<=(m_rob:O) by push_cast;linarith only[hl0,(by exact_mod_cast kd:(Pz.length:O)<=_).trans hf,hm_lb,oLp (by linarith only[h6]:1<=log n) (n:=3)])
  omega
 exact (pF k1).2 ⟨a0,(pI ha0).1,z,hzZ,q0.append Pz,jfP⟩
lemma q1C {e2:O} {K:ℕ}
  (kx:0 < e2) (kh:e2<=1/25) (hK:10<=K) :
  ∃ d0:ℕ,100<=d0/\∀ {V:Type*} [Fintype V] (H:SG V) (S U:FS V) (w6:V->Bool)
    (d D r:ℕ),
    d0<=d->d<=#S -> qk H w6 -> qQ H S (1/100) (e2*(d:O)) ->
    (∀ v∈S,d<=dS H S v) -> ¬ qH H S (d/2) ->
    (log (#S:O))^10<=(D:O)->(D:O)<=(log (#S:O))^K ->
    let m_rob:=floor (21000*(log (#S:O))^3)
    let m:=4*m_rob
    1<=r->r<=30*m -> U⊆S->#U<=4*D ->
    ∃ (v1 v2:V) (F1 F2 A:FS V) (l:ℕ), q1h H (S \ U) D m r v1 F1 v2 F2 A l:=by
 have wc:(0:O) < 1/100:=by norm_num
 have wb:(1/100:O) < 1:=by norm_num
 have wa:e2 < 1:=by linarith
 obtain ⟨d1,k3,kw⟩:=q1B (K:=K+5) kx kh (by omega);obtain ⟨d2,_,hnc⟩:=q0g wc wb kx wa
 let C:O:=300*(4*21000)^2+100*21000
 obtain ⟨d3,_,hB0⟩:=ev_d0 ((eGe 1000).and (lGe (max 4 (C+2))))
 refine ⟨max (max d1 d2) d3,lT (lT k3 (lMl _ _)) (lMl _ _),
  λ{V} _ H S U w6 d D r hd hdn hbip hexp hmindeg hnoK2 hDlb hDub hr1 hr30 hUS hUcard=>?_⟩
 have wk:d1<=d:=lT (lMl _ _) (lT (lMl _ _) hd);have hd2:d2<=d:=lT (lMr _ _) (lT (lMl _ _) hd)
 set n:O:=(#S:O);set m_rob:=floor (21000*(log n)^3);set m:=4*m_rob;set f4:=ceil ((log n)^4);set D':=D*f4
 obtain ⟨_,hl⟩:=hB0 n (by dsimp only[n];exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 have hln4:4<=log n:=lT (lMl _ _) hl;have hlC:C+2<=log n:=lT (lMr _ _) hl;have w5:1<=log n:=by linarith only[hln4]
 have k2:1<=f4:=by exact_mod_cast (oLp w5:(1:O)<=(log n)^4).trans (nLc _)
 have jx:1<=D:=by exact_mod_cast (oLp w5:(1:O)<=(log n)^10).trans hDlb
 have jh:D<=D':=Nat.le_mul_of_pos_right D k2
 have jz:(D':O)<=(log n)^(K+5):=by
  have h1:(log n)^4+1<=(log n)^5:=by nlinarith only[oLp w5 (n:=4),hln4,show (log n)^5=log n*(log n)^4 by ring]
  have h2:=mLm hDub ((ceil_lt_add_one (by positivity)).le.trans h1) (nCn f4) (by positivity)
  dsimp only[D'];push_cast;rwa[<- pow_add] at h2
 have hmrob_ge10:10<=m_rob:=by exact_mod_cast (show (10:O)<=(m_rob:O) by linarith only[nL1 (21000*(log n)^3),oLp w5 (n:=3)])
 have hm2_le_D:300*m^2+100*m_rob<=D:=by
  have h1:C*(log n)^6<=(log n)^10:=(mlR (by linarith only[hlC]) (by positivity)).trans (by rw[show log n*(log n)^6=(log n)^7 by ring];exact pLr w5 (by omega))
  have hsq:(4*(m_rob:O))^2<=(4*(21000*(log n)^3))^2:=pLl (by positivity) (by linarith only[nFl (show (0:O)<=21000*(log n)^3 by positivity)]) 2
  have h36:(log n)^3<=(log n)^6:=pLr w5 (by omega)
  exact_mod_cast (show ((300*m^2+100*m_rob:ℕ):O)<=(D:O) by dsimp only[m,C] at h1 ⊢;push_cast;nlinarith only[h1,hsq,h36,hDlb,nFl (show (0:O)<=21000*(log n)^3 by positivity),show (4*(21000*(log n)^3))^2=(4*21000)^2*(log n)^6 by ring])
 have w9:∀ j,1<=j->j<=r->∃ (v1 v2:V) (F1 F2 A:FS V) (l:ℕ),q1h H (S \ U) D' m j v1 F1 v2 F2 A l:=λ j=>by
  induction j with
  | zero=>intro h _;omega
  | succ j ih=>
    intro _ hjr
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    . obtain ⟨v1,F1,v2,F2,A,l,j7⟩:=kw H S U w6 d D' wk hdn hbip hexp hmindeg hnoK2 (by omega) jz hUS (by omega)
      have hmm':2*m_rob<=m:=by dsimp only[m];omega
      exact ⟨v1,v2,F1,F2,A,l,⟨j7.1,j7.2.1,j7.2.2.1,j7.2.2.2.1,q0B j7.2.2.2.2.1 hmm',q0B j7.2.2.2.2.2.1 hmm',j7.2.2.2.2.2.2.1.trans (nMr 1 (nMl 10 hmm')),j7.2.2.2.2.2.2.2⟩⟩
    . obtain ⟨v1,v2,F1,F2,A1,l1,h5⟩:=ih hj1 (by omega)
      let U':=U∪A1∪(F1∪F2)
      have k5:U'⊆S:=uS (uS hUS (h5.1.trans sS)) (uS (h5.2.2.2.2.1.1.trans sS) (h5.2.2.2.2.2.1.1.trans sS))
      have hw3:10*m*j<=300*m^2:=by have:=nMl (10*m) (show j<=30*m by omega);linarith only[this,show 10*m*(30*m)=300*m^2 by ring]
      have js:#U'<=10*D':=by have:=cUl (U∪A1) (F1∪F2);have:=cUl U A1;have:=cUl F1 F2;have:=h5.2.2.2.2.2.2.1;rw[h5.2.2.2.2.1.2.2.1,h5.2.2.2.2.2.1.2.2.1] at *;dsimp only[U'];omega
      obtain ⟨v3,F3,v4,F4,A2,l2,h8⟩:=kw H S U' w6 d D' wk hdn hbip hexp hmindeg hnoK2 (by omega) jz k5 js
      let W:=U∪A1∪A2
      have kj:W⊆S:=uS (uS hUS (h5.1.trans sS)) (h8.1.trans sS)
      have kz:(#W:O)*(log n)^3<=10*(D':O):=by
       have w0:#W<=5*D:=by have:=cUl (U∪A1) A2;have:=cUl U A1;have:=h5.2.2.2.2.2.2.1;have:=h8.2.2.2.2.2.2.1;dsimp only[W,m,m_rob,n] at *;omega
       have h1:=mLm (show (#W:O)<=5*(D:O) by exact_mod_cast w0) (pLr w5 (by omega:3<=4)) (by positivity) (by positivity)
       have hD'ge:(D:O)*(log n)^4<=(D':O):=by dsimp only[D'];push_cast;exact mlL (nLc _) (nCn D)
       linarith only[h1,hD'ge,show 5*(D:O)*(log n)^4=5*((D:O)*(log n)^4) by ring]
      have h0:Disjoint (F3∪F4) U':=disjoint_union_left.mpr ⟨rD λ z hz=>(pS (h8.2.2.2.2.1.1 hz)).2,rD λ z hz=>(pS (h8.2.2.2.2.2.1.1 hz)).2⟩
      have h6:Disjoint A2 U':=rD λ z hz=>(pS (h8.1 hz)).2
      have jc:W⊆S \ ((F1∪F2)∪(F3∪F4)):=λ z hzW=>rS ⟨kj hzW,λ hF=>by
       rcases pU hF with ka | k1
       . rcases pU hzW with kk | ji
         . rcases pU kk with w4 | jk
           . rcases pU ka with h1 | h2;exact (pS (h5.2.2.2.2.1.1 h1)).2 w4;exact (pS (h5.2.2.2.2.2.1.1 h2)).2 w4
           . rcases pU ka with h1 | h2;exact pD h5.2.1 jk h1;exact pD h5.2.2.1 jk h2
         . exact pD h6 ji (mUr _ ka)
       . rcases pU hzW with kk | ji;exact pD h0 k1 (mUl _ kk)
         rcases pU k1 with h3 | h4;exact pD h8.2.1 ji h3;exact pD h8.2.2.1 ji h4⟩
      obtain ⟨a,b,ki,wf,P,k9,kn,kd,kc⟩:=hnc H S (F1∪F2) (F3∪F4) W d (D':O) hd2 hdn hexp (λ u hu=>(nSl d 1).trans (hmindeg u hu))
       (uS (h5.2.2.2.2.1.1.trans sS) (h5.2.2.2.2.2.1.1.trans sS)) (uS (h8.2.2.2.2.1.1.trans sS) (h8.2.2.2.2.2.1.1.trans sS))
       jc (by exact_mod_cast (show 1<=D' by omega)) (by exact_mod_cast (h5.2.2.2.2.1.2.2.1 ▸ cL sUl:D'<=#(F1∪F2))) (by exact_mod_cast (h8.2.2.2.2.1.2.2.1 ▸ cL sUl:D'<=#(F3∪F4))) kz
      have jb:∀ (u1 u2 u3 u4:V) (G1 G2 G3 G4:FS V),
        q1h H (S \ U) D' m j u1 G1 u2 G2 A1 l1->q1h H (S \ U') D' (2*m_rob) 1 u3 G3 u4 G4 A2 l2->
        G1∪G2=F1∪F2->G3∪G4=F3∪F4->a∈G1->b∈G3->
        ∃ (v1' v2':V) (F1' F2' A':FS V) (l':ℕ),q1h H (S \ U) D' m (j+1) v1' F1' v2' F2' A' l':=by
       intro u1 u2 u3 u4 G1 G2 G3 G4 h1 h2 j1 j0 k4 ky
       obtain ⟨p1,jr,hp1l⟩:=q0C h1.2.2.2.2.1 k4;obtain ⟨p3,jq,hp3l⟩:=q0C h2.2.2.2.2.1 ky
       have j3:S \ U'⊆S \ U:=sSs sR (sUl.trans sUl)
       have hPW:=q0w P (rS ⟨sS (h1.2.2.2.2.1.1 k4),λ h=>(pS (jc h)).2 (mUl _ ki)⟩)
       let kb:=q0r p1 (λ w hw=>h1.2.2.2.2.1.1 (q0w p1 h1.2.2.2.2.1.2.1 w hw))
       let ks:=q0r p3 (λ w hw=>j3 (h2.2.2.2.2.1.1 (q0w p3 h2.2.2.2.2.1.2.1 w hw)))
       let P':=q0r P (λ w hw=>rS ⟨(pS (hPW w hw)).1,λ hU=>(pS (hPW w hw)).2 (mUl _ (mUl _ hU))⟩)
       have je:Disjoint G1 G3:=rD λ z hz1 hz3=>pD h0 (j0 ▸ mUl _ hz3) (mUr _ (j1 ▸ mUl _ hz1))
       have jm:=q0x kb P' (q0v _ _ jr) (q0v _ _ k9) (λ w hw1 hw2=>kd w (by rw[q0s] at hw2;exact hw2) (j1 ▸ mUl _ (q0w p1 h1.2.2.2.2.1.2.1 w (by rw[q0s] at hw1;exact hw1))))
       let Q:=(kb.append P').append ks.reverse
       have k8:Q.IsPath:=q0x (kb.append P') ks.reverse jm (q0v _ _ jq).reverse (λ w hw1 hw2=>by
        rw[q0q,q0s] at hw2;have ku:=q0w p3 h2.2.2.2.2.1.2.1 w hw2;rw[wSa] at hw1
        rcases hw1 with jp | kq;exact (pD je (q0w p1 h1.2.2.2.2.1.2.1 w (by rw[q0s] at jp;exact jp)) ku).elim
        exact kc w (by rw[q0s] at kq;exact kq) (j0 ▸ mUl _ ku))
       have hQ_len:Q.length<=2*m:=by
        have hPm:P.length<=m_rob:=nLf (kn.trans (by dsimp only[n];have hnn:0<=(log (#S:O))^3:=(by positivity);linarith only[hnn,show 40/(1/100:O)*(log (#S:O))^3=4000*(log (#S:O))^3 by ring]))
        dsimp only[Q,kb,ks,P'];simp only[wLa,wLr,q0t];dsimp only[m];omega
       have h9:∀ w∈Q.support,w∈G1\/w∈P.support\/w∈G3:=λ w hw=>by
        dsimp only[Q] at hw;rw[wSa,wSa,q0q,q0s,q0s,q0s] at hw
        rcases hw with (jp | kq) | h3';exact Or.inl (q0w p1 h1.2.2.2.2.1.2.1 w jp);exact Or.inr (Or.inl kq);exact Or.inr (Or.inr (q0w p3 h2.2.2.2.2.1.2.1 w h3'))
       let j2:=A1∪A2∪Q.support.toFinset
       have j5:Disjoint Q.support.toFinset G2:=rD λ w hwQ hwG2=>by
        rcases h9 w (pTf hwQ) with kp | hP | ko;exact pD h1.2.2.2.1 kp hwG2
        exact pD h1.2.2.2.1 (kd w hP (j1 ▸ mUr _ hwG2) ▸ k4) hwG2;exact pD h0 (j0 ▸ mUl _ ko) (mUr _ (j1 ▸ mUr _ hwG2))
       have j4:Disjoint Q.support.toFinset G4:=rD λ w hwQ hwG4=>by
        rcases h9 w (pTf hwQ) with kp | hP | ko;exact pD h0 (j0 ▸ mUr _ hwG4) (mUr _ (j1 ▸ mUl _ kp))
        exact pD h2.2.2.2.1 (kc w hP (j0 ▸ mUr _ hwG4) ▸ ky) hwG4;exact pD h2.2.2.2.1 ko hwG4
       refine ⟨u2,u4,G2,G4,j2,l1+Q.length+l2,⟨uS (uS h1.1 (h2.1.trans j3)) (λ w hw=>q0w Q (h1.2.2.2.2.1.1 h1.2.2.2.2.1.2.1) w (pTf hw)),
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h1.2.2.1,rD λ z ji hzG2=>pD h6 ji (mUr _ (j1 ▸ mUr _ hzG2))⟩,j5⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨rD λ z jk hzG4=>pD h0 (j0 ▸ mUr _ hzG4) (mUl _ (mUr _ jk)),h2.2.2.1⟩,j4⟩,
        rD λ z hz2 hz4=>pD h0 (j0 ▸ mUr _ hz4) (mUr _ (j1 ▸ mUr _ hz2)),
        h1.2.2.2.2.2.1,q0B (q0A h2.2.2.2.2.2.1 j3) (by dsimp only[m,m_rob,n];omega),
        by have:=cUl (A1∪A2) Q.support.toFinset;have:=cUl A1 A2;have:=q0y Q;have:=h1.2.2.2.2.2.2.1;have:=h2.2.2.2.2.2.2.1;have:10*m*(j+1)=10*m*j+10*m:=(by ring);dsimp only[j2,m,m_rob,n] at *;omega,
        λ i hi=>by
         let i1:=min i j;let i2:=i - i1
         obtain ⟨R1,ju,hR1l⟩:=h1.2.2.2.2.2.2.2 i1 (min_le_right i j);obtain ⟨R2,jt,hR2l⟩:=h2.2.2.2.2.2.2.2 i2 (by omega)
         have hR1m:=q0w R1 (mUr _ (mem_insert_self u1 {u2}));have hR2m:=q0w R2 (mUr _ (mem_insert_self u3 {u4}))
         let kr:=(q0r (T:=j2∪{u2,u4}) R1 (λ w hw=>by rcases pU (hR1m w hw) with hA | ka;exact mUl _ (mUl _ (mUl _ hA));simp only[mem_insert,mSg] at ka;rcases ka with rfl | rfl;exact mUl _ (mUr _ (rT (wSm Q)));exact mUr _ (mem_insert_self w {u4}))).reverse
         let Q':=q0r (T:=j2∪{u2,u4}) Q (λ w hw=>mUl _ (mUr _ (rT hw)))
         let w7:=q0r (T:=j2∪{u2,u4}) R2 (λ w hw=>by rcases pU (hR2m w hw) with hA | k1;exact mUl _ (mUl _ (mUr _ hA));simp only[mem_insert,mSg] at k1;rcases k1 with rfl | rfl;exact mUl _ (mUr _ (rT (wEm Q)));exact mUr _ (mem_insert_of_mem (mSs w)))
         have wg:=q0x kr Q' (q0v _ _ ju).reverse (q0v _ _ k8) (λ w hw1 hw2=>by
          rw[q0q,q0s] at hw1;rw[q0s] at hw2;rcases pU (hR1m w hw1) with kf | jl
          . exfalso;rcases h9 w hw2 with kp | hP | ko;exact pD h1.2.1 kf kp;exact (pS (hPW w hP)).2 (mUl _ (mUr _ kf));exact pD h0 (j0 ▸ mUl _ ko) (mUl _ (mUr _ kf))
          . simp only[mem_insert,mSg] at jl;rcases jl with rfl | rfl;rfl;exact absurd h1.2.2.2.2.2.1.2.1 (pD j5 (rT hw2)))
         have kl:=q0x (kr.append Q') w7 wg (q0v _ _ jt) (λ w hw1 hw2=>by
          rw[q0s] at hw2;rw[wSa] at hw1;rcases hw1 with w1 | wh
          . exfalso;rw[q0q,q0s] at w1
            have kt:w∈U':=by rcases pU (hR1m w w1) with hA | ka;exact mUl _ (mUr _ hA);simp only[mem_insert,mSg] at ka;exact mUr _ (j1 ▸ by rcases ka with rfl | rfl;exact mUl _ h1.2.2.2.2.1.2.1;exact mUr _ h1.2.2.2.2.2.1.2.1)
            rcases pU (hR2m w hw2) with wi | k1;exact pD h6 wi kt
            simp only[mem_insert,mSg] at k1;exact pD h0 (j0 ▸ by rcases k1 with rfl | rfl;exact mUl _ h2.2.2.2.2.1.2.1;exact mUr _ h2.2.2.2.2.2.1.2.1) kt
          . rw[q0s] at wh;rcases pU (hR2m w hw2) with ke | kv
            . exfalso;rcases h9 w wh with kp | hP | ko;exact pD h6 ke (mUr _ (j1 ▸ mUl _ kp));exact (pS (hPW w hP)).2 (mUr _ ke);exact pD h2.2.1 ke ko
            . simp only[mem_insert,mSg] at kv;rcases kv with rfl | rfl;rfl;exact absurd h2.2.2.2.2.2.1.2.1 (pD j4 (rT wh)))
         exact ⟨(kr.append Q').append w7,kl,by dsimp only[kr,Q',w7];simp only[wLa,wLr,q0t];omega⟩⟩⟩
      rcases pU ki with wo | wn <;> rcases pU wf with wm | wl
      . exact jb v1 v2 v3 v4 F1 F2 F3 F4 h5 h8 rfl rfl wo wm
      . exact jb v1 v2 v4 v3 F1 F2 F4 F3 h5 (q1i h8) rfl (union_comm _ _) wo wl
      . exact jb v2 v1 v3 v4 F2 F1 F3 F4 (q1i h5) h8 (union_comm _ _) rfl wn wm
      . exact jb v2 v1 v4 v3 F2 F1 F4 F3 (q1i h5) (q1i h8) (union_comm _ _) (union_comm _ _) wn wl
 obtain ⟨v1,v2,F1,F2,A,l,j7⟩:=w9 r hr1 le_rfl;obtain ⟨F1',jg,jw⟩:=q0E j7.2.2.2.2.1 jx jh;obtain ⟨F2',jf,jv⟩:=q0E j7.2.2.2.2.2.1 jx jh
 exact ⟨v1,v2,F1',F2',A,l,⟨j7.1,disjoint_of_subset_right jg j7.2.1,disjoint_of_subset_right jf j7.2.2.1,Disjoint.mono jg jf j7.2.2.2.1,jw,jv,j7.2.2.2.2.2.2.1,j7.2.2.2.2.2.2.2⟩⟩

set_option maxHeartbeats 400000 in
lemma q1E_cyc : ∃ d0:ℕ,100<=d0/\∀ {V:Type*} [Fintype V] (H:SG V) (S:FS V) (col:V->Bool) (d m_cyc:ℕ),
  d0<=d->d<=#S->qk H col->qQ H S (1/100) ((1/50:O)*(d:O))->(∀ v∈S,d<=dS H S v)->¬ qH H S (d/2) ->
  Even m_cyc->(log (#S:O))^7<=(m_cyc:O)->(m_cyc:O)<=(#S:O)/(log (#S:O))^12 -> m_cyc∈H.cycleLengths:=by
 have h01:(0:O) < 1/100:=by norm_num
 have h02:(1/100:O) < 1:=by norm_num
 have h03:(0:O) < 1/50:=by norm_num
 have h04:(1/50:O)<=1/25:=by norm_num
 obtain ⟨d1,hd1_100,hadj⟩:=q1C (e2:=1/50) (K:=11) h03 h04 (by omega)
 obtain ⟨d2,_,hb2⟩:=boost2 (e1:=1/100) (e2:=1/50) h01 h02 h03 h04
 obtain ⟨d3,_,hpath⟩:=q1f (e1:=1/100) (e2:=1/50) h01 h02 h03 h04
 let C:O:=100*(4*21000)^2+10
 obtain ⟨d4,_,hB0⟩:=ev_d0 ((eGe 1000).and <| (lGe (max 4 (2*C+1))).and <| (ev_q1 (C:=1) 21).and (ev_q1 (C:=4) 18))
 refine ⟨max (max d1 (max d2 d3)) d4,lT (lT hd1_100 (lMl _ _)) (lMl _ _),
  λ{V} _ H S col d m_cyc hd hdn hbip hexp hmindeg hnoK2 hm_ev hmlb hmub=>?_⟩
 have hd1:d1<=d:=lT (lMl _ _) (lT (lMl _ _) hd);have hd2:d2<=d:=lT (lMl _ _) (lT (lMr _ _) (lT (lMl _ _) hd));have hd3:d3<=d:=lT (lMr _ _) (lT (lMr _ _) (lT (lMl _ _) hd))
 set n:O:=(#S:O);set D:=ceil ((log n)^10);set m_rob:=floor (21000*(log n)^3);set m_adj:=4*m_rob;set r:=8*m_adj
 obtain ⟨hn1000,hl,hlog21,h4l18⟩:=hB0 n (by dsimp only[n];exact_mod_cast (lMr _ _).trans (hd.trans hdn))
 rw[one_mul] at hlog21
 have hln4:4<=log n:=lT (lMl _ _) hl;have hlC:2*C+1<=log n:=lT (lMr _ _) hl;have hl1:1<=log n:=by linarith only[hln4]
 have hDlb:(log n)^10<=(D:O):=nLc _
 have hDub:(D:O)<=(log n)^11:=(ceil_lt_add_one (by positivity)).le.trans (by nlinarith only[oLp hl1 (n:=10),hln4,show (log n)^11=log n*(log n)^10 by ring])
 have hm_rob_ub:(m_rob:O)<=21000*(log n)^3:=nFl (by positivity)
 have hm_lb:100/(1/100:O)*(log n)^3<=(m_adj:O):=by dsimp only[m_adj];push_cast;linarith only[nL1 (21000*(log n)^3),oLp hl1 (n:=3)]
 have hm_ub:(m_adj:O)<=1000/(1/100:O)*(log n)^3:=by dsimp only[m_adj];push_cast;linarith only[hm_rob_ub,show (0:O)<=(log n)^3 by positivity]
 have hm_pos:1<=m_adj:=by exact_mod_cast (show (1:O)<=(m_adj:O) by linarith only[oLp hl1 (n:=3),hm_lb])
 obtain ⟨v1,v2,F1,F2,A,l_adj,hAS,hAF1,hAF2,hF12,hF1,hF2,hAcard_n,hPaths_adj⟩:=by
  have:=hadj H S ∅ col d D r hd1 hdn hbip hexp hmindeg hnoK2 hDlb hDub (by dsimp only[r];omega) (by dsimp only[r,m_adj,m_rob,n];omega) (empty_subset _) (by simp)
  rwa[sdiff_empty] at this
 have hF1':q0z H (S \ A) v1 D m_adj F1:=⟨λ z hz=>rS ⟨hF1.1 hz,λ hA=>pD hAF1 hA hz⟩,hF1.2.1,hF1.2.2.1,hF1.2.2.2⟩
 have hF2':q0z H (S \ A) v2 D m_adj F2:=⟨λ z hz=>rS ⟨hF2.1 hz,λ hA=>pD hAF2 hA hz⟩,hF2.2.1,hF2.2.2.1,hF2.2.2.2⟩
 have hm2_bd:100*(m_adj:O)^2+10<=(log n)^7/2:=by
  have h1:(m_adj:O)^2<=(4*21000*(log n)^3)^2:=pLl (nCn m_adj) (by dsimp only[m_adj];push_cast;linarith only[hm_rob_ub]) 2
  have h2:=mlR (show 2*C<=log n by linarith only[hlC]) (by positivity:(0:O)<=(log n)^6)
  dsimp only[C] at h2;nlinarith only[h1,h2,oLp hl1 (n:=6),show (4*21000*(log n)^3)^2=(4*21000)^2*(log n)^6 by ring,show log n*(log n)^6=(log n)^7 by ring]
 have hA_l7:(#A:O)<=(log n)^7/2:=by
  have h1:(#A:O)<=80*(m_adj:O)^2:=by exact_mod_cast (show #A<=80*m_adj^2 by dsimp only[r,m_adj] at hAcard_n ⊢;nlinarith)
  linarith only[h1,hm2_bd,sq_nonneg (m_adj:O)]
 have hA_D:∀ {X:O},(log n)^10<=X->(#A:O)<=X/(log n)^3:=λ hX=>by rw[lDi (by positivity)];have:=mlR (show (#A:O)<=(log n)^7 by linarith only[hA_l7,show (0:O)<=(log n)^7 by positivity]) (by positivity:(0:O)<=(log n)^3);linarith only[this,hX,show (log n)^7*(log n)^3=(log n)^10 by ring]
 obtain ⟨F1',F2',hF1'b,hF2'b,hF12'⟩:=hb2 H S A d D m_adj v1 v2 F1 F2 hd2 hdn hexp hmindeg hDlb (hDub.trans (by rw[lDi (by positivity),<- pow_add];exact hlog21)) hm_lb hm_ub hAS (hA_D hDlb) hF1' hF2' hF12
 set D':=#S/(m_adj^2)
 have hD'_lb:n/(log n)^7 - 1<=(D':O):=by
  have h1:n/(log n)^7<=n/((m_adj:O)^2):=dLl (by linarith only[hn1000]) (by positivity) (by linarith only[hm2_bd,sq_nonneg (m_adj:O),show (0:O)<=(log n)^7 by positivity])
  have hdm:#S < (D'+1)*(m_adj^2):=by have:=Nat.div_add_mod #S (m_adj^2);have:=mod_lt #S (by positivity:0 < m_adj^2);dsimp only[D'];nlinarith
  have h2:n/((m_adj:O)^2) - 1 < (D':O):=by rw[sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)];dsimp only[n,D'];exact_mod_cast hdm
  linarith only[h1,h2]
 have hD'_l10:(log n)^10<=(D':O):=by
  have h1:4*(log n)^11<=n/(log n)^7:=by rw[lDi (by positivity)];linarith only[h4l18,show 4*(log n)^11*(log n)^7=4*(log n)^18 by ring]
  linarith only[h1,hD'_lb,pLr hl1 (by omega:10<=11),oLp hl1 (n:=10)]
 have hD'_ub:(D':O)<=n/(log n)^4:=by
  have h1:(D':O)*((m_adj:O)^2)<=n:=by dsimp only[n,D'];exact_mod_cast Nat.div_mul_le_self #S (m_adj^2)
  have h2:(log n)^4<=(m_adj:O)^2:=lT (by have:=pLr hl1 (by omega:4<=6);nlinarith only[this,show (100/(1/100:O)*(log n)^3)^2=(10000:O)^2*(log n)^6 by ring]) (pLl (by positivity) hm_lb 2)
  rw[lDi (by positivity)];exact (mlL h2 (nCn D')).trans h1
 obtain ⟨q0,hq0p,hq0l⟩:=hPaths_adj 0 (Nat.zero_le r)
 have hl_adj_le:l_adj<=#A+1:=by
  have:=List.toFinset_card_of_nodup hq0p.support_nodup;have:=cL (show q0.support.toFinset⊆A∪{v1,v2} from λ w hw=>q0w q0 (mUr _ (mem_insert_self v1 {v2})) w (pTf hw))
  have:=cUl A ({v1,v2}:FS V);have:=card_le_two (a:=v1) (b:=v2);have:=wLs q0;omega
 have hl_sum:l_adj+2*r<=m_cyc:=by
  have h1:((l_adj+2*r:ℕ):O)<=(#A:O)+1+16*(m_adj:O):=by dsimp only[r];push_cast;have:(l_adj:O)<=(#A:O)+1:=(by exact_mod_cast hl_adj_le);linarith only[this]
  have h2:16*(m_adj:O)<=16*(m_adj:O)^2:=by have:(1:O)<=(m_adj:O):=(by exact_mod_cast hm_pos);nlinarith only[this]
  exact_mod_cast (show ((l_adj+2*r:ℕ):O)<=(log n)^7 by linarith only[h1,h2,hA_l7,hm2_bd]).trans hmlb
 let l_tgt:=m_cyc - l_adj - 2*r
 have hlt_D':(l_tgt:O)<=(D':O)/(log n)^3:=by
  have h1:(l_tgt:O)<=(m_cyc:O):=by exact_mod_cast (show l_tgt<=m_cyc by dsimp only[l_tgt];omega)
  have h2:n/(log n)^12<=(D':O)/(log n)^3:=by
   rw[lDi (by positivity),show n/(log n)^12*(log n)^3=n/(log n)^9 by have:(log n)≠0:=(by linarith only[hln4]);field_simp [this]]
   have h2c:2*n/(log n)^9<=n/(log n)^7:=by
    rw[div_le_div_iff₀ (by positivity) (by positivity)]
    have h16:(16:O)<=(log n)^2:=(by calc (16:O)=4^2:=by norm_num
     _<=(log n)^2:=pLl (by norm_num) hln4 2)
    have hm:=mlL (show (2:O)<=(log n)^2 by linarith only[h16]) (show (0:O)<=n*(log n)^7 by positivity)
    linarith only[hm,show n*(log n)^7*(log n)^2=n*(log n)^9 by ring,show 2*n*(log n)^7=n*(log n)^7*2 by ring]
   have h2d:1<=n/(log n)^9:=by rw[lDi (by positivity)];linarith only[pLr hl1 (by omega:9<=18),h4l18,show (0:O)<=(log n)^9 by positivity]
   linarith only[h2c,h2d,hD'_lb,show 2*n/(log n)^9=n/(log n)^9+n/(log n)^9 by ring]
  exact h1.trans (hmub.trans h2)
 obtain ⟨p,hp,hpl1,hpl2⟩:=hpath H S A F1' F2' d D' (3*m_adj) l_tgt v1 v2 hd3 hdn hexp hmindeg ((pLr hl1 (by omega:7<=10)).trans hD'_l10) hD'_ub (by push_cast;linarith only[hm_lb,nCn (α:=O) m_adj]) (by push_cast;linarith only[hm_ub]) hAS (hA_D hD'_l10) hF1'b hF2'b hF12' hlt_D'
 have hv12:v1≠v2:=λ h=>pD hF12 hF1.2.1 (h ▸ hF2.2.1)
 have hpar_p:=qm (G:=q3 H (S \ A)) (λ u v h=>hbip u v h.1) p
 have hpar_q0:Even l_adj↔col v1=col v2:=by rw[Nat.mul_zero,Nat.add_zero] at hq0l;rw[<- hq0l];exact qm (G:=q3 H (A∪{v1,v2})) (λ u v h=>hbip u v h.1) q0
 have hdiff_ev:Even (m_cyc - (p.length+l_adj)):=by
  have hp_le:p.length+l_adj<=m_cyc:=by dsimp only[l_tgt,r] at hpl1 hpl2 ⊢;omega
  have hsum:Even (p.length+l_adj):=by by_cases hc:col v1=col v2;exact (hpar_p.mpr hc).add (hpar_q0.mpr hc);obtain ⟨a,ha⟩:=Nat.not_even_iff_odd.mp (λ h=>hc (hpar_p.mp h));obtain ⟨b,hb⟩:=Nat.not_even_iff_odd.mp (λ h=>hc (hpar_q0.mp h));exact ⟨a+b+1,by omega⟩
  obtain ⟨a,ha⟩:=hm_ev;obtain ⟨b,hb⟩:=hsum;exact ⟨a - b,by omega⟩
 let i:=(m_cyc - (p.length+l_adj))/2
 obtain ⟨q,hqp,hql⟩:=hPaths_adj i (by dsimp only[i,l_tgt,r] at hpl1 hpl2 ⊢;omega)
 have hlen_eq:p.length+q.length=m_cyc:=by obtain ⟨k,hk⟩:=hdiff_ev;dsimp only[i,l_tgt,r] at hql hpl1 hpl2 ⊢;omega
 let pS:(q3 H S).Walk v1 v2:=q0r p (λ w hw=>sS (q0w p (hF1'.1 hF1'.2.1) w hw))
 let qS:(q3 H S).Walk v1 v2:=q0r q (λ w hw=>by rcases pU (q0w q (mUr _ (mem_insert_self v1 {v2})) w hw) with hA | h12;exact hAS hA;simp only[mem_insert,mSg] at h12;rcases h12 with rfl | rfl;exact hF1.1 hF1.2.1;exact hF2.1 hF2.2.1)
 have hp1:1<=pS.length:=by rw[q0t];by_contra h;exact hv12 (eq_of_length_eq_zero (by omega:p.length=0))
 have hq1:1<=qS.length:=by rw[q0t];by_contra h;exact hv12 (eq_of_length_eq_zero (by omega:q.length=0))
 have h3:3<=pS.length+qS.length:=by rw[q0t,q0t,hlen_eq];have:(4:O)<=(log n)^7:=(by calc (4:O)<=4^7:=by norm_num
  _<=(log n)^7:=pLl (by norm_num) hln4 7);exact_mod_cast (show (3:O)<=(m_cyc:O) by linarith only[this,hmlb])
 exact q4 (show q3 H S<=H from λ _ _ h=>h.1) ⟨v1,pS.append qS.reverse,q0I pS qS (q0v _ _ hp) (q0v _ _ hqp) hp1 hq1 h3 (λ w hwp hwq=>by
  rw[q0s] at hwp hwq;have h1:=(Finset.mem_sdiff.mp (q0w p (hF1'.1 hF1'.2.1) w hwp)).2
  rcases pU (q0w q (mUr _ (mem_insert_self v1 {v2})) w hwq) with hA | h12;exact absurd hA h1;simpa only[mem_insert,mSg] using h12),by rw[wLa,wLr,q0t,q0t,hlen_eq]⟩
lemma q1I : ∀ e > (0:O),∀ᶠ k:O in atTop, ∀ (n:ℕ) (V:Type) [Fintype V] (G:SG V), 0 < n->Fintype.card V=n->(G.edgeSet.ncard:O)=k*n->(∑ᶠ a∈G.cycleLengths,(1:O)/a)>=(1/2 - e)*log k:=by
 obtain ⟨d1,j3,jg⟩:=q1E_cyc;obtain ⟨d2,_,jz⟩:=ev_d0 ((eGe (exp 2000000)).and (q01 (C:=1) 12 (β:=1/2) (by norm_num)));let d0:=max d1 d2;intro e hε
 filter_upwards [eGe (max (4*(d0:O)+8) (exp 4000010)),q01 (C:=8) 13 (β:=1/2) (by norm_num),q02 (C:=22/e) 1 (β:=1) (by norm_num),lGe (max 4000010 (10/e))] with k hk hlog13 hll_eps hlk
 rw[pow_one,r1] at hll_eps
 have hk_d0:4*(d0:O)+8<=k:=lT (lMl _ _) hk;have j5:exp 4000010<=k:=lT (lMr _ _) hk
 have hlk_big:4000010<=log k:=lT (lMl _ _) hlk;have j2:10/e<=log k:=lT (lMr _ _) hlk;have h4:0 < k:=lL2 (ePp _) j5
 intro n V _ G hn j4 j8;let d:=floor (k/4);have h6:d0<=d:=nLf (by linarith);have hd_le:(d:O)<=k/4:=nFl (by positivity)
 have jm:d1<=d:=lT (lMl _ _) h6;have hdx:(d2:O)<=(d:O):=by exact_mod_cast (lMr _ _).trans h6
 have j1:k/8<=(d:O):=by linarith[nL1 (k/4),add_one_le_exp (4000010:O)]
 have j6:(univ:FS V).Nonempty:=card_pos.mp (by rw[card_univ,j4];exact hn)
 have jb:8*(d:O)*(#(univ:FS V):O)<=∑ u∈(univ:FS V),(dS G univ u:O):=by
  have h1:∀ u:V,dS G univ u=G.degree u:=λ u=>by unfold dS;rw[<- G.card_neighborFinset_eq_degree];congr 1;ext x;simp
  simp_rw[h1];rw[<- Nat.cast_sum,G.sum_degrees_eq_twice_card_edges];push_cast
  rw[show (G.edgeFinset.card:O)=(G.edgeSet.ncard:O) by rw[Set.ncard_eq_toFinset_card' G.edgeSet];simp[SimpleGraph.edgeFinset],j8,card_univ,j4];nlinarith[show (0:O)<=(n:O) by positivity]
 obtain ⟨je,_⟩:=jz (d:O) hdx;have hd_pos:(0:O) < (d:O):=lL2 (ePp _) je;have hld:2000000<=log (d:O):=by rw[lIe hd_pos];exact je
 obtain ⟨H,S,jl,ju,_,jj,ji,jr,jd⟩:=qV G univ (d:=d) (e2:=1/50) (by have:=j3.trans jm;omega) (by norm_num) j6 jb
 have js:d<=#S:=by obtain ⟨u,hu⟩:=jj;exact (jd u hu).trans (cL (filter_subset _ _))
 have hmd:∃ L:O,(d:O)/(log (d:O))^13<=L/\∀ m:ℕ,Even m->(log L)^8<=(m:O)->(m:O)<=L->m∈G.cycleLengths:=by
  by_cases jy:qH H S (d/2)
  . refine ⟨2*((d/2:ℕ):O),?_,λ m hm hmlb hmub=>?_⟩
    . have h1:(d:O)<=2*((d/2:ℕ):O)+1:=by exact_mod_cast (show d<=2*(d/2)+1 by omega)
      have h2:(2:O)<=(log (d:O))^13:=(by norm_num:(2:O)<=2000000^13).trans (pLl (by norm_num) hld 13)
      have:=dLl hd_pos.le (by norm_num) h2;linarith[add_one_le_exp (2000000:O)]
    . have hm6:6<=m:=by
       have h1:(d:O) - 2<=2*((d/2:ℕ):O):=by have:(d:O)<=2*((d/2:ℕ):O)+1:=(by exact_mod_cast (show d<=2*(d/2)+1 by omega));linarith
       have hx4:(4:O)<=(d:O):=by linarith[add_one_le_exp (2000000:O)]
       have jq:(2:O)<=log ((d:O) - 2):=by rw[lIe (by linarith)];have h2:exp 2*2<=exp 2*exp 100:=mlL (by linarith[add_one_le_exp (100:O)]) (ePp _).le;rw[<- exp_add] at h2;have:=eLe.mpr (show (2+100:O)<=2000000 by norm_num);linarith
       exact_mod_cast ((by norm_num:(6:O)<=2^8).trans (pLl (by norm_num) (jq.trans (lLl (by linarith) h1)) 8)).trans hmlb
      exact q4 ju (qI jy (by have:=j3.trans jm;omega) m hm hm6 (by exact_mod_cast hmub))
  . set ns:O:=(#S:O);set L:O:=ns/(log ns)^12
    obtain ⟨j9,h6'⟩:=jz ns (hdx.trans (by dsimp only[ns];exact_mod_cast js));rw[one_mul] at h6'
    have h5:0 < ns:=lL2 (ePp _) j9;have h7:2000000<=log ns:=by rw[lIe h5];exact j9
    refine ⟨L,(dLl (nCn d) (by positivity) (pLr (by linarith) (by omega:12<=13))).trans (qZ_gen (k:=12) (by omega) ((eLe.mpr (by norm_num)).trans je) (by dsimp only[ns];exact_mod_cast js)),λ m hm hmlb hmub=>?_⟩
    have h8:ns^(1/2:O)<=L:=by dsimp only[L];rw[lDi (by positivity)];have hsq:ns^(1/2:O)*ns^(1/2:O)=ns:=(by rw[<- rpow_add h5];norm_num);have:=mlL h6' (rNn h5.le (1/2:O));linarith
    have j2':log ns/2<=log L:=by have h1:=lLl (rpow_pos_of_pos h5 _) h8;rw[Real.log_rpow h5] at h1;linarith
    have hm_ge:(log ns)^7<=(m:O):=by have h1:(log ns/2)^8<=(log L)^8:=pLl (by linarith) j2' 8;have:(1:O)<=(log ns)^7:=oLp (by linarith);nlinarith[show (log ns/2)^8=(log ns/256)*(log ns)^7 by ring]
    exact q4 ju (jg H S jl d m jm js ji jr jd jy hm hm_ge hmub)
 obtain ⟨L,j9,j7⟩:=hmd;let L0:O:=k/(8*(log k)^13)
 have h7:L0<=L:=by
  have h5:0 < log (d:O):=lPs (by exact_mod_cast (show 1 < d by have:=j3.trans jm;omega))
  exact ((show L0<=(d:O)/(log k)^13 by dsimp only[L0];rw[show k/(8*(log k)^13)=(k/8)/(log k)^13 by ring];exact dLr j1 (by positivity)).trans (dLl hd_pos.le (pow_pos h5 13) (pLl h5.le (lLl hd_pos (by linarith)) 13))).trans j9
 have h0:exp 2000000<=L0:=
  (by rw[rpow_def_of_pos h4];exact eLe.mpr (by linarith):exp 2000000<=k^(1/2:O)).trans (by dsimp only[L0];rw[lDi (by positivity)];have hsq:k^(1/2:O)*k^(1/2:O)=k:=(by rw[<- rpow_add h4];norm_num);have:=mlL hlog13 (rNn h4.le (1/2:O));linarith)
 have hW_ge:=qG G (h0.trans h7) j7;rw[q7];have h8:0 < L0:=lL2 (ePp _) h0
 have hmono_L:log L0 - 8*log (log L0)<=log L - 8*log (log L):=by
  have ha:9<=log L0:=by rw[lIe h8];exact (eLe.mpr (by norm_num)).trans h0
  have hab:log L0<=log L:=lLl h8 h7;have hlx:0 < log L0:=(by linarith);have hly:0 < log L:=(by linarith)
  have h1:log (log L) - log (log L0)<=(log L - log L0)/log L0:=by rw[<- Real.log_div hly.ne' hlx.ne'];exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp)
  have h2:(log L - log L0)/log L0<=(log L - log L0)/9:=dLl (by linarith) (by norm_num) ha
  linarith
 have hlogL0:log L0=log k - log 8 - 13*log (log k):=by dsimp only[L0];rw[Real.log_div h4.ne' (by positivity),log_mul (by norm_num) (by positivity),lP];ring
 have h3:log L0<=log k:=lLl h8 (dLs h4.le (by have:(1:O)<=(log k)^13:=oLp (by linarith);linarith))
 have hll_L0:log (log L0)<=log (log k):=lLl (by rw[lIt h8];exact lL2 (exp_lt_exp.mpr (by norm_num)) h0) h3
 have hlog8:log 8<=3:=(lLl (by norm_num) (by have:=Real.sum_le_exp_of_nonneg (x:=(3:O)) (by norm_num) 4;simp[sum_range_succ,factorial] at this;norm_num at this;linarith)).trans (by rw[log_exp])
 have h21ll:21*log (log k)<=e*log k:=by have h1:=mlL hll_eps hε.le;rw[<- mul_assoc,mul_div_cancel₀ _ hε.ne'] at h1;have:=lNn (show (1:O)<=log k by linarith);linarith
 have h8_le:(8:O)<=e*log k:=by have h1:=mlL j2 hε.le;rw[mul_div_cancel₀ _ hε.ne'] at h1;linarith
 linarith
end Erdos65LM
theorem OMA.solution : type_of% @Erdos65.erdos_65.variants.liu_montgomery := by
  exact Erdos65LM.q1I
end
