-- Credit: @longvvy
import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1
open Equiv Equiv.Perm OMA.S_aist_zieve_conjecture_three_branch_points OMA.R_aist_zieve_conjecture_three_branch_points_R1
namespace ZieveH1
open Multiset (ofList replicate_add coe_nil mem_filter sum_add sum_coe mem_of_mem_erase card_add sum_cons mem_coe mem_singleton singleton_add sum_replicate filter_eq_self coe_add pair_comm count_pos mem_cons_of_mem count_erase_of_ne mem_cons induction_on card_cons single_le_sum eq_replicate coe_eq_coe count_replicate le_iff_count coe_reverse mem_map_of_mem le_add_left coe_toList card_zero filter_add_not eq_of_mem_replicate count_le_card card_le_card count_eq_zero card_erase_of_mem filter_cons map_cons filter_add filter_le map_singleton count_erase_self card_eq_one count_add mem_replicate sum_zero mem_cons_self card_pos card_eq_two map_coe mem_erase_of_ne sum_eq_zero_iff mem_map)
open List (ofFn mem_append map_append map_map not_mem_nil finRange map_congr_left mem_of_mem_drop sum_append pairwise_append getElem_ofFn pairwise_map length_take_of_le getElem_replicate mem_append_right sum_nil getElem_append mem_append_left length_cons nodup_nil map_nil filter_eq_nil_iff filter_nil count_nil map_ofFn mem_finRange eq_replicate_iff mem_of_mem_take nodup_finRange getElem_append_left mem_reverse ofFn_succ' concat_eq_append get_mem nodup_append getElem_reverse take_take length_drop append_nil)
open Finset (mem_image mem_union card_union_of_disjoint mem_union_right mem_insert mem_range card_image_of_injective eq_univ_of_card sum_le_sum disjoint_left card_pair mem_union_left card_range insert_val_of_notMem card_univ mem_biUnion card_fin sum_eq_zero card_filter card_bij mul_sum)
abbrev MN:=Multiset ℕ
abbrev R {α:Type*} (n:ℕ) (a:α):=Multiset.replicate n a
abbrev fC {d:ℕ} (σ:Perm (Fin d)):=fullCycleType σ
private lemma nZ (n:ℕ):0<=n:=Nat.zero_le n
private lemma nS {n m:ℕ} (h:m<=n):n-m+m=n:=Nat.sub_add_cancel h
private lemma sM {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
private lemma aZ {α:Type*} [AddZeroClass α] (a:α):a+0=a:=add_zero a
private lemma zA {α:Type*} [AddZeroClass α] (a:α):0+a=a:=zero_add a
private lemma aA {α:Type*} [AddSemigroup α] (a b c:α):a+b+c=a+(b+c):=add_assoc a b c
private lemma mC {α:Type*} [CommMagma α] (a b:α):a*b=b*a:=mul_comm a b
private lemma lCo {α:Type*} {a:α} (y:α) {l:List α} (h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
private lemma lC {α:Type*} {a b:α} {l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
private lemma lM {α β:Type*} {f:α->β} {b:β} {l:List α}:b∈l.map f↔∃ a∈l,f a=b:=List.mem_map
private lemma rA {α:Type*} (n m:ℕ) (a:α):R (n+m) a=R n a+R m a:=Multiset.replicate_add n m a
private lemma pM {α:Type*} (f g:Perm α) (x:α):(f*g) x=f (g x):=Perm.mul_apply f g x
private lemma sN {α:Type*} [DecidableEq α] {a b c:α} (h1:c≠a) (h2:c≠b):swap a b c=c:=swap_apply_of_ne_of_ne h1 h2
private lemma cA {α β:Type*} (f:α->β) {a b:α} (h:a=b):f a=f b:=congrArg f h
private lemma cR {α:Type*} (n:ℕ) (a:α):(↑(List.replicate n a):Multiset α)=R n a:=Multiset.coe_replicate n a
private lemma aC {α:Type*} [Add α] [IsRightCancelAdd α] {a b c:α} (h:a+b=c+b):a=c:=add_right_cancel h
private lemma sD {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {f g:ι->β}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=Finset.sum_add_distrib
private lemma cI (n:ℕ):Function.Injective (Fin.castSucc:Fin n->Fin (n+1)):=Fin.castSucc_injective n
private lemma sR {α:Type*} (f:Perm α) (x:α):f.SameCycle x x:=SameCycle.refl f x
private lemma iC {α:Type*} (a:α) (s:Multiset α):insert a s=a::ₘs:=Multiset.insert_eq_cons a s
private lemma mI {α β:Type*} [DecidableEq β] (f:α->β) {s:Finset α} {a:α} (h:a∈s):f a∈s.image f:=Finset.mem_image_of_mem f h
private lemma eN {α:Type*} {l:List α} (h:l.length=0):l=[]:=List.eq_nil_of_length_eq_zero h
private lemma pW {α:Type*} {P:α->α->Prop} {a:α} {l:List α}:List.Pairwise P (a::l)↔(∀ a'∈l,P a a')/\List.Pairwise P l:=List.pairwise_cons
private lemma rCs {α:Type*} [DecidableEq α] (n:ℕ) (a:α):(R n a).count a=n:=by simp[R]
private lemma rCt {α:Type*} [DecidableEq α] (n:ℕ) (a b:α):(R n a).count b=if a=b then n else 0:=by simp[R,Multiset.count_replicate]
private lemma rSc {α:Type*} (n:ℕ) (a:α):R (n+1) a=a::ₘR n a:=by simp[R,Multiset.replicate_succ]
private lemma mSr {α:Type*} [AddCommMonoid α] (n:ℕ) (a:α):(R n a).sum=n•a:=Multiset.sum_replicate n a
private lemma mSs {α:Type*} [AddCommMonoid α] (a:α):({a}:Multiset α).sum=a:=Multiset.sum_singleton a
private lemma mCr {α:Type*} (n:ℕ) (a:α):(R n a).card=n:=Multiset.card_replicate n a
private lemma mCs {α:Type*} (a:α):({a}:Multiset α).card=1:=Multiset.card_singleton a
private lemma mMf {α:Type*} {p:α->Prop} [DecidablePred p] {a:α} {s:Multiset α}:a∈s.filter p↔a∈s/\p a:=Multiset.mem_filter
private lemma mMa {α:Type*} {a:α} {s t:Multiset α}:a∈s+t↔a∈s\/a∈t:=Multiset.mem_add
private lemma mRz {α:Type*} (a:α):R 0 a=0:=Multiset.replicate_zero a
private lemma lLr {α:Type*} {n:ℕ} {a:α}:(List.replicate n a).length=n:=List.length_replicate
private lemma lSo {α:Type*} [AddCommMonoid α] {n:ℕ} (f:Fin n->α):(List.ofFn f).sum=∑ i,f i:=List.sum_ofFn
private lemma lEg {α:Type*} {l1 l2:List α} (hl:l1.length=l2.length) (h:∀ (i:ℕ) h1 h2,l1[i]'h1=l2[i]'h2):l1=l2:=List.ext_getElem hl h
private lemma lGm {α:Type*} {l:List α} {n:ℕ} (h:n<l.length):l[n]∈l:=List.getElem_mem h
private lemma fSn {ι β:Type*} [AddCommMonoid β] {s:Finset ι} (b:β):∑ _∈s,b=s.card•b:=Finset.sum_const b
private lemma fMu {α:Type*} [Fintype α] (x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
private lemma bFt:(false=true)=False:=Bool.false_eq_true
private lemma aCm {α:Type*} [AddCommMagma α] (a b:α):a+b=b+a:=add_comm a b
private lemma fCg {ι β:Type*} [AddCommMonoid β] {s t:Finset ι} {f g:ι->β} (h1:s=t) (h2:∀ x∈t,f x=g x):∑ x∈s,f x=∑ x∈t,g x:=Finset.sum_congr h1 h2
private lemma fCd {α β γ:Type*} (f:β->γ) (g:α->β):f∘g=λ x=>f (g x):=rfl
private lemma tAd {α:Type*} (n:ℕ) (l:List α):l.take n++l.drop n=l:=List.take_append_drop n l
private lemma mMe {α:Type*} [DecidableEq α] {a b:α} {s:Multiset α} (h:a∈s.erase b):a∈s:=Multiset.mem_of_mem_erase h
private lemma cPe {α:Type*} {s:Multiset α}:0<s.card↔∃ a,a∈s:=Multiset.card_pos_iff_exists_mem
def Rlz (d:ℕ) (a b c:MN):Prop :=
 ∃ x y z:Perm (Fin d),
  fC x=a/\fC y=b/\fC z=c /\
  x*y*z=1/\Transitive x y z
noncomputable def Z0 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α):Finset α :=
 Finset.univ.filter (λ x=>p.SameCycle a x)
lemma Z1 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x:α}:x∈Z0 p a↔p.SameCycle a x:=by simp[Z0]
lemma Z2 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α) :
  a∈Z0 p a :=
 Z1.mpr (sR p a)
lemma Z3 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b:α} (h:p.SameCycle a b):Z0 p a=Z0 p b:=by ext x;simp only[Z1];exact ⟨λ i=>h.symm.trans i,λ e=>h.trans e⟩
lemma Z4 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b:α} (h:¬ p.SameCycle a b):Disjoint (Z0 p a) (Z0 p b):=by rw[disjoint_left];intro x i e;exact h ((Z1.mp i).trans (Z1.mp e).symm)
lemma Z5 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a:α} (h:p a=a):Z0 p a={a}:=by ext x;simp only[Z1,Finset.mem_singleton];exact ⟨λ e=>(e.eq_of_left h).symm,λ hx=>hx▸sR p a⟩
lemma Z6 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a:α} (h:p a≠a):Z0 p a=(p.cycleOf a).support:=by
 classical
 ext x;rw[Z1,mem_support_cycleOf_iff];exact ⟨λ e=>⟨e,mem_support.mpr h⟩,λ ⟨e,_⟩=>e⟩
noncomputable def oL {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α):ℕ :=
 (Z0 p a).card
lemma Z7 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α) :
  0< oL p a :=
 Finset.card_pos.mpr ⟨a,Z2 p a⟩
lemma Z8 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α):oL p a=1↔p a=a:=by
 classical
 constructor
 ·
  intro h1;by_contra e
  have j:(p.cycleOf a).IsCycle:=isCycle_cycleOf p e;have o:2<=(p.cycleOf a).support.card:=j.two_le_card_support;rw[<- Z6 e] at o;change 2<=oL p a at o;omega
 · intro i;simp[oL,Z5 i]
lemma Z9 {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a:α} (h:p a≠a):oL p a=(p.cycleOf a).support.card:=by simp[oL,Z6 h]
lemma oLsc {α:Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b:α} (h:p.SameCycle a b):oL p a=oL p b:=by simp[oL,Z3 h]
lemma Z10 {d:ℕ} (p:Perm (Fin d)):p.cycleType.sum<=d:=by rw[sum_cycleType];simpa using Finset.card_le_univ p.support
lemma Z11 {d:ℕ} (p:Perm (Fin d)):(fC p).sum=d:=by have e:=Z10 p;simp[fC,fullCycleType,Nat.add_sub_of_le e]
lemma Z12 {d:ℕ} (p q:Perm (Fin d)):fC (q*p*q⁻¹)=fC p:=by simp[fC,fullCycleType]
lemma Z13 {d:ℕ} (p:Perm (Fin d)):fC p⁻¹=fC p:=by simp[fC,fullCycleType]
lemma Z14 {d d':ℕ} (h:d=d') (p:Perm (Fin d)):fC ((finCongr h).permCongr p)=fC p:=by subst h;simp[finCongr,fC,fullCycleType]
lemma Z15 {α:Type*} (p:Perm α) (x:α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x
lemma Z16 {α:Type*} (p:Perm α) (x:α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x
lemma scNp {α:Type*} {p:Perm α} {a b:α} {k:ℕ}
  (hk:(p^k) a=b):p.SameCycle a b :=
 ⟨(k:ℤ),by simpa[zpow_natCast] using hk⟩
lemma scSm {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b:α} (a9:¬ p.SameCycle a b):∀ x:α,((swap a b*p).SameCycle a x↔p.SameCycle a x\/p.SameCycle b x):=by
 classical
 let q:Perm α:=swap a b*p
 have a5:∀ u:α,∀ n:ℕ,(∀ k< n,(p^k) u≠p⁻¹ a/\(p^k) u≠p⁻¹ b) ->
   (q^n) u=(p^n) u:=by
  intro u n;induction n with
  | zero=>intro _;rfl
  | succ n ih =>
   intro r;have ih':(q^n) u=(p^n) u:=ih (λ k hk=>r k (Nat.lt_succ_of_lt hk));rw[pow_succ',pow_succ',pM,pM,ih'];have b6:p ((p^n) u)≠a:=by intro j;have i:p⁻¹ (p ((p^n) u))=p⁻¹ a:=cA (λ z=>p⁻¹ z) j;rw[Z16] at i;exact (r n (Nat.lt_succ_self n)).1 i
   have b5:p ((p^n) u)≠b:=by intro j;have i:p⁻¹ (p ((p^n) u))=p⁻¹ b:=cA (λ z=>p⁻¹ z) j;rw[Z16] at i;exact (r n (Nat.lt_succ_self n)).2 i
   change swap a b (p ((p^n) u))=p ((p^n) u);exact sN b6 b5
 have e:∀ y,p.SameCycle a y->q.SameCycle a y:=by
  intro y b9;obtain ⟨m,hm⟩:=b9.exists_nat_pow_eq;have s:∃ n:ℕ,(p^n) a=y:=⟨m,hm⟩;let n:=Nat.find s;have hn:(p^n) a=y:=Nat.find_spec s
  have r:∀ k< n,(p^k) a≠p⁻¹ a/\(p^k) a≠p⁻¹ b:=by
   intro k hk;refine ⟨?_,?_⟩
   ·
    intro j;have a4:(p^(k+1)) a=a:=by rw[pow_succ',pM,j,Z15]
    have v:n-(k+1)< n:=by omega
    have a2:(p^(n-(k+1))) a=y:=by
     have i:(p^(n-(k+1))) ((p^(k+1)) a)=(p^n) a:=by rw[<- pM,<- pow_add,nS (by omega)]
     rw[a4,hn] at i;exact i
    exact Nat.find_min s v a2
   ·
    intro j;apply a9;have i:(p^(k+1)) a=b:=by rw[pow_succ',pM,j,Z15]
    exact scNp i
  have a7:(q^n) a=y:=by rw[a5 a n r,hn]
  exact scNp a7
 have w:q.SameCycle a b:=by
  have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
  have b4:q.SameCycle a (p⁻¹ a):=e (p⁻¹ a) hp;have a8:q (p⁻¹ a)=b:=by change swap a b (p (p⁻¹ a))=b;rw[Z15,swap_apply_left]
  exact b4.trans ⟨1,by simpa using a8⟩
 have o:∀ y,p.SameCycle b y->q.SameCycle b y:=by
  intro y b7;obtain ⟨m,hm⟩:=b7.exists_nat_pow_eq;have s:∃ n:ℕ,(p^n) b=y:=⟨m,hm⟩;let n:=Nat.find s;have hn:(p^n) b=y:=Nat.find_spec s
  have r:∀ k< n,(p^k) b≠p⁻¹ a/\(p^k) b≠p⁻¹ b:=by
   intro k hk;refine ⟨?_,?_⟩
   ·
    intro j;apply a9;have i:(p^(k+1)) b=a:=by rw[pow_succ',pM,j,Z15]
    exact (scNp i).symm
   ·
    intro j;have a4:(p^(k+1)) b=b:=by rw[pow_succ',pM,j,Z15]
    have v:n-(k+1)< n:=by omega
    have a2:(p^(n-(k+1))) b=y:=by
     have i:(p^(n-(k+1))) ((p^(k+1)) b)=(p^n) b:=by rw[<- pM,<- pow_add,nS (by omega)]
     rw[a4,hn] at i;exact i
    exact Nat.find_min s v a2
  have a7:(q^n) b=y:=by rw[a5 b n r,hn]
  exact scNp a7
 have a6:∀ u,(p.SameCycle a u\/p.SameCycle b u) ->
   (p.SameCycle a (q u)\/p.SameCycle b (q u)):=by
  intro u hu;change p.SameCycle a (swap a b (p u))\/p.SameCycle b (swap a b (p u));by_cases i:p u=a
  · rw[i,swap_apply_left];exact Or.inr (sR p b)
  ·
   by_cases h2:p u=b
   · rw[h2,swap_apply_right];exact Or.inl (sR p a)
   ·
    rw[sN i h2];rcases hu with ha | hb
    · exact Or.inl (sameCycle_apply_right.mpr ha)
    · exact Or.inr (sameCycle_apply_right.mpr hb)
 have t:∀ n:ℕ,p.SameCycle a ((q^n) a)\/p.SameCycle b ((q^n) a):=by
  intro n;induction n with
  | zero=>exact Or.inl (sR p a)
  | succ n ih =>
   rw[pow_succ',pM];exact a6 _ ih
 intro x;constructor
 · intro b2;obtain ⟨n,hn⟩:=b2.exists_nat_pow_eq;rw[<- hn];exact t n
 ·
  intro hx;rcases hx with c0 | b8
  · exact e x c0
  · exact w.trans (o x b8)
lemma scSo {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x y:α} (r:¬ p.SameCycle a x) (q:¬ p.SameCycle b x):(swap a b*p).SameCycle x y↔p.SameCycle x y:=by
 have j:∀ z,p.SameCycle x z->(swap a b*p) z=p z:=by
  intro z o;change swap a b (p z)=p z;apply sN
  · intro i;exact r (i▸sameCycle_apply_right.mpr o).symm
  · intro i;exact q (i▸sameCycle_apply_right.mpr o).symm
 have e:∀ k:ℕ,((swap a b*p)^k) x=(p^k) x:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih =>
   rw[pow_succ',pow_succ',pM,pM,ih];exact j _ (scNp rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw[e n] at hn;exact scNp hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq;exact scNp (by rw[e n,hn])
lemma Z17 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a x:α} (e:p.SameCycle a x):(p.cycleOf a)⁻¹ x=p⁻¹ x:=by
 classical
 rw[inv_eq_iff_eq];have j:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr e;have i:(p.cycleOf a) (p⁻¹ x)=p (p⁻¹ x):=j.cycleOf_apply;rw[i,Z15]
lemma Z18 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a x:α} (e:¬ p.SameCycle a x):(p.cycleOf a)⁻¹ x=x:=by
 classical
 rw[inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle e).symm
lemma fcSm {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (s:¬ p.SameCycle a b):fC (swap a b*p)+{oL p a,oL p b}=fC p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b*p;have d8:a≠b:=λ h=>s (h▸sR p a);let i:=p.cycleOf a;let e:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p*i⁻¹*e⁻¹
 have w:i.Disjoint e:=by
  intro x;by_cases j:p.SameCycle a x
  · right;exact cycleOf_apply_of_not_sameCycle (λ o=>s (j.trans o.symm))
  · left;exact cycleOf_apply_of_not_sameCycle j
 have v:∀ x,p.SameCycle a x->r x=x:=by intro x j;have o:¬ p.SameCycle b x:=λ h=>s (j.trans h.symm);change p (i⁻¹ (e⁻¹ x))=x;rw[Z18 p o,Z17 p j,Z15]
 have t:∀ x,p.SameCycle b x->r x=x:=by intro x o;have j:¬ p.SameCycle a x:=λ h=>s (h.trans o.symm);have j':¬ p.SameCycle a (p⁻¹ x):=λ h=>j (sameCycle_symm_apply_right.mp h);change p (i⁻¹ (e⁻¹ x))=x;rw[Z17 p o,Z18 p j',Z15]
 have a5:r.Disjoint i:=by
  intro x;by_cases j:p.SameCycle a x
  · exact Or.inl (v x j)
  · exact Or.inr (cycleOf_apply_of_not_sameCycle j)
 have a4:r.Disjoint e:=by
  intro x;by_cases o:p.SameCycle b x
  · exact Or.inl (t x o)
  · exact Or.inr (cycleOf_apply_of_not_sameCycle o)
 have c8:p=i*e*r:=by
  have b4:i*e=e*i:=w.commute;have c5:r*i=i*r:=a5.commute;have c4:r*e=e*r:=a4.commute;have c9:i*e⁻¹=e⁻¹*i:=w.inv_right.commute
  calc p=p*(i⁻¹*i)*(e⁻¹*e):=by simp
   _= (p*i⁻¹*e⁻¹)*e*i:=by
    calc p*(i⁻¹*i)*(e⁻¹*e)
     = p*i⁻¹*(i*e⁻¹)*e:=by simp[mul_assoc]
     _= p*i⁻¹*(e⁻¹*i)*e:=by rw[c9]
     _= (p*i⁻¹*e⁻¹)*(i*e):=by simp[mul_assoc]
     _= (p*i⁻¹*e⁻¹)*(e*i):=by rw[b4]
     _= (p*i⁻¹*e⁻¹)*e*i:=by simp[mul_assoc]
   _= r*e*i:=rfl
   _= e*r*i:=by rw[c4]
   _= e*(r*i):=by rw[mul_assoc]
   _= e*(i*r):=by rw[c5]
   _= (e*i)*r:=by rw[<- mul_assoc]
   _= (i*e)*r:=by rw[b4]
 have b7:Z0 q a=Z0 p a ∪ Z0 p b:=by ext x;simp only[Z1,mem_union];exact scSm p s x
 have a7:q a≠a:=by
  intro d5
  have c0:q.SameCycle a b :=
   (scSm p s b).mpr (Or.inr (sR p b))
  exact d8 (c0.eq_of_left d5)
 have b8:qa.IsCycle:=isCycle_cycleOf q a7;have a8:qa.support.card=oL p a+oL p b:=by rw[<- Z6 a7,b7,card_union_of_disjoint (Z4 s)];rfl
 have a6:qa.Disjoint r:=by
  intro x;by_cases hx:p.SameCycle a x\/p.SameCycle b x
  ·
   rcases hx with j | o
   · exact Or.inr (v x j)
   · exact Or.inr (t x o)
  ·
   left
   exact cycleOf_apply_of_not_sameCycle
    (λ d4=>hx ((scSm p s x).mp d4))
 have c6:q=qa*r:=by
  apply Equiv.ext;intro x;by_cases hx:p.SameCycle a x\/p.SameCycle b x
  ·
   have c1:r x=x:=by rcases hx with j | o;exact v x j;exact t x o
   have c0:q.SameCycle a x:=(scSm p s x).mpr hx;change q x=qa (r x);rw[c1,c0.cycleOf_apply]
  ·
   push Not at hx;have c1:r x=p x:=by change p (i⁻¹ (e⁻¹ x))=p x;rw[Z18 p hx.2,Z18 p hx.1]
   have b9:¬ q.SameCycle a (p x):=λ h=>by
    rcases (scSm p s (p x)).mp h with h1 | h2
    · exact hx.1 (sameCycle_apply_right.mp h1)
    · exact hx.2 (sameCycle_apply_right.mp h2)
   have d3:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle b9
   have d7:q x=p x:=by
    change swap a b (p x)=p x;apply sN
    · intro c3;exact hx.1 (sameCycle_apply_right.mp (c3▸sR p a))
    · intro c3;exact hx.2 (sameCycle_apply_right.mp (c3▸sR p b))
   change q x=qa (r x);rw[c1,d3,d7]
 have a9:q.cycleType={oL p a+oL p b}+r.cycleType:=by rw[c6,a6.cycleType_mul,b8.cycleType,a8]
 have b2:p.cycleType=i.cycleType+e.cycleType+r.cycleType:=by have e0:(i*e).Disjoint r:=a5.symm.mul_left a4.symm;rw[c8,e0.cycleType_mul,w.cycleType_mul]
 have a2:∀ u:Fin d,(p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} /\
   (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
  intro u;by_cases hu:p u=u
  · have e1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have c2:oL p u=1:=(Z8 p u).mpr hu;simp[hu,e1,c2]
  · have d6:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have c2:oL p u=(p.cycleOf u).support.card:=Z9 hu;simp[hu,d6.cycleType,c2]
 have b6:=a2 a;have b5:=a2 b;have d0:=Z10 q;have d1:=Z10 p
 have d9:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
   (d-q.cycleType.sum)=d-p.cycleType.sum:=by
  have e2:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw[a9];simp
  have e3:p.cycleType.sum=i.cycleType.sum+e.cycleType.sum+r.cycleType.sum:=by rw[b2];simp[aA]
  have h1:i.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=b6.2;have h2:e.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=b5.2;omega
 have d2:R (d-p.cycleType.sum) 1 =
   (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
    R (d-q.cycleType.sum) 1:=by
  rw[<- d9,rA,rA];congr 1;congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp
 change q.cycleType+R (d-q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+R (d-p.cycleType.sum) 1+{oL p a+oL p b}
 rw[d2,a9,b2];have c7:({oL p a,oL p b}:MN)={oL p a}+{oL p b}:=rfl;rw[c7,<- b6.1,<- b5.1];simp only[i,e];abel
lemma Z19 {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (i:¬ p.SameCycle a b):fC (p*swap a b)+{oL p a,oL p b}=fC p+{oL p a+oL p b}:=by
 have e:p*swap a b=p*(swap a b*p)*p⁻¹:=by group
 rw[e,Z12];exact fcSm p i
lemma Z20 {α:Type*} [Fintype α] [DecidableEq α]
  (p:Perm α) {a b:α} (d3:p.SameCycle a b) (d4:a≠b) :
  let L:=oL p a;
  ∃ m:ℕ,0< m/\m< L/\(p^m) a=b /\
   (∀ k:ℕ,k< L->((p^k) a=a↔k=0)) /\
   (∀ k< m,(swap a b*p).SameCycle a ((p^k) a)) /\
   (∀ k,m<=k->k< L->(swap a b*p).SameCycle b ((p^k) a)) /\
   ¬ (swap a b*p).SameCycle a b /\
   oL (swap a b*p) a=m /\
   oL (swap a b*p) b=L-m:=by
 classical
 have b4:p a≠a:=λ b7=>d4 (d3.eq_of_left b7);have e6:(p.cycleOf a).IsCycle:=isCycle_cycleOf p b4;let L:=oL p a;have b8:L=orderOf (p.cycleOf a):=by rw[show L=(p.cycleOf a).support.card from Z9 b4];exact e6.orderOf.symm
 have o:∀ k:ℕ,(p^k) a=((p.cycleOf a)^k) a:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih =>
   rw[pow_succ',pow_succ',pM,pM,ih];have d0:p.SameCycle a (((p.cycleOf a)^k) a):=by rw[<- ih];exact scNp rfl
   exact d0.cycleOf_apply.symm
 have a2:∀ j k:ℕ,j< L->k< L->(p^j) a=(p^k) a->j=k:=by
  intro j k u hk e;rw[o j,o k] at e;wlog hjk:j<=k generalizing j k
  · exact (this k j hk u e.symm (by omega)).symm
  have d2:((p.cycleOf a)^(k-j)) a=a:=by
   have h1:((p.cycleOf a)^(k-j)) (((p.cycleOf a)^j) a)=((p.cycleOf a)^k) a:=by rw[<- pM,<- pow_add,nS hjk]
   rw[e] at h1;have h2:=cA (λ z=>((p.cycleOf a)^k)⁻¹ z) h1
   have h3:((p.cycleOf a)^(k-j)) a=a:=by
    have hc:((p.cycleOf a)^j) (((p.cycleOf a)^(k-j)) a)=((p.cycleOf a)^j) a:=by rw[<- pM,<- pow_add,aCm,nS hjk,<- e]
    exact ((p.cycleOf a)^j).injective hc
   exact h3
  by_contra hne_jk
  have e3:0< k-j:=by omega
  have d6:k-j< orderOf (p.cycleOf a):=by omega
  have d1:(p.cycleOf a)^(k-j)=1:=by
   apply Equiv.ext;intro x;by_cases hx:p.SameCycle a x
   · obtain ⟨t,ht⟩:=hx.exists_nat_pow_eq;rw[o t] at ht;rw[<- ht,Perm.one_apply,<- pM,<- pow_add,aCm,pow_add,pM,d2]
   ·
    have b7:(p.cycleOf a) x=x:=cycleOf_apply_of_not_sameCycle hx;have b6:∀ r:ℕ,((p.cycleOf a)^r) x=x:=by intro r;induction r with | zero=>rfl | succ r ihr=>rw[pow_succ',pM,ihr,b7]
    rw[b6,Perm.one_apply]
  have e5:orderOf (p.cycleOf a) ∣ (k-j):=orderOf_dvd_of_pow_eq_one d1;have e9:orderOf (p.cycleOf a)<=k-j:=Nat.le_of_dvd e3 e5;omega
 have a8:∀ k:ℕ,k< L->((p^k) a=a↔k=0):=by
  intro k hk;constructor
  · intro h;exact a2 k 0 hk (Z7 p a) h
  · intro h;subst h;rfl
 have c2:(p^L) a=a:=by rw[o L,b8,pow_orderOf_eq_one];rfl
 obtain ⟨m0,c7⟩:=d3.exists_nat_pow_eq;let m:=m0%L;have c9:0< L:=Z7 p a;have a4:m< L:=Nat.mod_lt m0 c9
 have s:(p^m) a=b:=by
  have c6:m=m0%orderOf (p.cycleOf a):=by simp[m,b8]
  rw[o m,c6,pow_mod_orderOf,<- o m0,c7]
 have v:0< m:=by
  by_contra h0
  have c7':m=0:=by omega
  rw[c7'] at s;exact d4 s
 let q:=swap a b*p
 have e2:∀ k< m,q ((p^k) a)=(p^((k+1)%m)) a:=by
  intro k hk;change swap a b (p ((p^k) a))=_
  have c3:p ((p^k) a)=(p^(k+1)) a:=by rw[pow_succ',pM]
  rw[c3];by_cases i:k+1=m
  · rw[i,s,swap_apply_right,Nat.mod_self];rfl
  ·
   have e4:k+1< m:=by omega
   have b2:(p^(k+1)) a≠a:=by intro e;have:=(a8 (k+1) (by omega)).mp e;omega
   have a9:(p^(k+1)) a≠b:=by intro e;rw[<- s] at e;have:=a2 (k+1) m (by omega) a4 e;omega
   rw[sN b2 a9,Nat.mod_eq_of_lt e4]
 have e1:∀ k,m<=k->k< L->q ((p^k) a)=(p^(if k+1=L then m else k+1)) a:=by
  intro k d5 e7;change swap a b (p ((p^k) a))=_
  have c3:p ((p^k) a)=(p^(k+1)) a:=by rw[pow_succ',pM]
  rw[c3];by_cases i:k+1=L
  · rw[if_pos i,i,c2,swap_apply_left,s]
  ·
   rw[if_neg i];have b2:(p^(k+1)) a≠a:=by intro e;have:=(a8 (k+1) (by omega)).mp e;omega
   have a9:(p^(k+1)) a≠b:=by intro e;rw[<- s] at e;have:=a2 (k+1) m (by omega) a4 e;omega
   exact sN b2 a9
 have w:∀ j:ℕ,(q^j) a=(p^(j%m)) a:=by
  intro j;induction j with
  | zero=>simp
  | succ j ih =>
   rw[pow_succ',pM,ih,e2 (j%m) (Nat.mod_lt j v)];congr 1;rw[Nat.mod_add_mod,aCm]
 have b5:∀ j r:ℕ,0< r ->
   (j+1)%r=if j%r+1=r then 0 else j%r+1:=by
  intro j r hr;have c8:=Nat.div_add_mod j r;have d6:=Nat.mod_lt j hr;split_ifs with e
  ·
   have u:j+1=r*(j / r+1):=by rw[mul_add,mul_one];clear*- c8 e;omega
   rw[u,Nat.mul_mod_right]
  ·
   have u:j+1=r*(j / r)+(j%r+1):=by clear*- c8;omega
   rw[u,Nat.mul_add_mod,Nat.mod_eq_of_lt (by clear*- d6 e;omega)]
 have a7:∀ j:ℕ,(q^j) b=(p^(m+j%(L-m))) a:=by
  intro j;induction j with
  | zero=>simp[s]
  | succ j ih =>
   have d7:0< L-m:=by omega
   have e8:j%(L-m)< L-m:=Nat.mod_lt j d7
   rw[pow_succ',pM,ih,e1 (m+j%(L-m)) (by omega) (by omega),
     b5 j (L-m) d7]
   congr 1;by_cases i:j%(L-m)+1=L-m
   ·
    have i':m+j%(L-m)+1=L:=by omega
    rw[if_pos i',if_pos i,aZ]
   ·
    have i':¬ m+j%(L-m)+1=L:=by omega
    rw[if_neg i',if_neg i,aA]
 have a6:∀ k< m,q.SameCycle a ((p^k) a):=by intro k hk;exact scNp (by rw[w k,Nat.mod_eq_of_lt hk])
 have a5:∀ k,m<=k->k< L->q.SameCycle b ((p^k) a):=by
  intro k d5 e7
  exact scNp (by
   rw[a7 (k-m),Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le d5])
 have b9:¬ q.SameCycle a b:=by intro e0;obtain ⟨j,u⟩:=e0.exists_nat_pow_eq;rw[w j,<- s] at u;have:=a2 (j%m) m (by have:=Nat.mod_lt j v;omega) a4 u;have:=Nat.mod_lt j v;omega
 have c5:Z0 q a=(Finset.range m).image (λ k=>(p^k) a):=by
  ext x;simp only[Z1,mem_image,mem_range];constructor
  · intro d9;obtain ⟨j,u⟩:=d9.exists_nat_pow_eq;rw[w j] at u;exact ⟨j%m,Nat.mod_lt j v,u⟩
  ·
   rintro ⟨k,hk,rfl⟩
   exact a6 k hk
 have c4:Z0 q b=(Finset.range (L-m)).image (λ r=>(p^(m+r)) a):=by
  ext x;simp only[Z1,mem_image,mem_range];constructor
  · intro d8;obtain ⟨j,u⟩:=d8.exists_nat_pow_eq;rw[a7 j] at u;exact ⟨j%(L-m),Nat.mod_lt j (by omega),u⟩
  ·
   rintro ⟨r,hr,rfl⟩
   exact a5 (m+r) (by omega) (by omega)
 have c1:oL q a=m:=by unfold oL;rw[c5,Finset.card_image_of_injOn,card_range];intro j u k hk e;simp only[Finset.mem_coe,mem_range] at u hk;exact a2 j k (by omega) (by omega) e
 have c0:oL q b=L-m:=by unfold oL;rw[c4,Finset.card_image_of_injOn,card_range];intro j u k hk e;simp only[Finset.mem_coe,mem_range] at u hk;have:=a2 (m+j) (m+k) (by omega) (by omega) e;omega
 exact ⟨m,v,a4,s,a8,a6,a5,b9,c1,c0⟩
lemma Z21 {d:ℕ} (C:Perm (Fin d)) {a b c:Fin d}
  {m1 j:ℕ} (w:0< m1) (d7:m1< j) (h2:j< oL C a)
  (hb:(C^m1) a=b) (hc:(C^j) a=c) :
  let tau:Perm (Fin d):=swap b c*swap a c;
  (∀ x,(tau*C).SameCycle a x↔C.SameCycle a x) /\
  (∀ x,¬ C.SameCycle a x->(tau*C) x=C x) /\
  fC (tau*C)=fC C:=by
 classical
 have a4:C.SameCycle a c:=scNp hc
 have b6:a≠c:=by
  intro b9;by_cases a8:C a=a
  · have e2:oL C a=1:=(Z8 C a).mpr a8;omega
  ·
   have c9:(C.cycleOf a).IsCycle:=isCycle_cycleOf C a8;have hL:oL C a=orderOf (C.cycleOf a):=by rw[Z9 a8];exact c9.orderOf.symm
   have v:∀ k:ℕ,(C^k) a=((C.cycleOf a)^k) a:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih =>
     rw[pow_succ',pow_succ',pM,pM,ih];have:C.SameCycle a (((C.cycleOf a)^k) a):=by rw[<- ih];exact scNp rfl
     exact this.cycleOf_apply.symm
   rw[<- b9,v] at hc
   have c0:(C.cycleOf a)^j=1:=by
    apply Equiv.ext;intro x;by_cases hx:C.SameCycle a x
    · obtain ⟨t,ht⟩:=hx.exists_nat_pow_eq;rw[v t] at ht;rw[<- ht,Perm.one_apply,<- pM,<- pow_add,aCm,pow_add,pM,hc]
    ·
     have d4:(C.cycleOf a) x=x:=cycleOf_apply_of_not_sameCycle hx;have c1:∀ r:ℕ,((C.cycleOf a)^r) x=x:=by intro r;induction r with | zero=>rfl | succ r ihr=>rw[pow_succ',pM,ihr,d4]
     rw[c1,Perm.one_apply]
   have c8:orderOf (C.cycleOf a) ∣ j:=orderOf_dvd_of_pow_eq_one c0;have e0:orderOf (C.cycleOf a)<=j:=Nat.le_of_dvd (by omega) c8;omega
 obtain ⟨m,d3,d8,b2,a9,a5,c3,q,d2,d1⟩ :=
  Z20 C a4 b6
 have a7:m=j:=by
  rcases lt_trichotomy m j with d9 | b9 | e1
  ·
   have a2:(C^(j-m)) a=a:=by
    have w:(C^m) ((C^(j-m)) a)=(C^m) a:=by rw[<- pM,<- pow_add,aCm,nS (by omega),hc,b2]
    exact (C^m).injective w
   have:=(a9 (j-m) (by omega)).mp a2;omega
  · exact b9
  ·
   have a2:(C^(m-j)) a=a:=by
    have w:(C^j) ((C^(m-j)) a)=(C^j) a:=by rw[<- pM,<- pow_add,aCm,nS (by omega),b2,hc]
    exact (C^j).injective w
   have:=(a9 (m-j) (by omega)).mp a2;omega
 subst a7;let i:=swap a c*C;have o:i.SameCycle a b:=hb▸a5 m1 d7;have e:¬ i.SameCycle b c:=λ h=>q (o.trans h);let q2:=swap b c*i;have b5:swap b c*swap a c*C=q2:=by simp[q2,i,mul_assoc]
 dsimp only;rw[b5]
 have u:∀ x,i.SameCycle a x\/i.SameCycle c x↔C.SameCycle a x:=by
  intro x;constructor
  ·
   intro hx;have s:C=swap a c*i:=by simp[i,<- mul_assoc]
   rw[s];exact (scSm i q x).mpr hx
  ·
   intro hx;have s:C=swap a c*i:=by simp[i,<- mul_assoc]
   rw[s] at hx;exact (scSm i q x).mp hx
 have b4:∀ x,q2.SameCycle a x↔C.SameCycle a x:=by
  intro x;have c2:q2.SameCycle b a:=(scSm i e a).mpr (Or.inl o.symm);constructor
  ·
   intro d6;have d5:q2.SameCycle b x:=c2.trans d6;rcases (scSm i e x).mp d5 with w | h2
   · exact (u x).mp (Or.inl (o.trans w))
   · exact (u x).mp (Or.inr h2)
  ·
   intro d0;apply c2.symm.trans;rw[scSm i e x];rcases (u x).mpr d0 with w | h2
   · exact Or.inl (o.symm.trans w)
   · exact Or.inr h2
 have c4:∀ x,¬ C.SameCycle a x->q2 x=C x:=by intro x a6;change swap b c (swap a c (C x))=C x;have c6:C x≠a:=λ h=>a6 (sameCycle_apply_left.mp (h.symm▸sR C a)).symm;have b7:C x≠c:=λ h=>a6 (a4.trans (sameCycle_apply_left.mp (h.symm▸sR C c)).symm);have c5:C x≠b:=λ h=>a6 ((scNp hb).trans (sameCycle_apply_left.mp (h.symm▸sR C b)).symm);rw[sN c6 b7,sN c5 b7]
 have c7:fC q2=fC C:=by
  have w:=fcSm i e;have s:C=swap a c*i:=by simp[i,<- mul_assoc]
  have h2:=fcSm i q;rw[<- s] at h2;have b8:oL i b=oL i a:=oLsc o.symm;rw[b8] at w;exact aC (w.trans h2.symm)
 exact ⟨b4,c4,c7⟩
lemma Z22 {n:ℕ} (C:Perm (Fin n)) {a b c d:Fin n}
  {m1 j m3:ℕ} (w:0< m1) (e0:m1< j) (e6:j< m3) (h3:m3< oL C a)
  (hb:(C^m1) a=b) (hc:(C^j) a=c) (hd:(C^m3) a=d) :
  let tau:Perm (Fin n):=swap b d*swap a c;
  (∀ x,(tau*C).SameCycle a x↔C.SameCycle a x) /\
  (∀ x,¬ C.SameCycle a x->(tau*C) x=C x) /\
  fC (tau*C)=fC C:=by
 classical
 have a6:C.SameCycle a c:=scNp hc
 have b8:a≠c:=by
  intro c1;by_cases b2:C a=a
  · have e5:oL C a=1:=(Z8 C a).mpr b2;omega
  ·
   have d2:(C.cycleOf a).IsCycle:=isCycle_cycleOf C b2;have hL:oL C a=orderOf (C.cycleOf a):=by rw[Z9 b2];exact d2.orderOf.symm
   have v:∀ k:ℕ,(C^k) a=((C.cycleOf a)^k) a:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih =>
     rw[pow_succ',pow_succ',pM,pM,ih];have:C.SameCycle a (((C.cycleOf a)^k) a):=by rw[<- ih];exact scNp rfl
     exact this.cycleOf_apply.symm
   rw[<- c1,v] at hc
   have c2:(C.cycleOf a)^j=1:=by
    apply Equiv.ext;intro x;by_cases hx:C.SameCycle a x
    · obtain ⟨t,ht⟩:=hx.exists_nat_pow_eq;rw[v t] at ht;rw[<- ht,Perm.one_apply,<- pM,<- pow_add,aCm,pow_add,pM,hc]
    ·
     have d7:(C.cycleOf a) x=x:=cycleOf_apply_of_not_sameCycle hx;have c3:∀ r:ℕ,((C.cycleOf a)^r) x=x:=by intro r;induction r with | zero=>rfl | succ r ihr=>rw[pow_succ',pM,ihr,d7]
     rw[c3,Perm.one_apply]
   have d1:orderOf (C.cycleOf a) ∣ j:=orderOf_dvd_of_pow_eq_one c2;have e3:orderOf (C.cycleOf a)<=j:=Nat.le_of_dvd (by omega) d1;omega
 obtain ⟨m,d6,e1,b5,b4,a8,a7,u,d5,d4⟩ :=
  Z20 C a6 b8
 have a9:m=j:=by
  rcases lt_trichotomy m j with e2 | c1 | e4
  ·
   have a4:(C^(j-m)) a=a:=by
    have w:(C^m) ((C^(j-m)) a)=(C^m) a:=by rw[<- pM,<- pow_add,aCm,nS (by omega),hc,b5]
    exact (C^m).injective w
   have:=(b4 (j-m) (by omega)).mp a4;omega
  · exact c1
  ·
   have a4:(C^(m-j)) a=a:=by
    have w:(C^j) ((C^(m-j)) a)=(C^j) a:=by rw[<- pM,<- pow_add,aCm,nS (by omega),b5,hc]
    exact (C^j).injective w
   have:=(b4 (m-j) (by omega)).mp a4;omega
 subst a9;let i:=swap a c*C;have o:i.SameCycle a b:=hb▸a8 m1 e0;have q:i.SameCycle c d:=hd▸a7 m3 (by omega) h3;have e:¬ i.SameCycle b d:=λ h=>u (o.trans (h.trans q.symm));let q2:=swap b d*i;have b7:swap b d*swap a c*C=q2:=by simp[q2,i,mul_assoc]
 dsimp only;rw[b7]
 have s:∀ x,i.SameCycle a x\/i.SameCycle c x↔C.SameCycle a x:=by
  intro x;have a5:C=swap a c*i:=by simp[i,<- mul_assoc]
  rw[a5,scSm i u x]
 have b6:∀ x,q2.SameCycle a x↔C.SameCycle a x:=by
  intro x;have c4:q2.SameCycle b a:=(scSm i e a).mpr (Or.inl o.symm);constructor
  ·
   intro d9;have d8:q2.SameCycle b x:=c4.trans d9;rcases (scSm i e x).mp d8 with w | h2
   · exact (s x).mp (Or.inl (o.trans w))
   · exact (s x).mp (Or.inr (q.trans h2))
  ·
   intro d3;apply c4.symm.trans;rw[scSm i e x];rcases (s x).mpr d3 with w | h2
   · exact Or.inl (o.symm.trans w)
   · exact Or.inr (q.symm.trans h2)
 have c5:∀ x,¬ C.SameCycle a x->q2 x=C x:=by intro x a2;change swap b d (swap a c (C x))=C x;have c9:C x≠a:=λ h=>a2 (sameCycle_apply_left.mp (h.symm▸sR C a)).symm;have c8:C x≠c:=λ h=>a2 (a6.trans (sameCycle_apply_left.mp (h.symm▸sR C c)).symm);have c7:C x≠b:=λ h=>a2 ((scNp hb).trans (sameCycle_apply_left.mp (h.symm▸sR C b)).symm);have c6:C x≠d:=λ h=>a2 ((scNp hd).trans (sameCycle_apply_left.mp (h.symm▸sR C d)).symm);rw[sN c9 c8,sN c7 c6]
 have d0:fC q2=fC C:=by
  have w:=fcSm i e;have a5:C=swap a c*i:=by simp[i,<- mul_assoc]
  have h2:=fcSm i u;rw[<- a5] at h2;have c0:oL i b=oL i a:=oLsc o.symm;have b9:oL i d=oL i c:=oLsc q.symm;rw[c0,b9] at w;exact aC (w.trans h2.symm)
 exact ⟨b6,c5,d0⟩
def Z23 (d:ℕ):Fin d ≃ {x:Fin (d+1) // x≠Fin.last d} where
 toFun i:=⟨i.castSucc,Fin.castSucc_ne_last i⟩
 invFun x:=x.1.castPred x.2
 left_inv _:=Fin.castPred_castSucc
 right_inv x:=Subtype.ext (Fin.castSucc_castPred x.1 x.2)
def Z24 {d:ℕ} (p:Perm (Fin d)):Perm (Fin (d+1)) :=
 p.extendDomain (Z23 d)
lemma Z25 {d:ℕ} (p:Perm (Fin d)) (i:Fin d):Z24 p i.castSucc=(p i).castSucc:=by
 unfold Z24
 simpa[Z23] using
  Equiv.Perm.extendDomain_apply_image p (Z23 d) i
lemma Z26 {d:ℕ} (p:Perm (Fin d)):Z24 p (Fin.last d)=Fin.last d:=by unfold Z24;apply Equiv.Perm.extendDomain_apply_not_subtype;simp
lemma Z27 {d:ℕ} (p q:Perm (Fin d)):Z24 (p*q)=Z24 p*Z24 q:=by
 apply Equiv.ext;intro x;refine Fin.lastCases ?_ ?_ x
 · simp[Z26]
 · intro i;simp[Z25]
lemma Z28 {d:ℕ} (p:Perm (Fin d)):Z24 p⁻¹=(Z24 p)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left;rw[<- Z27,inv_mul_cancel];apply Equiv.ext;intro x;refine Fin.lastCases ?_ ?_ x
 · simp[Z26]
 · intro i;simp[Z25]
lemma Z29 {d:ℕ} (p:Perm (Fin d)) :
  (Z24 p).cycleType=p.cycleType :=
 cycleType_extendDomain (Z23 d)
lemma Z30 {d:ℕ} (p:Perm (Fin d)):fC (Z24 p)=fC p+{1}:=by
 have i:=Z10 p;simp only[fC,fullCycleType,Z29];have e:d+1-p.cycleType.sum=(d-p.cycleType.sum)+1:=by omega
 rw[e,Multiset.replicate_add,Multiset.replicate_one,aA]
lemma Z31 {d:ℕ} (p:Perm (Fin d)) (i j:Fin d):(Z24 p).SameCycle i.castSucc j.castSucc↔p.SameCycle i j:=by
 have e:∀ k:ℕ,((Z24 p)^k) i.castSucc=((p^k) i).castSucc:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>rw[pow_succ',pow_succ',pM,pM,ih,Z25]
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[e k] at hk;exact scNp (cI d hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[e k,hk])
lemma Z32 {d:ℕ} (p:Perm (Fin d)) (i:Fin d):¬ (Z24 p).SameCycle i.castSucc (Fin.last d):=by intro h;have e:(Z24 p) (Fin.last d)=Fin.last d:=Z26 p;exact Fin.castSucc_ne_last i (h.eq_of_right e)
lemma Z33 {d:ℕ} (p:Perm (Fin d)) (i:Fin d):oL (Z24 p) i.castSucc=oL p i:=by
 unfold oL
 have e:Z0 (Z24 p) i.castSucc=(Z0 p i).map Fin.castSuccEmb:=by
  ext x;refine Fin.lastCases ?_ ?_ x
  ·
   simp only[Z1,Finset.mem_map,Fin.castSuccEmb_apply];constructor
   · intro h;exact False.elim (Z32 p i h)
   · rintro ⟨j,_,hj⟩;exact False.elim (Fin.castSucc_ne_last j hj)
  ·
   intro j;simp only[Z1,Finset.mem_map,Fin.castSuccEmb_apply,Z31];constructor
   · intro h;exact ⟨j,h,rfl⟩
   · rintro ⟨k,hk,o⟩;exact (cI d o)▸hk
 rw[e,Finset.card_map]
lemma Z34 {d:ℕ} (p:Perm (Fin d)) :
  oL (Z24 p) (Fin.last d)=1 :=
 (Z8 _ _).mpr (Z26 p)
lemma Z35 {d p q:ℕ} {w:Perm (Fin d)} (hw:fC w={p,q}) (hp:0< p) (hq:0< q):(∃ u v:Fin d,¬ w.SameCycle u v)/\(∀ u v:Fin d,¬ w.SameCycle u v->({oL w u,oL w v}:MN)={p,q}):=by
 classical
 have hd:d=p+q:=by have:=Z11 w;rw[hw] at this;simpa using this.symm
 have a8:0< d:=by omega
 have a4:∀ u:Fin d,oL w u∈fC w:=by
  intro u;by_cases j:w u=u
  ·
   have a6:oL w u=1:=(Z8 w u).mpr j;rw[a6];unfold fC fullCycleType;apply mMa.mpr;right;rw[Multiset.mem_replicate];refine ⟨?_,rfl⟩
   have b4:w.support.card< d:=by
    have b2:u ∉ w.support:=by simp[mem_support,j]
    have b6:w.support ⊂ Finset.univ:=Finset.ssubset_univ_iff.mpr (λ h=>b2 (h▸fMu u));simpa using Finset.card_lt_card b6
   rw[sum_cycleType];omega
  ·
   have a9:(w.cycleOf u).IsCycle:=isCycle_cycleOf w j;have a6:oL w u=(w.cycleOf u).support.card:=Z9 j;rw[a6];unfold fC fullCycleType;apply mMa.mpr;left;rw[mem_cycleType_iff]
   have e:Disjoint (w.cycleOf u) (w*(w.cycleOf u)⁻¹) :=
    (disjoint_mul_inv_of_mem_cycleFactorsFinset (mem_cycleFactorsFinset_iff.mpr ⟨a9,λ x hx=>((mem_support_cycleOf_iff.mp hx).1).cycleOf_apply⟩)).symm
   refine ⟨w.cycleOf u,w*(w.cycleOf u)⁻¹,?_,e,a9,rfl⟩
   rw[e.commute,mul_assoc,inv_mul_cancel,mul_one]
 have b5:∀ u v:Fin d,¬ w.SameCycle u v ->
   oL w u+oL w v<=d:=by
  intro u v a7;have e:=Z4 a7;have o:(Z0 w u ∪ Z0 w v).card<=d:=by simpa using Finset.card_le_univ (Z0 w u ∪ Z0 w v)
  rw[card_union_of_disjoint e] at o;exact o
 have t:∀ u v:Fin d,¬ w.SameCycle u v ->
   ({oL w u,oL w v}:MN)={p,q}:=by
  intro u v a7;have r:=fcSm w a7;rw[hw] at r;have s:(fC (swap u v*w)).card=1:=by have hc:=cA Multiset.card r;simp at hc;omega
  rw[card_eq_one] at s;rcases s with ⟨L,hL⟩
  have b9:L=d:=by have hs:=Z11 (swap u v*w);rw[hL] at hs;simpa using hs
  rw[hL,b9] at r
  have a5:oL w u+oL w v=d:=by
   have h1:d∈({p,q}+{oL w u+oL w v}:MN):=by rw[<- r];simp
   simp only[mMa,iC,mem_cons,mem_singleton] at h1;rcases h1 with (h1 | h1) | h1
   · omega
   · omega
   · exact h1.symm
  rw[a5] at r;have r':{oL w u,oL w v}+({d}:MN)={p,q}+{d}:=by simpa[aCm] using r
  exact aC r'
 refine ⟨?_,t⟩
 let e0:Fin d:=⟨0,a8⟩;have i:oL w e0∈({p,q}:MN):=hw▸a4 e0;have b8:oL w e0< d:=by simp only[iC,mem_cons,mem_singleton] at i;rcases i with h | h <;> omega
 have a2:Z0 w e0≠Finset.univ:=by
  intro b7;have o:oL w e0=d:=by unfold oL;rw[b7];simp
  omega
 obtain ⟨v,_,hv⟩:∃ v∈(Finset.univ:Finset (Fin d)),v ∉ Z0 w e0:=by
  by_contra hall
  push Not at hall;apply a2;ext x;simp[hall x (fMu x)]
 exact ⟨e0,v,λ h=>hv (Z1.mpr h)⟩
lemma Z36 {d:ℕ} {x y z:Perm (Fin d)} (s eQ:Fin d) (r:∀ u:Fin d,(y*z).SameCycle s u\/(y*z).SameCycle eQ u) (o:∃ g∈Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g s=eQ):Transitive x y z:=by
 let G:=Subgroup.closure ({x,y,z}:Set (Perm (Fin d)))
 have t:y*z∈G :=
  G.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
 have e:∀ u:Fin d,∃ g∈G,g s=u:=by
  intro u;rcases r u with hP | hQ
  · obtain ⟨k,hk⟩:=hP.exists_nat_pow_eq;exact ⟨(y*z)^k,G.pow_mem t k,hk⟩
  · obtain ⟨g0,a6,q⟩:=o;obtain ⟨k,hk⟩:=hQ.exists_nat_pow_eq;refine ⟨(y*z)^k*g0,G.mul_mem (G.pow_mem t k) a6,?_⟩;change ((y*z)^k) (g0 s)=u;rw[q,hk]
 intro i j;obtain ⟨gi,a5,a2⟩:=e i;obtain ⟨gj,a4,w⟩:=e j;refine ⟨gj*gi⁻¹,G.mul_mem a4 (G.inv_mem a5),?_⟩;change gj (gi⁻¹ i)=j;have v:gi⁻¹ i=s:=by rw[<- a2,Z16]
 rw[v,w]
lemma Z37 {d p q:ℕ} {b c:MN} (hp:0< p) (hq:0< q) (j0:Rlz d {p,q} b c):Rlz (d+2) {p+1,q+1} (b+{2}) (c+{2}):=by
 classical
 obtain ⟨x,y,z,hx,hy,hz,j5,g7⟩:=j0;let w:=y*z
 have f0:w=x⁻¹:=by
  calc y*z=x⁻¹*(x*y*z):=by group
   _= x⁻¹*1:=by rw[j5]
   _= x⁻¹:=by simp
 have c7:fC w={p,q}:=by rw[f0,Z13,hx]
 obtain ⟨⟨u0,v0,j7⟩,e5⟩:=Z35 c7 hp hq
 have e0:∃ e:Fin d,¬ w.SameCycle e (y e):=by
  by_contra e9
  push Not at e9;have f1:∀ u:Fin d,w.SameCycle u (z u):=by intro u;have h1:w.SameCycle (z u) (w u):=e9 (z u);exact sameCycle_apply_left.mp h1.symm
  have f5:∀ u:Fin d,w.SameCycle u (x u):=by
   intro u;have h1:x=w⁻¹:=by rw[f0,inv_inv]
   rw[h1];exact ⟨-1,by simp⟩
  have k9:∀ g∈Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
    ∀ u:Fin d,w.SameCycle u (g u):=by
   intro g hg;induction hg using Subgroup.closure_induction with
   | mem s hs =>
    simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl | rfl
    · exact f5
    · exact e9
    · exact f1
   | one=>intro u;exact sR w u
   | mul g1 g2 _ _ ih1 ih2 =>
    intro u;exact (ih2 u).trans (ih1 (g2 u))
   | inv g _ ih =>
    intro u;have h1:w.SameCycle (g⁻¹ u) (g (g⁻¹ u)):=ih (g⁻¹ u);rw[Z15] at h1;exact h1.symm
  obtain ⟨g,hg,k8⟩:=g7 u0 v0;exact j7 (k8▸k9 g hg u0)
 obtain ⟨e,c4⟩:=e0;let o:Fin (d+2):=(Fin.last d).castSucc;let i1:Fin (d+2):=Fin.last (d+1);let i:Fin (d+2):=e.castSucc.castSucc;have a7:o≠i1:=Fin.castSucc_ne_last _
 have r:i≠o:=by intro h;exact Fin.castSucc_ne_last e (cI (d+1) h)
 have e1:i≠i1:=Fin.castSucc_ne_last _
 let y2:Perm (Fin (d+2)):=Z24 (Z24 y);let z2:Perm (Fin (d+2)):=Z24 (Z24 z);let t:Perm (Fin (d+2)):=Z24 (Z24 w);have k6:t=y2*z2:=by simp[t,y2,z2,w,Z27]
 let y':Perm (Fin (d+2)):=y2*swap o i1;let z':Perm (Fin (d+2)):=(swap i i1*z2*swap i i1)*swap i o;let x':Perm (Fin (d+2)):=(y'*z')⁻¹
 have g3:fC y'=b+{2}:=by
  have h4:¬ y2.SameCycle o i1:=Z32 (Z24 y) (Fin.last d);have hm:=Z19 y2 h4;have j2:oL y2 o=1:=by rw[Z33,Z34]
  have j1:oL y2 i1=1:=Z34 (Z24 y);have g0:fC y2=b+{1}+{1}:=by simp[y2,Z30,hy]
  rw[j2,j1,g0] at hm;have b5:({1,1}:MN)={1}+{1}:=rfl;rw[b5] at hm;have hm':fC y'+({1}+{1})=(b+{2})+({1}+{1}):=by simpa[y',aA,aCm,add_left_comm] using hm
  exact aC hm'
 have f9:fC z'=c+{2}:=by
  let a8:=swap i i1*z2*(swap i i1)⁻¹;have f3:z'=a8*swap i o:=by simp[z',a8]
  have f4:fC a8=c+{1}+{1}:=by rw[show a8=swap i i1*z2*(swap i i1)⁻¹ from rfl,Z12];simp[z2,Z30,hz]
  have c6:a8 i=i:=by simp only[a8,pM,swap_inv,swap_apply_left,z2,i1,Z26,swap_apply_right]
  have f2:a8 o=o:=by simp only[a8,pM,swap_inv,sN r.symm a7,z2,o,Z25,Z26]
  have h4:¬ a8.SameCycle i o:=by intro h;exact r (h.eq_of_left c6)
  have hm:=Z19 a8 h4;have b2:oL a8 i=1:=(Z8 a8 i).mpr c6;have b7:oL a8 o=1:=(Z8 a8 o).mpr f2;rw[b2,b7,f4] at hm;have b5:({1,1}:MN)={1}+{1}:=rfl;rw[b5] at hm;have hm':fC z'+({1}+{1})=(c+{2})+({1}+{1}):=by rw[f3];simpa[aA,aCm,add_left_comm] using hm
  exact aC hm'
 have d4:z e≠e:=by
  intro k4;apply c4;have k5:w e=y e:=by change y (z e)=y e;rw[k4]
  rw[<- k5];exact ⟨1,by simp⟩
 let i':Fin (d+2):=(z⁻¹ e).castSucc.castSucc
 have a5:i'≠i:=by
  intro h;have h1:z⁻¹ e=e:=cI d (cI (d+1) h);have h2:e=z e:=by simpa[h1] using (Z15 z e).symm
  exact d4 h2.symm
 have b6:i'≠o:=by intro h;exact Fin.castSucc_ne_last (z⁻¹ e) (cI (d+1) h)
 have b4:i'≠i1:=Fin.castSucc_ne_last _
 have c2:y'*z'=(t*swap i i1)*swap i' o:=by
  apply Equiv.ext;intro u;simp only[y',z',pM];by_cases a9:u=i
  ·
   subst a9
   rw[swap_apply_left,sN r.symm a7,
     show z2 o=o from by simp[z2,o,Z25,Z26],
     sN r.symm a7,swap_apply_left,
     show y2 i1=i1 from by simp[y2,i1,Z26],
     sN a5.symm r,swap_apply_left,
     show t i1=i1 from by simp[t,i1,Z26]]
  ·
   by_cases c1:u=o
   ·
    subst c1
    rw[swap_apply_right,swap_apply_left,
      show z2 i1=i1 from by simp[z2,i1,Z26],
      swap_apply_right,sN r e1,
      swap_apply_right,sN a5 b4]
    simp only[y2,t,i,i',w,Z25,pM,Z15]
   ·
    by_cases a9':u=i'
    ·
     subst a9'
     rw[sN a5 b6,sN a5 b4,
       show z2 i'=i from by simp[z2,i',i,Z25],
       swap_apply_left,swap_apply_right,swap_apply_left,
       sN r.symm a7]
     simp only[y2,t,o,Z25,Z26]
    ·
     by_cases c0:u=i1
     ·
      subst c0;have d3:(z e).castSucc.castSucc≠i:=by intro h;exact d4 (cI d (cI (d+1) h))
      have d2:(z e).castSucc.castSucc≠o:=by intro h;exact Fin.castSucc_ne_last (z e) (cI (d+1) h)
      have b9:(z e).castSucc.castSucc≠i1:=Fin.castSucc_ne_last _
      rw[sN e1.symm a7.symm,swap_apply_right,
        show z2 i=(z e).castSucc.castSucc from by simp[z2,i,Z25],
        sN d3 b9,
        sN d2 b9,
        sN b4.symm a7.symm,swap_apply_right]
      simp only[y2,t,i,w,Z25,pM]
     ·
      obtain ⟨v,rfl⟩:∃ v:Fin d,u=v.castSucc.castSucc:=by
       have k2:u.val< d+1:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
        (λ h=>c0 (Fin.ext h))
       have k3:u.val< d:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k2)
        (λ h=>c1 (Fin.ext h))
       exact ⟨⟨u.val,k3⟩,Fin.ext rfl⟩
      have e2:z v≠e:=by
       intro h;apply a9';have h1:v=z⁻¹ e:=by rw[<- h,Z16]
       simp[i',h1]
      have d1:(z v).castSucc.castSucc≠i:=by intro h;exact e2 (cI d (cI (d+1) h))
      have d0:(z v).castSucc.castSucc≠o:=by intro h;exact Fin.castSucc_ne_last (z v) (cI (d+1) h)
      have b8:(z v).castSucc.castSucc≠i1:=Fin.castSucc_ne_last _
      rw[sN a9 c1,sN a9 c0,
        show z2 v.castSucc.castSucc=(z v).castSucc.castSucc from by simp[z2,Z25],
        sN d1 b8,
        sN d0 b8,
        sN a9' c1,
        sN a9 c0]
      simp only[y2,t,w,Z25,pM]
 have a4':¬ w.SameCycle e (z⁻¹ e):=by
  intro h;have h1:w.SameCycle (z⁻¹ e) (w (z⁻¹ e)):=⟨1,by simp⟩
  have h2:w (z⁻¹ e)=y e:=by change y (z (z⁻¹ e))=y e;rw[Z15]
  rw[h2] at h1;exact c4 (h.trans h1)
 have a6':({oL w e,oL w (z⁻¹ e)}:MN)={p,q} :=
  e5 e (z⁻¹ e) a4'
 let j:=t*swap i i1;have k0:¬ t.SameCycle i i1:=Z32 (Z24 w) e.castSucc;have c9:=Z19 t k0;have b2:oL t i=oL w e:=by simp[t,i,Z33]
 have f6:oL t i1=1:=Z34 (Z24 w);have g4:fC t={p,q}+{1}+{1}:=by simp[t,Z30,c7]
 have j9:¬ j.SameCycle i' o:=by
  have f7:j o=o:=by change t (swap i i1 o)=o;rw[sN r.symm a7];simp[t,o,Z25,Z26]
  intro h;exact b6 (h.eq_of_right f7)
 have c5:=Z19 j j9;have b7:oL j o=1:=by rw[Z8];change t (swap i i1 o)=o;rw[sN r.symm a7];simp[t,o,Z25,Z26]
 have b2':oL j i'=oL w (z⁻¹ e):=by
  have d9':¬ t.SameCycle i i':=by intro h;exact a4' ((Z31 w e (z⁻¹ e)).mp ((Z31 (Z24 w) e.castSucc (z⁻¹ e).castSucc).mp h))
  have h8:∀ u,t.SameCycle i' u->j u=t u:=by
   intro u hu;change t (swap i i1 u)=t u;have e7:u≠i:=λ h=>d9' (h▸hu).symm;have e6:u≠i1:=λ h=>by subst h;exact Z32 (Z24 w) (z⁻¹ e).castSucc hu
   rw[sN e7 e6]
  have c8:∀ k:ℕ,(j^k) i'=(t^k) i':=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih =>
    rw[pow_succ',pow_succ',pM,pM,ih];exact h8 _ (scNp rfl)
  have j8:Z0 j i'=Z0 t i':=by
   ext u;simp only[Z1];constructor
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[c8 k] at hk;exact scNp hk
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[c8 k,hk])
  unfold oL;rw[j8];exact Z33 (Z24 w) (z⁻¹ e).castSucc |>.trans (Z33 w (z⁻¹ e))
 have d5:fC x'={p+1,q+1}:=by
  rw[show x'=(y'*z')⁻¹ from rfl,Z13,c2];rw[b2,f6,g4] at c9;rw[b2',b7] at c5
  have h7:(oL w e=p/\oL w (z⁻¹ e)=q) \/
          (oL w e=q/\oL w (z⁻¹ e)=p):=by
   have j3:oL w e∈({p,q}:MN):=a6'▸(by simp);simp only[iC,mem_cons,mem_singleton] at j3;rcases j3 with h1 | h1
   ·
    left;refine ⟨h1,?_⟩;rw[h1] at a6'
    have h2:({oL w (z⁻¹ e)}:MN)={q} :=
     add_left_cancel (a:={p}) a6'
    simpa using h2
   ·
    right;refine ⟨h1,?_⟩;rw[h1] at a6'
    have h2:({oL w (z⁻¹ e)}:MN)={p}:=by
     have h3:({q}+{oL w (z⁻¹ e)}:MN)={q}+{p}:=by simpa[pair_comm p q] using a6'
     exact add_left_cancel h3
    simpa using h2
  have d7:∀ a1 a2:ℕ,oL w e=a1->oL w (z⁻¹ e)=a2->({p,q}:MN)={a1,a2} ->
    fC (j*swap i' o)={a1+1,a2+1}:=by
   intro a1 a2 m1 m0 k7;rw[m1,k7] at c9;rw[m0] at c5
   have e3:fC j={a1+1,a2}+{1}:=by
    have h1:fC j+({a1}+{1})=({a1+1,a2}+{1})+({a1}+{1}):=by
     have h0:({a1,a2}:MN)={a1}+{a2}:=rfl;have g9:({a1,1}:MN)={a1}+{1}:=rfl;have g8:({a1+1,a2}:MN)={a1+1}+{a2}:=rfl;rw[h0,g9] at c9;rw[g8]
     calc fC j+({a1}+{1})
      = {a1}+{a2}+{1}+{1}+{a1+1}:=c9
      _= {a1+1}+{a2}+{1}+({a1}+{1}):=by abel
    exact aC h1
   rw[e3] at c5
   have h2:fC (j*swap i' o)+({a2}+{1})={a1+1,a2+1}+({a2}+{1}):=by
    have h0:({a2,1}:MN)={a2}+{1}:=rfl;have g9:({a1+1,a2}:MN)={a1+1}+{a2}:=rfl;have g8:({a1+1,a2+1}:MN)={a1+1}+{a2+1}:=rfl;rw[h0,g9] at c5;rw[g8]
    calc fC (j*swap i' o)+({a2}+{1})
     = {a1+1}+{a2}+{1}+{a2+1}:=c5
     _= {a1+1}+{a2+1}+({a2}+{1}):=by abel
   exact aC h2
  rcases h7 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact d7 p q h1 h2 rfl
  · rw[d7 q p h1 h2 (pair_comm p q),pair_comm]
 have g7':Transitive x' y' z':=by
  have h6:∀ u:Fin (d+2),(y'*z').SameCycle i u\/(y'*z').SameCycle i' u:=by
   have c3:¬ (y'*z').SameCycle i i':=by
    rw[c2]
    have k1:¬ j.SameCycle i i':=by
     intro h
     have c8:∀ k:ℕ,(j^k) i'=(t^k) i':=by
      intro k;induction k with
      | zero=>rfl
      | succ k ih =>
       rw[pow_succ',pow_succ',pM,pM,ih];change t (swap i i1 ((t^k) i'))=t ((t^k) i')
       have e7:(t^k) i'≠i:=by
        intro h5;have d8:t.SameCycle i' i:=scNp h5
        exact a4' ((Z31 (Z24 w) e.castSucc (z⁻¹ e).castSucc).mp d8.symm
          |> (Z31 w e (z⁻¹ e)).mp)
       have e6:(t^k) i'≠i1:=by intro h5;exact (Z32 (Z24 w) (z⁻¹ e).castSucc) (scNp h5)
       rw[sN e7 e6]
     obtain ⟨k,hk⟩:=h.symm.exists_nat_pow_eq;rw[c8 k] at hk;have d8:t.SameCycle i' i:=scNp hk;exact a4' ((Z31 w e (z⁻¹ e)).mp ((Z31 (Z24 w) e.castSucc (z⁻¹ e).castSucc).mp d8.symm))
    intro d8
    have e8:∀ u,(j.SameCycle i' u\/u=o) ->
      (j.SameCycle i' ((j*swap i' o) u)\/(j*swap i' o) u=o):=by
     intro u hu;change j.SameCycle i' (j (swap i' o u))\/j (swap i' o u)=o;by_cases h1:u=i'
     · rw[h1,swap_apply_left];right;change t (swap i i1 o)=o;rw[sN r.symm a7];simp[t,o,Z25,Z26]
     ·
      by_cases h2:u=o
      · rw[h2,swap_apply_right];left;exact ⟨1,by simp⟩
      ·
       rw[sN h1 h2];rcases hu with hu' | hu'
       · left;exact sameCycle_apply_right.mpr hu'
       · exact False.elim (h2 hu')
    have e4:∀ k:ℕ,j.SameCycle i' (((j*swap i' o)^k) i') \/
      ((j*swap i' o)^k) i'=o:=by
     intro k;induction k with
     | zero=>left;exact sR j i'
     | succ k ih=>rw[pow_succ',pM];exact e8 _ ih
    obtain ⟨k,hk⟩:=d8.symm.exists_nat_pow_eq;rcases e4 k with h1 | h2
    · rw[hk] at h1;exact k1 h1.symm
    · rw[hk] at h2;exact r h2
   have g6:fC (y'*z')={p+1,q+1}:=by have:=d5;rw[show x'=(y'*z')⁻¹ from rfl,Z13] at this;exact this
   have b5':=(Z35 g6 (by omega) (by omega)).2 i i' c3
   have d6:(Z0 (y'*z') i ∪ Z0 (y'*z') i').card=d+2:=by
    rw[card_union_of_disjoint (Z4 c3)];have hs:=cA Multiset.sum b5';have m2:p+q=d:=by have:=Z11 w;rw[c7] at this;simpa using this
    change oL (y'*z') i+oL (y'*z') i'=d+2;simp only[iC,sum_cons,mSs] at hs;omega
   have h9:Z0 (y'*z') i ∪ Z0 (y'*z') i'=Finset.univ :=
    eq_univ_of_card _ (by simpa using d6)
   intro u;have hu:u∈Z0 (y'*z') i ∪ Z0 (y'*z') i':=h9▸fMu u;simpa[Z1] using hu
  apply Z36 i i' h6;let G:=Subgroup.closure ({x',y',z'}:Set (Perm (Fin (d+2))));have j6:x'∈G:=Subgroup.subset_closure (by simp);have j4:z'∈G:=Subgroup.subset_closure (by simp);refine ⟨x'*z',G.mul_mem j6 j4,?_⟩;simp only[x',pM];rw[inv_eq_iff_eq];have f8:z' i=o:=by simp only[z',pM,swap_apply_left,sN r.symm a7,z2,o,Z25,Z26]
  have g5':(y'*z') i'=o:=by rw[c2];simp only[pM,swap_apply_left,sN r.symm a7,t,o,Z25,Z26]
  rw[f8,g5']
 exact ⟨x',y',z',d5,g3,f9,by simp[x'],g7'⟩
lemma Z38 {α:Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a:α):oL p⁻¹ a=oL p a:=by unfold oL Z0;congr 1;ext x;simp[sameCycle_inv]
lemma mEas {m:MN} {a:ℕ} (e:a∈m):m.erase a+{a}=m:=by rw[aCm,singleton_add];exact Multiset.cons_erase e
lemma Z39 {d:ℕ} (y z:Perm (Fin d)) (e:Fin d) :
  let y':Perm (Fin (d+1)):=Z24 y;
  let z':Perm (Fin (d+1)):=Z24 z*swap e.castSucc (Fin.last d);
  fC y'=fC y+{1} /\
  fC z'+{oL z e}=fC z+{oL z e+1} /\
  y'*z'=Z24 (y*z)*swap e.castSucc (Fin.last d) /\
  fC (y'*z')+{oL (y*z) e} =
   fC (y*z)+{oL (y*z) e+1} /\
  oL y' (Fin.last d)=1 /\
  (∀ i:Fin d,oL y' i.castSucc=oL y i) /\
  (∀ i j:Fin d,y'.SameCycle i.castSucc j.castSucc↔y.SameCycle i j) /\
  (∀ i:Fin d,¬ y'.SameCycle i.castSucc (Fin.last d)) /\
  (∀ i j:Fin d,z'.SameCycle i.castSucc j.castSucc↔z.SameCycle i j) /\
  z'.SameCycle e.castSucc (Fin.last d) /\
  oL z' e.castSucc=oL z e+1 /\
  (∀ i:Fin d,¬ z.SameCycle e i->oL z' i.castSucc=oL z i) /\
  (∀ i j:Fin d,(y'*z').SameCycle i.castSucc j.castSucc↔(y*z).SameCycle i j) /\
  (y'*z').SameCycle e.castSucc (Fin.last d) /\
  oL (y'*z') e.castSucc=oL (y*z) e+1 /\
  (∀ i:Fin d,¬ (y*z).SameCycle e i->oL (y'*z') i.castSucc=oL (y*z) i) /\
  (∀ i:Fin d,i≠e->(y'*z') i.castSucc=((y*z) i).castSucc):=by
 classical
 have b2:∀(p:Perm (Fin d)),
   let p':Perm (Fin (d+1)):=Z24 p*swap e.castSucc (Fin.last d);fC p'+{oL p e}=fC p+{oL p e+1} /\
   (∀ i j:Fin d,p'.SameCycle i.castSucc j.castSucc↔p.SameCycle i j) /\
   p'.SameCycle e.castSucc (Fin.last d) /\
   oL p' e.castSucc=oL p e+1 /\
   (∀ i:Fin d,¬ p.SameCycle e i->oL p' i.castSucc=oL p i) /\
   (∀ i:Fin d,i≠e->p' i.castSucc=(p i).castSucc):=by
  intro p;let p':Perm (Fin (d+1)):=Z24 p*swap e.castSucc (Fin.last d);have c4:¬ (Z24 p).SameCycle e.castSucc (Fin.last d):=Z32 p e
  have c8:fC p'+{oL p e}=fC p+{oL p e+1}:=by
   have hm:=Z19 (Z24 p) c4;rw[Z33,Z34,Z30] at hm;have hp:({oL p e,1}:MN)={oL p e}+{1}:=rfl;rw[hp] at hm
   have hm':(fC p'+{oL p e})+{1} =
     (fC p+{oL p e+1})+{1}:=by
    calc (fC p'+{oL p e})+{1}
     = fC p'+({oL p e}+{1}):=by abel
     _= fC p+{1}+{oL p e+1}:=hm
     _= (fC p+{oL p e+1})+{1}:=by abel
   exact aC hm'
  have a4:p'=Z24 p*(swap e.castSucc (Fin.last d)*Z24 p)*(Z24 p)⁻¹:=by simp[p',mul_assoc]
  have c1:p' e.castSucc=Fin.last d:=by simp[p',pM,swap_apply_left,Z26]
  have a8:p' (Fin.last d)=(p e).castSucc:=by simp[p',pM,swap_apply_right,Z25]
  have b6:∀ i:Fin d,i≠e->p' i.castSucc=(p i).castSucc:=by intro i v;simp[p',pM,sN (λ h=>v (cI d h)) (Fin.castSucc_ne_last i),Z25]
  have t:p'.SameCycle e.castSucc (Fin.last d):=⟨1,by simpa using c1⟩
  have a2:∀ x:Fin (d+1),
    p'.SameCycle e.castSucc x↔(Z24 p).SameCycle e.castSucc x\/x=Fin.last d:=by
   intro x
   have a5:=sameCycle_conj (f:=swap e.castSucc (Fin.last d)*Z24 p) (g:=Z24 p)
    (x:=(p e).castSucc) (y:=x)
   rw[<- a4] at a5;have c9:(Z24 p)⁻¹ (p e).castSucc=e.castSucc:=by rw[inv_eq_iff_eq,Z25]
   rw[c9] at a5
   have a6:p'.SameCycle e.castSucc (p e).castSucc :=
    t.trans ⟨1,by simpa using a8⟩
   have h1:p'.SameCycle e.castSucc x↔p'.SameCycle (p e).castSucc x :=
    ⟨λ h=>a6.symm.trans h,λ h=>a6.trans h⟩
   rw[h1,a5,scSm (Z24 p) c4]
   have w:(Z24 p)⁻¹ x=Fin.last d↔x=Fin.last d:=by
    constructor
    · intro h;rw[<- Z15 (Z24 p) x,h,Z26]
    · intro h;subst h;rw[inv_eq_iff_eq,Z26]
   constructor
   ·
    rintro (h | h)
    ·
     left
     have h2:(Z24 p).SameCycle e.castSucc ((Z24 p) ((Z24 p)⁻¹ x)) :=
      sameCycle_apply_right.mpr h
     rwa[Z15] at h2
    · right;exact w.mp (h.eq_of_left (Z26 p)).symm
   ·
    rintro (h | rfl)
    · left;exact sameCycle_symm_apply_right.mpr h
    · right;rw[w.mpr rfl]
  have r:∀ i:Fin d,¬ p.SameCycle e i ->
    ∀ x:Fin (d+1),p'.SameCycle i.castSucc x↔(Z24 p).SameCycle i.castSucc x:=by
   intro i v x
   have c0:∀ u:Fin (d+1),(Z24 p).SameCycle i.castSucc u->p' u=Z24 p u:=by
    intro u hu
    have c7:u≠e.castSucc:=λ h =>
     v ((Z31 p e i).mp (h▸hu).symm)
    have c6:u≠Fin.last d:=λ h =>
     Z32 p i (h▸hu)
    simp[p',pM,sN c7 c6]
   have b4:∀ k:ℕ,(p'^k) i.castSucc=((Z24 p)^k) i.castSucc:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih =>
     rw[pow_succ',pow_succ',pM,pM,ih];exact c0 _ (scNp rfl)
   constructor
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[b4 k] at hk;exact scNp hk
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[b4 k,hk])
  have a7:∀ i j:Fin d,p'.SameCycle i.castSucc j.castSucc↔p.SameCycle i j:=by
   intro i j;by_cases v:p.SameCycle e i
   ·
    have c3:p'.SameCycle e.castSucc i.castSucc :=
     (a2 i.castSucc).mpr (Or.inl ((Z31 p e i).mpr v))
    constructor
    ·
     intro b9;have b5:p'.SameCycle e.castSucc j.castSucc:=c3.trans b9;rcases (a2 j.castSucc).mp b5 with hj | c2
     · exact v.symm.trans ((Z31 p e j).mp hj)
     · exact False.elim (Fin.castSucc_ne_last j c2)
    ·
     intro b9
     have b5:p'.SameCycle e.castSucc j.castSucc :=
      (a2 j.castSucc).mpr (Or.inl ((Z31 p e j).mpr (v.trans b9)))
     exact c3.symm.trans b5
   · rw[r i v j.castSucc,Z31]
  have b7:Z0 p' e.castSucc=insert (Fin.last d) (Z0 (Z24 p) e.castSucc):=by ext x;simp only[Z1,mem_insert,a2,or_comm]
  have b8:oL p' e.castSucc=oL p e+1:=by unfold oL;rw[b7,Finset.card_insert_of_notMem (by simp[Z1,Z32])];change oL (Z24 p) e.castSucc+1=oL p e+1;rw[Z33]
  have a9:∀ i:Fin d,¬ p.SameCycle e i->oL p' i.castSucc=oL p i:=by
   intro i v;unfold oL;have c5:Z0 p' i.castSucc=Z0 (Z24 p) i.castSucc:=by ext x;simp only[Z1,r i v x]
   rw[c5];exact Z33 p i
  exact ⟨c8,a7,t,b8,a9,b6⟩
 have q:=b2 z;have o:=b2 (y*z)
 have s:Z24 y*(Z24 z*swap e.castSucc (Fin.last d)) =
   Z24 (y*z)*swap e.castSucc (Fin.last d):=by
  rw[<- mul_assoc,<- Z27]
 refine ⟨Z30 y,q.1,s,?_,Z34 y,λ i=>Z33 y i,λ i j=>Z31 y i j,λ i=>Z32 y i,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,?_,?_,?_,?_,?_⟩
 · rw[s];exact o.1
 · intro i j;rw[s];exact o.2.1 i j
 · rw[s];exact o.2.2.1
 · rw[s];exact o.2.2.2.1
 · intro i v;rw[s];exact o.2.2.2.2.1 i v
 · intro i v;rw[s];exact o.2.2.2.2.2 i v
lemma Z40 {d:ℕ} (y z:Perm (Fin d)) (e:Fin d) :
  let y':Perm (Fin (d+1)):=swap e.castSucc (Fin.last d)*Z24 y;
  let z':Perm (Fin (d+1)):=Z24 z;
  fC z'=fC z+{1} /\
  fC y'+{oL y e}=fC y+{oL y e+1} /\
  y'*z'=swap e.castSucc (Fin.last d)*Z24 (y*z) /\
  fC (y'*z')+{oL (y*z) e} =
   fC (y*z)+{oL (y*z) e+1} /\
  oL z' (Fin.last d)=1 /\
  (∀ i:Fin d,oL z' i.castSucc=oL z i) /\
  (∀ i j:Fin d,z'.SameCycle i.castSucc j.castSucc↔z.SameCycle i j) /\
  (∀ i:Fin d,¬ z'.SameCycle i.castSucc (Fin.last d)) /\
  (∀ i j:Fin d,y'.SameCycle i.castSucc j.castSucc↔y.SameCycle i j) /\
  y'.SameCycle e.castSucc (Fin.last d) /\
  oL y' e.castSucc=oL y e+1 /\
  (∀ i:Fin d,¬ y.SameCycle e i->oL y' i.castSucc=oL y i) /\
  (∀ i j:Fin d,(y'*z').SameCycle i.castSucc j.castSucc↔(y*z).SameCycle i j) /\
  (y'*z').SameCycle e.castSucc (Fin.last d) /\
  oL (y'*z') e.castSucc=oL (y*z) e+1 /\
  (∀ i:Fin d,¬ (y*z).SameCycle e i->oL (y'*z') i.castSucc=oL (y*z) i) /\
  (∀ i:Fin d,(y*z) i≠e->(y'*z') i.castSucc=((y*z) i).castSucc):=by
 classical
 have o:=Z39 z⁻¹ y⁻¹ e
 have r:(Z24 y⁻¹*swap e.castSucc (Fin.last d))⁻¹ =
   swap e.castSucc (Fin.last d)*Z24 y:=by
  rw[mul_inv_rev,swap_inv,<- Z28,inv_inv]
 have v:(Z24 z⁻¹)⁻¹=Z24 z:=by rw[<- Z28,inv_inv]
 have s:(Z24 (z⁻¹*y⁻¹)*swap e.castSucc (Fin.last d))⁻¹ =
   swap e.castSucc (Fin.last d)*Z24 (y*z):=by
  rw[mul_inv_rev,swap_inv,<- Z28,mul_inv_rev,inv_inv,inv_inv]
 have q:∀(p:Perm (Fin d)) (u:Fin d),oL p⁻¹ u=oL p u:=by intro p u;unfold oL Z0;congr 1;ext x;simp[sameCycle_inv]
 have q':∀(p:Perm (Fin (d+1))) (u:Fin (d+1)),oL p⁻¹ u=oL p u:=by intro p u;unfold oL Z0;congr 1;ext x;simp[sameCycle_inv]
 have t:swap e.castSucc (Fin.last d)*Z24 y*Z24 z =
   swap e.castSucc (Fin.last d)*Z24 (y*z):=by
  rw[mul_assoc,<- Z27]
 refine ⟨Z30 z,?_,t,?_,Z34 z,λ i=>Z33 z i,λ i j=>Z31 z i j,λ i=>Z32 z i,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=o.2.1;rw[<- Z13 (Z24 y⁻¹*swap e.castSucc (Fin.last d)),r,Z13,q] at h;exact h
 ·
  have h:=o.2.2.2.1
  rw[o.2.2.1,<- Z13 (Z24 (z⁻¹*y⁻¹)*swap e.castSucc (Fin.last d)),
    s,show z⁻¹*y⁻¹=(y*z)⁻¹ from by group,Z13,q] at h
  rw[t];exact h
 · intro i j;have h:=o.2.2.2.2.2.2.2.2.1 i j;rw[<- sameCycle_inv,r,sameCycle_inv] at h;exact h
 · have h:=o.2.2.2.2.2.2.2.2.2.1;rw[<- sameCycle_inv,r] at h;exact h
 · have h:=o.2.2.2.2.2.2.2.2.2.2.1;rw[<- Z38,r,Z38] at h;exact h
 · intro i hi;have h:=o.2.2.2.2.2.2.2.2.2.2.2.1 i (by rwa[sameCycle_inv]);rw[<- Z38,r,Z38] at h;exact h
 ·
  intro i j;have h:=o.2.2.2.2.2.2.2.2.2.2.2.2.1 i j
  rw[o.2.2.1,<- sameCycle_inv,s,
    show z⁻¹*y⁻¹=(y*z)⁻¹ from by group,sameCycle_inv] at h
  rw[t];exact h
 · have h:=o.2.2.2.2.2.2.2.2.2.2.2.2.2.1;rw[o.2.2.1,<- sameCycle_inv,s] at h;rw[t];exact h
 ·
  have h:=o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw[o.2.2.1,<- q',s,
    show z⁻¹*y⁻¹=(y*z)⁻¹ from by group,q] at h
  rw[t];exact h
 ·
  intro i hi
  have h:=o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
   (by rw[show z⁻¹*y⁻¹=(y*z)⁻¹ from by group,sameCycle_inv];exact hi)
  rw[o.2.2.1,<- q',s,
    show z⁻¹*y⁻¹=(y*z)⁻¹ from by group,q] at h
  rw[t];exact h
 · intro i hi;rw[t];simp only[pM,Z25];exact sN (λ h=>hi (cI d h)) (Fin.castSucc_ne_last _)
lemma Z41 {d:ℕ} (p:Perm (Fin d)) {n:ℕ} (hn:n∈fC p):∃ e:Fin d,oL p e=n:=by
 classical
 unfold fC fullCycleType at hn;rcases mMa.mp hn with q | j
 ·
  rw[mem_cycleType_iff] at q;obtain ⟨c,τ,hp,i,hc,s⟩:=q;obtain ⟨e,he⟩:=hc.nonempty_support;refine ⟨e,?_⟩;have r:c e≠e:=mem_support.mp he;have hτe:τ e=e:=(i e).resolve_left r;have w:p e=c e:=by rw[hp,pM,hτe]
  have o:p e≠e:=w▸r;have v:p.cycleOf e=c:=by rw[hp,i.cycleOf_mul_distrib,hc.cycleOf_eq r,(cycleOf_eq_one_iff τ).mpr hτe,mul_one]
  rw[Z9 o,v,s]
 ·
  rw[Multiset.mem_replicate] at j;rcases j with ⟨t,rfl⟩
  have a4:p.support.card< d:=by rw[sum_cycleType] at t;omega
  have a2:p.support≠Finset.univ:=λ h=>by have:=cA Finset.card h;simp at this;omega
  obtain ⟨e,he⟩:∃ e:Fin d,e ∉ p.support:=by
   by_contra hall;push Not at hall
   apply a2;ext x;simp[hall x]
  have u:p e=e:=notMem_support.mp he;exact ⟨e,(Z8 p e).mpr u⟩
lemma Z42 {d:ℕ} (p:Perm (Fin d)) (L:List ℕ) (hL:(L:MN)<=fC p):∃ reps:List (Fin d),reps.map (oL p)=L/\reps.Pairwise (λ u v=>¬ p.SameCycle u v):=by
 classical
 have o:∀ n:ℕ,0< n->(Finset.univ.filter (λ x:Fin d=>oL p x=n)).card =
    n*(fC p).count n:=by
  intro n hn;by_cases h1:n=1
  ·
   subst h1;have c4:Finset.univ.filter (λ x:Fin d=>oL p x=1)=p.supportᶜ:=by ext x;simp[Z8,mem_support]
   rw[c4,Finset.card_compl,Fintype.card_fin,one_mul];unfold fC fullCycleType
   rw[count_add,count_eq_zero.mpr (λ h=>by have:=two_le_of_mem_cycleType h;omega),
     zA,rCs,sum_cycleType]
  ·
   have h2:2<=n:=by omega
   let S:=p.cycleFactorsFinset.filter (λ c=>c.support.card=n)
   have d0:(fC p).count n=S.card:=by
    unfold fC fullCycleType;rw[count_add,rCt,if_neg (by omega),aZ];rw[cycleType_def,Multiset.count_eq_card_filter_eq];simp only[Multiset.filter_map,Multiset.card_map,S,Finset.card_def];congr 1;apply Multiset.filter_congr;intro c _
    simp[eq_comm]
   rw[d0]
   have b2:Finset.univ.filter (λ x:Fin d=>oL p x=n) =
     S.biUnion (λ c=>c.support):=by
    ext x;simp only[Finset.mem_filter,fMu,true_and,mem_biUnion,S];constructor
    ·
     intro hx;have a2:p x≠x:=by intro c9;have:=(Z8 p x).mpr c9;omega
     refine ⟨p.cycleOf x,⟨?_,?_⟩,?_⟩
     · rw[mem_cycleFactorsFinset_iff];exact ⟨isCycle_cycleOf p a2,λ y hy=>((mem_support_cycleOf_iff.mp hy).1).cycleOf_apply⟩
     · rw[<- Z9 a2];exact hx
     · rw[mem_support_cycleOf_iff];exact ⟨sR p x,mem_support.mpr a2⟩
    ·
     rintro ⟨c,⟨a7,b5⟩,i⟩
     have c8:=mem_cycleFactorsFinset_iff.mp a7;have d4:p x≠x:=by have:=c8.2 x i;rw[<- this];exact mem_support.mp i
     have d5:p.cycleOf x=c:=by
      have s:c.Disjoint (p*c⁻¹):=(disjoint_mul_inv_of_mem_cycleFactorsFinset a7).symm;have c3:p=c*(p*c⁻¹):=by rw[s.commute,mul_assoc,inv_mul_cancel,mul_one]
      have c7:c x≠x:=mem_support.mp i;have d3:(p*c⁻¹) x=x:=(s x).resolve_left c7;rw[c3,s.cycleOf_mul_distrib,c8.1.cycleOf_eq c7,(cycleOf_eq_one_iff (p*c⁻¹)).mpr d3,mul_one]
     rw[Z9 d4,d5,b5]
   rw[b2,Finset.card_biUnion]
   ·
    have b7:∑ c∈S,c.support.card=∑ _c∈S,n :=
     fCg rfl (λ c hc=>(Finset.mem_filter.mp hc).2)
    rw[b7,fSn,sM,mC]
   ·
    intro c1 d7 c2 d6 a2
    have hd:=cycleFactorsFinset_pairwise_disjoint p
     (Finset.mem_filter.mp d7).1 (Finset.mem_filter.mp d6).1 a2
    exact disjoint_left.mpr λ x d2 d1=>by
     rcases hd x with h1 | h2
     · exact mem_support.mp d2 h1
     · exact mem_support.mp d1 h2
 induction L with
 | nil=>exact ⟨[],rfl,List.Pairwise.nil⟩
 | cons n L' ih =>
  have hL':(L':MN)<=fC p:=le_trans (Multiset.le_cons_self _ _) hL;obtain ⟨reps,a9,c6⟩:=ih hL';have q:L'.count n< (fC p).count n:=by have h1:=le_iff_count.mp hL n;simp only[Multiset.coe_count,List.count_cons_self] at h1;omega
  have a4:0< n:=by
   have b8:n∈fC p:=Multiset.mem_of_le hL (by simp);unfold fC fullCycleType at b8;rcases mMa.mp b8 with h1 | h2
   · have:=two_le_of_mem_cycleType h1;omega
   · rw[mem_replicate] at h2;omega
  let j:=(reps.filter (λ u=>oL p u=n)).toFinset.biUnion (λ u=>Z0 p u);let w:=Finset.univ.filter (λ x:Fin d=>oL p x=n)
  have a5:(reps.filter (λ u=>oL p u=n)).length=L'.count n:=by
   rw[<- a9,List.count_eq_length_filter];clear a9 c6 hL' q ih hL;induction reps with
   | nil=>simp
   | cons r rs ihs =>
    simp only[List.map_cons,List.filter_cons,beq_iff_eq,decide_eq_true_eq];split_ifs <;> simp[ihs]
  have a8:j.card<=n*L'.count n:=by
   calc j.card<=∑ u∈(reps.filter (λ u=>oL p u=n)).toFinset,(Z0 p u).card :=
      Finset.card_biUnion_le
    _= ∑ u∈(reps.filter (λ u=>oL p u=n)).toFinset,n:=by apply fCg rfl;intro u hu;simp only[List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at hu;exact hu.2
    _= (reps.filter (λ u=>oL p u=n)).toFinset.card*n:=by simp
    _<= (reps.filter (λ u=>oL p u=n)).length*n :=
      Nat.mul_le_mul_right n (List.toFinset_card_le _)
    _= L'.count n*n:=by rw[a5]
    _= n*L'.count n:=mC _ _
  have t:w.card=n*(fC p).count n:=o n a4;have d8:j.card< w.card:=by rw[t];exact lt_of_le_of_lt a8 (Nat.mul_lt_mul_of_pos_left q a4)
  obtain ⟨e,c0,b9⟩:∃ e∈w,e ∉ j:=by
   by_contra h
   push Not at h;have d9:w.card<=j.card:=Finset.card_le_card h;omega
  have a6:oL p e=n:=(Finset.mem_filter.mp c0).2
  have b4:∀ u∈reps,¬ p.SameCycle e u:=by
   intro u hu c5;have b6:oL p u=n:=by rw[<- oLsc c5,a6]
   apply b9;rw[mem_biUnion];refine ⟨u,?_,Z1.mpr c5.symm⟩;simp[hu,b6]
  exact ⟨e :: reps,by simp[a6,a9],List.Pairwise.cons b4 c6⟩
lemma Z43 {d:ℕ} (C:Perm (Fin d)) {a b c:Fin d} (a6:C.SameCycle a b) (a4:C.SameCycle a c) (a7:a≠b) (a5:a≠c) (a2:b≠c):∃(u v w:Fin d) (o j:ℕ),({u,v,w}:Finset (Fin d))={a,b,c}/\u≠v/\u≠w/\v≠w/\0< o/\o< j/\j< oL C u/\(C^o) u=v/\(C^j) u=w:=by
 obtain ⟨o,r,t,i,b5,_,_,_,_,_⟩:=Z20 C a6 a7;obtain ⟨j,q,s,e,_,_,_,_,_,_⟩:=Z20 C a4 a5;have a8:o≠j:=by intro b4;subst b4;exact a2 (i.symm.trans e)
 rcases lt_or_gt_of_ne a8 with a9 | b2
 · exact ⟨a,b,c,o,j,rfl,a7,a5,a2,r,a9,s,i,e⟩
 ·
  refine ⟨a,c,b,j,o,?_,a5,a7,a2.symm,q,b2,t,e,i⟩
  ext x;simp[or_comm]
lemma Z44 {d:ℕ} (y z:Perm (Fin d)) {a b c:Fin d} (d2:(y*z).SameCycle a b) (d1:(y*z).SameCycle a c) (b6:¬ y.SameCycle a b) (b5:¬ y.SameCycle a c) (b4:¬ y.SameCycle b c):∃ y':Perm (Fin d),fC y'+{oL y a,oL y b,oL y c}=fC y+{oL y a+oL y b+oL y c}/\(∀ x,(y'*z).SameCycle a x↔(y*z).SameCycle a x)/\(∀ x,¬ (y*z).SameCycle a x->(y'*z) x=(y*z) x)/\fC (y'*z)=fC (y*z)/\oL y' a=oL y a+oL y b+oL y c/\(∀ x,y'.SameCycle a x↔y.SameCycle a x\/y.SameCycle b x\/y.SameCycle c x)/\(∀ x u,¬ y.SameCycle a x->¬ y.SameCycle b x->¬ y.SameCycle c x->(y'.SameCycle x u↔y.SameCycle x u)):=by
 classical
 have f4:a≠b:=λ h=>b6 (h▸sR y a);have f3:a≠c:=λ h=>b5 (h▸sR y a);have f2:b≠c:=λ h=>b4 (h▸sR y b)
 obtain ⟨u,v,w,m1,m2,b9,f0,e9,e8,d4,g1,e1,e4,e3⟩ :=
  Z43 (y*z) d2 d1 f4 f3 f2
 have a8:u∈({a,b,c}:Finset (Fin d)):=b9▸(by simp);have c6:v∈({a,b,c}:Finset (Fin d)):=b9▸(by simp);have c5:w∈({a,b,c}:Finset (Fin d)):=b9▸(by simp)
 have a4:∀ p q:Fin d,p∈({a,b,c}:Finset (Fin d)) ->
   q∈({a,b,c}:Finset (Fin d))->p≠q->¬ y.SameCycle p q:=by
  intro p q hp hq e0;simp only[mem_insert,Finset.mem_singleton] at hp hq;rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact False.elim (e0 rfl)
  · exact b6
  · exact b5
  · exact λ h=>b6 h.symm
  · exact False.elim (e0 rfl)
  · exact b4
  · exact λ h=>b5 h.symm
  · exact λ h=>b4 h.symm
  · exact False.elim (e0 rfl)
 have a7:¬ y.SameCycle u v:=a4 u v a8 c6 f0;have e:¬ y.SameCycle u w:=a4 u w a8 c5 e9;have a6:¬ y.SameCycle v w:=a4 v w c6 c5 e8;let j:=swap u w*y;let y':=swap v w*j;have b8:y'*z=(swap v w*swap u w)*(y*z):=by simp[y',j,mul_assoc]
 have a9:=Z21 (y*z) d4 g1 e1 e4 e3;have e2:=fcSm y e
 have i:¬ j.SameCycle v w:=by
  intro h;have r:j.SameCycle u w:=(scSm y e w).mpr (Or.inr (sR y w));have h2:j.SameCycle u v:=r.trans h.symm;rcases (scSm y e v).mp h2 with h3 | h3
  · exact a7 h3
  · exact a6 h3.symm
 have c1:oL j w=oL y u+oL y w:=by
  have r:j.SameCycle u w:=(scSm y e w).mpr (Or.inr (sR y w));rw[<- oLsc r];unfold oL;have c0:Z0 j u=Z0 y u ∪ Z0 y w:=by ext x;simp only[Z1,mem_union];exact scSm y e x
  rw[c0,card_union_of_disjoint (Z4 e)]
 have c2:oL j v=oL y v:=by
  unfold oL;have c0:Z0 j v=Z0 y v:=by ext x;simp only[Z1];exact scSo y a7 (λ h=>a6 h.symm)
  rw[c0]
 have d0:=fcSm j i;rw[c2,c1] at d0
 have c7:({oL y u,oL y v,oL y w}:MN) =
   {oL y a,oL y b,oL y c}:=by
  have r:({u,v,w}:Finset (Fin d)).val=({a,b,c}:Finset (Fin d)).val:=cA Finset.val b9;have g0:=cA (Multiset.map (oL y)) r;have f8:u ∉ ({v,w}:Finset (Fin d)):=by simp[f0,e9]
  have f7:v ∉ ({w}:Finset (Fin d)):=by simp[e8]
  have f6:a ∉ ({b,c}:Finset (Fin d)):=by simp[f4,f3]
  have f5:b ∉ ({c}:Finset (Fin d)):=by simp[f2]
  simpa[insert_val_of_notMem f8,insert_val_of_notMem f7,insert_val_of_notMem f6,insert_val_of_notMem f5] using g0
 have d3:oL y u+oL y v+oL y w =
   oL y a+oL y b+oL y c:=by
  have:=cA Multiset.sum c7;simpa[iC,aA,aCm,add_left_comm] using this
 have c8:fC y'+{oL y a,oL y b,oL y c} =
   fC y+{oL y a+oL y b+oL y c}:=by
  rw[<- c7,<- d3]
  have h3:(fC y'+{oL y u,oL y v,oL y w})+{oL y u+oL y w} =
    (fC y+{oL y u+oL y v+oL y w})+{oL y u+oL y w}:=by
   have g7:({oL y u,oL y w}:MN)={oL y u}+{oL y w}:=rfl;have g6:({oL y v,oL y u+oL y w}:MN)={oL y v}+{oL y u+oL y w}:=rfl
   have g5:({oL y u,oL y v,oL y w}:MN) =
     {oL y u}+{oL y v}+{oL y w}:=by simp
   rw[g7] at e2;rw[g6] at d0;rw[g5]
   calc fC y'+({oL y u}+{oL y v}+{oL y w})+{oL y u+oL y w}
    = (fC y'+({oL y v}+{oL y u+oL y w}))+({oL y u}+{oL y w}):=by abel
    _= (fC j+{oL y v+(oL y u+oL y w)})+({oL y u}+{oL y w}):=by rw[d0]
    _= (fC j+({oL y u}+{oL y w}))+{oL y u+oL y v+oL y w}:=by
       have:oL y v+(oL y u+oL y w)=oL y u+oL y v+oL y w:=by omega
       rw[this];abel
    _= (fC y+{oL y u+oL y w})+{oL y u+oL y v+oL y w}:=by rw[e2]
    _= fC y+{oL y u+oL y v+oL y w}+{oL y u+oL y w}:=by abel
  exact aC h3
 have a2:∀ x,y'.SameCycle u x↔y.SameCycle u x\/y.SameCycle v x\/y.SameCycle w x:=by
  intro x;have a5:j.SameCycle u w:=(scSm y e w).mpr (Or.inr (sR y w))
  have c3:y'.SameCycle v u :=
   (scSm j i u).mpr (Or.inr a5.symm)
  constructor
  ·
   intro g4;have g3:y'.SameCycle v x:=c3.trans g4;rcases (scSm j i x).mp g3 with r | h2
   · right;left;exact (scSo y a7 (λ h=>a6 h.symm)).mp r
   ·
    rcases (scSm y e x).mp (a5.trans h2) with hu | hw
    · left;exact hu
    · right;right;exact hw
  ·
   intro hx;apply c3.symm.trans;rw[scSm j i x];rcases hx with hu | hv | hw
   · right;exact a5.symm.trans ((scSm y e x).mpr (Or.inl hu))
   · left;exact (scSo y a7 (λ h=>a6 h.symm)).mpr hv
   · right;exact a5.symm.trans ((scSm y e x).mpr (Or.inr hw))
 have o:∀ x,(y.SameCycle u x\/y.SameCycle v x\/y.SameCycle w x) ↔
   (y.SameCycle a x\/y.SameCycle b x\/y.SameCycle c x):=by
  intro x
  have f9:∀ s:Fin d,(y.SameCycle u x\/y.SameCycle v x\/y.SameCycle w x) ↔
    ∃ t∈({u,v,w}:Finset (Fin d)),y.SameCycle t x:=by
   intro _;simp
  have e5:(y.SameCycle a x\/y.SameCycle b x\/y.SameCycle c x) ↔
    ∃ t∈({a,b,c}:Finset (Fin d)),y.SameCycle t x:=by simp
  rw[f9 a,b9,<- e5]
 have b2:∀ x,y'.SameCycle a x↔y.SameCycle a x\/y.SameCycle b x\/y.SameCycle c x:=by
  intro x;have f1:y'.SameCycle u a:=(a2 a).mpr ((o a).mpr (Or.inl (sR y a)));constructor
  · intro c9;exact (o x).mp ((a2 x).mp (f1.trans c9))
  · intro hx;exact f1.symm.trans ((a2 x).mpr ((o x).mpr hx))
 have c4:oL y' a=oL y a+oL y b+oL y c:=by
  unfold oL;have c0:Z0 y' a=Z0 y a ∪ (Z0 y b ∪ Z0 y c):=by ext x;simp only[Z1,mem_union,b2]
  rw[c0,card_union_of_disjoint,card_union_of_disjoint (Z4 b4)]
  · omega
  · rw[Finset.disjoint_union_right];exact ⟨Z4 b6,Z4 b5⟩
 have b7:(y*z).SameCycle a u:=by
  simp only[mem_insert,Finset.mem_singleton] at a8;rcases a8 with rfl | rfl | rfl
  · exact sR _ _
  · exact d2
  · exact d1
 refine ⟨y',c8,?_,?_,?_,c4,b2,?_⟩
 ·
  intro x;rw[b8];have r:=a9.1 x;have h2:((swap v w*swap u w)*(y*z)).SameCycle u a:=(a9.1 a).mpr b7.symm;constructor
  · intro c9;exact b7.trans (r.mp (h2.trans c9))
  · intro c9;exact h2.symm.trans (r.mpr (b7.symm.trans c9))
 · intro x hx;rw[b8];exact a9.2.1 x (λ h=>hx (b7.trans h))
 · rw[b8];exact a9.2.2
 ·
  intro x u0 d9 d8 d7
  have e7:¬ y.SameCycle u x:=λ h=>by
   rcases (o x).mp (Or.inl h) with r | h2 | h3
   · exact d9 r
   · exact d8 h2
   · exact d7 h3
  have g2:¬ y.SameCycle v x:=λ h=>by
   rcases (o x).mp (Or.inr (Or.inl h)) with r | h2 | h3
   · exact d9 r
   · exact d8 h2
   · exact d7 h3
  have e6:¬ y.SameCycle w x:=λ h=>by
   rcases (o x).mp (Or.inr (Or.inr h)) with r | h2 | h3
   · exact d9 r
   · exact d8 h2
   · exact d7 h3
  have d6:¬ j.SameCycle v x:=λ h =>
   g2 ((scSo y a7 (λ h'=>a6 h'.symm)).mp h)
  have d5:¬ j.SameCycle w x:=λ h=>by
   have r:j.SameCycle u w:=(scSm y e w).mpr (Or.inr (sR y w));rcases (scSm y e x).mp (r.trans h) with h2 | h2
   · exact e7 h2
   · exact e6 h2
  rw[scSo j d6 d5,scSo y e7 e6]
theorem Z45:∀(h d:ℕ) (hd:1<=d) (b c:MN),(∀ n∈b,0< n)->(∀ n∈c,0< n)->b.sum=d->c.sum=d->b.card+c.card+2*h=d+1->∀(u v:ℕ),u∈b->v∈c->(d=1\/3<=u+v)->∃ y z:Perm (Fin d),fC y=b/\fC z=c/\oL (y*z) ⟨0,hd⟩=d/\oL y ⟨0,hd⟩=u/\oL z ⟨0,hd⟩=v:=by
 classical
 intro h;induction h with
 | zero =>
  intro d;induction d with
  | zero=>intro hd;omega
  | succ d ih =>
   intro hd b c a4 t o j f0 u v hu hv h6;by_cases m9:d=0
   ·
    subst m9
    have e1:b={1}:=by
     obtain ⟨b',rfl⟩:=Multiset.exists_cons_of_mem hu;have b6:0< u:=a4 u (by simp)
     have r6:b'=0:=by
      by_contra m3
      obtain ⟨x,hx⟩:=Multiset.exists_mem_of_ne_zero m3;have k8:0< x:=a4 x (mem_cons_of_mem hx);have s1:x<=b'.sum:=single_le_sum (λ _ _=>nZ _) x hx;simp only[sum_cons] at o;omega
     subst r6;simp only[sum_cons,sum_zero,aZ] at o;subst o;rfl
    have c9:c={1}:=by
     obtain ⟨c',rfl⟩:=Multiset.exists_cons_of_mem hv;have b5:0< v:=t v (by simp)
     have r5:c'=0:=by
      by_contra m3
      obtain ⟨x,hx⟩:=Multiset.exists_mem_of_ne_zero m3;have k8:0< x:=t x (mem_cons_of_mem hx);have s1:x<=c'.sum:=single_le_sum (λ _ _=>nZ _) x hx;simp only[sum_cons] at j;omega
     subst r5;simp only[sum_cons,sum_zero,aZ] at j;subst j;rfl
    have b6:u=1:=by rw[e1] at hu;simpa using hu
    have b5:v=1:=by rw[c9] at hv;simpa using hv
    refine ⟨1,1,?_,?_,?_,?_,?_⟩
    · rw[e1];simp[fC,fullCycleType]
    · rw[c9];simp[fC,fullCycleType]
    · simp[Z8]
    · rw[b6];simp[Z8]
    · rw[b5];simp[Z8]
   ·
    have b2:1<=d:=by clear*- m9;omega
    have f3:3<=u+v:=h6.elim (λ h=>by clear*- h m9;omega) id
    have r4:1∈b.erase u\/1∈c.erase v:=by
     by_contra m2
     push Not at m2;have m7:∀ x∈b.erase u,2<=x:=by intro x hx;have j6:=a4 x (mMe hx);have j7:x≠1:=λ h=>m2.1 (h▸hx);clear*- j6 j7;omega
     have m6:∀ x∈c.erase v,2<=x:=by intro x hx;have j6:=t x (mMe hx);have j7:x≠1:=λ h=>m2.2 (h▸hx);clear*- j6 j7;omega
     have g0:∀ s:MN,(∀ x∈s,2<=x)->2*s.card<=s.sum:=by
      intro s;induction s using induction_on with
      | empty=>intro _;simp
      | @cons a s ihs =>
       intro hs;have ha:=hs a (mem_cons_self a s);have hs':=ihs (λ x hx=>hs x (mem_cons_of_mem hx));simp only[card_cons,sum_cons];clear*- ha hs';omega
     have p6:=g0 (b.erase u) m7;have k1:=g0 (c.erase v) m6;have q2:(b.erase u).sum+u=d+1:=by have:=cA Multiset.sum (mEas hu);simpa[o] using this
     have p8:(c.erase v).sum+v=d+1:=by have:=cA Multiset.sum (mEas hv);simpa[j] using this
     have q1:(b.erase u).card+1=b.card:=by have:=cA Multiset.card (mEas hu);simpa using this
     have p9:(c.erase v).card+1=c.card:=by have:=cA Multiset.card (mEas hv);simpa using this
     clear*- p6 k1 q2 p8 q1 p9 f0 f3;omega
    have k3:∀(b1 c1:MN) (u1 v1:ℕ),(∀ n∈b1,0< n)->(∀ n∈c1,0< n)->b1.sum=d+1->c1.sum=d+1->b1.card+c1.card=d+2->u1∈b1->v1∈c1->3<=u1+v1->1∈b1.erase u1->∃ y z:Perm (Fin (d+1)),fC y=b1/\fC z=c1/\oL (y*z) ⟨0,hd⟩=d+1 /\
       oL y ⟨0,hd⟩=u1/\oL z ⟨0,hd⟩=v1:=by
     intro b1 c1 u1 v1 e1 c9 j0 f6 f7 b6 b5 g5 e8;let b':=b1.erase 1;have b4:1∈b1:=mMe e8
     have e5':u1∈b':=by
      have n7:(b1.erase u1).erase 1+{1}+{u1}=b1:=by rw[mEas e8,mEas b6]
      have m1:(b1.erase u1).erase 1+{u1}+{1}=b1:=by simpa[aA,aCm,add_left_comm] using n7
      have n1:b'=(b1.erase u1).erase 1+{u1}:=by
       have r:b'+{1}=((b1.erase u1).erase 1+{u1})+{1}:=by rw[mEas b4,m1]
       exact aC r
      rw[n1];simp
     have b9:∀ n∈b',0< n:=λ n hn=>e1 n (mMe hn);have b8:b'.sum=d:=by have:=cA Multiset.sum (mEas b4);simpa[j0] using this
     have a8:b'.card+1=b1.card:=by have:=cA Multiset.card (mEas b4);simpa using this
     by_cases g8:∃ w∈c1.erase v1,2<=w
     ·
      obtain ⟨w,f2,p5⟩:=g8;have d8:w∈c1:=mMe f2;let c':=c1.erase w+{w-1}
      have g4':v1∈c':=by
       have r:(c1.erase v1).erase w+{w}+{v1}=c1:=by rw[mEas f2,mEas b5]
       have h2:c1.erase w=(c1.erase v1).erase w+{v1}:=by apply aC (b:={w});rw[mEas d8];simpa[aA,aCm,add_left_comm] using r.symm
       rw[show c'=c1.erase w+{w-1} from rfl,h2];simp
      have e3:∀ n∈c',0< n:=by
       intro n hn;simp only[c',mMa,mem_singleton] at hn;rcases hn with h | rfl
       · exact c9 n (mMe h)
       · clear*- p5;omega
      have e2:c'.sum=d:=by have hs:=cA Multiset.sum (mEas d8);simp only[c',sum_add,mSs] at hs ⊢;clear*- hs f6 p5;omega
      have d7:c'.card=c1.card:=by have hc':=cA Multiset.card (mEas d8);simp only[c',card_add,mCs] at hc' ⊢;clear*- hc';omega
      obtain ⟨y0,z0,c6,e4,d1,i,q⟩ :=
       ih b2 b' c' b9 e3 b8 e2 (by clear*- a8 d7 f7;omega) u1 v1 e5' g4' (Or.inr g5)
      have q7:({v1,w-1}:MN)<=fC z0:=by
       rw[e4];have r:(c1.erase v1).erase w+{w}+{v1}=c1:=by rw[mEas f2,mEas b5]
       have h2:c1.erase w=(c1.erase v1).erase w+{v1}:=by apply aC (b:={w});rw[mEas d8];simpa[aA,aCm,add_left_comm] using r.symm
       rw[show c'=(c1.erase v1).erase w+{v1}+{w-1} from by simp[c',h2]]
       have hp:({v1,w-1}:MN)={v1}+{w-1}:=rfl;rw[hp,aA];exact le_add_left _ _
      have p1:∃ e:Fin d,oL z0 e=w-1/\¬ z0.SameCycle ⟨0,b2⟩ e:=by
       obtain ⟨f1,c8,c3⟩:=Z42 z0 [v1,w-1] q7;rcases f1 with _ | ⟨r1,_ | ⟨r2,_ | _⟩⟩ <;> simp at c8
       rcases c8 with ⟨d4,c7⟩
       have n8:¬ z0.SameCycle r1 r2:=(pW.mp c3).1 r2 (by simp);by_cases d6:z0.SameCycle ⟨0,b2⟩ r2
       ·
        have k9:v1=w-1:=by rw[<- q,oLsc d6,c7]
        exact ⟨r1,d4.trans k9,λ h=>n8 (h.symm.trans d6)⟩
       · exact ⟨r2,c7,d6⟩
      obtain ⟨e,m8,k7⟩:=p1;have hL:=Z39 y0 z0 e;refine ⟨Z24 y0,Z24 z0*swap e.castSucc (Fin.last d),?_,?_,?_,?_,?_⟩
      · rw[hL.1,c6,mEas b4]
      ·
       have r:=hL.2.1;rw[m8,e4] at r
       have h2:c'+{w-1+1}=c1+{w-1}:=by
        have hw':w-1+1=w:=by omega
        rw[hw',show c'=c1.erase w+{w-1} from rfl,add_right_comm,mEas d8]
       rw[h2] at r;exact aC r
      ·
       have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7]
       have h8:(y0*z0).SameCycle e ⟨0,b2⟩:=by
        have d9:Z0 (y0*z0) ⟨0,b2⟩=Finset.univ :=
         eq_univ_of_card _ (by simpa[oL] using d1)
        have p2:e∈Z0 (y0*z0) ⟨0,b2⟩:=d9▸fMu e;exact (Z1.mp p2).symm
       have k1':=(hL.2.2.2.2.2.2.2.2.2.2.2.2.1 e ⟨0,b2⟩).mpr h8;rw[<- oLsc k1',hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,oLsc h8,d1]
      · have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7,hL.2.2.2.2.2.1,i]
      · have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7,hL.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0,b2⟩ (λ h=>k7 h.symm),q]
     ·
      push Not at g8;have p4:∀ w∈c1.erase v1,w=1:=λ w hw=>by have:=c9 w (mMe hw);have:=g8 w hw;omega
      have g1:(c1.erase v1).sum=(c1.erase v1).card:=by
       have r:c1.erase v1=R (c1.erase v1).card 1 :=
        Multiset.eq_replicate_card.mpr p4
       conv_lhs=>rw[r]
       simp
      have d0:2<=v1:=by
       by_contra s0
       have n4:v1=1:=by have hp:=c9 v1 b5;clear*- hp s0;omega
       have j8:c1.card=d+1:=by have r:=cA Multiset.sum (mEas b5);have h2:=cA Multiset.card (mEas b5);simp only[sum_add,mSs,card_add,mCs] at r h2;clear*- r h2 g1 f6 n4;omega
       have j2:b1.card=1:=by clear*- f7 j8;omega
       have f8:(b1.erase u1).card=0:=by have r:=cA Multiset.card (mEas b6);simp at r;clear*- r j2;omega
       rw[Multiset.card_eq_zero] at f8;rw[f8] at e8;simp at e8
      have h6':d=1\/3<=u1+(v1-1):=by
       by_cases h4:4<=u1+v1
       · right;clear*- h4 d0;omega
       ·
        left;have k0:u1=1:=by have hp:=e1 u1 b6;clear*- hp h4 d0;omega
        have n3:v1=2:=by clear*- h4 g5 k0;omega
        have j9:c1.card=d:=by have r:=cA Multiset.sum (mEas b5);have h2:=cA Multiset.card (mEas b5);simp only[sum_add,mSs,card_add,mCs] at r h2;clear*- r h2 g1 f6 n3;omega
        have j1:b1.card=2:=by clear*- f7 j9;omega
        have e6:(b1.erase u1).card=1:=by have r:=cA Multiset.card (mEas b6);simp at r;clear*- r j1;omega
        rw[card_eq_one] at e6;rcases e6 with ⟨x,hx⟩
        rw[hx] at e8
        have k8:x=1:=by
         have:1=x:=by simpa using e8
         exact this.symm
        have n0:b1={1,1}:=by have:=mEas b6;rw[hx,k8,k0] at this;exact this.symm
        have hs:=cA Multiset.sum n0;simp[j0] at hs;clear*- hs;omega
      let c':=c1.erase v1+{v1-1};have g4':v1-1∈c':=by simp[c']
      have e3:∀ n∈c',0< n:=by
       intro n hn;simp only[c',mMa,mem_singleton] at hn;rcases hn with h | rfl
       · exact c9 n (mMe h)
       · clear*- d0;omega
      have e2:c'.sum=d:=by have hs:=cA Multiset.sum (mEas b5);simp only[c',sum_add,mSs] at hs ⊢;clear*- hs f6 d0;omega
      have d7:c'.card=c1.card:=by have hc':=cA Multiset.card (mEas b5);simp only[c',card_add,mCs] at hc' ⊢;clear*- hc';omega
      obtain ⟨y0,z0,c6,e4,d1,i,q⟩ :=
       ih b2 b' c' b9 e3 b8 e2 (by clear*- a8 d7 f7;omega) u1 (v1-1) e5' g4' h6'
      have hL:=Z39 y0 z0 ⟨0,b2⟩;refine ⟨Z24 y0,Z24 z0*swap (⟨0,b2⟩:Fin d).castSucc (Fin.last d),?_,?_,?_,?_,?_⟩
      · rw[hL.1,c6,mEas b4]
      ·
       have r:=hL.2.1;rw[q,e4] at r
       have h2:c'+{v1-1+1}=c1+{v1-1}:=by
        have hv':v1-1+1=v1:=by omega
        rw[hv',show c'=c1.erase v1+{v1-1} from rfl,add_right_comm,mEas b5]
       rw[h2] at r;exact aC r
      · have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7,hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,d1]
      · have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7,hL.2.2.2.2.2.1,i]
      · have a7:(⟨0,hd⟩:Fin (d+1))=(⟨0,b2⟩:Fin d).castSucc:=rfl;rw[a7,hL.2.2.2.2.2.2.2.2.2.2.1,q];omega
    rcases r4 with e8 | s5
    · exact k3 b c u v a4 t o j (by omega) hu hv f3 e8
    ·
     obtain ⟨y1,z1,h3,g9,h5,c2,c0⟩ :=
      k3 c b v u t a4 j o (by omega) hv hu (by omega) s5
     refine ⟨z1⁻¹,y1⁻¹,?_,?_,?_,?_,?_⟩
     · rw[Z13,g9]
     · rw[Z13,h3]
     · rw[show z1⁻¹*y1⁻¹=(y1*z1)⁻¹ from by group,Z38];exact h5
     · rw[Z38];exact c0
     · rw[Z38];exact c2
 | succ h ih =>
  intro d hd b c a4 t o j f0 u v hu hv h6;have s8:2<=d:=by have e1:1<=b.card:=card_pos.mpr (λ h0=>by rw[h0] at hu;simp at hu);have c9:1<=c.card:=card_pos.mpr (λ h0=>by rw[h0] at hv;simp at hv);omega
  have f3:3<=u+v:=by rcases h6 with r | r;omega;exact r
  have c5:∀(b1 c1:MN) (u1 v1:ℕ),(∀ n∈b1,0< n)->(∀ n∈c1,0< n)->b1.sum=d->c1.sum=d->b1.card+c1.card+2*(h+1)=d+1->u1∈b1->v1∈c1->3<=u1+v1->((∃ m∈b1.erase u1,3<=m)\/(3<=u1/\5<=u1+v1))->∃ y z:Perm (Fin d),fC y=b1/\fC z=c1/\oL (y*z) ⟨0,hd⟩=d /\
     oL y ⟨0,hd⟩=u1/\oL z ⟨0,hd⟩=v1:=by
   intro b1 c1 u1 v1 e1 c9 j0 f6 f7 b6 b5 g5 p3;rcases p3 with ⟨m,g7,p7⟩ | ⟨h7,q3⟩
   ·
    have e0:m∈b1:=mMe g7;let b':=b1.erase m+{m-2,1,1}
    have n6':u1∈b':=by
     have r:(b1.erase u1).erase m+{m}+{u1}=b1:=by rw[mEas g7,mEas b6]
     have h2:b1.erase m=(b1.erase u1).erase m+{u1}:=by apply aC (b:={m});rw[mEas e0];simpa[aA,aCm,add_left_comm] using r.symm
     rw[show b'=b1.erase m+{m-2,1,1} from rfl,h2];simp
    have b9:∀ n∈b',0< n:=by
     intro n hn;simp only[b',mMa,iC,mem_cons,mem_singleton] at hn;rcases hn with h | rfl | rfl | rfl
     · exact e1 n (mMe h)
     · clear*- p7;omega
     · decide
     · decide
    have b8:b'.sum=d:=by have hs:=cA Multiset.sum (mEas e0);simp only[b',sum_add,iC,sum_cons,mSs] at hs ⊢;clear*- hs j0 p7;omega
    have a8:b'.card=b1.card+2:=by have hc':=cA Multiset.card (mEas e0);simp only[b',card_add,iC,card_cons,mCs] at hc' ⊢;clear*- hc';omega
    obtain ⟨y0,z0,c6,e4,d1,i,q⟩ :=
     ih d hd b' c1 b9 c9 b8 f6 (by clear*- a8 f7;omega) u1 v1 n6' b5 (Or.inr g5)
    have q5:({u1,m-2,1,1}:MN)<=fC y0:=by
     rw[c6];have r:(b1.erase u1).erase m+{m}+{u1}=b1:=by rw[mEas g7,mEas b6]
     have h2:b1.erase m=(b1.erase u1).erase m+{u1}:=by apply aC (b:={m});rw[mEas e0];simpa[aA,aCm,add_left_comm] using r.symm
     rw[show b'=(b1.erase u1).erase m+{u1}+{m-2,1,1} from by simp[b',h2]]
     have hp:({u1,m-2,1,1}:MN)={u1}+{m-2,1,1}:=rfl;rw[hp,aA];exact le_add_left _ _
    obtain ⟨f1,c8,c3⟩:=Z42 y0 [u1,m-2,1,1] q5;rcases f1 with _ | ⟨r0,_ | ⟨r1,_ | ⟨r2,_ | ⟨r3,_ | _⟩⟩⟩⟩ <;> simp at c8
    rcases c8 with ⟨g2,d4,c7,k2⟩
    have d6:¬ y0.SameCycle r0 r1:=(pW.mp c3).1 r1 (by simp);have e9:¬ y0.SameCycle r0 r2:=(pW.mp c3).1 r2 (by simp);have j3:¬ y0.SameCycle r0 r3:=(pW.mp c3).1 r3 (by simp);have j5:=(pW.mp c3).2;have d5:¬ y0.SameCycle r1 r2:=(pW.mp j5).1 r2 (by simp);have g3:¬ y0.SameCycle r1 r3:=(pW.mp j5).1 r3 (by simp);have q4:=(pW.mp j5).2;have e7:¬ y0.SameCycle r2 r3:=(pW.mp q4).1 r3 (by simp)
    have q8:∃ a1 a2 a3:Fin d,oL y0 a1=m-2/\oL y0 a2=1/\oL y0 a3=1/\¬ y0.SameCycle a1 a2/\¬ y0.SameCycle a1 a3/\¬ y0.SameCycle a2 a3 /\
      ¬ y0.SameCycle a1 ⟨0,hd⟩/\¬ y0.SameCycle a2 ⟨0,hd⟩/\¬ y0.SameCycle a3 ⟨0,hd⟩:=by
     have b7:∀ x y:Fin d,¬ y0.SameCycle x y->y0.SameCycle x ⟨0,hd⟩->¬ y0.SameCycle y ⟨0,hd⟩ :=
      λ x y r7 r8 c6'=>r7 (r8.trans c6'.symm)
     by_cases d3:y0.SameCycle r1 ⟨0,hd⟩
     ·
      have f5:oL y0 r0=m-2:=by rw[g2,<- i,<- oLsc d3,d4]
      exact ⟨r0,r2,r3,f5,c7,k2,e9,j3,e7,b7 r1 r0 (λ h=>d6 h.symm) d3,b7 r1 r2 d5 d3,b7 r1 r3 g3 d3⟩
     ·
      by_cases d2:y0.SameCycle r2 ⟨0,hd⟩
      ·
       have f5:oL y0 r0=1:=by rw[g2,<- i,<- oLsc d2,c7]
       exact ⟨r1,r0,r3,d4,f5,k2,λ h=>d6 h.symm,g3,j3,b7 r2 r1 (λ h=>d5 h.symm) d2,b7 r2 r0 (λ h=>e9 h.symm) d2,b7 r2 r3 e7 d2⟩
      ·
       by_cases h9:y0.SameCycle r3 ⟨0,hd⟩
       ·
        have f5:oL y0 r0=1:=by rw[g2,<- i,<- oLsc h9,k2]
        exact ⟨r1,r2,r0,d4,c7,f5,d5,λ h=>d6 h.symm,λ h=>e9 h.symm,b7 r3 r1 (λ h=>g3 h.symm) h9,b7 r3 r2 (λ h=>e7 h.symm) h9,b7 r3 r0 (λ h=>j3 h.symm) h9⟩
       · exact ⟨r1,r2,r3,d4,c7,k2,d5,g3,e7,d3,d2,h9⟩
    obtain ⟨a1,a2,a3,s2,k5,k4,d5,g3,e7,s6,s4,s3⟩:=q8
    have a5:∀ x:Fin d,(y0*z0).SameCycle ⟨0,hd⟩ x:=λ x=>by
     have d9:Z0 (y0*z0) ⟨0,hd⟩=Finset.univ :=
      eq_univ_of_card _ (by simpa[oL] using d1)
     exact Z1.mp (d9▸fMu x)
    obtain ⟨y',a6,a9,_,_,_,_,k6⟩ :=
     Z44 y0 z0 ((a5 a1).symm.trans (a5 a2))
      ((a5 a1).symm.trans (a5 a3)) d5 g3 e7
    refine ⟨y',z0,?_,e4,?_,?_,q⟩
    ·
     rw[s2,k5,k4,c6] at a6;have n9:m-2+1+1=m:=by omega
     rw[n9] at a6;have h2:b'+{m}=b1+{m-2,1,1}:=by rw[show b'=b1.erase m+{m-2,1,1} from rfl,add_right_comm,mEas e0]
     rw[h2] at a6;exact aC a6
    ·
     unfold oL
     have f4:Z0 (y'*z0) ⟨0,hd⟩=Z0 (y0*z0) ⟨0,hd⟩:=by
      ext x;simp only[Z1];have n2:(y'*z0).SameCycle a1 ⟨0,hd⟩:=(a9 ⟨0,hd⟩).mpr (a5 a1).symm;constructor
      · intro h;exact (a5 a1).trans ((a9 x).mp (n2.trans h))
      · intro h;exact n2.symm.trans ((a9 x).mpr ((a5 a1).symm.trans h))
     rw[f4];exact d1
    ·
     unfold oL;have f4:Z0 y' ⟨0,hd⟩=Z0 y0 ⟨0,hd⟩:=by ext x;simp only[Z1];exact k6 ⟨0,hd⟩ x s6 s4 s3
     rw[f4];exact i
   ·
    let b':=b1.erase u1+{u1-2,1,1};have m0':u1-2∈b':=by simp[b']
    have b9:∀ n∈b',0< n:=by
     intro n hn;simp only[b',mMa,iC,mem_cons,mem_singleton] at hn;rcases hn with h | rfl | rfl | rfl
     · exact e1 n (mMe h)
     · clear*- h7;omega
     · decide
     · decide
    have b8:b'.sum=d:=by have hs:=cA Multiset.sum (mEas b6);simp only[b',sum_add,iC,sum_cons,mSs] at hs ⊢;clear*- hs j0 h7;omega
    have a8:b'.card=b1.card+2:=by have hc':=cA Multiset.card (mEas b6);simp only[b',card_add,iC,card_cons,mCs] at hc' ⊢;clear*- hc';omega
    obtain ⟨y0,z0,c6,e4,d1,i,q⟩ :=
     ih d hd b' c1 b9 c9 b8 f6 (by clear*- a8 f7;omega) (u1-2) v1 m0' b5 (Or.inr (by clear*- q3 h7;omega))
    have q6:({u1-2,1,1}:MN)<=fC y0:=by rw[c6];exact le_add_left _ _
    obtain ⟨f1,c8,c3⟩:=Z42 y0 [u1-2,1,1] q6;rcases f1 with _ | ⟨r0,_ | ⟨r1,_ | ⟨r2,_ | _⟩⟩⟩ <;> simp at c8
    rcases c8 with ⟨g2,d4,c7⟩
    have d6:¬ y0.SameCycle r0 r1:=by simp only[pW,lC] at c3;exact c3.1 r1 (by simp)
    have e9:¬ y0.SameCycle r0 r2:=by simp only[pW,lC] at c3;exact c3.1 r2 (by simp)
    have d5:¬ y0.SameCycle r1 r2:=by simp only[pW,lC] at c3;exact c3.2.1 r2 (by simp)
    have q9:∃ a2 a3:Fin d,oL y0 a2=1/\oL y0 a3=1 /\
      ¬ y0.SameCycle ⟨0,hd⟩ a2/\¬ y0.SameCycle ⟨0,hd⟩ a3/\¬ y0.SameCycle a2 a3:=by
     by_cases d3:y0.SameCycle ⟨0,hd⟩ r1
     ·
      have g6:oL y0 r0=1:=by rw[g2,<- i,oLsc d3,d4]
      exact ⟨r0,r2,g6,c7,λ h=>d6 (h.symm.trans d3),λ h=>d5 (d3.symm.trans h),e9⟩
     ·
      by_cases d2:y0.SameCycle ⟨0,hd⟩ r2
      ·
       have g6:oL y0 r0=1:=by rw[g2,<- i,oLsc d2,c7]
       exact ⟨r0,r1,g6,d4,λ h=>e9 (h.symm.trans d2),λ h=>d5 (h.symm.trans d2),d6⟩
      · exact ⟨r1,r2,d4,c7,d3,d2,d5⟩
    obtain ⟨a2,a3,k5,k4,e9',j3',e7'⟩:=q9
    have a5:∀ x:Fin d,(y0*z0).SameCycle ⟨0,hd⟩ x:=λ x=>by
     have d9:Z0 (y0*z0) ⟨0,hd⟩=Finset.univ :=
      eq_univ_of_card _ (by simpa[oL] using d1)
     exact Z1.mp (d9▸fMu x)
    obtain ⟨y',a6,a9,_,_,j4,_,_⟩ :=
     Z44 y0 z0 (a5 a2) (a5 a3) e9' j3' e7'
    refine ⟨y',z0,?_,e4,?_,?_,q⟩
    ·
     rw[i,k5,k4,c6] at a6;have n5:u1-2+1+1=u1:=by omega
     rw[n5] at a6;have h2:b'+{u1}=b1+{u1-2,1,1}:=by rw[show b'=b1.erase u1+{u1-2,1,1} from rfl,add_right_comm,mEas b6]
     rw[h2] at a6;exact aC a6
    ·
     unfold oL;have f4:Z0 (y'*z0) ⟨0,hd⟩=Z0 (y0*z0) ⟨0,hd⟩:=by ext x;simp only[Z1];exact a9 x
     rw[f4];exact d1
    · rw[j4,i,k5,k4];omega
  by_cases m5:∃ m∈b.erase u,3<=m
  · exact c5 b c u v a4 t o j f0 hu hv f3 (Or.inl m5)
  ·
   by_cases m4:∃ m∈c.erase v,3<=m
   ·
    obtain ⟨y1,z1,h3,g9,h5,c2,c0⟩ :=
     c5 c b v u t a4 j o (by omega) hv hu (by omega) (Or.inl m4)
    refine ⟨z1⁻¹,y1⁻¹,?_,?_,?_,?_,?_⟩
    · rw[Z13,g9]
    · rw[Z13,h3]
    · rw[show z1⁻¹*y1⁻¹=(y1*z1)⁻¹ from by group,Z38];exact h5
    · rw[Z38];exact c0
    · rw[Z38];exact c2
   ·
    push Not at m5 m4
    have f9:∀ s:MN,(∀ x∈s,x<=2)->s.sum<=2*s.card:=by
     intro s;induction s using induction_on with
     | empty=>intro _;simp
     | @cons a s ihs =>
      intro hs;have ha:=hs a (mem_cons_self a s);have hs':=ihs (λ x hx=>hs x (mem_cons_of_mem hx));simp only[card_cons,sum_cons];omega
    have p6:=f9 (b.erase u) (λ x hx=>by have:=m5 x hx;omega);have k1:=f9 (c.erase v) (λ x hx=>by have:=m4 x hx;omega);have q2:(b.erase u).sum+u=d:=by have:=cA Multiset.sum (mEas hu);simpa[o] using this
    have p8:(c.erase v).sum+v=d:=by have:=cA Multiset.sum (mEas hv);simpa[j] using this
    have q1:(b.erase u).card+1=b.card:=by have:=cA Multiset.card (mEas hu);simpa using this
    have p9:(c.erase v).card+1=c.card:=by have:=cA Multiset.card (mEas hv);simpa using this
    have s7:6<=u+v:=by omega
    by_cases h7:3<=u
    · exact c5 b c u v a4 t o j f0 hu hv f3 (Or.inr ⟨h7,by omega⟩)
    ·
     have r9:3<=v:=by omega
     obtain ⟨y1,z1,h3,g9,h5,c2,c0⟩ :=
      c5 c b v u t a4 j o (by omega) hv hu (by omega) (Or.inr ⟨r9,by omega⟩)
     refine ⟨z1⁻¹,y1⁻¹,?_,?_,?_,?_,?_⟩
     · rw[Z13,g9]
     · rw[Z13,h3]
     · rw[show z1⁻¹*y1⁻¹=(y1*z1)⁻¹ from by group,Z38];exact h5
     · rw[Z38];exact c0
     · rw[Z38];exact c2
private lemma Z46 {d:ℕ} (hd:2<=d) (σ:Perm (Fin d)) (j:oL σ ⟨0,by clear*- hd;omega⟩=d):fC σ={d}:=by
 have r:σ ⟨0,by clear*- hd;omega⟩≠⟨0,by clear*- hd;omega⟩:=by intro s;have u:=(Z8 σ ⟨0,by clear*- hd;omega⟩).mpr s;clear*- u j hd;omega
 have o:Z0 σ ⟨0,by clear*- hd;omega⟩=Finset.univ :=
  eq_univ_of_card _ (by simpa[oL] using j)
 have e:σ.cycleOf ⟨0,by clear*- hd;omega⟩=σ:=by apply Equiv.ext;intro i;exact (Z1.mp (o▸fMu i)).cycleOf_apply
 have t:σ.IsCycle:=e▸isCycle_cycleOf σ r;have q:σ.support.card=d:=by rw[<- e,<- Z9 r];exact j
 unfold fC fullCycleType;rw[t.cycleType,q];simp
private lemma Z47 {p d:ℕ} (hd:2<=d) (o:Nat.gcd p d=1):∃ k:ℕ,(p*k)%d=1:=by
 have q:(1:ℤ)=(p:ℤ)*Nat.gcdA p d+(d:ℤ)*Nat.gcdB p d:=by simpa[o] using Nat.gcd_eq_gcd_ab p d
 let k:ℕ:=(Nat.gcdA p d%(d:ℤ)).toNat;refine ⟨k,?_⟩;have e:0<=Nat.gcdA p d%(d:ℤ):=Int.emod_nonneg _ (by clear*- hd;omega);have i:(k:ℤ)=Nat.gcdA p d%(d:ℤ):=Int.toNat_of_nonneg e
 have j:((p*k:ℕ):ℤ)%(d:ℤ)=1:=by
  calc ((p*k:ℕ):ℤ)%(d:ℤ)
   = ((p:ℤ)*(Nat.gcdA p d%(d:ℤ)))%(d:ℤ):=by rw[Nat.cast_mul,i]
   _= ((p:ℤ)*Nat.gcdA p d)%(d:ℤ):=by rw[Int.mul_emod,Int.emod_emod,<- Int.mul_emod]
   _= ((p:ℤ)*Nat.gcdA p d+(d:ℤ)*Nat.gcdB p d)%(d:ℤ):=by rw[Int.add_mul_emod_self_left]
   _= (1:ℤ)%(d:ℤ):=by rw[<- q]
   _= 1:=Int.emod_eq_of_lt (by decide) (by clear*- hd;omega)
 exact Int.ofNat.inj (by simpa[Int.natCast_emod] using j)
theorem Z48 {p h:ℕ} (hp:2<=p) {b c:MN} (hb:Branch (p+1) b) (hc:Branch (p+1) c) (a8:b.card+c.card+2*h=p+1):Rlz (p+1) {p,1} b c:=by
 classical
 rcases hb with ⟨c5,a4,⟨u0,e3,t⟩,c6⟩
 rcases hc with ⟨c4,a2,⟨v0,e2,r⟩,e8⟩
 have c3:∃ u∈b,∃ v∈c,2<=u/\2<=v/\5<=u+v:=by
  by_cases a5:∃ u∈b,3<=u
  · obtain ⟨u,hu,d5⟩:=a5;exact ⟨u,hu,v0,e2,by clear*- d5;omega,by clear*- r;omega,by clear*- d5 r;omega⟩
  ·
   by_cases c7:∃ v∈c,3<=v
   · obtain ⟨v,hv,d4⟩:=c7;exact ⟨u0,e3,v,hv,by clear*- t;omega,by clear*- d4;omega,by clear*- t d4;omega⟩
   ·
    exfalso;push Not at a5 c7
    have o:∀ s:MN,(∀ x∈s,x<=2)->s.sum<=2*s.card:=by
     intro s;induction s using induction_on with
     | empty=>intro _;simp
     | @cons a s ihs =>
      intro hs;have ha:=hs a (by simp);have hs':=ihs (λ x hx=>hs x (mem_cons_of_mem hx));simp only[card_cons,sum_cons];clear*- ha hs';omega
    have e6:=o b (λ x hx=>by have e:=a5 x hx;clear*- e;omega);have e5:=o c (λ x hx=>by have e:=c7 x hx;clear*- e;omega);have d7:b.sum=2*b.card:=by clear*- e6 e5 a4 a2 a8;omega
    have d1:∀ x∈b,x=2:=by
     intro x hx;by_contra e7
     have e1:x<=1:=by have e:=a5 x hx;clear*- e e7;omega
     have d0:=o (b.erase x) (λ y hy=>by have e:=a5 y (mMe hy);clear*- e;omega)
     have e:=cA Multiset.sum (mEas hx);have h2:=cA Multiset.card (mEas hx);simp at e h2;clear*- e1 d0 e h2 d7;omega
    have a9:2 ∣ b.gcd:=Multiset.dvd_gcd.mpr (λ x hx=>by rw[d1 x hx]);rw[c6] at a9;clear*- a9;omega
 obtain ⟨u,hu,v,hv,c0,b9,d6⟩:=c3;let b':=b.erase u+{u-1};let c':=c.erase v+{v-1}
 have b8:∀ n∈b',0< n:=by
  intro n hn;simp only[b',mMa,mem_singleton] at hn;rcases hn with h | rfl
  · exact c5 n (mMe h)
  · clear*- c0;omega
 have b6:∀ n∈c',0< n:=by
  intro n hn;simp only[c',mMa,mem_singleton] at hn;rcases hn with h | rfl
  · exact c4 n (mMe h)
  · clear*- b9;omega
 have b7:b'.sum=p:=by have e:=cA Multiset.sum (mEas hu);simp only[b',sum_add,mSs] at e ⊢;clear*- e a4 c0;omega
 have b5:c'.sum=p:=by have e:=cA Multiset.sum (mEas hv);simp only[c',sum_add,mSs] at e ⊢;clear*- e a2 b9;omega
 have a7:b'.card=b.card:=by have e:=cA Multiset.card (mEas hu);simp only[b',card_add,mCs] at e ⊢;clear*- e;omega
 have a6:c'.card=c.card:=by have e:=cA Multiset.card (mEas hv);simp only[c',card_add,mCs] at e ⊢;clear*- e;omega
 obtain ⟨y1,z1,d9,d8,d3,b4,b2⟩ :=
  Z45 h p (by clear*- hp;omega) b' c' b8 b6 b7 b5
   (by clear*- a7 a6 a8;omega)
   (u-1) (v-1) (by simp[b']) (by simp[c']) (Or.inr (by clear*- c0 b9 d6;omega))
 let e0:Fin (p+1):=(⟨0,by omega⟩:Fin p).castSucc;let q:Fin (p+1):=Fin.last p;let y:Perm (Fin (p+1)):=Z24 y1*swap e0 q;let z:Perm (Fin (p+1)):=swap e0 q*Z24 z1;let x:Perm (Fin (p+1)):=(y*z)⁻¹
 have d2:y*z=Z24 (y1*z1):=by
  calc y*z=Z24 y1*(swap e0 q*swap e0 q)*Z24 z1:=by simp[y,z,mul_assoc]
   _= Z24 y1*Z24 z1:=by simp
   _= Z24 (y1*z1):=(Z27 y1 z1).symm
 have c8:fC x={p,1}:=by rw[show x=(y*z)⁻¹ from rfl,Z13,d2,Z30,Z46 hp (y1*z1) d3];rfl
 have V3:fC y=b:=by
  have c2:¬ (Z24 y1).SameCycle e0 q:=Z32 y1 ⟨0,by omega⟩
  have w:=Z19 (Z24 y1) c2
  rw[show oL (Z24 y1) e0=u-1 from by rw[Z33,b4],
    show oL (Z24 y1) q=1 from Z34 y1,
    Z30,d9] at w
  have c1:({u-1,1}:MN)={u-1}+{1}:=rfl;rw[c1] at w
  have h2:fC y+({u-1}+{1})=b+({u-1}+{1}):=by
   have hu':u-1+1=u:=by omega
   rw[hu'] at w
   calc fC y+({u-1}+{1})=b'+{1}+{u}:=w
    _= (b.erase u+{u})+({u-1}+{1}):=by simp only[b'];abel
    _= b+({u-1}+{1}):=by rw[mEas hu]
  exact aC h2
 have V4:fC z=c:=by
  have c2:¬ (Z24 z1).SameCycle e0 q:=Z32 z1 ⟨0,by omega⟩
  have w:=fcSm (Z24 z1) c2
  rw[show oL (Z24 z1) e0=v-1 from by rw[Z33,b2],
    show oL (Z24 z1) q=1 from Z34 z1,
    Z30,d8] at w
  have c1:({v-1,1}:MN)={v-1}+{1}:=rfl;rw[c1] at w
  have h2:fC z+({v-1}+{1})=c+({v-1}+{1}):=by
   have hv':v-1+1=v:=by omega
   rw[hv'] at w
   calc fC z+({v-1}+{1})=c'+{1}+{v}:=w
    _= (c.erase v+{v})+({v-1}+{1}):=by simp only[c'];abel
    _= c+({v-1}+{1}):=by rw[mEas hv]
  exact aC h2
 have e4:Transitive x y z:=by
  apply Z36 e0 q
  ·
   intro i;refine Fin.lastCases ?_ ?_ i
   · right;exact sR _ q
   ·
    intro j;left;rw[d2,Z31]
    have c9:Z0 (y1*z1) ⟨0,by omega⟩=Finset.univ :=
     eq_univ_of_card _ (by simpa[oL] using d3)
    exact Z1.mp (c9▸fMu j)
  ·
   refine ⟨y,Subgroup.subset_closure (by simp),?_⟩
   simp[y,q,pM,swap_apply_left,Z26]
 exact ⟨x,y,z,c8,V3,V4,by simp[x],e4⟩
theorem Z49 {p q h:ℕ} (_hp:1<=p) (hq:1<=q) (hd:6<=p+q) (g2:Nat.gcd p q=1) {b c:MN} (hb:Branch (p+q) b) (hc:Branch (p+q) c) (f7:b.card=2) (j0:2+c.card+2*h=p+q):Rlz (p+q) {p,q} b c:=by
 classical
 rcases hb with ⟨s,a4,c1,a5⟩
 rcases hc with ⟨e9,e8,⟨c0,h9,g9⟩,h8⟩
 rw[card_eq_two] at f7;obtain ⟨u1,u2,rfl⟩:=f7;have c9:0< u1:=s u1 (by simp);have c8:0< u2:=s u2 (by simp);have h4:u1+u2=p+q:=by simpa[iC] using a4
 have f2:u1≠u2:=by
  intro e6;subst e6
  have e7:u1 ∣ ({u1,u1}:MN).gcd:=Multiset.dvd_gcd.mpr (by
   intro x hx;simp only[iC,mem_cons,mem_singleton] at hx
   rcases hx with rfl | rfl <;> exact dvd_rfl)
  rw[a5] at e7;have:u1=1:=Nat.dvd_one.mp e7;omega
 wlog c6:u2< u1 generalizing u1 u2
 ·
  have b7:u1< u2:=by omega
  have f4:({u1,u2}:MN)={u2,u1}:=pair_comm u1 u2;rw[f4] at s a4 c1 a5 ⊢;exact this u2 u1 s a4 c1 a5 c8 c9 (by omega) f2.symm b7
 let d:=p+q;let b':MN:={u1-u2,u2,u2};have d4:∀ n∈b',0< n:=by intro n hn;simp only[b',iC,mem_cons,mem_singleton] at hn;rcases hn with rfl | rfl | rfl <;> omega
 have d3:b'.sum=d:=by simp only[b',iC,sum_cons,mSs];omega
 have g6:b'.card=3:=by simp[b']
 obtain ⟨y',z,hy',hz,o,_,_⟩ :=
  Z45 h d (by omega) b' c d4 e9 d3 e8 (by omega)
   (u1-u2) c0 (by simp[b']) h9 (Or.inr (by omega))
 let C:Perm (Fin d):=y'*z
 have e:∀ x:Fin d,C.SameCycle ⟨0,by omega⟩ x:=λ x=>by
  have b4:Z0 C ⟨0,by omega⟩=Finset.univ :=
   eq_univ_of_card _ (by simpa[oL] using o)
  exact Z1.mp (b4▸fMu x)
 obtain ⟨e0,d2⟩:=Z41 y' (n:=u1-u2) (by rw[hy'];simp[b'])
 have d1:Nat.gcd p d=1:=by
  have:Nat.gcd p (p+q)=Nat.gcd p q:=by rw[Nat.gcd_comm,aCm,Nat.gcd_add_self_left,Nat.gcd_comm]
  rw[show d=p+q from rfl,this,g2]
 have b9:∃ i:Fin d,y'.SameCycle e0 i/\¬ y'.SameCycle e0 ((C^p) i):=by
  by_contra hall
  push Not at hall
  have g7:∀ k:ℕ,y'.SameCycle e0 (((C^p)^k) e0):=by
   intro k;induction k with
   | zero=>exact sR y' e0
   | succ k ih=>rw[pow_succ',pM];exact hall _ ih
  obtain ⟨k,hk⟩:=Z47 (by clear*- hd;dsimp[d];omega) d1
  have c2:C^d=1:=by
   have f6:C ⟨0,by clear*- hd;dsimp[d];omega⟩≠⟨0,by clear*- hd;dsimp[d];omega⟩:=by intro g3;have h1:=(Z8 C ⟨0,by clear*- hd;dsimp[d];omega⟩).mpr g3;dsimp[C] at h1;clear*- h1 o hd;dsimp[d] at *;omega
   have a8:C.cycleOf ⟨0,by clear*- hd;dsimp[d];omega⟩=C:=by apply Equiv.ext;intro i;exact (e i).cycleOf_apply
   have g5:C.IsCycle:=a8▸isCycle_cycleOf C f6;have g1:orderOf C=d:=by rw[g5.orderOf,<- a8,<- Z9 f6];exact o
   calc C^d=C^orderOf C:=cA (C^·) g1.symm
    _= 1:=pow_orderOf_eq_one C
  have d6:∀ x:Fin d,y'.SameCycle e0 x->y'.SameCycle e0 (C x):=by
   intro x hx
   have h5:((C^p)^k) x=C x:=by
    rw[<- pow_mul];have g4:=Nat.div_add_mod (p*k) d;have h1:C^(p*k)=C^(d*(p*k / d)+(p*k)%d):=by rw[g4]
    rw[h1,pow_add,pow_mul,c2,one_pow,one_mul,hk,pow_one]
   have d8:∀ t:ℕ,y'.SameCycle e0 (((C^p)^t) x):=by
    intro t;induction t with
    | zero=>exact hx
    | succ t iht=>rw[pow_succ',pM];exact hall _ iht
   rw[<- h5];exact d8 k
  have d5:∀ x:Fin d,y'.SameCycle e0 x:=by
   intro x;have f5:C.SameCycle e0 x:=(e e0).symm.trans (e x);obtain ⟨t,ht⟩:=f5.exists_nat_pow_eq;rw[<- ht];clear ht x f5;induction t with
   | zero=>exact sR y' e0
   | succ t iht=>rw[pow_succ',pM];exact d6 _ iht
  have b4:Z0 y' e0=Finset.univ:=by ext x;simp[Z1,d5 x]
  have g8:oL y' e0=d:=by unfold oL;rw[b4];simp
  omega
 obtain ⟨i,c5,e5⟩:=b9;let j:=(C^p) i;have r:¬ y'.SameCycle i j:=λ h=>e5 (c5.trans h);have b8:oL y' i=u1-u2:=by rw[<- oLsc c5,d2]
 have e3:oL y' j=u2:=by
  have w:=fcSm y' r;rw[b8,hy'] at w
  have e2:oL y' j∈({u2,u2}:MN):=by
   have h2:oL y' j∈({u2,u2}+{u1-u2+oL y' j}:MN):=by
    have w':(fC (swap i j*y')+{oL y' j})+{u1-u2} =
      ({u2,u2}+{u1-u2+oL y' j})+{u1-u2}:=by
     have e1:({u1-u2,oL y' j}:MN)={u1-u2}+{oL y' j}:=rfl;have d9:b'={u1-u2}+{u2,u2}:=rfl;rw[e1,d9] at w
     calc (fC (swap i j*y')+{oL y' j})+{u1-u2}
      = fC (swap i j*y')+({u1-u2}+{oL y' j}):=by abel
      _= {u1-u2}+{u2,u2}+{u1-u2+oL y' j}:=w
      _= ({u2,u2}+{u1-u2+oL y' j})+{u1-u2}:=by abel
    have w'':=aC w';rw[<- w''];simp
   simp only[mMa,mem_singleton] at h2;rcases h2 with h2 | h2
   · exact h2
   · omega
  simp only[iC,mem_cons,mem_singleton] at e2;rcases e2 with h | h <;> exact h
 let y:Perm (Fin d):=swap i j*y';let x:Perm (Fin d):=(y*z)⁻¹
 have V3:fC y={u1,u2}:=by
  have w:=fcSm y' r;rw[b8,e3,hy'] at w;have f8:u1-u2+u2=u1:=by omega
  rw[f8] at w
  have h2:fC y+({u1-u2}+{u2})={u1,u2}+({u1-u2}+{u2}):=by
   have e1:({u1-u2,u2}:MN)={u1-u2}+{u2}:=rfl;have d9:b'={u1-u2}+{u2}+{u2}:=by simp[b']
   have h6:({u1,u2}:MN)={u1}+{u2}:=rfl;rw[e1,d9] at w;rw[h6]
   calc fC y+({u1-u2}+{u2})={u1-u2}+{u2}+{u2}+{u1}:=w
    _= {u1}+{u2}+({u1-u2}+{u2}):=by abel
  exact aC h2
 have b6:y*z=swap i j*C:=by simp[y,C,mul_assoc]
 have a6:oL C i=d:=by rw[<- oLsc (e i),o]
 have e4:i≠j:=λ h=>r (h▸sR y' i)
 obtain ⟨m,h7,f3,c4,c3,g0,f9,a7,b2,a9⟩ :=
  Z20 C (scNp rfl:C.SameCycle i j) e4
 have d0:m=p:=by
  have f1:p< oL C i:=by rw[a6];clear*- hq;dsimp[d];omega
  rcases lt_trichotomy m p with b7 | e6 | c6
  ·
   have b5:(C^(p-m)) i=i:=by
    have h1:(C^m) ((C^(p-m)) i)=(C^m) i:=by rw[<- pM,<- pow_add,aCm,nS (le_of_lt b7),c4]
    exact (C^m).injective h1
   have:=(c3 (p-m) (by clear*- b7 f1;omega)).mp b5;clear*- this b7;omega
  · exact e6
  ·
   have b5:(C^(m-p)) i=i:=by
    have h1:(C^p) ((C^(m-p)) i)=(C^p) i:=by rw[<- pM,<- pow_add,aCm,nS (le_of_lt c6)];exact c4
    exact (C^p).injective h1
   have:=(c3 (m-p) (by clear*- c6 f3;omega)).mp b5;clear*- this c6;omega
 rw[d0] at b2 a9
 have f0:fC x={p,q}:=by
  rw[show x=(y*z)⁻¹ from rfl,Z13,b6];have a2:=fcSm (swap i j*C) a7;have v:swap i j*(swap i j*C)=C:=by simp[<- mul_assoc]
  rw[v,b2,a9,a6,show d-p=q from by clear*-;dsimp[d];omega,show p+q=d from rfl] at a2
  rw[Z46 (by clear*- hd;dsimp[d];omega) C o] at a2;have h2:fC (swap i j*C)+{d}={p,q}+{d}:=by simpa[aCm] using a2.symm
  exact aC h2
 have h3:Transitive x y z:=by
  apply Z36 i j
  ·
   intro u;rw[b6];have c7:C.SameCycle i u:=(e i).symm.trans (e u);have v:C=swap i j*(swap i j*C):=by simp[<- mul_assoc]
   rw[v] at c7;exact (scSm (swap i j*C) a7 u).mp c7
  ·
   let G:=Subgroup.closure ({x,y,z}:Set (Perm (Fin d)));have h0:y∈G:=Subgroup.subset_closure (by simp);have d7:y.SameCycle i j:=by change (swap i j*y').SameCycle i j;exact (scSm y' r j).mpr (Or.inr (sR y' j))
   obtain ⟨k,hk⟩:=d7.exists_nat_pow_eq;exact ⟨y^k,G.pow_mem h0 k,hk⟩
 exact ⟨x,y,z,f0,V3,hz,by simp[x],h3⟩
lemma Z50 {d c k:ℕ} (p:Perm (Fin d)) (o:0< c) (s:∀ x:Fin d,oL p x=c) (r:c*k=d):fC p=R k c:=by
 classical
 have q:∀ m∈fC p,m=c:=by intro m hm;obtain ⟨x,hx⟩:=Z41 p hm;rw[<- hx,s x]
 have j:fC p=R (fC p).card c :=
  eq_replicate.mpr ⟨rfl,q⟩
 have i:(fC p).sum=d:=Z11 p;rw[j,mSr,sM] at i
 have e:(fC p).card=k :=
  Nat.eq_of_mul_eq_mul_right o (by rw[i,<- r,mC])
 rw[j,e]
structure Z51 (ℓ:ℕ) where
 y:Perm (Fin (2*ℓ))
 z:Perm (Fin (2*ℓ))
 wP:Fin ℓ->Fin (2*ℓ)
 wQ:Fin ℓ->Fin (2*ℓ)
 V3:fC y=R ℓ 2
 V4:fC z=R ℓ 2
 Qp:fC (y*z)={ℓ,ℓ}
 Qq:∀(hℓ:0< ℓ),¬ (y*z).SameCycle (wP ⟨0,hℓ⟩) (wQ ⟨0,hℓ⟩)
 Qf:∀(hℓ:0< ℓ) (x:Fin (2*ℓ)),
  (y*z).SameCycle (wP ⟨0,hℓ⟩) x\/(y*z).SameCycle (wQ ⟨0,hℓ⟩) x
 Qr:∀(hℓ:0< ℓ),oL (y*z) (wP ⟨0,hℓ⟩)=ℓ
 Qs:∀(hℓ:0< ℓ),oL (y*z) (wQ ⟨0,hℓ⟩)=ℓ
 Q3:∀(hℓ:0< ℓ) (k:Fin ℓ),(y*z).SameCycle (wP ⟨0,hℓ⟩) (wP k)
 Q4:∀(hℓ:0< ℓ) (k:Fin ℓ),(y*z).SameCycle (wQ ⟨0,hℓ⟩) (wQ k)
 Q5:∀ k:Fin ℓ,y.SameCycle (wP k) (wQ k)
 Qg:∀ k:Fin ℓ,oL y (wP k)=2
 Q6:∀ i j:Fin ℓ,i≠j->¬ y.SameCycle (wP i) (wP j)
 Qh:∀ k:Fin ℓ,oL z (wP k)=2
 Q7:∀(hℓ:0< ℓ) (k:Fin ℓ),
  z.SameCycle (wP k) (wQ ⟨(k.1+1)%ℓ,Nat.mod_lt _ hℓ⟩)
 Q8:∀ i j:Fin ℓ,i≠j->¬ z.SameCycle (wP i) (wP j)
 Qt:∀(h2:2<=ℓ),(y*z) (wP ⟨0,by omega⟩)=wP ⟨1,by omega⟩
 Qu:∀(h2:2<=ℓ),(y*z) (wQ ⟨1,by omega⟩)=wQ ⟨0,by omega⟩
private lemma Z52 {d:ℕ} {p:Perm (Fin d)} (e:∀ x,p (p x)=x) (n:ℕ) (x:Fin d):(p^n) x=x\/(p^n) x=p x:=by
 induction n with
 | zero=>left;simp
 | succ n ih =>
  rw[pow_succ',pM];rcases ih with h | h
  · right;rw[h]
  · left;rw[h,e]
private lemma Z53 {d:ℕ} {p:Perm (Fin d)} (o:∀ x,p (p x)=x) (j:∀ x,p x≠x) (x:Fin d):oL p x=2:=by
 have e:Z0 p x={x,p x}:=by
  ext u;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
  · intro i;obtain ⟨n,rfl⟩:=i.exists_nat_pow_eq;exact Z52 o n x
  ·
   rintro (rfl | rfl)
   · exact Equiv.Perm.SameCycle.rfl
   · exact scNp (k:=1) (by simp)
 unfold oL;rw[e,card_pair (j x).symm]
def Z54 (l:ℕ) (hℓ:0< l):Z51 l:=by
 classical
 let wP:Fin l->Fin (2*l):=λ k=>⟨k.1,by have:=k.2;clear*- this;omega⟩
 let wQ:Fin l->Fin (2*l):=λ k=>⟨l+k.1,by have:=k.2;clear*- this;omega⟩
 let yf:Fin (2*l)->Fin (2*l):=λ x =>
  if h:x.1< l then ⟨l+x.1,by clear*- h;omega⟩ else ⟨x.1-l,by have:=x.2;clear*- h this;omega⟩
 have s:∀ x,yf (yf x)=x:=by
  intro x;simp only[yf];have hx:=x.2;split_ifs with e h2 h3
  · dsimp at h2;clear*- e h2;omega
  · ext;dsimp;clear*- e;omega
  · ext;dsimp;clear*- e hx;omega
  · dsimp at h3;clear*- e h3 hx;omega
 let y:Perm (Fin (2*l)):=⟨yf,yf,s,s⟩
 let zf:Fin (2*l)->Fin (2*l):=λ x =>
  if h:x.1< l then ⟨l+(x.1+1)%l,by have:=Nat.mod_lt (x.1+1) hℓ;clear*- this;omega⟩
  else ⟨(x.1-l+(l-1))%l,by have:=Nat.mod_lt (x.1-l+(l-1)) hℓ;clear*- this;omega⟩
 have r:∀ x,zf (zf x)=x:=by
  intro x;simp only[zf];have hx:=x.2;split_ifs with e h2 h3
  · dsimp at h2;have:=Nat.mod_lt (x.1+1) hℓ;clear*- h2 this;omega
  ·
   ext;dsimp
   have c7:l+(x.1+1)%l-l=(x.1+1)%l:=by clear*-;omega
   rw[c7,Nat.mod_add_mod];have b7:x.1+1+(l-1)=x.1+l:=by clear*- hℓ;omega
   rw[b7,Nat.add_mod_right,Nat.mod_eq_of_lt e]
  ·
   ext;dsimp
   have d0:x.1-l< l:=by clear*- e hx;omega
   rw[Nat.mod_add_mod];have b7:x.1-l+(l-1)+1=(x.1-l)+l:=by clear*- hℓ;omega
   rw[b7,Nat.add_mod_right,Nat.mod_eq_of_lt d0];clear*- e;omega
  · dsimp at h3;have:=Nat.mod_lt (x.1-l+(l-1)) hℓ;clear*- h3 this;omega
 let z:Perm (Fin (2*l)):=⟨zf,zf,r,r⟩;have a9:∀ k:Fin l,y (wP k)=wQ k:=by intro k;ext;show (yf (wP k)).1=(wQ k).1;simp[yf,wP,wQ,k.2]
 have c5:∀ k:Fin l,y (wQ k)=wP k:=by intro k;ext;show (yf (wQ k)).1=(wP k).1;simp[yf,wP,wQ]
 have a8:∀ k:Fin l,z (wP k)=wQ ⟨(k.1+1)%l,Nat.mod_lt _ hℓ⟩:=by intro k;ext;show (zf (wP k)).1=_;simp[zf,wP,wQ,k.2]
 have c3:∀ k:Fin l,z (wQ k)=wP ⟨(k.1+(l-1))%l,Nat.mod_lt _ hℓ⟩:=by intro k;ext;show (zf (wQ k)).1=_;simp[zf,wP,wQ]
 have b5:∀ k:Fin l,(y*z) (wP k)=wP ⟨(k.1+1)%l,Nat.mod_lt _ hℓ⟩:=by intro k;rw[pM,a8,c5]
 have b4:∀ k:Fin l,(y*z) (wQ k)=wQ ⟨(k.1+(l-1))%l,Nat.mod_lt _ hℓ⟩:=by intro k;rw[pM,c3,a9]
 have w:∀(n:ℕ) (k:Fin l),
   ((y*z)^n) (wP k)=wP ⟨(k.1+n)%l,Nat.mod_lt _ hℓ⟩:=by
  intro n;induction n with
  | zero=>intro k;simp[Nat.mod_eq_of_lt k.2]
  | succ n ih =>
   intro k;rw[pow_succ',pM,ih,b5];congr 1;ext;dsimp;rw[Nat.mod_add_mod,aA]
 have v:∀(n:ℕ) (k:Fin l),
   ((y*z)^n) (wQ k)=wQ ⟨(k.1+n*(l-1))%l,Nat.mod_lt _ hℓ⟩:=by
  intro n;induction n with
  | zero=>intro k;simp[Nat.mod_eq_of_lt k.2]
  | succ n ih =>
   intro k;rw[pow_succ',pM,ih,b4];congr 1;ext;dsimp;rw[Nat.mod_add_mod,aA];congr 2;ring
 have c6:∀ x:Fin (2*l),y x≠x:=λ x h=>by
  simp only[y,yf,Equiv.coe_fn_mk] at h;split_ifs at h with e
  · have:=cA Fin.val h;dsimp at this;clear*- this hℓ;omega
  · have:=cA Fin.val h;dsimp at this;clear*- this e hℓ;omega
 have c4:∀ x:Fin (2*l),z x≠x:=λ x h=>by
  simp only[z,zf,Equiv.coe_fn_mk] at h;split_ifs at h with e
  · have:=cA Fin.val h;dsimp at this;clear*- this e;omega
  · have:=cA Fin.val h;dsimp at this;have hm:=Nat.mod_lt (x.1-l+(l-1)) hℓ;clear*- this e hm;omega
 have a7:∀ x:Fin (2*l),oL y x=2:=Z53 s c6;have a6:∀ x:Fin (2*l),oL z x=2:=Z53 r c4
 have o:Z0 (y*z) (wP ⟨0,hℓ⟩)=Finset.univ.image wP:=by
  ext u;simp only[Z1,mem_image,fMu,true_and];constructor
  · intro a2;obtain ⟨n,q⟩:=a2.exists_nat_pow_eq;rw[w] at q;exact ⟨⟨(0+n)%l,Nat.mod_lt _ hℓ⟩,q⟩
  ·
   rintro ⟨k,rfl⟩
   exact scNp (k:=k.1) (by rw[w];simp[Nat.mod_eq_of_lt k.2])
 have t:Z0 (y*z) (wQ ⟨0,hℓ⟩)=Finset.univ.image wQ:=by
  ext u;simp only[Z1,mem_image,fMu,true_and];constructor
  · intro a2;obtain ⟨n,q⟩:=a2.exists_nat_pow_eq;rw[v] at q;exact ⟨⟨(0+n*(l-1))%l,Nat.mod_lt _ hℓ⟩,q⟩
  ·
   rintro ⟨k,rfl⟩
   have q:((y*z)^(l-k.1)) (wQ ⟨0,hℓ⟩)=wQ k:=by
    rw[v];congr 1;ext;dsimp;have hk:=k.2
    have e:(l-k.1)*(l-1)=(l-k.1-1)*l+k.1:=by
     zify [show k.1<=l by clear*- hk;omega,show 1<=l by clear*- hℓ;omega,
      show 1<=l-k.1 by clear*- hk;omega];ring
    rw[zA,e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt k.2]
   exact scNp q
 have a4:Function.Injective wP:=λ a b h=>by have hv:(wP a).1=(wP b).1:=cA Fin.val h;exact Fin.ext hv
 have c0:Function.Injective wQ:=λ a b h=>by have:=cA Fin.val h;dsimp[wQ] at this;exact Fin.ext (by clear*- this;omega)
 have b9:oL (y*z) (wP ⟨0,hℓ⟩)=l:=by unfold oL;rw[o,card_image_of_injective _ a4,card_fin]
 have b8:oL (y*z) (wQ ⟨0,hℓ⟩)=l:=by unfold oL;rw[t,card_image_of_injective _ c0,card_fin]
 have b6:∀ x:Fin (2*l),
   (y*z).SameCycle (wP ⟨0,hℓ⟩) x\/(y*z).SameCycle (wQ ⟨0,hℓ⟩) x:=by
  intro x;by_cases hx:x.1< l
  ·
   left;have b2:x=wP ⟨x.1,hx⟩:=by ext;rfl
   rw[b2,<- Z1,o];exact mI wP (fMu _)
  ·
   right;have c9:=x.2;have b2:x=wQ ⟨x.1-l,by clear*- hx c9;omega⟩:=by ext;dsimp[wQ];clear*- hx;omega
   rw[b2,<- Z1,t];exact mI wQ (fMu _)
 have a5:∀ x:Fin (2*l),oL (y*z) x=l:=by
  intro x;rcases b6 x with e | h2
  · rw[<- oLsc e,b9]
  · rw[<- oLsc h2,b8]
 exact
  {
   y:=y
   z:=z
   wP:=wP
   wQ:=wQ
   V3:=Z50 y (by decide) a7 (by ring)
   V4:=Z50 z (by decide) a6 (by ring)
   Qp:=by have c8:=Z50 (k:=2) (y*z) hℓ a5 (by ring);rw[c8];rfl
   Qq:=by
    intro _ a2;have c1:wQ ⟨0,hℓ⟩∈Z0 (y*z) (wP ⟨0,hℓ⟩):=Z1.mpr a2;rw[o] at c1;rcases mem_image.mp c1 with ⟨k,_,hk⟩
    have e:=cA Fin.val hk;dsimp[wP,wQ] at e;have d1:=k.2;clear*- e d1;omega
   Qf:=λ _=>b6
   Qr:=λ _=>b9
   Qs:=λ _=>b8
   Q3:=λ _ k=>by rw[<- Z1,o];exact mI wP (fMu k)
   Q4:=λ _ k=>by rw[<- Z1,t];exact mI wQ (fMu k)
   Q5:=λ k=>scNp (k:=1) (by simp[a9])
   Qg:=λ k=>a7 (wP k)
   Q6:=by
    intro i j c2 a2;obtain ⟨n,q⟩:=a2.exists_nat_pow_eq;rcases Z52 (p:=y) s n (wP i) with h | h
    · rw[h] at q;exact c2 (a4 q)
    · rw[h,a9] at q;have e:=cA Fin.val q;dsimp[wP,wQ] at e;have hj:=j.2;clear*- e hj;omega
   Qh:=λ k=>a6 (wP k)
   Q7:=λ _ k=>scNp (k:=1) (by simp[a8])
   Q8:=by
    intro i j c2 a2;obtain ⟨n,q⟩:=a2.exists_nat_pow_eq;rcases Z52 (p:=z) r n (wP i) with h | h
    · rw[h] at q;exact c2 (a4 q)
    · rw[h,a8] at q;have e:=cA Fin.val q;dsimp[wP,wQ] at e;have hj:=j.2;clear*- e hj;omega
   Qt:=by intro h2;rw[b5];congr 1;ext;dsimp;exact Nat.mod_eq_of_lt (by clear*- h2;omega)
   Qu:=by
    intro h2;rw[b4];congr 1;ext;dsimp;have:1+(l-1)=l:=by clear*- h2;omega
    rw[this,Nat.mod_self] }
structure Z55 (ℓ:ℕ) (ia0 ia1 ib0 ib1:Fin ℓ) where
 d:ℕ
 y:Perm (Fin d)
 z:Perm (Fin d)
 Qv:Fin d
 other:Fin d
 V5:Fin ℓ->Fin d
 V6:Fin ℓ->Fin d
 Jw:Fin ℓ->Fin d
 Jx:Fin ℓ->Fin d
 Jy:List (Fin d)
 V7:List (Fin d)
 V8:List (Fin d)
 V9:List (Fin d)
 a0:Fin d
 a1:Fin d
 b0:Fin d
 b1:Fin d
 Qq:¬ (y*z).SameCycle Qv other
 Qf:∀ x:Fin d,(y*z).SameCycle Qv x\/(y*z).SameCycle other x
 Jn:∀ k,(y*z).SameCycle Qv (V5 k)
 Jo:∀ k,(y*z).SameCycle Qv (V6 k)
 J2:∀ k,(y*z).SameCycle other (Jw k)
 J3:∀ k,(y*z).SameCycle other (Jx k)
 J4:∀ v∈Jy,(y*z).SameCycle other v
 Jp:∀ v∈V7,(y*z).SameCycle Qv v
 Jq:∀ u∈V8,(y*z).SameCycle Qv u
 Jr:∀ v∈V9,(y*z).SameCycle Qv v
 Qi:∀ k,y.SameCycle (V5 k) (Jw k)
 Qj:∀ k,z.SameCycle (V6 k) (Jx k)
 Jg:∀ i j,i≠j->¬ y.SameCycle (V5 i) (V5 j)
 Jh:∀ i j,i≠j->¬ z.SameCycle (V6 i) (V6 j)
 Js:∀ v∈V7,oL y v=1
 Jt:∀ u∈V8,oL z u=1
 Ju:(V9 ++ V7).Pairwise (λ u v=>¬ y.SameCycle u v)
 Jb:∀ v∈V9 ++ V7,∀ k,¬ y.SameCycle v (V5 k)
 J8:∀ v∈V9 ++ V7,∀ u∈Jy,¬ y.SameCycle v u
 J1:Jy.Pairwise (λ u v=>¬ y.SameCycle u v)
 J0:∀ u∈Jy,∀ k,¬ y.SameCycle u (V5 k)
 Ji:V8.Pairwise (λ u v=>¬ z.SameCycle u v)
 J9:∀ u∈V8,∀ k,¬ z.SameCycle u (V6 k)
 Q9:(y*z).SameCycle Qv a0
 Qa:(y*z).SameCycle other b0
 Jc:∀ v∈V7,v≠a1
 Jd:∀ u∈V8,u≠a0
 Qk:a0=V5 ia0
 Ql:a1=V5 ia1
 Qm:b0=Jw ib0
 Qn:b1=Jw ib1
 Jv:∀(h2:2<=ℓ),V6 ⟨0,by omega⟩=a0
 J5:∀(h2:2<=ℓ),Jx ⟨0,by omega⟩=b0
def Z55.stepLeafZ {l:ℕ} {c1 c0 b9 b8:Fin l} (S:Z55 l c1 c0 b9 b8) (e:Fin S.d) (b7:(S.y*S.z).SameCycle S.Qv e) (a6:∀ u∈S.V8,¬ S.z.SameCycle e u):Z55 l c1 c0 b9 b8:=by
 classical
 let L:=Z39 S.y S.z e;have r:=L.2.2.2.2.2.2.1;have a2:=L.2.2.2.2.2.2.2.1;have a4:=L.2.2.2.2.2.2.2.2.1;have o:=L.2.2.2.2.2.2.2.2.2.2.2.2.1;have a7:=L.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have a8:=L.2.2.2.2.1;have a9:=L.2.2.2.2.2.1;have a5:=L.2.2.2.2.2.2.2.2.2.2.2.1
 have w :
   (Z24 S.y*(Z24 S.z*swap e.castSucc (Fin.last S.d))).SameCycle
    S.Qv.castSucc (Fin.last S.d) :=
  ((o S.Qv e).mpr b7).trans a7
 refine
  {
   d:=S.d+1
   y:=Z24 S.y
   z:=Z24 S.z*swap e.castSucc (Fin.last S.d)
   Qv:=S.Qv.castSucc
   other:=S.other.castSucc
   V5:=λ k=>(S.V5 k).castSucc
   V6:=λ k=>(S.V6 k).castSucc
   Jw:=λ k=>(S.Jw k).castSucc
   Jx:=λ k=>(S.Jx k).castSucc
   Jy:=S.Jy.map Fin.castSucc
   V7:=Fin.last S.d :: S.V7.map Fin.castSucc
   V8:=S.V8.map Fin.castSucc
   V9:=S.V9.map Fin.castSucc
   a0:=S.a0.castSucc
   a1:=S.a1.castSucc
   b0:=S.b0.castSucc
   b1:=S.b1.castSucc
   Qq:=λ h=>S.Qq ((o S.Qv S.other).mp h)
   Qf:=λ x=>by
    refine Fin.lastCases ?_ ?_ x
    · exact Or.inl w
    ·
     intro i;rcases S.Qf i with h1 | h2
     · exact Or.inl ((o S.Qv i).mpr h1)
     · exact Or.inr ((o S.other i).mpr h2)
   Jn:=λ k=>(o _ _).mpr (S.Jn k)
   Jo:=λ k=>(o _ _).mpr (S.Jo k)
   J2:=λ k=>(o _ _).mpr (S.J2 k)
   J3:=λ k=>(o _ _).mpr (S.J3 k)
   J4:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact (o _ _).mpr (S.J4 v0 q)
   Jp:=by
    intro v hv;rcases lC.mp hv with rfl | hv'
    · exact w
    ·
     rcases lM.mp hv' with ⟨v0,q,rfl⟩
     exact (o _ _).mpr (S.Jp v0 q)
   Jq:=by
    intro u hu;rcases lM.mp hu with ⟨u0,t,rfl⟩
    exact (o _ _).mpr (S.Jq u0 t)
   Jr:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact (o _ _).mpr (S.Jr v0 q)
   Qi:=λ k=>(r _ _).mpr (S.Qi k)
   Qj:=λ k=>(a4 _ _).mpr (S.Qj k)
   Jg:=λ i j b6 h=>S.Jg i j b6 ((r _ _).mp h)
   Jh:=λ i j b6 h=>S.Jh i j b6 ((a4 _ _).mp h)
   Js:=by
    intro v hv;rcases lC.mp hv with rfl | hv'
    · exact a8
    ·
     rcases lM.mp hv' with ⟨v0,q,rfl⟩
     rw[a9 v0];exact S.Js v0 q
   Jt:=by
    intro u hu;rcases lM.mp hu with ⟨u0,t,rfl⟩
    rw[a5 u0 (a6 u0 t)];exact S.Jt u0 t
   Ju:=by
    rw[pairwise_append];have b2:=pairwise_append.mp S.Ju;refine ⟨?_,?_,?_⟩
    · exact (pairwise_map.mpr (b2.1.imp (λ h h'=>h ((r _ _).mp h'))))
    ·
     rw[pW];refine ⟨?_,pairwise_map.mpr (b2.2.1.imp (λ h h'=>h ((r _ _).mp h')))⟩;intro v hv s;rcases lM.mp hv with ⟨v0,_,rfl⟩
     exact a2 v0 s.symm
    ·
     intro u hu v hv s;rcases lM.mp hu with ⟨u0,t,rfl⟩
     rcases lC.mp hv with rfl | hv'
     · exact a2 u0 s
     ·
      rcases lM.mp hv' with ⟨v0,q,rfl⟩
      exact b2.2.2 u0 t v0 q ((r _ _).mp s)
   Jb:=by
    intro v hv k s;rcases mem_append.mp hv with b5 | b4
    ·
     rcases lM.mp b5 with ⟨v0,q,rfl⟩
     exact S.Jb v0 (mem_append_left _ q) k ((r _ _).mp s)
    ·
     rcases lC.mp b4 with rfl | hv'
     · exact a2 (S.V5 k) s.symm
     ·
      rcases lM.mp hv' with ⟨v0,q,rfl⟩
      exact S.Jb v0 (mem_append_right _ q) k ((r _ _).mp s)
   J8:=by
    intro v hv u hu s;rcases lM.mp hu with ⟨u0,t,rfl⟩
    rcases mem_append.mp hv with b5 | b4
    ·
     rcases lM.mp b5 with ⟨v0,q,rfl⟩
     exact S.J8 v0 (mem_append_left _ q) u0 t ((r _ _).mp s)
    ·
     rcases lC.mp b4 with rfl | hv'
     · exact a2 u0 s.symm
     ·
      rcases lM.mp hv' with ⟨v0,q,rfl⟩
      exact S.J8 v0 (mem_append_right _ q) u0 t ((r _ _).mp s)
   J1 :=
    pairwise_map.mpr (S.J1.imp (λ h h'=>h ((r _ _).mp h')))
   J0:=by
    intro u hu k s;rcases lM.mp hu with ⟨u0,t,rfl⟩
    exact S.J0 u0 t k ((r _ _).mp s)
   Ji :=
    pairwise_map.mpr (S.Ji.imp (λ h h'=>h ((a4 _ _).mp h')))
   J9:=by
    intro u hu k s;rcases lM.mp hu with ⟨u0,t,rfl⟩
    exact S.J9 u0 t k ((a4 _ _).mp s)
   Q9:=(o _ _).mpr S.Q9
   Qa:=(o _ _).mpr S.Qa
   Jc:=by
    intro v hv;rcases lC.mp hv with rfl | hv'
    · exact (Fin.castSucc_ne_last S.a1).symm
    ·
     rcases lM.mp hv' with ⟨v0,q,rfl⟩
     intro h;exact S.Jc v0 q (cI _ h)
   Jd:=by
    intro u hu;rcases lM.mp hu with ⟨u0,t,rfl⟩
    intro h;exact S.Jd u0 t (cI _ h)
   Qk:=cA Fin.castSucc S.Qk
   Ql:=cA Fin.castSucc S.Ql
   Qm:=cA Fin.castSucc S.Qm
   Qn:=cA Fin.castSucc S.Qn
   Jv:=λ h2=>cA Fin.castSucc (S.Jv h2)
   J5:=λ h2=>cA Fin.castSucc (S.J5 h2) }
lemma Z55.stepLeafZ_props {l:ℕ} {a4 a2 w v:Fin l} (S:Z55 l a4 a2 w v) (e:Fin S.d)
  (j:(S.y*S.z).SameCycle S.Qv e)
  (o:∀ u∈S.V8,¬ S.z.SameCycle e u) :
  let S':=S.stepLeafZ e j o;
  fC S'.y=fC S.y+{1} /\
  fC S'.z+{oL S.z e}=fC S.z+{oL S.z e+1} /\
  oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+1 /\
  oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other /\
  (∀ i:Fin S.d,oL S'.y i.castSucc=oL S.y i) /\
  oL S'.z e.castSucc=oL S.z e+1 /\
  (∀ i:Fin S.d,¬ S.z.SameCycle e i->oL S'.z i.castSucc=oL S.z i) /\
  (e≠S.a0->(S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1) /\
  ((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1):=by
 classical
 have L:=Z39 S.y S.z e
 have q:oL (S.y*S.z) e=oL (S.y*S.z) S.Qv :=
  (oLsc j).symm
 have r:¬ (S.y*S.z).SameCycle e S.other:=λ h =>
  S.Qq (j.trans h)
 have s:S.b0≠e:=by intro h;exact S.Qq (j.trans (h▸S.Qa.symm))
 refine ⟨L.1,L.2.1,?_,?_,L.2.2.2.2.2.1,L.2.2.2.2.2.2.2.2.2.2.1,L.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_⟩
 ·
  have a5:=(L.2.2.2.2.2.2.2.2.2.2.2.2.1 S.Qv e).mpr j;change oL (Z24 S.y*(Z24 S.z*swap e.castSucc (Fin.last S.d))) S.Qv.castSucc=_
  rw[oLsc a5,L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,q]
 · exact L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 S.other r
 · intro a6 t;change (Z24 S.y*(Z24 S.z*swap e.castSucc (Fin.last S.d))) S.a0.castSucc=S.a1.castSucc;rw[L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S.a0 a6.symm,t]
 · intro t;change (Z24 S.y*(Z24 S.z*swap e.castSucc (Fin.last S.d))) S.b0.castSucc=S.b1.castSucc;rw[L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S.b0 s,t]
def Z55.stepLeafY {l:ℕ} {b8 b7 b6 b5:Fin l} (S:Z55 l b8 b7 b6 b5) (e:Fin S.d) (b4:(S.y*S.z).SameCycle S.Qv e) (a5:∀ v∈S.V7,¬ S.y.SameCycle e v):Z55 l b8 b7 b6 b5:=by
 classical
 let L:=Z40 S.y S.z e;have a2:=L.2.2.2.2.2.2.1;have a9:=L.2.2.2.2.2.2.2.1;have s:=L.2.2.2.2.2.2.2.2.1;have o:=L.2.2.2.2.2.2.2.2.2.2.2.2.1;have a6:=L.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have a7:=L.2.2.2.2.1;have a8:=L.2.2.2.2.2.1;have a4:=L.2.2.2.2.2.2.2.2.2.2.2.1
 have r :
   (swap e.castSucc (Fin.last S.d)*Z24 S.y*Z24 S.z).SameCycle
    S.Qv.castSucc (Fin.last S.d) :=
  ((o S.Qv e).mpr b4).trans a6
 refine
  {
   d:=S.d+1
   y:=swap e.castSucc (Fin.last S.d)*Z24 S.y
   z:=Z24 S.z
   Qv:=S.Qv.castSucc
   other:=S.other.castSucc
   V5:=λ k=>(S.V5 k).castSucc
   V6:=λ k=>(S.V6 k).castSucc
   Jw:=λ k=>(S.Jw k).castSucc
   Jx:=λ k=>(S.Jx k).castSucc
   Jy:=S.Jy.map Fin.castSucc
   V7:=S.V7.map Fin.castSucc
   V8:=Fin.last S.d :: S.V8.map Fin.castSucc
   V9:=S.V9.map Fin.castSucc
   a0:=S.a0.castSucc
   a1:=S.a1.castSucc
   b0:=S.b0.castSucc
   b1:=S.b1.castSucc
   Qq:=λ h=>S.Qq ((o S.Qv S.other).mp h)
   Qf:=λ x=>by
    refine Fin.lastCases ?_ ?_ x
    · exact Or.inl r
    ·
     intro i;rcases S.Qf i with h1 | h2
     · exact Or.inl ((o S.Qv i).mpr h1)
     · exact Or.inr ((o S.other i).mpr h2)
   Jn:=λ k=>(o _ _).mpr (S.Jn k)
   Jo:=λ k=>(o _ _).mpr (S.Jo k)
   J2:=λ k=>(o _ _).mpr (S.J2 k)
   J3:=λ k=>(o _ _).mpr (S.J3 k)
   J4:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact (o _ _).mpr (S.J4 v0 q)
   Jp:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact (o _ _).mpr (S.Jp v0 q)
   Jq:=by
    intro u hu;rcases lC.mp hu with rfl | hu'
    · exact r
    ·
     rcases lM.mp hu' with ⟨u0,t,rfl⟩
     exact (o _ _).mpr (S.Jq u0 t)
   Jr:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact (o _ _).mpr (S.Jr v0 q)
   Qi:=λ k=>(s _ _).mpr (S.Qi k)
   Qj:=λ k=>(a2 _ _).mpr (S.Qj k)
   Jg:=λ i j b2 h=>S.Jg i j b2 ((s _ _).mp h)
   Jh:=λ i j b2 h=>S.Jh i j b2 ((a2 _ _).mp h)
   Js:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    rw[a4 v0 (a5 v0 q)];exact S.Js v0 q
   Jt:=by
    intro u hu;rcases lC.mp hu with rfl | hu'
    · exact a7
    ·
     rcases lM.mp hu' with ⟨u0,t,rfl⟩
     rw[a8 u0];exact S.Jt u0 t
   Ju:=by rw[<- map_append];exact pairwise_map.mpr (S.Ju.imp (λ h h'=>h ((s _ _).mp h')))
   Jb:=by
    intro v hv k w;rw[<- map_append] at hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    exact S.Jb v0 q k ((s _ _).mp w)
   J8:=by
    intro v hv u hu w;rw[<- map_append] at hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    rcases lM.mp hu with ⟨u0,t,rfl⟩
    exact S.J8 v0 q u0 t ((s _ _).mp w)
   J1 :=
    pairwise_map.mpr (S.J1.imp (λ h h'=>h ((s _ _).mp h')))
   J0:=by
    intro u hu k w;rcases lM.mp hu with ⟨u0,t,rfl⟩
    exact S.J0 u0 t k ((s _ _).mp w)
   Ji:=by
    rw[pW];refine ⟨?_,pairwise_map.mpr (S.Ji.imp (λ h h'=>h ((a2 _ _).mp h')))⟩;intro u hu w;rcases lM.mp hu with ⟨u0,_,rfl⟩
    exact a9 u0 w.symm
   J9:=by
    intro u hu k w;rcases lC.mp hu with rfl | hu'
    · exact a9 (S.V6 k) w.symm
    ·
     rcases lM.mp hu' with ⟨u0,t,rfl⟩
     exact S.J9 u0 t k ((a2 _ _).mp w)
   Q9:=(o _ _).mpr S.Q9
   Qa:=(o _ _).mpr S.Qa
   Jc:=by
    intro v hv;rcases lM.mp hv with ⟨v0,q,rfl⟩
    intro h;exact S.Jc v0 q (cI _ h)
   Jd:=by
    intro u hu;rcases lC.mp hu with rfl | hu'
    · exact (Fin.castSucc_ne_last S.a0).symm
    ·
     rcases lM.mp hu' with ⟨u0,t,rfl⟩
     intro h;exact S.Jd u0 t (cI _ h)
   Qk:=cA Fin.castSucc S.Qk
   Ql:=cA Fin.castSucc S.Ql
   Qm:=cA Fin.castSucc S.Qm
   Qn:=cA Fin.castSucc S.Qn
   Jv:=λ h2=>cA Fin.castSucc (S.Jv h2)
   J5:=λ h2=>cA Fin.castSucc (S.J5 h2) }
lemma Z55.stepLeafY_props {l:ℕ} {a6 a5 a4 a2:Fin l} (S:Z55 l a6 a5 a4 a2) (e:Fin S.d)
  (j:(S.y*S.z).SameCycle S.Qv e)
  (o:∀ v∈S.V7,¬ S.y.SameCycle e v) :
  let S':=S.stepLeafY e j o;
  fC S'.z=fC S.z+{1} /\
  fC S'.y+{oL S.y e}=fC S.y+{oL S.y e+1} /\
  oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+1 /\
  oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other /\
  (∀ i:Fin S.d,oL S'.z i.castSucc=oL S.z i) /\
  oL S'.y e.castSucc=oL S.y e+1 /\
  (∀ i:Fin S.d,¬ S.y.SameCycle e i->oL S'.y i.castSucc=oL S.y i) /\
  (e≠S.a1->(S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1) /\
  ((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1):=by
 classical
 have L:=Z40 S.y S.z e
 have q:oL (S.y*S.z) e=oL (S.y*S.z) S.Qv :=
  (oLsc j).symm
 have r:¬ (S.y*S.z).SameCycle e S.other:=λ h =>
  S.Qq (j.trans h)
 have t:(S.y*S.z) S.b0≠e:=by
  intro h
  have u:(S.y*S.z).SameCycle S.other ((S.y*S.z) S.b0) :=
   S.Qa.trans (scNp (k:=1) (by simp))
  exact S.Qq (j.trans (h▸u.symm))
 refine ⟨L.1,L.2.1,?_,?_,L.2.2.2.2.2.1,L.2.2.2.2.2.2.2.2.2.2.1,L.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_⟩
 ·
  have u:=(L.2.2.2.2.2.2.2.2.2.2.2.2.1 S.Qv e).mpr j;change oL (swap e.castSucc (Fin.last S.d)*Z24 S.y*Z24 S.z) S.Qv.castSucc=_
  rw[oLsc u,L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,q]
 · exact L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 S.other r
 ·
  intro w s;change (swap e.castSucc (Fin.last S.d)*Z24 S.y*Z24 S.z) S.a0.castSucc=S.a1.castSucc;have w':(S.y*S.z) S.a0≠e:=by rw[s];exact w.symm
  rw[L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S.a0 w',s]
 · intro s;change (swap e.castSucc (Fin.last S.d)*Z24 S.y*Z24 S.z) S.b0.castSucc=S.b1.castSucc;rw[L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S.b0 t,s]
lemma Z56 {d:ℕ} (p:Perm (Fin (d+1))) (q:Perm (Fin d)) (L:List (Fin d)) (h:∀ v∈L,oL p v.castSucc=oL q v):(L.map Fin.castSucc).map (oL p)=L.map (oL q):=by rw[map_map];exact map_congr_left h
lemma Z57 {l:ℕ} {c0 b9 b8 b7:Fin l} (n:ℕ):∀(S:Z55 l c0 b9 b8 b7) (e:Fin S.d),(S.y*S.z).SameCycle S.Qv e->(∀ u∈S.V8,¬ S.z.SameCycle e u)->∃ S':Z55 l c0 b9 b8 b7,S'.d=S.d+n/\fC S'.y=fC S.y+R n 1/\fC S'.z+{oL S.z e}=fC S.z+{oL S.z e+n}/\oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+n/\oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other/\S'.V7.length=S.V7.length+n/\S'.V8.length=S.V8.length/\S'.V9.map (oL S'.y)=S.V9.map (oL S.y)/\S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y)/\(∀ k,oL S'.y (S'.V5 k)=oL S.y (S.V5 k))/\(∀ k,S.z.SameCycle e (S.V6 k)->oL S'.z (S'.V6 k)=oL S.z (S.V6 k)+n)/\(∀ k,¬ S.z.SameCycle e (S.V6 k)->oL S'.z (S'.V6 k)=oL S.z (S.V6 k))/\((n=0\/e≠S.a0)->(S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1)/\((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1)/\(∀ k,S'.V6 k=S'.a0↔S.V6 k=S.a0)/\(∀ k,S'.V5 k=S'.a1↔S.V5 k=S.a1):=by
 induction n with
 | zero =>
  intro S e _ _
  exact ⟨S,by simp,by simp,by simp,by simp,rfl,by simp,rfl,rfl,rfl,
   λ _=>rfl,λ _ _=>by simp,λ _ _=>rfl,λ _ h=>h,λ h=>h,
   λ _=>Iff.rfl,λ _=>Iff.rfl⟩
 | succ n ih =>
  intro S e r i;let j:=S.stepLeafZ e r i;have q:=S.stepLeafZ_props e r i;have a2:=Z39 S.y S.z e
  have a4:(j.y*j.z).SameCycle j.Qv e.castSucc :=
   (a2.2.2.2.2.2.2.2.2.2.2.2.2.1 S.Qv e).mpr r
  have o:∀ u∈j.V8,¬ j.z.SameCycle e.castSucc u:=by
   intro u hu t;rcases lM.mp hu with ⟨u0,c5,rfl⟩
   exact i u0 c5 ((a2.2.2.2.2.2.2.2.2.1 e u0).mp t)
  obtain ⟨S',hd',hy',hz',a9',a8',c7',c6',b2',c2',c8',hbz_eq',hbz_ne',hadjA',b5',c3',c4'⟩:=ih j e.castSucc a4 o;refine ⟨S',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show S'.d=S.d+(n+1);change S'.d=(S.d+1)+n at hd';omega
  · rw[hy',q.1,rSc];abel
  ·
   have c1:oL j.z e.castSucc=oL S.z e+1:=q.2.2.2.2.2.1;rw[c1] at hz';have h1:=q.2.1
   have h2:fC S'.z+{oL S.z e}+{oL S.z e+1} =
     fC S.z+{oL S.z e+(n+1)}+{oL S.z e+1}:=by
    calc fC S'.z+{oL S.z e}+{oL S.z e+1}
     = (fC S'.z+{oL S.z e+1})+{oL S.z e}:=by abel
     _= (fC j.z+{oL S.z e+1+n})+{oL S.z e}:=by rw[hz']
     _= (fC j.z+{oL S.z e})+{oL S.z e+1+n}:=by abel
     _= (fC S.z+{oL S.z e+1})+{oL S.z e+1+n}:=by rw[h1]
     _= fC S.z+{oL S.z e+(n+1)}+{oL S.z e+1}:=by rw[show oL S.z e+1+n=oL S.z e+(n+1) from by omega];abel
   exact aC h2
  · rw[a9',q.2.2.1];omega
  · rw[a8',q.2.2.2.1]
  · rw[c7'];change (S.V7.map Fin.castSucc).length+1+n=S.V7.length+(n+1);simp;omega
  · rw[c6'];change (S.V8.map Fin.castSucc).length=S.V8.length;simp
  · rw[b2'];exact Z56 (Z24 S.y) S.y S.V9 (λ v _=>q.2.2.2.2.1 v)
  · rw[c2'];exact Z56 (Z24 S.y) S.y S.Jy (λ v _=>q.2.2.2.2.1 v)
  · intro k;rw[c8' k];exact q.2.2.2.2.1 (S.V5 k)
  · intro k t;have a5:j.z.SameCycle e.castSucc (j.V6 k):=(a2.2.2.2.2.2.2.2.2.1 _ _).mpr t;rw[hbz_eq' k a5,oLsc a5.symm,q.2.2.2.2.2.1,oLsc t];omega
  ·
   intro k a6
   have a7:¬ j.z.SameCycle e.castSucc (j.V6 k):=λ h =>
    a6 ((a2.2.2.2.2.2.2.2.2.1 _ _).mp h)
   rw[hbz_ne' k a7];exact q.2.2.2.2.2.2.1 (S.V6 k) a6
  ·
   intro b4 s
   have w:e≠S.a0:=by
    rcases b4 with h0 | w
    · exact absurd h0 (Nat.succ_ne_zero n)
    · exact w
   have b6:(j.y*j.z) j.a0=j.a1:=q.2.2.2.2.2.2.2.1 w s;exact hadjA' (Or.inr (λ h=>w (cI _ h))) b6
  · intro s;exact b5' (q.2.2.2.2.2.2.2.2 s)
  · intro k;rw[c3' k];exact (cI _).eq_iff
  · intro k;rw[c4' k];exact (cI _).eq_iff
lemma Z58 {l:ℕ} {c5 c4 c3 c2:Fin l} (n:ℕ):∀(S:Z55 l c5 c4 c3 c2) (e:Fin S.d),(S.y*S.z).SameCycle S.Qv e->(∀ v∈S.V7,¬ S.y.SameCycle e v)->(∀ v∈S.V9,¬ S.y.SameCycle e v)->(∀ u∈S.Jy,¬ S.y.SameCycle e u)->∃ S':Z55 l c5 c4 c3 c2,S'.d=S.d+n/\fC S'.z=fC S.z+R n 1/\fC S'.y+{oL S.y e}=fC S.y+{oL S.y e+n}/\oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+n/\oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other/\S'.V7.length=S.V7.length/\S'.V8.length=S.V8.length+n/\S'.V9.map (oL S'.y)=S.V9.map (oL S.y)/\S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y)/\(∀ k,oL S'.z (S'.V6 k)=oL S.z (S.V6 k))/\(∀ k,S.y.SameCycle e (S.V5 k)->oL S'.y (S'.V5 k)=oL S.y (S.V5 k)+n)/\(∀ k,¬ S.y.SameCycle e (S.V5 k)->oL S'.y (S'.V5 k)=oL S.y (S.V5 k))/\((n=0\/e≠S.a1)->(S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1)/\((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1)/\(∀ k,S'.V6 k=S'.a0↔S.V6 k=S.a0)/\(∀ k,S'.V5 k=S'.a1↔S.V5 k=S.a1):=by
 induction n with
 | zero =>
  intro S e _ _ _ _
  exact ⟨S,by simp,by simp,by simp,by simp,rfl,rfl,by simp,rfl,rfl,
   λ _=>rfl,λ _ _=>by simp,λ _ _=>rfl,λ _ h=>h,λ h=>h,
   λ _=>Iff.rfl,λ _=>Iff.rfl⟩
 | succ n ih =>
  intro S e t j r q;let i:=S.stepLeafY e t j;have s:=S.stepLeafY_props e t j;have w:=Z40 S.y S.z e
  have a8:(i.y*i.z).SameCycle i.Qv e.castSucc :=
   (w.2.2.2.2.2.2.2.2.2.2.2.2.1 S.Qv e).mpr t
  have a2:∀ v∈i.V7,¬ i.y.SameCycle e.castSucc v:=by
   intro v hv o;rcases lM.mp hv with ⟨v0,a9,rfl⟩
   exact j v0 a9 ((w.2.2.2.2.2.2.2.2.1 e v0).mp o)
  have a5:∀ v∈i.V9,¬ i.y.SameCycle e.castSucc v:=by
   intro v hv o;rcases lM.mp hv with ⟨v0,a9,rfl⟩
   exact r v0 a9 ((w.2.2.2.2.2.2.2.2.1 e v0).mp o)
  have a4:∀ u∈i.Jy,¬ i.y.SameCycle e.castSucc u:=by
   intro u hu o;rcases lM.mp hu with ⟨u0,d0,rfl⟩
   exact q u0 d0 ((w.2.2.2.2.2.2.2.2.1 e u0).mp o)
  obtain ⟨S',hd',hz',hy',b7',b6',d2',d1',b8',c7',d3',hby_eq',hby_ne',hadjA',c0',c8',c9'⟩ :=
   ih i e.castSucc a8 a2 a5 a4
  refine ⟨S',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show S'.d=S.d+(n+1);change S'.d=(S.d+1)+n at hd';omega
  · rw[hz',s.1,rSc];abel
  ·
   have c6:oL i.y e.castSucc=oL S.y e+1:=s.2.2.2.2.2.1;rw[c6] at hy';have h1:=s.2.1
   have h2:fC S'.y+{oL S.y e}+{oL S.y e+1} =
     fC S.y+{oL S.y e+(n+1)}+{oL S.y e+1}:=by
    calc fC S'.y+{oL S.y e}+{oL S.y e+1}
     = (fC S'.y+{oL S.y e+1})+{oL S.y e}:=by abel
     _= (fC i.y+{oL S.y e+1+n})+{oL S.y e}:=by rw[hy']
     _= (fC i.y+{oL S.y e})+{oL S.y e+1+n}:=by abel
     _= (fC S.y+{oL S.y e+1})+{oL S.y e+1+n}:=by rw[h1]
     _= fC S.y+{oL S.y e+(n+1)}+{oL S.y e+1}:=by rw[show oL S.y e+1+n=oL S.y e+(n+1) from by omega];abel
   exact aC h2
  · rw[b7',s.2.2.1];omega
  · rw[b6',s.2.2.2.1]
  · rw[d2'];change (S.V7.map Fin.castSucc).length=S.V7.length;simp
  · rw[d1'];change (S.V8.map Fin.castSucc).length+1+n=S.V8.length+(n+1);simp;omega
  ·
   rw[b8']
   exact Z56 (swap e.castSucc (Fin.last S.d)*Z24 S.y) S.y S.V9
    (λ v hv=>s.2.2.2.2.2.2.1 v (r v hv))
  ·
   rw[c7']
   exact Z56 (swap e.castSucc (Fin.last S.d)*Z24 S.y) S.y S.Jy
    (λ u hu=>s.2.2.2.2.2.2.1 u (q u hu))
  · intro k;rw[d3' k];exact s.2.2.2.2.1 (S.V6 k)
  · intro k o;have b2:i.y.SameCycle e.castSucc (i.V5 k):=(w.2.2.2.2.2.2.2.2.1 _ _).mpr o;rw[hby_eq' k b2,oLsc b2.symm,s.2.2.2.2.2.1,oLsc o];omega
  ·
   intro k b4
   have b5:¬ i.y.SameCycle e.castSucc (i.V5 k):=λ h =>
    b4 ((w.2.2.2.2.2.2.2.2.1 _ _).mp h)
   rw[hby_ne' k b5];exact s.2.2.2.2.2.2.1 (S.V5 k) b4
  ·
   intro b9 a6
   have a7:e≠S.a1:=by
    rcases b9 with h0 | a7
    · exact absurd h0 (Nat.succ_ne_zero n)
    · exact a7
   have c1:(i.y*i.z) i.a0=i.a1:=s.2.2.2.2.2.2.2.1 a7 a6;exact hadjA' (Or.inr (λ h=>a7 (cI _ h))) c1
  · intro a6;exact c0' (s.2.2.2.2.2.2.2.2 a6)
  · intro k;rw[c8' k];exact (cI _).eq_iff
  · intro k;rw[c9' k];exact (cI _).eq_iff
lemma Z59 {l:ℕ} {c0 b9 b8 b7:Fin l} (S:Z55 l c0 b9 b8 b7) (w:ℕ) (hw:2<=w) (d9:0< S.V7.length):∃ S':Z55 l c0 b9 b8 b7,S'.d=S.d+(w-1)/\fC S'.z=fC S.z+R (w-1) 1/\fC S'.y+{1}=fC S.y+{w}/\oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+(w-1)/\oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other/\S'.V7.length=S.V7.length-1/\S'.V8.length=S.V8.length+(w-1)/\S'.V9.map (oL S'.y)=w :: S.V9.map (oL S.y)/\S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y)/\(∀ k,oL S'.y (S'.V5 k)=oL S.y (S.V5 k))/\(∀ k,oL S'.z (S'.V6 k)=oL S.z (S.V6 k))/\((S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1)/\((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1):=by
 classical
 cases i:S.V7 with
 | nil=>simp[i] at d9
 | cons v rest =>
  have j:v∈S.V7:=by rw[i];simp
  have d0:(S.y*S.z).SameCycle S.Qv v:=S.Jp v j;have c1:oL S.y v=1:=S.Js v j;have c6:v≠S.a1:=S.Jc v j;have a2:=pairwise_append.mp S.Ju;have s:(v :: rest).Pairwise (λ a b=>¬ S.y.SameCycle a b):=by rw[<- i];exact a2.2.1
  rw[pW] at s;have a5:∀ u∈rest,¬ S.y.SameCycle v u:=s.1
  have a6:∀ u∈S.V9,¬ S.y.SameCycle v u:=λ u hu h =>
   a2.2.2 u hu v j h.symm
  have a4:∀ u∈S.Jy,¬ S.y.SameCycle v u:=λ u hu =>
   S.J8 v (mem_append_right _ j) u hu
  have a7:∀ k,¬ S.y.SameCycle v (S.V5 k):=λ k =>
   S.Jb v (mem_append_right _ j) k
  let S0:Z55 l c0 b9 b8 b7 :=
   { S with
    V7:=rest
    V9:=v :: S.V9
    Jp:=λ u hu=>S.Jp u (by rw[i];exact lCo v hu)
    Jr:=λ u hu=>by
     rcases lC.mp hu with rfl | hu'
     · exact d0
     · exact S.Jr u hu'
    Js:=λ u hu=>S.Js u (by rw[i];exact lCo v hu)
    Ju:=by
     rw[pairwise_append];refine ⟨pW.mpr ⟨a6,a2.1⟩,s.2,?_⟩;intro u hu r hr;rcases lC.mp hu with rfl | hu'
     · exact a5 r hr
     · exact a2.2.2 u hu' r (by rw[i];exact lCo v hr)
    Jb:=by
     intro u hu k;rcases mem_append.mp hu with d2 | d1
     ·
      rcases lC.mp d2 with rfl | hu'
      · exact a7 k
      · exact S.Jb u (mem_append_left _ hu') k
     · exact S.Jb u (mem_append_right _ (by rw[i];exact lCo v d1)) k
    J8:=by
     intro u hu r hr;rcases mem_append.mp hu with d2 | d1
     ·
      rcases lC.mp d2 with rfl | hu'
      · exact a4 r hr
      · exact S.J8 u (mem_append_left _ hu') r hr
     · exact S.J8 u (mem_append_right _ (by rw[i];exact lCo v d1)) r hr
    Jc:=λ u hu=>S.Jc u (by rw[i];exact lCo v hu) }
  have e0:∀(n:ℕ) (T:Z55 l c0 b9 b8 b7) (e:Fin T.d) (tl:List (Fin T.d)),T.V9=e :: tl->e≠T.a1->∃ T':Z55 l c0 b9 b8 b7,T'.d=T.d+n/\fC T'.z=fC T.z+R n 1/\fC T'.y+{oL T.y e}=fC T.y+{oL T.y e+n}/\oL (T'.y*T'.z) T'.Qv=oL (T.y*T.z) T.Qv+n/\oL (T'.y*T'.z) T'.other=oL (T.y*T.z) T.other/\T'.V7.length=T.V7.length/\T'.V8.length=T.V8.length+n/\T'.V9.map (oL T'.y)=(oL T.y e+n) :: tl.map (oL T.y)/\T'.Jy.map (oL T'.y)=T.Jy.map (oL T.y)/\(∀ k,oL T'.y (T'.V5 k)=oL T.y (T.V5 k))/\(∀ k,oL T'.z (T'.V6 k)=oL T.z (T.V6 k))/\((T.y*T.z) T.a0=T.a1->(T'.y*T'.z) T'.a0=T'.a1) /\
     ((T.y*T.z) T.b0=T.b1->(T'.y*T'.z) T'.b0=T'.b1):=by
   intro n;induction n with
   | zero =>
    intro T e tl c4 _
    exact ⟨T,by simp,by simp,by simp,by simp,rfl,rfl,by simp,by simp[c4],rfl,
     λ _=>rfl,λ _=>rfl,λ h=>h,λ h=>h⟩
   | succ n ih =>
    intro T e tl c4 c9;have o:e∈T.V9:=by rw[c4];simp
    have c2:(T.y*T.z).SameCycle T.Qv e:=T.Jr e o;have c5:=pairwise_append.mp T.Ju;have t:∀ u∈T.V7,¬ T.y.SameCycle e u:=λ u hu=>c5.2.2 e o u hu;have c3:∀ u∈tl,¬ T.y.SameCycle e u:=by have:=c5.1;rw[c4,pW] at this;exact this.1
    have b4:∀ u∈T.Jy,¬ T.y.SameCycle e u:=λ u hu =>
     T.J8 e (mem_append_left _ o) u hu
    have a8:∀ k,¬ T.y.SameCycle e (T.V5 k):=λ k =>
     T.Jb e (mem_append_left _ o) k
    let T1:=T.stepLeafY e c2 t;have P1:=T.stepLeafY_props e c2 t;have e3:T1.V9=e.castSucc :: tl.map Fin.castSucc:=by change T.V9.map Fin.castSucc=_;rw[c4];rfl
    have d6:e.castSucc≠T1.a1:=λ h=>c9 (cI _ h);obtain ⟨T',hd',hz',hy',b2',a9',d5',d4',q',c7',d8',d7',b6',b5'⟩:=ih T1 e.castSucc (tl.map Fin.castSucc) e3 d6;refine ⟨T',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · show T'.d=T.d+(n+1);change T'.d=(T.d+1)+n at hd';omega
    · rw[hz',P1.1,rSc];abel
    ·
     have e2:oL T1.y e.castSucc=oL T.y e+1:=P1.2.2.2.2.2.1;rw[e2] at hy';have h1:=P1.2.1
     have h2:fC T'.y+{oL T.y e}+{oL T.y e+1} =
       fC T.y+{oL T.y e+(n+1)}+{oL T.y e+1}:=by
      calc fC T'.y+{oL T.y e}+{oL T.y e+1}
       = (fC T'.y+{oL T.y e+1})+{oL T.y e}:=by abel
       _= (fC T1.y+{oL T.y e+1+n})+{oL T.y e}:=by rw[hy']
       _= (fC T1.y+{oL T.y e})+{oL T.y e+1+n}:=by abel
       _= (fC T.y+{oL T.y e+1})+{oL T.y e+1+n}:=by rw[h1]
       _= fC T.y+{oL T.y e+(n+1)}+{oL T.y e+1}:=by rw[show oL T.y e+1+n=oL T.y e+(n+1) from by omega];abel
     exact aC h2
    · rw[b2',P1.2.2.1];omega
    · rw[a9',P1.2.2.2.1]
    · rw[d5'];change (T.V7.map Fin.castSucc).length=T.V7.length;simp
    · rw[d4'];change (T.V8.map Fin.castSucc).length+1+n=T.V8.length+(n+1);simp;omega
    ·
     rw[q',P1.2.2.2.2.2.1]
     have d3:(tl.map Fin.castSucc).map (oL (swap e.castSucc (Fin.last T.d)*Z24 T.y)) =
       tl.map (oL T.y) :=
      Z56 (swap e.castSucc (Fin.last T.d)*Z24 T.y) T.y tl
       (λ u hu=>P1.2.2.2.2.2.2.1 u (c3 u hu))
     change (oL T.y e+1+n) :: (tl.map Fin.castSucc).map (oL (swap e.castSucc (Fin.last T.d)*Z24 T.y))=_
     rw[d3,show oL T.y e+1+n=oL T.y e+(n+1) from by omega]
    ·
     rw[c7']
     exact Z56 (swap e.castSucc (Fin.last T.d)*Z24 T.y) T.y T.Jy
      (λ u hu=>P1.2.2.2.2.2.2.1 u (b4 u hu))
    · intro k;rw[d8' k];exact P1.2.2.2.2.2.2.1 (T.V5 k) (a8 k)
    · intro k;rw[d7' k];exact P1.2.2.2.2.1 (T.V6 k)
    · intro c8;exact b6' (P1.2.2.2.2.2.2.2.1 c9 c8)
    · intro c8;exact b5' (P1.2.2.2.2.2.2.2.2 c8)
  obtain ⟨S',hd',hz',hy',b2',a9',d5',d4',q',c7',d8',d7',b6',b5'⟩:=e0 (w-1) S0 v S.V9 rfl c6;have e1:1+(w-1)=w:=by omega
  refine ⟨S',hd',hz',?_,b2',a9',?_,d4',?_,c7',d8',d7',b6',b5'⟩
  · change fC S'.y+{oL S.y v}=fC S.y+{oL S.y v+(w-1)} at hy';rw[c1,e1] at hy';exact hy'
  · rw[d5'];simp[S0]
  · change S'.V9.map (oL S'.y)=(oL S.y v+(w-1)) :: S.V9.map (oL S.y) at q';rw[c1,e1] at q';exact q'
lemma Z60 {l:ℕ} {v t s q:Fin l} (S:Z55 l v t s q) (b:ℕ) (hb:2<=b) (a5:0< S.V8.length):∃ S':Z55 l v t s q,S'.d=S.d+(b-1)/\fC S'.y=fC S.y+R (b-1) 1/\fC S'.z+{1}=fC S.z+{b}/\oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+(b-1)/\oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other/\S'.V7.length=S.V7.length+(b-1)/\S'.V8.length=S.V8.length-1/\S'.V9.map (oL S'.y)=S.V9.map (oL S.y)/\S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y)/\(∀ k,oL S'.y (S'.V5 k)=oL S.y (S.V5 k))/\(∀ k,oL S'.z (S'.V6 k)=oL S.z (S.V6 k))/\((S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1)/\((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1):=by
 classical
 cases e:S.V8 with
 | nil=>simp[e] at a5
 | cons u rest =>
  have i:u∈S.V8:=by rw[e];simp
  have w:(S.y*S.z).SameCycle S.Qv u:=S.Jq u i;have a2:oL S.z u=1:=S.Jt u i;have o:u≠S.a0:=S.Jd u i;have j:(u :: rest).Pairwise (λ a b=>¬ S.z.SameCycle a b):=by rw[<- e];exact S.Ji
  rw[pW] at j
  let S0:Z55 l v t s q :=
   { S with
    V8:=rest
    Jq:=λ r hr=>S.Jq r (by rw[e];exact lCo u hr)
    Jt:=λ r hr=>S.Jt r (by rw[e];exact lCo u hr)
    Ji:=j.2
    J9:=λ r hr k=>S.J9 r (by rw[e];exact lCo u hr) k
    Jd:=λ r hr=>S.Jd r (by rw[e];exact lCo u hr) }
  obtain ⟨S',hd',hy',hz',a7',a6',b4',b2',a8',a9',hby',_,a4',hadjA',hadjB',_,_⟩ :=
   Z57 (b-1) S0 u w j.1
  have b5:1+(b-1)=b:=by omega
  refine ⟨S',hd',hy',?_,a7',a6',b4',?_,a8',a9',hby',?_,?_,hadjB'⟩
  · change fC S'.z+{oL S.z u}=fC S.z+{oL S.z u+(b-1)} at hz';rw[a2,b5] at hz';exact hz'
  · rw[b2'];simp[S0]
  · intro k;exact a4' k (S.J9 u i k)
  · exact hadjA' (Or.inr o)
lemma Z61 {l:ℕ} {e4 e3 e2 e1:Fin l} :
  ∀(N:ℕ) (W B:List ℕ) (r1 q:ℕ) (S:Z55 l e4 e3 e2 e1),
   W.length+B.length=N ->
   (∀ w∈W,2<=w) ->
   (∀ b∈B,2<=b) ->
   S.V7.length+(B.map (· - 1)).sum=W.length+r1 ->
   S.V8.length+(W.map (· - 1)).sum=B.length+q ->
   ((W=[]/\B=[])\/0< S.V7.length+S.V8.length) ->
   ∃ S':Z55 l e4 e3 e2 e1,
    let Δd:=(W.map (· - 1)).sum+(B.map (· - 1)).sum;
    S'.d=S.d+Δd /\
    fC S'.y+R S.V7.length 1 =
     fC S.y+ofList W+R r1 1 /\
    fC S'.z+R S.V8.length 1 =
     fC S.z+ofList B+R q 1 /\
    oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+Δd /\
    oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other /\
    S'.V7.length=r1 /\
    S'.V8.length=q /\
    (S'.V9.map (oL S'.y):MN) =
     (S.V9.map (oL S.y):MN)+ofList W /\
    S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y) /\
    (∀ k,oL S'.y (S'.V5 k)=oL S.y (S.V5 k)) /\
    (∀ k,oL S'.z (S'.V6 k)=oL S.z (S.V6 k)) /\
    ((S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1) /\
    ((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1):=by
 intro N;induction N with
 | zero =>
  intro W B r1 q S hN _ _ i e _
  have hW:W=[]:=eN (by clear*- hN;omega);have hB:B=[]:=eN (by clear*- hN;omega);subst hW hB;simp only[map_nil,sum_nil,aZ,List.length_nil,zA] at i e
  refine ⟨S,by simp,by simp[i],by simp[e],by simp,rfl,i,e,
   by simp,rfl,λ _=>rfl,λ _=>rfl,λ h=>h,λ h=>h⟩
 | succ N ih =>
  intro W B r1 q S hN d7 d9 i e t;have r:¬ (W=[]/\B=[]):=by rintro ⟨rfl,rfl⟩;simp at hN
  have c1:0< S.V7.length+S.V8.length:=by
   rcases t with h | h
   · exact absurd h r
   · exact h
  by_cases c2:0< S.V7.length/\W≠[]
  ·
   rcases c2 with ⟨v,c0⟩
   cases W with
   | nil=>exact absurd rfl c0
   | cons w W' =>
    have e5:2<=w:=d7 w (by simp);obtain ⟨S1,d3,c7,c8,a7,a6,a2,u,a8,b5,c6,c5,b2,a9⟩:=Z59 S w e5 v;have e7:∀ x∈W',2<=x:=λ x hx=>d7 x (lCo w hx);have hN':W'.length+B.length=N:=by simp at hN;clear*- hN;omega
    have i':S1.V7.length+(B.map (· - 1)).sum=W'.length+r1:=by simp at i;clear*- i a2 v;omega
    have e':S1.V8.length+(W'.map (· - 1)).sum=B.length+q:=by simp at e;clear*- e u;omega
    have t':(W'=[]/\B=[])\/0< S1.V7.length+S1.V8.length :=
     Or.inr (by clear*- u e5;omega)
    obtain ⟨S',hd',hy',hz',s',b6',d2',d1',b7',c4',d6',d5',b9',b8'⟩:=ih W' B r1 q S1 hN' e7 d9 i' e' t';refine ⟨S',?_,?_,?_,?_,?_,d2',d1',?_,?_,?_,?_,?_,?_⟩
    · simp at hd' ⊢;clear*- hd' d3;omega
    ·
     have o:R S.V7.length 1 =
       R S1.V7.length 1+{1}:=by
      rw[a2,show S.V7.length=(S.V7.length-1)+1 from by clear*- v;omega,
        rA];rfl
     calc fC S'.y+R S.V7.length 1
      = (fC S'.y+R S1.V7.length 1)+{1}:=by rw[o,aA]
      _= (fC S1.y+ofList W'+R r1 1)+{1}:=by rw[hy']
      _= (fC S1.y+{1})+ofList W'+R r1 1:=by abel
      _= (fC S.y+{w})+ofList W'+R r1 1:=by rw[c8]
      _= fC S.y+ofList (w :: W')+R r1 1:=by rw[show ofList (w :: W')={w}+ofList W' from rfl];abel
    ·
     have c9:R S1.V8.length 1 =
       R S.V8.length 1+R (w-1) 1:=by
      rw[u,rA]
     rw[c9,c7] at hz'
     have a4:fC S'.z+R S.V8.length 1+R (w-1) 1 =
       fC S.z+ofList B+R q 1 +
       R (w-1) 1:=by
      calc fC S'.z+R S.V8.length 1+R (w-1) 1
       = fC S'.z +
         (R S.V8.length 1+R (w-1) 1):=by rw[aA]
       _= fC S.z+R (w-1) 1+ofList B+R q 1:=hz'
       _= fC S.z+ofList B+R q 1 +
         R (w-1) 1:=by abel
     exact aC a4
    · simp at s' ⊢;clear*- s' a7;omega
    · rw[b6',a6]
    ·
     rw[b7',a8]
     rw[show (↑(w :: List.map (oL S.y) S.V9):MN)={w}+↑(List.map (oL S.y) S.V9) from rfl,
       show ofList (w :: W')={w}+ofList W' from rfl]
     abel
    · rw[c4',b5]
    · intro k;rw[d6' k,c6 k]
    · intro k;rw[d5' k,c5 k]
    · intro h;exact b9' (b2 h)
    · intro h;exact b8' (a9 h)
  ·
   have d4:0< S.V8.length/\B≠[]:=by
    by_cases c3:S.V7.length=0
    ·
     have j:0< S.V8.length:=by clear*- c1 c3;omega
     refine ⟨j,?_⟩
     intro d8;subst d8;simp[c3] at i;have b4:W=[]:=eN (by clear*- i;omega);exact r ⟨b4,rfl⟩
    ·
     have b4:W=[]:=by
      by_contra c0;exact c2 ⟨by clear*- c3;omega,c0⟩
     subst b4;have a5:B≠[]:=λ h=>r ⟨rfl,h⟩;have j:0< S.V8.length:=by simp at e;have e0:0< B.length:=List.length_pos_of_ne_nil a5;clear*- e e0;omega
     exact ⟨j,a5⟩
   rcases d4 with ⟨j,a5⟩
   cases B with
   | nil=>exact absurd rfl a5
   | cons b B' =>
    have e6:2<=b:=d9 b (by simp);obtain ⟨S1,d3,c8,c7,a7,a6,a2,u,a8,b5,c6,c5,b2,a9⟩:=Z60 S b e6 j;have e8:∀ x∈B',2<=x:=λ x hx=>d9 x (lCo b hx);have hN':W.length+B'.length=N:=by simp at hN;clear*- hN;omega
    have i':S1.V7.length+(B'.map (· - 1)).sum=W.length+r1:=by simp at i;clear*- i a2;omega
    have e':S1.V8.length+(W.map (· - 1)).sum=B'.length+q:=by simp at e;clear*- e u j;omega
    have t':(W=[]/\B'=[])\/0< S1.V7.length+S1.V8.length :=
     Or.inr (by clear*- a2 e6;omega)
    obtain ⟨S',hd',hy',hz',s',b6',d2',d1',b7',c4',d6',d5',b9',b8'⟩:=ih W B' r1 q S1 hN' d7 e8 i' e' t';refine ⟨S',?_,?_,?_,?_,?_,d2',d1',?_,?_,?_,?_,?_,?_⟩
    · simp at hd' ⊢;clear*- hd' d3;omega
    ·
     have d0:R S1.V7.length 1 =
       R S.V7.length 1+R (b-1) 1:=by
      rw[a2,rA]
     rw[d0,c8] at hy'
     have a4:fC S'.y+R S.V7.length 1+R (b-1) 1 =
       fC S.y+ofList W+R r1 1 +
       R (b-1) 1:=by
      calc fC S'.y+R S.V7.length 1+R (b-1) 1
       = fC S'.y +
         (R S.V7.length 1+R (b-1) 1):=by rw[aA]
       _= fC S.y+R (b-1) 1+ofList W+R r1 1:=hy'
       _= fC S.y+ofList W+R r1 1 +
         R (b-1) 1:=by abel
     exact aC a4
    ·
     have o:R S.V8.length 1 =
       R S1.V8.length 1+{1}:=by
      rw[u,show S.V8.length=(S.V8.length-1)+1 from by clear*- j;omega,
        rA];rfl
     calc fC S'.z+R S.V8.length 1
      = (fC S'.z+R S1.V8.length 1)+{1}:=by rw[o,aA]
      _= (fC S1.z+ofList B'+R q 1)+{1}:=by rw[hz']
      _= (fC S1.z+{1})+ofList B'+R q 1:=by abel
      _= (fC S.z+{b})+ofList B'+R q 1:=by rw[c7]
      _= fC S.z+ofList (b :: B')+R q 1:=by rw[show ofList (b :: B')={b}+ofList B' from rfl];abel
    · simp at s' ⊢;clear*- s' a7;omega
    · rw[b6',a6]
    · rw[b7',a8]
    · rw[c4',b5]
    · intro k;rw[d6' k,c6 k]
    · intro k;rw[d5' k,c5 k]
    · intro h;exact b9' (b2 h)
    · intro h;exact b8' (a9 h)
lemma Z62 {l:ℕ} {c4 c3 c2 c1:Fin l} (o:Fin l->ℕ) :
  ∀(m:ℕ) (q:m<=l) (S:Z55 l c4 c3 c2 c1),
   ∃ S':Z55 l c4 c3 c2 c1,
    let tot:=∑ i:Fin m,o ⟨i.1,by omega⟩;
    S'.d=S.d+tot /\
    fC S'.y=fC S.y+R tot 1 /\
    fC S'.z+ofList (ofFn (λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by omega⟩))) =
     fC S.z+ofList (ofFn (λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by omega⟩)+o ⟨i.1,by omega⟩)) /\
    oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+tot /\
    oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other /\
    S'.V7.length=S.V7.length+tot /\
    S'.V8.length=S.V8.length /\
    S'.V9.map (oL S'.y)=S.V9.map (oL S.y) /\
    S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y) /\
    (∀ k,oL S'.y (S'.V5 k)=oL S.y (S.V5 k)) /\
    (∀ k:Fin l,oL S'.z (S'.V6 k) =
     if k.1< m then oL S.z (S.V6 k)+o k else oL S.z (S.V6 k)) /\
    ((∀ k:Fin l,k.1< m->S.V6 k≠S.a0\/o k=0) ->
     (S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1) /\
    ((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1) /\
    (∀ k,S'.V6 k=S'.a0↔S.V6 k=S.a0) /\
    (∀ k,S'.V5 k=S'.a1↔S.V5 k=S.a1):=by
 intro m;induction m with
 | zero =>
  intro q S
  refine ⟨S,by simp,by simp,by simp,by simp,rfl,by simp,rfl,rfl,rfl,
   λ _=>rfl,λ k=>by simp,λ _ h=>h,λ h=>h,
   λ _=>Iff.rfl,λ _=>Iff.rfl⟩
 | succ m ih =>
  intro q S;let e:Fin l:=⟨m,q⟩
  obtain ⟨S1,d7,d3,d2,a8,a7,c6,c5,a9,b4,
   d1,hbz1,hadjA1,b2,a5,b7⟩:=ih (by omega) S
  have r:∀ u∈S1.V8,¬ S1.z.SameCycle (S1.V6 e) u:=λ u hu h =>
   S1.J9 u hu e h.symm
  obtain ⟨S',hd',hy',hz',b6',b5',d5',d4',b8',c7',d8',hbz_eq',hbz_ne',hadjA',c0',c9',d0'⟩ :=
   Z57 (o e) S1 (S1.V6 e) (S1.Jo e) r
  have j:(∑ i:Fin (m+1),o ⟨i.1,by omega⟩) =
    (∑ i:Fin m,o ⟨i.1,by omega⟩)+o e:=by
   rw[Fin.sum_univ_castSucc];rfl
  have v:oL S1.z (S1.V6 e)=oL S.z (S.V6 e):=by rw[hbz1 e];simp[e]
  refine ⟨S',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw[j];clear*- hd' d7;omega
  · rw[hy',d3,j,rA,aA]
  ·
   have t:ofList (ofFn (λ i:Fin (m+1) =>
     oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩))) =
     ofList (ofFn (λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩))) +
     {oL S.z (S.V6 e)}:=by
    rw[ofFn_succ',concat_eq_append];exact (coe_add _ _).symm
   have s:ofList (ofFn (λ i:Fin (m+1) =>
     oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩)) =
     ofList (ofFn (λ i:Fin m =>
      oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩)) +
     {oL S.z (S.V6 e)+o e}:=by
    rw[ofFn_succ',concat_eq_append];exact (coe_add _ _).symm
   rw[t,s];rw[v] at hz'
   calc fC S'.z +
      (ofList (ofFn λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)) +
       {oL S.z (S.V6 e)})
    = (fC S'.z+{oL S.z (S.V6 e)}) +
       ofList (ofFn λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)):=by abel
    _= (fC S1.z+{oL S.z (S.V6 e)+o e}) +
       ofList (ofFn λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)):=by rw[hz']
    _= (fC S1.z +
       ofList (ofFn λ i:Fin m=>oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩))) +
       {oL S.z (S.V6 e)+o e}:=by abel
    _= fC S.z+(ofList (ofFn λ i:Fin m =>
        oL S.z (S.V6 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩) +
       {oL S.z (S.V6 e)+o e}):=by rw[d2,aA]
  · rw[j];clear*- b6' a8;omega
  · rw[b5',a7]
  · rw[j];clear*- d5' c6;omega
  · rw[d4',c5]
  · rw[b8',a9]
  · rw[c7',b4]
  · intro k;rw[d8' k,d1 k]
  ·
   intro k;by_cases hk:k=e
   · subst hk;rw[hbz_eq' e (sR _ _),v];simp[e]
   ·
    have c8:¬ S1.z.SameCycle (S1.V6 e) (S1.V6 k) :=
     S1.Jh e k (Ne.symm hk)
    rw[hbz_ne' k c8,hbz1 k];have a6:k.1≠m:=λ h=>hk (Fin.ext h);by_cases a4:k.1< m
    · simp[a4,show k.1< m+1 by clear*- a4;omega]
    · simp[a4,show ¬ (k.1< m+1) by clear*- a4 a6;omega]
  ·
   intro w a2
   have b9:o e=0\/S1.V6 e≠S1.a0:=by
    rcases w e (by simp[e]) with d6 | h0
    · right;intro h;exact d6 ((a5 e).mp h)
    · left;exact h0
   exact hadjA' b9 (hadjA1 (λ k hk=>w k (by clear*- hk;omega)) a2)
  · intro a2;exact c0' (b2 a2)
  · intro k;rw[c9' k,a5 k]
  · intro k;rw[d0' k,b7 k]
lemma Z63 {l:ℕ} {c7 c6 c5 c4:Fin l} (o:Fin l->ℕ) :
  ∀(m:ℕ) (q:m<=l) (S:Z55 l c7 c6 c5 c4),
   ∃ S':Z55 l c7 c6 c5 c4,
    let tot:=∑ i:Fin m,o ⟨i.1,by omega⟩;
    S'.d=S.d+tot /\
    fC S'.z=fC S.z+R tot 1 /\
    fC S'.y+ofList (ofFn (λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by omega⟩))) =
     fC S.y+ofList (ofFn (λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by omega⟩)+o ⟨i.1,by omega⟩)) /\
    oL (S'.y*S'.z) S'.Qv=oL (S.y*S.z) S.Qv+tot /\
    oL (S'.y*S'.z) S'.other=oL (S.y*S.z) S.other /\
    S'.V7.length=S.V7.length /\
    S'.V8.length=S.V8.length+tot /\
    S'.V9.map (oL S'.y)=S.V9.map (oL S.y) /\
    S'.Jy.map (oL S'.y)=S.Jy.map (oL S.y) /\
    (∀ k,oL S'.z (S'.V6 k)=oL S.z (S.V6 k)) /\
    (∀ k:Fin l,oL S'.y (S'.V5 k) =
     if k.1< m then oL S.y (S.V5 k)+o k else oL S.y (S.V5 k)) /\
    ((∀ k:Fin l,k.1< m->S.V5 k≠S.a1\/o k=0) ->
     (S.y*S.z) S.a0=S.a1->(S'.y*S'.z) S'.a0=S'.a1) /\
    ((S.y*S.z) S.b0=S.b1->(S'.y*S'.z) S'.b0=S'.b1) /\
    (∀ k,S'.V6 k=S'.a0↔S.V6 k=S.a0) /\
    (∀ k,S'.V5 k=S'.a1↔S.V5 k=S.a1):=by
 intro m;induction m with
 | zero =>
  intro q S
  refine ⟨S,by simp,by simp,by simp,by simp,rfl,rfl,by simp,rfl,rfl,
   λ _=>rfl,λ k=>by simp,λ _ h=>h,λ h=>h,
   λ _=>Iff.rfl,λ _=>Iff.rfl⟩
 | succ m ih =>
  intro q S;let e:Fin l:=⟨m,q⟩
  obtain ⟨S1,e0,d5,d6,b4,b2,c9,c8,b5,b7,
   d4,hby1,hadjA1,b6,c0,a8⟩:=ih (by omega) S
  have r:∀ v∈S1.V7,¬ S1.y.SameCycle (S1.V5 e) v:=λ v hv h =>
   S1.Jb v (mem_append_right _ hv) e h.symm
  have t:∀ v∈S1.V9,¬ S1.y.SameCycle (S1.V5 e) v:=λ v hv h =>
   S1.Jb v (mem_append_left _ hv) e h.symm
  have s:∀ u∈S1.Jy,¬ S1.y.SameCycle (S1.V5 e) u:=λ u hu h =>
   S1.J0 u hu e h.symm
  obtain ⟨S',hd',hz',hy',b9',b8',d8',d7',c1',d0',e1',hby_eq',hby_ne',hadjA',c3',d2',d3'⟩ :=
   Z58 (o e) S1 (S1.V5 e) (S1.Jn e) r t s
  have j:(∑ i:Fin (m+1),o ⟨i.1,by omega⟩) =
    (∑ i:Fin m,o ⟨i.1,by omega⟩)+o e:=by
   rw[Fin.sum_univ_castSucc];rfl
  have a4:oL S1.y (S1.V5 e)=oL S.y (S.V5 e):=by rw[hby1 e];simp[e]
  refine ⟨S',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw[j];clear*- hd' e0;omega
  · rw[hz',d5,j,rA,aA]
  ·
   have a2:ofList (ofFn (λ i:Fin (m+1) =>
     oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩))) =
     ofList (ofFn (λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩))) +
     {oL S.y (S.V5 e)}:=by
    rw[ofFn_succ',concat_eq_append];exact (coe_add _ _).symm
   have w:ofList (ofFn (λ i:Fin (m+1) =>
     oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩)) =
     ofList (ofFn (λ i:Fin m =>
      oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩)) +
     {oL S.y (S.V5 e)+o e}:=by
    rw[ofFn_succ',concat_eq_append];exact (coe_add _ _).symm
   rw[a2,w];rw[a4] at hy'
   calc fC S'.y +
      (ofList (ofFn λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)) +
       {oL S.y (S.V5 e)})
    = (fC S'.y+{oL S.y (S.V5 e)}) +
       ofList (ofFn λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)):=by abel
    _= (fC S1.y+{oL S.y (S.V5 e)+o e}) +
       ofList (ofFn λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)):=by rw[hy']
    _= (fC S1.y +
       ofList (ofFn λ i:Fin m=>oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩))) +
       {oL S.y (S.V5 e)+o e}:=by abel
    _= fC S.y+(ofList (ofFn λ i:Fin m =>
        oL S.y (S.V5 ⟨i.1,by clear*- q;omega⟩)+o ⟨i.1,by clear*- q;omega⟩) +
       {oL S.y (S.V5 e)+o e}):=by rw[d6,aA]
  · rw[j];clear*- b9' b4;omega
  · rw[b8',b2]
  · rw[d8',c9]
  · rw[j];clear*- d7' c8;omega
  · rw[c1',b5]
  · rw[d0',b7]
  · intro k;rw[e1' k,d4 k]
  ·
   intro k;by_cases hk:k=e
   · subst hk;rw[hby_eq' e (sR _ _),a4];simp[e]
   ·
    have d1:¬ S1.y.SameCycle (S1.V5 e) (S1.V5 k) :=
     S1.Jg e k (Ne.symm hk)
    rw[hby_ne' k d1,hby1 k];have a9:k.1≠m:=λ h=>hk (Fin.ext h);by_cases a7:k.1< m
    · simp[a7,show k.1< m+1 by clear*- a7;omega]
    · simp[a7,show ¬ (k.1< m+1) by clear*- a7 a9;omega]
  ·
   intro a5 a6
   have c2:o e=0\/S1.V5 e≠S1.a1:=by
    rcases a5 e (by simp[e]) with d9 | h0
    · right;intro h;exact d9 ((a8 e).mp h)
    · left;exact h0
   exact hadjA' c2 (hadjA1 (λ k hk=>a5 k (by clear*- hk;omega)) a6)
  · intro a6;exact c3' (b6 a6)
  · intro k;rw[d2' k,c0 k]
  · intro k;rw[d3' k,a8 k]
structure GR (ℓ p q:ℕ) (W0 B0:Fin ℓ->ℕ)
  (WP WQ BP BQ:List ℕ) (r1P r1Q s1P s1Q:ℕ) where
 d:ℕ
 hd:d=p+q
 y:Perm (Fin d)
 z:Perm (Fin d)
 p0:Fin d
 q0:Fin d
 wP:Fin ℓ->Fin d
 wQ:Fin ℓ->Fin d
 Qw:List (Fin d)
 Qx:List (Fin d)
 Qo:fC (y*z)={p,q}
 Qy:fC y =
  ofList (ofFn W0)+ofList WP+R r1P 1 +
   ofList WQ+R r1Q 1
 Qz:fC z =
  ofList (ofFn B0)+ofList BP+R s1P 1 +
   ofList BQ+R s1Q 1
 Va:Transitive (y*z)⁻¹ y z
 Qq:¬ (y*z).SameCycle p0 q0
 Qf:∀ x:Fin d,(y*z).SameCycle p0 x\/(y*z).SameCycle q0 x
 Qr:oL (y*z) p0=p
 Qs:oL (y*z) q0=q
 Q3:∀ k,(y*z).SameCycle p0 (wP k)
 Q4:∀ k,(y*z).SameCycle q0 (wQ k)
 V0:∀ k,y.SameCycle (wP k) (wQ k)
 Qb:∀ k,oL y (wP k)=W0 k
 Jz:∀ i j,i≠j->¬ y.SameCycle (wP i) (wP j)
 Jj:∀ v∈Qw,(y*z).SameCycle p0 v
 Jk:(Qw.map (oL y):MN) =
  ofList WP+R r1P 1
 Je:Qw.Pairwise (λ u v=>¬ y.SameCycle u v)
 J6:∀ v∈Qw,∀ k,¬ y.SameCycle v (wP k)
 Jl:∀ v∈Qx,(y*z).SameCycle q0 v
 Jm:(Qx.map (oL y):MN) =
  ofList WQ+R r1Q 1
 Jf:Qx.Pairwise (λ u v=>¬ y.SameCycle u v)
 J7:∀ v∈Qx,∀ k,¬ y.SameCycle v (wQ k)
 Ja:∀ u∈Qw,∀ v∈Qx,¬ y.SameCycle u v
lemma Z64 {d p q:ℕ} (w:Perm (Fin d)) (p0 q0:Fin d) (e:¬ w.SameCycle p0 q0) (r:∀ x:Fin d,w.SameCycle p0 x\/w.SameCycle q0 x) (v:oL w p0=p) (t:oL w q0=q):fC w={p,q}:=by
 classical
 have j:=fcSm w e
 have a5:∀ x:Fin d,(swap p0 q0*w).SameCycle p0 x:=λ x =>
  (scSm w e x).mpr (r x)
 have s:∀ x:Fin d,oL (swap p0 q0*w) x=d:=by
  intro x;have a6:Z0 (swap p0 q0*w) x=Finset.univ:=by ext u;simp only[Z1,fMu,iff_true];exact (a5 x).symm.trans (a5 u)
  unfold oL;rw[a6,card_univ,Fintype.card_fin]
 have i:fC (swap p0 q0*w)={d}:=by have a4:0< d:=Fin.pos p0;have a8:=Z50 (k:=1) (swap p0 q0*w) a4 s (by ring);rw[a8];rfl
 have a7:p+q=d:=by
  have o:Disjoint (Z0 w p0) (Z0 w q0):=Z4 e;have a2:Z0 w p0 ∪ Z0 w q0=Finset.univ:=by ext x;simp only[mem_union,Z1,fMu,iff_true];exact r x
  have hc:=card_union_of_disjoint o;rw[a2,card_univ,Fintype.card_fin] at hc;unfold oL at v t;omega
 rw[i,v,t,a7] at j;have h2:fC w+{d}={p,q}+{d}:=by rw[<- j,aCm]
 exact aC h2
theorem Z65 {l:ℕ} (hℓ:0< l)
  (o a9 e a7:Fin l->ℕ)
  (WP WQ BP BQ:List ℕ) (a6 b4 b2 d5:ℕ)
  (n0:∀ w∈WP,2<=w) (m9:∀ w∈WQ,2<=w)
  (n7:∀ b∈BP,2<=b) (n6:∀ b∈BQ,2<=b)
  (j4:(∑ k:Fin l,e k)+(BP.map (· - 1)).sum=WP.length+a6)
  (j2:(∑ k:Fin l,o k)+(WP.map (· - 1)).sum=BP.length+b2)
  (j0:(WP=[]/\BP=[])\/0< (∑ k:Fin l,e k)+(∑ k:Fin l,o k))
  (j3:(∑ k:Fin l,a7 k)+(BQ.map (· - 1)).sum=WQ.length+b4)
  (j1:(∑ k:Fin l,a9 k)+(WQ.map (· - 1)).sum=BQ.length+d5)
  (h9:(WQ=[]/\BQ=[])\/0< (∑ k:Fin l,a7 k)+(∑ k:Fin l,a9 k)) :
  let W0:Fin l->ℕ:=λ k=>2+o k+a9 k;
  let B0:Fin l->ℕ:=λ k=>2+e k+a7 k;
  let p:=l+(∑ k:Fin l,e k)+(∑ k:Fin l,o k)+(WP.map (· - 1)).sum+(BP.map (· - 1)).sum;
  let q:=l+(∑ k:Fin l,a7 k)+(∑ k:Fin l,a9 k)+(WQ.map (· - 1)).sum+(BQ.map (· - 1)).sum;
  ∃(G:GR l p q W0 B0 WP WQ BP BQ a6 b4 b2 d5),
   (∀(h2:2<=l),e ⟨0,by omega⟩=0->o ⟨1,by omega⟩=0 ->
    (G.y*G.z) (G.wP ⟨0,by omega⟩)=G.wP ⟨1,by omega⟩) /\
   (∀(h2:2<=l),a7 ⟨0,by omega⟩=0->a9 ⟨0,by omega⟩=0 ->
    (G.y*G.z) (G.wQ ⟨1,by omega⟩)=G.wQ ⟨0,by omega⟩):=by
 classical
 let U:=Z54 l hℓ;let i0:Fin l:=⟨0,hℓ⟩;let i1:Fin l:=if h2:2<=l then ⟨1,by omega⟩ else i0
 let d6:Fin l->Fin (2*l):=λ k=>U.wQ ⟨(k.1+1)%l,Nat.mod_lt _ hℓ⟩
 let r:Z55 l i0 i1 i1 i0 :=
  {
   d:=2*l
   y:=U.y
   z:=U.z
   Qv:=U.wP i0
   other:=U.wQ i0
   V5:=U.wP
   V6:=U.wP
   Jw:=U.wQ
   Jx:=d6
   Jy:=[]
   V7:=[]
   V8:=[]
   V9:=[]
   a0:=U.wP i0
   a1:=U.wP i1
   b0:=U.wQ i1
   b1:=U.wQ i0
   Qq:=U.Qq hℓ
   Qf:=U.Qf hℓ
   Jn:=U.Q3 hℓ
   Jo:=U.Q3 hℓ
   J2:=U.Q4 hℓ
   J3:=λ k=>U.Q4 hℓ _
   J4:=by simp
   Jp:=by simp
   Jq:=by simp
   Jr:=by simp
   Qi:=U.Q5
   Qj:=U.Q7 hℓ
   Jg:=U.Q6
   Jh:=U.Q8
   Js:=by simp
   Jt:=by simp
   Ju:=by simp
   Jb:=by simp
   J8:=by simp
   J1:=by simp
   J0:=by simp
   Ji:=by simp
   J9:=by simp
   Q9:=U.Q3 hℓ i0
   Qa:=U.Q4 hℓ i1
   Jc:=by simp
   Jd:=by simp
   Qk:=rfl
   Ql:=rfl
   Qm:=rfl
   Qn:=rfl
   Jv:=λ _=>rfl
   J5:=λ h2=>by
    dsimp[d6,i1];rw[dif_pos h2]
    congr 1;ext;dsimp;exact Nat.mod_eq_of_lt (by omega) }
 obtain ⟨S1,p8,p1,f1,h5,g9,m6,m3,h8,q2,hby1,hbz1,k2,j9,heqZ1,heqY1⟩:=Z62 e l (le_refl l) r;obtain ⟨S2,p7,n9,f2,h4,g8,m5,m2,h7,q1,hbz2,hby2,k1,j8,_,_⟩:=Z63 o l (le_refl l) S1;have c5:∀ k:Fin l,oL r.y (r.V5 k)=2:=U.Qg;have a5:∀ k:Fin l,oL r.z (r.V6 k)=2:=U.Qh;have a4:∀ k:Fin l,oL S1.y (S1.V5 k)=2:=λ k=>by rw[hby1 k,c5 k]
 have c4:∀ k:Fin l,oL S1.z (S1.V6 k)=2+e k:=λ k=>by rw[hbz1 k];simp[k.2,a5 k]
 have c3:∀ k:Fin l,oL S2.y (S2.V5 k)=2+o k:=λ k=>by rw[hby2 k];simp[k.2,a4 k]
 have c2:∀ k:Fin l,oL S2.z (S2.V6 k)=2+e k:=λ k=>by rw[hbz2 k,c4 k]
 have d2:S2.V7.length=∑ k:Fin l,e k:=by rw[m5,m6];simp[r]
 have d1:S2.V8.length=∑ k:Fin l,o k:=by rw[m2,m3];simp[r]
 obtain ⟨S3,p6,m1,k9,h3,g7,m4,q3,h6,p9,hby3,hbz3,k0,j7⟩ :=
  Z61 (WP.length+BP.length) WP BP a6 b2 S2 rfl n0 n7
   (by rw[d2];exact j4) (by rw[d1];exact j2)
   (by rw[d2,d1];exact j0)
 have e9:fC S3.y =
   ofList (ofFn (λ k:Fin l=>2+o k)) +
    ofList WP+R a6 1:=by
  have d7:ofList (ofFn (λ _:Fin l=>(2:ℕ)))=R l 2:=by rw[List.ofFn_const];rfl
  have f2':fC S2.y+R l 2 =
    fC S1.y+ofList (ofFn (λ k:Fin l=>2+o k)):=by
   convert f2 using 2
   · rw[<- d7];congr 1;congr 1;funext i;exact (a4 i).symm
   · congr 1;congr 1;funext i;exact (a4 i▸rfl)
  rw[p1,show fC r.y=R l 2 from U.V3] at f2'
  have k7:fC S2.y =
    ofList (ofFn (λ k:Fin l=>2+o k)) +
     R (∑ k:Fin l,e k) 1:=by
   have hc:fC S2.y+R l 2 =
     (ofList (ofFn (λ k:Fin l=>2+o k)) +
      R (∑ k:Fin l,e k) 1)+R l 2:=by
    rw[f2'];abel
   exact aC hc
  rw[d2,k7] at m1
  have hc:fC S3.y+R (∑ k:Fin l,e k) 1 =
    (ofList (ofFn (λ k:Fin l=>2+o k))+ofList WP+R a6 1) +
    R (∑ k:Fin l,e k) 1:=by
   rw[m1];abel
  exact aC hc
 have e8:fC S3.z =
   ofList (ofFn (λ k:Fin l=>2+e k)) +
    ofList BP+R b2 1:=by
  have d7:ofList (ofFn (λ _:Fin l=>(2:ℕ)))=R l 2:=by rw[List.ofFn_const];rfl
  have f1':fC S1.z+R l 2 =
    fC r.z+ofList (ofFn (λ k:Fin l=>2+e k)):=by
   convert f1 using 2
   · rw[<- d7];congr 1;congr 1;funext i;exact (a5 i).symm
   · congr 1;congr 1;funext i;exact (a5 i▸rfl)
  rw[show fC r.z=R l 2 from U.V4] at f1'
  have k8:fC S1.z=ofList (ofFn (λ k:Fin l=>2+e k)) :=
   aC (by rw[f1',aCm])
  rw[d1,n9,k8] at k9
  have hc:fC S3.z+R (∑ k:Fin l,o k) 1 =
    (ofList (ofFn (λ k:Fin l=>2+e k))+ofList BP+R b2 1) +
    R (∑ k:Fin l,o k) 1:=by
   rw[k9];abel
  exact aC hc
 have b9:((S3.V9 ++ S3.V7).map (oL S3.y):MN) =
   ofList WP+R a6 1:=by
  rw[map_append]
  have e5:((S3.V9.map (oL S3.y) ++ S3.V7.map (oL S3.y)):MN) =
    (S3.V9.map (oL S3.y):MN)+(S3.V7.map (oL S3.y):MN) :=
   coe_add _ _
  rw[e5,h6,h7,h8];simp only[r,map_nil,coe_nil,zA]
  have b7:(S3.V7.map (oL S3.y):MN)=R a6 1:=by
   have d9:∀ m∈S3.V7.map (oL S3.y),m=1:=by intro m hm;rcases lM.mp hm with ⟨v,hv,rfl⟩;exact S3.Js v hv
   have e2:(S3.V7.map (oL S3.y)).length=a6:=by simp[m4]
   have d8:S3.V7.map (oL S3.y)=List.replicate a6 1 :=
    eq_replicate_iff.mpr ⟨e2,d9⟩
   rw[d8];rfl
  rw[b7]
 let s:Z55 l i1 i0 i0 i1 :=
  {
   d:=S3.d
   y:=S3.y
   z:=S3.z
   Qv:=S3.other
   other:=S3.Qv
   V5:=S3.Jw
   V6:=S3.Jx
   Jw:=S3.V5
   Jx:=S3.V6
   Jy:=S3.V9 ++ S3.V7
   V7:=[]
   V8:=[]
   V9:=[]
   a0:=S3.b0
   a1:=S3.b1
   b0:=S3.a0
   b1:=S3.a1
   Qq:=λ h=>S3.Qq h.symm
   Qf:=λ x=>(S3.Qf x).symm
   Jn:=S3.J2
   Jo:=S3.J3
   J2:=S3.Jn
   J3:=S3.Jo
   J4:=λ v hv=>by
    rcases mem_append.mp hv with h1 | h2
    · exact S3.Jr v h1
    · exact S3.Jp v h2
   Jp:=by simp
   Jq:=by simp
   Jr:=by simp
   Qi:=λ k=>(S3.Qi k).symm
   Qj:=λ k=>(S3.Qj k).symm
   Jg:=λ i j e1 h =>
    S3.Jg i j e1 ((S3.Qi i).trans (h.trans (S3.Qi j).symm))
   Jh:=λ i j e1 h =>
    S3.Jh i j e1 ((S3.Qj i).trans (h.trans (S3.Qj j).symm))
   Js:=by simp
   Jt:=by simp
   Ju:=by simp
   Jb:=by simp
   J8:=by simp
   J1:=S3.Ju
   J0:=λ u hu k h =>
    S3.Jb u hu k (h.trans (S3.Qi k).symm)
   Ji:=by simp
   J9:=by simp
   Q9:=S3.Qa
   Qa:=S3.Q9
   Jc:=by simp
   Jd:=by simp
   Qk:=S3.Qm
   Ql:=S3.Qn
   Qm:=S3.Qk
   Qn:=S3.Ql
   Jv:=S3.J5
   J5:=S3.Jv }
 obtain ⟨T1,thd1,thy1,thz1,thlenA1,thlenO1,thpY1,thpZ1,thdone1,thoth1,thby1,thbz1,thadjA1,thadjB1,theqZ1,theqY1⟩:=Z62 a7 l (le_refl l) s;obtain ⟨T2,thd2,thz2,thy2,thlenA2,thlenO2,thpY2,thpZ2,thdone2,thoth2,thbz2,thby2,thadjA2,thadjB2,_,_⟩:=Z63 a9 l (le_refl l) T1;have c1:∀ k:Fin l,oL s.y (s.V5 k)=2+o k:=λ k=>by change oL S3.y (S3.Jw k)=2+o k;rw[<- oLsc (S3.Qi k),hby3 k,c3 k]
 have a2:∀ k:Fin l,oL s.z (s.V6 k)=2+e k:=λ k=>by change oL S3.z (S3.Jx k)=2+e k;rw[<- oLsc (S3.Qj k),hbz3 k,c2 k]
 have t:∀ k:Fin l,oL T1.y (T1.V5 k)=2+o k:=λ k=>by rw[thby1 k,c1 k]
 have g4:∀ k:Fin l,oL T1.z (T1.V6 k)=2+e k+a7 k:=λ k=>by rw[thbz1 k];simp[k.2,a2 k]
 have c0:∀ k:Fin l,oL T2.y (T2.V5 k)=2+o k+a9 k:=λ k=>by rw[thby2 k];simp[k.2,t k]
 have d0:T2.V7.length=∑ k:Fin l,a7 k:=by rw[thpY2,thpY1];simp[s]
 have c9:T2.V8.length=∑ k:Fin l,a9 k:=by rw[thpZ2,thpZ1];simp[s]
 obtain ⟨T3,thd3,thy3,thz3,thlenA3,thlenO3,thpY3,thpZ3,thdone3,thoth3,thby3,thbz3,thadjA3,thadjB3⟩ :=
  Z61 (WQ.length+BQ.length) WQ BQ b4 d5 T2 rfl m9 n6
   (by rw[d0];exact j3) (by rw[c9];exact j1)
   (by rw[d0,c9];exact h9)
 let W0:Fin l->ℕ:=λ k=>2+o k+a9 k;let B0:Fin l->ℕ:=λ k=>2+e k+a7 k;let p:=l+(∑ k:Fin l,e k)+(∑ k:Fin l,o k)+(WP.map (· - 1)).sum+(BP.map (· - 1)).sum;let q:=l+(∑ k:Fin l,a7 k)+(∑ k:Fin l,a9 k)+(WQ.map (· - 1)).sum+(BQ.map (· - 1)).sum
 have e7:fC T3.y =
   ofList (ofFn W0)+ofList WP+R a6 1 +
    ofList WQ+R b4 1:=by
  have thy2':fC T2.y+ofList (ofFn (λ k:Fin l=>2+o k)) =
    fC T1.y+ofList (ofFn W0):=by
   convert thy2 using 2
   · congr 1;congr 1;funext i;exact (t i).symm
   · congr 1;congr 1;funext i;exact (t i▸rfl)
  rw[thy1,show fC s.y=fC S3.y from rfl,e9] at thy2'
  have k5:fC T2.y =
    ofList (ofFn W0)+ofList WP+R a6 1 +
     R (∑ k:Fin l,a7 k) 1:=by
   have hc:fC T2.y+ofList (ofFn (λ k:Fin l=>2+o k)) =
     (ofList (ofFn W0)+ofList WP+R a6 1+R (∑ k:Fin l,a7 k) 1) +
     ofList (ofFn (λ k:Fin l=>2+o k)):=by
    rw[thy2'];abel
   exact aC hc
  rw[d0,k5] at thy3
  have hc:fC T3.y+R (∑ k:Fin l,a7 k) 1 =
    (ofList (ofFn W0)+ofList WP+R a6 1+ofList WQ+R b4 1) +
    R (∑ k:Fin l,a7 k) 1:=by
   rw[thy3];abel
  exact aC hc
 have e6:fC T3.z =
   ofList (ofFn B0)+ofList BP+R b2 1 +
    ofList BQ+R d5 1:=by
  have thz1':fC T1.z+ofList (ofFn (λ k:Fin l=>2+e k)) =
    fC s.z+ofList (ofFn B0):=by
   convert thz1 using 2
   · congr 1;congr 1;funext i;exact (a2 i).symm
   · congr 1;congr 1;funext i;exact (a2 i▸rfl)
  rw[show fC s.z=fC S3.z from rfl,e8] at thz1'
  have k6:fC T1.z =
    ofList (ofFn B0)+ofList BP+R b2 1:=by
   have hc:fC T1.z+ofList (ofFn (λ k:Fin l=>2+e k)) =
     (ofList (ofFn B0)+ofList BP+R b2 1) +
     ofList (ofFn (λ k:Fin l=>2+e k)):=by
    rw[thz1'];abel
   exact aC hc
  rw[c9,thz2,k6] at thz3
  have hc:fC T3.z+R (∑ k:Fin l,a9 k) 1 =
    (ofList (ofFn B0)+ofList BP+R b2 1+ofList BQ+R d5 1) +
    R (∑ k:Fin l,a9 k) 1:=by
   rw[thz3];abel
  exact aC hc
 have b6:oL (T3.y*T3.z) T3.other=p:=by rw[thlenO3,thlenO2,thlenO1];have h0:oL (s.y*s.z) s.other=oL (S3.y*S3.z) S3.Qv:=rfl;rw[h0,h3,h4,h5];have h1:oL (r.y*r.z) r.Qv=l:=U.Qr hℓ;rw[h1];dsimp[p];clear*-;omega
 have b5:oL (T3.y*T3.z) T3.Qv=q:=by rw[thlenA3,thlenA2,thlenA1];have h0:oL (s.y*s.z) s.Qv=oL (S3.y*S3.z) S3.other:=rfl;rw[h0,g7,g8,g9];have h1:oL (r.y*r.z) r.other=l:=U.Qs hℓ;rw[h1];dsimp[q];clear*-;omega
 have e4:T3.d=p+q:=by have n4:s.d=S3.d:=rfl;have n5:r.d=2*l:=rfl;rw[thd3,thd2,thd1,n4,p6,p7,p8,n5];dsimp[p,q];clear*-;omega
 have c6:fC (T3.y*T3.z)={p,q} :=
  Z64 (T3.y*T3.z) T3.other T3.Qv
   (λ h=>T3.Qq h.symm) (λ x=>(T3.Qf x).symm) b6 b5
 have e0:Transitive (T3.y*T3.z)⁻¹ T3.y T3.z:=by apply Z36 T3.other T3.Qv (λ x=>(T3.Qf x).symm);have g6:T3.y.SameCycle (T3.Jw i0) (T3.V5 i0):=(T3.Qi i0).symm;obtain ⟨n1,p4⟩:=(T3.J2 i0).exists_nat_pow_eq;obtain ⟨n2,p3⟩:=g6.exists_nat_pow_eq;obtain ⟨n3,p2⟩:=(T3.Jn i0).symm.exists_nat_pow_eq;let G:=Subgroup.closure ({(T3.y*T3.z)⁻¹,T3.y,T3.z}:Set (Perm (Fin T3.d)));have q4:(T3.y*T3.z)⁻¹∈G:=Subgroup.subset_closure (by simp);have m0:T3.y∈G:=Subgroup.subset_closure (by simp);have n8:T3.z∈G:=Subgroup.subset_closure (by simp);have g5:T3.y*T3.z∈G:=G.mul_mem m0 n8;refine ⟨(T3.y*T3.z)^n3*T3.y^n2*(T3.y*T3.z)^n1,G.mul_mem (G.mul_mem (G.pow_mem g5 n3) (G.pow_mem m0 n2)) (G.pow_mem g5 n1),?_⟩;simp only[pM,p4,p3,p2]
 have d4:(T3.Jy.map (oL T3.y):MN) =
   ofList WP+R a6 1:=by
  rw[thoth3,thoth2,thoth1];exact b9
 have d3:((T3.V9 ++ T3.V7).map (oL T3.y):MN) =
   ofList WQ+R b4 1:=by
  rw[map_append]
  have e5:((T3.V9.map (oL T3.y) ++ T3.V7.map (oL T3.y)):MN) =
    (T3.V9.map (oL T3.y):MN)+(T3.V7.map (oL T3.y):MN) :=
   coe_add _ _
  rw[e5,thdone3,thdone2,thdone1];simp only[s,map_nil,coe_nil,zA]
  have b7:(T3.V7.map (oL T3.y):MN)=R b4 1:=by
   have d9:∀ m∈T3.V7.map (oL T3.y),m=1:=by intro m hm;rcases lM.mp hm with ⟨v,hv,rfl⟩;exact T3.Js v hv
   have e2:(T3.V7.map (oL T3.y)).length=b4:=by simp[thpY3]
   have d8:T3.V7.map (oL T3.y)=List.replicate b4 1 :=
    eq_replicate_iff.mpr ⟨e2,d9⟩
   rw[d8];rfl
  rw[b7]
 let G:GR l p q W0 B0 WP WQ BP BQ a6 b4 b2 d5 :=
  {
   d:=T3.d
   hd:=e4
   y:=T3.y
   z:=T3.z
   p0:=T3.other
   q0:=T3.Qv
   wP:=T3.Jw
   wQ:=T3.V5
   Qw:=T3.Jy
   Qx:=T3.V9 ++ T3.V7
   Qo:=c6
   Qy:=e7
   Qz:=e6
   Va:=e0
   Qq:=λ h=>T3.Qq h.symm
   Qf:=λ x=>(T3.Qf x).symm
   Qr:=b6
   Qs:=b5
   Q3:=T3.J2
   Q4:=T3.Jn
   V0:=λ k=>(T3.Qi k).symm
   Qb:=λ k=>by rw[<- oLsc (T3.Qi k),thby3 k,c0 k]
   Jz:=λ i j e1 h =>
    T3.Jg i j e1 ((T3.Qi i).trans (h.trans (T3.Qi j).symm))
   Jj:=T3.J4
   Jk:=d4
   Je:=T3.J1
   J6:=λ v hv k h =>
    T3.J0 v hv k (h.trans (T3.Qi k).symm)
   Jl:=λ v hv=>by
    rcases mem_append.mp hv with h1 | h2
    · exact T3.Jr v h1
    · exact T3.Jp v h2
   Jm:=d3
   Jf:=T3.Ju
   J7:=T3.Jb
   Ja:=λ u hu v hv h=>T3.J8 v hv u hu h.symm }
 refine ⟨G,?_,?_⟩
 ·
  intro h2 e3 m7;have a8:i1=⟨1,by clear*- h2;omega⟩:=by simp[i1,h2]
  have g3:(r.y*r.z) r.a0=r.a1:=by change (U.y*U.z) (U.wP i0)=U.wP i1;rw[a8];exact U.Qt h2
  have g2:∀ k:Fin l,k.1< l->r.V6 k≠r.a0\/e k=0:=by
   intro k _
   by_cases hk:k=⟨0,hℓ⟩
   · right;rw[hk];exact e3
   ·
    left;intro c8;have c7:r.z.SameCycle (r.V6 k) (r.V6 ⟨0,hℓ⟩):=by rw[c8,<- r.Jv h2]
    exact r.Jh k ⟨0,hℓ⟩ hk c7
  have g1:(S1.y*S1.z) S1.a0=S1.a1:=k2 g2 g3
  have g0:∀ k:Fin l,k.1< l->S1.V5 k≠S1.a1\/o k=0:=by
   intro k _
   by_cases hk:k=⟨1,by clear*- h2;omega⟩
   · right;rw[hk];exact m7
   ·
    left;intro c8;have c7:S1.y.SameCycle (S1.V5 k) (S1.V5 i1):=by rw[c8,S1.Ql]
    have p5:k≠i1:=by rw[a8];exact hk
    exact S1.Jg k i1 p5 c7
  have f9:(S2.y*S2.z) S2.a0=S2.a1:=k1 g0 g1;have f8:(S3.y*S3.z) S3.a0=S3.a1:=k0 f9;have b8:(T3.y*T3.z) T3.b0=T3.b1:=thadjB3 (thadjB2 (thadjB1 f8));have j6:T3.b0=G.wP ⟨0,hℓ⟩:=T3.Qm
  have j5:T3.b1=G.wP ⟨1,by clear*- h2;omega⟩ :=
   T3.Qn.trans (cA T3.Jw a8)
  rw[<- j6,<- j5];exact b8
 ·
  intro h2 e3 m8;have a8:i1=⟨1,by clear*- h2;omega⟩:=by simp[i1,h2]
  have f0:(r.y*r.z) r.b0=r.b1:=by change (U.y*U.z) (U.wQ i1)=U.wQ i0;rw[a8];exact U.Qu h2
  have f7:(s.y*s.z) s.a0=s.a1:=j7 (j8 (j9 f0))
  have f6:∀ k:Fin l,k.1< l->s.V6 k≠s.a0\/a7 k=0:=by
   intro k _
   by_cases hk:k=⟨0,hℓ⟩
   · right;rw[hk];exact e3
   ·
    left;intro c8;have c7:s.z.SameCycle (s.V6 k) (s.V6 ⟨0,hℓ⟩):=by rw[c8,<- s.Jv h2]
    exact s.Jh k ⟨0,hℓ⟩ hk c7
  have f5:(T1.y*T1.z) T1.a0=T1.a1:=thadjA1 f6 f7
  have f4:∀ k:Fin l,k.1< l->T1.V5 k≠T1.a1\/a9 k=0:=by
   intro k _
   by_cases hk:k=⟨0,hℓ⟩
   · right;rw[hk];exact m8
   ·
    left;intro c8;have c7:T1.y.SameCycle (T1.V5 k) (T1.V5 i0):=by rw[c8,T1.Ql]
    exact T1.Jg k i0 hk c7
  have f3:(T2.y*T2.z) T2.a0=T2.a1:=thadjA2 f4 f5;have b8:(T3.y*T3.z) T3.a0=T3.a1:=thadjA3 f3
  have k4:T3.a0=G.wQ ⟨1,by clear*- h2;omega⟩ :=
   T3.Qk.trans (cA T3.V5 a8)
  have k3:T3.a1=G.wQ ⟨0,hℓ⟩:=T3.Ql;rw[<- k4,<- k3];exact b8
lemma Z66:∀(l:ℕ) (o:Fin l->ℕ) (S:ℕ),S<=∑ k:Fin l,o k->∃ f g:Fin l->ℕ,(∀ k,f k+g k=o k)/\(∑ k:Fin l,f k)=S:=by
 intro l;induction l with
 | zero =>
  intro o S hS;simp at hS;subst hS;exact ⟨λ k=>Fin.elim0 k,λ k=>Fin.elim0 k,λ k=>Fin.elim0 k,by simp⟩
 | succ l ih =>
  intro o S hS;rw[Fin.sum_univ_castSucc] at hS;let e:=min S (o (Fin.last l));let j:=S-e;have q:j<=∑ k:Fin l,o k.castSucc:=by dsimp[j,e];omega
  obtain ⟨f0,g0,r,s⟩:=ih (λ k=>o k.castSucc) j q;let f:Fin (l+1)->ℕ:=Fin.lastCases e f0;let g:Fin (l+1)->ℕ:=Fin.lastCases (o (Fin.last l)-e) g0;refine ⟨f,g,?_,?_⟩
  ·
   intro k;refine Fin.lastCases ?_ ?_ k
   · simp only[f,g,Fin.lastCases_last,e];omega
   · intro i;simp only[f,g,Fin.lastCases_castSucc];exact r i
  · rw[Fin.sum_univ_castSucc];simp only[f,Fin.lastCases_castSucc,Fin.lastCases_last,s];dsimp[j,e];omega
def Z67 (x:ℕ):Bool:=decide (2<=x)
lemma Z68 (L:List ℕ) (j:∀ x∈L,1<=x) :
  let ge2:=L.filter Z67;
  let c1:=L.count 1;
  (∀ x∈ge2,2<=x) /\
  (ofList L=ofList ge2+R c1 1) /\
  (ge2.length+c1=L.length) /\
  ((ge2.map (· - 1)).sum=L.sum-L.length):=by
 induction L with
 | nil=>simp
 | cons a L ih =>
  have a5:1<=a:=j a (by simp);have v:∀ x∈L,1<=x:=λ x hx=>j x (lCo a hx);obtain ⟨o,s,a4,a2⟩:=ih v
  have w:L.length<=L.sum:=by
   have u:∀ M:List ℕ,(∀ x∈M,1<=x)->M.length<=M.sum:=by
    intro M hM;induction M with
    | nil=>simp
    | cons b t iht =>
     have hb:1<=b:=hM b (by simp);have ht:=iht (λ x hx=>hM x (lCo b hx));simp;omega
   exact u L v
  by_cases i:2<=a
  ·
   have q:a≠1:=by omega
   have e:(a :: L).count 1=L.count 1:=by rw[List.count_cons,beq_eq_false_iff_ne.mpr q];simp
   refine ⟨?_,?_,?_,?_⟩
   ·
    intro x hx;simp only[List.filter_cons,Z67,decide_eq_true i,↓reduceIte,lC] at hx;rcases hx with rfl | hx'
    · exact i
    · exact o x hx'
   ·
    simp only[List.filter_cons,Z67,decide_eq_true i,↓reduceIte,e]
    rw[show ofList (a :: L)={a}+ofList L from rfl,
      show ofList (a :: L.filter Z67) =
       {a}+ofList (L.filter Z67) from rfl,s]
    abel
   · simp only[List.filter_cons,Z67,decide_eq_true i,↓reduceIte,e,length_cons];omega
   · simp only[List.filter_cons,Z67,decide_eq_true i,↓reduceIte,List.map_cons,List.sum_cons,length_cons];omega
  ·
   have r:a=1:=by omega
   subst r;have e:(1 :: L).count 1=L.count 1+1:=by simp
   refine ⟨?_,?_,?_,?_⟩
   · intro x hx;simp only[List.filter_cons,Z67,show decide (2<=1)=false from rfl,bFt,↓reduceIte] at hx;exact o x hx
   ·
    simp only[List.filter_cons,Z67,show decide (2<=1)=false from rfl,bFt,↓reduceIte,e,rA]
    rw[show ofList (1 :: L)={1}+ofList L from rfl,s,
      show R 1 1={1} from rfl]
    abel
   · simp only[List.filter_cons,Z67,show decide (2<=1)=false from rfl,bFt,↓reduceIte,e,length_cons];omega
   · simp only[List.filter_cons,Z67,show decide (2<=1)=false from rfl,bFt,↓reduceIte,List.sum_cons,length_cons];omega
private lemma Z69 {l p q SW SB SD SE e r i a4 t s a6 a5 b7 b6 c1 c0 c7 c6 c9 c8:ℕ} (hp:l<=p) (hq:l<=q) (v:t<=e) (u:s<=r) (a2:a6<=i) (w:a5<=a4) (b2:b7+c7=t) (a9:b6+c6=s) (b5:c1+c9=a6) (b4:c0+c8=a5) (c5:SD+2*l=SW) (c4:SE+2*l=SB) (c2:SW+e+r=p+q) (c3:SB+i+a4=p+q) (o:t+a6=p-l) (j:s+a5=q-l) (a7:e<=p-l) (d0:p-l<=e+SD) (a8:i<=p-l) (d1:p-l<=i+SE):l+(p-l-i)+(p-l-e)+(e-t)+(i-a6)=p/\l+(SE-(p-l-i))+(SD-(p-l-e))+(r-s)+(a4-a5)=q/\(p-l-i)+(i-a6)=b7+c7/\(p-l-e)+(e-t)=c1+c9/\(SE-(p-l-i))+(a4-a5)=b6+c6/\(SD-(p-l-e))+(r-s)=c0+c8:=by
 have b9:(SE-(p-l-i))+a4=q-l:=by clear*- hp hq c4 c3 a8 d1;omega
 have b8:(SD-(p-l-e))+r=q-l:=by clear*- hp hq c5 c2 a7 d0;omega
 refine ⟨by clear*- hp v a2 o a7 a8;omega,
  by clear*- hq u w j b9 b8;omega,
  by clear*- a2 b2 o a8;omega,
  by clear*- v b5 o a7;omega,
  by clear*- w a9 j b9;omega,
  by clear*- u b4 j b8;omega⟩
lemma Z70 {l:ℕ} (hℓ:0< l) (e:Fin l->ℕ) (S:ℕ) (q:S<=(∑ k:Fin l,e k)-e ⟨0,hℓ⟩):∃ f g:Fin l->ℕ,(∀ k,f k+g k=e k)/\(∑ k:Fin l,f k)=S/\f ⟨0,hℓ⟩=0:=by
 cases l with
 | zero=>omega
 | succ m =>
  have j:(∑ k:Fin (m+1),e k)=e 0+∑ k:Fin m,e k.succ :=
   Fin.sum_univ_succ e
  have q':S<=∑ k:Fin m,e k.succ:=by have s:e ⟨0,hℓ⟩=e 0:=rfl;rw[j,s] at q;omega
  obtain ⟨f0,g0,o,r⟩:=Z66 m (λ k=>e k.succ) S q';let f:Fin (m+1)->ℕ:=Fin.cases 0 f0
  let g:Fin (m+1)->ℕ:=Fin.cases (e 0) g0
  refine ⟨f,g,?_,?_,rfl⟩
  ·
   intro k;refine Fin.cases ?_ ?_ k
   · simp[f,g]
   · intro i;simp[f,g,o i]
  · rw[Fin.sum_univ_succ];simp[f,r]
lemma Z71 {l:ℕ} (hℓ:0< l) (e:Fin l->ℕ) (S:ℕ) (t:e ⟨0,hℓ⟩<=S) (u:S<=∑ k:Fin l,e k):∃ f g:Fin l->ℕ,(∀ k,f k+g k=e k)/\(∑ k:Fin l,f k)=S/\g ⟨0,hℓ⟩=0:=by
 have hS':(∑ k:Fin l,e k)-S<=(∑ k:Fin l,e k)-e ⟨0,hℓ⟩:=by omega
 obtain ⟨g,f,q,i,r⟩:=Z70 hℓ e ((∑ k:Fin l,e k)-S) hS';have o:∀ k,f k+g k=e k:=λ k=>by rw[aCm];exact q k
 have j:(∑ k:Fin l,f k)=S:=by
  have s:(∑ k:Fin l,f k)+(∑ k:Fin l,g k)=∑ k:Fin l,e k:=by rw[<- sD];exact fCg rfl (λ k _=>o k)
  rw[i] at s;omega
 exact ⟨f,g,o,j,r⟩
theorem Z72 {l p q:ℕ} (hℓ:0< l) (hp:l<=p) (hq:l<=q)
  (W0 r:Fin l->ℕ) (c6:∀ k,2<=W0 k) (c9:∀ k,2<=r k)
  (i j e o:List ℕ)
  (f4:∀ w∈i,1<=w) (f3:∀ w∈j,1<=w)
  (f6:∀ b∈e,1<=b) (f5:∀ b∈o,1<=b)
  (f8:(∑ k,W0 k)+i.sum+j.sum=p+q)
  (f9:(∑ k,r k)+e.sum+o.sum=p+q)
  (c0:i.length+e.length=p-l)
  (b9:j.length+o.length=q-l)
  (e3:i.sum<=p-l) (e5:p-l<=i.sum+∑ k,(W0 k-2))
  (e4:e.sum<=p-l) (e6:p-l<=e.sum+∑ k,(r k-2))
  (b8:p-l=0\/i.sum< p-l\/e.sum< p-l)
  (b7:q-l=0\/p-l< i.sum+∑ k,(W0 k-2)\/p-l< e.sum+∑ k,(r k-2))
  (b5:Bool) :
  let WP:=i.filter Z67;
  let WQ:=j.filter Z67;
  let BP:=e.filter Z67;
  let BQ:=o.filter Z67;
  ∃(G:GR l p q W0 r WP WQ BP BQ (i.count 1) (j.count 1) (e.count 1) (o.count 1)),
   (b5=true->∀(h2:2<=l),
    r ⟨0,by omega⟩ - 2<=(∑ k,(r k-2))-(p-l-e.sum) ->
    W0 ⟨1,by omega⟩=2 ->
    (G.y*G.z) (G.wP ⟨0,by omega⟩)=G.wP ⟨1,by omega⟩) /\
   (b5=false->∀(h2:2<=l),
    r ⟨0,by omega⟩ - 2<=p-l-e.sum ->
    W0 ⟨0,by omega⟩=2 ->
    (G.y*G.z) (G.wQ ⟨1,by omega⟩)=G.wQ ⟨0,by omega⟩):=by
 obtain ⟨d8,_,d7,c5⟩:=Z68 i f4;obtain ⟨d6,_,d5,c4⟩:=Z68 j f3;obtain ⟨e2,_,e1,c8⟩:=Z68 e f6;obtain ⟨e0,_,d9,c7⟩:=Z68 o f5
 have v:∀(L:List ℕ),(∀ x∈L,1<=x)->L.length<=L.sum:=by
  intro L hL;induction L with
  | nil=>simp
  | cons a t ih =>
   have ha:=hL a (by simp);have ht:=ih (λ x hx=>hL x (lCo a hx));simp;clear*- ha ht;omega
 have g3:(∑ k:Fin l,(W0 k-2))+2*l=∑ k:Fin l,W0 k:=by
  have h1:∑ k:Fin l,((W0 k-2)+2)=∑ k:Fin l,W0 k :=
   fCg rfl (λ k _=>nS (c6 k))
  rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have g2:(∑ k:Fin l,(r k-2))+2*l=∑ k:Fin l,r k:=by
  have h1:∑ k:Fin l,((r k-2)+2)=∑ k:Fin l,r k :=
   fCg rfl (λ k _=>nS (c9 k))
  rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have a2:=Z69 hp hq
  (v i f4) (v j f3)
  (v e f6) (v o f5)
  d7 d5 e1 d9 g3 g2 f8 f9 c0 b9 e3 e5 e4 e6
 obtain ⟨c2,b6,a6,a4⟩ :=
  Z66 l (λ k=>W0 k-2) (p-l-i.sum)
   (Nat.sub_le_of_le_add (by rw[aCm];exact e5))
 have a7:p-l-e.sum<=∑ k:Fin l,(r k-2) :=
  Nat.sub_le_of_le_add (by rw[aCm];exact e6)
 have d2:∃ u s:Fin l->ℕ,(∀ k,u k+s k=r k-2)/\(∑ k:Fin l,u k)=p-l-e.sum/\(b5=true->r ⟨0,hℓ⟩ - 2<=(∑ k,(r k-2))-(p-l-e.sum)->u ⟨0,hℓ⟩=0) /\
   (b5=false->r ⟨0,hℓ⟩ - 2<=p-l-e.sum->s ⟨0,hℓ⟩=0):=by
  cases b5
  ·
   by_cases d3:r ⟨0,hℓ⟩ - 2<=p-l-e.sum
   · obtain ⟨u,s,b4,a8,h0⟩:=Z71 hℓ (λ k=>r k-2) _ d3 a7;exact ⟨u,s,b4,a8,(λ h=>by cases h),(λ _ _=>h0)⟩
   · obtain ⟨u,s,b4,a8⟩:=Z66 l (λ k=>r k-2) _ a7;exact ⟨u,s,b4,a8,(λ h=>by cases h),(λ _ h=>False.elim (d3 h))⟩
  ·
   by_cases d3:r ⟨0,hℓ⟩ - 2<=(∑ k:Fin l,(r k-2))-(p-l-e.sum)
   ·
    have g8:p-l-e.sum<=(∑ k:Fin l,(r k-2))-(r ⟨0,hℓ⟩ - 2):=by
     have c1:∀ {a b c:ℕ},a<=b->c<=b-a->a<=b-c:=by clear*-;omega
     exact c1 a7 d3
    obtain ⟨u,s,b4,a8,h0⟩:=Z70 hℓ (λ k=>r k-2) _ g8;exact ⟨u,s,b4,a8,(λ _ _=>h0),(λ h=>by cases h)⟩
   · obtain ⟨u,s,b4,a8⟩:=Z66 l (λ k=>r k-2) _ a7;exact ⟨u,s,b4,a8,(λ _ h=>False.elim (d3 h)),(λ h=>by cases h)⟩
 obtain ⟨u,s,c3,a5,g1,g0⟩:=d2
 have a9:(∑ k:Fin l,b6 k)=(∑ k:Fin l,(W0 k-2))-(p-l-i.sum):=by
  have h1:(∑ k:Fin l,c2 k)+(∑ k:Fin l,b6 k)=∑ k:Fin l,(W0 k-2):=by rw[<- sD];exact fCg rfl (λ k _=>a6 k)
  rw[a4] at h1;exact Nat.eq_sub_of_add_eq' h1
 have b2:(∑ k:Fin l,s k)=(∑ k:Fin l,(r k-2))-(p-l-e.sum):=by
  have h1:(∑ k:Fin l,u k)+(∑ k:Fin l,s k)=∑ k:Fin l,(r k-2):=by rw[<- sD];exact fCg rfl (λ k _=>c3 k)
  rw[a5] at h1;exact Nat.eq_sub_of_add_eq' h1
 have d1:l+(∑ k:Fin l,u k)+(∑ k:Fin l,c2 k) +
   ((i.filter Z67).map (· - 1)).sum+((e.filter Z67).map (· - 1)).sum=p:=by
  rw[a5,a4,c5,c8];exact a2.1
 have d0:l+(∑ k:Fin l,s k)+(∑ k:Fin l,b6 k) +
   ((j.filter Z67).map (· - 1)).sum+((o.filter Z67).map (· - 1)).sum=q:=by
  rw[b2,a9,c4,c7];exact a2.2.1
 have f0:(∑ k:Fin l,u k)+((e.filter Z67).map (· - 1)).sum =
   (i.filter Z67).length+i.count 1:=by
  rw[a5,c8];exact a2.2.2.1
 have e8:(∑ k:Fin l,c2 k)+((i.filter Z67).map (· - 1)).sum =
   (e.filter Z67).length+e.count 1:=by
  rw[a4,c5];exact a2.2.2.2.1
 have e9:(∑ k:Fin l,s k)+((o.filter Z67).map (· - 1)).sum =
   (j.filter Z67).length+j.count 1:=by
  rw[b2,c7];exact a2.2.2.2.2.1
 have e7:(∑ k:Fin l,b6 k)+((j.filter Z67).map (· - 1)).sum =
   (o.filter Z67).length+o.count 1:=by
  rw[a9,c4];exact a2.2.2.2.2.2
 have b8':(i.filter Z67=[]/\e.filter Z67=[]) \/
   0< (∑ k:Fin l,u k)+(∑ k:Fin l,c2 k):=by
  rw[a5,a4];rcases b8 with h0 | h1 | h2
  · left;have c6':i.length=0:=Nat.eq_zero_of_add_eq_zero_right (c0.trans h0);have c9':e.length=0:=Nat.eq_zero_of_add_eq_zero_left (c0.trans h0);rw[eN c6',eN c9'];simp
  · right;exact Nat.add_pos_right _ (Nat.sub_pos_of_lt h1)
  · right;exact Nat.add_pos_left (Nat.sub_pos_of_lt h2) _
 have b7':(j.filter Z67=[]/\o.filter Z67=[]) \/
   0< (∑ k:Fin l,s k)+(∑ k:Fin l,b6 k):=by
  rw[b2,a9];rcases b7 with h0 | h1 | h2
  · left;have c6':j.length=0:=Nat.eq_zero_of_add_eq_zero_right (b9.trans h0);have c9':o.length=0:=Nat.eq_zero_of_add_eq_zero_left (b9.trans h0);rw[eN c6',eN c9'];simp
  ·
   right;have c1:∀ {a b c:ℕ},a<=b->b< a+c->0< c-(b-a):=by clear*-;omega
   exact Nat.add_pos_right _ (c1 e3 h1)
  ·
   right;have c1:∀ {a b c:ℕ},a<=b->b< a+c->0< c-(b-a):=by clear*-;omega
   exact Nat.add_pos_left (c1 e4 h2) _
 have d4:(λ k:Fin l=>2+c2 k+b6 k)=W0:=by funext k;have h1:=a6 k;have h2:=c6 k;clear*- h1 h2;omega
 have f7:(λ k:Fin l=>2+u k+s k)=r:=by funext k;have h1:=c3 k;have h2:=c9 k;clear*- h1 h2;omega
 obtain ⟨G0,f2,f1⟩:=Z65 hℓ c2 b6 u s
  (i.filter Z67) (j.filter Z67)
  (e.filter Z67) (o.filter Z67)
  (i.count 1) (j.count 1) (e.count 1) (o.count 1)
  d8 d6 e2 e0
  f0 e8 b8' e9 e7 b7'
 let G:GR l p q W0 r
   (i.filter Z67) (j.filter Z67)
   (e.filter Z67) (o.filter Z67)
   (i.count 1) (j.count 1) (e.count 1) (o.count 1) :=
  {
   d:=G0.d
   hd:=G0.hd.trans (by rw[d1,d0])
   y:=G0.y
   z:=G0.z
   p0:=G0.p0
   q0:=G0.q0
   wP:=G0.wP
   wQ:=G0.wQ
   Qw:=G0.Qw
   Qx:=G0.Qx
   Qo:=by rw[G0.Qo,d1,d0]
   Qy:=by rw[G0.Qy,d4]
   Qz:=by rw[G0.Qz,f7]
   Va:=G0.Va
   Qq:=G0.Qq
   Qf:=G0.Qf
   Qr:=by rw[G0.Qr,d1]
   Qs:=by rw[G0.Qs,d0]
   Q3:=G0.Q3
   Q4:=G0.Q4
   V0:=G0.V0
   Qb:=λ k=>by rw[G0.Qb k];exact congrFun d4 k
   Jz:=G0.Jz
   Jj:=G0.Jj
   Jk:=G0.Jk
   Je:=G0.Je
   J6:=G0.J6
   Jl:=G0.Jl
   Jm:=G0.Jm
   Jf:=G0.Jf
   J7:=G0.J7
   Ja:=G0.Ja }
 refine ⟨G,?_,?_⟩
 ·
  intro hw h2 g9 g6;have g4:c2 ⟨1,by clear*- h2;omega⟩=0:=by have h1:=a6 ⟨1,by clear*- h2;omega⟩;clear*- h1 g6;omega
  exact f2 h2 (g1 hw g9) g4
 ·
  intro hw h2 h3 g7;have g5:b6 ⟨0,hℓ⟩=0:=by have h1:=a6 ⟨0,hℓ⟩;clear*- h1 g7;omega
  exact f1 h2 (g0 hw h3) g5
lemma Z73 {l p q:ℕ} {u B0:Fin l->ℕ} {t s w v:List ℕ} {r o j i:ℕ} {b c:MN} (G:GR l p q u B0 t s w v r o j i) (hb:ofList (ofFn u)+ofList t+R r 1+ofList s+R o 1=b) (hc:ofList (ofFn B0)+ofList w+R j 1+ofList v+R i 1=c):Rlz (p+q) {p,q} b c:=by
 classical
 have e:Rlz G.d {p,q} b c:=by
  refine ⟨(G.y*G.z)⁻¹,G.y,G.z,?_,?_,?_,by group,G.Va⟩
  · rw[Z13,G.Qo]
  · rw[G.Qy,hb]
  · rw[G.Qz,hc]
 rcases G with ⟨d,hd,_⟩
 subst hd;exact e
lemma Z74 {d:ℕ} {a b c:MN} (h:Rlz d a b c):Rlz d a c b:=by
 classical
 obtain ⟨x,y,z,hx,hy,hz,e,q⟩:=h;refine ⟨x⁻¹,z⁻¹,y⁻¹,?_,?_,?_,?_,?_⟩
 · rw[Z13,hx]
 · rw[Z13,hz]
 · rw[Z13,hy]
 ·
  calc x⁻¹*z⁻¹*y⁻¹=(y*z*x)⁻¹:=by group
   _= (x⁻¹*(x*y*z)*x)⁻¹:=by group
   _= 1:=by rw[e];group
 ·
  intro i j;obtain ⟨g,hg,r⟩:=q i j
  have o:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) <=
    Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
   rw[Subgroup.closure_le];intro u hu;rcases hu with h | h | h
   · rw[h];simpa using (Subgroup.closure _).inv_mem (Subgroup.subset_closure (show x⁻¹∈_ by simp))
   · rw[h];simpa using (Subgroup.closure _).inv_mem (Subgroup.subset_closure (show y⁻¹∈_ by simp))
   · rw[h];simpa using (Subgroup.closure _).inv_mem (Subgroup.subset_closure (show z⁻¹∈_ by simp))
  exact ⟨g,o hg,r⟩
lemma Z75 (o:List ℕ) (e:ℕ):∃ picked skipped:List ℕ,(ofList picked+ofList skipped=ofList o)/\picked.sum<=e/\(∀ x∈skipped,e< picked.sum+x):=by
 induction o generalizing e with
 | nil=>exact ⟨[],[],by simp,by simp,by simp⟩
 | cons a rest ih =>
  by_cases r:a<=e
  ·
   obtain ⟨p,s,j,q,i⟩:=ih (e-a);refine ⟨a :: p,s,?_,?_,?_⟩
   ·
    rw[show ofList (a :: p)={a}+ofList p from rfl,
     show ofList (a :: rest)={a}+ofList rest from rfl,<- j]
    abel
   · simp;omega
   · intro x hx;have:=i x hx;simp;omega
  ·
   obtain ⟨p,s,j,q,i⟩:=ih e;refine ⟨p,a :: s,?_,q,?_⟩
   ·
    rw[show ofList (a :: s)={a}+ofList s from rfl,
     show ofList (a :: rest)={a}+ofList rest from rfl,<- j]
    abel
   ·
    intro x hx;rcases lC.mp hx with rfl | hx'
    · omega
    · exact i x hx'
lemma Z76 (m:MN):∃ L:List ℕ,ofList L=m/\L.Pairwise (·>=·):=by
 classical
 refine ⟨m.sort (·>=·),Multiset.sort_eq m (·>=·),Multiset.pairwise_sort m (·>=·)⟩
lemma Z77 {a:ℕ} {rest:List ℕ} (h:(a :: rest).Pairwise (·>=·)) :
 ∀ x∈rest,x<=a:=(pW.mp h).1
lemma Z78 {L:List ℕ} {l p q:ℕ}
  (f1:L.Pairwise (·>=·)) (e1:∀ x∈L,1<=x)
  (e0:L.sum=p+q) (e4:(ofList L).gcd=1)
  (hℓ_pos:0< l) (hℓ_lt_q:l< q) (c6:q<=p)
  (hℓ_le_len:l<=L.length)
  (c8:∀ x∈L.take l,2<=x) :
  let B0:=L.take l;
  let rem:=L.drop l;
  let E:=(B0.map (· - 2)).sum;
  ∃ BP BQ:List ℕ,
   ofList BP+ofList BQ=ofList rem /\
   BP.sum<=p-l/\p-l<=BP.sum+E:=by
 classical
 intro B0 rem E;have j:B0.length=l:=length_take_of_le hℓ_le_len;have b4:B0.sum+rem.sum=p+q:=by rw[<- sum_append,tAd,e0]
 have d9:E+2*l=B0.sum:=by
  have o:∀(K:List ℕ),(∀ x∈K,2<=x)->(K.map (· - 2)).sum+2*K.length=K.sum:=by
   intro K hK;induction K with
   | nil=>simp
   | cons a t ih =>
    have ha:=hK a (by simp);have ht:=ih (λ x hx=>hK x (lCo a hx));simp;clear*- ha ht;omega
  have:=o B0 c8;rw[j] at this;exact this
 obtain ⟨BP,BQ,b9,e8,c4⟩:=Z75 rem (p-l);by_cases a5:p-l<=BP.sum+E
 · exact ⟨BP,BQ,b9,e8,a5⟩
 have w:BP.sum+BQ.sum=rem.sum:=by
  have o:(ofList BP+ofList BQ).sum=(ofList rem).sum :=
   cA Multiset.sum b9
  simpa using o
 have d5:BQ≠[]:=by intro e2;subst e2;simp at w;clear*- w b4 d9 a5 hℓ_lt_q c6;omega
 have b2:∀ y∈BQ,E+2<=y:=by intro y hy;have o:=c4 y hy;clear*- o a5;omega
 have i:∀ x∈B0,∀ y∈rem,y<=x:=by
  have e6:=pairwise_append.mp (by rwa[tAd]:(B0 ++ rem).Pairwise (·>=·))
  exact e6.2.2
 obtain ⟨y0,v⟩:=List.exists_mem_of_ne_nil BQ d5
 have r:y0∈rem:=by
  have o:y0∈ofList rem:=by rw[<- b9];exact mMa.mpr (Or.inr v)
  exact o
 have a6:E+2<=y0:=b2 y0 v
 have b6:∀ u∈L,u<=y0:=by
  have f2:l*(y0-2)<=E:=by
   have o:∀(K:List ℕ),(∀ x∈K,y0<=x)->K.length*(y0-2)<=(K.map (· - 2)).sum:=by
    intro K hK;induction K with
    | nil=>simp
    | cons a t ih =>
     have ha:=hK a (by simp);have ht:=ih (λ x hx=>hK x (lCo a hx));simp[Nat.succ_mul];clear*- ha ht;omega
   have:=o B0 (λ x hx=>i x hx y0 r);rw[j] at this;exact this
  have a4:∀ x∈B0,x=y0:=by
   intro x hx;have d8:y0<=x:=i x hx y0 r
   have c9:x-2+(l-1)*(y0-2)<=E:=by
    have b5:x-2∈ofList (B0.map (· - 2)) :=
     mem_coe.mpr (List.mem_map_of_mem hx)
    have d2:=mEas b5;have d7:E=((ofList (B0.map (· - 2))).erase (x-2)).sum+(x-2):=by have:=cA Multiset.sum d2;simpa[E] using this.symm
    have c0:∀ m∈(ofList (B0.map (· - 2))).erase (x-2),y0-2<=m:=by
     intro m hm;have hm':m∈B0.map (· - 2):=mMe hm;rcases lM.mp hm' with ⟨z,hz,rfl⟩
     have o:=i z hz y0 r;clear*- o;omega
    have c3:((ofList (B0.map (· - 2))).erase (x-2)).card=l-1:=by rw[card_erase_of_mem b5];simp[j]
    have c5:(l-1)*(y0-2)<=((ofList (B0.map (· - 2))).erase (x-2)).sum:=by have:=Multiset.card_nsmul_le_sum c0;rw[c3,sM] at this;exact this
    clear*- d7 c5;omega
   have e7:(l-1)*(y0-2)>=0:=nZ _
   clear*- d8 c9 a6 e7;omega
  intro u hu;rw[<- tAd l L] at hu;rcases mem_append.mp hu with o | h2
  · exact le_of_eq (a4 u o)
  ·
   obtain ⟨x0,b8⟩:=List.exists_mem_of_ne_nil B0 (by intro h;rw[h] at j;simp at j;clear*- j hℓ_pos;omega)
   calc u<=x0:=i x0 b8 u h2
    _= y0:=a4 x0 b8
 have d1:∃ e∈L,e< y0:=by
  by_contra d4
  push Not at d4;have c7:∀ u∈L,u=y0:=λ u hu=>le_antisymm (b6 u hu) (d4 u hu);have d3:y0 ∣ (ofList L).gcd:=by rw[Multiset.dvd_gcd];intro u hu;have hu':u∈L:=hu;rw[c7 u hu']
  rw[e4] at d3;have o:=Nat.le_of_dvd Nat.one_pos d3;clear*- o a6;omega
 obtain ⟨e,a8,s⟩:=d1
 have a2:e∈rem:=by
  rw[<- tAd l L] at a8;rcases mem_append.mp a8 with o | h2
  · have h2:=i e o y0 r;clear*- h2 s;omega
  · exact h2
 have a7:y0=E+2:=by
  obtain ⟨x0,b8⟩:=List.exists_mem_of_ne_nil B0 (by intro h;rw[h] at j;simp at j;clear*- j hℓ_pos;omega);have d0:y0<=x0:=i x0 b8 y0 r
  have b5:x0-2∈ofList (B0.map (· - 2)) :=
   mem_coe.mpr (List.mem_map_of_mem b8)
  have e3:x0-2<=E:=Multiset.le_sum_of_mem b5;clear*- d0 e3 a6;omega
 have c2:e∈BP:=by
  have o:e∈ofList BP+ofList BQ:=by rw[b9];exact a2
  rcases mMa.mp o with f0 | e9
  · exact f0
  · have h2:=b2 e e9;clear*- h2 a7 s;omega
 have c1:ofList BP=(ofList BP).erase e+{e} :=
  (mEas (show e∈ofList BP from c2)).symm
 have d6:ofList BQ=(ofList BQ).erase y0+{y0} :=
  (mEas (show y0∈ofList BQ from v)).symm
 let BP':=((ofList BP).erase e+{y0}).toList;let BQ':=((ofList BQ).erase y0+{e}).toList
 have a9':BP'.sum+e=BP.sum+y0:=by
  have o:(ofList BP').sum=((ofList BP).erase e).sum+y0:=by simp[BP']
  have h2:(ofList BP).sum=((ofList BP).erase e).sum+e:=by have:=cA Multiset.sum c1;simpa using this
  simp at o h2;clear*- o h2;omega
 refine ⟨BP',BQ',?_,?_,?_⟩
 ·
  simp only[BP',BQ',coe_toList]
  calc ((ofList BP).erase e+{y0})+((ofList BQ).erase y0+{e})
   = ((ofList BP).erase e+{e})+((ofList BQ).erase y0+{y0}):=by abel
   _= ofList BP+ofList BQ:=by rw[<- c1,<- d6]
   _= ofList rem:=b9
 ·
  have b7:1<=e:=e1 e (by
   rw[<- tAd l L];exact mem_append_right _ a2)
  clear*- a9' b7 a5 a7;omega
 · have e5:=c4 y0 v;clear*- a9' e5 s a7;omega
theorem Z79 {p q:ℕ} (hq:1<=q) (d1:q<=p) {b c:MN} (hb:Branch (p+q) b) (hc:Branch (p+q) c) (e8:b.card+c.card=p+q):Rlz (p+q) {p,q} b c:=by
 classical
 obtain ⟨Lb,b2,b8⟩:=Z76 b;obtain ⟨Lc,b7,b6⟩:=Z76 c;have c9:∀ x∈Lb,1<=x:=λ x hx=>hb.1 x (b2▸hx);have c8:∀ x∈Lc,1<=x:=λ x hx=>hc.1 x (b7▸hx);have g5:Lb.sum=p+q:=by have:=hb.2.1;rw[<- b2] at this;simpa using this
 have g3:Lc.sum=p+q:=by have:=hc.2.1;rw[<- b7] at this;simpa using this
 have d2:Lb.length+Lc.length=p+q:=by rw[<- b2,<- b7] at e8;simpa using e8
 let e:=(Lb.filter Z67).length;let s2:=(Lc.filter Z67).length
 have s1:0< e:=by
  obtain ⟨n,hn,k3⟩:=hb.2.2.1;have hn':n∈Lb:=by rw[<- mem_coe,b2];exact hn
  have m4:n∈Lb.filter Z67 :=
   List.mem_filter.mpr ⟨hn',by simp[Z67];clear*- k3;omega⟩
  exact List.length_pos_of_mem m4
 have s0:0< s2:=by
  obtain ⟨n,hn,k3⟩:=hc.2.2.1;have hn':n∈Lc:=by rw[<- mem_coe,b7];exact hn
  have m4:n∈Lc.filter Z67 :=
   List.mem_filter.mpr ⟨hn',by simp[Z67];clear*- k3;omega⟩
  exact List.length_pos_of_mem m4
 have a6:∀(L:List ℕ),L.Pairwise (·>=·)->(∀ x∈L,1<=x) ->
   let k:=(L.filter Z67).length;k<=L.length/\(∀ x∈L.take k,2<=x)/\(∀ x∈L.drop k,x=1):=by
  intro L q6 m2;induction L with
  | nil=>simp
  | cons a t ih =>
   have r5:=pW.mp q6;have n3:1<=a:=m2 a (by simp);obtain ⟨s9,s5,t0⟩:=ih r5.2 (λ x hx=>m2 x (lCo a hx));by_cases f3:2<=a
   ·
    simp only[List.filter_cons,Z67,decide_eq_true f3,↓reduceIte,length_cons,List.take_succ_cons,List.drop_succ_cons];refine ⟨Nat.succ_le_succ s9,?_,t0⟩;intro x hx;rcases lC.mp hx with rfl | hx'
    · exact f3
    · exact s5 x hx'
   ·
    have k6:a=1:=by clear*- n3 f3;omega
    have n2:∀ x∈t,x=1:=λ x hx=>by have u:=r5.1 x hx;have h2:=m2 x (lCo a hx);clear*- u h2 k6;omega
    have k5:t.filter Z67=[]:=by rw[filter_eq_nil_iff];intro x hx;rw[n2 x hx];simp[Z67]
    have g9:decide (2<=a)=false:=decide_eq_false f3;simp only[List.filter_cons,Z67,g9,bFt,↓reduceIte,k5,List.length_nil,List.take_zero,List.drop_zero];refine ⟨nZ _,by simp,?_⟩
    intro x hx;rcases lC.mp hx with rfl | hx'
    · exact k6
    · exact n2 x hx'
 obtain ⟨e9,c7,q9⟩:=a6 Lb b8 c9;obtain ⟨e7,f6,q8⟩:=a6 Lc b6 c8
 have n6:(∃ x∈Lb,3<=x)\/(∃ y∈Lc,3<=y):=by
  by_contra p6
  push Not at p6;have g6:∀ x∈Lb,x<=2:=λ x hx=>by have u:=p6.1 x hx;clear*- u;omega
  have n9:∀ y∈Lc,y<=2:=λ y hy=>by have u:=p6.2 y hy;clear*- u;omega
  have e3:∀(L:List ℕ),(∀ x∈L,1<=x)->(∀ x∈L,x<=2) ->
    L.sum=L.length+(L.filter Z67).length:=by
   intro L u h2;induction L with
   | nil=>simp
   | cons a t ih =>
    have n3:=u a (by simp);have f3:=h2 a (by simp)
    have r4:=ih (λ x hx=>u x (lCo a hx))
     (λ x hx=>h2 x (lCo a hx))
    by_cases h:2<=a
    · simp[Z67,decide_eq_true h];clear*- n3 f3 r4 h;omega
    · simp[Z67,decide_eq_false h];clear*- n3 f3 r4 h;omega
  have s7:=e3 Lb c9 g6;have s6:=e3 Lc c8 n9;have p5:e=Lb.length:=by clear*- s7 s6 g5 g3 d2 e9 e7;dsimp[e] at *;omega
  have q7:∀ x∈Lb,x=2:=by
   intro x hx;have u:x∈Lb.take e:=by rw[p5,List.take_length];exact hx
   exact le_antisymm (g6 x hx) (c7 x u)
  have n1:2 ∣ b.gcd:=by
   rw[Multiset.dvd_gcd];intro x hx;have hx':x∈Lb:=by rw[<- mem_coe,b2];exact hx
   rw[q7 x hx']
  rw[hb.2.2.2] at n1;clear*- n1;omega
 by_cases f2:q<=e/\q<=s2
 ·
  rcases f2 with ⟨g8,g7⟩
  let s:=Lb.take q;let r:=Lc.take q;let o:=Lb.drop q;let j:=Lc.drop q;have c1:s.length=q:=length_take_of_le (le_trans g8 e9);have c4:r.length=q:=length_take_of_le (le_trans g7 e7);let W0:Fin q->ℕ:=λ k=>s.get ⟨k.1,by rw[c1];exact k.2⟩
  let B0:Fin q->ℕ:=λ k=>r.get ⟨k.1,by rw[c4];exact k.2⟩
  have b5:ofFn W0=s:=by apply lEg (by simp[c1]);intro i p8 p7;simp[W0]
  have a9:ofFn B0=r:=by apply lEg (by simp[c4]);intro i p8 p7;simp[B0]
  have c2:∀ k:Fin q,2<=W0 k:=λ k=>by
   have hm:W0 k∈s:=get_mem _ _
   have hm':W0 k∈Lb.take e:=by
    have e6:Lb.take q=(Lb.take e).take q:=by rw[take_take,Nat.min_eq_left g8]
    rw[show s=Lb.take q from rfl,e6] at hm;exact mem_of_mem_take hm
   exact c7 _ hm'
  have c5:∀ k:Fin q,2<=B0 k:=λ k=>by
   have hm:B0 k∈r:=get_mem _ _
   have hm':B0 k∈Lc.take s2:=by
    have e6:Lc.take q=(Lc.take s2).take q:=by rw[take_take,Nat.min_eq_left g7]
    rw[show r=Lc.take q from rfl,e6] at hm;exact mem_of_mem_take hm
   exact f6 _ hm'
  have e4:(∑ k:Fin q,W0 k)=s.sum:=by rw[<- b5,lSo]
  have e5:(∑ k:Fin q,B0 k)=r.sum:=by rw[<- a9,lSo]
  have d3:(∑ k:Fin q,W0 k)+o.sum+([]:List ℕ).sum=p+q:=by rw[e4];simp only[sum_nil,aZ];rw[<- sum_append,tAd,g5]
  have d4:(∑ k:Fin q,B0 k)+j.sum+([]:List ℕ).sum=p+q:=by rw[e5];simp only[sum_nil,aZ];rw[<- sum_append,tAd,g3]
  have p9:o.length+j.length=p-q:=by simp only[o,j,length_drop];clear*- g8 e9 g7 e7 d2;omega
  have j6:(∑ k:Fin q,(W0 k-2))+2*q=∑ k:Fin q,W0 k:=by have u:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c2 k));rw[sD] at u;simpa[fSn,sM,mC] using u
  have j5:(∑ k:Fin q,(B0 k-2))+2*q=∑ k:Fin q,B0 k:=by have u:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c5 k));rw[sD] at u;simpa[fSn,sM,mC] using u
  have p2:0< (∑ k:Fin q,(W0 k-2))+(∑ k:Fin q,(B0 k-2)):=by
   rcases n6 with ⟨x,hx,s4⟩ | ⟨y,hy,s3⟩
   ·
    have n5:3<=W0 ⟨0,hq⟩:=by
     cases f8:Lb with
     | nil=>rw[f8] at hx;simp at hx
     | cons a rest =>
      have j4:x<=a:=by
       rw[f8] at hx b8;rcases lC.mp hx with rfl | hx'
       · exact le_refl _
       · exact Z77 b8 x hx'
      have h0:W0 ⟨0,hq⟩=a:=by dsimp[W0,s];simp only[List.getElem_take,f8,List.getElem_cons_zero]
      rw[h0];exact le_trans s4 j4
    have u:W0 ⟨0,hq⟩ - 2<=∑ k:Fin q,(W0 k-2) :=
     Finset.single_le_sum (f:=λ k:Fin q=>W0 k-2) (λ _ _=>nZ _) (fMu _)
    clear*- n5 u;omega
   ·
    have n7:3<=B0 ⟨0,hq⟩:=by
     cases f7:Lc with
     | nil=>rw[f7] at hy;simp at hy
     | cons a rest =>
      have j4:y<=a:=by
       rw[f7] at hy b6;rcases lC.mp hy with rfl | hy'
       · exact le_refl _
       · exact Z77 b6 y hy'
      have h0:B0 ⟨0,hq⟩=a:=by dsimp[B0,r];simp only[List.getElem_take,f7,List.getElem_cons_zero]
      rw[h0];exact le_trans s3 j4
    have u:B0 ⟨0,hq⟩ - 2<=∑ k:Fin q,(B0 k-2) :=
     Finset.single_le_sum (f:=λ k:Fin q=>B0 k-2) (λ _ _=>nZ _) (fMu _)
    clear*- n7 u;omega
  have u:(∑ k:Fin q,(W0 k-2))+2*q=∑ k:Fin q,W0 k:=j6;have h2:(∑ k:Fin q,(B0 k-2))+2*q=∑ k:Fin q,B0 k:=j5;simp only[sum_nil,aZ] at d3 d4
  obtain ⟨G,_,_⟩:=Z72 hq d1 (le_refl q) W0 B0 c2 c5
   o [] j []
   (λ w hw=>c9 w (mem_of_mem_drop hw)) (by simp)
   (λ v hv=>c8 v (mem_of_mem_drop hv)) (by simp)
   (by simp[d3]) (by simp[d4]) p9 (by simp)
   (by clear*- d3 u d1;omega) (by clear*- d3 u d1;omega)
   (by clear*- d4 h2 d1;omega) (by clear*- d4 h2 d1;omega)
   (by clear*- d3 d4 u h2 p2 d1;omega) (Or.inl (by clear*-;omega)) true
  apply Z73 G
  · have f5:=Z68 o (λ w hw=>c9 w (mem_of_mem_drop hw));rw[b5,<- b2];simp only[filter_nil,count_nil,coe_nil,mRz,aZ];rw[aA,<- f5.2.1];exact (coe_add _ _).symm.trans (cA ofList (tAd q Lb))
  · have g0:=Z68 j (λ v hv=>c8 v (mem_of_mem_drop hv));rw[a9,<- b7];simp only[filter_nil,count_nil,coe_nil,mRz,aZ];rw[aA,<- g0.2.1];exact (coe_add _ _).symm.trans (cA ofList (tAd q Lc))
 ·
  have k7:∀(b' c':MN),Branch (p+q) b'->Branch (p+q) c'->b'.card+c'.card=p+q->∀(Lb' Lc':List ℕ),ofList Lb'=b'->ofList Lc'=c'->Lb'.Pairwise (·>=·)->Lc'.Pairwise (·>=·)->∀(e' s2':ℕ),e'=(Lb'.filter Z67).length->s2'=(Lc'.filter Z67).length ->
    e'< q->e'<=s2'->Rlz (p+q) {p,q} b' c':=by
   intro b' c' hb' hc' e8' Lb' Lc' a8' a7' r0 n4 e' s2' k2 p4 b9 a5;have r3:∀ x∈Lb',1<=x:=λ x hx=>hb'.1 x (a8'▸hx);have e2:∀ x∈Lc',1<=x:=λ x hx=>hc'.1 x (a7'▸hx);have p1:Lb'.sum=p+q:=by have:=hb'.2.1;rw[<- a8'] at this;simpa using this
   have g4:Lc'.sum=p+q:=by have:=hc'.2.1;rw[<- a7'] at this;simpa using this
   have r9':Lb'.length+Lc'.length=p+q:=by rw[<- a8',<- a7'] at e8';simpa using e8'
   have f1:0< e':=by obtain ⟨n,hn,k3⟩:=hb'.2.2.1;rw[k2];exact List.length_pos_of_mem (List.mem_filter.mpr ⟨by rw[<- mem_coe,a8'];exact hn,by simp[Z67];clear*- k3;omega⟩)
   obtain ⟨f0,m0,f9⟩:=a6 Lb' r0 r3;obtain ⟨k0,k9,_⟩:=a6 Lc' n4 e2;rw[<- k2] at f0 m0 f9;rw[<- p4] at k0 k9
   have e0:∀ x∈Lc'.take e',2<=x:=λ x hx=>by
    have e6:Lc'.take e'=(Lc'.take s2').take e':=by rw[take_take,Nat.min_eq_left a5]
    rw[e6] at hx;exact k9 x (mem_of_mem_take hx)
   have c6:e'<=Lc'.length:=le_trans a5 k0
   obtain ⟨j,a4,c3,m1,d6⟩ :=
    Z78 n4 e2 g4 (by rw[a7'];exact hc'.2.2.2)
     f1 b9 d1 c6 e0
   let s:=Lb'.take e';let r:=Lc'.take e';have c1:s.length=e':=length_take_of_le f0;have c4:r.length=e':=length_take_of_le c6;let W0:Fin e'->ℕ:=λ k=>s.get ⟨k.1,by rw[c1];exact k.2⟩
   let B0:Fin e'->ℕ:=λ k=>r.get ⟨k.1,by rw[c4];exact k.2⟩
   have b5:ofFn W0=s:=by apply lEg (by simp[c1]);intro i p8 p7;simp[W0]
   have a9:ofFn B0=r:=by apply lEg (by simp[c4]);intro i p8 p7;simp[B0]
   have c2:∀ k:Fin e',2<=W0 k:=λ k=>m0 _ (get_mem _ _);have c5:∀ k:Fin e',2<=B0 k:=λ k=>e0 _ (get_mem _ _);have e4:(∑ k:Fin e',W0 k)=s.sum:=by rw[<- b5,lSo]
   have e5:(∑ k:Fin e',B0 k)=r.sum:=by rw[<- a9,lSo]
   have d9:∀ x∈j,1<=x:=λ x hx=>by
    have hm:x∈ofList (Lc'.drop e'):=by rw[<- c3];exact mMa.mpr (Or.inl hx)
    exact e2 x (mem_of_mem_drop hm)
   have d8:∀ x∈a4,1<=x:=λ x hx=>by
    have hm:x∈ofList (Lc'.drop e'):=by rw[<- c3];exact mMa.mpr (Or.inr hx)
    exact e2 x (mem_of_mem_drop hm)
   have d0:∀ M:List ℕ,(∀ x∈M,1<=x)->M.length<=M.sum:=by
    intro M hM;induction M with
    | nil=>simp
    | cons a t ih =>
     have ha:=hM a (by simp);have ht:=ih (λ x hx=>hM x (lCo a hx));simp;clear*- ha ht;omega
   have j8:j.length<=j.sum:=d0 j d9;have j7:a4.length<=a4.sum:=d0 a4 d8;have n0:j.length+a4.length=Lc'.length-e':=by have u:=cA Multiset.card c3;simp at u;exact u
   have m9:j.sum+a4.sum=(Lc'.drop e').sum:=by have:=cA Multiset.sum c3;simpa using this
   have g1:(Lb'.drop e').sum=Lb'.length-e':=by
    have u:Lb'.drop e'=List.replicate (Lb'.length-e') 1 :=
     eq_replicate_iff.mpr ⟨by simp,f9⟩
    rw[u];simp
   have j6:(∑ k:Fin e',(W0 k-2))+2*e'=∑ k:Fin e',W0 k:=by have u:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c2 k));rw[sD] at u;simpa[fSn,sM,mC] using u
   have j5:(∑ k:Fin e',(B0 k-2))=(r.map (· - 2)).sum:=by rw[<- a9,<- lSo];congr 1;apply lEg (by simp) (by intro i u h2;simp[B0])
   have q2:(∑ k:Fin e',(B0 k-2))+2*e'=∑ k:Fin e',B0 k:=by have u:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c5 k));rw[sD] at u;simpa[fSn,sM,mC] using u
   have d6':p-e'<=j.sum+∑ k:Fin e',(B0 k-2):=by rw[j5];exact d6
   have d5:(∑ k:Fin e',W0 k)+(Lb'.length-e')=p+q:=by rw[e4,<- g1,<- sum_append,tAd,p1]
   have d7:(∑ k:Fin e',B0 k)+j.sum+a4.sum=p+q:=by rw[e5,aA,m9,<- sum_append,tAd,g4]
   let k1:=(p-e')-j.length;let r1:=Lb'.length-e'
   have f4 :
     ∀ {p q e' Lbl Lcl BPl BQl BPs BQs SW SB SD SE:ℕ},q<=p->e'< q->e'<=Lbl->e'<=Lcl->Lbl+Lcl=p+q->BPl<=BPs->BQl<=BQs->BPl+BQl=Lcl-e'->SD+2*e'=SW->SE+2*e'=SB->SW+(Lbl-e')=p+q->SB+BPs+BQs=p+q->BPs<=p-e'->p-e'<=BPs+SE->(p-e'-BPl<=Lbl-e')/\((p-e'-BPl)+BPl=p-e')/\((Lbl-e'-(p-e'-BPl))+BQl=q-e')/\(p-e'<=(p-e'-BPl)+SD)/\(BQl≠0->p-e'< (p-e'-BPl)+SD) /\
      (BQs=0->p-e'< BPs+SE):=by
    intro p q e' Lbl Lcl BPl BQl BPs BQs SW SB SD SE u h2 h3 h4 h5 h6 h7 h8 h9 r8 t4 r7 t1 r6;have m8:BQs<=q-e':=by clear*- u h2 r8 r7 r6;omega
    have e1:BQl<=q-e':=le_trans h7 m8;have b4:BPl<=p-e':=le_trans h6 t1;have k8:SD=BPl+BQl:=by clear*- h3 h4 h5 h8 h9 t4;omega
    refine ⟨by clear*- u h2 h3 h4 h5 h8 b4 e1;omega,
     nS b4,
     by clear*- u h2 h3 h4 h5 h8 b4 e1;omega,
     by rw[k8];clear*- b4;omega,
     λ s8=>by rw[k8];clear*- b4 s8;omega,
     λ h0=>by clear*- u h2 r8 r7 r6 h0;omega⟩
   have g2:=f4 d1 b9 f0 c6 r9'
    j8 j7 n0 j6 q2 d5 d7 m1 d6'
   let k1:=(p-e')-j.length;let r1:=Lb'.length-e';have k4:k1<=r1:=g2.1;let o:=List.replicate k1 1;let a2:=List.replicate (r1-k1) 1;have c0:o.sum=k1:=by simp[o]
   have n8:a2.sum=r1-k1:=by simp[a2]
   have j9:(∑ k:Fin e',W0 k)+o.sum+a2.sum=p+q:=by rw[c0,n8];have u:k1+(r1-k1)=r1:=Nat.add_sub_of_le k4;dsimp[r1] at u ⊢;rw[aA,u];exact d5
   have j3:o.length+j.length=p-e':=by simp only[o,lLr];exact g2.2.1
   have j2:a2.length+a4.length=q-e':=by simp only[a2,lLr];exact g2.2.2.1
   have m5:o.sum<=p-e':=by rw[c0];exact Nat.sub_le _ _
   have m6:p-e'<=o.sum+∑ k:Fin e',(W0 k-2):=by rw[c0];exact g2.2.2.2.1
   have j1:p-e'=0\/o.sum< p-e'\/j.sum< p-e':=by
    right;by_cases q5:j.length=0
    · right;have m3:j=[]:=eN q5;rw[m3];simp only[sum_nil];exact Nat.sub_pos_of_lt (lt_of_lt_of_le b9 d1)
    · left;rw[c0];exact Nat.sub_lt (Nat.sub_pos_of_lt (lt_of_lt_of_le b9 d1)) (Nat.pos_of_ne_zero q5)
   have j0:q-e'=0\/p-e'< o.sum+∑ k:Fin e',(W0 k-2) \/
     p-e'< j.sum+∑ k:Fin e',(B0 k-2):=by
    right;by_cases q4:a4.length=0
    · right;have m3:a4=[]:=eN q4;exact g2.2.2.2.2.2 (by rw[m3];rfl)
    · left;rw[c0];exact g2.2.2.2.2.1 q4
   obtain ⟨G,_,_⟩:=Z72 f1 (by omega) (by omega) W0 B0 c2 c5
    o a2 j a4
    (λ x hx=>by simp[o] at hx;rw[hx.2])
    (λ x hx=>by simp[a2] at hx;rw[hx.2])
    d9 d8
    j9 d7 j3 j2
    m5 m6 m1 d6' j1 j0 true
   apply Z73 G
   ·
    have f5:=Z68 o (λ x hx=>by simp[o] at hx;rw[hx.2]);have q1:=Z68 a2 (λ x hx=>by simp[a2] at hx;rw[hx.2]);rw[b5,<- a8']
    have m7:Lb'.drop e'=List.replicate r1 1 :=
     eq_replicate_iff.mpr ⟨by simp[r1],f9⟩
    have u:ofList s+ofList (o.filter Z67)+R (o.count 1) 1+ofList (a2.filter Z67)+R (a2.count 1) 1 =
      ofList s+(ofList o+ofList a2):=by
     rw[f5.2.1,q1.2.1];abel
    rw[u]
    have h2:ofList o+ofList a2=ofList (Lb'.drop e'):=by
     rw[m7,show List.replicate r1 1=o ++ a2 from by
      dsimp[o,a2];rw[<- List.replicate_add,Nat.add_sub_cancel' k4]]
     exact coe_add _ _
    rw[h2];exact (coe_add _ _).symm.trans (cA ofList (tAd e' Lb'))
   ·
    have g0:=Z68 j d9;have q3:=Z68 a4 d8;rw[a9,<- a7']
    have u:ofList r+ofList (j.filter Z67)+R (j.count 1) 1+ofList (a4.filter Z67)+R (a4.count 1) 1 =
      ofList r+(ofList j+ofList a4):=by
     rw[g0.2.1,q3.2.1];abel
    rw[u,c3];exact (coe_add _ _).symm.trans (cA ofList (tAd e' Lc'))
  by_cases a5:e<=s2
  ·
   have b9:e< q:=by clear*- f2 a5;omega
   exact k7 b c hb hc e8 Lb Lc b2 b7 b8 b6 e s2 rfl rfl b9 a5
  ·
   have p3:s2< q:=by clear*- f2 a5;omega
   exact Z74
    (k7 c b hc hb (by clear*- e8;omega) Lc Lb b7 b2 b6 b8 s2 e rfl rfl p3 (by clear*- a5;omega))
lemma Z80 {o s:ℕ} (r:Perm (Fin o)) (q:Perm (Fin s)):fC (Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr r q))=fC r+fC q:=by
 classical
 let e:=finSumFinEquiv (m:=o) (n:=s)
 let w:Fin o ≃ {x:Fin (o+s) // x.1< o} :=
  {
   toFun:=λ i=>⟨Fin.castAdd s i,i.2⟩
   invFun:=λ x=>⟨x.1.1,x.2⟩
   left_inv:=λ i=>Fin.ext rfl
   right_inv:=λ x=>Subtype.ext (Fin.ext rfl) }
 let u:Fin s ≃ {x:Fin (o+s) // o<=x.1} :=
  {
   toFun:=λ j=>⟨Fin.natAdd o j,by simp⟩
   invFun:=λ x=>⟨x.1.1-o,by have:=x.1.2;have:=x.2;omega⟩
   left_inv:=λ j=>Fin.ext (by simp)
   right_inv:=λ x=>Subtype.ext (Fin.ext (by dsimp;have:=x.2;omega)) }
 let q1:Perm (Fin (o+s)):=r.extendDomain w;let q2:Perm (Fin (o+s)):=q.extendDomain u
 have a2:q1.Disjoint q2:=by
  intro x;by_cases hx:x.1< o
  · right;exact Equiv.Perm.extendDomain_apply_not_subtype q u (by omega)
  · left;exact Equiv.Perm.extendDomain_apply_not_subtype r w hx
 have a8:Equiv.permCongr e (Equiv.Perm.sumCongr r q)=q1*q2:=by
  apply Equiv.ext;intro x;by_cases hx:x.1< o
  ·
   let i:Fin o:=⟨x.1,hx⟩;have t:x=e (Sum.inl i):=by ext;simp[e,i]
   have v:q2 x=x:=Equiv.Perm.extendDomain_apply_not_subtype q u (by omega);have a6:q1 x=Fin.castAdd s (r i):=by have h1:q1 (w i)=w (r i):=Equiv.Perm.extendDomain_apply_image r w i;simpa[w,i] using h1
   rw[pM,v,a6,t,Equiv.permCongr_apply,Equiv.symm_apply_apply];simp[e]
  ·
   let j:Fin s:=⟨x.1-o,by omega⟩
   have t:x=e (Sum.inr j):=by ext;simp[e,j];omega
   have v:q2 x=Fin.natAdd o (q j):=by
    have h2:q2 (u j)=u (q j):=Equiv.Perm.extendDomain_apply_image q u j;have a7:(u j:Fin (o+s))=x:=by ext;simp[u,j];omega
    rw[a7] at h2;simpa[u] using h2
   have a5:q1 (Fin.natAdd o (q j))=Fin.natAdd o (q j) :=
    Equiv.Perm.extendDomain_apply_not_subtype r w (by simp)
   rw[pM,v,a5,t,Equiv.permCongr_apply,Equiv.symm_apply_apply];simp[e]
 have a4:(Equiv.permCongr e (Equiv.Perm.sumCongr r q)).cycleType=r.cycleType+q.cycleType:=by rw[a8,a2.cycleType_mul,Equiv.Perm.cycleType_extendDomain,Equiv.Perm.cycleType_extendDomain]
 have a9:(Equiv.permCongr e (Equiv.Perm.sumCongr r q)).cycleType.sum=r.cycleType.sum+q.cycleType.sum:=by rw[a4,sum_add]
 have b4:r.cycleType.sum<=o:=Z10 r;have b2:q.cycleType.sum<=s:=Z10 q;unfold fC fullCycleType
 rw[a4,sum_add,show o+s-(r.cycleType.sum+q.cycleType.sum) =
   (o-r.cycleType.sum)+(s-q.cycleType.sum) from by omega,Multiset.replicate_add]
 abel
def Z81 (k:Fin 12):Fin 12:=⟨(k.1+1)%12,Nat.mod_lt _ (by omega)⟩
def Z82 (k:Fin 12):Fin 12:=⟨(k.1+11)%12,Nat.mod_lt _ (by omega)⟩
def C12:Perm (Fin 12) :=
 ⟨Z81,Z82,by decide,by decide⟩
def Z83 (k:Fin 12):Fin 12 :=
 match k.1 with
 | 0=>⟨0,by omega⟩
 | 1=>⟨6,by omega⟩
 | 2=>⟨8,by omega⟩
 | 3=>⟨10,by omega⟩
 | 4=>⟨4,by omega⟩
 | 5=>⟨9,by omega⟩
 | 6=>⟨1,by omega⟩
 | 7=>⟨11,by omega⟩
 | 8=>⟨2,by omega⟩
 | 9=>⟨5,by omega⟩
 | 10=>⟨3,by omega⟩
 | _=>⟨7,by omega⟩
def zG:Perm (Fin 12) :=
 ⟨Z83,Z83,by decide,by decide⟩
def Z84:Perm (Fin 12):=swap ⟨0,by omega⟩ ⟨4,by omega⟩*zG
def yG:Perm (Fin 12):=C12*zG
lemma Z85:∀ k:Fin 12,oL yG k=3:=by
 have o:∀ k:Fin 12,(yG^3) k=k:=by decide
 have e:∀ k:Fin 12,yG k≠k:=by decide
 have i:∀ k:Fin 12,yG (yG k)≠k:=by decide
 intro k
 have q:Z0 yG k={k,yG k,yG (yG k)}:=by
  ext u;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
  ·
   intro t;obtain ⟨n,hn⟩:=t.exists_nat_pow_eq
   have r:(yG^n) k=(yG^(n%3)) k:=by
    have s:n=3*(n / 3)+n%3:=(Nat.div_add_mod n 3).symm
    have j:∀ m:ℕ,(yG^(3*m)) k=k:=by
     intro m;induction m with
     | zero=>simp
     | succ m ih =>
      rw[show 3*(m+1)=3*m+3 from by omega,pow_add,pM,o,ih]
    conv_lhs=>rw[s,aCm,pow_add,pM,j]
   rw[r] at hn;rcases (show n%3=0\/n%3=1\/n%3=2 by omega) with hm | hm | hm
   · rw[hm] at hn;left;simpa using hn.symm
   · rw[hm] at hn;right;left;simpa using hn.symm
   · rw[hm] at hn;right;right;simpa[pow_two,pM] using hn.symm
  ·
   rintro (hu | hu | hu)
   · rw[hu]
   · rw[hu];exact scNp (k:=1) (by simp)
   · rw[hu];exact scNp (k:=2) (by simp[pow_two,pM])
 unfold oL;rw[q];have a2:k≠yG k:=(e k).symm;have w:k≠yG (yG k):=(i k).symm;have v:yG k≠yG (yG k):=λ h=>e (yG k) h.symm;rw[Finset.card_insert_of_notMem (by simp[a2,w]),card_pair v]
lemma Z86:fC yG=R 4 3 :=
 Z50 (k:=4) yG (by omega) Z85 (by ring)
lemma Z87:∀ k:Fin 12,oL Z84 k=2:=by
 have i:∀ k:Fin 12,Z84 (Z84 k)=k:=by decide
 have q:∀ k:Fin 12,Z84 k≠k:=by decide
 intro k
 have j:Z0 Z84 k={k,Z84 k}:=by
  ext u;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
  ·
   intro o;obtain ⟨n,hn⟩:=o.exists_nat_pow_eq;rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
   ·
    left;rw[<- hn]
    have e:∀ m,(Z84^(m+m)) k=k:=by
     intro m;induction m with
     | zero=>simp
     | succ m ih =>
      rw[show (m+1)+(m+1)=(m+m)+2 from by omega,pow_add,
       pM,pow_two,pM,i,ih]
    exact e m
   ·
    right;rw[<- hn]
    have e:∀ m,(Z84^(2*m+1)) k=Z84 k:=by
     intro m;induction m with
     | zero=>simp
     | succ m ih =>
      rw[show 2*(m+1)+1=(2*m+1)+2 from by omega,pow_add,
       pM,pow_two,pM,i,ih]
    exact e m
  ·
   rintro (hu | hu)
   · rw[hu]
   · rw[hu];exact scNp (k:=1) (by simp)
 unfold oL;rw[j,card_pair (q k).symm]
lemma Z88:fC Z84=R 6 2 :=
 Z50 (k:=6) Z84 (by omega) Z87 (by ring)
lemma Z89 {d p q:ℕ} {b c:MN} (y z:Perm (Fin d)) (u v:Fin d) (Qq:¬ (y*z).SameCycle v u) (Qf:∀ x:Fin d,(y*z).SameCycle v x\/(y*z).SameCycle u x) (Qr:oL (y*z) v=p) (Qs:oL (y*z) u=q) (V3:fC y=b) (V4:fC z=c) (e4:z u=v) (f2:z v=u):∃(y' z':Perm (Fin (d+12))) (u' v':Fin (d+12)),¬ (y'*z').SameCycle v' u'/\(∀ x:Fin (d+12),(y'*z').SameCycle v' x\/(y'*z').SameCycle u' x)/\oL (y'*z') v'=p+8/\oL (y'*z') u'=q+4/\fC y'=b+R 4 3/\fC z'=c+R 6 2/\z' u'=v'/\z' v'=u':=by
 let e:Fin d ⊕ Fin 12 ≃ Fin (d+12):=finSumFinEquiv;let yS:Perm (Fin d ⊕ Fin 12):=Equiv.Perm.sumCongr y yG;let τ:Perm (Fin d ⊕ Fin 12):=swap (Sum.inl v) (Sum.inr (0:Fin 12));let zS:Perm (Fin d ⊕ Fin 12):=τ*Equiv.Perm.sumCongr z Z84*τ⁻¹;let y':Perm (Fin (d+12)):=Equiv.permCongr e yS;let z':Perm (Fin (d+12)):=Equiv.permCongr e zS;have c7:u≠v:=λ h=>Qq (by rw[h]);have hτ_inv:τ⁻¹=τ:=Equiv.symm_swap _ _
 have a8:∀ k:Fin 12,k≠0->k≠4->Z84 k=zG k:=by decide
 have b7:∀ k:Fin 12,k≠0->k≠4->zG k≠0:=by decide
 have c5:zS (Sum.inl u)=Sum.inr 0:=by
  have g2:(Sum.inl u:Fin d ⊕ Fin 12)≠Sum.inl v:=λ h=>c7 (Sum.inl.inj h);have f4:(Sum.inl u:Fin d ⊕ Fin 12)≠Sum.inr 0:=by simp
  change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inl u)))=Sum.inr 0;rw[hτ_inv,sN g2 f4,Equiv.Perm.sumCongr_apply,Sum.map_inl,e4];exact swap_apply_left _ _
 have c4:zS (Sum.inl v)=Sum.inr 4:=by change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inl v)))=Sum.inr 4;rw[hτ_inv,swap_apply_left,Equiv.Perm.sumCongr_apply,Sum.map_inr];have g6:Z84 0=4:=rfl;rw[g6];exact sN (by simp) (by intro h;exact absurd (Sum.inr.inj h) (by decide:(4:Fin 12)≠0))
 have b6:∀ x:Fin d,x≠u->x≠v->zS (Sum.inl x)=Sum.inl (z x):=by
  intro x b9 a5;have d2:z x≠v:=λ h=>b9 (z.injective (h.trans e4.symm));change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inl x)))=Sum.inl (z x)
  rw[hτ_inv,sN (λ h=>a5 (Sum.inl.inj h)) (by simp),
    Equiv.Perm.sumCongr_apply,Sum.map_inl]
  exact sN (λ h=>d2 (Sum.inl.inj h)) (by simp)
 have c3:zS (Sum.inr 0)=Sum.inl u:=by change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inr 0)))=Sum.inl u;rw[hτ_inv,swap_apply_right,Equiv.Perm.sumCongr_apply,Sum.map_inl,f2];exact sN (λ h=>c7 (Sum.inl.inj h)) (by simp)
 have c2:zS (Sum.inr 4)=Sum.inl v:=by
  have hτ4:τ (Sum.inr 4)=Sum.inr 4 :=
   sN (by simp) (by intro h;exact absurd (Sum.inr.inj h) (by decide:(4:Fin 12)≠0))
  change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inr 4)))=Sum.inl v;rw[hτ_inv,hτ4,Equiv.Perm.sumCongr_apply,Sum.map_inr];have g3:Z84 4=0:=rfl;rw[g3];exact swap_apply_right _ _
 have o:∀ k:Fin 12,k≠0->k≠4->zS (Sum.inr k)=Sum.inr (zG k):=by
  intro k c0 d0;change τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (Sum.inr k)))=Sum.inr (zG k)
  rw[hτ_inv,sN (by simp) (λ h=>c0 (Sum.inr.inj h)),
    Equiv.Perm.sumCongr_apply,Sum.map_inr,a8 k c0 d0]
  exact sN (by simp) (λ h=>b7 k c0 d0 (Sum.inr.inj h))
 let j:Perm (Fin d ⊕ Fin 12):=yS*zS;have b5:j (Sum.inl u)=Sum.inr 1:=by change yS (zS (Sum.inl u))=Sum.inr 1;rw[c5];rfl
 have w:j (Sum.inl v)=Sum.inr 5:=by change yS (zS (Sum.inl v))=Sum.inr 5;rw[c4];rfl
 have s:∀ x:Fin d,x≠u->x≠v->j (Sum.inl x)=Sum.inl ((y*z) x):=by intro x b9 a5;change yS (zS (Sum.inl x))=Sum.inl (y (z x));rw[b6 x b9 a5];rfl
 have b4:j (Sum.inr 0)=Sum.inl ((y*z) v):=by change yS (zS (Sum.inr 0))=Sum.inl (y (z v));rw[c3,f2];rfl
 have c6:j (Sum.inr 4)=Sum.inl ((y*z) u):=by change yS (zS (Sum.inr 4))=Sum.inl (y (z u));rw[c2,e4];rfl
 have i:∀ k:Fin 12,k≠0->k≠4->j (Sum.inr k)=Sum.inr (C12 k):=by intro k c0 d0;change yS (zS (Sum.inr k))=Sum.inr (C12 k);rw[o k c0 d0,show yS (Sum.inr (zG k))=Sum.inr (yG (zG k)) from rfl];congr 1;revert k c0 d0;decide
 have d6:(j^5) (Sum.inl u)=Sum.inl ((y*z) u):=by have s1:j (Sum.inr 1)=Sum.inr 2:=i 1 (by decide) (by decide);have s2:j (Sum.inr 2)=Sum.inr 3:=i 2 (by decide) (by decide);have s3:j (Sum.inr 3)=Sum.inr 4:=i 3 (by decide) (by decide);rw[show (5:ℕ)=1+1+1+1+1 from rfl];simp only[pow_add,pow_one,pM,b5,s1,s2,s3,c6]
 have d7:(j^9) (Sum.inl v)=Sum.inl ((y*z) v):=by have s5:j (Sum.inr 5)=Sum.inr 6:=i 5 (by decide) (by decide);have s6:j (Sum.inr 6)=Sum.inr 7:=i 6 (by decide) (by decide);have s7:j (Sum.inr 7)=Sum.inr 8:=i 7 (by decide) (by decide);have s8:j (Sum.inr 8)=Sum.inr 9:=i 8 (by decide) (by decide);have s9:j (Sum.inr 9)=Sum.inr 10:=i 9 (by decide) (by decide);have f8:j (Sum.inr 10)=Sum.inr 11:=i 10 (by decide) (by decide);have f7:j (Sum.inr 11)=Sum.inr 0:=i 11 (by decide) (by decide);rw[show (9:ℕ)=1+1+1+1+1+1+1+1+1 from rfl];simp only[pow_add,pow_one,pM,w,s5,s6,s7,s8,s9,f8,f7,b4]
 have d3:∀ x:Fin d,j.SameCycle (Sum.inl x) (Sum.inl ((y*z) x)):=by
  intro x;by_cases b9:x=u
  · subst b9;exact scNp d6
  ·
   by_cases a5:x=v
   · subst a5;exact scNp d7
   · exact scNp (k:=1) (by simpa using s x b9 a5)
 have e1:∀(n:ℕ) (x:Fin d),j.SameCycle (Sum.inl x) (Sum.inl (((y*z)^n) x)):=by
  intro n;induction n with
  | zero=>intro x;exact sR _ _
  | succ n ih =>
   intro x;rw[pow_succ',pM];exact (ih x).trans (d3 _)
 have a6:∀ {a b:Fin d},(y*z).SameCycle a b->j.SameCycle (Sum.inl a) (Sum.inl b):=by intro a b h;obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq;exact e1 n a
 let SP:Finset (Fin d ⊕ Fin 12) :=
  (Z0 (y*z) v).image Sum.inl ∪
  ({(5:Fin 12),(6:Fin 12),(7:Fin 12),(8:Fin 12),
   (9:Fin 12),(10:Fin 12),(11:Fin 12),(0:Fin 12)}:Finset (Fin 12)).image Sum.inr
 let SQ:Finset (Fin d ⊕ Fin 12) :=
  (Z0 (y*z) u).image Sum.inl ∪
  ({(1:Fin 12),(2:Fin 12),(3:Fin 12),(4:Fin 12)}:Finset (Fin 12)).image Sum.inr
 have e5:∀ a∈SP,j a∈SP:=by
  intro a ha;rcases mem_union.mp ha with t | h2
  ·
   rcases mem_image.mp t with ⟨x,hx,rfl⟩
   have e0:x≠u:=λ h=>Qq (by rw[<- h];exact Z1.mp hx);by_cases a5:x=v
   · subst a5;rw[w];apply mem_union_right;exact mI Sum.inr (by simp)
   ·
    rw[s x e0 a5];apply mem_union_left
    exact mI Sum.inl
     (Z1.mpr ((Z1.mp hx).trans (scNp (k:=1) (by simp))))
  ·
   rcases mem_image.mp h2 with ⟨k,hk,rfl⟩
   have d5:k=(5:Fin 12)\/k=(6:Fin 12)\/k=(7:Fin 12)\/k=(8:Fin 12) \/
     k=(9:Fin 12)\/k=(10:Fin 12)\/k=(11:Fin 12)\/k=(0:Fin 12):=by
    simpa using hk
   rcases d5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[i _ (by decide) (by decide)];apply mem_union_right;exact mI Sum.inr (by decide)
   · rw[b4];apply mem_union_left;exact mI Sum.inl (Z1.mpr (scNp (k:=1) (by simp)))
 have c1:∀(n:ℕ) (a:Fin d ⊕ Fin 12),a∈SP->(j^n) a∈SP:=by
  intro n;induction n with
  | zero=>intro a ha;simpa using ha
  | succ n ih=>intro a ha;rw[pow_succ',pM];exact e5 _ (ih a ha)
 have b8:Disjoint SP SQ:=by
  rw[disjoint_left];intro a ha hb;rcases mem_union.mp ha with t | h2 <;> rcases mem_union.mp hb with h3 | h4
  ·
   rcases mem_image.mp t with ⟨x,hx,rfl⟩
   rcases mem_image.mp h3 with ⟨x',hx',f9'⟩
   have:=Sum.inl.inj f9';subst this;exact Qq ((Z1.mp hx).trans (Z1.mp hx').symm)
  ·
   rcases mem_image.mp t with ⟨x,_,rfl⟩
   rcases mem_image.mp h4 with ⟨k,_,h⟩;simp at h
  ·
   rcases mem_image.mp h2 with ⟨k,_,rfl⟩
   rcases mem_image.mp h3 with ⟨x,_,h⟩;simp at h
  ·
   rcases mem_image.mp h2 with ⟨k,hk,rfl⟩
   rcases mem_image.mp h4 with ⟨k',hk',e7'⟩
   have e7:=Sum.inr.inj e7';subst e7;have f6:∀ x:Fin 12,¬ (x∈({5,6,7,8,9,10,11,0}:Finset (Fin 12))/\x∈({1,2,3,4}:Finset (Fin 12))):=by decide
   exact f6 k' ⟨hk,hk'⟩
 have a4:SP ∪ SQ=Finset.univ:=by
  ext a;simp only[mem_union,fMu,iff_true];cases a with
  | inl x =>
   rcases Qf x with t | h2
   · left;apply mem_union_left;exact mI Sum.inl (Z1.mpr t)
   · right;apply mem_union_left;exact mI Sum.inl (Z1.mpr h2)
  | inr k =>
   have f5:k∈({5,6,7,8,9,10,11,0}:Finset (Fin 12))\/k∈({1,2,3,4}:Finset (Fin 12)):=by revert k;decide
   rcases f5 with t | h2
   · left;exact mem_union_right _ (mI Sum.inr t)
   · right;exact mem_union_right _ (mI Sum.inr h2)
 have r:∀ a∈SP,j.SameCycle (Sum.inl v) a:=by
  intro a ha;rcases mem_union.mp ha with t | h2
  ·
   rcases mem_image.mp t with ⟨x,hx,rfl⟩
   exact a6 (Z1.mp hx)
  ·
   rcases mem_image.mp h2 with ⟨k,hk,rfl⟩
   have h5:j.SameCycle (Sum.inl v) (Sum.inr (5:Fin 12)) :=
    scNp (k:=1) (by simpa using w)
   have h6:j.SameCycle (Sum.inl v) (Sum.inr (6:Fin 12)) :=
    h5.trans (scNp (k:=1) (by rw[pow_one];exact i 5 (by decide) (by decide)))
   have h7:j.SameCycle (Sum.inl v) (Sum.inr (7:Fin 12)) :=
    h6.trans (scNp (k:=1) (by rw[pow_one];exact i 6 (by decide) (by decide)))
   have h8:j.SameCycle (Sum.inl v) (Sum.inr (8:Fin 12)) :=
    h7.trans (scNp (k:=1) (by rw[pow_one];exact i 7 (by decide) (by decide)))
   have h9:j.SameCycle (Sum.inl v) (Sum.inr (9:Fin 12)) :=
    h8.trans (scNp (k:=1) (by rw[pow_one];exact i 8 (by decide) (by decide)))
   have g5:j.SameCycle (Sum.inl v) (Sum.inr (10:Fin 12)) :=
    h9.trans (scNp (k:=1) (by rw[pow_one];exact i 9 (by decide) (by decide)))
   have g4:j.SameCycle (Sum.inl v) (Sum.inr (11:Fin 12)) :=
    g5.trans (scNp (k:=1) (by rw[pow_one];exact i 10 (by decide) (by decide)))
   have h0:j.SameCycle (Sum.inl v) (Sum.inr (0:Fin 12)) :=
    g4.trans (scNp (k:=1) (by rw[pow_one];exact i 11 (by decide) (by decide)))
   simp only[mem_insert,Finset.mem_singleton] at hk;rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
 have a2:∀ a∈SQ,j.SameCycle (Sum.inl u) a:=by
  intro a ha;rcases mem_union.mp ha with g1 | g0
  ·
   rcases mem_image.mp g1 with ⟨x,hx,rfl⟩
   exact a6 (Z1.mp hx)
  ·
   rcases mem_image.mp g0 with ⟨k,hk,rfl⟩
   have t:j.SameCycle (Sum.inl u) (Sum.inr (1:Fin 12)) :=
    scNp (k:=1) (by simpa using b5)
   have h2:j.SameCycle (Sum.inl u) (Sum.inr (2:Fin 12)) :=
    t.trans (scNp (k:=1) (by rw[pow_one];exact i 1 (by decide) (by decide)))
   have h3:j.SameCycle (Sum.inl u) (Sum.inr (3:Fin 12)) :=
    h2.trans (scNp (k:=1) (by rw[pow_one];exact i 2 (by decide) (by decide)))
   have h4:j.SameCycle (Sum.inl u) (Sum.inr (4:Fin 12)) :=
    h3.trans (scNp (k:=1) (by rw[pow_one];exact i 3 (by decide) (by decide)))
   simp only[mem_insert,Finset.mem_singleton] at hk;rcases hk with rfl | rfl | rfl | rfl <;> assumption
 have d8:Z0 j (Sum.inl v)=SP:=by
  ext a;simp only[Z1];constructor
  · intro c8;obtain ⟨n,rfl⟩:=c8.exists_nat_pow_eq;exact c1 n (Sum.inl v) (mem_union_left _ (mI Sum.inl (Z2 _ _)))
  · exact r a
 have d1:¬ j.SameCycle (Sum.inl v) (Sum.inl u):=by
  intro c8;have f1:Sum.inl u∈SP:=by rw[<- d8];exact Z1.mpr c8
  have f0:Sum.inl u∈SQ:=mem_union_left _ (mI Sum.inl (Z2 _ _));exact disjoint_left.mp b8 f1 f0
 have e9:Z0 j (Sum.inl u)=SQ:=by
  ext a;simp only[Z1];constructor
  ·
   intro c8;have e8:a∈SP ∪ SQ:=by rw[a4];exact fMu a
   rcases mem_union.mp e8 with hP | hQ
   · exact absurd ((r a hP).trans c8.symm) d1
   · exact hQ
  · exact a2 a
 have e3:SP.card=p+8:=by
  rw[card_union_of_disjoint (by
   rw[disjoint_left];intro a t h2;rcases mem_image.mp t with ⟨_,_,rfl⟩
   rcases mem_image.mp h2 with ⟨_,_,h⟩;simp at h)]
  rw[card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]
  have h8:({(5:Fin 12),(6:Fin 12),(7:Fin 12),(8:Fin 12),
   (9:Fin 12),(10:Fin 12),(11:Fin 12),(0:Fin 12)}:Finset (Fin 12)).card=8:=by decide
  rw[h8];unfold oL at Qr;omega
 have e2:SQ.card=q+4:=by
  rw[card_union_of_disjoint (by
   rw[disjoint_left];intro a t h2;rcases mem_image.mp t with ⟨_,_,rfl⟩
   rcases mem_image.mp h2 with ⟨_,_,h⟩;simp at h)]
  rw[card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective];have h4:({(1:Fin 12),(2:Fin 12),(3:Fin 12),(4:Fin 12)}:Finset (Fin 12)).card=4:=by decide
  rw[h4];unfold oL at Qs;omega
 let u':Fin (d+12):=e (Sum.inr (1:Fin 12));let v':Fin (d+12):=e (Sum.inr (6:Fin 12));have e6:y'*z'=Equiv.permCongr e j:=by apply Equiv.ext;intro x;simp[y',z',j,Equiv.permCongr_apply]
 have a7:∀ a b:Fin d ⊕ Fin 12,(y'*z').SameCycle (e a) (e b)↔j.SameCycle a b:=by
  intro a b;rw[e6];constructor
  ·
   intro h;obtain ⟨n,hn⟩:=h.exists_nat_pow_eq;refine scNp (k:=n) (e.injective ?_)
   have d4:∀ m,(Equiv.permCongr e j^m) (e a)=e ((j^m) a):=by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw[pow_succ',pow_succ',pM,pM,ih];simp[Equiv.permCongr_apply]
   rw[d4] at hn;exact hn
  ·
   intro h;obtain ⟨n,hn⟩:=h.exists_nat_pow_eq;refine scNp (k:=n) ?_
   have d4:∀ m,(Equiv.permCongr e j^m) (e a)=e ((j^m) a):=by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw[pow_succ',pow_succ',pM,pM,ih];simp[Equiv.permCongr_apply]
   rw[d4,hn]
 have c9:∀ a:Fin d ⊕ Fin 12,oL (y'*z') (e a)=oL j a:=by
  intro a
  have f3:Z0 (y'*z') (e a)=(Z0 j a).image e:=by
   ext x;simp only[Z1,mem_image];constructor
   · intro h;refine ⟨e.symm x,?_,e.apply_symm_apply x⟩;exact (a7 a (e.symm x)).mp (by simpa using h)
   · rintro ⟨b,hb,rfl⟩;exact (a7 a b).mpr hb
  unfold oL;rw[f3,card_image_of_injective _ e.injective]
 have a9:j.SameCycle (Sum.inl v) (Sum.inr (6:Fin 12)) :=
  r _ (mem_union_right _ (mI Sum.inr (by decide)))
 have b2:j.SameCycle (Sum.inl u) (Sum.inr (1:Fin 12)) :=
  a2 _ (mem_union_right _ (mI Sum.inr (by decide)))
 refine ⟨y',z',u',v',?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro h;have t:=(a7 _ _).mp h;exact d1 (a9.trans (t.trans b2.symm))
 ·
  intro x;have ha:e.symm x∈SP ∪ SQ:=by rw[a4];exact fMu _
  rcases mem_union.mp ha with hP | hQ
  · left;rw[<- e.apply_symm_apply x,a7];exact a9.symm.trans (r _ hP)
  · right;rw[<- e.apply_symm_apply x,a7];exact b2.symm.trans (a2 _ hQ)
 · rw[c9,<- oLsc a9];unfold oL;rw[d8,e3]
 · rw[c9,<- oLsc b2];unfold oL;rw[e9,e2]
 · rw[show fC y'=fC y+fC yG from Z80 y yG,V3,Z86]
 ·
  have d9:z'=Equiv.permCongr e τ*Equiv.permCongr e (Equiv.Perm.sumCongr z Z84) *
    (Equiv.permCongr e τ)⁻¹:=by
   apply Equiv.ext;intro x
   change e (τ (Equiv.Perm.sumCongr z Z84 (τ⁻¹ (e.symm x)))) =
    e (τ (e.symm (e (Equiv.Perm.sumCongr z Z84 (e.symm (e (τ⁻¹ (e.symm x))))))))
   simp
  rw[d9,Z12,Z80,V4,Z88]
 · simp only[z',u',v',Equiv.permCongr_apply,Equiv.symm_apply_apply];exact cA e (o 1 (by decide) (by decide))
 · simp only[z',u',v',Equiv.permCongr_apply,Equiv.symm_apply_apply];exact cA e (o 6 (by decide) (by decide))
def Z90 (k:Fin 15):Fin 15 :=
 if h:k.1< 8 then ⟨(k.1+1)%8,by have:=Nat.mod_lt (k.1+1) (by omega:0< 8);omega⟩
 else ⟨8+(k.1-8+1)%7,by have:=Nat.mod_lt (k.1-8+1) (by omega:0< 7);omega⟩
def Z91 (k:Fin 15):Fin 15 :=
 if h:k.1< 8 then ⟨(k.1+7)%8,by have:=Nat.mod_lt (k.1+7) (by omega:0< 8);omega⟩
 else ⟨8+(k.1-8+6)%7,by have:=Nat.mod_lt (k.1-8+6) (by omega:0< 7);omega⟩
def w15:Perm (Fin 15) :=
 ⟨Z90,Z91,by decide,by decide⟩
def Z92 (k:Fin 15):Fin 15 :=
 match k.1 with
 | 0=>⟨8,by omega⟩
 | 1=>⟨1,by omega⟩
 | 2=>⟨14,by omega⟩
 | 3=>⟨6,by omega⟩
 | 4=>⟨10,by omega⟩
 | 5=>⟨11,by omega⟩
 | 6=>⟨3,by omega⟩
 | 7=>⟨13,by omega⟩
 | 8=>⟨0,by omega⟩
 | 9=>⟨12,by omega⟩
 | 10=>⟨4,by omega⟩
 | 11=>⟨5,by omega⟩
 | 12=>⟨9,by omega⟩
 | 13=>⟨7,by omega⟩
 | _=>⟨2,by omega⟩
def z15:Perm (Fin 15) :=
 ⟨Z92,Z92,by decide,by decide⟩
def y15:Perm (Fin 15):=w15*z15
lemma Z93:∃(y z:Perm (Fin 15)) (u v:Fin 15),¬ (y*z).SameCycle v u/\(∀ x:Fin 15,(y*z).SameCycle v x\/(y*z).SameCycle u x)/\oL (y*z) v=8/\oL (y*z) u=7/\fC y=R 5 3/\fC z=R 7 2+{1}/\z u=v/\z v=u:=by
 have e:y15*z15=w15:=Equiv.ext (by decide);have a2:∀ a:Fin 15,a.1< 8->(w15 a).1< 8:=by decide
 have t:∀ a:Fin 15,8<=a.1->8<=(w15 a).1:=by decide
 have a9:∀ k:Fin 15,k.1< 8->(w15^k.1) 0=k:=by decide
 have a8:∀ k:Fin 15,8<=k.1->(w15^(k.1-8)) 8=k:=by decide
 have a4:(Finset.univ.filter (λ x:Fin 15=>x.1< 8)).card=8:=by decide
 have w:(Finset.univ.filter (λ x:Fin 15=>8<=x.1)).card=7:=by decide
 have i:Z0 w15 0=Finset.univ.filter (λ x:Fin 15=>x.1< 8):=by
  ext x;simp only[Z1,Finset.mem_filter,fMu,true_and];constructor
  ·
   intro j;obtain ⟨n,rfl⟩:=j.exists_nat_pow_eq
   have d0:∀ m,((w15^m) 0).1< 8:=by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw[pow_succ',pM];exact a2 _ ih
   exact d0 n
  · intro s;exact scNp (a9 x s)
 have o:Z0 w15 8=Finset.univ.filter (λ x:Fin 15=>8<=x.1):=by
  ext x;simp only[Z1,Finset.mem_filter,fMu,true_and];constructor
  ·
   intro j;obtain ⟨n,rfl⟩:=j.exists_nat_pow_eq
   have d1:∀ m,8<=((w15^m) 8).1:=by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw[pow_succ',pM];exact t _ ih
   exact d1 n
  · intro s;exact scNp (a8 x s)
 have c8:∀ k:Fin 15,(y15^3) k=k:=by decide
 have b8:∀ k:Fin 15,y15 k≠k:=by decide
 have c5:∀ k:Fin 15,y15 (y15 k)≠k:=by decide
 have r:∀ k:Fin 15,oL y15 k=3:=by
  intro k
  have a6:Z0 y15 k={k,y15 k,y15 (y15 k)}:=by
   ext u;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
   ·
    intro j;obtain ⟨n,hn⟩:=j.exists_nat_pow_eq
    have c6:(y15^n) k=(y15^(n%3)) k:=by
     have c7:n=3*(n / 3)+n%3:=(Nat.div_add_mod n 3).symm
     have c2:∀ m:ℕ,(y15^(3*m)) k=k:=by
      intro m;induction m with
      | zero=>simp
      | succ m ih =>
       rw[show 3*(m+1)=3*m+3 from by omega,pow_add,pM,c8,ih]
     conv_lhs=>rw[c7,aCm,pow_add,pM,c2]
    rw[c6] at hn;rcases (show n%3=0\/n%3=1\/n%3=2 by omega) with hm | hm | hm
    · rw[hm] at hn;left;simpa using hn.symm
    · rw[hm] at hn;right;left;simpa using hn.symm
    · rw[hm] at hn;right;right;simpa[pow_two,pM] using hn.symm
   ·
    rintro (hu | hu | hu)
    · rw[hu]
    · rw[hu];exact scNp (k:=1) (by simp)
    · rw[hu];exact scNp (k:=2) (by simp[pow_two,pM])
  unfold oL;rw[a6];have d4:k≠y15 k:=(b8 k).symm;have d3:k≠y15 (y15 k):=(c5 k).symm;have d2:y15 k≠y15 (y15 k):=λ h=>b8 (y15 k) h.symm;rw[Finset.card_insert_of_notMem (by simp[d4,d3]),card_pair d2]
 have c3:∀ k:Fin 15,z15 (z15 k)=k:=by decide
 have c1:∀ k:Fin 15,k≠1->z15 k≠k:=by decide
 have q:z15.support=Finset.univ.erase 1:=by ext k;simp only[Equiv.Perm.mem_support,Finset.mem_erase,fMu,and_true];revert k;decide
 have a7:fC z15=R 7 2+{1}:=by
  have b5:∀ k:Fin 15,k≠1->oL z15 k=2:=by
   intro k hk;have c9:=c1 k hk
   have a6:Z0 z15 k={k,z15 k}:=by
    ext u;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
    ·
     intro j;obtain ⟨n,hn⟩:=j.exists_nat_pow_eq;rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
     ·
      left;rw[<- hn]
      have a5:∀ m,(z15^(m+m)) k=k:=by
       intro m;induction m with
       | zero=>simp
       | succ m ih =>
        rw[show (m+1)+(m+1)=(m+m)+2 from by omega,pow_add,
         pM,pow_two,pM,c3,ih]
      exact a5 m
     ·
      right;rw[<- hn]
      have a5:∀ m,(z15^(2*m+1)) k=z15 k:=by
       intro m;induction m with
       | zero=>simp
       | succ m ih =>
        rw[show 2*(m+1)+1=(2*m+1)+2 from by omega,pow_add,
         pM,pow_two,pM,c3,ih]
      exact a5 m
    ·
     rintro (hu | hu)
     · rw[hu]
     · rw[hu];exact scNp (k:=1) (by simp)
   unfold oL;rw[a6,card_pair c9.symm]
  have b4:∀ m∈z15.cycleType,m=2:=by
   intro m hm;have b2:m∈fC z15:=mMa.mpr (Or.inl hm);obtain ⟨x,s⟩:=Z41 z15 b2;by_cases c4:x=1
   · subst c4;have d5:oL z15 1=1:=(Z8 z15 _).mpr rfl;have d6:=Equiv.Perm.two_le_of_mem_cycleType hm;omega
   · rw[<- s,b5 x c4]
  have b6:z15.cycleType.sum=14:=by rw[Equiv.Perm.sum_cycleType,q,Finset.card_erase_of_mem (fMu _),card_univ,Fintype.card_fin]
  have b7:z15.cycleType=R z15.cycleType.card 2 :=
   eq_replicate.mpr ⟨rfl,b4⟩
  have c0:z15.cycleType.card=7:=by rw[b7,mSr,sM] at b6;omega
  unfold fC fullCycleType;rw[b6,b7,c0];rfl
 refine ⟨y15,z15,8,0,?_,?_,?_,?_,?_,a7,rfl,rfl⟩
 · rw[e];intro h;have b9:(8:Fin 15)∈Z0 w15 0:=Z1.mpr h;rw[i] at b9;simp at b9
 ·
  intro x;rw[e];by_cases s:x.1< 8
  · left;rw[<- Z1,i];simp[s]
  · right;rw[<- Z1,o];simp;omega
 · rw[e];unfold oL;rw[i,a4]
 · rw[e];unfold oL;rw[o,w]
 · exact Z50 (k:=5) y15 (by omega) r (by ring)
private lemma Z94 (w p0 q0 a0 c0 r0:ℕ) (c3:0< p0) (c2:0< q0) (b4:∃(y z:Perm (Fin w)) (u v:Fin w),¬ (y*z).SameCycle v u/\(∀ x:Fin w,(y*z).SameCycle v x\/(y*z).SameCycle u x)/\oL (y*z) v=p0/\oL (y*z) u=q0/\fC y=R a0 3/\fC z=R c0 2+{r0}/\z u=v/\z v=u) (m k:ℕ):Rlz (w+12*m+2*k) {p0+8*m+k,q0+4*m+k} (R (a0+4*m) 3+R k 2) (R (c0+6*m+k) 2+{r0}):=by
 classical
 have c1:∀ n:ℕ,∃(y z:Perm (Fin (w+12*n))) (u v:Fin (w+12*n)),¬ (y*z).SameCycle v u/\(∀ x,(y*z).SameCycle v x\/(y*z).SameCycle u x)/\oL (y*z) v=p0+8*n/\oL (y*z) u=q0+4*n/\fC y=R (a0+4*n) 3/\fC z=R (c0+6*n) 2+{r0} /\
    z u=v/\z v=u:=by
  intro n;induction n with
  | zero=>exact b4
  | succ n ih =>
   obtain ⟨y,z,u,v,q,s,o,j,a4,a2,a8,a6⟩:=ih
   obtain ⟨y',z',u',v',q',s',o',j',a4',a2',a8',a6'⟩ :=
    Z89 y z u v q s o j a4 a2 a8 a6
   have a5:w+12*n+12=w+12*(n+1):=by omega
   let e:Fin (w+12*n+12) ≃ Fin (w+12*(n+1)):=finCongr a5;have b2:Equiv.permCongr e y'*Equiv.permCongr e z'=Equiv.permCongr e (y'*z'):=by apply Equiv.ext;intro x;simp
   have i:∀ a b,(Equiv.permCongr e y'*Equiv.permCongr e z').SameCycle (e a) (e b) ↔
     (y'*z').SameCycle a b:=by
    intro a b;rw[b2]
    have a9:∀ r,(Equiv.permCongr e (y'*z')^r) (e a)=e (((y'*z')^r) a):=λ r=>by
     induction r with | zero=>simp | succ r ihr=>rw[pow_succ',pow_succ',pM,pM,ihr];simp
    constructor
    · intro h;obtain ⟨t,ht⟩:=h.exists_nat_pow_eq;refine scNp (k:=t) (e.injective ?_);rw[a9] at ht;exact ht
    · intro h;obtain ⟨t,ht⟩:=h.exists_nat_pow_eq;refine scNp (k:=t) ?_;rw[a9,ht]
   have a7:∀ a,oL (Equiv.permCongr e y'*Equiv.permCongr e z') (e a)=oL (y'*z') a:=by
    intro a
    have b7:Z0 (Equiv.permCongr e y'*Equiv.permCongr e z') (e a)=(Z0 (y'*z') a).image e:=by
     ext x;simp only[Z1,mem_image];constructor
     · intro h;exact ⟨e.symm x,(i _ _).mp (by simpa using h),e.apply_symm_apply x⟩
     · rintro ⟨b,hb,rfl⟩;exact (i _ _).mpr hb
    unfold oL;rw[b7,card_image_of_injective _ e.injective]
   refine ⟨Equiv.permCongr e y',Equiv.permCongr e z',e u',e v',?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro b9;exact q' ((i _ _).mp b9)
   ·
    intro x;rcases s' (e.symm x) with h1 | h2
    · left;rw[<- e.apply_symm_apply x,i];exact h1
    · right;rw[<- e.apply_symm_apply x,i];exact h2
   · rw[a7,o'];omega
   · rw[a7,j'];omega
   · rw[Z14 a5 y',a4',<- rA];exact cA (λ t=>R t 3) (by omega:a0+4*n+4=a0+4*(n+1))
   ·
    rw[Z14 a5 z',a2']
    have h1:R (c0+6*n) 2+{r0}+R 6 2 =
      (R (c0+6*n) 2+R 6 2)+{r0}:=by abel
    rw[h1,<- rA];exact cA (λ t=>R t 2+{r0}) (by omega:c0+6*n+6=c0+6*(n+1))
   · simp[a8']
   · simp[a6']
 have b6:Rlz (w+12*m) {p0+8*m,q0+4*m}
   (R (a0+4*m) 3) (R (c0+6*m) 2+{r0}):=by
  obtain ⟨y,z,u,v,q,s,o,j,a4,a2,_,a6⟩:=c1 m;have b8:Transitive (y*z)⁻¹ y z:=by apply Z36 v u s;exact ⟨z,Subgroup.subset_closure (by simp),a6⟩
  refine ⟨(y*z)⁻¹,y,z,?_,a4,a2,by group,b8⟩
  rw[Z13];exact Z64 (y*z) v u q s o j
 induction k with
 | zero=>simpa using b6
 | succ k ih =>
  have b5:=Z37 (by omega:0< p0+8*m+k) (by omega:0< q0+4*m+k) ih;have hd:w+12*m+2*(k+1)=w+12*m+2*k+2:=by omega
  have hp:p0+8*m+(k+1)=p0+8*m+k+1:=by omega
  have hq:q0+4*m+(k+1)=q0+4*m+k+1:=by omega
  have hb:R (a0+4*m) 3+R (k+1) 2 =
    R (a0+4*m) 3+R k 2+{2}:=by
   rw[rA k 1 2,show R 1 2={2} from rfl,aA]
  have hc:R (c0+6*m+(k+1)) 2+{r0} =
    R (c0+6*m+k) 2+{r0}+{2}:=by
   rw[show c0+6*m+(k+1)=(c0+6*m+k)+1 from by omega,rA,
     show R 1 2={2} from rfl];abel
  rw[hd,hp,hq,hb,hc];exact b5
theorem Z95 (h:ℕ) (r:1<=h) (k:ℕ):Rlz (12*h+3+2*k) {8*h+k,4*h+3+k} (R (4*h+1) 3+R k 2) (R (6*h+1+k) 2+{1}):=by
 have q:=Z94 15 8 7 5 7 1 (by omega) (by omega) Z93 (h-1) k;have hd:15+12*(h-1)+2*k=12*h+3+2*k:=by omega
 have i:8+8*(h-1)+k=8*h+k:=by omega
 have e:7+4*(h-1)+k=4*h+3+k:=by omega
 have o:5+4*(h-1)=4*h+1:=by omega
 have j:7+6*(h-1)+k=6*h+1+k:=by omega
 rwa[hd,i,e,o,j] at q
lemma Z96 (a:ℕ) (L:List ℕ):(ofList (a :: L):MN)={a}+ofList L:=rfl
lemma Z97 (A B:List ℕ):(ofList (A ++ B):MN)=ofList A+ofList B :=
 (coe_add A B).symm
structure MS (d p q:ℕ) (c:MN) where
 hd:d=p+q
 y:Perm (Fin d)
 z:Perm (Fin d)
 p0:Fin d
 q0:Fin d
 u0:Fin d
 v0:Fin d
 Vb:List (Fin d)
 Vc:List (Fin d)
 Qo:fC (y*z)={p,q}
 Qz:fC z=c
 Qq:¬ (y*z).SameCycle p0 q0
 Qf:∀ x:Fin d,(y*z).SameCycle p0 x\/(y*z).SameCycle q0 x
 V1:(y*z).SameCycle p0 u0
 V2:(y*z).SameCycle q0 v0
 Qc:y.SameCycle u0 v0
 Qd:∀ u∈Vb,(y*z).SameCycle p0 u
 Qe:∀ v∈Vc,(y*z).SameCycle q0 v
 Q0:Vb.Pairwise (λ u v=>¬ y.SameCycle u v)
 Q1:Vc.Pairwise (λ u v=>¬ y.SameCycle u v)
 Q2:∀ u∈Vb,∀ v∈Vc,¬ y.SameCycle u v
lemma MS.toR {d p q:ℕ} {c:MN} (M:MS d p q c):Rlz (p+q) {p,q} (fC M.y) c:=by
 classical
 have e:Rlz d {p,q} (fC M.y) c:=by
  have i:Transitive (M.y*M.z)⁻¹ M.y M.z:=by
   apply Z36 M.u0 M.v0
   ·
    intro x;rcases M.Qf x with h1 | h2
    · left;exact M.V1.symm.trans h1
    · right;exact M.V2.symm.trans h2
   · obtain ⟨k,hk⟩:=M.Qc.exists_nat_pow_eq;refine ⟨M.y^k,(Subgroup.closure _).pow_mem (Subgroup.subset_closure (by simp)) k,hk⟩
  refine ⟨(M.y*M.z)⁻¹,M.y,M.z,?_,rfl,M.Qz,by group,i⟩
  rw[Z13,M.Qo]
 have hd:=M.hd;subst hd;exact e
def MS.flip {d p q:ℕ} {c:MN} (M:MS d p q c):MS d q p c where
 hd:=M.hd.trans (aCm p q)
 y:=M.y
 z:=M.z
 p0:=M.q0
 q0:=M.p0
 u0:=M.v0
 v0:=M.u0
 Vb:=M.Vc
 Vc:=M.Vb
 Qo:=M.Qo.trans (pair_comm p q)
 Qz:=M.Qz
 Qq:=λ h=>M.Qq h.symm
 Qf:=λ x=>(M.Qf x).symm
 V1:=M.V2
 V2:=M.V1
 Qc:=M.Qc.symm
 Qd:=M.Qe
 Qe:=M.Qd
 Q0:=M.Q1
 Q1:=M.Q0
 Q2:=λ u hu v hv h=>M.Q2 v hv u hu h.symm
def MS.withPermLP {d p q:ℕ} {c:MN} (M:MS d p q c)
  (Vb':List (Fin d)) (hperm:Vb'.Perm M.Vb):MS d p q c where
 hd:=M.hd
 y:=M.y
 z:=M.z
 p0:=M.p0
 q0:=M.q0
 u0:=M.u0
 v0:=M.v0
 Vb:=Vb'
 Vc:=M.Vc
 Qo:=M.Qo
 Qz:=M.Qz
 Qq:=M.Qq
 Qf:=M.Qf
 V1:=M.V1
 V2:=M.V2
 Qc:=M.Qc
 Qd:=λ u hu=>M.Qd u (hperm.subset hu)
 Qe:=M.Qe
 Q0:=(hperm.pairwise_iff (λ {_ _} h=>λ hsc=>h hsc.symm)).mpr M.Q0
 Q1:=M.Q1
 Q2:=λ u hu v hv=>M.Q2 u (hperm.subset hu) v hv
def MS.ofGluing {l p q:ℕ} {W0 B0:Fin l->ℕ}
  {WP WQ BP BQ:List ℕ} {a7 a6 a2 w:ℕ} {c:MN}
  (hℓ:0< l)
  (G:GR l p q W0 B0 WP WQ BP BQ a7 a6 a2 w)
  (hc:ofList (ofFn B0)+ofList BP+R a2 1 +
     ofList BQ+R w 1=c)
  (r o:List (Fin l))
  (a5:r.Nodup) (a4:o.Nodup)
  (s:∀ i∈r,∀ j∈o,i≠j) :
  MS G.d p q c where
 hd:=G.hd
 y:=G.y
 z:=G.z
 p0:=G.p0
 q0:=G.q0
 u0:=G.wP ⟨0,hℓ⟩
 v0:=G.wQ ⟨0,hℓ⟩
 Vb:=r.map G.wP ++ G.Qw
 Vc:=o.map G.wQ ++ G.Qx
 Qo:=G.Qo
 Qz:=G.Qz.trans hc
 Qq:=G.Qq
 Qf:=G.Qf
 V1:=G.Q3 ⟨0,hℓ⟩
 V2:=G.Q4 ⟨0,hℓ⟩
 Qc:=G.V0 ⟨0,hℓ⟩
 Qd:=λ u hu=>by
  rcases mem_append.mp hu with h1 | h2
  · rcases lM.mp h1 with ⟨k,_,rfl⟩;exact G.Q3 k
  · exact G.Jj u h2
 Qe:=λ v hv=>by
  rcases mem_append.mp hv with h1 | h2
  · rcases lM.mp h1 with ⟨k,_,rfl⟩;exact G.Q4 k
  · exact G.Jl v h2
 Q0:=by
  rw[pairwise_append];refine ⟨?_,G.Je,?_⟩
  · rw[pairwise_map];exact a5.imp (λ {i j} t=>G.Jz i j t)
  ·
   intro u hu v hv e;rcases lM.mp hu with ⟨k,_,rfl⟩
   exact G.J6 v hv k e.symm
 Q1:=by
  rw[pairwise_append];refine ⟨?_,G.Jf,?_⟩
  · rw[pairwise_map];exact a4.imp (λ {i j} t (e:G.y.SameCycle (G.wQ i) (G.wQ j))=>G.Jz i j t ((G.V0 i).trans (e.trans (G.V0 j).symm)))
  ·
   intro u hu v hv e;rcases lM.mp hu with ⟨k,_,rfl⟩
   exact G.J7 v hv k e.symm
 Q2:=λ u hu v hv e=>by
  rcases mem_append.mp hu with h1 | h2 <;> rcases mem_append.mp hv with h3 | h4
  ·
   rcases lM.mp h1 with ⟨i,hi,rfl⟩
   rcases lM.mp h3 with ⟨j,hj,rfl⟩
   exact G.Jz i j (s i hi j hj) (e.trans (G.V0 j).symm)
  ·
   rcases lM.mp h1 with ⟨i,_,rfl⟩
   exact G.J7 v h4 i (e.symm.trans (G.V0 i))
  ·
   rcases lM.mp h3 with ⟨j,_,rfl⟩
   exact G.J6 u h2 j (e.trans (G.V0 j).symm)
  · exact G.Ja u h2 v h4 e
lemma Z98 {d:ℕ} (C:Perm (Fin d)) (a:Fin d):(C^oL C a) a=a:=by
 classical
 by_cases e:C a=a
 · rw[(Z8 C a).mpr e,pow_one];exact e
 ·
  have j:(C.cycleOf a).IsCycle:=isCycle_cycleOf C e;have o:oL C a=orderOf (C.cycleOf a):=by rw[Z9 e];exact j.orderOf.symm
  have i:∀ k:ℕ,(C^k) a=((C.cycleOf a)^k) a:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih =>
    rw[pow_succ',pow_succ',pM,pM,ih];have:C.SameCycle a (((C.cycleOf a)^k) a):=by rw[<- ih];exact scNp rfl
    exact this.cycleOf_apply.symm
  rw[i,o,pow_orderOf_eq_one,Perm.one_apply]
lemma Z99 {d:ℕ} (C:Perm (Fin d)) {a x:Fin d} (o:C.SameCycle a x) (q:a≠x):∃ m:ℕ,0< m/\m< oL C a/\(C^m) a=x:=by obtain ⟨m,e,i,j,_,_,_,_,_,_⟩:=Z20 C o q;exact ⟨m,e,i,j⟩
lemma MS.merge3_head {d p q:ℕ} {cm:MN} (M:MS d p q cm) {a b c:Fin d} {a6:List (Fin d)} (a4:M.Vb=a :: b :: c :: a6):∃ M':MS d p q cm,fC M'.y+{oL M.y a,oL M.y b,oL M.y c}=fC M.y+{oL M.y a+oL M.y b+oL M.y c}/\M'.Vb.map (oL M'.y)=(oL M.y a+oL M.y b+oL M.y c) :: a6.map (oL M.y)/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 classical
 have d3:=M.Q0;rw[a4] at d3;have h1:=pW.mp d3;have h2:=pW.mp h1.2;have h3:=pW.mp h2.2;have d1:¬ M.y.SameCycle a b:=h1.1 b (by simp);have d0:¬ M.y.SameCycle a c:=h1.1 c (by simp);have c9:¬ M.y.SameCycle b c:=h2.1 c (by simp);have j:(M.y*M.z).SameCycle M.p0 a:=M.Qd a (by rw[a4];simp);have c5:(M.y*M.z).SameCycle M.p0 b:=M.Qd b (by rw[a4];simp);have c3:(M.y*M.z).SameCycle M.p0 c:=M.Qd c (by rw[a4];simp)
 obtain ⟨y',c8',a9,c7,d2,c1',e,r⟩ :=
  Z44 M.y M.z (j.symm.trans c5) (j.symm.trans c3) d1 d0 c9
 have a2:∀ x,(y'*M.z).SameCycle M.p0 x↔(M.y*M.z).SameCycle M.p0 x:=by
  intro x;have b9:(y'*M.z).SameCycle a M.p0:=(a9 M.p0).mpr j.symm;constructor
  · intro h;exact j.trans ((a9 x).mp (b9.trans h))
  · intro h;exact b9.symm.trans ((a9 x).mpr (j.symm.trans h))
 have b6:∀ k:ℕ,((y'*M.z)^k) M.q0=((M.y*M.z)^k) M.q0:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih =>
   rw[pow_succ',pow_succ',pM,pM,ih];apply c7;intro h;exact M.Qq (j.trans (h.trans (scNp rfl).symm))
 have a8:∀ x,(y'*M.z).SameCycle M.q0 x↔(M.y*M.z).SameCycle M.q0 x:=by
  intro x;constructor
  · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[b6 k] at hk;exact scNp hk
  · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[b6 k,hk])
 have b8:∀ x u,M.y.SameCycle x u->y'.SameCycle x u:=by
  intro x u b7;by_cases b5:M.y.SameCycle a x
  · exact ((e x).mpr (Or.inl b5)).symm.trans ((e u).mpr (Or.inl (b5.trans b7)))
  ·
   by_cases b4:M.y.SameCycle b x
   · exact ((e x).mpr (Or.inr (Or.inl b4))).symm.trans ((e u).mpr (Or.inr (Or.inl (b4.trans b7))))
   ·
    by_cases b2:M.y.SameCycle c x
    · exact ((e x).mpr (Or.inr (Or.inr b2))).symm.trans ((e u).mpr (Or.inr (Or.inr (b2.trans b7))))
    · exact (r x u b5 b4 b2).mpr b7
 have a7:∀ x,¬ M.y.SameCycle a x->¬ M.y.SameCycle b x->¬ M.y.SameCycle c x ->
   oL y' x=oL M.y x:=by
  intro x b5 b4 b2;unfold oL;congr 1;ext u;simp only[Z1];exact r x u b5 b4 b2
 have i:∀ u∈a6,¬ M.y.SameCycle a u/\¬ M.y.SameCycle b u/\¬ M.y.SameCycle c u :=
  λ u hu=>⟨h1.1 u (by simp[hu]),h2.1 u (by simp[hu]),h3.1 u hu⟩
 have o:∀ v∈M.Vc,¬ M.y.SameCycle a v/\¬ M.y.SameCycle b v/\¬ M.y.SameCycle c v :=
  λ v hv=>⟨M.Q2 a (by rw[a4];simp) v hv,
       M.Q2 b (by rw[a4];simp) v hv,
       M.Q2 c (by rw[a4];simp) v hv⟩
 let M':MS d p q cm :=
  {
   hd:=M.hd
   y:=y'
   z:=M.z
   p0:=M.p0
   q0:=M.q0
   u0:=M.u0
   v0:=M.v0
   Vb:=a :: a6
   Vc:=M.Vc
   Qo:=d2.trans M.Qo
   Qz:=M.Qz
   Qq:=λ h=>M.Qq ((a2 M.q0).mp h)
   Qf:=λ x=>by rw[a2,a8];exact M.Qf x
   V1:=(a2 M.u0).mpr M.V1
   V2:=(a8 M.v0).mpr M.V2
   Qc:=b8 M.u0 M.v0 M.Qc
   Qd:=λ u hu=>(a2 u).mpr (by
    rcases lC.mp hu with rfl | hu'
    · exact j
    · exact M.Qd u (by rw[a4];simp[hu']))
   Qe:=λ v hv=>(a8 v).mpr (M.Qe v hv)
   Q0:=by
    apply pW.mpr;refine ⟨λ u hu a5=>?_,?_⟩
    ·
     obtain ⟨w,t,s⟩:=i u hu;rcases (e u).mp a5 with h | h | h
     · exact w h
     · exact t h
     · exact s h
    · exact h3.2.imp_of_mem λ {u v} hu hv c0 a5=>by obtain ⟨w,t,s⟩:=i u hu;exact c0 ((r u v w t s).mp a5)
   Q1:=M.Q1.imp_of_mem λ {u v} hu hv c0 a5=>by obtain ⟨w,t,s⟩:=o u hu;exact c0 ((r u v w t s).mp a5)
   Q2:=λ u hu v hv a5=>by
    obtain ⟨c6,c4,c2⟩:=o v hv;rcases lC.mp hu with rfl | hu'
    ·
     rcases (e v).mp a5 with h | h | h
     · exact c6 h
     · exact c4 h
     · exact c2 h
    ·
     obtain ⟨w,t,s⟩:=i u hu'
     exact M.Q2 u (by rw[a4];simp[hu']) v hv ((r u v w t s).mp a5) }
 refine ⟨M',c8',?_,?_⟩
 ·
  change oL y' a :: a6.map (oL y')=_
  rw[c1'];congr 1;apply map_congr_left;intro u hu;obtain ⟨w,t,s⟩:=i u hu;exact a7 u w t s
 · apply map_congr_left;intro v hv;obtain ⟨c6,c4,c2⟩:=o v hv;exact a7 v c6 c4 c2
lemma MS.mch {n p q:ℕ} {cm:MN} (M:MS n p q cm) {a b c d:Fin n} {b7:List (Fin n)} (b6:M.Vb=a :: b :: c :: d :: b7) {m1 m2 m3:ℕ} (h1:0< m1) (g9:m1< m2) (g8:m2< m3) (h3:m3< oL (M.y*M.z) a) (hb:((M.y*M.z)^m1) a=b) (hc:((M.y*M.z)^m2) a=c) (hd:((M.y*M.z)^m3) a=d):∃ M':MS n p q cm,fC M'.y+{oL M.y a,oL M.y b,oL M.y c,oL M.y d}=fC M.y+{oL M.y a+oL M.y c,oL M.y b+oL M.y d}/\M'.Vb=a :: b :: b7/\M'.Vb.map (oL M'.y)=(oL M.y a+oL M.y c) :: (oL M.y b+oL M.y d) :: b7.map (oL M.y)/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y)/\(∀ e0 e1:Fin n,(M.y*M.z) e0=e1->e1≠a->e1≠b->e1≠c->e1≠d->(M'.y*M'.z) e0=e1):=by
 classical
 have g0:=M.Q0;rw[b6] at g0;have d2:=pW.mp g0;have d8:=pW.mp d2.2;have e6:=pW.mp d8.2;have g1:=pW.mp e6.2;have a4:¬ M.y.SameCycle a b:=d2.1 b (by simp);have b4:¬ M.y.SameCycle a c:=d2.1 c (by simp);have b9:¬ M.y.SameCycle a d:=d2.1 d (by simp);have a2:¬ M.y.SameCycle b c:=d8.1 c (by simp);have d9:¬ M.y.SameCycle b d:=d8.1 d (by simp);have b8:¬ M.y.SameCycle c d:=e6.1 d (by simp);have w:(M.y*M.z).SameCycle M.p0 a:=M.Qd a (by rw[b6];simp);have f5:(M.y*M.z).SameCycle M.p0 b:=M.Qd b (by rw[b6];simp);let t:=swap a c*M.y;let y':=swap b d*t;have a6:y'*M.z=(swap b d*swap a c)*(M.y*M.z):=by simp[y',t,mul_assoc]
 obtain ⟨c6,f7,f9⟩:=Z22 (M.y*M.z) h1 g9 g8 h3 hb hc hd;have g6:=fcSm M.y b4;have a5:¬ t.SameCycle b d:=by intro h;have:=(scSo M.y a4 (λ h'=>a2 h'.symm)).mp h;exact d9 this
 have d0:oL t b=oL M.y b:=by unfold oL;congr 1;ext u;simp only[Z1];exact scSo M.y a4 (λ h'=>a2 h'.symm)
 have c9:oL t d=oL M.y d:=by unfold oL;congr 1;ext u;simp only[Z1];exact scSo M.y b9 b8
 have c8:¬ t.SameCycle a b:=by
  intro h;rcases (scSm M.y b4 b).mp h with h' | h'
  · exact a4 h'
  · exact a2 h'.symm
 have c7:¬ t.SameCycle a d:=by
  intro h;rcases (scSm M.y b4 d).mp h with h' | h'
  · exact b9 h'
  · exact b8 h'
 have f3:=fcSm t a5;rw[d0,c9] at f3
 have f8':fC y'+{oL M.y a,oL M.y b,oL M.y c,oL M.y d} =
   fC M.y+{oL M.y a+oL M.y c,oL M.y b+oL M.y d}:=by
  have h1':fC t+({oL M.y a}+{oL M.y c}) =
    fC M.y+{oL M.y a+oL M.y c}:=g6
  have h2':fC y'+({oL M.y b}+{oL M.y d}) =
    fC t+{oL M.y b+oL M.y d}:=f3
  have h4:({oL M.y a,oL M.y b,oL M.y c,oL M.y d}:MN) =
    ({oL M.y a}+{oL M.y c})+({oL M.y b}+{oL M.y d}):=by
   simp only[iC,<- singleton_add];abel
  have g7:({oL M.y a+oL M.y c,oL M.y b+oL M.y d}:MN) =
    {oL M.y a+oL M.y c}+{oL M.y b+oL M.y d}:=rfl
  rw[h4,g7]
  calc fC y'+(({oL M.y a}+{oL M.y c})+({oL M.y b}+{oL M.y d}))
   = (fC y'+({oL M.y b}+{oL M.y d}))+({oL M.y a}+{oL M.y c}):=by abel
   _= (fC t+{oL M.y b+oL M.y d})+({oL M.y a}+{oL M.y c}):=by rw[h2']
   _= (fC t+({oL M.y a}+{oL M.y c}))+{oL M.y b+oL M.y d}:=by abel
   _= (fC M.y+{oL M.y a+oL M.y c})+{oL M.y b+oL M.y d}:=by rw[h1']
   _= fC M.y+({oL M.y a+oL M.y c}+{oL M.y b+oL M.y d}):=by abel
 have e:∀ x,y'.SameCycle a x↔M.y.SameCycle a x\/M.y.SameCycle c x:=by intro x;rw[scSo t (λ h=>c8 h.symm) (λ h=>c7 h.symm)];exact scSm M.y b4 x
 have i:∀ x,y'.SameCycle b x↔M.y.SameCycle b x\/M.y.SameCycle d x:=by intro x;rw[scSm t a5 x];rw[scSo M.y a4 (λ h=>a2 h.symm),scSo M.y b9 b8]
 have s:∀ x u,¬ M.y.SameCycle a x->¬ M.y.SameCycle b x->¬ M.y.SameCycle c x->¬ M.y.SameCycle d x ->
   (y'.SameCycle x u↔M.y.SameCycle x u):=by
  intro x u c4 c3 c2 c1;have e4:¬ t.SameCycle b x:=λ h=>c3 ((scSo M.y a4 (λ h'=>a2 h'.symm)).mp h);have e3:¬ t.SameCycle d x:=λ h=>c1 ((scSo M.y b9 b8).mp h);rw[scSo t e4 e3];exact scSo M.y c4 c2
 have f0':oL y' a=oL M.y a+oL M.y c:=by
  unfold oL;have d5:Z0 y' a=Z0 M.y a ∪ Z0 M.y c:=by ext x;simp only[Z1,mem_union];exact e x
  rw[d5,card_union_of_disjoint (Z4 b4)]
 have e9':oL y' b=oL M.y b+oL M.y d:=by
  unfold oL;have d5:Z0 y' b=Z0 M.y b ∪ Z0 M.y d:=by ext x;simp only[Z1,mem_union];exact i x
  rw[d5,card_union_of_disjoint (Z4 d9)]
 have c0:∀ x,¬ M.y.SameCycle a x->¬ M.y.SameCycle b x->¬ M.y.SameCycle c x->¬ M.y.SameCycle d x ->
   oL y' x=oL M.y x:=by
  intro x c4 c3 c2 c1;unfold oL;congr 1;ext u;simp only[Z1];exact s x u c4 c3 c2 c1
 have e2:∀ x u,M.y.SameCycle x u->y'.SameCycle x u:=by
  intro x u d1;by_cases c4:M.y.SameCycle a x
  · exact ((e x).mpr (Or.inl c4)).symm.trans ((e u).mpr (Or.inl (c4.trans d1)))
  ·
   by_cases c2:M.y.SameCycle c x
   · exact ((e x).mpr (Or.inr c2)).symm.trans ((e u).mpr (Or.inr (c2.trans d1)))
   ·
    by_cases c3:M.y.SameCycle b x
    · exact ((i x).mpr (Or.inl c3)).symm.trans ((i u).mpr (Or.inl (c3.trans d1)))
    ·
     by_cases c1:M.y.SameCycle d x
     · exact ((i x).mpr (Or.inr c1)).symm.trans ((i u).mpr (Or.inr (c1.trans d1)))
     · exact (s x u c4 c3 c2 c1).mpr d1
 have b5:∀ x,(y'*M.z).SameCycle M.p0 x↔(M.y*M.z).SameCycle M.p0 x:=by
  intro x;rw[a6];have e7:((swap b d*swap a c)*(M.y*M.z)).SameCycle a M.p0:=(c6 M.p0).mpr w.symm;constructor
  · intro h;exact w.trans ((c6 x).mp (e7.trans h))
  · intro h;exact e7.symm.trans ((c6 x).mpr (w.symm.trans h))
 have d3:∀ k:ℕ,((y'*M.z)^k) M.q0=((M.y*M.z)^k) M.q0:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih =>
   rw[pow_succ',pow_succ',pM,pM,ih];change (y'*M.z) (((M.y*M.z)^k) M.q0)=(M.y*M.z) (((M.y*M.z)^k) M.q0);rw[a6];apply f7;intro h;exact M.Qq (w.trans (h.trans (scNp rfl).symm))
 have c5:∀ x,(y'*M.z).SameCycle M.q0 x↔(M.y*M.z).SameCycle M.q0 x:=by
  intro x;constructor
  · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[d3 k] at hk;exact scNp hk
  · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[d3 k,hk])
 have j:∀ u∈b7,¬ M.y.SameCycle a u/\¬ M.y.SameCycle b u/\¬ M.y.SameCycle c u/\¬ M.y.SameCycle d u :=
  λ u hu=>⟨d2.1 u (by simp[hu]),d8.1 u (by simp[hu]),e6.1 u (by simp[hu]),g1.1 u hu⟩
 have o:∀ v∈M.Vc,¬ M.y.SameCycle a v/\¬ M.y.SameCycle b v/\¬ M.y.SameCycle c v/\¬ M.y.SameCycle d v :=
  λ v hv=>⟨M.Q2 a (by rw[b6];simp) v hv,M.Q2 b (by rw[b6];simp) v hv,
        M.Q2 c (by rw[b6];simp) v hv,M.Q2 d (by rw[b6];simp) v hv⟩
 let M':MS n p q cm :=
  {
   hd:=M.hd
   y:=y'
   z:=M.z
   p0:=M.p0
   q0:=M.q0
   u0:=M.u0
   v0:=M.v0
   Vb:=a :: b :: b7
   Vc:=M.Vc
   Qo:=by rw[a6,f9,M.Qo]
   Qz:=M.Qz
   Qq:=λ h=>M.Qq ((b5 M.q0).mp h)
   Qf:=λ x=>by rw[b5,c5];exact M.Qf x
   V1:=(b5 M.u0).mpr M.V1
   V2:=(c5 M.v0).mpr M.V2
   Qc:=e2 M.u0 M.v0 M.Qc
   Qd:=λ u hu=>(b5 u).mpr (by
    rcases lC.mp hu with d4 | e5
    · rw[d4];exact w
    ·
     rcases lC.mp e5 with d6 | d7
     · rw[d6];exact f5
     · exact M.Qd u (by rw[b6];simp[d7]))
   Qe:=λ v hv=>(c5 v).mpr (M.Qe v hv)
   Q0:=by
    apply pW.mpr;refine ⟨λ u hu r=>?_,?_⟩
    ·
     rcases lC.mp hu with d4 | hu'
     ·
      rw[d4] at r;rcases (e b).mp r with h | h
      · exact a4 h
      · exact a2 h.symm
     ·
      obtain ⟨b2,_,a8,_⟩:=j u hu';rcases (e u).mp r with h | h
      · exact b2 h
      · exact a8 h
    ·
     apply pW.mpr;refine ⟨λ u hu r=>?_,?_⟩
     ·
      obtain ⟨_,a9,_,a7⟩:=j u hu;rcases (i u).mp r with h | h
      · exact a9 h
      · exact a7 h
     · exact g1.2.imp_of_mem λ {u v} hu hv e8 r=>by obtain ⟨b2,a9,a8,a7⟩:=j u hu;exact e8 ((s u v b2 a9 a8 a7).mp r)
   Q1:=M.Q1.imp_of_mem λ {u v} hu hv e8 r=>by obtain ⟨b2,a9,a8,a7⟩:=o u hu;exact e8 ((s u v b2 a9 a8 a7).mp r)
   Q2:=λ u hu v hv r=>by
    obtain ⟨f6,f4,f2,f1⟩:=o v hv;rcases lC.mp hu with d4 | e5
    ·
     rw[d4] at r;rcases (e v).mp r with h | h
     · exact f6 h
     · exact f2 h
    ·
     rcases lC.mp e5 with d6 | d7
     ·
      rw[d6] at r;rcases (i v).mp r with h | h
      · exact f4 h
      · exact f1 h
     ·
      obtain ⟨b2,a9,a8,a7⟩:=j u d7
      exact M.Q2 u (by rw[b6];simp[d7]) v hv ((s u v b2 a9 a8 a7).mp r) }
 refine ⟨M',f8',rfl,?_,?_,?_⟩
 ·
  change oL y' a :: oL y' b :: b7.map (oL y')=_
  rw[f0',e9'];congr 1;congr 1;apply map_congr_left;intro u hu;obtain ⟨b2,a9,a8,a7⟩:=j u hu;exact c0 u b2 a9 a8 a7
 · apply map_congr_left;intro v hv;obtain ⟨f6,f4,f2,f1⟩:=o v hv;exact c0 v f6 f4 f2 f1
 · intro e0 e1 he g5 g4 g3 g2;change (y'*M.z) e0=e1;rw[a6,pM,he,pM,sN g5 g3,sN g4 g2]
lemma Z100 {d:ℕ} (C:Perm (Fin d)) {s r q o:Fin d} (h1:C.SameCycle s r) (h2:C.SameCycle s q) (h3:C.SameCycle s o) (b9:s≠r) (b8:s≠q) (b7:s≠o) (c2:r≠q) (c1:r≠o) (c0:q≠o):∃(va vb vc:Fin d) (ma mb mc:ℕ),[va,vb,vc].Perm [r,q,o]/\0< ma/\ma< mb/\mb< mc/\mc< oL C s/\(C^ma) s=va/\(C^mb) s=vb/\(C^mc) s=vc:=by
 obtain ⟨k1,v,a4,j⟩:=Z99 C h1 b9;obtain ⟨k2,u,a2,i⟩:=Z99 C h2 b8;obtain ⟨k3,t,w,e⟩:=Z99 C h3 b7;have b6:k1≠k2:=λ h=>c2 (j.symm.trans (h▸i));have b5:k1≠k3:=λ h=>c1 (j.symm.trans (h▸e));have b4:k2≠k3:=λ h=>c0 (i.symm.trans (h▸e));rcases lt_or_gt_of_ne b6 with a7 | b2 <;>
 rcases lt_or_gt_of_ne b5 with a6 | a9 <;>
 rcases lt_or_gt_of_ne b4 with a5 | a8
 · exact ⟨r,q,o,k1,k2,k3,List.Perm.refl _,v,a7,a5,w,j,i,e⟩
 · exact ⟨r,o,q,k1,k3,k2,List.Perm.cons r (List.Perm.swap q o []),v,a6,a8,a2,j,e,i⟩
 · omega
 · exact ⟨o,r,q,k3,k1,k2,(List.Perm.swap r o [q]).trans (List.Perm.cons r (List.Perm.swap q o [])),t,a9,a7,a2,e,j,i⟩
 · exact ⟨q,r,o,k2,k1,k3,List.Perm.swap r q [o],u,b2,a6,w,i,j,e⟩
 · omega
 · exact ⟨q,o,r,k2,k3,k1,(List.Perm.cons q (List.Perm.swap r o [])).trans (List.Perm.swap r q [o]),u,a5,a9,a4,i,e,j⟩
 · exact ⟨o,q,r,k3,k2,k1,((List.Perm.swap q o [r]).trans (List.Perm.cons q (List.Perm.swap r o []))).trans (List.Perm.swap r q [o]),t,a8,b2,a4,e,i,j⟩
lemma MS.merge_43_head {d p q:ℕ} {cm:MN} (M:MS d p q cm) {o u1 u2 u3:Fin d} {i:List (Fin d)} (e:M.Vb=o :: u1 :: u2 :: u3 :: i) (b5:oL M.y o=1) (c8:oL M.y u1=2) (c7:oL M.y u2=2) (c6:oL M.y u3=2):∃ M':MS d p q cm,fC M'.y+{1,2,2,2}=fC M.y+{3,4}/\M'.Vb.map (oL M'.y)=3 :: 4 :: i.map (oL M.y)/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 classical
 have b4:=M.Q0;rw[e] at b4;have a5:=pW.mp b4;have a9:=pW.mp a5.2;have c1:=pW.mp a9.2;have u:∀ x y,¬ M.y.SameCycle x y->x≠y:=λ x y h c4=>h (c4▸sR M.y x);have j:(M.y*M.z).SameCycle M.p0 o:=M.Qd o (by rw[e];simp);have a8:(M.y*M.z).SameCycle M.p0 u1:=M.Qd u1 (by rw[e];simp);have a7:(M.y*M.z).SameCycle M.p0 u2:=M.Qd u2 (by rw[e];simp);have a6:(M.y*M.z).SameCycle M.p0 u3:=M.Qd u3 (by rw[e];simp)
 obtain ⟨va,vb,vc,ma,mb,mc,a4,c3,b7,b6,c2,c0,b9,b8⟩ :=
  Z100 (M.y*M.z)
   (j.symm.trans a8) (j.symm.trans a7) (j.symm.trans a6)
   (u _ _ (a5.1 u1 (by simp))) (u _ _ (a5.1 u2 (by simp))) (u _ _ (a5.1 u3 (by simp)))
   (u _ _ (a9.1 u2 (by simp))) (u _ _ (a9.1 u3 (by simp))) (u _ _ (c1.1 u3 (by simp)))
 have a2:∀ v∈([va,vb,vc]:List (Fin d)),oL M.y v=2:=by intro v hv;have hv':v∈([u1,u2,u3]:List (Fin d)):=a4.subset hv;simp only[lC,not_mem_nil,or_false] at hv';rcases hv' with rfl | rfl | rfl <;> assumption
 have t:oL M.y va=2:=a2 va (by simp);have s:oL M.y vb=2:=a2 vb (by simp);have r:oL M.y vc=2:=a2 vc (by simp);have w:(o :: va :: vb :: vc :: i).Perm M.Vb:=by rw[e];exact List.Perm.cons o (by simpa using a4.append_right i)
 let M1:=M.withPermLP (o :: va :: vb :: vc :: i) w;obtain ⟨M',b2',_,e',c5',_⟩:=M1.mch rfl c3 b7 b6 c2 c0 b9 b8;refine ⟨M',?_,?_,c5'⟩
 ·
  change fC M'.y+{oL M.y o,oL M.y va,oL M.y vb,oL M.y vc} =
   fC M.y+{oL M.y o+oL M.y vb,oL M.y va+oL M.y vc} at b2'
  rw[b5,t,s,r] at b2';simpa using b2'
 ·
  change M'.Vb.map (oL M'.y) =
   (oL M.y o+oL M.y vb) :: (oL M.y va+oL M.y vc) :: i.map (oL M.y) at e'
  rw[b5,t,s,r] at e';exact e'
lemma Z101 {d:ℕ} (C:Perm (Fin d)) {s w j i e:Fin d} (d3:C.SameCycle s w) (e9:C.SameCycle s j) (e8:C.SameCycle s i) (e7:C.SameCycle s e) (e4:s≠w) (e3:s≠j) (e2:s≠i) (e1:s≠e) (d2:w≠j) (d1:w≠i) (d0:w≠e) (e0:j≠i) (d9:j≠e) (d8:i≠e):∃(u v ya yb yc:Fin d) (m1 m2 m3:ℕ),[u,v].Perm [s,w]/\[ya,yb,yc].Perm [j,i,e]/\0< m1/\m1< m2/\m2< m3/\m3< oL C u/\(C^m1) u=v/\(C^m2) u=ya/\(C^m3) u=yb:=by
 obtain ⟨m,c3,f1,a2⟩:=Z99 C d3 e4;obtain ⟨k1,a8,b7,r⟩:=Z99 C e9 e3;obtain ⟨k2,a7,b6,q⟩:=Z99 C e8 e2;obtain ⟨k3,a6,b5,o⟩:=Z99 C e7 e1;have e6:k1≠m:=λ h=>d2 (a2.symm.trans (h▸r));have e5:k2≠m:=λ h=>d1 (a2.symm.trans (h▸q));have c4:k3≠m:=λ h=>d0 (a2.symm.trans (h▸o));have c7:k1≠k2:=λ h=>e0 (r.symm.trans (h▸q));have c6:k1≠k3:=λ h=>d9 (r.symm.trans (h▸o));have c5:k2≠k3:=λ h=>d8 (q.symm.trans (h▸o))
 have t:∀(a b c:Fin d) (ka kb:ℕ),[a,b,c].Perm [j,i,e]->m< ka->ka< kb->kb< oL C s->(C^ka) s=a->(C^kb) s=b->∃(u v ya yb yc:Fin d) (m1 m2 m3:ℕ),[u,v].Perm [s,w]/\[ya,yb,yc].Perm [j,i,e]/\0< m1/\m1< m2/\m2< m3/\m3< oL C u/\(C^m1) u=v/\(C^m2) u=ya/\(C^m3) u=yb :=
  λ a b c ka kb hp h1 h2 h3 ha hb =>
   ⟨s,w,a,b,c,m,ka,kb,List.Perm.refl _,hp,c3,h1,h2,h3,a2,ha,hb⟩
 have a4:∀(a b c:Fin d) (ka kb:ℕ),[a,b,c].Perm [j,i,e]->0< ka->ka< kb->kb< m->(C^ka) s=a->(C^kb) s=b->∃(u v ya yb yc:Fin d) (m1 m2 m3:ℕ),[u,v].Perm [s,w]/\[ya,yb,yc].Perm [j,i,e]/\0< m1/\m1< m2/\m2< m3/\m3< oL C u /\
    (C^m1) u=v/\(C^m2) u=ya/\(C^m3) u=yb:=by
  intro a b c ka kb hp f4 f3 f2 ha hb;let L:=oL C s;have f0:oL C w=L:=(oLsc d3).symm;have a5:(C^(L-m)) w=s:=by rw[<- a2,<- pM,<- pow_add,nS (by omega)];exact Z98 C s
  have c2:(C^(L-m+ka)) w=a:=by rw[aCm,pow_add,pM,a5,ha]
  have c1:(C^(L-m+kb)) w=b:=by rw[aCm,pow_add,pM,a5,hb]
  exact ⟨w,s,a,b,c,L-m,L-m+ka,L-m+kb,
   List.Perm.swap s w [],hp,by omega,by omega,by omega,by rw[f0];omega,
   a5,c2,c1⟩
 have c0:[j,i,e].Perm [j,i,e]:=List.Perm.refl _
 have b2:[i,j,e].Perm [j,i,e]:=List.Perm.swap j i [e];have b4:[j,e,i].Perm [j,i,e]:=List.Perm.cons j (List.Perm.swap i e []);have b9:[e,j,i].Perm [j,i,e]:=(List.Perm.swap j e [i]).trans b4;have a9:[i,e,j].Perm [j,i,e]:=(List.Perm.cons i (List.Perm.swap j e [])).trans b2;have b8:[e,i,j].Perm [j,i,e]:=(List.Perm.swap i e [j]).trans a9;rcases lt_or_gt_of_ne e6 with d6 | d7 <;>
 rcases lt_or_gt_of_ne e5 with d4 | d5
 ·
  rcases lt_or_gt_of_ne c7 with h | h
  · exact a4 j i e k1 k2 c0 a8 h d4 r q
  · exact a4 i j e k2 k1 b2 a7 h d6 q r
 ·
  rcases lt_or_gt_of_ne c4 with c8 | c9
  ·
   rcases lt_or_gt_of_ne c6 with h | h
   · exact a4 j e i k1 k3 b4 a8 h c8 r o
   · exact a4 e j i k3 k1 b9 a6 h d6 o r
  ·
   rcases lt_or_gt_of_ne c5 with h | h
   · exact t i e j k2 k3 a9 d5 h b5 q o
   · exact t e i j k3 k2 b8 c9 h b6 o q
 ·
  rcases lt_or_gt_of_ne c4 with c8 | c9
  ·
   rcases lt_or_gt_of_ne c5 with h | h
   · exact a4 i e j k2 k3 a9 a7 h c8 q o
   · exact a4 e i j k3 k2 b8 a6 h d4 o q
  ·
   rcases lt_or_gt_of_ne c6 with h | h
   · exact t j e i k1 k3 b4 d7 h b5 r o
   · exact t e j i k3 k1 b9 c9 h b7 o r
 ·
  rcases lt_or_gt_of_ne c7 with h | h
  · exact t j i e k1 k2 c0 d7 h b6 r q
  · exact t i j e k2 k1 b2 d5 h b7 q r
lemma MS.merge_33_2x3_head {d p q:ℕ} {cm:MN} (M:MS d p q cm) {x1 x2 y1 y2 y3:Fin d} {i:List (Fin d)} {s j:ℕ} (a5:M.Vb=x1 :: x2 :: y1 :: y2 :: y3 :: i) (f0:oL M.y x1=s) (e9:oL M.y x2=s) (e8:oL M.y y1=j) (e7:oL M.y y2=j) (e6:oL M.y y3=j):∃ M':MS d p q cm,fC M'.y+{s,s,j,j}=fC M.y+{s+j,s+j}/\(∃ r1 r2 yc:Fin d,M'.Vb=r1 :: r2 :: yc :: i/\M'.Vb.map (oL M'.y)=(s+j) :: (s+j) :: j :: i.map (oL M.y))/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y)/\(∀ e0 e1:Fin d,(M.y*M.z) e0=e1->e1≠x1->e1≠x2->e1≠y1->e1≠y2->e1≠y3->(M'.y*M'.z) e0=e1)/\(∀ r∈i,oL M'.y r=oL M.y r):=by
 classical
 have d1:=M.Q0;rw[a5] at d1;have b6:=pW.mp d1;have c0:=pW.mp b6.2;have c7:=pW.mp c0.2;have d9:=pW.mp c7.2;have o:∀ u v,¬ M.y.SameCycle u v->u≠v:=λ u v h e4=>h (e4▸sR M.y u);have b2:(M.y*M.z).SameCycle M.p0 x1:=M.Qd x1 (by rw[a5];simp);have d5:(M.y*M.z).SameCycle M.p0 x2:=M.Qd x2 (by rw[a5];simp);have d4:(M.y*M.z).SameCycle M.p0 y1:=M.Qd y1 (by rw[a5];simp);have d3:(M.y*M.z).SameCycle M.p0 y2:=M.Qd y2 (by rw[a5];simp);have d2:(M.y*M.z).SameCycle M.p0 y3:=M.Qd y3 (by rw[a5];simp)
 obtain ⟨u,v,ya,yb,yc,m1,m2,m3,c6,c5,e3,d7,d6,e2,c9,c4,c3⟩ :=
  Z101 (M.y*M.z)
   (b2.symm.trans d5) (b2.symm.trans d4) (b2.symm.trans d3) (b2.symm.trans d2)
   (o _ _ (b6.1 x2 (by simp)))
   (o _ _ (b6.1 y1 (by simp))) (o _ _ (b6.1 y2 (by simp))) (o _ _ (b6.1 y3 (by simp)))
   (o _ _ (c0.1 y1 (by simp))) (o _ _ (c0.1 y2 (by simp))) (o _ _ (c0.1 y3 (by simp)))
   (o _ _ (c7.1 y2 (by simp))) (o _ _ (c7.1 y3 (by simp))) (o _ _ (d9.1 y3 (by simp)))
 have b8:∀ w∈([u,v]:List (Fin d)),oL M.y w=s:=by intro w hw;have hw':w∈([x1,x2]:List (Fin d)):=c6.subset hw;simp only[lC,not_mem_nil,or_false] at hw';rcases hw' with rfl | rfl <;> assumption
 have a4:∀ w∈([ya,yb,yc]:List (Fin d)),oL M.y w=j:=by intro w hw;have hw':w∈([y1,y2,y3]:List (Fin d)):=c5.subset hw;simp only[lC,not_mem_nil,or_false] at hw';rcases hw' with rfl | rfl | rfl <;> assumption
 have b5:oL M.y u=s:=b8 u (by simp);have b4:oL M.y v=s:=b8 v (by simp);have a7:oL M.y ya=j:=a4 ya (by simp);have a6:oL M.y yb=j:=a4 yb (by simp);have c1:oL M.y yc=j:=a4 yc (by simp)
 have a9:(u :: v :: ya :: yb :: yc :: i).Perm M.Vb:=by
  rw[a5]
  have e5:([u,v] ++ [ya,yb,yc] ++ i).Perm ([x1,x2] ++ [y1,y2,y3] ++ i) :=
   (c6.append c5).append_right i
  simpa using e5
 let M1:=M.withPermLP (u :: v :: ya :: yb :: yc :: i) a9
 obtain ⟨M',c8',b9,e,c2,d8'⟩ :=
  M1.mch rfl e3 d7 d6 e2 c9 c4 c3
 have e':M'.Vb.map (oL M'.y)=(s+j) :: (s+j) :: j :: i.map (oL M.y):=by
  change M'.Vb.map (oL M'.y) =
   (oL M.y u+oL M.y ya) :: (oL M.y v+oL M.y yb) ::
    (yc :: i).map (oL M.y) at e
  rw[b5,b4,List.map_cons,c1,a7,a6] at e;exact e
 refine ⟨M',?_,⟨u,v,yc,b9,e'⟩,c2,?_,?_⟩
 ·
  change fC M'.y+{oL M.y u,oL M.y v,oL M.y ya,oL M.y yb} =
   fC M.y+{oL M.y u+oL M.y ya,oL M.y v+oL M.y yb} at c8'
  rw[b5,b4,a7,a6] at c8';exact c8'
 ·
  intro e0 e1 he f5 f4 f3 f2 f1;have a8:∀ w∈([u,v]:List (Fin d)),e1≠w:=λ w hw=>by have:=c6.subset hw;simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl <;> assumption
  have a2:∀ w∈([ya,yb,yc]:List (Fin d)),e1≠w:=λ w hw=>by have:=c5.subset hw;simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  exact d8' e0 e1 he (a8 u (by simp)) (a8 v (by simp))
   (a2 ya (by simp)) (a2 yb (by simp))
 ·
  intro r hr;have b7:i.map (oL M'.y)=i.map (oL M.y):=by rw[b9] at e';simp only[List.map_cons,List.cons.injEq] at e';exact e'.2.2.2
  have d0:∀(L:List (Fin d)),L.map (oL M'.y)=L.map (oL M.y) ->
    ∀ w∈L,oL M'.y w=oL M.y w:=by
   intro L hL;induction L with
   | nil=>intro w hw;cases hw
   | cons a t ih =>
    simp only[List.map_cons,List.cons.injEq] at hL;intro w hw;rcases lC.mp hw with rfl | hw'
    · exact hL.1
    · exact ih hL.2 w hw'
  exact d0 i b7 r hr
lemma MS.merge_33_adjacent_head {d p q:ℕ} {cm:MN} (M:MS d p q cm) {a0 a1 t s:Fin d} {r:List (Fin d)} (e:M.Vb=a0 :: a1 :: t :: s :: r) (c2:(M.y*M.z) a0=a1) (a7:oL M.y a0=2) (a6:oL M.y a1=2) (a5:oL M.y t=1) (a4:oL M.y s=1):∃ M':MS d p q cm,fC M'.y+{2,2,1,1}=fC M.y+{3,3}/\M'.Vb.map (oL M'.y)=3 :: 3 :: r.map (oL M.y)/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 classical
 have b8:=M.Q0;rw[e] at b8;have a9:=pW.mp b8;have a8:=pW.mp a9.2;have c7:=pW.mp a8.2;have a2:∀ u v,¬ M.y.SameCycle u v->u≠v:=λ u v h d0=>h (d0▸sR M.y u);have b2:(M.y*M.z).SameCycle M.p0 a0:=M.Qd a0 (by rw[e];simp);have c0:(M.y*M.z).SameCycle M.p0 t:=M.Qd t (by rw[e];simp);have b9:(M.y*M.z).SameCycle M.p0 s:=M.Qd s (by rw[e];simp)
 obtain ⟨k1,c5,b5,o⟩ :=
  Z99 (M.y*M.z) (b2.symm.trans c0) (a2 _ _ (a9.1 t (by simp)))
 obtain ⟨k2,c3,b4,j⟩ :=
  Z99 (M.y*M.z) (b2.symm.trans b9) (a2 _ _ (a9.1 s (by simp)))
 have i:((M.y*M.z)^1) a0=a1:=by simpa using c2
 have c6:k1≠1:=λ h=>a2 _ _ (a8.1 t (by simp)) (i.symm.trans (h▸o));have c4:k2≠1:=λ h=>a2 _ _ (a8.1 s (by simp)) (i.symm.trans (h▸j));have c1:k1≠k2:=λ h=>a2 _ _ (c7.1 s (by simp)) (o.symm.trans (h▸j));rcases lt_or_gt_of_ne c1 with c8 | c9
 ·
  obtain ⟨M',w',_,e',b6',_⟩ :=
   M.mch e (by omega:0< 1) (by omega:1< k1) c8 b4 i o j
  refine ⟨M',?_,?_,b6'⟩
  · rw[a7,a6,a5,a4] at w';exact w'
  · rw[a7,a6,a5,a4] at e';exact e'
 ·
  have b7:(a0 :: a1 :: s :: t :: r).Perm M.Vb:=by
   rw[e];exact List.Perm.cons a0 (List.Perm.cons a1 (List.Perm.swap t s r))
  let M1:=M.withPermLP (a0 :: a1 :: s :: t :: r) b7
  obtain ⟨M',w',_,e',b6',_⟩ :=
   M1.mch rfl (by omega:0< 1) (by omega:1< k2) c9 b5 i j o
  refine ⟨M',?_,?_,b6'⟩
  ·
   change fC M'.y+{oL M.y a0,oL M.y a1,oL M.y s,oL M.y t} =
    fC M.y+{oL M.y a0+oL M.y s,oL M.y a1+oL M.y t} at w'
   rw[a7,a6,a5,a4] at w';exact w'
  ·
   change M'.Vb.map (oL M'.y) =
    (oL M.y a0+oL M.y s) :: (oL M.y a1+oL M.y t) :: r.map (oL M.y) at e'
   rw[a7,a6,a5,a4] at e';exact e'
lemma Z102 {α β:Type*} (f:α->β):∀(L:List α) (B:List β),(L.map f).Perm B->∃ L':List α,L'.Perm L/\L'.map f=B:=by
 intro L B i;induction B generalizing L with
 | nil =>
  have q:L=[]:=List.map_eq_nil_iff.mp i.symm.nil_eq.symm;subst q;exact ⟨[],List.Perm.refl _,rfl⟩
 | cons b B' ih =>
  have t:b∈L.map f:=i.symm.subset (by simp);rcases lM.mp t with ⟨a,ha,rfl⟩
  obtain ⟨L1,L2,rfl⟩:=List.append_of_mem ha;have e:(a :: (L1 ++ L2)).Perm (L1 ++ a :: L2):=(List.perm_middle).symm;have j:((L1 ++ L2).map f).Perm B':=((e.map f).trans i).cons_inv;obtain ⟨o,r,s⟩:=ih (L1 ++ L2) j;exact ⟨a :: o,(List.Perm.cons a r).trans e,by simp[s]⟩
lemma MS.reorderLP {d p q:ℕ} {o:MN} (M:MS d p q o) (B:List ℕ) (r:(M.Vb.map (oL M.y):MN)=ofList B):∃ M':MS d p q o,M'.y=M.y/\M'.z=M.z/\M'.Vb.map (oL M'.y)=B/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by have j:(M.Vb.map (oL M.y)).Perm B:=coe_eq_coe.mp r;obtain ⟨LP',e,i⟩:=Z102 (oL M.y) M.Vb B j;exact ⟨M.withPermLP LP' e,rfl,rfl,i,rfl⟩
lemma MS.iter_merge_t3_on_P {d p q:ℕ} {cm:MN}:∀(k:ℕ) (M:MS d p q cm) (i:List ℕ),(M.Vb.map (oL M.y):MN)=R (3*k) 1+ofList i->∃ M':MS d p q cm,fC M'.y+R (3*k) 1=fC M.y+R k 3/\(M'.Vb.map (oL M'.y):MN)=R k 3+ofList i/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro k;induction k with
 | zero =>
  intro M i t;exact ⟨M,by simp,by simpa using t,rfl⟩
 | succ k ih =>
  intro M i t
  have hB:(M.Vb.map (oL M.y):MN) =
    ofList (1 :: 1 :: 1 :: (List.replicate (3*k) 1 ++ i)):=by
   rw[t,show 3*(k+1)=3*k+3 from by omega,rA]
   simp only[Z96,Z97,cR];rw[show R 3 1=({1}+{1}+{1}:MN) from by decide]
   abel
  obtain ⟨M1,a6,_,e,a4⟩:=M.reorderLP _ hB;rcases j:M1.Vb with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  ·
   rw[j] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨ha,hb,hc,u⟩:=e;obtain ⟨M2,r,s,a2⟩:=M1.merge3_head j;rw[ha,hb,hc,u] at s;rw[ha,hb,hc,a6] at r
   have o:(M2.Vb.map (oL M2.y):MN) =
     R (3*k) 1+ofList (3 :: i):=by
    rw[s];simp only[Z96,Z97,cR];abel
   obtain ⟨M3,v,a5,w⟩:=ih M2 (3 :: i) o;refine ⟨M3,?_,?_,by rw[w,a2,a4]⟩
   ·
    rw[show 3*(k+1)=3*k+3 from by omega,rA,
      rA k 1 3,show R 1 3={3} from rfl,
      show R 3 1=({1,1,1}:MN) from by decide]
    calc fC M3.y+(R (3*k) 1+{1,1,1})
     = (fC M3.y+R (3*k) 1)+{1,1,1}:=by abel
     _= (fC M2.y+R k 3)+{1,1,1}:=by rw[v]
     _= (fC M2.y+{1,1,1})+R k 3:=by abel
     _= (fC M.y+{1+1+1})+R k 3:=by rw[r]
     _= fC M.y+(R k 3+{3}):=by abel
   · rw[a5,rA k 1 3,show R 1 3={3} from rfl,Z96];abel
lemma MS.iter_add_twos_single_on_P {d p q:ℕ} {cm:MN}:∀(k x:ℕ) (M:MS d p q cm) (i:List ℕ),(M.Vb.map (oL M.y):MN)={x}+R (2*k) 1+ofList i->∃ M':MS d p q cm,fC M'.y+{x}+R (2*k) 1=fC M.y+{x+2*k}/\(M'.Vb.map (oL M'.y):MN)={x+2*k}+ofList i/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro k;induction k with
 | zero =>
  intro x M i v;exact ⟨M,by simp,by simpa using v,rfl⟩
 | succ k ih =>
  intro x M i v
  have hB:(M.Vb.map (oL M.y):MN) =
    ofList (x :: 1 :: 1 :: (List.replicate (2*k) 1 ++ i)):=by
   rw[v,show 2*(k+1)=2*k+2 from by omega,rA]
   simp only[Z96,Z97,cR];rw[show R 2 1=({1}+{1}:MN) from by decide]
   abel
  obtain ⟨M1,a8,_,e,a7⟩:=M.reorderLP _ hB;rcases j:M1.Vb with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  ·
   rw[j] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨ha,hb,hc,a2⟩:=e;obtain ⟨M2,o,u,a6⟩:=M1.merge3_head j;rw[ha,hb,hc,a2] at u;rw[ha,hb,hc,a8] at o
   have r:(M2.Vb.map (oL M2.y):MN) =
     {x+2}+R (2*k) 1+ofList i:=by
    rw[u];simp only[Z96,Z97,cR];rw[show x+1+1=x+2 from by omega];abel
   obtain ⟨M3,s,t,a5⟩:=ih (x+2) M2 i r;have w:x+2+2*k=x+2*(k+1):=by omega
   rw[w] at s t;refine ⟨M3,?_,t,by rw[a5,a6,a7]⟩
   rw[show 2*(k+1)=2*k+2 from by omega,rA,
     show R 2 1=({1}+{1}:MN) from by decide]
   have h3:(fC M3.y+{x}+(R (2*k) 1+({1}+{1})))+{x+2} =
     (fC M.y+{x+2*(k+1)})+{x+2}:=by
    have a4:({x,1,1}:MN)={x}+({1}+{1}):=by simp only[iC,<- singleton_add]
    rw[a4,show x+1+1=x+2 from by omega] at o
    calc (fC M3.y+{x}+(R (2*k) 1+({1}+{1})))+{x+2}
     = (fC M3.y+{x+2}+R (2*k) 1)+({x}+({1}+{1})):=by abel
     _= (fC M2.y+{x+2*(k+1)})+({x}+({1}+{1})):=by rw[s]
     _= (fC M2.y+({x}+({1}+{1})))+{x+2*(k+1)}:=by abel
     _= (fC M.y+{x+2})+{x+2*(k+1)}:=by rw[o]
     _= (fC M.y+{x+2*(k+1)})+{x+2}:=by abel
   exact aC h3
lemma MS.imt2P {d p q:ℕ} {w:MN}:∀(L:List (ℕ × ℕ)) (M:MS d p q w) (e:List ℕ),(M.Vb.map (oL M.y):MN)=ofList (L.map Prod.fst)+R (2*(L.map Prod.snd).sum) 1+ofList e->∃ M':MS d p q w,fC M'.y+ofList (L.map Prod.fst)+R (2*(L.map Prod.snd).sum) 1=fC M.y+ofList (L.map (λ pk=>pk.1+2*pk.2))/\(M'.Vb.map (oL M'.y):MN)=ofList (L.map (λ pk=>pk.1+2*pk.2))+ofList e/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro L;induction L with
 | nil =>
  intro M e o;exact ⟨M,by simp,by simpa using o,rfl⟩
 | cons pk rest ih =>
  intro M e o;rcases pk with ⟨x,k⟩
  simp only[List.map_cons,List.sum_cons] at o ⊢;have r:2*(k+(rest.map Prod.snd).sum)=2*k+2*(rest.map Prod.snd).sum:=by omega
  have j:(M.Vb.map (oL M.y):MN) =
    {x}+R (2*k) 1 +
     ofList (rest.map Prod.fst ++ List.replicate (2*(rest.map Prod.snd).sum) 1 ++ e):=by
   rw[o,r,rA];simp only[Z96,Z97,cR];abel
  obtain ⟨M1,t,j',v⟩:=M.iter_add_twos_single_on_P k x _ j
  have i:(M1.Vb.map (oL M1.y):MN) =
    ofList (rest.map Prod.fst)+R (2*(rest.map Prod.snd).sum) 1 +
     ofList ((x+2*k) :: e):=by
   rw[j'];simp only[Z96,Z97,cR];abel
  obtain ⟨M2,s,i',u⟩:=ih M1 ((x+2*k) :: e) i;refine ⟨M2,?_,?_,by rw[u,v]⟩
  ·
   rw[r,rA,Z96,Z96]
   have h3:(fC M2.y+({x}+ofList (List.map Prod.fst rest))+(R (2*k) 1+R (2*(List.map Prod.snd rest).sum) 1))+{x+2*k} =
     (fC M.y+({x+2*k}+ofList (List.map (λ pk=>pk.1+2*pk.2) rest)))+{x+2*k}:=by
    calc (fC M2.y+({x}+ofList (List.map Prod.fst rest))+(R (2*k) 1+R (2*(List.map Prod.snd rest).sum) 1))+{x+2*k}
     = (fC M2.y+ofList (List.map Prod.fst rest)+R (2*(List.map Prod.snd rest).sum) 1) +
        ({x}+R (2*k) 1)+{x+2*k}:=by abel
     _= (fC M1.y+ofList (List.map (λ pk=>pk.1+2*pk.2) rest)) +
        ({x}+R (2*k) 1)+{x+2*k}:=by rw[s]
     _= (fC M1.y+{x}+R (2*k) 1) +
        ofList (List.map (λ pk=>pk.1+2*pk.2) rest)+{x+2*k}:=by abel
     _= (fC M.y+{x+2*k})+ofList (List.map (λ pk=>pk.1+2*pk.2) rest)+{x+2*k}:=by rw[t]
     _= (fC M.y+({x+2*k}+ofList (List.map (λ pk=>pk.1+2*pk.2) rest)))+{x+2*k}:=by abel
   exact aC h3
  · rw[i',Z96,Z96];abel
lemma MS.im33e2 {d p q:ℕ} {cm:MN}:∀(k:ℕ) (M:MS d p q cm) (i:List ℕ),(M.Vb.map (oL M.y):MN)=R (2*k+1) 2+R (2*k) 1+ofList i->∃ M':MS d p q cm,fC M'.y+R (2*k) 2+R (2*k) 1=fC M.y+R (2*k) 3/\(M'.Vb.map (oL M'.y):MN)=R (2*k) 3+{2}+ofList i/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro k;induction k with
 | zero =>
  intro M i u;exact ⟨M,by simp,by simpa using u,rfl⟩
 | succ k ih =>
  intro M i u
  have hB:(M.Vb.map (oL M.y):MN) =
    ofList (1 :: 1 :: 2 :: 2 :: 2 ::
     (List.replicate (2*k) 2 ++ List.replicate (2*k) 1 ++ i)):=by
   rw[u,show 2*(k+1)+1=2*k+3 from by omega,
     show 2*(k+1)=2*k+2 from by omega,
     rA (2*k) 3 2,rA (2*k) 2 1]
   simp only[Z96,Z97,cR]
   rw[show R 3 2=({2}+{2}+{2}:MN) from by decide,
     show R 2 1=({1}+{1}:MN) from by decide]
   abel
  obtain ⟨M1,s,_,e,a5⟩:=M.reorderLP _ hB;rcases j:M1.Vb with _ | ⟨x1,_ | ⟨x2,_ | ⟨y1,_ | ⟨y2,_ | ⟨y3,rest⟩⟩⟩⟩⟩
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  ·
   rw[j] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨b2,a9,s',a8',a7',v⟩:=e
   obtain ⟨M2,o,⟨_,_,_,_,t⟩,a4,_,_⟩ :=
    M1.merge_33_2x3_head j b2 a9 s' a8' a7'
   rw[v] at t;rw[s] at o
   have r:(M2.Vb.map (oL M2.y):MN) =
     R (2*k+1) 2+R (2*k) 1+ofList (3 :: 3 :: i):=by
    rw[t,rA (2*k) 1 2,show R 1 2={2} from rfl];simp only[Z96,Z97,cR];abel
   obtain ⟨M3,w,a6,a2⟩:=ih M2 (3 :: 3 :: i) r;refine ⟨M3,?_,?_,by rw[a2,a4,a5]⟩
   ·
    rw[show 2*(k+1)=2*k+2 from by omega,
      rA (2*k) 2 2,rA (2*k) 2 1,
      rA (2*k) 2 3]
    have b5:({1,1,2,2}:MN)=R 2 2+R 2 1:=by decide
    have b4:({1+2,1+2}:MN)=R 2 3:=by decide
    rw[b5,b4] at o
    calc fC M3.y+(R (2*k) 2+R 2 2)+(R (2*k) 1+R 2 1)
     = (fC M3.y+R (2*k) 2+R (2*k) 1) +
        (R 2 2+R 2 1):=by abel
     _= (fC M2.y+R (2*k) 3) +
        (R 2 2+R 2 1):=by rw[w]
     _= (fC M2.y+(R 2 2+R 2 1)) +
        R (2*k) 3:=by abel
     _= (fC M.y+R 2 3)+R (2*k) 3:=by rw[o]
     _= fC M.y+(R (2*k) 3+R 2 3):=by abel
   ·
    rw[a6,show 2*(k+1)=2*k+2 from by omega,rA (2*k) 2 3,
      show R 2 3=({3}+{3}:MN) from by decide,Z96,Z96]
    abel
lemma MS.im33e1 {d p q:ℕ} {cm:MN}:∀(k:ℕ) (M:MS d p q cm) (i:List ℕ),(M.Vb.map (oL M.y):MN)=R (2*k) 2+R (2*k+1) 1+ofList i->∃ M':MS d p q cm,fC M'.y+R (2*k) 2+R (2*k) 1=fC M.y+R (2*k) 3/\(M'.Vb.map (oL M'.y):MN)=R (2*k) 3+{1}+ofList i/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro k;induction k with
 | zero =>
  intro M i u;exact ⟨M,by simp,by simpa using u,rfl⟩
 | succ k ih =>
  intro M i u
  have hB:(M.Vb.map (oL M.y):MN) =
    ofList (2 :: 2 :: 1 :: 1 :: 1 ::
     (List.replicate (2*k) 2 ++ List.replicate (2*k) 1 ++ i)):=by
   rw[u,show 2*(k+1)+1=2*k+3 from by omega,
     show 2*(k+1)=2*k+2 from by omega,
     rA (2*k) 2 2,rA (2*k) 3 1]
   simp only[Z96,Z97,cR]
   rw[show R 2 2=({2}+{2}:MN) from by decide,
     show R 3 1=({1}+{1}+{1}:MN) from by decide]
   abel
  obtain ⟨M1,s,_,e,a5⟩:=M.reorderLP _ hB;rcases j:M1.Vb with _ | ⟨x1,_ | ⟨x2,_ | ⟨y1,_ | ⟨y2,_ | ⟨y3,rest⟩⟩⟩⟩⟩
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  · simp[j] at e
  ·
   rw[j] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨b2,a9,s',a8',a7',v⟩:=e
   obtain ⟨M2,o,⟨_,_,_,_,t⟩,a4,_,_⟩ :=
    M1.merge_33_2x3_head j b2 a9 s' a8' a7'
   rw[v] at t;rw[s] at o
   have r:(M2.Vb.map (oL M2.y):MN) =
     R (2*k) 2+R (2*k+1) 1+ofList (3 :: 3 :: i):=by
    rw[t,rA (2*k) 1 1,show R 1 1={1} from rfl];simp only[Z96,Z97,cR];abel
   obtain ⟨M3,w,a6,a2⟩:=ih M2 (3 :: 3 :: i) r;refine ⟨M3,?_,?_,by rw[a2,a4,a5]⟩
   ·
    rw[show 2*(k+1)=2*k+2 from by omega,
      rA (2*k) 2 2,rA (2*k) 2 1,
      rA (2*k) 2 3]
    have b5:({2,2,1,1}:MN)=R 2 2+R 2 1:=by decide
    have b4:({2+1,2+1}:MN)=R 2 3:=by decide
    rw[b5,b4] at o
    calc fC M3.y+(R (2*k) 2+R 2 2)+(R (2*k) 1+R 2 1)
     = (fC M3.y+R (2*k) 2+R (2*k) 1) +
        (R 2 2+R 2 1):=by abel
     _= (fC M2.y+R (2*k) 3) +
        (R 2 2+R 2 1):=by rw[w]
     _= (fC M2.y+(R 2 2+R 2 1)) +
        R (2*k) 3:=by abel
     _= (fC M.y+R 2 3)+R (2*k) 3:=by rw[o]
     _= fC M.y+(R (2*k) 3+R 2 3):=by abel
   ·
    rw[a6,show 2*(k+1)=2*k+2 from by omega,rA (2*k) 2 3,
      show R 2 3=({3}+{3}:MN) from by decide,Z96,Z96]
    abel
lemma MS.im33a {d p q:ℕ} {cm:MN}:∀(k:ℕ) (_hk:1<=k) (M:MS d p q cm) (a0 a1:Fin d) (i:List (Fin d)) (w:List ℕ),M.Vb=a0 :: a1 :: i->(M.y*M.z) a0=a1->oL M.y a0=2->oL M.y a1=2->(i.map (oL M.y):MN)=R (2*(k-1)) 2+R (2*k) 1+ofList w->∃ M':MS d p q cm,fC M'.y+R (2*k) 2+R (2*k) 1=fC M.y+R (2*k) 3/\(M'.Vb.map (oL M'.y):MN)=R (2*k) 3+ofList w/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro k;induction k with
 | zero=>intro hk;omega
 | succ k ih =>
  intro _ M a0 a1 i w d5 c5 c7 c6 a2;by_cases d4:k=0
  ·
   subst d4;have hB:(i.map (oL M.y)).Perm (1 :: 1 :: w):=by apply coe_eq_coe.mp;rw[a2];simp only[Nat.sub_self,mul_zero,mRz,zA,Z96];rw[show R 2 1=({1}+{1}:MN) from by decide];abel
   obtain ⟨i',o,e⟩:=Z102 (oL M.y) i _ hB;rcases hR:i' with _ | ⟨o1,_ | ⟨o2,rest2⟩⟩
   · simp[hR] at e
   · simp[hR] at e
   ·
    rw[hR] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨e6,e5,c9⟩:=e
    let M1:=M.withPermLP (a0 :: a1 :: o1 :: o2 :: rest2) (by
     rw[d5];exact List.Perm.cons a0 (List.Perm.cons a1 (hR▸o)))
    obtain ⟨M2,s,c8,b9⟩:=M1.merge_33_adjacent_head rfl c5 c7 c6 e6 e5;refine ⟨M2,?_,?_,b9⟩
    ·
     have a7:({2,2,1,1}:MN)=R 2 2+R 2 1:=by decide
     have a6:({3,3}:MN)=R 2 3:=by decide
     change fC M2.y+{2,2,1,1}=fC M.y+{3,3} at s;rw[a7,a6] at s;simpa[aA] using s
    · change M2.Vb.map (oL M2.y)=3 :: 3 :: rest2.map (oL M.y) at c8;rw[c8,c9,Z96,Z96];rw[show R (2*(0+1)) 3=({3}+{3}:MN) from by decide];abel
  ·
   have e7:1<=k:=Nat.pos_of_ne_zero d4
   have hB:(i.map (oL M.y)).Perm
     (2 :: 2 :: 1 :: 1 :: 1 :: (List.replicate (2*(k-1)) 2 ++ List.replicate (2*k-1) 1 ++ w)):=by
    apply coe_eq_coe.mp
    rw[a2,show k+1-1=k from by omega,
      show 2*k=2*(k-1)+2 from by omega,
      show 2*(k+1)=(2*k-1)+3 from by omega,
      show 2*(k-1)+2=(2*(k-1))+2 from rfl,
      rA (2*(k-1)) 2 2,rA (2*k-1) 3 1]
    simp only[Z96,Z97,cR]
    rw[show R 2 2=({2}+{2}:MN) from by decide,
      show R 3 1=({1}+{1}+{1}:MN) from by decide,
      show 2*(k-1)+2-1=2*k-1 from by omega]
    abel
   obtain ⟨i',o,e⟩:=Z102 (oL M.y) i _ hB;rcases hR:i' with _ | ⟨x1,_ | ⟨x2,_ | ⟨y1,_ | ⟨y2,_ | ⟨y3,rest2⟩⟩⟩⟩⟩
   · simp[hR] at e
   · simp[hR] at e
   · simp[hR] at e
   · simp[hR] at e
   · simp[hR] at e
   ·
    rw[hR] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨e3,e2,e1',e0',d9',a8⟩:=e
    have c1:(x1 :: x2 :: y1 :: y2 :: y3 :: a0 :: a1 :: rest2).Perm M.Vb:=by
     rw[d5]
     have c2:(x1 :: x2 :: y1 :: y2 :: y3 :: a0 :: a1 :: rest2).Perm
       (a0 :: a1 :: x1 :: x2 :: y1 :: y2 :: y3 :: rest2):=by
      have h1:([x1,x2,y1,y2,y3] ++ [a0,a1] ++ rest2).Perm ([a0,a1] ++ [x1,x2,y1,y2,y3] ++ rest2) :=
       (List.perm_append_comm).append_right rest2
      simpa using h1
     exact c2.trans (List.Perm.cons a0 (List.Perm.cons a1 (hR▸o)))
    let M1:=M.withPermLP (x1 :: x2 :: y1 :: y2 :: y3 :: a0 :: a1 :: rest2) c1
    obtain ⟨M2,s,⟨r1,r2,yc,b7,a5⟩,b9,d0,t⟩ :=
     M1.merge_33_2x3_head rfl e3 e2 e1' e0' d9'
    have j:a1≠x1/\a1≠x2/\a1≠y1/\a1≠y2/\a1≠y3:=by
     have d1:=M1.Q0;change (x1 :: x2 :: y1 :: y2 :: y3 :: a0 :: a1 :: rest2).Pairwise _ at d1;have a7:=pW.mp d1;have a6:=pW.mp a7.2;have d3:=pW.mp a6.2;have d2:=pW.mp d3.2;have e4:=pW.mp d2.2;have b4:∀ u v,¬ M.y.SameCycle u v->v≠u:=λ u v h e8=>h (e8▸sR M.y u)
     exact ⟨b4 _ _ (a7.1 a1 (by simp)),b4 _ _ (a6.1 a1 (by simp)),
         b4 _ _ (d3.1 a1 (by simp)),b4 _ _ (d2.1 a1 (by simp)),b4 _ _ (e4.1 a1 (by simp))⟩
    have c0:(M2.y*M2.z) a0=a1 :=
     d0 a0 a1 c5 j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2
    have b6:oL M2.y a0=2:=by rw[t a0 (by simp)];exact c7
    have b5:oL M2.y a1=2:=by rw[t a1 (by simp)];exact c6
    let r:=r1 :: r2 :: yc :: rest2
    have b2:(a0 :: a1 :: r).Perm M2.Vb:=by
     rw[b7]
     have h1:([a0,a1] ++ [r1,r2,yc] ++ rest2).Perm ([r1,r2,yc] ++ [a0,a1] ++ rest2) :=
      (List.perm_append_comm).append_right _
     simpa[r] using h1
    let M2':=M2.withPermLP (a0 :: a1 :: r) b2
    have a9:(r.map (oL M2'.y):MN) =
      R (2*(k-1)) 2+R (2*k) 1+ofList (3 :: 3 :: w):=by
     change (r.map (oL M2.y):MN)=_
     have a4:(M2.Vb.map (oL M2.y):MN) =
       ({2}+{2})+(R (2*(k-1)) 2+R (2*k) 1+ofList (3 :: 3 :: w)):=by
      change List.map (oL M2.y) M2.Vb=(2+1) :: (2+1) :: 1 :: List.map (oL M.y) (a0 :: a1 :: rest2) at a5;rw[a5];simp only[List.map_cons,c7,c6,a8,Z96,Z97,cR];have c3:R (2*k) 1=R (2*k-1) 1+{1}:=by rw[show 2*k=(2*k-1)+1 from by omega,rA];rfl
      rw[c3];abel
     have b8:(M2.Vb.map (oL M2.y):MN) =
       ({2}+{2})+(r.map (oL M2.y):MN):=by
      have:=(b2.symm.map (oL M2.y));have d6:=coe_eq_coe.mpr this;rw[d6];simp only[List.map_cons,b6,b5,Z96];abel
     rw[b8] at a4;exact add_left_cancel a4
    obtain ⟨M3,c4,d8,d7⟩:=ih e7 M2' a0 a1 r (3 :: 3 :: w) rfl c0 b6 b5 a9;refine ⟨M3,?_,?_,by rw[d7];exact b9⟩
    ·
     rw[show 2*(k+1)=2*k+2 from by omega,
       rA (2*k) 2 2,rA (2*k) 2 1,
       rA (2*k) 2 3]
     have a7:({2,2,1,1}:MN)=R 2 2+R 2 1:=by decide
     have a6:({2+1,2+1}:MN)=R 2 3:=by decide
     change fC M2.y+{2,2,1,1}=fC M.y+{2+1,2+1} at s
     change fC M3.y+R (2*k) 2+R (2*k) 1 =
      fC M2.y+R (2*k) 3 at c4
     rw[a7,a6] at s
     calc fC M3.y+(R (2*k) 2+R 2 2)+(R (2*k) 1+R 2 1)
      = (fC M3.y+R (2*k) 2+R (2*k) 1) +
          (R 2 2+R 2 1):=by abel
      _= (fC M2.y+R (2*k) 3) +
          (R 2 2+R 2 1):=by rw[c4]
      _= (fC M2.y+(R 2 2+R 2 1)) +
          R (2*k) 3:=by abel
      _= (fC M.y+R 2 3)+R (2*k) 3:=by rw[s]
      _= fC M.y+(R (2*k) 3+R 2 3):=by abel
    ·
     rw[d8,show 2*(k+1)=2*k+2 from by omega,rA (2*k) 2 3,
       show R 2 3=({3}+{3}:MN) from by decide,Z96,Z96]
     abel
def GR.flip {l p q:ℕ} {W0 B0:Fin l->ℕ}
  {WP WQ BP BQ:List ℕ} {s r o e:ℕ}
  (G:GR l p q W0 B0 WP WQ BP BQ s r o e) :
  GR l q p W0 B0 WQ WP BQ BP r s e o where
 d:=G.d
 hd:=G.hd.trans (aCm p q)
 y:=G.y
 z:=G.z
 p0:=G.q0
 q0:=G.p0
 wP:=G.wQ
 wQ:=G.wP
 Qw:=G.Qx
 Qx:=G.Qw
 Qo:=G.Qo.trans (pair_comm p q)
 Qy:=by rw[G.Qy];abel
 Qz:=by rw[G.Qz];abel
 Va:=G.Va
 Qq:=λ h=>G.Qq h.symm
 Qf:=λ x=>(G.Qf x).symm
 Qr:=G.Qs
 Qs:=G.Qr
 Q3:=G.Q4
 Q4:=G.Q3
 V0:=λ k=>(G.V0 k).symm
 Qb:=λ k=>(oLsc (G.V0 k)).symm.trans (G.Qb k)
 Jz:=λ i j w t =>
  G.Jz i j w ((G.V0 i).trans (t.trans (G.V0 j).symm))
 Jj:=G.Jl
 Jk:=G.Jm
 Je:=G.Jf
 J6:=G.J7
 Jl:=G.Jj
 Jm:=G.Jk
 Jf:=G.Je
 J7:=G.J6
 Ja:=λ u hu v hv h=>G.Ja v hv u hu h.symm
lemma Z103 {l:ℕ} (f:Fin l->ℕ) (o:Fin l) (v:ℕ):(ofList (ofFn (Function.update f o v)):MN)+{f o}=ofList (ofFn f)+{v}:=by
 induction l with
 | zero=>exact Fin.elim0 o
 | succ m ih =>
  rw[List.ofFn_succ,List.ofFn_succ,Z96,Z96];refine Fin.cases ?_ ?_ o
  ·
   simp only[Function.update_self];have e:(λ i:Fin m=>Function.update f 0 v i.succ)=(λ i:Fin m=>f i.succ):=by funext i;exact Function.update_of_ne (Fin.succ_ne_zero i) v f
   rw[e];abel
  ·
   intro i;have s:Function.update f i.succ v 0=f 0:=Function.update_of_ne (Fin.succ_ne_zero i).symm v f
   have e:(λ j:Fin m=>Function.update f i.succ v j.succ) =
     Function.update (λ j:Fin m=>f j.succ) i v:=by
    funext j;by_cases q:j=i
    · subst q;simp
    · simp[Function.update_of_ne q,Function.update_of_ne ((Fin.succ_injective m).ne q)]
   rw[s,e];have r:=ih (λ j:Fin m=>f j.succ) i
   calc ({f 0}+ofList (ofFn (Function.update (λ j=>f j.succ) i v)))+{f i.succ}
    = {f 0}+(ofList (ofFn (Function.update (λ j=>f j.succ) i v))+{f i.succ}):=by abel
    _= {f 0}+(ofList (ofFn (λ j=>f j.succ))+{v}):=by rw[r]
    _= ({f 0}+ofList (ofFn (λ j=>f j.succ)))+{v}:=by abel
lemma GR.a2P {l p q:ℕ} {W0 B0:Fin l->ℕ} {WP WQ BP BQ:List ℕ} {b5 b7 d8 d7:ℕ} (G:GR l p q W0 B0 WP WQ BP BQ (b5+2) b7 d8 d7) (e:Fin l):Nonempty (GR l p q (Function.update W0 e (W0 e+2)) B0 WP WQ BP BQ b5 b7 d8 d7):=by
 classical
 have hB:(G.Qw.map (oL G.y)).Perm (1 :: 1 :: (WP ++ List.replicate b5 1)):=by apply coe_eq_coe.mp;rw[G.Jk,rA b5 2 1];simp only[Z96,Z97,cR];rw[show R 2 1=({1}+{1}:MN) from by decide];abel
 obtain ⟨e2',b2,s⟩:=Z102 (oL G.y) G.Qw _ hB;rcases hR:e2' with _ | ⟨o1,_ | ⟨o2,restP⟩⟩
 · simp[hR] at s
 · simp[hR] at s
 ·
  rw[hR] at s;simp only[List.map_cons,List.cons.injEq] at s;obtain ⟨e0,d9,b9⟩:=s
  have d4:(o1 :: o2 :: restP).Pairwise (λ u v=>¬ G.y.SameCycle u v) :=
   ((hR▸b2).pairwise_iff (λ {_ _} (h:¬ G.y.SameCycle _ _) a7=>h a7.symm)).mpr G.Je
  have c2:=pW.mp d4;have c8:=pW.mp c2.2;have a8:∀ u∈o1 :: o2 :: restP,u∈G.Qw:=λ u hu=>(hR▸b2).subset hu;have a4:o1∈G.Qw:=a8 o1 (by simp);have a2:o2∈G.Qw:=a8 o2 (by simp);have t:(G.y*G.z).SameCycle G.p0 (G.wP e):=G.Q3 e;have c6:(G.y*G.z).SameCycle G.p0 o1:=G.Jj o1 a4;have c5:(G.y*G.z).SameCycle G.p0 o2:=G.Jj o2 a2;have e4:¬ G.y.SameCycle (G.wP e) o1:=λ h=>G.J6 o1 a4 e h.symm;have e3:¬ G.y.SameCycle (G.wP e) o2:=λ h=>G.J6 o2 a2 e h.symm;have e6:¬ G.y.SameCycle o1 o2:=c2.1 o2 (by simp)
  obtain ⟨y',c0',b6,d3,d6,d1',o,r⟩ :=
   Z44 G.y G.z (t.symm.trans c6) (t.symm.trans c5) e4 e3 e6
  have a6:∀ x,(y'*G.z).SameCycle G.p0 x↔(G.y*G.z).SameCycle G.p0 x:=by
   intro x;have c9:(y'*G.z).SameCycle (G.wP e) G.p0:=(b6 G.p0).mpr t.symm;constructor
   · intro h;exact t.trans ((b6 x).mp (c9.trans h))
   · intro h;exact c9.symm.trans ((b6 x).mpr (t.symm.trans h))
  have c1:∀ k:ℕ,((y'*G.z)^k) G.q0=((G.y*G.z)^k) G.q0:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih =>
    rw[pow_succ',pow_succ',pM,pM,ih];apply d3;intro h;exact G.Qq (t.trans (h.trans (scNp rfl).symm))
  have a9:∀ x,(y'*G.z).SameCycle G.q0 x↔(G.y*G.z).SameCycle G.q0 x:=by
   intro x;constructor
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[c1 k] at hk;exact scNp hk
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[c1 k,hk])
  have b8:∀ x u,G.y.SameCycle x u->y'.SameCycle x u:=by
   intro x u c4;by_cases h1:G.y.SameCycle (G.wP e) x
   · exact ((o x).mpr (Or.inl h1)).symm.trans ((o u).mpr (Or.inl (h1.trans c4)))
   ·
    by_cases h2:G.y.SameCycle o1 x
    · exact ((o x).mpr (Or.inr (Or.inl h2))).symm.trans ((o u).mpr (Or.inr (Or.inl (h2.trans c4))))
    ·
     by_cases h3:G.y.SameCycle o2 x
     · exact ((o x).mpr (Or.inr (Or.inr h3))).symm.trans ((o u).mpr (Or.inr (Or.inr (h3.trans c4))))
     · exact (r x u h1 h2 h3).mpr c4
  have b4:∀ x,¬ G.y.SameCycle (G.wP e) x->¬ G.y.SameCycle o1 x->¬ G.y.SameCycle o2 x ->
    oL y' x=oL G.y x:=by
   intro x h1 h2 h3;unfold oL;congr 1;ext u;simp only[Z1];exact r x u h1 h2 h3
  have w:∀ u∈restP,¬ G.y.SameCycle (G.wP e) u/\¬ G.y.SameCycle o1 u/\¬ G.y.SameCycle o2 u :=
   λ u hu=>⟨λ h=>G.J6 u (a8 u (by simp[hu])) e h.symm,
         c2.1 u (by simp[hu]),c8.1 u hu⟩
  have a5:∀ v∈G.Qx,¬ G.y.SameCycle (G.wP e) v/\¬ G.y.SameCycle o1 v/\¬ G.y.SameCycle o2 v :=
   λ v hv=>⟨λ h=>G.J7 v hv e (h.symm.trans (G.V0 e)),G.Ja o1 a4 v hv,G.Ja o2 a2 v hv⟩
  have d2:fC y' =
    ofList (ofFn (Function.update W0 e (W0 e+2)))+ofList WP +
     R b5 1+ofList WQ+R b7 1:=by
   rw[G.Qb e,e0,d9,G.Qy,rA b5 2 1] at c0';have d5:({W0 e,1,1}:MN)={W0 e}+R 2 1:=by simp only[iC,<- singleton_add];rw[show R 2 1=({1}+{1}:MN) from by decide]
   rw[d5,show W0 e+1+1=W0 e+2 from by omega] at c0'
   have e5:=Z103 W0 e (W0 e+2)
   have c7:fC y'+({W0 e}+R 2 1) =
     (ofList (ofFn (Function.update W0 e (W0 e+2)))+ofList WP+R b5 1+ofList WQ+R b7 1) +
      ({W0 e}+R 2 1):=by
    calc fC y'+({W0 e}+R 2 1)
     = (ofList (ofFn W0)+{W0 e+2})+ofList WP+R b5 1+ofList WQ+R b7 1 +
        R 2 1:=by rw[c0'];abel
     _= (ofList (ofFn (Function.update W0 e (W0 e+2)))+{W0 e})+ofList WP+R b5 1+ofList WQ +
        R b7 1+R 2 1:=by rw[<- e5]
     _= _:=by abel
   exact aC c7
  have e7':Transitive (y'*G.z)⁻¹ y' G.z:=by
   apply Z36 (G.wP e) (G.wQ e)
   ·
    intro x;rcases G.Qf x with h1 | h2
    · left;exact ((a6 (G.wP e)).mpr t).symm.trans ((a6 x).mpr h1)
    · right;exact ((a9 (G.wQ e)).mpr (G.Q4 e)).symm.trans ((a9 x).mpr h2)
   · obtain ⟨m,hm⟩:=(b8 _ _ (G.V0 e)).exists_nat_pow_eq;exact ⟨y'^m,(Subgroup.closure _).pow_mem (Subgroup.subset_closure (by simp)) m,hm⟩
  exact ⟨{
   d:=G.d
   hd:=G.hd
   y:=y'
   z:=G.z
   p0:=G.p0
   q0:=G.q0
   wP:=G.wP
   wQ:=G.wQ
   Qw:=restP
   Qx:=G.Qx
   Qo:=d6.trans G.Qo
   Qy:=d2
   Qz:=G.Qz
   Va:=e7'
   Qq:=λ h=>G.Qq ((a6 G.q0).mp h)
   Qf:=λ x=>by rw[a6,a9];exact G.Qf x
   Qr:=by
    have c3:Z0 (y'*G.z) G.p0=Z0 (G.y*G.z) G.p0:=by ext x;simp only[Z1];exact a6 x
    unfold oL;rw[c3];exact G.Qr
   Qs:=by
    have c3:Z0 (y'*G.z) G.q0=Z0 (G.y*G.z) G.q0:=by ext x;simp only[Z1];exact a9 x
    unfold oL;rw[c3];exact G.Qs
   Q3:=λ k=>(a6 (G.wP k)).mpr (G.Q3 k)
   Q4:=λ k=>(a9 (G.wQ k)).mpr (G.Q4 k)
   V0:=λ k=>b8 _ _ (G.V0 k)
   Qb:=λ k=>by
    by_cases hk:k=e
    · subst hk;rw[Function.update_self,d1',G.Qb k,e0,d9]
    · rw[Function.update_of_ne hk,b4 (G.wP k) (G.Jz e k (Ne.symm hk)) (λ h=>G.J6 o1 a4 k h) (λ h=>G.J6 o2 a2 k h),G.Qb k]
   Jz:=λ i j e1 a7=>by
    by_cases hi:i=e
    ·
     subst hi;rcases (o (G.wP j)).mp a7 with h | h | h
     · exact G.Jz i j e1 h
     · exact G.J6 o1 a4 j h
     · exact G.J6 o2 a2 j h
    · exact G.Jz i j e1 ((r (G.wP i) (G.wP j) (G.Jz e i (Ne.symm hi)) (λ h=>G.J6 o1 a4 i h) (λ h=>G.J6 o2 a2 i h)).mp a7)
   Jj:=λ v hv=>(a6 v).mpr (G.Jj v (a8 v (by simp[hv])))
   Jk:=by
    have hm:restP.map (oL y')=restP.map (oL G.y) :=
     map_congr_left λ u hu=>by obtain ⟨h1,h2,h3⟩:=w u hu;exact b4 u h1 h2 h3
    rw[hm,b9,Z97,cR]
   Je:=c8.2.imp_of_mem λ {u v} hu hv d0 a7=>by obtain ⟨h1,h2,h3⟩:=w u hu;exact d0 ((r u v h1 h2 h3).mp a7)
   J6:=λ v hv k a7=>by obtain ⟨h1,h2,h3⟩:=w v hv;exact G.J6 v (a8 v (by simp[hv])) k ((r v (G.wP k) h1 h2 h3).mp a7)
   Jl:=λ v hv=>(a9 v).mpr (G.Jl v hv)
   Jm:=by
    have hm:G.Qx.map (oL y')=G.Qx.map (oL G.y) :=
     map_congr_left λ v hv=>by obtain ⟨h1,h2,h3⟩:=a5 v hv;exact b4 v h1 h2 h3
    rw[hm];exact G.Jm
   Jf:=G.Jf.imp_of_mem λ {u v} hu hv d0 a7=>by obtain ⟨h1,h2,h3⟩:=a5 u hu;exact d0 ((r u v h1 h2 h3).mp a7)
   J7:=λ v hv k a7=>by obtain ⟨h1,h2,h3⟩:=a5 v hv;exact G.J7 v hv k ((r v (G.wQ k) h1 h2 h3).mp a7)
   Ja:=λ u hu v hv a7=>by
    obtain ⟨h1,h2,h3⟩:=w u hu
    exact G.Ja u (a8 u (by simp[hu])) v hv ((r u v h1 h2 h3).mp a7) }⟩
lemma GR.a2sP {l p q:ℕ} {B0:Fin l->ℕ} {w v BP BQ:List ℕ} {t s r:ℕ}:∀(m:ℕ) (i:Fin l->ℕ) (j:ℕ) (e:Fin l),GR l p q i B0 w v BP BQ (j+2*m) t s r->Nonempty (GR l p q (Function.update i e (i e+2*m)) B0 w v BP BQ j t s r):=by
 intro m;induction m with
 | zero =>
  intro i j e G;have o:Function.update i e (i e+2*0)=i:=by funext k;by_cases u:k=e <;> simp[u]
  rw[o];exact ⟨by simpa using G⟩
 | succ m ih =>
  intro i j e G;have hr:j+2*(m+1)=(j+2*m)+2:=by omega
  obtain ⟨G1⟩:=(hr▸G:GR l p q i B0 w v BP BQ ((j+2*m)+2) t s r).a2P e;obtain ⟨G2⟩:=ih (Function.update i e (i e+2)) j e G1
  have o:Function.update (Function.update i e (i e+2)) e (Function.update i e (i e+2) e+2*m) =
    Function.update i e (i e+2*(m+1)):=by
   funext k;by_cases u:k=e
   · subst u;simp;omega
   · simp[u]
  rw[o] at G2;exact ⟨G2⟩
lemma GR.iter_t2_P {l p q:ℕ} {B0:Fin l->ℕ} {WP WQ BP BQ:List ℕ} {a2 w v:ℕ} (j e:Fin l->ℕ) (r:ℕ) (G:GR l p q j B0 WP WQ BP BQ (r+2*∑ k:Fin l,e k) a2 w v):Nonempty (GR l p q (λ k=>j k+2*e k) B0 WP WQ BP BQ r a2 w v):=by
 have u:∀(m:ℕ) (hm:m<=l),Nonempty (GR l p q (λ k=>if k.1< m then j k+2*e k else j k)
    B0 WP WQ BP BQ (r+2*∑ k:Fin l,if k.1< m then 0 else e k) a2 w v):=by
  intro m;induction m with
  | zero =>
   intro _
   have hf:(λ k:Fin l=>if k.1< 0 then j k+2*e k else j k)=j:=by funext k;simp
   have hs:(∑ k:Fin l,if k.1< 0 then 0 else e k)=∑ k:Fin l,e k:=by simp
   rw[hf,hs];exact ⟨G⟩
  | succ m ih =>
   intro hm;obtain ⟨Gm⟩:=ih (by omega);let i:Fin l:=⟨m,hm⟩
   have o:(∑ k:Fin l,if k.1< m then 0 else e k) =
     (∑ k:Fin l,if k.1< m+1 then 0 else e k)+e i:=by
    have h1:(∑ k:Fin l,if k.1< m then 0 else e k) =
      ∑ k:Fin l,((if k.1< m+1 then 0 else e k)+(if k=i then e i else 0)):=by
     apply fCg rfl;intro k _
     by_cases t:k=i
     · subst t;simp[i]
     ·
      have a5:k.1≠m:=λ h=>t (Fin.ext h);by_cases s:k.1< m
      · simp[t,s,show k.1< m+1 by omega]
      · simp[t,s,show ¬ k.1< m+1 by omega]
    rw[h1,sD,Finset.sum_ite_eq'];simp
   have hr:r+2*(∑ k:Fin l,if k.1< m then 0 else e k) =
     (r+2*(∑ k:Fin l,if k.1< m+1 then 0 else e k))+2*e i:=by
    rw[o];omega
   obtain ⟨G'⟩:=GR.a2sP (e i) _ _ i (hr▸Gm)
   have a6:Function.update (λ k:Fin l=>if k.1< m then j k+2*e k else j k) i
     ((if i.1< m then j i+2*e i else j i)+2*e i) =
     (λ k:Fin l=>if k.1< m+1 then j k+2*e k else j k):=by
    funext k;by_cases t:k=i
    · subst t;simp[i]
    ·
     have a5:k.1≠m:=λ h=>t (Fin.ext h);rw[Function.update_of_ne t];by_cases s:k.1< m
     · simp[s,show k.1< m+1 by omega]
     · simp[s,show ¬ k.1< m+1 by omega]
   rw[a6] at G';exact ⟨G'⟩
 obtain ⟨a4⟩:=u l le_rfl;have hf:(λ k:Fin l=>if k.1< l then j k+2*e k else j k)=(λ k=>j k+2*e k):=by funext k;simp[k.isLt]
 have hs:(∑ k:Fin l,if k.1< l then 0 else e k)=0:=by apply sum_eq_zero;intro k _;simp[k.isLt]
 rw[hf,hs] at a4;exact ⟨by simpa using a4⟩
lemma GR.iter_t2_Q {l p q:ℕ} {B0:Fin l->ℕ} {u t w v:List ℕ} {o j i:ℕ} (s r:Fin l->ℕ) (e:ℕ) (G:GR l p q s B0 u t w v o (e+2*∑ k:Fin l,r k) j i):Nonempty (GR l p q (λ k=>s k+2*r k) B0 u t w v o e j i):=by obtain ⟨G1⟩:=GR.iter_t2_P s r e G.flip;exact ⟨G1.flip⟩
lemma MS.eo1P {d p q:ℕ} {cm:MN} (M:MS d p q cm) (x:ℕ) (hx:5<=x) (j:List ℕ) (w:(M.Vb.map (oL M.y):MN)={x-3}+{2}+{1}+ofList j):∃ M':MS d p q cm,fC M'.y+{x-3,2,1}=fC M.y+{x}/\(M'.Vb.map (oL M'.y):MN)={x}+ofList j/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 have hB:(M.Vb.map (oL M.y):MN)=ofList ((x-3) :: 2 :: 1 :: j):=by rw[w];simp only[Z96];abel
 obtain ⟨M1,v,_,e,u⟩:=M.reorderLP _ hB;rcases i:M1.Vb with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
 · simp[i] at e
 · simp[i] at e
 · simp[i] at e
 ·
  rw[i] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨ha,hb,hc,s⟩:=e;obtain ⟨M2,o,r,t⟩:=M1.merge3_head i;rw[ha,hb,hc,v,show x-3+2+1=x from by omega] at o
  rw[ha,hb,hc,s,show x-3+2+1=x from by omega] at r
  exact ⟨M2,o,by rw[r,Z96],by rw[t,u]⟩
lemma MS.e43P {d p q:ℕ} {cm:MN} (M:MS d p q cm) (j:List ℕ) (a6:(M.Vb.map (oL M.y):MN)={1}+R 3 2+ofList j):∃ M':MS d p q cm,fC M'.y+{1,2,2,2}=fC M.y+{3,4}/\(M'.Vb.map (oL M'.y):MN)={3}+{4}+ofList j/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 have hB:(M.Vb.map (oL M.y):MN)=ofList (1 :: 2 :: 2 :: 2 :: j):=by
  rw[a6,show R 3 2=({2}+{2}+{2}:MN) from by decide]
  simp only[Z96];abel
 obtain ⟨M1,v,_,e,u⟩:=M.reorderLP _ hB;rcases i:M1.Vb with _ | ⟨o1,_ | ⟨u1,_ | ⟨u2,_ | ⟨u3,rest⟩⟩⟩⟩
 · simp[i] at e
 · simp[i] at e
 · simp[i] at e
 · simp[i] at e
 · rw[i] at e;simp only[List.map_cons,List.cons.injEq] at e;obtain ⟨a5,a4,a2,w,s⟩:=e;obtain ⟨M2,o,r,t⟩:=M1.merge_43_head i a5 a4 a2 w;rw[v] at o;rw[s] at r;exact ⟨M2,o,by rw[r,Z96,Z96];abel,by rw[t,u]⟩
lemma Z104 {i o t2 t3 r1:ℕ} (a5:i+o=2*t2+3*t3+r1) (r:2<=r1\/(r1=1/\(1<=t2\/t3=0))\/(r1=1/\t2=0/\(i%3=0\/i%3=1))\/(r1=0/\t3=0/\i%2=0)\/(r1=0/\1<=t2/\t3=1/\2<=i/\2<=o)):∃ a2 a3 a1 b2 b3 b1:ℕ,a2+b2=t2/\a3+b3=t3/\a1+b1=r1/\2*a2+3*a3+a1=i/\2*b2+3*b3+b1=o:=by
 rcases r with a7 | ⟨v,ht⟩ | ⟨v,s,t⟩ | ⟨w,q,t⟩ | ⟨w,s,q,a9,a8⟩
 ·
  let a3:=min t3 (i / 3);let j:=i-3*a3;let a2:=min t2 (j / 2);let a1:=j-2*a2;have a4:a1<=r1:=by dsimp[a1,a2,j,a3];omega
  exact ⟨a2,a3,a1,t2-a2,t3-a3,r1-a1,by dsimp[a2];omega,by dsimp[a3];omega,
     by omega,by dsimp[a1,a2,j,a3];omega,by dsimp[a1,a2,j,a3];omega⟩
 ·
  rcases ht with s | q
  ·
   let e:=min t3 (i / 3);by_cases u:i-3*e<=2*t2+1
   ·
    let a2:=min t2 ((i-3*e) / 2);let a1:=(i-3*e)-2*a2
    exact ⟨a2,e,a1,t2-a2,t3-e,1-a1,
       by dsimp[a2];omega,by dsimp[e];omega,by dsimp[a1,a2,e];omega,
       by dsimp[a1,a2,e];omega,by dsimp[a1,a2,e];omega⟩
   ·
    dsimp[e] at u;omega
  ·
   subst q;let a2:=min t2 (i / 2);let a1:=i-2*a2
   exact ⟨a2,0,a1,t2-a2,0,1-a1,by dsimp[a2];omega,rfl,by dsimp[a1,a2];omega,
      by dsimp[a1,a2];omega,by dsimp[a1,a2];omega⟩
 ·
  let a3:=i / 3;let a1:=i%3
  exact ⟨0,a3,a1,0,t3-a3,1-a1,by omega,by dsimp[a3];omega,by dsimp[a1];omega,
     by dsimp[a3,a1];omega,by dsimp[a3,a1];omega⟩
 ·
  exact ⟨i / 2,0,0,o / 2,0,0,by omega,by omega,by omega,by omega,by omega⟩
 ·
  by_cases a6:i%2=0
  · exact ⟨i / 2,0,0,(o-3) / 2,1,0,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨(i-3) / 2,1,0,o / 2,0,0,by omega,by omega,by omega,by omega,by omega⟩
lemma Z105 {L:List ℕ} {k:ℕ} (e:k<=L.length):ofFn (λ i:Fin k=>L[i.1]'(by omega))=L.take k:=by
 apply lEg
 · simp[length_take_of_le e]
 · intro i h1 h2;simp
lemma Z106 {L:List ℕ} {k:ℕ} (e:k<=L.length):(∑ i:Fin k,L[i.1]'(by omega))=(L.take k).sum:=by
 have j:(ofFn (λ i:Fin k=>L[i.1]'(by omega))).sum=(L.take k).sum :=
  cA List.sum (Z105 e)
 simpa[lSo] using j
lemma mFr {α:Type*} {l:ℕ} (f:Fin l->α):(finRange l).map f=ofFn f:=by
 apply lEg
 · simp
 · intro i h1 h2;simp
lemma Z107 {L:List ℕ} {q:ℕ} (hq:1<=q) (w:q<=L.length) (a8:∀ x∈L,2<=x) (b2:L.Pairwise (·>=·)) (a2:(L.take q).sum=2*q):(L.drop q).sum<=2*(L.drop q).length:=by
 have e:∀ x∈L.take q,x=2:=by
  have u:(L.take q).length=q:=length_take_of_le w;have a5:∀ x∈L.take q,2<=x:=λ x hx=>a8 x (mem_of_mem_take hx)
  have a6:∀(K:List ℕ),(∀ x∈K,2<=x)->K.sum=2*K.length->∀ x∈K,x=2:=by
   intro K;induction K with
   | nil=>intro _ _ x hx;cases hx
   | cons a t ih =>
    intro h2 hs x hx;have ha:2<=a:=h2 a (by simp);have r:∀ y∈t,2<=y:=λ y hy=>h2 y (lCo a hy)
    have a9:2*t.length<=t.sum:=by
     clear ih ha hs x hx h2;induction t with
     | nil=>simp
     | cons b s ihs =>
      have hb:=r b (by simp);have hs':=ihs (λ y hy=>r y (lCo b hy));simp;omega
    simp only[List.sum_cons,length_cons] at hs;rcases lC.mp hx with rfl | hx'
    · omega
    · exact ih r (by omega) x hx'
  exact a6 (L.take q) a5 (by rw[u];exact a2)
 have j:L.take q≠[]:=by intro h;have:=cA List.length h;rw[length_take_of_le w] at this;simp at this;omega
 obtain ⟨x0,v⟩:=List.exists_mem_of_ne_nil _ j;have o:x0=2:=e x0 v;have a7:=pairwise_append.mp (by rwa[tAd]:(L.take q ++ L.drop q).Pairwise (·>=·))
 have i:∀ y∈L.drop q,y<=2:=λ y hy=>o▸a7.2.2 x0 v y hy
 have a4:∀(K:List ℕ),(∀ y∈K,y<=2)->K.sum<=2*K.length:=by
  intro K;induction K with
  | nil=>intro _;simp
  | cons a t ih =>
   intro hK;have ha:=hK a (by simp);have ht:=ih (λ y hy=>hK y (lCo a hy));simp;omega
 exact a4 (L.drop q) i
lemma Z108 {p q r1' s1:ℕ} {c:MN} (hq:1<=q) (a6:q<=p) (hr1':1<=r1') (r s:List ℕ) (c7:∀ x∈r,2<=x) (c3:∀ y∈s,2<=y) (c1:r.Pairwise (·>=·)) (c0:s.Pairwise (·>=·)) (a8:q<=r.length) (a7:q<=s.length) (d1:r.sum+r1'=p+q) (d0:s.sum+s1=p+q) (d8:r.length+r1'+s.length+s1=p+q) (d2:ofList s+R s1 1=c):∃(d:ℕ) (M:MS d p q c),fC M.y=ofList r+R r1' 1/\(M.Vb.map (oL M.y):MN)=ofList r+R r1' 1:=by
 let W0:Fin q->ℕ:=λ i=>r[i.1]'(Nat.lt_of_lt_of_le i.2 a8);let B0:Fin q->ℕ:=λ i=>s[i.1]'(Nat.lt_of_lt_of_le i.2 a7);let j:=r.drop q ++ List.replicate r1' 1;let o:=s.drop q ++ List.replicate s1 1;have d6:∀ i,2<=W0 i:=λ i=>c7 _ (lGm _);have d7:∀ i,2<=B0 i:=λ i=>c3 _ (lGm _)
 have c6:∀ x∈j,1<=x:=by
  intro x hx;rcases mem_append.mp hx with h1 | h2
  · exact le_trans (by decide) (c7 x (mem_of_mem_drop h1))
  · simp at h2;rw[h2.2]
 have c9:∀ x∈o,1<=x:=by
  intro x hx;rcases mem_append.mp hx with h1 | h2
  · exact le_trans (by decide) (c3 x (mem_of_mem_drop h1))
  · simp at h2;rw[h2.2]
 have w:(∑ i:Fin q,W0 i)=(r.take q).sum:=Z106 a8;have a2:(∑ i:Fin q,B0 i)=(s.take q).sum:=Z106 a7;have a4:(∑ i:Fin q,W0 i)+j.sum+([]:List ℕ).sum=p+q:=by simp only[sum_nil,aZ,j,sum_append,List.sum_replicate,sM,mul_one,w];rw[<- aA,<- sum_append,tAd];exact d1
 have a5:(∑ i:Fin q,B0 i)+o.sum+([]:List ℕ).sum=p+q:=by simp only[sum_nil,aZ,o,sum_append,List.sum_replicate,sM,mul_one,a2];rw[<- aA,<- sum_append,tAd];exact d0
 have b8:(∑ i:Fin q,(W0 i-2))+2*q=∑ i:Fin q,W0 i:=by have h1:=fCg rfl (λ i (_:i∈Finset.univ)=>nS (d6 i));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have b7:(∑ i:Fin q,(B0 i-2))+2*q=∑ i:Fin q,B0 i:=by have h1:=fCg rfl (λ i (_:i∈Finset.univ)=>nS (d7 i));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have u:2*q<=∑ i:Fin q,W0 i:=by clear*- b8;omega
 have v:2*q<=∑ i:Fin q,B0 i:=by clear*- b7;omega
 have a9:j.length+o.length=p-q:=by simp only[j,o,List.length_append,length_drop,lLr];clear*- hq a6 a8 a7 d8;omega
 have b2:j.sum<=p-q:=by
  have t:∀ {a b c d:ℕ},2*d<=a->a+b=c+d->b<=c-d:=by clear*-;omega
  exact t u (by simpa using a4)
 have d9:p-q<=j.sum+∑ i:Fin q,(W0 i-2):=by
  have t:∀ {a b c d e:ℕ},d<=c->e+2*d=a->a+b=c+d->c-d<=b+e:=by clear*-;omega
  exact t a6 b8 (by simpa using a4)
 have b4:o.sum<=p-q:=by
  have t:∀ {a b c d:ℕ},2*d<=a->a+b=c+d->b<=c-d:=by clear*-;omega
  exact t v (by simpa using a5)
 have e0:p-q<=o.sum+∑ i:Fin q,(B0 i-2):=by
  have t:∀ {a b c d e:ℕ},d<=c->e+2*d=a->a+b=c+d->c-d<=b+e:=by clear*-;omega
  exact t a6 b7 (by simpa using a5)
 have c2:p-q=0\/j.sum< p-q\/o.sum< p-q:=by
  by_cases d5:p=q
  · left;clear*- d5;omega
  ·
   by_cases b5:j.sum< p-q
   · right;left;exact b5
   ·
    by_cases b6:o.sum< p-q
    · right;right;exact b6
    ·
     exfalso
     have d3:(r.take q).sum=2*q:=by
      have h1:(r.take q).sum+j.sum=p+q:=by rw[<- w];simpa using a4
      clear*- h1 u w b5 b2 a6;omega
     have d4:(s.take q).sum=2*q:=by
      have h1:(s.take q).sum+o.sum=p+q:=by rw[<- a2];simpa using a5
      clear*- h1 v a2 b6 b4 a6;omega
     have e7:=Z107 hq a8 c7 c1 d3;have e6:=Z107 hq a7 c3 c0 d4;have e2:j.sum=(r.drop q).sum+r1':=by simp[j]
     have e4:o.sum=(s.drop q).sum+s1:=by simp[o]
     have e3:j.length=(r.drop q).length+r1':=by simp[j]
     have e5:o.length=(s.drop q).length+s1:=by simp[o]
     clear*- b5 b6 b2 b4 e7 e6 e2 e4 e3 e5 a9 hr1' a6 d5;omega
 obtain ⟨G,_,_⟩:=Z72 (by omega:0< q) a6 le_rfl W0 B0 d6 d7
  j [] o [] c6 (by simp) c9 (by simp)
  a4 a5 a9 (by simp) b2 d9 b4 e0 c2 (Or.inl (by omega)) true
 have c5:=(Z68 j c6).2.1;have c8:=(Z68 o c9).2.1
 have e1:ofList (ofFn B0)+ofList (o.filter Z67)+R (o.count 1) 1+ofList (([]:List ℕ).filter Z67) +
   R (([]:List ℕ).count 1) 1=c:=by
  simp only[filter_nil,count_nil,mRz,coe_nil,aZ];rw[aA,<- c8,Z105 a7];simp only[o,Z97,cR];rw[<- aA,<- Z97,tAd];exact d2
 have c4:ofList (ofFn W0)+ofList (j.filter Z67)+R (j.count 1) 1+ofList (([]:List ℕ).filter Z67)+R (([]:List ℕ).count 1) 1 =
   ofList r+R r1' 1:=by
  simp only[filter_nil,count_nil,mRz,coe_nil,aZ];rw[aA,<- c5,Z105 a8];simp only[j,Z97,cR];rw[<- aA,<- Z97,tAd]
 let M:=MS.ofGluing (by omega:0< q) G e1 (finRange q) []
  (nodup_finRange q) nodup_nil (by simp)
 refine ⟨G.d,M,by rw[show M.y=G.y from rfl,G.Qy,c4],?_⟩
 change (((finRange q).map G.wP ++ G.Qw).map (oL G.y):MN)=_
 rw[map_append,map_map,Z97,G.Jk];have b9:(finRange q).map (oL G.y ∘ G.wP)=ofFn W0:=by rw[mFr];congr 1;funext k;exact G.Qb k
 rw[b9,<- aA];simpa[filter_nil,count_nil] using c4
private lemma Z109 {l p q r1' i o s w SW SB SD SE:ℕ} (hℓq:l< q) (v:q<=p) (a7:i<=s) (a6:o<=w) (hD:SD+2*l=SW) (hE:SE+2*l=SB) (a9:SW+r1'=p+q) (a4:SB+s+w=p+q) (t:l+r1'+l+i+o=p+q) (a5:s<=p-l) (a2:p-l<=s+SE):(p-l-i<=r1')/\((p-l-i)+i=p-l)/\((r1'-(p-l-i))+o=q-l)/\(p-l<=(p-l-i)+SD)/\(o≠0->p-l< (p-l-i)+SD)/\(w=0->p-l< s+SE):=by
 have u:w<=q-l:=by clear*- hℓq v hE a4 a2;omega
 have j:o<=q-l:=le_trans a6 u;have e:i<=p-l:=le_trans a7 a5;have r:SD=i+o:=by clear*- hD a9 t;omega
 refine ⟨by clear*- hℓq v t e j;omega,
  nS e,
  by clear*- hℓq v t e j;omega,
  by rw[r];clear*- e;omega,
  λ a8=>by rw[r];clear*- e a8;omega,
  λ h0=>by clear*- hℓq v hE a4 a2 h0;omega⟩
lemma Z110 {l p q:ℕ} {t w:Fin l->ℕ} {s r s' r' v u:List ℕ} {i e i' e' o j:ℕ} (P:∀ {W1 W2 r1 r2},GR l p q t w W1 W2 v u r1 r2 o j->Prop) (h1:s=s') (h2:r=r') (h3:i=i') (h4:e=e') (a2:∃ G:GR l p q t w s r v u i e o j,P G):∃ G:GR l p q t w s' r' v u i' e' o j,P G:=by subst h1 h2 h3 h4;exact a2
lemma Z111 {l p q r1':ℕ} (hℓ:0< l) (hℓq:l< q) (a6:q<=p)
  (w v:Fin l->ℕ) (c8:∀ k,2<=w k) (c9:∀ k,2<=v k)
  (e o:List ℕ) (b9:∀ x∈e,1<=x) (b8:∀ x∈o,1<=x)
  (a2:(∑ k,w k)+r1'=p+q)
  (a5:(∑ k,v k)+e.sum+o.sum=p+q)
  (d2:l+r1'+l+e.length+o.length=p+q)
  (a8:e.sum<=p-l) (b2:p-l<=e.sum+∑ k,(v k-2))
  (u:Bool) :
  let kP:=(p-l)-e.length;
  let kQ:=r1'-kP;
  ∃(G:GR l p q w v [] [] (e.filter Z67) (o.filter Z67)
    kP kQ (e.count 1) (o.count 1)),
   kP+kQ=r1'/\kP+e.length=p-l /\
   (u=true->∀(h2:2<=l),
    v ⟨0,by omega⟩ - 2<=(∑ k,(v k-2))-(p-l-e.sum) ->
    w ⟨1,by omega⟩=2 ->
    (G.y*G.z) (G.wP ⟨0,by omega⟩)=G.wP ⟨1,by omega⟩) /\
   (u=false->∀(h2:2<=l),
    v ⟨0,by omega⟩ - 2<=p-l-e.sum ->
    w ⟨0,by omega⟩=2 ->
    (G.y*G.z) (G.wQ ⟨1,by omega⟩)=G.wQ ⟨0,by omega⟩):=by
 have s:∀(L:List ℕ),(∀ x∈L,1<=x)->L.length<=L.sum:=by
  intro L hL;induction L with
  | nil=>simp
  | cons a t ih =>
   have ha:=hL a (by simp);have ht:=ih (λ x hx=>hL x (lCo a hx));simp;clear*- ha ht;omega
 have c7:(∑ k:Fin l,(w k-2))+2*l=∑ k:Fin l,w k:=by have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c8 k));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have c6:(∑ k:Fin l,(v k-2))+2*l=∑ k:Fin l,v k:=by have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (c9 k));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have a4:=Z109 hℓq a6 (s e b9) (s o b8)
  c7 c6 a2 a5 d2 a8 b2
 let kP:=(p-l)-e.length;let kQ:=r1'-kP;let i:=List.replicate kP 1;let j:=List.replicate kQ 1;have a9:kP+kQ=r1':=Nat.add_sub_of_le a4.1;have r:i.sum=kP:=by simp[i]
 have a7:j.sum=kQ:=by simp[j]
 have a2':(∑ k,w k)+i.sum+j.sum=p+q:=by rw[r,a7,aA,a9];exact a2
 have b7:i.length+e.length=p-l:=by simp only[i,lLr];exact a4.2.1
 have b6:j.length+o.length=q-l:=by simp only[j,lLr];exact a4.2.2.1
 have d1:i.sum<=p-l:=by rw[r];exact Nat.sub_le _ _
 have d3:p-l<=i.sum+∑ k,(w k-2):=by rw[r];exact a4.2.2.2.1
 have b5:p-l=0\/i.sum< p-l\/e.sum< p-l:=by
  right;by_cases h0:e.length=0
  · right;rw[eN h0];simp;clear*- hℓq a6;omega
  · left;rw[r];exact Nat.sub_lt (by clear*- hℓq a6;omega) (Nat.pos_of_ne_zero h0)
 have b4:q-l=0\/p-l< i.sum+∑ k,(w k-2)\/p-l< e.sum+∑ k,(v k-2):=by
  right;by_cases h0:o.length=0
  · right;exact a4.2.2.2.2.2 (by rw[eN h0];rfl)
  · left;rw[r];exact a4.2.2.2.2.1 h0
 have d0:=Z72 hℓ (by clear*- hℓq a6;omega) (by clear*- hℓq;omega) w v c8 c9
  i j e o
  (λ x hx=>by simp[i] at hx;rw[hx.2]) (λ x hx=>by simp[j] at hx;rw[hx.2])
  b9 b8 a2' a5 b7 b6 d1 d3 a8 b2 b5 b4 u
 have c4:i.filter Z67=[]:=by simp only[i,filter_eq_nil_iff,List.mem_replicate];intro x hx;rw[hx.2];decide
 have c2:j.filter Z67=[]:=by simp only[j,filter_eq_nil_iff,List.mem_replicate];intro x hx;rw[hx.2];decide
 have c5:i.count 1=kP:=by simp[i]
 have c3:j.count 1=kQ:=by simp[j]
 obtain ⟨G,c1,c0⟩:=Z110
  (λ G=>(u=true->∀(h2:2<=l),
    v ⟨0,by omega⟩ - 2<=(∑ k,(v k-2))-(p-l-e.sum) ->
    w ⟨1,by omega⟩=2->(G.y*G.z) (G.wP ⟨0,by omega⟩)=G.wP ⟨1,by omega⟩) /\
   (u=false->∀(h2:2<=l),
    v ⟨0,by omega⟩ - 2<=p-l-e.sum ->
    w ⟨0,by omega⟩=2->(G.y*G.z) (G.wQ ⟨1,by omega⟩)=G.wQ ⟨0,by omega⟩))
  c4 c2 c5 c3 d0
 exact ⟨G,a9,a4.2.1,c1,c0⟩
private lemma Z112 {l:ℕ} {t:Fin l->ℕ} {i e:List ℕ} {c:MN} (s:∀ u∈i,1<=u) (r:∀ u∈e,1<=u) (q:ofList (ofFn t)+ofList i+ofList e=c):ofList (ofFn t)+ofList (i.filter Z67)+R (i.count 1) 1+ofList (e.filter Z67)+R (e.count 1) 1=c:=by have o:=(Z68 i s).2.1;have j:=(Z68 e r).2.1;rw[<- q,o,j];abel
private lemma Z113 {l p q r1':ℕ} (hℓq:l< q) (a6:q<=p) {o:Fin l->ℕ} (a7:∀ k,2<=o k) {e i:List ℕ} (a5:∀ u∈e,1<=u) (a2:∀ u∈i,1<=u) (r:(∑ k,o k)+e.sum+i.sum=p+q) (s:l+r1'+l+e.length+i.length=p+q) (v:p-l<=e.sum+∑ k,(o k-2)):(p-l)-e.length+(r1'-((p-l)-e.length))=r1':=by
 have j:∀(L:List ℕ),(∀ u∈L,1<=u)->L.length<=L.sum:=λ L hL=>by
  induction L with | nil=>simp | cons a t ih =>
   have:=hL a (by simp);have:=ih (λ u hu=>hL u (lCo a hu));simp;omega
 have hE:(∑ k:Fin l,(o k-2))+2*l=∑ k:Fin l,o k:=by
  have h1:∑ k:Fin l,((o k-2)+2)=∑ k:Fin l,o k :=
   fCg rfl (λ k _=>by have:=a7 k;omega)
  rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have a4:=j e a5;have w:=j i a2;clear*- hℓq a6 a4 w hE r s v;omega
private lemma Z114 {e q t2 t3 r1_orig:ℕ} (o:e+q=2*t2+3*t3+(1+r1_orig)) (i:1<=r1_orig\/1<=t2\/t3=0\/e%3=0\/e%3=1):∃ a2 a3 a1 b2 b3 b1:ℕ,a2+b2=t2/\a3+b3=t3/\a1+b1=1+r1_orig/\2*a2+3*a3+a1=e/\2*b2+3*b3+b1=q:=by
 apply Z104 o;by_cases r:1<=r1_orig
 · left;omega
 ·
  rcases i with h | h | h | h | h
  · omega
  · right;left;exact ⟨by omega,Or.inl h⟩
  · right;left;exact ⟨by omega,Or.inr h⟩
  ·
   by_cases j:1<=t2
   · right;left;exact ⟨by omega,Or.inl j⟩
   · right;right;left;exact ⟨by omega,by omega,Or.inl h⟩
  ·
   by_cases j:1<=t2
   · right;left;exact ⟨by omega,Or.inl j⟩
   · right;right;left;exact ⟨by omega,by omega,Or.inr h⟩
lemma MS.exec_33_t3_no_adj_on_P {d p q:ℕ} {cm:MN} (M:MS d p q cm) (e a3 a1 i:ℕ) (o:List ℕ) (b2:2*e<=i) (t:(M.Vb.map (oL M.y):MN)=R i 2+R (2*e+3*a3+a1) 1+ofList o) (a5:e=0\/2*e+1<=i\/1<=3*a3+a1):∃ M':MS d p q cm,fC M'.y+R (2*e) 2+R (2*e+3*a3) 1=fC M.y+R (2*e+a3) 3/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 rcases a5 with rfl | a8 | a9
 ·
  have t':(M.Vb.map (oL M.y):MN) =
    R (3*a3) 1+ofList (List.replicate i 2 ++ List.replicate a1 1 ++ o):=by
   rw[t,mul_zero,zA,rA (3*a3) a1 1];simp only[Z97,cR];abel
  obtain ⟨M',a6',_,a7'⟩:=M.iter_merge_t3_on_P a3 _ t';exact ⟨M',by simpa using a6',a7'⟩
 ·
  have j:(M.Vb.map (oL M.y):MN) =
    R (2*e+1) 2+R (2*e) 1 +
     ofList (List.replicate (i-(2*e+1)) 2 ++ List.replicate (3*a3+a1) 1 ++ o):=by
   have r:R i 2=R (2*e+1) 2+R (i-(2*e+1)) 2:=by rw[<- rA];congr 1;omega
   have s:R (2*e+3*a3+a1) 1 =
     R (2*e) 1+R (3*a3+a1) 1:=by
    rw[<- rA];congr 1;omega
   rw[t,r,s];simp only[Z97,cR];abel
  obtain ⟨M1,v,j',a2⟩:=M.im33e2 e _ j
  have a4:(M1.Vb.map (oL M1.y):MN) =
    R (3*a3) 1+ofList (List.replicate (2*e) 3 ++ 2 ::
     List.replicate (i-(2*e+1)) 2 ++ List.replicate a1 1 ++ o):=by
   rw[j'];simp only[Z96,Z97,cR];rw[rA (3*a3) a1 1];abel
  obtain ⟨M2,u,_,w⟩:=M1.iter_merge_t3_on_P a3 _ a4;refine ⟨M2,?_,by rw[w,a2]⟩
  rw[rA (2*e) (3*a3) 1,rA (2*e) a3 3]
  calc fC M2.y+R (2*e) 2+(R (2*e) 1+R (3*a3) 1)
   = (fC M2.y+R (3*a3) 1)+R (2*e) 2+R (2*e) 1:=by abel
   _= (fC M1.y+R a3 3)+R (2*e) 2+R (2*e) 1:=by rw[u]
   _= (fC M1.y+R (2*e) 2+R (2*e) 1)+R a3 3:=by abel
   _= (fC M.y+R (2*e) 3)+R a3 3:=by rw[v]
   _= fC M.y+(R (2*e) 3+R a3 3):=by abel
 ·
  have j:(M.Vb.map (oL M.y):MN) =
    R (2*e) 2+R (2*e+1) 1 +
     ofList (List.replicate (i-2*e) 2 ++ List.replicate (3*a3+a1-1) 1 ++ o):=by
   have r:R i 2=R (2*e) 2+R (i-2*e) 2:=by rw[<- rA];congr 1;omega
   have s:R (2*e+3*a3+a1) 1 =
     R (2*e+1) 1+R (3*a3+a1-1) 1:=by
    rw[<- rA];congr 1;omega
   rw[t,r,s];simp only[Z97,cR];abel
  obtain ⟨M1,v,j',a2⟩:=M.im33e1 e _ j
  have a4:(M1.Vb.map (oL M1.y):MN) =
    R (3*a3) 1+ofList (List.replicate (2*e) 3 ++
     List.replicate (i-2*e) 2 ++ List.replicate a1 1 ++ o):=by
   rw[j']
   have h1:R (3*a3+a1-1) 1+{1}=R (3*a3) 1+R a1 1:=by
    rw[show ({1}:MN)=R 1 1 from rfl,<- rA,
      show 3*a3+a1-1+1=3*a3+a1 from by omega,rA]
   simp only[Z97,cR]
   calc R (2*e) 3+{1}+(R (i-2*e) 2+R (3*a3+a1-1) 1+ofList o)
    = (R (3*a3+a1-1) 1+{1}) +
       (R (2*e) 3+R (i-2*e) 2+ofList o):=by abel
    _= (R (3*a3) 1+R a1 1) +
       (R (2*e) 3+R (i-2*e) 2+ofList o):=by rw[h1]
    _= _:=by abel
  obtain ⟨M2,u,_,w⟩:=M1.iter_merge_t3_on_P a3 _ a4;refine ⟨M2,?_,by rw[w,a2]⟩
  rw[rA (2*e) (3*a3) 1,rA (2*e) a3 3]
  calc fC M2.y+R (2*e) 2+(R (2*e) 1+R (3*a3) 1)
   = (fC M2.y+R (3*a3) 1)+R (2*e) 2+R (2*e) 1:=by abel
   _= (fC M1.y+R a3 3)+R (2*e) 2+R (2*e) 1:=by rw[u]
   _= (fC M1.y+R (2*e) 2+R (2*e) 1)+R a3 3:=by abel
   _= (fC M.y+R (2*e) 3)+R a3 3:=by rw[v]
   _= fC M.y+(R (2*e) 3+R a3 3):=by abel
lemma MS.exec_33_t3_adj_on_P {d p q:ℕ} {cm:MN} (M:MS d p q cm) (e a3 a1:ℕ) (a5:1<=e) (a0 a1':Fin d) (i:List (Fin d)) (j:List ℕ) (a7:M.Vb=a0 :: a1' :: i) (u:(M.y*M.z) a0=a1') (a6:oL M.y a0=2) (ha1':oL M.y a1'=2) (r:(i.map (oL M.y):MN)=R (2*(e-1)) 2+R (2*e+3*a3+a1) 1+ofList j):∃ M':MS d p q cm,fC M'.y+R (2*e) 2+R (2*e+3*a3) 1=fC M.y+R (2*e+a3) 3/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 have o:(i.map (oL M.y):MN) =
   R (2*(e-1)) 2+R (2*e) 1 +
    ofList (List.replicate (3*a3+a1) 1 ++ j):=by
  rw[r,show 2*e+3*a3+a1=2*e+(3*a3+a1) from by omega,
    rA (2*e) _ 1]
  simp only[Z97,cR];abel
 obtain ⟨M1,t,a4',w⟩:=M.im33a e a5 a0 a1' i _ a7 u a6 ha1' o
 have a2:(M1.Vb.map (oL M1.y):MN) =
   R (3*a3) 1+ofList (List.replicate (2*e) 3 ++ List.replicate a1 1 ++ j):=by
  rw[a4'];simp only[Z97,cR];rw[rA (3*a3) a1 1];abel
 obtain ⟨M2,s,_,v⟩:=M1.iter_merge_t3_on_P a3 _ a2;refine ⟨M2,?_,by rw[v,w]⟩
 rw[rA (2*e) (3*a3) 1,rA (2*e) a3 3]
 calc fC M2.y+R (2*e) 2+(R (2*e) 1+R (3*a3) 1)
  = (fC M2.y+R (3*a3) 1)+R (2*e) 2+R (2*e) 1:=by abel
  _= (fC M1.y+R a3 3)+R (2*e) 2+R (2*e) 1:=by rw[s]
  _= (fC M1.y+R (2*e) 2+R (2*e) 1)+R a3 3:=by abel
  _= (fC M.y+R (2*e) 3)+R a3 3:=by rw[t]
  _= fC M.y+(R (2*e) 3+R a3 3):=by abel
def fSl (ℓ start len:ℕ) (h:start+len<=ℓ):List (Fin ℓ) :=
 (finRange len).map (λ i=>⟨start+i.1,by omega⟩)
lemma fSlN (l e o:ℕ) (h:e+o<=l):(fSl l e o h).Nodup:=by unfold fSl;exact (nodup_finRange o).map (λ i j q=>Fin.ext (by have:=cA Fin.val q;dsimp at this;omega))
lemma fSlM {l e j:ℕ} {h:e+j<=l} {x:Fin l} (o:x∈fSl l e j h):e<=x.1/\x.1< e+j:=by unfold fSl at o;rcases lM.mp o with ⟨i,_,rfl⟩;simp
lemma fSlC {l e j:ℕ} {h:e+j<=l} {f:Fin l->ℕ} {v:ℕ} (q:∀ i:Fin l,e<=i.1->i.1< e+j->f i=v):((fSl l e j h).map f:MN)=R j v:=by
 have o:(fSl l e j h).map f=List.replicate j v:=by
  apply lEg
  · simp[fSl]
  · intro i o h2;simp only[lLr] at h2;simp only[List.getElem_map,getElem_replicate,fSl,List.getElem_finRange];exact q ⟨e+i,by omega⟩ (by dsimp;omega) (by dsimp;omega)
 rw[o,cR]
lemma Z115 {l p q pP pQ a3 b3 a1 b1 e2P e2Q m2P m2Q:ℕ} {b c:MN} (hℓ:0< l) (hℓq:l< q) (h8:q<=p) (W0 B0:Fin l->ℕ) (j1:∀ k,2<=W0 k) (j4:∀ k,2<=B0 k) (e:m2P+m2Q<=l) (r:∀ k:Fin l,k.1< m2P+m2Q->W0 k=2) (g4:2*pP<=m2P+e2P) (g3:2*pQ<=m2Q+e2Q) (o a7:List ℕ) (e7:∀ x∈o,1<=x) (e6:∀ x∈a7,1<=x) (e8:(∑ k,W0 k)+(2*e2P+(2*pP+3*a3+a1))+(2*e2Q+(2*pQ+3*b3+b1))=p+q) (e9:(∑ k,B0 k)+o.sum+a7.sum=p+q) (e3:(e2P+(2*pP+3*a3+a1))+o.length=p-l) (e2:(e2Q+(2*pQ+3*b3+b1))+a7.length=q-l) (g6:2*e2P+(2*pP+3*a3+a1)<=p-l) (g8:p-l<=2*e2P+(2*pP+3*a3+a1)+∑ k,(W0 k-2)) (g7:o.sum<=p-l) (g9:p-l<=o.sum+∑ k,(B0 k-2)) (e1:p-l=0\/2*e2P+(2*pP+3*a3+a1)< p-l\/o.sum< p-l) (e0:q-l=0\/p-l< 2*e2P+(2*pP+3*a3+a1)+∑ k,(W0 k-2)\/p-l< o.sum+∑ k,(B0 k-2)) (f3:ofList (ofFn B0)+ofList o+ofList a7=c) (f4:b+R (2*(pP+pQ)) 2=ofList (ofFn W0)+R (e2P+e2Q) 2+R (2*(pP+pQ)+a3+b3) 3+R (a1+b1) 1) (f0:((pP=0\/2*pP+1<=m2P+e2P\/1<=3*a3+a1)/\(pQ=0\/2*pQ+1<=m2Q+e2Q\/1<=3*b3+b1))\/(1<=pP/\m2P=2*pP/\e2P=0/\B0 ⟨0,hℓ⟩ - 2<=(∑ k,(B0 k-2))-(p-l-o.sum)/\(pQ=0\/2*pQ+1<=m2Q+e2Q\/1<=3*b3+b1))\/(1<=pQ/\m2Q=2*pQ/\e2Q=0/\B0 ⟨0,hℓ⟩ - 2<=p-l-o.sum/\(pP=0\/2*pP+1<=m2P+e2P\/1<=3*a3+a1))):Rlz (p+q) {p,q} b c:=by
 let kP:=2*pP+3*a3+a1;let kQ:=2*pQ+3*b3+b1;let a2:=List.replicate e2P 2 ++ List.replicate kP 1;let w:=List.replicate e2Q 2 ++ List.replicate kQ 1
 have h7:∀ x∈a2,1<=x:=by
  intro x hx;rcases mem_append.mp hx with h1 | v
  · simp at h1;rw[h1.2];decide
  · simp at v;rw[v.2]
 have h5:∀ x∈w,1<=x:=by
  intro x hx;rcases mem_append.mp hx with h1 | v
  · simp at h1;rw[h1.2];decide
  · simp at v;rw[v.2]
 have b7:a2.sum=2*e2P+kP:=by simp[a2,mC]
 have h3:w.sum=2*e2Q+kQ:=by simp[w,mC]
 have h6:a2.length=e2P+kP:=by simp[a2]
 have h4:w.length=e2Q+kQ:=by simp[w]
 have f9:a2.filter Z67=List.replicate e2P 2:=by
  simp only[a2,List.filter_append];have h1:(List.replicate e2P 2).filter Z67=List.replicate e2P 2:=by rw[List.filter_eq_self];intro x hx;simp at hx;rw[hx.2];decide
  have v:(List.replicate kP 1).filter Z67=[]:=by rw[filter_eq_nil_iff];intro x hx;simp at hx;rw[hx.2];decide
  rw[h1,v,append_nil]
 have f7:w.filter Z67=List.replicate e2Q 2:=by
  simp only[w,List.filter_append];have h1:(List.replicate e2Q 2).filter Z67=List.replicate e2Q 2:=by rw[List.filter_eq_self];intro x hx;simp at hx;rw[hx.2];decide
  have v:(List.replicate kQ 1).filter Z67=[]:=by rw[filter_eq_nil_iff];intro x hx;simp at hx;rw[hx.2];decide
  rw[h1,v,append_nil]
 have g0:a2.count 1=kP:=by simp only[a2,List.count_append,List.count_replicate];have:(2 == 1)=false:=rfl;simp[this]
 have f8:w.count 1=kQ:=by simp only[w,List.count_append,List.count_replicate];have:(2 == 1)=false:=rfl;simp[this]
 have b5:=Z112 e7 e6 f3
 have b2:∀ {d:ℕ} (M0 M2:MS d p q c),fC M0.y=ofList (ofFn W0)+R e2P 2+R kP 1+R e2Q 2+R kQ 1->fC M2.y+R (2*pP) 2+R (2*pP+3*a3) 1+R (2*pQ) 2+R (2*pQ+3*b3) 1 =
     fC M0.y+R (2*pP+a3) 3+R (2*pQ+b3) 3 ->
   Rlz (p+q) {p,q} b c:=by
  intro d M0 M2 h0 d5
  have d9:fC M2.y=b:=by
   have d6:fC M2.y+(R (2*(pP+pQ)) 2+(R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1)) =
      b+(R (2*(pP+pQ)) 2 +
      (R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1)):=by
     have g2:R (2*(pP+pQ)) 2=R (2*pP) 2+R (2*pQ) 2:=by rw[show 2*(pP+pQ)=2*pP+2*pQ from by clear*-;omega,rA]
     have j5:R (2*(pP+pQ)+a3+b3) 3 =
       R (2*pP+a3) 3+R (2*pQ+b3) 3:=by
      rw[show 2*(pP+pQ)+a3+b3=(2*pP+a3)+(2*pQ+b3) from by clear*-;omega,rA]
     have d4:R kP 1=R (2*pP+3*a3) 1+R a1 1 :=
      rA (2*pP+3*a3) a1 1
     have d3:R kQ 1=R (2*pQ+3*b3) 1+R b1 1 :=
      rA (2*pQ+3*b3) b1 1
     rw[g2]
     calc fC M2.y+(R (2*pP) 2+R (2*pQ) 2+(R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1))
      = fC M2.y+R (2*pP) 2+R (2*pP+3*a3) 1 +
          R (2*pQ) 2+R (2*pQ+3*b3) 1:=by abel
      _= fC M0.y+R (2*pP+a3) 3+R (2*pQ+b3) 3:=d5
      _= (ofList (ofFn W0)+(R e2P 2+R e2Q 2)+(R (2*pP+a3) 3+R (2*pQ+b3) 3)+(R a1 1+R b1 1)) +
          (R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1):=by rw[h0,d4,d3];abel
      _= (ofList (ofFn W0)+R (e2P+e2Q) 2+R (2*(pP+pQ)+a3+b3) 3+R (a1+b1) 1) +
          (R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1):=by rw[<- rA e2P e2Q 2,<- j5,<- rA a1 b1 1]
      _= (b+R (2*(pP+pQ)) 2) +
          (R (2*pP+3*a3) 1+R (2*pQ+3*b3) 1):=by rw[<- f4]
      _= _:=by rw[g2];abel
   exact aC d6
  have d1:=M2.toR;rw[d9] at d1;exact d1
 have b6:∀ {d:ℕ} (M0 M1 M2:MS d p q c),fC M1.y+R (2*pP) 2+R (2*pP+3*a3) 1 =
     fC M0.y+R (2*pP+a3) 3 ->
   fC M2.y+R (2*pQ) 2+R (2*pQ+3*b3) 1 =
     fC M1.y+R (2*pQ+b3) 3 ->
   fC M2.y+R (2*pP) 2+R (2*pP+3*a3) 1+R (2*pQ) 2+R (2*pQ+3*b3) 1 =
     fC M0.y+R (2*pP+a3) 3+R (2*pQ+b3) 3:=by
  intro d M0 M1 M2 h1 v
  calc _=(fC M2.y+R (2*pQ) 2+R (2*pQ+3*b3) 1) +
        R (2*pP) 2+R (2*pP+3*a3) 1:=by abel
   _= (fC M1.y+R (2*pP) 2+R (2*pP+3*a3) 1) +
       R (2*pQ+b3) 3:=by rw[v];abel
   _= _:=by rw[h1]
 have c1:∀(wantP:Bool),∃(G:GR l p q W0 B0 (List.replicate e2P 2) (List.replicate e2Q 2) (o.filter Z67) (a7.filter Z67) kP kQ (o.count 1) (a7.count 1)),(wantP=true->∀(v:2<=l),B0 ⟨0,hℓ⟩ - 2<=(∑ k,(B0 k-2))-(p-l-o.sum) ->
      W0 ⟨1,by clear*- v;omega⟩=2->(G.y*G.z) (G.wP ⟨0,hℓ⟩)=G.wP ⟨1,by clear*- v;omega⟩) /\
     (wantP=false->∀(v:2<=l),B0 ⟨0,hℓ⟩ - 2<=p-l-o.sum ->
      W0 ⟨0,hℓ⟩=2->(G.y*G.z) (G.wQ ⟨1,by clear*- v;omega⟩)=G.wQ ⟨0,hℓ⟩):=by
  intro wantP
  exact Z110
   (λ G=>(wantP=true->∀(v:2<=l),B0 ⟨0,hℓ⟩ - 2<=(∑ k,(B0 k-2))-(p-l-o.sum) ->
      W0 ⟨1,by clear*- v;omega⟩=2->(G.y*G.z) (G.wP ⟨0,hℓ⟩)=G.wP ⟨1,by clear*- v;omega⟩) /\
     (wantP=false->∀(v:2<=l),B0 ⟨0,hℓ⟩ - 2<=p-l-o.sum ->
      W0 ⟨0,hℓ⟩=2->(G.y*G.z) (G.wQ ⟨1,by clear*- v;omega⟩)=G.wQ ⟨0,hℓ⟩))
   f9 f7 g0 f8
   (Z72 hℓ (by clear*- hℓq h8;omega) (by clear*- hℓq;omega) W0 B0 j1 j4
     a2 w o a7 h7 h5 e7 e6
     (by rw[b7,h3];exact e8) e9 (by rw[h6];exact e3) (by rw[h4];exact e2)
     (by rw[b7];exact g6) (by rw[b7];exact g8) g7 g9
     (by rw[b7];exact e1) (by rw[b7];exact e0) wantP)
 rcases f0 with ⟨c7,c6⟩ | ⟨a6,s,f2,j2,c6⟩ | ⟨a5,t,f1,j3,c7⟩
 ·
  obtain ⟨G,_,_⟩:=c1 true;let u:=fSl l 0 m2P (by clear*- e;omega);let a4:=fSl l m2P m2Q (by clear*- e;omega);have a9:∀ i∈u,∀ j∈a4,i≠j:=λ i hi j hj a8=>by have h1:=fSlM hi;have v:=fSlM hj;rw[a8] at h1;clear*- h1 v;omega
  let M0:=MS.ofGluing hℓ G b5 u a4 (fSlN _ _ _ _) (fSlN _ _ _ _) a9
  have d0:(M0.Vb.map (oL M0.y):MN) =
     R (m2P+e2P) 2+R (2*pP+3*a3+a1) 1+ofList []:=by
   change ((u.map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jk,cR,coe_nil,aZ]
   have hm:((u.map (oL G.y ∘ G.wP)):MN)=R m2P 2 :=
     fSlC (λ k _ hk=>by simp[G.Qb k];exact r k (by clear*- hk;omega))
   rw[hm,rA m2P e2P 2];abel
  have c9:(M0.Vc.map (oL M0.y):MN) =
     R (m2Q+e2Q) 2+R (2*pQ+3*b3+b1) 1+ofList []:=by
   change ((a4.map G.wQ ++ G.Qx).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jm,cR,coe_nil,aZ]
   have hm:((a4.map (oL G.y ∘ G.wQ)):MN)=R m2Q 2 :=
     fSlC (λ k _ v=>by
      simp only[Function.comp_apply,<- oLsc (G.V0 k),G.Qb k]
      exact r k (by clear*- v;omega))
   rw[hm,rA m2Q e2Q 2];abel
  obtain ⟨M1,c5,c8⟩:=M0.exec_33_t3_no_adj_on_P pP a3 a1 (m2P+e2P) [] g4 d0 c7;obtain ⟨c3,b4,_⟩:=M1.flip.exec_33_t3_no_adj_on_P pQ b3 b1 (m2Q+e2Q) [] g3 (by change (M1.Vc.map (oL M1.y):MN)=_;rw[c8];exact c9) c6
  exact b2 M0 c3.flip (by change fC G.y=_;rw[G.Qy,cR,cR]) (b6 M0 M1 c3.flip c5 b4)
 ·
  obtain ⟨G,f6,_⟩:=c1 true;have h2ℓ:2<=l:=by clear*- a6 s e;omega
  have d8:(G.y*G.z) (G.wP ⟨0,by clear*- hℓ;omega⟩)=G.wP ⟨1,by clear*- h2ℓ;omega⟩ :=
   f6 rfl h2ℓ j2 (r ⟨1,by clear*- h2ℓ;omega⟩ (by dsimp;clear*- a6 s;omega))
  let u:=fSl l 0 (2*pP) (by clear*- s e;omega);let a4:=fSl l (2*pP) m2Q (by clear*- s e;omega);have a9:∀ i∈u,∀ j∈a4,i≠j:=λ i hi j hj a8=>by have h1:=fSlM hi;have v:=fSlM hj;rw[a8] at h1;clear*- h1 v;omega
  let M0:=MS.ofGluing hℓ G b5 u a4 (fSlN _ _ _ _) (fSlN _ _ _ _) a9
  have c0:u=⟨0,by clear*- hℓ;omega⟩ :: ⟨1,by clear*- h2ℓ;omega⟩ :: fSl l 2 (2*(pP-1)) (by clear*- a6 s e;omega):=by
   apply lEg
   · simp[u,fSl];clear*- a6;omega
   ·
     intro i h1 v
     rcases i with _ | _ | i'
     · simp[u,fSl]
     · simp[u,fSl]
     · simp[u,fSl];clear*-;omega
  have e5:M0.Vb=G.wP ⟨0,by clear*- hℓ;omega⟩ :: G.wP ⟨1,by clear*- h2ℓ;omega⟩ ::
     ((fSl l 2 (2*(pP-1)) (by clear*- a6 s e;omega)).map G.wP ++ G.Qw):=by
   change u.map G.wP ++ G.Qw=_;rw[c0];rfl
  have c4:(((fSl l 2 (2*(pP-1)) (by clear*- a6 s e;omega)).map G.wP ++ G.Qw).map (oL M0.y):MN) =
     R (2*(pP-1)) 2+R (2*pP+3*a3+a1) 1+ofList []:=by
   change (((fSl l 2 (2*(pP-1)) (by clear*- a6 s e;omega)).map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jk];have b9:ofList (List.replicate e2P 2)=0:=by rw[f2];rfl
   rw[b9,zA,coe_nil,aZ]
   have hm:((fSl l 2 (2*(pP-1)) (by clear*- a6 s e;omega)).map (oL G.y ∘ G.wP):MN) =
      R (2*(pP-1)) 2 :=
     fSlC (λ k _ hk=>by simp[G.Qb k];exact r k (by clear*- hk a6 s;omega))
   rw[hm]
  have c9:(M0.Vc.map (oL M0.y):MN) =
     R (m2Q+e2Q) 2+R (2*pQ+3*b3+b1) 1+ofList []:=by
   change ((a4.map G.wQ ++ G.Qx).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jm,cR,coe_nil,aZ]
   have hm:((a4.map (oL G.y ∘ G.wQ)):MN)=R m2Q 2 :=
     fSlC (λ k _ v=>by
      simp only[Function.comp_apply,<- oLsc (G.V0 k),G.Qb k]
      exact r k (by clear*- v s;omega))
   rw[hm,rA m2Q e2Q 2];abel
  obtain ⟨M1,c5,c8⟩:=M0.exec_33_t3_adj_on_P pP a3 a1 a6 (G.wP ⟨0,by clear*- hℓ;omega⟩) (G.wP ⟨1,by clear*- h2ℓ;omega⟩) _ []
   e5 d8 (by change oL G.y _=2;rw[G.Qb];exact r _ (by dsimp;clear*- a6 s;omega))
   (by change oL G.y _=2;rw[G.Qb];exact r _ (by dsimp;clear*- a6 s;omega)) c4
  obtain ⟨c3,b4,_⟩:=M1.flip.exec_33_t3_no_adj_on_P pQ b3 b1 (m2Q+e2Q) [] g3 (by change (M1.Vc.map (oL M1.y):MN)=_;rw[c8];exact c9) c6
  exact b2 M0 c3.flip (by change fC G.y=_;rw[G.Qy,cR,cR]) (b6 M0 M1 c3.flip c5 b4)
 ·
  obtain ⟨G,_,f5⟩:=c1 false;have h2ℓ:2<=l:=by clear*- a5 t e;omega
  have d7:(G.y*G.z) (G.wQ ⟨1,by clear*- h2ℓ;omega⟩)=G.wQ ⟨0,by clear*- hℓ;omega⟩ :=
   f5 rfl h2ℓ j3 (r ⟨0,by clear*- hℓ;omega⟩ (by dsimp;clear*- a5 t;omega))
  let a4:List (Fin l):=⟨1,by clear*- h2ℓ;omega⟩ :: ⟨0,by clear*- hℓ;omega⟩ :: fSl l 2 (2*(pQ-1)) (by clear*- a5 t e;omega)
  let u:List (Fin l):=fSl l (2*pQ) m2P (by clear*- t e;omega)
  have g5:a4.Nodup:=by
   simp only[a4,List.nodup_cons,lC,not_or]
   refine ⟨⟨by intro h;have:=cA Fin.val h;simp at this,
         λ h=>by have:=fSlM h;dsimp at this;clear*- this;omega⟩,
        λ h=>by have:=fSlM h;dsimp at this;clear*- this;omega,fSlN _ _ _ _⟩
  have a9:∀ i∈u,∀ j∈a4,i≠j:=λ i hi j hj a8=>by
   have hi':=fSlM hi;rcases lC.mp hj with h1 | j0
   · rw[h1] at a8;rw[a8] at hi';dsimp at hi';clear*- hi' a5;omega
   ·
     rcases lC.mp j0 with v | h9
     · rw[v] at a8;rw[a8] at hi';dsimp at hi';clear*- hi' a5;omega
     · have hj':=fSlM h9;rw[a8] at hi';clear*- hi' hj' a5;omega
  let M0:=MS.ofGluing hℓ G b5 u a4 (fSlN _ _ _ _) g5 a9
  have e4:M0.flip.Vb=G.wQ ⟨1,by clear*- h2ℓ;omega⟩ :: G.wQ ⟨0,by clear*- hℓ;omega⟩ ::
     ((fSl l 2 (2*(pQ-1)) (by clear*- a5 t e;omega)).map G.wQ ++ G.Qx):=rfl
  have c2:(((fSl l 2 (2*(pQ-1)) (by clear*- a5 t e;omega)).map G.wQ ++ G.Qx).map (oL M0.flip.y):MN) =
     R (2*(pQ-1)) 2+R (2*pQ+3*b3+b1) 1+ofList []:=by
   change (((fSl l 2 (2*(pQ-1)) (by clear*- a5 t e;omega)).map G.wQ ++ G.Qx).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jm];have b9:ofList (List.replicate e2Q 2)=0:=by rw[f1];rfl
   rw[b9,zA,coe_nil,aZ]
   have hm:((fSl l 2 (2*(pQ-1)) (by clear*- a5 t e;omega)).map (oL G.y ∘ G.wQ):MN) =
      R (2*(pQ-1)) 2 :=
     fSlC (λ k _ hk=>by
      simp only[Function.comp_apply,<- oLsc (G.V0 k),G.Qb k]
      exact r k (by clear*- hk a5 t;omega))
   rw[hm]
  have d0:(M0.Vb.map (oL M0.y):MN) =
     R (m2P+e2P) 2+R (2*pP+3*a3+a1) 1+ofList []:=by
   change ((u.map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jk,cR,coe_nil,aZ]
   have hm:((u.map (oL G.y ∘ G.wP)):MN)=R m2P 2 :=
     fSlC (λ k _ hk=>by simp[G.Qb k];exact r k (by clear*- hk t;omega))
   rw[hm,rA m2P e2P 2];abel
  obtain ⟨b8,d2,g1⟩:=M0.flip.exec_33_t3_adj_on_P pQ b3 b1 a5 (G.wQ ⟨1,by clear*- h2ℓ;omega⟩) (G.wQ ⟨0,by clear*- hℓ;omega⟩) _ []
   e4 d7
   (by change oL G.y (G.wQ _)=2;rw[<- oLsc (G.V0 _),G.Qb];exact r _ (by dsimp;clear*- a5 t;omega))
   (by change oL G.y (G.wQ _)=2;rw[<- oLsc (G.V0 _),G.Qb];exact r _ (by dsimp;clear*- a5 t;omega))
   c2
  obtain ⟨M2,b4,_⟩:=b8.flip.exec_33_t3_no_adj_on_P pP a3 a1 (m2P+e2P) [] g4
   (by change (b8.Vc.map (oL b8.y):MN)=_;rw[g1];exact d0) c7
  exact b2 M0 M2
   (by change fC G.y=_;rw[G.Qy,cR,cR])
   (by
     change fC M2.y+R (2*pP) 2+R (2*pP+3*a3) 1 =
      fC b8.y+R (2*pP+a3) 3 at b4
     change fC b8.y+R (2*pQ) 2+R (2*pQ+3*b3) 1 =
      fC M0.y+R (2*pQ+b3) 3 at d2
     calc _=(fC M2.y+R (2*pP) 2+R (2*pP+3*a3) 1) +
           R (2*pQ) 2+R (2*pQ+3*b3) 1:=by abel
      _= (fC b8.y+R (2*pQ) 2+R (2*pQ+3*b3) 1) +
          R (2*pP+a3) 3:=by rw[b4];abel
      _= _:=by rw[d2];abel)
lemma GR.a1pP {l p q:ℕ} {s B0:Fin l->ℕ} {WP WQ BP BQ:List ℕ} {b8 d4 k9 k8:ℕ} (G:GR l p q s B0 WP WQ BP BQ (b8+3) d4 k9 k8) (o r:Fin l) (f0:o≠r):Nonempty (GR l p q (Function.update (Function.update s o (s o+1)) r (s r+1)) B0 WP WQ BP BQ (b8+1) d4 k9 k8):=by
 classical
 have hB:(G.Qw.map (oL G.y)).Perm (1 :: 1 :: 1 :: (WP ++ List.replicate b8 1)):=by apply coe_eq_coe.mp;rw[G.Jk,rA b8 3 1];simp only[Z96,Z97,cR];rw[show R 3 1=({1}+{1}+{1}:MN) from by decide];abel
 obtain ⟨m0',c3,t⟩:=Z102 (oL G.y) G.Qw _ hB;rcases hR:m0' with _ | ⟨o1,_ | ⟨o2,_ | ⟨o3,restP⟩⟩⟩
 · simp[hR] at t
 · simp[hR] at t
 · simp[hR] at t
 ·
  rw[hR] at t;simp only[List.map_cons,List.cons.injEq] at t;obtain ⟨n8,n7,n6,e9⟩:=t
  have g2:(o1 :: o2 :: o3 :: restP).Pairwise (λ u v=>¬ G.y.SameCycle u v) :=
   ((hR▸c3).pairwise_iff (λ {_ _} (h:¬ G.y.SameCycle _ _) a8=>h a8.symm)).mpr G.Je
  have f8:=pW.mp g2;have j6:=pW.mp f8.2;have n4:=pW.mp j6.2;have b5:∀ u∈o1 :: o2 :: o3 :: restP,u∈G.Qw:=λ u hu=>(hR▸c3).subset hu;have d3:o1∈G.Qw:=b5 o1 (by simp);have d2:o2∈G.Qw:=b5 o2 (by simp);have d1:o3∈G.Qw:=b5 o3 (by simp);have b9:∀ u v,¬ G.y.SameCycle u v->u≠v:=λ u v h n3=>h (n3▸sR G.y u);have b4:=G.Q3 o;have e5:=G.Q3 r;have h5:=G.Jj o1 d3;have h0:=G.Jj o2 d2;have g9:=G.Jj o3 d1
  obtain ⟨u,v,ya,yb,yc,m1,m2,m3,k5,j7,n0,m5,m4,m9,k3,h8,h7⟩ :=
   Z101 (G.y*G.z)
    (b4.symm.trans e5) (b4.symm.trans h5) (b4.symm.trans h0) (b4.symm.trans g9)
    (b9 _ _ (G.Jz o r f0))
    (b9 _ _ (λ h=>G.J6 o1 d3 o h.symm))
    (b9 _ _ (λ h=>G.J6 o2 d2 o h.symm))
    (b9 _ _ (λ h=>G.J6 o3 d1 o h.symm))
    (b9 _ _ (λ h=>G.J6 o1 d3 r h.symm))
    (b9 _ _ (λ h=>G.J6 o2 d2 r h.symm))
    (b9 _ _ (λ h=>G.J6 o3 d1 r h.symm))
    (b9 _ _ (f8.1 o2 (by simp))) (b9 _ _ (f8.1 o3 (by simp))) (b9 _ _ (j6.1 o3 (by simp)))
  have a9:∀ w∈([ya,yb,yc]:List (Fin G.d)),w∈([o1,o2,o3]:List (Fin G.d)) :=
   λ w hw=>j7.subset hw
  have a4:ya∈G.Qw:=by have:=a9 ya (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have a2:yb∈G.Qw:=by have:=a9 yb (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have c2:yc∈G.Qw:=by have:=a9 yc (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have e2:oL G.y ya=1:=by have:=a9 ya (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have e1:oL G.y yb=1:=by have:=a9 yb (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have g7:oL G.y yc=1:=by have:=a9 yc (by simp);simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
  have e6:(ya :: yb :: yc :: restP).Pairwise (λ x1 x2=>¬ G.y.SameCycle x1 x2):=by
   have hp':(ya :: yb :: yc :: restP).Perm (o1 :: o2 :: o3 :: restP):=by simpa using j7.append_right restP
   exact (hp'.pairwise_iff (λ {_ _} (h:¬ G.y.SameCycle _ _) a8=>h a8.symm)).mpr g2
  have f9:=pW.mp e6;have j8:=pW.mp f9.2;have n5:=pW.mp j8.2
  have e:(u=G.wP o/\v=G.wP r)\/(u=G.wP r/\v=G.wP o):=by
   have h1:=List.perm_pair.mp k5;rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact Or.inl ⟨rfl,rfl⟩
   · exact Or.inr ⟨rfl,rfl⟩
  have c8:¬ G.y.SameCycle u v:=by
   rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact G.Jz o r f0
   · exact G.Jz r o f0.symm
  have c9:¬ G.y.SameCycle u ya:=by
   rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
   · exact λ h=>G.J6 ya a4 o h.symm
   · exact λ h=>G.J6 ya a4 r h.symm
  have d5:¬ G.y.SameCycle u yb:=by
   rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
   · exact λ h=>G.J6 yb a2 o h.symm
   · exact λ h=>G.J6 yb a2 r h.symm
  have c7:¬ G.y.SameCycle v ya:=by
   rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact λ h=>G.J6 ya a4 r h.symm
   · exact λ h=>G.J6 ya a4 o h.symm
  have g0:¬ G.y.SameCycle v yb:=by
   rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact λ h=>G.J6 yb a2 r h.symm
   · exact λ h=>G.J6 yb a2 o h.symm
  have d6:¬ G.y.SameCycle ya yb:=f9.1 yb (by simp);have d0:(G.y*G.z).SameCycle G.p0 u:=by rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> [exact b4;exact e5]
  let y1:=swap u ya*G.y;let y':=swap v yb*y1;have d7:y'*G.z=(swap v yb*swap u ya)*(G.y*G.z):=by simp[y',y1,mul_assoc]
  obtain ⟨e0,k2,k7⟩:=Z22 (G.y*G.z) n0 m5 m4 m9 k3 h8 h7;have f1:=fcSm G.y c9
  have c6:¬ y1.SameCycle v yb:=λ h =>
   g0 ((scSo G.y c8 (λ h'=>c7 h'.symm)).mp h)
  have f2:oL y1 v=oL G.y v:=by unfold oL;congr 1;ext x;simp only[Z1];exact scSo G.y c8 (λ h'=>c7 h'.symm)
  have f3:oL y1 yb=oL G.y yb:=by unfold oL;congr 1;ext x;simp only[Z1];exact scSo G.y d5 d6
  have e7:¬ y1.SameCycle u v:=λ h=>by
   rcases (scSm G.y c9 v).mp h with h' | h'
   · exact c8 h'
   · exact c7 h'.symm
  have e8:¬ y1.SameCycle u yb:=λ h=>by
   rcases (scSm G.y c9 yb).mp h with h' | h'
   · exact d5 h'
   · exact d6 h'
  have d9:=fcSm y1 c6;rw[f2,f3] at d9;have a7:∀ x,y'.SameCycle u x↔G.y.SameCycle u x\/G.y.SameCycle ya x:=λ x=>by rw[scSo y1 (λ h=>e7 h.symm) (λ h=>e8 h.symm)];exact scSm G.y c9 x
  have a6:∀ x,y'.SameCycle v x↔G.y.SameCycle v x\/G.y.SameCycle yb x:=λ x=>by rw[scSm y1 c6 x,scSo G.y c8 (λ h=>c7 h.symm),scSo G.y d5 d6]
  have a5:∀ x1 x2,¬ G.y.SameCycle u x1->¬ G.y.SameCycle v x1 ->
    ¬ G.y.SameCycle ya x1->¬ G.y.SameCycle yb x1->(y'.SameCycle x1 x2↔G.y.SameCycle x1 x2):=by
   intro x1 x2 h1 h2 h3 h4;have h9:¬ y1.SameCycle v x1:=λ h=>h2 ((scSo G.y c8 (λ h'=>c7 h'.symm)).mp h);have j1:¬ y1.SameCycle yb x1:=λ h=>h4 ((scSo G.y d5 d6).mp h);rw[scSo y1 h9 j1];exact scSo G.y h1 h3
  have f6':oL y' u=oL G.y u+1:=by
   unfold oL;have c5:Z0 y' u=Z0 G.y u ∪ Z0 G.y ya:=by ext x;simp only[Z1,mem_union];exact a7 x
   rw[c5,card_union_of_disjoint (Z4 c9)];exact cA (_+·) e2
  have f5':oL y' v=oL G.y v+1:=by
   unfold oL;have c5:Z0 y' v=Z0 G.y v ∪ Z0 G.y yb:=by ext x;simp only[Z1,mem_union];exact a6 x
   rw[c5,card_union_of_disjoint (Z4 g0)];exact cA (_+·) e1
  have c4:∀ x,¬ G.y.SameCycle u x->¬ G.y.SameCycle v x ->
    ¬ G.y.SameCycle ya x->¬ G.y.SameCycle yb x->oL y' x=oL G.y x:=by
   intro x h1 h2 h3 h4;unfold oL;congr 1;ext z;simp only[Z1];exact a5 x z h1 h2 h3 h4
  have e3:∀ x1 x2,G.y.SameCycle x1 x2->y'.SameCycle x1 x2:=by
   intro x1 x2 hx;by_cases h1:G.y.SameCycle u x1
   · exact ((a7 x1).mpr (Or.inl h1)).symm.trans ((a7 x2).mpr (Or.inl (h1.trans hx)))
   ·
    by_cases h3:G.y.SameCycle ya x1
    · exact ((a7 x1).mpr (Or.inr h3)).symm.trans ((a7 x2).mpr (Or.inr (h3.trans hx)))
    ·
     by_cases h2:G.y.SameCycle v x1
     · exact ((a6 x1).mpr (Or.inl h2)).symm.trans ((a6 x2).mpr (Or.inl (h2.trans hx)))
     ·
      by_cases h4:G.y.SameCycle yb x1
      · exact ((a6 x1).mpr (Or.inr h4)).symm.trans ((a6 x2).mpr (Or.inr (h4.trans hx)))
      · exact (a5 x1 x2 h1 h2 h3 h4).mpr hx
  have b7:∀ x,(y'*G.z).SameCycle G.p0 x↔(G.y*G.z).SameCycle G.p0 x:=by
   intro x;rw[d7];have j9:((swap v yb*swap u ya)*(G.y*G.z)).SameCycle u G.p0:=(e0 G.p0).mpr d0.symm;constructor
   · intro h;exact d0.trans ((e0 x).mp (j9.trans h))
   · intro h;exact j9.symm.trans ((e0 x).mpr (d0.symm.trans h))
  have f7:∀ k:ℕ,((y'*G.z)^k) G.q0=((G.y*G.z)^k) G.q0:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih =>
    rw[pow_succ',pow_succ',pM,pM,ih];change (y'*G.z) _=(G.y*G.z) _;rw[d7];apply k2;intro h;exact G.Qq (d0.trans (h.trans (scNp rfl).symm))
  have c1:∀ x,(y'*G.z).SameCycle G.q0 x↔(G.y*G.z).SameCycle G.q0 x:=by
   intro x;constructor
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw[f7 k] at hk;exact scNp hk
   · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;exact scNp (by rw[f7 k,hk])
  have b2:∀ w∈yc :: restP,¬ G.y.SameCycle u w/\¬ G.y.SameCycle v w /\
    ¬ G.y.SameCycle ya w/\¬ G.y.SameCycle yb w:=by
   intro w hw
   have c0:w∈G.Qw:=by
    rcases lC.mp hw with rfl | f4
    · exact c2
    · exact b5 w (by simp[f4])
   refine ⟨?_,?_,f9.1 w (by simp[hw]),j8.1 w hw⟩
   ·
    rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact λ h=>G.J6 w c0 o h.symm
    · exact λ h=>G.J6 w c0 r h.symm
   ·
    rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact λ h=>G.J6 w c0 r h.symm
    · exact λ h=>G.J6 w c0 o h.symm
  have b6:∀ w∈G.Qx,¬ G.y.SameCycle u w/\¬ G.y.SameCycle v w /\
    ¬ G.y.SameCycle ya w/\¬ G.y.SameCycle yb w:=by
   intro w hw;refine ⟨?_,?_,G.Ja ya a4 w hw,G.Ja yb a2 w hw⟩
   ·
    rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact λ h=>G.J7 w hw o (h.symm.trans (G.V0 o))
    · exact λ h=>G.J7 w hw r (h.symm.trans (G.V0 r))
   ·
    rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact λ h=>G.J7 w hw r (h.symm.trans (G.V0 r))
    · exact λ h=>G.J7 w hw o (h.symm.trans (G.V0 o))
  have k6':fC y'+({s o}+{s r}+R 2 1) =
    fC G.y+({s o+1}+{s r+1}):=by
   have d8:({oL G.y u}+{oL G.y v}:MN)={s o}+{s r} /\
     ({oL G.y u+1}+{oL G.y v+1}:MN)={s o+1}+{s r+1}:=by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw[G.Qb o,G.Qb r];exact ⟨rfl,rfl⟩
    · rw[G.Qb r,G.Qb o];exact ⟨by abel,by abel⟩
   rw[e2] at f1;rw[e1] at d9;have f1':fC y1+({oL G.y u}+{1})=fC G.y+{oL G.y u+1}:=f1;have d9':fC y'+({oL G.y v}+{1})=fC y1+{oL G.y v+1}:=d9;rw[show R 2 1=({1}+{1}:MN) from by decide,<- d8.1,<- d8.2]
   calc fC y'+({oL G.y u}+{oL G.y v}+({1}+{1}))
    = (fC y'+({oL G.y v}+{1}))+({oL G.y u}+{1}):=by abel
    _= (fC y1+{oL G.y v+1})+({oL G.y u}+{1}):=by rw[d9']
    _= (fC y1+({oL G.y u}+{1}))+{oL G.y v+1}:=by abel
    _= (fC G.y+{oL G.y u+1})+{oL G.y v+1}:=by rw[f1']
    _= fC G.y+({oL G.y u+1}+{oL G.y v+1}):=by abel
  have k1:fC y' =
    ofList (ofFn (Function.update (Function.update s o (s o+1)) r (s r+1))) +
     ofList WP+R (b8+1) 1+ofList WQ+R d4 1:=by
   have k4:=Z103 s o (s o+1);have g1:=Z103 (Function.update s o (s o+1)) r (s r+1);rw[Function.update_of_ne f0.symm] at g1
   have h6:fC y'+({s o}+{s r}+R 2 1) =
     (ofList (ofFn (Function.update (Function.update s o (s o+1)) r (s r+1)))+ofList WP+R (b8+1) 1+ofList WQ+R d4 1) +
      ({s o}+{s r}+R 2 1):=by
    rw[k6',G.Qy,show b8+3=(b8+1)+2 from by omega,rA (b8+1) 2 1]
    calc (ofList (ofFn s)+ofList WP+(R (b8+1) 1+R 2 1)+ofList WQ+R d4 1)+({s o+1}+{s r+1})
     = (ofList (ofFn s)+{s o+1})+{s r+1}+ofList WP+R (b8+1) 1+ofList WQ+R d4 1 +
        R 2 1:=by abel
     _= (ofList (ofFn (Function.update s o (s o+1)))+{s r+1})+{s o}+ofList WP+R (b8+1) 1+ofList WQ +
        R d4 1+R 2 1:=by rw[<- k4];abel
     _= (ofList (ofFn (Function.update (Function.update s o (s o+1)) r (s r+1)))+{s r})+{s o}+ofList WP+R (b8+1) 1+ofList WQ +
        R d4 1+R 2 1:=by rw[<- g1]
     _= _:=by abel
   exact aC h6
  have m8':Transitive (y'*G.z)⁻¹ y' G.z:=by
   apply Z36 (G.wP o) (G.wQ o)
   ·
    intro x;rcases G.Qf x with h1 | h2
    · left;exact ((b7 (G.wP o)).mpr b4).symm.trans ((b7 x).mpr h1)
    · right;exact ((c1 (G.wQ o)).mpr (G.Q4 o)).symm.trans ((c1 x).mpr h2)
   · obtain ⟨m,hm⟩:=(e3 _ _ (G.V0 o)).exists_nat_pow_eq;exact ⟨y'^m,(Subgroup.closure _).pow_mem (Subgroup.subset_closure (by simp)) m,hm⟩
  exact ⟨{
   d:=G.d,hd:=G.hd,y:=y',z:=G.z,p0:=G.p0,q0:=G.q0,
   wP:=G.wP,wQ:=G.wQ,Qw:=yc :: restP,Qx:=G.Qx,
   Qo:=by rw[d7,k7,G.Qo],
   Qy:=k1,Qz:=G.Qz,Va:=m8',
   Qq:=λ h=>G.Qq ((b7 G.q0).mp h),
   Qf:=λ x=>by rw[b7,c1];exact G.Qf x,
   Qr:=by
    have c5:Z0 (y'*G.z) G.p0=Z0 (G.y*G.z) G.p0:=by ext x;simp only[Z1];exact b7 x
    unfold oL;rw[c5];exact G.Qr,
   Qs:=by
    have c5:Z0 (y'*G.z) G.q0=Z0 (G.y*G.z) G.q0:=by ext x;simp only[Z1];exact c1 x
    unfold oL;rw[c5];exact G.Qs,
   Q3:=λ k=>(b7 (G.wP k)).mpr (G.Q3 k),
   Q4:=λ k=>(c1 (G.wQ k)).mpr (G.Q4 k),
   V0:=λ k=>e3 _ _ (G.V0 k),
   Qb:=λ k=>by
    by_cases g3:k=r
    ·
     subst g3;rw[Function.update_self];rcases e with ⟨_,j2⟩ | ⟨j4,_⟩
     · rw[<- j2,f5',j2,G.Qb k]
     · rw[<- j4,f6',j4,G.Qb k]
    ·
     rw[Function.update_of_ne g3];by_cases g4:k=o
     ·
      subst g4;rw[Function.update_self];rcases e with ⟨j5,_⟩ | ⟨_,j3⟩
      · rw[<- j5,f6',j5,G.Qb k]
      · rw[<- j3,f5',j3,G.Qb k]
     ·
      rw[Function.update_of_ne g4]
      have n2:¬ G.y.SameCycle u (G.wP k):=by
       rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
       · exact G.Jz o k (Ne.symm g4)
       · exact G.Jz r k (Ne.symm g3)
      have n1:¬ G.y.SameCycle v (G.wP k):=by
       rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
       · exact G.Jz r k (Ne.symm g3)
       · exact G.Jz o k (Ne.symm g4)
      rw[c4 (G.wP k) n2 n1 (λ h=>G.J6 ya a4 k h) (λ h=>G.J6 yb a2 k h),G.Qb k],
   Jz:=λ i j k0 a8=>by
    by_cases g6:G.wP i=u
    ·
     rw[g6] at a8;rcases (a7 (G.wP j)).mp a8 with h | h
     · rw[<- g6] at h;exact G.Jz i j k0 h
     · exact G.J6 ya a4 j h
    ·
     by_cases g5:G.wP i=v
     ·
      rw[g5] at a8;rcases (a6 (G.wP j)).mp a8 with h | h
      · rw[<- g5] at h;exact G.Jz i j k0 h
      · exact G.J6 yb a2 j h
     ·
      have h1:¬ G.y.SameCycle u (G.wP i):=by
       rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
       · exact G.Jz o i (λ h=>g6 (cA G.wP h.symm))
       · exact G.Jz r i (λ h=>g6 (cA G.wP h.symm))
      have h2:¬ G.y.SameCycle v (G.wP i):=by
       rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
       · exact G.Jz r i (λ h=>g5 (cA G.wP h.symm))
       · exact G.Jz o i (λ h=>g5 (cA G.wP h.symm))
      exact G.Jz i j k0 ((a5 (G.wP i) (G.wP j) h1 h2 (λ h=>G.J6 ya a4 i h) (λ h=>G.J6 yb a2 i h)).mp a8),
   Jj:=λ w hw=>(b7 w).mpr (by
    rcases lC.mp hw with rfl | f4
    · exact G.Jj w c2
    · exact G.Jj w (b5 w (by simp[f4]))),
   Jk:=by
    have hm:(yc :: restP).map (oL y')=(yc :: restP).map (oL G.y) :=
     map_congr_left λ w hw=>by obtain ⟨h1,h2,h3,h4⟩:=b2 w hw;exact c4 w h1 h2 h3 h4
    rw[hm,List.map_cons,g7,e9,Z96,Z97,cR,rA b8 1 1,show R 1 1={1} from rfl];abel,
   Je:=e6.tail.tail.imp_of_mem λ {x1 x2} e4 _ b9 a8=>by obtain ⟨h1,h2,h3,h4⟩:=b2 x1 e4;exact b9 ((a5 x1 x2 h1 h2 h3 h4).mp a8),
   J6:=λ w hw k a8=>by
    obtain ⟨h1,h2,h3,h4⟩:=b2 w hw
    have c0:w∈G.Qw:=by
     rcases lC.mp hw with rfl | f4
     · exact c2
     · exact b5 w (by simp[f4])
    exact G.J6 w c0 k ((a5 w (G.wP k) h1 h2 h3 h4).mp a8),
   Jl:=λ w hw=>(c1 w).mpr (G.Jl w hw),
   Jm:=by
    have hm:G.Qx.map (oL y')=G.Qx.map (oL G.y) :=
     map_congr_left λ w hw=>by obtain ⟨h1,h2,h3,h4⟩:=b6 w hw;exact c4 w h1 h2 h3 h4
    rw[hm];exact G.Jm,
   Jf:=G.Jf.imp_of_mem λ {x1 x2} e4 _ b9 a8=>by obtain ⟨h1,h2,h3,h4⟩:=b6 x1 e4;exact b9 ((a5 x1 x2 h1 h2 h3 h4).mp a8),
   J7:=λ w hw k a8=>by obtain ⟨h1,h2,h3,h4⟩:=b6 w hw;exact G.J7 w hw k ((a5 w (G.wQ k) h1 h2 h3 h4).mp a8),
   Ja:=λ x1 e4 x2 m7 a8=>by
    obtain ⟨h1,h2,h3,h4⟩:=b2 x1 e4
    have g8:x1∈G.Qw:=by
     rcases lC.mp e4 with rfl | m6
     · exact c2
     · exact b5 x1 (by simp[m6])
    exact G.Ja x1 g8 x2 m7 ((a5 x1 x2 h1 h2 h3 h4).mp a8) }⟩
lemma GR.i1pP {l p q:ℕ} {B0:Fin l->ℕ} {WP WQ BP BQ:List ℕ} {a4 a2 w:ℕ}:∀(m off:ℕ) (i:Fin l->ℕ) (e:ℕ),off+2*m<=l->(1<=m->1<=e)->GR l p q i B0 WP WQ BP BQ (e+2*m) a4 a2 w->Nonempty (GR l p q (λ k=>if off<=k.1/\k.1< off+2*m then i k+1 else i k) B0 WP WQ BP BQ e a4 a2 w):=by
 intro m;induction m with
 | zero =>
  intro off i e _ _ G;have hW:(λ k:Fin l=>if off<=k.1/\k.1< off+2*0 then i k+1 else i k)=i:=by funext k;simp
  rw[hW];exact ⟨G⟩
 | succ m ih =>
  intro off i e hm a5 G;have s:1<=e:=a5 (by omega);have v:e+2*(m+1)=(e-1+2*m)+3:=by omega
  let o:Fin l:=⟨off,by omega⟩
  let j:Fin l:=⟨off+1,by omega⟩
  have a6:o≠j:=by intro h;have:=cA Fin.val h;dsimp[o,j] at this;omega
  obtain ⟨G1⟩:=GR.a1pP (v▸G) o j a6;have t:(e-1+2*m)+1=e+2*m:=by omega
  obtain ⟨G2⟩:=ih (off+2) _ e (by omega) (λ _=>s) (t▸G1)
  have hW:(λ k:Fin l=>if off+2<=k.1/\k.1< off+2+2*m then Function.update (Function.update i o (i o+1)) j (i j+1) k+1
    else Function.update (Function.update i o (i o+1)) j (i j+1) k) =
    (λ k:Fin l=>if off<=k.1/\k.1< off+2*(m+1) then i k+1 else i k):=by
   funext k;by_cases r:k=j
   · subst r;simp only[j,Function.update_self];split_ifs <;> omega
   ·
    by_cases u:k=o
    · subst u;simp only[o,Function.update_of_ne r,Function.update_self];split_ifs <;> omega
    · rw[Function.update_of_ne r,Function.update_of_ne u];have a8:k.1≠off:=λ h=>u (Fin.ext h);have a7:k.1≠off+1:=λ h=>r (Fin.ext h);split_ifs <;> omega
  rw[hW] at G2;exact ⟨G2⟩
lemma GR.i1pQ {l p q:ℕ} {B0:Fin l->ℕ} {u t w v:List ℕ} {r o j:ℕ} (m off:ℕ) (i:Fin l->ℕ) (e:ℕ) (hm:off+2*m<=l) (s:1<=m->1<=e) (G:GR l p q i B0 u t w v r (e+2*m) o j):Nonempty (GR l p q (λ k=>if off<=k.1/\k.1< off+2*m then i k+1 else i k) B0 u t w v r e o j):=by obtain ⟨G'⟩:=GR.i1pP m off i e hm s G.flip;exact ⟨G'.flip⟩
private lemma Z116 {p33 t2 i e a3 a1 b3 b1:ℕ} (r:1<=p33->2<=t2) (q:i+e=p33+t2):∃ pP pQ a2 b2:ℕ,pP+pQ=p33/\pP+a2=i/\pQ+b2=e/\a2+b2=t2/\(1<=pP->1<=2*a2+3*a3+a1)/\(1<=pQ->1<=2*b2+3*b3+b1):=by let j:=if 0< a3+a1 then i else i-1;let o:=if 0< b3+b1 then e else e-1;refine ⟨min p33 j,p33-min p33 j,i-min p33 j,e-(p33-min p33 j),?_,?_,?_,?_,?_,?_⟩ <;> dsimp[j,o] <;> split_ifs <;> omega
private lemma Z117 {l p q off m t2 a6 pP pQ a2 b2 rRemP rRemQ:ℕ} (hℓ:0< l) (hℓq:l< q) (e1:q<=p) (b8:off+2*m<=l) (j B0:Fin l->ℕ) (c5:∀ k,2<=j k) (e2:∀ k,2<=B0 k) (b9:∀ k:Fin l,off<=k.1->k.1< off+2*m->3<=j k) (d8:t2<=∑ k:Fin l,((j k-(if off<=k.1/\k.1< off+2*m then 3 else 2)) / 2)) (o r:List ℕ) (d7:∀ u∈o,1<=u) (d6:∀ u∈r,1<=u) (c6:(∑ k,j k)+a6=p+q) (c7:(∑ k,B0 k)+o.sum+r.sum=p+q) (d3:l+(2*(m+t2)+a6)+l+o.length+r.length=p+q) (d2:o.sum<=p-l) (d4:p-l<=o.sum+∑ k,(B0 k-2)) (b4:pP+pQ=m) (b5:a2+b2=t2) (c8:rRemP+rRemQ=a6) (c4:(p-l)-o.length=2*(pP+a2)+rRemP) (c1:1<=pP->1<=2*a2+rRemP) (c0:1<=pQ->1<=2*b2+rRemQ):Nonempty (GR l p q j B0 [] [] (o.filter Z67) (r.filter Z67) rRemP rRemQ (o.count 1) (r.count 1)):=by
 obtain ⟨b6,_,v,s⟩ :=
  Z66 l (λ k=>(j k-(if off<=k.1/\k.1< off+2*m then 3 else 2)) / 2) t2 d8
 let i:Fin l->ℕ:=λ k=>j k-2*b6 k;let e:Fin l->ℕ:=λ k=>i k-(if off<=k.1/\k.1< off+2*m then 1 else 0)
 have a5:∀ k,2<=e k:=by
  intro k;have h1:=c5 k;have hd:=v k;dsimp[e,i];split_ifs with h
  · have h3:=b9 k h.1 h.2;rw[if_pos h] at hd;clear*- h1 h3 hd;omega
  · rw[if_neg h] at hd;clear*- h1 hd;omega
 have w:∀ k,e k+(if off<=k.1/\k.1< off+2*m then 1 else 0)=i k:=by
  intro k;have h1:=c5 k;have hd:=v k;dsimp[e,i];split_ifs with h
  · have h3:=b9 k h.1 h.2;rw[if_pos h] at hd;clear*- h1 h3 hd;omega
  · rw[if_neg h] at hd;clear*- h1 hd;omega
 have t:∀ k,i k+2*b6 k=j k:=by intro k;have h1:=c5 k;have hd:=v k;dsimp[i];split_ifs at*<;> (clear*- h1 hd;omega)
 have b7:(∑ k:Fin l,(if off<=k.1/\k.1< off+2*m then (1:ℕ) else 0))=2*m:=by
  rw[<- card_filter]
  have d5:(Finset.univ.filter (λ k:Fin l=>off<=k.1/\k.1< off+2*m)).card=(Finset.range (2*m)).card:=by
   refine card_bij (λ k _=>k.1-off)
    (λ k hk=>by have h:=(Finset.mem_filter.mp hk).2;exact mem_range.mpr (by clear*- h;omega))
    (λ a ha b hb h=>by
     have ha':=(Finset.mem_filter.mp ha).2;have hb':=(Finset.mem_filter.mp hb).2
     exact Fin.ext (by clear*- ha' hb' h;omega))
    (λ n hn=>⟨⟨n+off,by have h:=mem_range.mp hn;clear*- h b8;omega⟩,
     Finset.mem_filter.mpr ⟨fMu _,by have h:=mem_range.mp hn;dsimp;clear*- h;omega⟩,by simp⟩)
  rw[d5,card_range]
 have a4:(∑ k,e k)+(2*(m+t2)+a6)=p+q:=by
  have h1:(∑ k,e k)+2*m=∑ k,i k:=by rw[<- b7,<- sD];exact fCg rfl (λ k _=>w k)
  have h2:(∑ k,i k)+2*t2=∑ k,j k:=by rw[<- s,mul_sum,<- sD];exact fCg rfl (λ k _=>t k)
  clear*- h1 h2 c6;omega
 obtain ⟨G0,_,_,_,_⟩:=Z111 hℓ hℓq e1 e B0 a5 e2
  o r d7 d6 a4 c7 d3 d2 d4 true
 have d1:(p-l)-o.length=(2*a2+rRemP)+2*pP:=by clear*- c4;omega
 obtain ⟨e3⟩:=GR.i1pP pP off e (2*a2+rRemP) (by clear*- b8 b4;omega) c1 (d1▸G0);have d0:(2*(m+t2)+a6)-((2*a2+rRemP)+2*pP)=(2*b2+rRemQ)+2*pQ:=by clear*- b4 b5 c8;omega
 obtain ⟨c9⟩:=GR.i1pQ pQ (off+2*pP) _ (2*b2+rRemQ) (by clear*- b8 b4;omega) c0 (d0▸e3)
 have a8:(λ k:Fin l=>if off+2*pP<=k.1/\k.1< off+2*pP+2*pQ then (if off<=k.1/\k.1< off+2*pP then e k+1 else e k)+1
   else if off<=k.1/\k.1< off+2*pP then e k+1 else e k)=i:=by
  funext k;have hm:=w k;clear*- hm b4;split_ifs at*<;> omega
 rw[a8] at c9;obtain ⟨dP,dQ,a7,a9⟩:=Z66 l b6 a2 (by rw[s];clear*- b5;omega)
 have c2:(∑ k:Fin l,dQ k)=b2:=by
  have h1:(∑ k,dP k)+(∑ k,dQ k)=∑ k,b6 k:=by rw[<- sD];exact fCg rfl (λ k _=>a7 k)
  clear*- h1 a9 s b5;omega
 have e0:2*a2+rRemP=rRemP+2*∑ k,dP k:=by rw[a9];clear*-;omega
 obtain ⟨G1⟩:=GR.iter_t2_P i dP rRemP (e0▸c9);have d9:2*b2+rRemQ=rRemQ+2*∑ k,dQ k:=by rw[c2];clear*-;omega
 obtain ⟨G2⟩:=GR.iter_t2_Q (λ k=>i k+2*dP k) dQ rRemQ (d9▸G1);have c3:(λ k=>(i k+2*dP k)+2*dQ k)=j:=by funext k;have h1:=t k;have h2:=a7 k;clear*- h1 h2;omega
 rw[c3] at G2;exact ⟨G2⟩
lemma Z118 {l p q x p33 t2 t3 r1_orig:ℕ} {b c:MN}
  (d9:2+2*p33<=l) (hℓq:l< q) (d7:q<=p) (f0:5<=x)
  (b8:1<=p33->2<=t2)
  (e B0:Fin l->ℕ) (f2:∀ k,2<=e k) (d8:∀ k,2<=B0 k)
  (d6:e ⟨0,by omega⟩=x-3) (d5:e ⟨1,by omega⟩=2)
  (c3:∀ k:Fin l,2<=k.1->k.1< 2+2*p33->3<=e k)
  (f1:t2<=∑ k:Fin l,((e k-(if 2<=k.1/\k.1< 2+2*p33 then 3 else 2)) / 2))
  (i j:List ℕ) (a6:∀ u∈i,1<=u) (a5:∀ u∈j,1<=u)
  (d0:(∑ k,e k)+3*t3+(1+r1_orig)=p+q)
  (a7:(∑ k,B0 k)+i.sum+j.sum=p+q)
  (c5:l+(2*(p33+t2)+3*t3+(1+r1_orig))+l+i.length+j.length=p+q)
  (e2:i.sum<=p-l) (c7:p-l<=i.sum+∑ k,(B0 k-2))
  (d2:ofList (ofFn B0)+ofList i+ofList j=c)
  (d4:b+{x-3,2}=ofList (ofFn e)+{x} +
   R t3 3+R r1_orig 1)
  (d1:let kP:=(p-l)-i.length;
       1<=r1_orig\/1<=p33+t2\/t3=0\/kP%3=0\/kP%3=1) :
  Rlz (p+q) {p,q} b c:=by
 have hℓ:0< l:=by clear*- d9;omega
 have e3:=Z113 hℓq d7 d8 a6 a5 a7 c5 c7;obtain ⟨f6,a3,a1,f5,b3,b1,t,a9,b4,c6,_⟩:=Z114 e3 d1
 obtain ⟨pP,pQ,a2,b2,e0,c9,_,t',b6,b5⟩ :=
  Z116 (a3:=a3) (a1:=a1) (b3:=b3) (b1:=b1) b8 t
 obtain ⟨G2⟩:=Z117 hℓ hℓq d7 d9 e B0 f2 d8 c3 f1
  i j a6 a5 (by clear*- d0;omega) a7 (by clear*- c5;omega) e2 c7
  e0 t' (show (3*a3+a1)+(3*b3+b1)=3*t3+(1+r1_orig) by clear*- a9 b4;omega)
  (by clear*- c6 c9;omega)
  (λ h1=>by have h':=b6 h1;clear*- h';omega)
  (λ h1=>by have h':=b5 h1;clear*- h';omega)
 have a8:=Z112 a6 a5 d2;have b7:({x-3,2,1}:MN)={x-3,2}+{1}:=by simp only[iC,<- singleton_add];abel
 have c4:∀ {pa qa a3' a1' b3' b1' s1Pf s1Qf:ℕ} {BPf BQf:List ℕ}
   (G:GR l pa qa e B0 [] [] BPf BQf (3*a3'+a1') (3*b3'+b1') s1Pf s1Qf),
   ofList (ofFn B0)+ofList BPf+R s1Pf 1+ofList BQf+R s1Qf 1=c ->
   1<=a1'->a3'+b3'=t3->a1'+b1'=1+r1_orig ->
   Rlz (pa+qa) {pa,qa} b c:=by
  intro pa qa a3' a1' b3' b1' s1Pf s1Qf BPf BQf G d3 f8' e7 f7;let o:List (Fin l):=[⟨0,by omega⟩,⟨1,by omega⟩]
  have e1:o.Nodup:=by simp[o,Fin.ext_iff]
  let M0:=MS.ofGluing hℓ G d3 o [] e1 nodup_nil (by simp)
  have e9:(M0.Vb.map (oL M0.y):MN) =
    {x-3}+{2}+{1}+ofList (List.replicate (3*a3'+(a1'-1)) 1):=by
   change ((o.map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jk];simp only[o,List.map_cons,map_nil,Function.comp_apply,G.Qb,d6,d5,coe_nil,zA,Z96,cR];have f3:R (3*a3'+a1') 1={1}+R (3*a3'+(a1'-1)) 1:=by rw[show ({1}:MN)=R 1 1 from rfl,<- rA];congr 1;omega
   rw[f3];abel
  obtain ⟨M1,e5,a4,e8⟩:=M0.eo1P x f0 _ e9
  have a4':(M1.Vb.map (oL M1.y):MN) =
    R (3*a3') 1+ofList (x :: List.replicate (a1'-1) 1):=by
   rw[a4,Z96,cR,rA (3*a3') (a1'-1) 1];abel
  obtain ⟨M2,e4,_,w⟩:=M1.iter_merge_t3_on_P a3' _ a4'
  have w':(M2.flip.Vb.map (oL M2.flip.y):MN) =
    R (3*b3') 1+ofList (List.replicate b1' 1):=by
   change (M2.Vc.map (oL M2.y):MN)=_
   rw[w,e8];change (G.Qx.map (oL G.y):MN)=_
   rw[G.Jm,rA (3*b3') b1' 1];simp only[coe_nil,zA,cR]
  obtain ⟨r,c8,_,_⟩:=M2.flip.iter_merge_t3_on_P b3' _ w'
  have b9:fC r.y=b:=by
   change fC r.y+R (3*b3') 1=fC M2.y+R b3' 3 at c8
   have e6:fC M0.y=ofList (ofFn e)+R (3*a3') 1+{1}+R (a1'-1) 1 +
     R (3*b3') 1+R b1' 1:=by
    change fC G.y=_
    rw[G.Qy];simp only[coe_nil,aZ]
    have f4:R (3*a3'+a1') 1 =
      R (3*a3') 1+{1}+R (a1'-1) 1:=by
     rw[show ({1}:MN)=R 1 1 from rfl,<- rA,<- rA];congr 1;omega
    rw[f4,rA (3*b3') b1' 1];abel
   have c0:fC r.y+({x-3,2,1}+R (3*a3') 1+R (3*b3') 1) =
     b+({x-3,2,1}+R (3*a3') 1+R (3*b3') 1):=by
    calc fC r.y+({x-3,2,1}+R (3*a3') 1+R (3*b3') 1)
     = (fC r.y+R (3*b3') 1)+{x-3,2,1}+R (3*a3') 1:=by abel
     _= (fC M2.y+R b3' 3)+{x-3,2,1}+R (3*a3') 1:=by rw[c8]
     _= (fC M2.y+R (3*a3') 1)+{x-3,2,1}+R b3' 3:=by abel
     _= (fC M1.y+R a3' 3)+{x-3,2,1}+R b3' 3:=by rw[e4]
     _= (fC M1.y+{x-3,2,1})+(R a3' 3+R b3' 3):=by abel
     _= (fC M0.y+{x})+R t3 3:=by rw[e5,<- rA,e7]
     _= (ofList (ofFn e)+{x}+R t3 3+(R (a1'-1) 1+R b1' 1)) +
        ({1}+R (3*a3') 1+R (3*b3') 1):=by rw[e6];abel
     _= (ofList (ofFn e)+{x}+R t3 3+R r1_orig 1) +
        ({1}+R (3*a3') 1+R (3*b3') 1):=by rw[<- rA,show a1'-1+b1'=r1_orig from by omega]
     _= (b+{x-3,2})+({1}+R (3*a3') 1+R (3*b3') 1):=by rw[<- d4]
     _= _:=by rw[b7];abel
   exact aC c0
  have s:=r.flip.toR;change Rlz (pa+qa) {pa,qa} (fC r.y) c at s;rw[b9] at s;exact s
 by_cases c2:1<=a1
 · exact c4 G2 a8 c2 a9 b4
 ·
  have c1:1<=b1:=by omega
  have v:=c4 G2.flip (by rw[<- a8];abel) c1 (by omega) (by omega);rw[aCm q p,pair_comm q p] at v;exact v
lemma Z119 {l p q t2 t3 r1_orig:ℕ} {b c:MN}
  (h3ℓ:3<=l) (hℓq:l< q) (d2:q<=p)
  (e B0:Fin l->ℕ) (e2:∀ k,2<=e k) (d3:∀ k,2<=B0 k)
  (v:∀ k:Fin l,k.1< 3->e k=2)
  (b9:t2<=∑ k:Fin l,(if k.1< 3 then 0 else (e k-2) / 2))
  (i j:List ℕ) (a6:∀ u∈i,1<=u) (a5:∀ u∈j,1<=u)
  (c5:(∑ k,e k)+3*t3+(1+r1_orig)=p+q)
  (a7:(∑ k,B0 k)+i.sum+j.sum=p+q)
  (c1:l+(2*t2+3*t3+(1+r1_orig))+l+i.length+j.length=p+q)
  (d4:i.sum<=p-l) (c3:p-l<=i.sum+∑ k,(B0 k-2))
  (c7:ofList (ofFn B0)+ofList i+ofList j=c)
  (c9:b+R 3 2=ofList (ofFn e)+{3,4} +
   R t3 3+R r1_orig 1)
  (c6:let kP:=(p-l)-i.length;
       1<=r1_orig\/1<=t2\/t3=0\/kP%3=0\/kP%3=1) :
  Rlz (p+q) {p,q} b c:=by
 have hℓ:0< l:=by clear*- h3ℓ;omega
 have d5:=Z113 hℓq d2 d3 a6 a5 a7 c1 c3;obtain ⟨a2,a3,a1,b2,b3,b1,d0,a9,b4,c2,_⟩:=Z114 d5 c6
 have b9':t2<=∑ k:Fin l,((e k-(if 0<=k.1/\k.1< 0+2*0 then 3 else 2)) / 2) :=
  b9.trans (sum_le_sum λ k _=>by simp only[Nat.mul_zero,Nat.add_zero,Nat.not_lt_zero,and_false,↓reduceIte];split_ifs <;> (clear*-;omega))
 obtain ⟨G2⟩:=Z117 hℓ hℓq d2 (by simp) e B0 e2 d3 (by intro k _ h;omega) b9'
  i j a6 a5 (by clear*- c5;omega) a7 (by clear*- c1;omega) d4 c3
  (rfl:0+0=0) d0 (show (3*a3+a1)+(3*b3+b1)=3*t3+(1+r1_orig) by clear*- a9 b4;omega)
  (by clear*- c2;omega) (by omega) (by omega)
 have a8:=Z112 a6 a5 c7;have d1:({1,2,2,2}:MN)=R 3 2+{1}:=by decide
 have c0:∀ {pa qa a3' a1' b3' b1' s1Pf s1Qf:ℕ} {BPf BQf:List ℕ}
   (G:GR l pa qa e B0 [] [] BPf BQf (3*a3'+a1') (3*b3'+b1') s1Pf s1Qf),
   ofList (ofFn B0)+ofList BPf+R s1Pf 1+ofList BQf+R s1Qf 1=c ->
   1<=a1'->a3'+b3'=t3->a1'+b1'=1+r1_orig ->
   Rlz (pa+qa) {pa,qa} b c:=by
  intro pa qa a3' a1' b3' b1' s1Pf s1Qf BPf BQf G c8 e6' d9 e5;let t:=fSl l 0 3 (by omega);let M0:=MS.ofGluing hℓ G c8 t [] (fSlN _ _ _ _) nodup_nil (by simp)
  have e1:(M0.Vb.map (oL M0.y):MN) =
    {1}+R 3 2+ofList (List.replicate (3*a3'+(a1'-1)) 1):=by
   change ((t.map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_map,Z97,G.Jk,coe_nil,zA,cR]
   have hm:((t.map (oL G.y ∘ G.wP)):MN)=R 3 2 :=
    fSlC (λ k _ hk=>by simp[G.Qb k];exact v k (by omega))
   have e3:R (3*a3'+a1') 1={1}+R (3*a3'+(a1'-1)) 1:=by rw[show ({1}:MN)=R 1 1 from rfl,<- rA];congr 1;omega
   rw[hm,e3];abel
  obtain ⟨M1,d7,a4,e0⟩:=M0.e43P _ e1
  have a4':(M1.Vb.map (oL M1.y):MN) =
    R (3*a3') 1+ofList (3 :: 4 :: List.replicate (a1'-1) 1):=by
   rw[a4,Z96,Z96,cR,rA (3*a3') (a1'-1) 1];abel
  obtain ⟨M2,d6,_,w⟩:=M1.iter_merge_t3_on_P a3' _ a4'
  have w':(M2.flip.Vb.map (oL M2.flip.y):MN) =
    R (3*b3') 1+ofList (List.replicate b1' 1):=by
   change (M2.Vc.map (oL M2.y):MN)=_
   rw[w,e0];change (G.Qx.map (oL G.y):MN)=_
   rw[G.Jm,rA (3*b3') b1' 1];simp only[coe_nil,zA,cR]
  obtain ⟨o,c4,_,_⟩:=M2.flip.iter_merge_t3_on_P b3' _ w'
  have b5:fC o.y=b:=by
   change fC o.y+R (3*b3') 1=fC M2.y+R b3' 3 at c4
   have d8:fC M0.y=ofList (ofFn e)+R (3*a3') 1+{1}+R (a1'-1) 1 +
     R (3*b3') 1+R b1' 1:=by
    change fC G.y=_
    rw[G.Qy];simp only[coe_nil,aZ]
    have e4:R (3*a3'+a1') 1 =
      R (3*a3') 1+{1}+R (a1'-1) 1:=by
     rw[show ({1}:MN)=R 1 1 from rfl,<- rA,<- rA];congr 1;omega
    rw[e4,rA (3*b3') b1' 1];abel
   have b6:fC o.y+({1,2,2,2}+R (3*a3') 1+R (3*b3') 1) =
     b+({1,2,2,2}+R (3*a3') 1+R (3*b3') 1):=by
    calc fC o.y+({1,2,2,2}+R (3*a3') 1+R (3*b3') 1)
     = (fC o.y+R (3*b3') 1)+{1,2,2,2}+R (3*a3') 1:=by abel
     _= (fC M2.y+R b3' 3)+{1,2,2,2}+R (3*a3') 1:=by rw[c4]
     _= (fC M2.y+R (3*a3') 1)+{1,2,2,2}+R b3' 3:=by abel
     _= (fC M1.y+R a3' 3)+{1,2,2,2}+R b3' 3:=by rw[d6]
     _= (fC M1.y+{1,2,2,2})+(R a3' 3+R b3' 3):=by abel
     _= (fC M0.y+{3,4})+R t3 3:=by rw[d7,<- rA,d9]
     _= (ofList (ofFn e)+{3,4}+R t3 3+(R (a1'-1) 1+R b1' 1)) +
        ({1}+R (3*a3') 1+R (3*b3') 1):=by rw[d8];abel
     _= (ofList (ofFn e)+{3,4}+R t3 3+R r1_orig 1) +
        ({1}+R (3*a3') 1+R (3*b3') 1):=by rw[<- rA,show a1'-1+b1'=r1_orig from by omega]
     _= (b+R 3 2)+({1}+R (3*a3') 1+R (3*b3') 1):=by rw[<- c9]
     _= _:=by rw[d1];abel
   exact aC b6
  have r:=o.flip.toR;change Rlz (pa+qa) {pa,qa} (fC o.y) c at r;rw[b5] at r;exact r
 by_cases b8:1<=a1
 · exact c0 G2 a8 b8 a9 b4
 ·
  have b7:1<=b1:=by omega
  have s:=c0 G2.flip (by rw[<- a8];abel) b7 (by omega) (by omega);rw[aCm q p,pair_comm q p] at s;exact s
lemma Z120 {l p q t3 x:ℕ} {b c:MN} (r:Bool) (m3:5<=x) (hℓ:0< l) (hℓ_ge:(if r then 5 else 4)<=l) (hℓq:l< q) (h3:q<=p) (W0 w:Fin l->ℕ) (k8:∀ k,2<=W0 k) (j7:∀ k,2<=w k) (b2:∀ k:Fin l,k.1< (if r then 5 else 4)->W0 k=if !r/\k.1=2 then x-3 else 2) (h0:∀ k:Fin l,w ⟨0,hℓ⟩<=w k) (o a8:List ℕ) (e9:∀ u∈o,1<=u) (e8:∀ u∈a8,1<=u) (g4:(∑ k,W0 k)+(3*t3+3)=p+q) (e1:(∑ k,w k)+o.sum+a8.sum=p+q) (f6:l+(3*t3+3)+l+o.length+a8.length=p+q) (e2:o.sum<=p-l) (e3:p-l<=o.sum+∑ k,(w k-2)) (k1:ofList (ofFn w)+ofList o+ofList a8=c) (g5:b+(if r then R 5 2 else R 3 2+{x-3})=ofList (ofFn W0)+(if r then ({3,4}:MN) else {x})+R (2+t3) 3):Rlz (p+q) {p,q} b c:=by
 have hℓ4:4<=l:=by clear*- hℓ_ge;split_ifs at hℓ_ge <;> omega
 let d2:=if r then 3 else 2;let e:MN:=if r then R 3 2 else {x-3}+{2}
 have d7:R 2 2+e =
   (if r then R 5 2 else R 3 2+{x-3}):=by
  cases r <;> dsimp[e]
  · simp only[<- singleton_add];abel
  · exact (rA 2 3 2).symm
 have a5:∀(k:Fin l),k.1< 2->W0 k=2:=λ k hk=>by have h:=b2 k (by clear*- hk;split_ifs <;> omega);rw[if_neg (by clear*- hk;omega)] at h;exact h
 have c4:∀(f:Fin l->ℕ),(∀ k,f k=W0 k) ->
   (((fSl l 2 d2 (by clear*- hℓ_ge;dsimp[d2];split_ifs at hℓ_ge ⊢ <;> omega)).map f:List ℕ):MN)=e:=by
  intro f hf;cases r <;> dsimp[d2,e]
  ·
   have k0:fSl l 2 2 (by clear*- hℓ4;omega)=[⟨2,by clear*- hℓ4;omega⟩,⟨3,by clear*- hℓ4;omega⟩]:=by
    simp[fSl,List.finRange_succ]
   rw[k0,List.map_cons,List.map_cons,map_nil,Z96,Z96,coe_nil,aZ,
     hf,hf,b2 ⟨2,_⟩ (by simp),b2 ⟨3,_⟩ (by simp)]
   simp
  ·
    exact fSlC (λ k m9 m6=>by
    rw[hf,b2 k (by simp;clear*- m6;omega)];simp)
 have c5:∀ {d pa qa:ℕ} (M:MS d pa qa c) (a3:ℕ) (rem:List ℕ),(M.Vb.map (oL M.y):MN) =
    e+R (3*a3+1) 1+ofList rem ->
   ∃ M':MS d pa qa c,fC M'.y+e+R (3*a3+1) 1 =
     fC M.y+(if r then ({3,4}:MN) else {x})+R a3 3 /\
    M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
  intro d pa qa M a3 rem f1;dsimp only[e] at f1 ⊢;cases r
  ·
   simp only[bFt,↓reduceIte] at f1 ⊢
   have a7:(M.Vb.map (oL M.y):MN) =
     {x-3}+{2}+{1}+ofList (List.replicate (3*a3) 1 ++ rem):=by
    rw[f1];simp only[Z97,cR];rw[rA (3*a3) 1 1,show R 1 1={1} from rfl];abel
   obtain ⟨M1,s,a7',v⟩:=M.eo1P x m3 _ a7
   have g1:(M1.Vb.map (oL M1.y):MN) =
     R (3*a3) 1+ofList (x :: rem):=by
    rw[a7',Z96,Z97,cR];abel
   obtain ⟨M2,a6,_,c1⟩:=M1.iter_merge_t3_on_P a3 _ g1;refine ⟨M2,?_,by rw[c1,v]⟩
   have k9:({x-3,2,1}:MN)=({x-3}+{2})+{1}:=by simp only[iC,<- singleton_add];abel
   rw[k9] at s;rw[rA (3*a3) 1 1,show R 1 1={1} from rfl]
   calc fC M2.y+({x-3}+{2})+(R (3*a3) 1+{1})
    = (fC M2.y+R (3*a3) 1)+({x-3}+{2})+{1}:=by abel
    _= (fC M1.y+R a3 3)+({x-3}+{2})+{1}:=by rw[a6]
    _= (fC M1.y+(({x-3}+{2})+{1}))+R a3 3:=by abel
    _= (fC M.y+{x})+R a3 3:=by rw[s]
  ·
   simp only[↓reduceIte] at f1 ⊢
   have a7:(M.Vb.map (oL M.y):MN) =
     {1}+R 3 2+ofList (List.replicate (3*a3) 1 ++ rem):=by
    rw[f1];simp only[Z97,cR];rw[rA (3*a3) 1 1,show R 1 1={1} from rfl];abel
   obtain ⟨M1,s,a7',v⟩:=M.e43P _ a7
   have g1:(M1.Vb.map (oL M1.y):MN) =
     R (3*a3) 1+ofList (3 :: 4 :: rem):=by
    rw[a7',Z96,Z96,Z97,cR];abel
   obtain ⟨M2,a6,_,c1⟩:=M1.iter_merge_t3_on_P a3 _ g1;refine ⟨M2,?_,by rw[c1,v]⟩
   have k5:({1,2,2,2}:MN)=R 3 2+{1}:=by decide
   rw[k5] at s;rw[rA (3*a3) 1 1,show R 1 1={1} from rfl]
   calc fC M2.y+R 3 2+(R (3*a3) 1+{1})
    = (fC M2.y+R (3*a3) 1)+R 3 2+{1}:=by abel
    _= (fC M1.y+R a3 3)+R 3 2+{1}:=by rw[a6]
    _= (fC M1.y+(R 3 2+{1}))+R a3 3:=by abel
    _= (fC M.y+{3,4})+R a3 3:=by rw[s]
 have e5:=Z112 e9 e8 k1
 have f2:4*(w ⟨0,hℓ⟩ - 2)<=∑ k:Fin l,(w k-2):=by
  have m7:∀ k:Fin l,w ⟨0,hℓ⟩ - 2<=w k-2:=λ k=>Nat.sub_le_sub_right (h0 k) 2
  calc 4*(w ⟨0,hℓ⟩ - 2)<=l*(w ⟨0,hℓ⟩ - 2):=Nat.mul_le_mul_right _ hℓ4
   _= ∑ _k:Fin l,(w ⟨0,hℓ⟩ - 2):=by simp
   _<= ∑ k:Fin l,(w k-2):=sum_le_sum (λ k _=>m7 k)
 have c0:∀(L:List ℕ),(∀ u∈L,1<=u)->L.length<=L.sum:=by
  intro L hL;induction L with | nil=>simp | cons a t ih =>
   have ha:=hL a (by simp);have ht:=ih (λ u hu=>hL u (lCo a hu));simp;clear*- ha ht;omega
 let kP:=(p-l)-o.length;let kQ:=(3*t3+3)-kP
 obtain ⟨j8,m2,d5,g9,_⟩:=Z111 hℓ hℓq h3 W0 w k8 j7
  o a8 e9 e8 g4 e1 f6 e2 e3 true
 have f3:kP+kQ=2*1+3*t3+1:=by clear*- m2;dsimp[kP,kQ];omega
 obtain ⟨pP,a3,a1,pQ,b3,b1,f4,d1,b8,a4,a2⟩ :=
  Z104 f3 (Or.inr (Or.inl ⟨rfl,Or.inl le_rfl⟩))
 have d8:∀ {pa qa a3' b3' s1Pf s1Qf:ℕ} {BPf BQf:List ℕ}
   (G:GR l pa qa W0 w [] [] BPf BQf (2+3*a3'+1) (3*b3') s1Pf s1Qf),
   ofList (ofFn w)+ofList BPf+R s1Pf 1+ofList BQf+R s1Qf 1=c ->
   a3'+b3'=t3->Rlz (pa+qa) {pa,qa} b c:=by
  intro pa qa a3' b3' s1Pf s1Qf BPf BQf G d0 f9;let e0:=fSl l 0 2 (by clear*- hℓ4;omega);let d9:=fSl l 2 d2 (by clear*- hℓ_ge;dsimp[d2];split_ifs at hℓ_ge ⊢ <;> omega)
  have f5:(e0 ++ d9).Nodup:=nodup_append.mpr
   ⟨fSlN _ _ _ _,fSlN _ _ _ _,λ a ha b hb f0=>by
    have h1:=fSlM ha;have h2:=fSlM hb;rw[f0] at h1;clear*- h1 h2;omega⟩
  let M0:=MS.ofGluing hℓ G d0 (e0 ++ d9) [] f5 nodup_nil (by simp);let c3:List ℕ:=if r then List.replicate 3 2 else [x-3,2]
  have d3:(c3:MN)=e:=by
   cases r <;> simp[c3,e,Z96]
  have g2:(M0.Vb.map (oL M0.y):MN) =
    R 2 2+R 3 1 +
     ofList (c3 ++ List.replicate (3*a3') 1):=by
   change (((e0 ++ d9).map G.wP ++ G.Qw).map (oL G.y):MN)=_
   rw[map_append,map_append,map_append,map_map,map_map,Z97,Z97,G.Jk,coe_nil,zA]
   have m5:((e0.map (oL G.y ∘ G.wP)):MN)=R 2 2 :=
    fSlC (λ k _ hk=>by simp[G.Qb k];exact a5 k (by clear*- hk;omega))
   have m4:((d9.map (oL G.y ∘ G.wP)):MN)=e :=
    c4 _ (λ k=>G.Qb k)
   rw[m5,m4,show 2+3*a3'+1=3+3*a3' from by clear*-;omega,rA 3 (3*a3') 1]
   simp only[Z97,d3,cR];abel
  obtain ⟨M1,s,a7,v⟩:=M0.im33e1 1 _ g2
  have a7':(M1.Vb.map (oL M1.y):MN) =
    e+R (3*a3'+1) 1+ofList [3,3]:=by
   rw[a7,rA (3*a3') 1 1,show R 1 1={1} from rfl,
     show R 2 3=({3}+{3}:MN) from by decide]
   simp only[Z96,Z97,d3,coe_nil,cR,aZ];abel
  obtain ⟨M2,a6,c1⟩:=c5 M1 a3' [3,3] a7'
  have c1':(M2.flip.Vb.map (oL M2.flip.y):MN) =
    R (3*b3') 1+ofList []:=by
   change (M2.Vc.map (oL M2.y):MN)=_
   rw[c1,v];change (G.Qx.map (oL G.y):MN)=_
   rw[G.Jm];simp
  obtain ⟨d6,h8,_,_⟩:=M2.flip.iter_merge_t3_on_P b3' [] c1'
  have c6:fC d6.y=b:=by
   change fC d6.y+R (3*b3') 1=fC M2.y+R b3' 3 at h8
   have f7:fC M0.y=ofList (ofFn W0) +
     R 2 1+R (3*a3'+1) 1+R (3*b3') 1:=by
    change fC G.y=_;rw[G.Qy];simp only[coe_nil,aZ];rw[show 2+3*a3'+1=2+(3*a3'+1) from by clear*-;omega,rA 2 (3*a3'+1) 1];abel
   have c7:fC d6.y+(R 2 2+e+R 2 1+R (3*a3'+1) 1+R (3*b3') 1) =
     b+(R 2 2+e +
     R 2 1+R (3*a3'+1) 1+R (3*b3') 1):=by
    calc fC d6.y+(R 2 2+e+R 2 1+R (3*a3'+1) 1+R (3*b3') 1)
     = (fC d6.y+R (3*b3') 1)+R 2 2 +
        e+R 2 1+R (3*a3'+1) 1:=by abel
     _= (fC M2.y+R b3' 3)+R 2 2 +
        e+R 2 1+R (3*a3'+1) 1:=by rw[h8]
     _= (fC M2.y+e+R (3*a3'+1) 1) +
        R 2 2+R 2 1+R b3' 3:=by abel
     _= (fC M1.y+(if r then ({3,4}:MN) else {x})+R a3' 3) +
        R 2 2+R 2 1+R b3' 3:=by rw[a6]
     _= (fC M1.y+R 2 2+R 2 1) +
        (if r then ({3,4}:MN) else {x})+(R a3' 3+R b3' 3):=by abel
     _= (fC M0.y+R 2 3) +
        (if r then ({3,4}:MN) else {x})+R t3 3:=by
         rw[show R (2*1) 2=R 2 2 from rfl,
           show R (2*1) 1=R 2 1 from rfl,
           show R (2*1) 3=R 2 3 from rfl] at s
         rw[s,<- rA,f9]
     _= (ofList (ofFn W0)+(if r then ({3,4}:MN) else {x})+(R 2 3+R t3 3)) +
        (R 2 1+R (3*a3'+1) 1+R (3*b3') 1):=by rw[f7];abel
     _= (b+(R 2 2+e)) +
        (R 2 1+R (3*a3'+1) 1+R (3*b3') 1):=by rw[<- rA 2 t3 3,d7,<- g5]
     _= _:=by abel
   exact aC c7
  have b6:=d6.flip.toR;change Rlz (pa+qa) {pa,qa} (fC d6.y) c at b6;rw[c6] at b6;exact b6
 have h7:∀ {pa qa a3' b3' s1Pf s1Qf:ℕ} {BPf BQf:List ℕ}
   (G:GR l pa qa W0 w [] [] BPf BQf (2+3*a3') (3*b3'+1) s1Pf s1Qf),
   ofList (ofFn w)+ofList BPf+R s1Pf 1+ofList BQf+R s1Qf 1=c ->
   a3'+b3'=t3 ->
   (a3'=0->∃ u0 u1:Fin l,u0.1< 2/\u1.1< 2/\u0≠u1/\(G.y*G.z) (G.wP u0)=G.wP u1) ->
   Rlz (pa+qa) {pa,qa} b c:=by
  intro pa qa a3' b3' s1Pf s1Qf BPf BQf G d0 f9 g7;let b4:=fSl l 2 d2 (by clear*- hℓ_ge;dsimp[d2];split_ifs at hℓ_ge ⊢ <;> omega)
  have c2:∀ {M0 M1 M2f:MS G.d pa qa c},fC M0.y=ofList (ofFn W0)+R (2+3*a3') 1+R (3*b3'+1) 1->fC M1.y+R 2 2+R (2+3*a3') 1 =
     fC M0.y+R (2+a3') 3 ->
    fC M2f.y+e+R (3*b3'+1) 1 =
     fC M1.y+(if r then ({3,4}:MN) else {x})+R b3' 3 ->
    Rlz (pa+qa) {pa,qa} b c:=by
   intro M0 M1 M2f f7 s a6
   have c6:fC M2f.y=b:=by
    have c7:fC M2f.y+(R 2 2+e+R (2+3*a3') 1+R (3*b3'+1) 1) =
      b+(R 2 2+e +
      R (2+3*a3') 1+R (3*b3'+1) 1):=by
     calc fC M2f.y+(R 2 2+e+R (2+3*a3') 1+R (3*b3'+1) 1)
      = (fC M2f.y+e+R (3*b3'+1) 1) +
         R 2 2+R (2+3*a3') 1:=by abel
      _= (fC M1.y+(if r then ({3,4}:MN) else {x})+R b3' 3) +
         R 2 2+R (2+3*a3') 1:=by rw[a6]
      _= (fC M1.y+R 2 2+R (2+3*a3') 1) +
         (if r then ({3,4}:MN) else {x})+R b3' 3:=by abel
      _= (fC M0.y+R (2+a3') 3) +
         (if r then ({3,4}:MN) else {x})+R b3' 3:=by rw[s]
      _= (ofList (ofFn W0)+(if r then ({3,4}:MN) else {x})+(R (2+a3') 3+R b3' 3)) +
         (R (2+3*a3') 1+R (3*b3'+1) 1):=by rw[f7];abel
      _= (b+(R 2 2+e)) +
         (R (2+3*a3') 1+R (3*b3'+1) 1):=by rw[<- rA,show 2+a3'+b3'=2+t3 from by clear*- f9;omega,d7,<- g5]
      _= _:=by abel
    exact aC c7
   have b6:=M2f.toR;rw[c6] at b6;exact b6
  by_cases g6:a3'=0
  ·
   obtain ⟨u0,u1,k7,k6,m0,h9⟩:=g7 g6;let a9:List (Fin l):=[u0,u1];have m1:a9.Nodup:=by simp[a9,m0]
   have e4:∀ i∈a9,∀ j∈b4,i≠j:=λ i hi j hj f0=>by
    have hj':=fSlM hj;rw[<- f0] at hj';simp only[a9,lC,not_mem_nil,or_false] at hi;rcases hi with rfl | rfl
    · clear*- k7 hj';omega
    · clear*- k6 hj';omega
   let M0:=MS.ofGluing hℓ G d0 a9 b4 m1 (fSlN _ _ _ _) e4;have j0:M0.Vb=G.wP u0 :: G.wP u1 :: G.Qw:=rfl
   have j9:(G.Qw.map (oL M0.y):MN) =
     R (2*(1-1)) 2+R (2*1+3*a3'+0) 1+ofList []:=by
    change (G.Qw.map (oL G.y):MN)=_
    rw[G.Jk];simp
   obtain ⟨M1,s,v⟩:=M0.exec_33_t3_adj_on_P 1 a3' 0 le_rfl (G.wP u0) (G.wP u1) G.Qw []
    j0 h9 (by change oL G.y _=2;rw[G.Qb];exact a5 u0 k7)
    (by change oL G.y _=2;rw[G.Qb];exact a5 u1 k6) j9
   have v':(M1.flip.Vb.map (oL M1.flip.y):MN) =
     e+R (3*b3'+1) 1+ofList []:=by
    change (M1.Vc.map (oL M1.y):MN)=_;rw[v];change ((b4.map G.wQ ++ G.Qx).map (oL G.y):MN)=_
    rw[map_append,map_map,Z97,G.Jm,coe_nil,zA,aZ]
    have hm:((b4.map (oL G.y ∘ G.wQ)):MN)=e :=
     c4 _ (λ k=>by simp only[Function.comp_apply,<- oLsc (G.V0 k),G.Qb k])
    rw[hm]
   obtain ⟨M2f,a6,_⟩:=c5 M1.flip b3' [] v'
   exact c2 (M0:=M0) (M1:=M1) (M2f:=M2f.flip)
    (by change fC G.y=_;rw[G.Qy];simp only[coe_nil,aZ])
    (by simpa using s) a6
  ·
   let a9:=fSl l 0 2 (by clear*- hℓ4;omega);have e4:∀ i∈a9,∀ j∈b4,i≠j:=λ i hi j hj f0=>by have h1:=fSlM hi;have h2:=fSlM hj;rw[f0] at h1;clear*- h1 h2;omega
   let M0:=MS.ofGluing hℓ G d0 a9 b4 (fSlN _ _ _ _) (fSlN _ _ _ _) e4
   have g2:(M0.Vb.map (oL M0.y):MN) =
     R 2 2+R (2*1+3*a3'+0) 1+ofList []:=by
    change ((a9.map G.wP ++ G.Qw).map (oL G.y):MN)=_
    rw[map_append,map_map,Z97,G.Jk,coe_nil,zA,aZ]
    have hm:((a9.map (oL G.y ∘ G.wP)):MN)=R 2 2 :=
     fSlC (λ k _ hk=>by simp[G.Qb k];exact a5 k (by clear*- hk;omega))
    rw[hm,mul_one,aZ]
   obtain ⟨M1,s,v⟩:=M0.exec_33_t3_no_adj_on_P 1 a3' 0 2 [] le_rfl g2 (Or.inr (Or.inr (by clear*- g6;omega)))
   have v':(M1.flip.Vb.map (oL M1.flip.y):MN) =
     e+R (3*b3'+1) 1+ofList []:=by
    change (M1.Vc.map (oL M1.y):MN)=_;rw[v];change ((b4.map G.wQ ++ G.Qx).map (oL G.y):MN)=_
    rw[map_append,map_map,Z97,G.Jm,coe_nil,zA,aZ]
    have hm:((b4.map (oL G.y ∘ G.wQ)):MN)=e :=
     c4 _ (λ k=>by simp only[Function.comp_apply,<- oLsc (G.V0 k),G.Qb k])
    rw[hm]
   obtain ⟨M2f,a6,_⟩:=c5 M1.flip b3' [] v'
   exact c2 (M0:=M0) (M1:=M1) (M2f:=M2f.flip)
    (by change fC G.y=_;rw[G.Qy];simp only[coe_nil,aZ])
    (by simpa using s) a6
 by_cases d4:pP=1
 ·
  have h5:pQ=0:=by clear*- d4 f4;omega
  by_cases b9:a1=1
  ·
   have e6:b1=0:=by clear*- b9 b8;omega
   have c9:(p-l)-o.length=2+3*a3+1:=by clear*- a4 d4 b9;dsimp[kP] at a4;omega
   have c8:(3*t3+3)-((p-l)-o.length)=3*b3:=by clear*- a2 h5 e6;dsimp[kP,kQ] at a2;omega
   exact d8 (Z110 (λ _=>True) rfl rfl c9 c8 ⟨j8,trivial⟩).choose e5 d1
  ·
   have e7:a1=0:=by clear*- b9 b8;omega
   have b7:b1=1:=by clear*- b9 b8;omega
   have c9:(p-l)-o.length=2+3*a3:=by clear*- a4 d4 e7;dsimp[kP] at a4;omega
   have c8:(3*t3+3)-((p-l)-o.length)=3*b3+1:=by clear*- a2 h5 b7;dsimp[kP,kQ] at a2;omega
   obtain ⟨G',k3'⟩:=Z110
    (λ G=>a3=0->(G.y*G.z) (G.wP ⟨0,hℓ⟩)=G.wP ⟨1,by clear*- hℓ4;omega⟩) rfl rfl c9 c8
    ⟨j8,λ g0=>by
     have j3:p-l-o.sum<=2:=by have j6:=c0 o e9;clear*- j6 d5 c9 g0 e2;omega
     have j2:w ⟨0,hℓ⟩ - 2<=(∑ k:Fin l,(w k-2))-(p-l-o.sum):=by clear*- f2 j3;omega
     exact g9 rfl (by clear*- hℓ4;omega) j2 (a5 ⟨1,by clear*- hℓ4;omega⟩ (by simp))⟩
   exact h7 G' e5 d1 (λ g0=>⟨⟨0,hℓ⟩,⟨1,by clear*- hℓ4;omega⟩,by simp,by simp,by simp[Fin.ext_iff],k3' g0⟩)
 ·
  have h6:pP=0:=by clear*- d4 f4;omega
  have h4:pQ=1:=by clear*- d4 f4;omega
  by_cases b7:b1=1
  ·
   have e7:a1=0:=by clear*- b7 b8;omega
   have c9:(p-l)-o.length=3*a3:=by clear*- a4 h6 e7;dsimp[kP] at a4;omega
   have c8:(3*t3+3)-((p-l)-o.length)=2+3*b3+1:=by clear*- a2 h4 b7;dsimp[kP,kQ] at a2;omega
   have b5:=d8 (Z110 (λ _=>True) rfl rfl c9 c8 ⟨j8,trivial⟩).choose.flip
    (by rw[<- e5];abel) (by clear*- d1;omega)
   rw[aCm q p,pair_comm q p] at b5;exact b5
  ·
   have e6:b1=0:=by clear*- b7 b8;omega
   have b9:a1=1:=by clear*- b7 b8;omega
   obtain ⟨m8,_,_,_,g8⟩:=Z111 hℓ hℓq h3 W0 w k8 j7
    o a8 e9 e8 g4 e1 f6 e2 e3 false
   have c9:(p-l)-o.length=3*a3+1:=by clear*- a4 h6 b9;dsimp[kP] at a4;omega
   have c8:(3*t3+3)-((p-l)-o.length)=2+3*b3:=by clear*- a2 h4 e6;dsimp[kP,kQ] at a2;omega
   obtain ⟨G',k2'⟩:=Z110
    (λ G=>b3=0->(G.y*G.z) (G.wQ ⟨1,by clear*- hℓ4;omega⟩)=G.wQ ⟨0,hℓ⟩) rfl rfl c9 c8
    ⟨m8,λ f8=>by
     have j1:(∑ k:Fin l,(w k-2))-(p-l-o.sum)<=2:=by
      have j5:=c0 a8 e8;have k4:(∑ k:Fin l,(w k-2))+2*l=∑ k:Fin l,w k:=by have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (j7 k));rw[sD] at h1;simpa[fSn,sM,mC] using h1
      clear*- hℓq h3 f6 d5 c8 f8 k4 e1 j5 e2 e3;omega
     have j4:w ⟨0,hℓ⟩ - 2<=p-l-o.sum:=by
      have g3:p-l-o.sum<=∑ k:Fin l,(w k-2):=by clear*- e3;omega
      clear*- f2 j1 g3;omega
     exact g8 rfl (by clear*- hℓ4;omega) j4 (a5 ⟨0,hℓ⟩ (by simp))⟩
   have b5:=h7 G'.flip (by rw[<- e5];abel) (by clear*- d1;omega)
    (λ f8=>⟨⟨1,by clear*- hℓ4;omega⟩,⟨0,hℓ⟩,by simp,by simp,by simp[Fin.ext_iff],k2' f8⟩)
   rw[aCm q p,pair_comm q p] at b5;exact b5
lemma Z121 {l p q p33 t2 t3 r1:ℕ} {b c:MN}
  (hℓ:0< l) (hℓq:l< q) (c8:q<=p)
  (hp33_ℓ:2*p33<=l) (a9:1<=p33->2<=t2)
  (e B0:Fin l->ℕ) (d6:∀ k,2<=e k) (c9:∀ k,2<=B0 k)
  (b6:∀ k:Fin l,k.1< 2*p33->3<=e k)
  (b7:t2<=∑ k:Fin l,((e k-(if k.1< 2*p33 then 3 else 2)) / 2))
  (i j:List ℕ) (w:∀ u∈i,1<=u) (v:∀ u∈j,1<=u)
  (c3:(∑ k,e k)+3*t3+r1=p+q)
  (a4:(∑ k,B0 k)+i.sum+j.sum=p+q)
  (b8:l+(2*(p33+t2)+3*t3+r1)+l+i.length+j.length=p+q)
  (d1:i.sum<=p-l) (c0:p-l<=i.sum+∑ k,(B0 k-2))
  (c5:ofList (ofFn B0)+ofList i+ofList j=c)
  (c7:ofList (ofFn e)+R t3 3+R r1 1=b)
  (c4:let kP:=(p-l)-i.length;
      let kQ:=(2*(p33+t2)+3*t3+r1)-kP;
      2<=r1\/(r1=1/\(1<=p33+t2\/t3=0)) \/
      (r1=1/\p33+t2=0/\(kP%3=0\/kP%3=1)) \/
      (r1=0/\t3=0/\kP%2=0) \/
      (r1=0/\1<=p33+t2/\t3=1/\2<=kP/\2<=kQ)) :
  Rlz (p+q) {p,q} b c:=by
 have d2:=Z113 hℓq c8 c9 w v a4 b8 c0;obtain ⟨d8,a3,a1,d7,b3,b1,s,a5,a6,b9,_⟩:=Z104 d2 c4
 obtain ⟨pP,pQ,a2,b2,d0,c2,_,s',a8,a7⟩ :=
  Z116 (a3:=a3) (a1:=a1) (b3:=b3) (b1:=b1) a9 s
 have b7':t2<=∑ k:Fin l,((e k-(if 0<=k.1/\k.1< 0+2*p33 then 3 else 2)) / 2):=by simpa only [nZ,true_and,zA] using b7
 obtain ⟨G4⟩:=Z117 hℓ hℓq c8 (by clear*- hp33_ℓ;omega) e B0 d6 c9
  (λ k _ h=>b6 k (by clear*- h;omega)) b7'
  i j w v (by clear*- c3;omega) a4 (by clear*- b8;omega) d1 c0
  d0 s' (show (3*a3+a1)+(3*b3+b1)=3*t3+r1 by clear*- a5 a6;omega)
  (by clear*- b9 c2;omega)
  (λ h1=>by have h':=a8 h1;clear*- h';omega)
  (λ h1=>by have h':=a7 h1;clear*- h';omega)
 have c6:=Z112 w v c5;let M0:=MS.ofGluing hℓ G4 c6 [] [] nodup_nil nodup_nil (by simp)
 have d5:(M0.Vb.map (oL M0.y):MN) =
   R (3*a3) 1+ofList (List.replicate a1 1):=by
  change (G4.Qw.map (oL G4.y):MN)=_
  rw[G4.Jk,rA (3*a3) a1 1];simp only[coe_nil,zA,cR]
 obtain ⟨M1,d3,_,t⟩:=M0.iter_merge_t3_on_P a3 _ d5
 have t':(M1.flip.Vb.map (oL M1.flip.y):MN) =
   R (3*b3) 1+ofList (List.replicate b1 1):=by
  change (M1.Vc.map (oL M1.y):MN)=_
  rw[t];change (G4.Qx.map (oL G4.y):MN)=_
  rw[G4.Jm,rA (3*b3) b1 1];simp only[coe_nil,zA,cR]
 obtain ⟨o,c1,_,_⟩:=M1.flip.iter_merge_t3_on_P b3 _ t'
 have b4:fC o.y=b:=by
  change fC o.y+R (3*b3) 1=fC M1.y+R b3 3 at c1
  have d4:fC M0.y=ofList (ofFn e)+R (3*a3) 1+R a1 1 +
    R (3*b3) 1+R b1 1:=by
   change fC G4.y=_;rw[G4.Qy];rw[rA (3*a3) a1 1,rA (3*b3) b1 1];simp only[coe_nil,aZ];abel
  have b5:fC o.y+(R (3*a3) 1+R (3*b3) 1) =
    b+(R (3*a3) 1+R (3*b3) 1):=by
   calc fC o.y+(R (3*a3) 1+R (3*b3) 1)
    = (fC o.y+R (3*b3) 1)+R (3*a3) 1:=by abel
    _= (fC M1.y+R b3 3)+R (3*a3) 1:=by rw[c1]
    _= (fC M1.y+R (3*a3) 1)+R b3 3:=by abel
    _= (fC M0.y+R a3 3)+R b3 3:=by rw[d3]
    _= (ofList (ofFn e)+(R a3 3+R b3 3)+(R a1 1+R b1 1)) +
       (R (3*a3) 1+R (3*b3) 1):=by rw[d4];abel
    _= b+(R (3*a3) 1+R (3*b3) 1):=by rw[<- rA,a5,<- rA,a6,c7]
  exact aC b5
 have r:=o.flip.toR;change Rlz (p+q) {p,q} (fC o.y) c at r;rw[b4] at r;exact r
lemma Z122 {l p q m t2' my x_odd:ℕ} {b c:MN} (c5:2+2*m<=l) (hℓq:l< q) (c3:q<=p) (_hmy:2<=my) (d0:5<=x_odd) (e u:Fin l->ℕ) (d1:∀ k,2<=e k) (c4:∀ k,2<=u k) (c1:e ⟨0,by omega⟩=x_odd-3) (c0:e ⟨1,by omega⟩=2) (b9:∀ k:Fin l,2<=k.1->k.1< 2+2*m->3<=e k) (ht2':t2'<=∑ k:Fin l,((e k-(if 2<=k.1/\k.1< 2+2*m then 3 else 2)) / 2)) (b5:(∑ k,e k)+(2*my+1)+1=p+q) (w:(∑ k,u k)=p+q) (a8:l+(2*(m+t2')+(2*my+1)+1)+l=p+q) (a5:(p-l)%2=1) (a9:2*my+1<=p-l) (b6:ofList (ofFn u)=c) (b8:b+{x_odd-3,2}=ofList (ofFn e)+{x_odd}+{2*my+1}):Rlz (p+q) {p,q} b c:=by
 have hℓ:0< l:=by clear*- c5;omega
 have c2:(∑ k:Fin l,(u k-2))+2*l=∑ k:Fin l,u k:=by
  have h1:∑ k:Fin l,((u k-2)+2)=∑ k:Fin l,u k :=
   fCg rfl (λ k _=>by have:=c4 k;omega)
  rw[sD] at h1;simpa[fSn,sM,mC] using h1
 let i:=(p-l-(2*my+1)) / 2;let r:=(q-l-1) / 2;have h1:i+r=m+t2'/\p-l=(2*my+1)+2*i:=by clear*- hℓq c3 a8 a5 a9;dsimp[i,r];omega
 let pP:=min m i;let pQ:=m-pP;let a2:=i-pP;let b2:=r-pQ;have o:pP+pQ=m/\a2+b2=t2'/\p-l=2*(pP+a2)+(2*my+1):=by clear*- h1;dsimp[pP,pQ,a2,b2];omega
 obtain ⟨G4⟩:=Z117 (rRemP:=2*my+1) (rRemQ:=1) hℓ hℓq c3 c5 e u d1 c4 b9 ht2'
  [] [] (by simp) (by simp) (by clear*- b5;omega) (by simpa using w)
  (by simp;clear*- a8;omega) (by simp) (by simp;clear*- c2 w hℓq;omega)
  o.1 o.2.1 rfl (by simp;exact o.2.2) (λ _=>by clear*-;omega) (λ _=>by clear*-;omega)
 simp only[filter_nil,count_nil] at G4
 have b7:ofList (ofFn u)+ofList ([]:List ℕ) +
   R 0 1+ofList ([]:List ℕ)+R 0 1=c:=by
  simpa using b6
 let j:List (Fin l):=[⟨0,by omega⟩,⟨1,by omega⟩]
 have c6:j.Nodup:=by simp[j,Fin.ext_iff]
 let M0:=MS.ofGluing hℓ G4 b7 [] j nodup_nil c6 (by simp)
 have c9:(M0.Vb.map (oL M0.y):MN) =
   {1}+R (2*my) 1+ofList []:=by
  change (G4.Qw.map (oL G4.y):MN)=_
  rw[G4.Jk,rA (2*my) 1 1,show R 1 1={1} from rfl];simp only[coe_nil,zA,aZ];abel
 obtain ⟨M1,c7,_,v⟩:=M0.iter_add_twos_single_on_P my 1 [] c9
 have v':(M1.flip.Vb.map (oL M1.flip.y):MN) =
   {x_odd-3}+{2}+{1}+ofList []:=by
  change (M1.Vc.map (oL M1.y):MN)=_;rw[v];change ((j.map G4.wQ ++ G4.Qx).map (oL G4.y):MN)=_
  rw[map_append,map_map,Z97,G4.Jm];simp only[j,List.map_cons,map_nil,Function.comp_apply,<- oLsc (G4.V0 _),G4.Qb,c1,c0,coe_nil,zA,aZ,Z96];rw[show R 1 1={1} from rfl]
 obtain ⟨s,b4,_,_⟩:=M1.flip.eo1P x_odd d0 [] v'
 have a6:fC s.y=b:=by
  change fC s.y+{x_odd-3,2,1}=fC M1.y+{x_odd} at b4
  have c8:fC M0.y=ofList (ofFn e) +
    ({1}+R (2*my) 1)+{1}:=by
   change fC G4.y=_;rw[G4.Qy];rw[rA (2*my) 1 1,show R 1 1={1} from rfl];simp only[coe_nil,aZ];abel
  have a4:({x_odd-3,2,1}:MN)={x_odd-3,2}+{1}:=by simp only[iC,<- singleton_add];abel
  have a7:fC s.y+({x_odd-3,2,1}+({1}+R (2*my) 1)) =
    b+({x_odd-3,2,1}+({1}+R (2*my) 1)):=by
   calc fC s.y+({x_odd-3,2,1}+({1}+R (2*my) 1))
    = (fC s.y+{x_odd-3,2,1})+({1}+R (2*my) 1):=by abel
    _= (fC M1.y+{x_odd})+({1}+R (2*my) 1):=by rw[b4]
    _= (fC M1.y+{1}+R (2*my) 1)+{x_odd}:=by abel
    _= (fC M0.y+{1+2*my})+{x_odd}:=by rw[c7]
    _= (ofList (ofFn e)+{x_odd}+{2*my+1}) +
      ({1}+({1}+R (2*my) 1)):=by rw[c8,show 1+2*my=2*my+1 from by omega];abel
    _= (b+{x_odd-3,2})+({1}+({1}+R (2*my) 1)):=by rw[<- b8]
    _= _:=by rw[a4];abel
  exact aC a7
 have t:=s.flip.toR;change Rlz (p+q) {p,q} (fC s.y) c at t;rw[a6] at t;exact t
lemma MS.ia1pP {d p q:ℕ} {cm:MN}:∀(e:List (ℕ × ℕ)) (M:MS d p q cm) (t:List ℕ),(M.Vb.map (oL M.y):MN)=ofList (e.map Prod.fst)+ofList (e.map Prod.snd)+R (2*e.length+1) 1+ofList t->∃ M':MS d p q cm,fC M'.y+ofList (e.map Prod.fst)+ofList (e.map Prod.snd)+R (2*e.length) 1=fC M.y+ofList (e.map (λ ab=>ab.1+1))+ofList (e.map (λ ab=>ab.2+1))/\(M'.Vb.map (oL M'.y):MN)=ofList (e.map (λ ab=>ab.1+1))+ofList (e.map (λ ab=>ab.2+1))+{1}+ofList t/\M'.Vc.map (oL M'.y)=M.Vc.map (oL M.y):=by
 intro e;induction e with
 | nil =>
  intro M t b4;exact ⟨M,by simp,by simpa[show R 1 1={1} from rfl] using b4,rfl⟩
 | cons ab rest ih =>
  intro M t b4;rcases ab with ⟨a0,b0⟩
  simp only[List.map_cons,length_cons] at b4 ⊢
  have hB:(M.Vb.map (oL M.y):MN) =
    ofList (a0 :: b0 :: 1 :: 1 :: 1 :: (rest.map Prod.fst ++ rest.map Prod.snd ++
     List.replicate (2*rest.length) 1 ++ t)):=by
   rw[b4,show 2*(rest.length+1)+1=3+2*rest.length from by omega,rA]
   simp only[Z96,Z97,cR];rw[show R 3 1=({1}+{1}+{1}:MN) from by decide];abel
  obtain ⟨M1,d5,_,j,d3⟩:=M.reorderLP _ hB;rcases i:M1.Vb with _ | ⟨x1,_ | ⟨x2,_ | ⟨y1,_ | ⟨y2,_ | ⟨y3,tail⟩⟩⟩⟩⟩
  · simp[i] at j
  · simp[i] at j
  · simp[i] at j
  · simp[i] at j
  · simp[i] at j
  ·
   rw[i] at j;simp only[List.map_cons,List.cons.injEq] at j;obtain ⟨c6,c5,e3,e2,e1,c4⟩:=j;have c7:=M1.Q0;rw[i] at c7;have a6:=pW.mp c7;have b2:=pW.mp a6.2;have c0:=pW.mp b2.2;have d6:=pW.mp c0.2;have o:∀ u v,¬ M1.y.SameCycle u v->u≠v:=λ u v h d9=>h (d9▸sR M1.y u);have s:(M1.y*M1.z).SameCycle M1.p0 x1:=M1.Qd x1 (by rw[i];simp)
   obtain ⟨u,v,ya,yb,yc,m1,m2,m3,a9,b9,d8,c9,c8,d7,c3,b8,b7⟩ :=
    Z101 (M1.y*M1.z)
     (s.symm.trans (M1.Qd x2 (by rw[i];simp)))
     (s.symm.trans (M1.Qd y1 (by rw[i];simp)))
     (s.symm.trans (M1.Qd y2 (by rw[i];simp)))
     (s.symm.trans (M1.Qd y3 (by rw[i];simp)))
     (o _ _ (a6.1 x2 (by simp))) (o _ _ (a6.1 y1 (by simp)))
     (o _ _ (a6.1 y2 (by simp))) (o _ _ (a6.1 y3 (by simp)))
     (o _ _ (b2.1 y1 (by simp))) (o _ _ (b2.1 y2 (by simp))) (o _ _ (b2.1 y3 (by simp)))
     (o _ _ (c0.1 y2 (by simp))) (o _ _ (c0.1 y3 (by simp))) (o _ _ (d6.1 y3 (by simp)))
   have a5:(u :: v :: ya :: yb :: yc :: tail).Perm M1.Vb:=by rw[i];simpa using (a9.append b9).append_right tail
   let M1':=M1.withPermLP (u :: v :: ya :: yb :: yc :: tail) a5;obtain ⟨M2,r,_,c1,d2,_⟩:=M1'.mch rfl d8 c9 c8 d7 c3 b8 b7;have a4:∀ w∈([ya,yb,yc]:List (Fin d)),oL M1.y w=1:=λ w hw=>by have:=b9.subset hw;simp only[lC,not_mem_nil,or_false] at this;rcases this with rfl | rfl | rfl <;> assumption
   have a8:=a4 ya (by simp);have a7:=a4 yb (by simp);have c2:=a4 yc (by simp)
   have a2:({oL M1.y u}+{oL M1.y v}:MN)={a0}+{b0} /\
     ({oL M1.y u+1}+{oL M1.y v+1}:MN)={a0+1}+{b0+1}:=by
    rcases List.perm_pair.mp a9 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw[c6,c5];exact ⟨rfl,rfl⟩
    · rw[c6,c5];exact ⟨by abel,by abel⟩
   have r':fC M2.y+({a0}+{b0}+R 2 1) =
     fC M.y+({a0+1}+{b0+1}):=by
    change fC M2.y+{oL M1.y u,oL M1.y v,oL M1.y ya,oL M1.y yb} =
     fC M1.y+{oL M1.y u+oL M1.y ya,oL M1.y v+oL M1.y yb} at r
    rw[a8,a7] at r
    have h4:({oL M1.y u,oL M1.y v,1,1}:MN) =
      ({oL M1.y u}+{oL M1.y v})+R 2 1:=by
     simp only[iC,<- singleton_add];rw[show R 2 1=({1}+{1}:MN) from by decide];abel
    have e0:({oL M1.y u+1,oL M1.y v+1}:MN) =
      {oL M1.y u+1}+{oL M1.y v+1}:=rfl
    rw[h4,e0,a2.1,a2.2,d5] at r;exact r
   have b6:(M2.Vb.map (oL M2.y):MN) =
     ofList (rest.map Prod.fst)+ofList (rest.map Prod.snd) +
      R (2*rest.length+1) 1+ofList ((a0+1) :: (b0+1) :: t):=by
    change M2.Vb.map (oL M2.y) =
     (oL M1.y u+oL M1.y ya) :: (oL M1.y v+oL M1.y yb) ::
      (yc :: tail).map (oL M1.y) at c1
    rw[c1,List.map_cons,a8,a7,c2,c4];simp only[Z96,Z97,cR];rw[rA (2*rest.length) 1 1,show R 1 1={1} from rfl,<- aA ({oL M1.y u+1}:MN),a2.2];abel
   obtain ⟨M3,d0,d4,d1⟩:=ih M2 ((a0+1) :: (b0+1) :: t) b6;refine ⟨M3,?_,?_,by rw[d1,d2];exact d3⟩
   ·
    rw[show 2*(rest.length+1)=2*rest.length+2 from by omega,rA,
      Z96,Z96,Z96,Z96]
    have b5:(fC M3.y+({a0}+ofList (rest.map Prod.fst))+({b0}+ofList (rest.map Prod.snd))+(R (2*rest.length) 1+R 2 1))+({a0+1}+{b0+1}) =
      (fC M.y+({a0+1}+ofList (rest.map (λ ab=>ab.1+1))) +
       ({b0+1}+ofList (rest.map (λ ab=>ab.2+1))))+({a0+1}+{b0+1}):=by
     calc (fC M3.y+({a0}+ofList (rest.map Prod.fst))+({b0}+ofList (rest.map Prod.snd))+(R (2*rest.length) 1+R 2 1))+({a0+1}+{b0+1})
      = (fC M3.y+ofList (rest.map Prod.fst)+ofList (rest.map Prod.snd) +
         R (2*rest.length) 1)+({a0}+{b0}+R 2 1)+({a0+1}+{b0+1}):=by abel
      _= (fC M2.y+ofList (rest.map (λ ab=>ab.1+1)) +
         ofList (rest.map (λ ab=>ab.2+1)))+({a0}+{b0}+R 2 1)+({a0+1}+{b0+1}):=by rw[d0]
      _= (fC M2.y+({a0}+{b0}+R 2 1))+ofList (rest.map (λ ab=>ab.1+1))+ofList (rest.map (λ ab=>ab.2+1)) +
         ({a0+1}+{b0+1}):=by abel
      _= (fC M.y+({a0+1}+{b0+1}))+ofList (rest.map (λ ab=>ab.1+1))+ofList (rest.map (λ ab=>ab.2+1)) +
         ({a0+1}+{b0+1}):=by rw[r']
      _= _:=by abel
    exact aC b5
   · rw[d4,Z96,Z96,Z96,Z96];abel
def Z123 (b:MN):MN:=b.filter (2<=·)
def Z124 (b:MN):ℕ:=((Z123 b).map (λ x=>(x-2) / 2)).sum
def Z125 (b:MN):ℕ:=((Z123 b).filter (λ x=>x%2=1)).card
def Z126 (b:MN):ℕ:=((Z123 b).filter (λ x=>x%2=0)).card
def Z127 (b:MN):ℕ:=((Z123 b).filter (λ x=>5<=x/\x%2=1)).card
private lemma Z128 (L:List ℕ) (e:∀ u∈L,1<=u):L.length<=L.sum:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  have:=e a (by simp);have:=ih (λ u hu=>e u (lCo a hu));simp;omega
lemma Z129 {b:MN} (o:∀ x∈b,1<=x):b=Z123 b+R (b.count 1) 1/\b.card=(Z123 b).card+b.count 1/\b.sum=(Z123 b).sum+b.count 1:=by
 have i:b=Z123 b+R (b.count 1) 1:=by
  induction b using induction_on with
  | empty=>simp[Z123]
  | cons a s ih =>
   have r:1<=a:=o a (by simp);have j:=ih (λ x hx=>o x (mem_cons_of_mem hx));by_cases e:a=1
   ·
    subst e
    simp only[Z123,filter_cons,show ¬ (2<=(1:ℕ)) by omega,↓reduceIte,
     Multiset.count_cons_self]
    rw[rA (s.count 1) 1 1,show R 1 1={1} from rfl];conv_lhs=>rw[<- singleton_add,j]
    simp only[Z123];abel
   ·
    have q:2<=a:=by omega
    simp only[Z123,filter_cons,q,↓reduceIte,Multiset.count_cons_of_ne (Ne.symm e)];conv_lhs=>rw[<- singleton_add,j]
    simp only[Z123];abel
 refine ⟨i,?_,?_⟩
 · have:=cA Multiset.card i;simpa using this
 · have:=cA Multiset.sum i;simpa using this
lemma Z130 (s:MN) (e:∀ x∈s,2<=x):s.sum=2*s.card+2*(s.map (λ x=>(x-2) / 2)).sum+(s.filter (λ x=>x%2=1)).card/\s.card=(s.filter (λ x=>x%2=0)).card+(s.filter (λ x=>x%2=1)).card/\(s.filter (λ x=>x%2=1)).card=s.count 3+(s.filter (λ x=>5<=x/\x%2=1)).card/\(s.filter (λ x=>5<=x/\x%2=1)).card<=(s.map (λ x=>(x-2) / 2)).sum:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
  have i:2<=a:=e a (by simp);obtain ⟨h1,h2,h3,h4⟩:=ih (λ x hx=>e x (mem_cons_of_mem hx));simp only[sum_cons,card_cons,map_cons,filter_cons,Multiset.count_cons];refine ⟨?_,?_,?_,?_⟩
  · split_ifs <;> simp only[card_add,mCs,card_zero] <;> omega
  · split_ifs <;> simp only[card_add,mCs,card_zero] <;> omega
  · split_ifs <;> simp only[card_add,mCs,card_zero] <;> omega
  · split_ifs <;> simp only[card_add,mCs,card_zero] <;> omega
lemma Z131 (b:MN):(Z123 b).count 3=b.count 3:=by simp[Z123]
lemma Z132 {b:MN} (e:∀ x∈b,1<=x) (i:b.gcd=1):1<=Z125 b+b.count 1:=by
 by_contra h
 have u:Z125 b=0:=by omega
 have s:b.count 1=0:=by omega
 have j:2 ∣ b.gcd:=Multiset.dvd_gcd.mpr λ x hx=>by
  have w:1<=x:=e x hx;have r:x≠1:=λ h1=>by subst h1;have:=count_pos.mpr hx;omega
  have q:2<=x:=by omega
  have o:x∈Z123 b:=mMf.mpr ⟨hx,q⟩;have v:x%2≠1:=λ hm=>by have hm':x∈(Z123 b).filter (λ y=>y%2=1):=mMf.mpr ⟨o,hm⟩;have t:0< Z125 b:=cPe.mpr ⟨x,hm'⟩;omega
  omega
 rw[i] at j;omega
lemma Z133 {d h:ℕ} {b c:MN} (q:Branch d b) (r:b.card+c.card+2*h=d):2*Z124 b+Z125 b+b.card=c.card+2*h+b.count 1:=by
 have e:∀ x∈b,1<=x:=λ x hx=>q.1 x hx;obtain ⟨_,j,o⟩:=Z129 e;obtain ⟨i,_,_,_⟩:=Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2);have s:b.sum=d:=q.2.1;dsimp[Z124,Z125] at *
 omega
lemma Z134 {p q l:ℕ} {c:MN} (hc:Branch (p+q) c) (hℓ:0< l) (hℓq:l< q) (c6:q<=p) (hℓ_le:l<=(Z123 c).card):∃(e:Fin l->ℕ) (BP BQ:List ℕ),(∀ k,2<=e k)/\(∀ i j:Fin l,i.1<=j.1->e i<=e j)/\(∀ u∈BP,1<=u)/\(∀ u∈BQ,1<=u)/\(∑ k,e k)+BP.sum+BQ.sum=p+q/\l+BP.length+BQ.length=c.card/\BP.sum<=p-l/\p-l<=BP.sum+∑ k,(e k-2)/\ofList (ofFn e)+ofList BP+ofList BQ=c/\(∀ u∈BP,u<=e ⟨0,hℓ⟩)/\(∀ u∈BQ,u<=e ⟨0,hℓ⟩):=by
 classical
 obtain ⟨Lc,o,a2⟩:=Z76 c;have t:∀ x∈Lc,1<=x:=λ x hx=>hc.1 x (o▸hx);have a6:Lc.sum=p+q:=by have:=hc.2.1;rw[<- o] at this;simpa using this
 have b6:Lc.length=c.card:=by rw[<- o];simp
 have a4:(Lc.filter (λ x=>decide (2<=x))).length=(Z123 c).card:=by
  have h1:ofList (Lc.filter (λ x=>decide (2<=x)))=Z123 c:=by rw[<- o];simp[Z123]
  have:=cA Multiset.card h1;simpa using this
 have hℓ_len:l<=Lc.length:=by have:=List.length_filter_le (λ x=>decide (2<=x)) Lc;omega
 have s:(Lc.take l).length=l:=length_take_of_le hℓ_len
 have w:∀ x∈Lc.take l,2<=x:=by
  intro x hx;by_contra hlt
  have c4:x=1:=by have:=t x (mem_of_mem_take hx);omega
  have a9:∀ y∈Lc.drop l,y<=1:=by
   intro y hy;have b9:=pairwise_append.mp (by rwa[tAd]:(Lc.take l ++ Lc.drop l).Pairwise (·>=·))
   have:=b9.2.2 x hx y hy;omega
  have a8:(Lc.drop l).filter (λ z=>decide (2<=z))=[]:=by rw[filter_eq_nil_iff];intro z hz;have:=a9 z hz;simp;omega
  have c5:Lc.filter (λ z=>decide (2<=z))=(Lc.take l).filter (λ z=>decide (2<=z)):=by
   conv_lhs=>rw[<- tAd l Lc]
   rw[List.filter_append,a8,append_nil]
  have b5:((Lc.take l).filter (λ z=>decide (2<=z))).length< (Lc.take l).length :=
   List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp[c4]⟩
  rw[<- c5,s,a4] at b5;omega
 obtain ⟨BP,BQ,v,c2,c3⟩ :=
  Z78 a2 t a6 (by rw[o];exact hc.2.2.2) hℓ hℓq c6 hℓ_len w
 let e:Fin l->ℕ:=λ k=>(Lc.take l)[l-1-k.1]'(by omega)
 have a7:ofFn e=(Lc.take l).reverse:=by
  apply lEg
  · simp[s]
  · intro i h1 h2;simp only[e,getElem_ofFn,getElem_reverse,s]
 have b2:ofList (ofFn e)=ofList (Lc.take l):=by rw[a7,coe_reverse]
 have b7:∑ k:Fin l,e k=(Lc.take l).sum:=by have h1:=cA Multiset.sum b2;simpa[sum_coe,lSo] using h1
 have c1:∑ k:Fin l,(e k-2)=((Lc.take l).map (· - 2)).sum:=by
  have h1:ofList (ofFn (λ k:Fin l=>e k-2)) =
    ofList ((Lc.take l).map (· - 2)):=by
   have:ofFn (λ k:Fin l=>e k-2)=(ofFn e).map (· - 2):=by rw[map_ofFn];rfl
   rw[this,a7,List.map_reverse,coe_reverse]
  have h2:=cA Multiset.sum h1;simpa[sum_coe,lSo] using h2
 have b8:∀ k,2<=e k:=λ k=>w _ (lGm _)
 have b4:∀ i j:Fin l,i.1<=j.1->e i<=e j:=by
  intro i j c8;have c0:(Lc.take l).Pairwise (·>=·):=a2.take;by_cases c7:i.1=j.1
  · have:i=j:=Fin.ext c7;rw[this]
  · exact List.pairwise_iff_getElem.mp c0 (l-1-j.1) (l-1-i.1) (by omega) (by omega) (by omega)
 have r:∀ u,(u∈BP\/u∈BQ)->u∈Lc.drop l:=λ u hu=>by
  have:u∈ofList (Lc.drop l):=by rw[<- v];exact mMa.mpr hu
  exact this
 have a5:∀ u∈Lc.drop l,u<=e ⟨0,hℓ⟩:=by
  intro u hu;have b9:=pairwise_append.mp (by rwa[tAd]:(Lc.take l ++ Lc.drop l).Pairwise (·>=·))
  exact b9.2.2 _ (lGm _) u hu
 refine ⟨e,BP,BQ,b8,b4,λ u hu=>t u (mem_of_mem_drop (r u (Or.inl hu))),λ u hu=>t u (mem_of_mem_drop (r u (Or.inr hu))),
  ?_,?_,c2,by rw[c1];exact c3,?_,
  λ u hu=>a5 u (r u (Or.inl hu)),
  λ u hu=>a5 u (r u (Or.inr hu))⟩
 ·
  have h1:BP.sum+BQ.sum=(Lc.drop l).sum:=by
   have:=cA Multiset.sum v;simpa using this
  rw[b7,aA,h1,<- sum_append,tAd,a6]
 ·
  have h1:BP.length+BQ.length=(Lc.drop l).length:=by
   have:=cA Multiset.card v;simpa using this
  rw[aA,h1,length_drop,<- b6];omega
 · rw[b2,aA,v,<- Z97,tAd,o]
private lemma Z135 (E o p q l:ℕ) (i:Bool) (hℓ_lt:l< q) (a2:q<=p) (w:1<=o) (v:E+o=(p-l)+(q-l)):∃ j:ℕ,j<=o/\j<=p-l/\p-l<=j+E/\(if i then ((p-l)-j)%2=0 else ((p-l)-j)%3=0\/((p-l)-j)%3=1):=by
 by_cases a4:E=0
 ·
  refine ⟨p-l,by omega,le_rfl,by omega,?_⟩
  cases i <;> simp
 ·
  let e:=min o (p-l);have r:(p-l)-E< e:=by dsimp[e];omega
  by_cases u:i=true
  ·
   subst u;simp only[↓reduceIte];by_cases s:((p-l)-e)%2=0
   · exact ⟨e,by dsimp[e];omega,by dsimp[e];omega,by omega,s⟩
   · exact ⟨e-1,by dsimp[e];omega,by dsimp[e];omega,by omega,by dsimp[e] at *;omega⟩
  ·
   simp only[u];by_cases t:((p-l)-e)%3=0\/((p-l)-e)%3=1
   · exact ⟨e,by dsimp[e];omega,by dsimp[e];omega,by omega,t⟩
   · exact ⟨e-1,by dsimp[e];omega,by dsimp[e];omega,by omega,Or.inl (by dsimp[e] at *;omega)⟩
lemma Z136 {l p q:ℕ} {c:MN} (hc:Branch (p+q) c) (hℓ_eq:l=(Z123 c).card) (hℓ_pos:0< l) (hℓ_lt:l< q) (b9:q<=p) (c3:1<=c.count 1) (o:Bool):∃(e:Fin l->ℕ) (v BQ:List ℕ),(∀ k,2<=e k)/\(∀ k,e ⟨0,hℓ_pos⟩<=e k)/\(∀ u∈v,1<=u)/\(∀ u∈BQ,1<=u)/\(∑ k,e k)+v.sum+BQ.sum=p+q/\l+v.length+BQ.length=c.card/\v.sum<=p-l/\p-l<=v.sum+∑ k,(e k-2)/\ofList (ofFn e)+ofList v+ofList BQ=c/\(if o then ((p-l)-v.length)%2=0 else ((p-l)-v.length)%3=0\/((p-l)-v.length)%3=1):=by
 classical
 obtain ⟨L2,r,a4⟩:=Z76 (Z123 c);have s:L2.length=l:=by have:=cA Multiset.card r;simpa[hℓ_eq] using this
 have a5:∀ x∈L2,2<=x:=λ x hx =>
  (mMf.mp (r▸mem_coe.mpr hx)).2
 let e:Fin l->ℕ:=λ k=>L2[l-1-k.1]'(by omega)
 have a7:ofFn e=L2.reverse:=by
  apply lEg
  · simp[s]
  · intro i h1 h2;simp only[e,getElem_ofFn,getElem_reverse,s]
 have a2:ofList (ofFn e)=Z123 c:=by rw[a7,coe_reverse,r]
 have t:∀ k,2<=e k:=λ k=>a5 _ (lGm _)
 have a8:∀ k:Fin l,e ⟨0,hℓ_pos⟩<=e k:=λ k=>by
  have a9:l-1-k.1=l-1-0\/l-1-k.1< l-1-0:=by omega
  rcases a9 with c6 | c4
  · have:k=⟨0,hℓ_pos⟩:=Fin.ext (by dsimp;omega);rw[this]
  · exact List.pairwise_iff_getElem.mp a4 (l-1-k.1) (l-1-0) (by omega) (by omega) c4
 obtain ⟨b5,c2,b4⟩:=Z129 (λ x hx=>hc.1 x hx);have a6:∑ k:Fin l,e k=(Z123 c).sum:=by have:=cA Multiset.sum a2;simpa[sum_coe,lSo] using this
 have b6:(∑ k:Fin l,(e k-2))+2*l=∑ k:Fin l,e k:=by
  have h1:∑ k:Fin l,((e k-2)+2)=∑ k:Fin l,e k :=
   fCg rfl (λ k _=>by have:=t k;omega)
  rw[sD] at h1;simpa[fSn,sM,mC] using h1
 let E:=∑ k:Fin l,(e k-2);let w:=c.count 1;have c1:E+w=(p-l)+(q-l):=by have c0:c.sum=p+q:=hc.2.1;clear*- b6 a6 b4 c0 hℓ_lt b9;dsimp[E,w];omega
 obtain ⟨j,c5,b7,b8,b2⟩:=Z135 E w p q l o hℓ_lt b9 c3 c1
 refine ⟨e,List.replicate j 1,List.replicate (w-j) 1,t,a8,
  λ u hu=>by simp at hu;omega,λ u hu=>by simp at hu;omega,
  ?_,?_,by simpa using b7,by simpa using b8,?_,by simpa using b2⟩
 · simp only[List.sum_replicate,sM,mul_one];have c0:c.sum=p+q:=hc.2.1;dsimp[w] at *;omega
 · simp only[lLr];dsimp[w] at *;omega
 ·
  simp only[cR];rw[aA,<- rA,show j+(w-j)=w from by omega,a2]
  exact b5.symm
lemma Z137 {l:ℕ} {b:MN} (hb:∀ x∈b,1<=x) {t3 p33:ℕ} (hℓ_eq:l=(Z123 b).card-t3) (c2:t3<=b.count 3) (c6:2*p33<=Z125 b-t3):∃ W0:Fin l->ℕ,(∀ k,2<=W0 k)/\(∀ k:Fin l,k.1< 2*p33->3<=W0 k/\W0 k%2=1)/\ofList (ofFn W0)+R t3 3+R (b.count 1) 1=b/\(∑ k,W0 k)+3*t3+b.count 1=b.sum/\∑ k:Fin l,((W0 k-(if k.1< 2*p33 then 3 else 2)) / 2)=Z124 b:=by
 classical
 have a7:∀ x∈Z123 b,2<=x:=λ x w=>(mMf.mp w).2
 have t:R t3 3<=Z123 b :=
  le_iff_count.mpr λ x=>by
   by_cases w:x=3
   · subst w;rw[rCs,Z131];exact c2
   · simp[rCt,Ne.symm w]
 let o:=Z123 b-R t3 3;have j:o+R t3 3=Z123 b:=tsub_add_cancel_of_le t;have a5:∀ x∈o,2<=x:=λ x w=>a7 x (j▸mMa.mpr (Or.inl w));let e:=o.filter (λ x=>x%2=1);let r:=o.filter (λ x=>x%2=0)
 have u:e+r=o:=by
  have h:=filter_add_not (λ x=>x%2=1) o;have c1:o.filter (λ x=>¬ x%2=1)=r:=by congr 1;funext x;exact propext (by omega)
  rw[c1] at h;exact h
 have b4:e.card=Z125 b-t3:=by
  have h:=cA (λ m=>(m.filter (λ x=>x%2=1)).card) j;simp only[filter_add,card_add] at h;have c3:((R t3 3).filter (λ x=>x%2=1)).card=t3:=by rw[filter_eq_self.mpr (λ x w=>by rw[eq_of_mem_replicate w])];simp
  rw[c3] at h;dsimp[Z125,e] at *;omega
 let q:=e.toList;let c0:=r.toList;let L:=q ++ c0;have v:ofList L=o:=by simp only[L,Z97,q,c0,coe_toList];exact u
 have b9:L.length=l:=by have h1:=cA Multiset.card v;have h2:=cA Multiset.card j;simp at h1 h2;omega
 let W0:Fin l->ℕ:=λ k=>L[k.1]'(by omega);have a8:ofFn W0=L:=by apply lEg;simp[b9];intro i h1 h2;simp[W0]
 have a4:ofList (ofFn W0)=o:=by rw[a8,v]
 have s:∀ k,2<=W0 k:=λ k=>a5 _ (v▸lGm _)
 have a2:∀ k:Fin l,k.1< 2*p33->3<=W0 k/\W0 k%2=1:=by
  intro k hk;have b6:k.1< q.length:=by have:q.length=e.card:=Multiset.length_toList e;omega
  have a6:W0 k∈q:=by
   have:W0 k=q[k.1]'b6:=by simp[W0,L,getElem_append_left b6]
   rw[this];exact lGm b6
  have a6':W0 k∈e:=by simpa[q] using a6
  have b5:W0 k%2=1:=(mMf.mp a6').2;have c7:=s k;exact ⟨by omega,b5⟩
 obtain ⟨b7,_,c5⟩:=Z129 hb;have a9:ofList (ofFn W0)+R t3 3+R (b.count 1) 1=b:=by rw[a4,j,<- b7]
 have b2:(∑ k,W0 k)+3*t3+b.count 1=b.sum:=by have h1:=cA Multiset.sum a9;simpa[sum_coe,lSo,mC] using h1
 have b8:∑ k:Fin l,((W0 k-(if k.1< 2*p33 then 3 else 2)) / 2)=Z124 b:=by
  have c4:∀ k:Fin l,(W0 k-(if k.1< 2*p33 then 3 else 2)) / 2=(W0 k-2) / 2:=by
   intro k;split_ifs with h
   · obtain ⟨_,b5⟩:=a2 k h;omega
   · rfl
  rw[fCg rfl (λ k _=>c4 k)]
  have h1:∑ k:Fin l,(W0 k-2) / 2=(o.map (λ x=>(x-2) / 2)).sum:=by
   rw[<- a4]
   have:(ofList (ofFn W0)).map (λ x=>(x-2) / 2) =
     ofList (ofFn (λ k:Fin l=>(W0 k-2) / 2)):=by
    rw[map_coe,map_ofFn];rfl
   rw[this];simp[sum_coe,lSo]
  rw[h1];have h2:=cA (λ m=>(m.map (λ x=>(x-2) / 2)).sum) j
  simp only[Multiset.map_add,sum_add,Multiset.map_replicate,mSr,
      show (3-2) / 2=0 from rfl,smul_zero,aZ] at h2
  exact h2
 exact ⟨W0,s,a2,a9,b2,b8⟩
lemma Z138 {l p q pP pQ a3 b3 a1 b1 m2P m2Q:ℕ} {b c:MN} (hℓ:0< l) (hℓq:l< q) (a5:q<=p) (s r:Fin l->ℕ) (c7:∀ k,2<=s k) (c8:∀ k,2<=r k) (a6:m2P+m2Q<=l) (w:∀ k:Fin l,k.1< m2P+m2Q->s k=2) (d2:2*pP<=m2P) (d1:2*pQ<=m2Q) (e i:List ℕ) (b9:∀ x∈e,1<=x) (b6:∀ x∈i,1<=x) (c1:(∑ k,s k)+(2*pP+3*a3+a1)+(2*pQ+3*b3+b1)=p+q) (a2:(∑ k,r k)+e.sum+i.sum=p+q) (j:(2*pP+3*a3+a1)+e.length=p-l) (v:(2*pQ+3*b3+b1)+i.length=q-l) (a7:e.sum<=p-l) (a9:p-l<=e.sum+∑ k,(r k-2)) (c3:ofList (ofFn r)+ofList e+ofList i=c) (c4:b+R (2*(pP+pQ)) 2=ofList (ofFn s)+R (2*(pP+pQ)+a3+b3) 3+R (a1+b1) 1) (c2:((pP=0\/2*pP+1<=m2P\/1<=3*a3+a1)/\(pQ=0\/2*pQ+1<=m2Q\/1<=3*b3+b1))\/(1<=pP/\m2P=2*pP/\r ⟨0,hℓ⟩ - 2<=(∑ k,(r k-2))-(p-l-e.sum)/\(pQ=0\/2*pQ+1<=m2Q\/1<=3*b3+b1))\/(1<=pQ/\m2Q=2*pQ/\r ⟨0,hℓ⟩ - 2<=p-l-e.sum/\(pP=0\/2*pP+1<=m2P\/1<=3*a3+a1))):Rlz (p+q) {p,q} b c:=by
 have c6:(∑ k:Fin l,(s k-2))+2*l=∑ k:Fin l,s k:=by
  have t:=fCg rfl (λ k (_:k∈Finset.univ)=>show (s k-2)+2=s k by have:=c7 k;omega)
  rw[sD] at t;simpa[fSn,sM,mC] using t
 have c5:(∑ k:Fin l,(r k-2))+2*l=∑ k:Fin l,r k:=by
  have t:=fCg rfl (λ k (_:k∈Finset.univ)=>show (r k-2)+2=r k by have:=c8 k;omega)
  rw[sD] at t;simpa[fSn,sM,mC] using t
 have b8:=Z128 e b9;have b5:=Z128 i b6;let u:=2*pP+3*a3+a1;let kQ:=2*pQ+3*b3+b1
 have a4:=Z109 (r1':=u+kQ) hℓq a5 b8 b5 c6 c5
  (by dsimp[u,kQ];exact (by omega:(∑ k,s k)+(2*pP+3*a3+a1+(2*pQ+3*b3+b1))=p+q))
  a2
  (by
   have o:∀ {l u' kQ' BPl BQl p q:ℕ},l< q->q<=p->u'+BPl=p-l->kQ'+BQl=q-l ->
     l+(u'+kQ')+l+BPl+BQl=p+q:=by omega
   exact o hℓq a5 j v)
  a7 a9
 have a8:p-l-e.length=u:=by
  have o:∀ {a b c:ℕ},a+b=c->c-b=a:=by omega
  exact o j
 rw[a8] at a4
 have c9:2*0+u<=p-l:=by
  have o:∀ {a b c:ℕ},a+b=c->2*0+a<=c:=by omega
  exact o j
 have d0:p-l<=2*0+u+∑ k,(s k-2):=by simpa only [mul_zero,zA] using a4.2.2.2.1
 have b4:p-l=0\/2*0+u< p-l\/e.sum< p-l:=by
  by_cases c0:e.length=0
  · right;right;have:e=[]:=eN c0;subst this;simp;omega
  ·
   right;left;have o:∀ {a b c:ℕ},a+b=c->b≠0->2*0+a< c:=by omega
   exact o j c0
 have b2:q-l=0\/p-l< 2*0+u+∑ k,(s k-2)\/p-l< e.sum+∑ k,(r k-2):=by
  by_cases b7:i.length=0
  · right;right;have:i=[]:=eN b7;subst this;exact a4.2.2.2.2.2 rfl
  · right;left;simpa only [mul_zero,zA] using a4.2.2.2.2.1 b7
 refine Z115 (e2P:=0) (e2Q:=0) (pP:=pP) (pQ:=pQ) (a3:=a3) (b3:=b3) (a1:=a1) (b1:=b1)
  (m2P:=m2P) (m2Q:=m2Q) hℓ hℓq a5 s r c7 c8 a6 w
  (by omega) (by omega) e i b9 b6 (by simpa only [mul_zero,zA] using c1) a2
  (by simpa only [zA] using j) (by simpa only [zA] using v) c9 d0
  a7 a9 b4 b2 c3 (by simpa only [aZ,mRz] using c4) ?_
 rcases c2 with ⟨t,h2⟩ | ⟨t,h2,h3,h4⟩ | ⟨t,h2,h3,h4⟩
 · left;simpa using And.intro t h2
 · right;left;exact ⟨t,h2,rfl,h3,by simpa using h4⟩
 · right;right;exact ⟨t,h2,rfl,h3,by simpa using h4⟩
private lemma Z139 {l off p33:ℕ} (h:off+2*p33<=l) (f:Fin l->ℕ):ofList (ofFn f)=ofList ((finRange p33).map (λ i=>f ⟨off+2*i.1,by clear*- h;omega⟩))+ofList ((finRange p33).map (λ i=>f ⟨off+2*i.1+1,by clear*- h;omega⟩))+ofList ((fSl l 0 off (by clear*- h;omega)).map f ++ (fSl l (off+2*p33) (l-(off+2*p33)) (by clear*- h;omega)).map f):=by
 have r:(finRange l).Perm
   ((finRange p33).map (λ i=>(⟨off+2*i.1,by clear*- h;omega⟩:Fin l)) ++
    (finRange p33).map (λ i=>(⟨off+2*i.1+1,by clear*- h;omega⟩:Fin l)) ++
    (fSl l 0 off (by clear*- h;omega) ++
     fSl l (off+2*p33) (l-(off+2*p33)) (by clear*- h;omega))):=by
  refine (List.perm_ext_iff_of_nodup (nodup_finRange l) ?_).mpr ?_
  ·
   apply nodup_append.mpr;refine ⟨?_,?_,?_⟩
   ·
     apply nodup_append.mpr
     refine ⟨(nodup_finRange p33).map (λ a b e=>Fin.ext (by have h':=cA Fin.val e;dsimp at h';clear*- h';omega)),
      (nodup_finRange p33).map (λ a b e=>Fin.ext (by have h':=cA Fin.val e;dsimp at h';clear*- h';omega)),
      λ x hx y hy e=>by
       simp only[lM,mem_finRange,true_and] at hx hy;obtain ⟨a,rfl⟩:=hx;obtain ⟨b,rfl⟩:=hy
       have h':=cA Fin.val e;dsimp at h';clear*- h';omega⟩
   ·
     apply nodup_append.mpr
     refine ⟨fSlN _ _ _ _,fSlN _ _ _ _,λ x hx y hy e=>by
      have hx':=fSlM hx;have hy':=fSlM hy;rw[e] at hx';clear*- hx' hy';omega⟩
   ·
     intro x hx y hy e;rw[<- e] at hy
     have s:off<=x.1/\x.1< off+2*p33:=by
      rcases mem_append.mp hx with h1 | h2
      · simp only[lM,mem_finRange,true_and] at h1;obtain ⟨a,rfl⟩:=h1;dsimp;clear*-;omega
      · simp only[lM,mem_finRange,true_and] at h2;obtain ⟨a,rfl⟩:=h2;dsimp;clear*-;omega
     rcases mem_append.mp hy with u | t
     · have hy':=fSlM u;clear*- s hy';omega
     · have hy':=fSlM t;clear*- s hy';omega
  ·
   intro x;simp only[mem_finRange,true_iff,mem_append,lM,true_and];by_cases j:x.1< off
   · right;left;exact lM.mpr ⟨⟨x.1,by clear*- j;omega⟩,mem_finRange _,Fin.ext (by dsimp;clear*-;omega)⟩
   ·
     by_cases o:x.1< off+2*p33
     ·
      left;by_cases q:(x.1-off)%2=0
      · left;exact ⟨⟨(x.1-off) / 2,by clear*- j o;omega⟩,Fin.ext (by dsimp;clear*- j q;omega)⟩
      · right;exact ⟨⟨(x.1-off) / 2,by clear*- j o;omega⟩,Fin.ext (by dsimp;clear*- j q;omega)⟩
     · right;right;exact lM.mpr ⟨⟨x.1-(off+2*p33),by clear*- o h;omega⟩,mem_finRange _,Fin.ext (by dsimp;clear*- o;omega)⟩
 rw[<- mFr];have:=coe_eq_coe.mpr (r.map f);simpa only [map_append,map_map,Z97,fCd] using this
private lemma Z140 {p q l off p33 t2 rem1:ℕ} {c:MN} (g9:2<=q) (g8:q<=p) (hℓ_ge:q<=l) (t:off+2*p33<=l) (e2:1<=2*(p33+t2)+rem1) (e5:1<=p33->1<=2*t2+rem1) (hc:Branch (p+q) c) (g0:q<=(Z123 c).card) (W0:Fin l->ℕ) (b7:∀ k,2<=W0 k) (c7:∀ k:Fin l,off<=k.1->k.1< off+2*p33->3<=W0 k) (g7:t2<=∑ k:Fin l,((W0 k-(if off<=k.1/\k.1< off+2*p33 then 3 else 2)) / 2)) (f8:(∑ k,W0 k)+rem1=p+q) (d7:l+(2*(p33+t2)+rem1)+(Z123 c).card+c.count 1=p+q):∃(d0:ℕ) (M:MS d0 p q c),fC M.y=ofList (ofFn W0)+R rem1 1/\(M.Vb.map (oL M.y):MN)=ofList (ofFn W0)+R rem1 1:=by
 classical
 obtain ⟨c9,_,a7,b8⟩ :=
  Z66 l (λ k=>(W0 k-(if off<=k.1/\k.1< off+2*p33 then 3 else 2)) / 2) t2 g7
 let j:Fin l->ℕ:=λ k=>W0 k-2*c9 k;let r:Fin l->ℕ:=λ k=>j k-(if off<=k.1/\k.1< off+2*p33 then 1 else 0)
 have e1:∀ k,2<=r k:=λ k=>by
  have h1:=b7 k;have hd:=a7 k;dsimp[r,j];split_ifs with h
  · have h3:=c7 k h.1 h.2;rw[if_pos h] at hd;clear*- h1 h3 hd;omega
  · rw[if_neg h] at hd;clear*- h1 hd;omega
 have v:∀ k,r k+(if off<=k.1/\k.1< off+2*p33 then 1 else 0)=j k:=λ k=>by
  have h1:=b7 k;have hd:=a7 k;dsimp[r,j];split_ifs with h
  · have h3:=c7 k h.1 h.2;rw[if_pos h] at hd;clear*- h1 h3 hd;omega
  · rw[if_neg h] at hd;clear*- h1 hd;omega
 have c0:∀ k,j k+2*c9 k=W0 k:=λ k=>by have h1:=b7 k;have hd:=a7 k;dsimp[j];split_ifs at*<;> (clear*- h1 hd;omega)
 have d6:(∑ k:Fin l,(if off<=k.1/\k.1< off+2*p33 then (1:ℕ) else 0))=2*p33:=by
  rw[<- card_filter]
  have g3:(Finset.univ.filter (λ k:Fin l=>off<=k.1/\k.1< off+2*p33)).card=(Finset.range (2*p33)).card:=by
   refine card_bij (λ k _=>k.1-off)
    (λ k hk=>by have h:=(Finset.mem_filter.mp hk).2;exact mem_range.mpr (by clear*- h;omega))
    (λ a ha b hb h0=>by
     have ha':=(Finset.mem_filter.mp ha).2;have hb':=(Finset.mem_filter.mp hb).2
     exact Fin.ext (by clear*- ha' hb' h0;omega))
    (λ n hn=>⟨⟨n+off,by have h:=mem_range.mp hn;clear*- h t;omega⟩,
     Finset.mem_filter.mpr ⟨fMu _,by have h:=mem_range.mp hn;dsimp;clear*- h;omega⟩,by simp⟩)
  rw[g3,card_range]
 obtain ⟨b5,b4,d9⟩:=Z76 (ofList (ofFn r));let r1':=2*(p33+t2)+rem1;have f5:∀ u∈b5,2<=u:=λ u hu=>by obtain ⟨k,rfl⟩:=List.mem_ofFn.mp (mem_coe.mp (b4▸mem_coe.mpr hu));exact e1 k
 have d5:b5.length=l:=by have:=cA Multiset.card b4;simpa using this
 have f4:b5.sum+r1'=p+q:=by
  have h1:(∑ k,r k)+2*p33=∑ k,j k:=by rw[<- d6,<- sD];exact fCg rfl (λ k _=>v k)
  have h2:(∑ k,j k)+2*t2=∑ k,W0 k:=by rw[<- b8,mul_sum,<- sD];exact fCg rfl (λ k _=>c0 k)
  have h3:b5.sum=∑ k,r k:=by have:=cA Multiset.sum b4;simpa[sum_coe,lSo] using this
  clear*- h1 h2 h3 f8;dsimp[r1'];omega
 obtain ⟨c4,b2,d8⟩:=Z76 (Z123 c);obtain ⟨f1,_,f0⟩:=Z129 (λ u hu=>hc.1 u hu);have c8:c4.length=(Z123 c).card:=by have:=cA Multiset.card b2;simpa using this
 have e3:c4.sum+c.count 1=p+q:=by have h1:=cA Multiset.sum b2;have h4:c.sum=p+q:=hc.2.1;simp only[sum_coe] at h1;clear*- h1 h4 f0;omega
 obtain ⟨d0,M0,c2,c3⟩:=Z108 (c:=c) (by clear*- g9;omega) g8 e2
  b5 c4 f5 (λ u hu=>(mMf.mp (b2▸mem_coe.mpr hu)).2)
  d9 d8 (by rw[d5];exact hℓ_ge) (by rw[c8];exact g0)
  f4 e3 (by rw[d5,c8];exact d7) (by rw[b2];exact f1.symm)
 rw[b4] at c2 c3
 have a9:∀(M_mid:MS d0 p q c),fC M_mid.y=ofList (ofFn j)+R (2*t2) 1+R rem1 1->(M_mid.Vb.map (oL M_mid.y):MN) =
    ofList (ofFn j)+R (2*t2) 1+R rem1 1 ->
   ∃(M:MS d0 p q c),fC M.y=ofList (ofFn W0)+R rem1 1 /\
    (M.Vb.map (oL M.y):MN)=ofList (ofFn W0)+R rem1 1:=by
  intro M_mid g2 g5;let s:List (ℕ × ℕ):=ofFn (λ k:Fin l=>(j k,c9 k));have e7:s.map Prod.fst=ofFn j:=by simp[s,map_ofFn,fCd]
  have e6:(s.map Prod.snd).sum=t2:=by
   have:s.map Prod.snd=ofFn c9:=by simp[s,map_ofFn,fCd]
   rw[this,lSo];exact b8
  have c1:s.map (λ pk=>pk.1+2*pk.2)=ofFn W0:=by simp only[s,map_ofFn];congr 1;funext k;exact c0 k
  have e4:(M_mid.Vb.map (oL M_mid.y):MN) =
    ofList (s.map Prod.fst)+R (2*(s.map Prod.snd).sum) 1 +
     ofList (List.replicate rem1 1):=by
   rw[g5,e7,e6,cR]
  obtain ⟨Mf,e8,f6,_⟩:=M_mid.imt2P s _ e4;rw[e7,e6,c1,g2] at e8;rw[c1,cR] at f6;refine ⟨Mf,?_,f6⟩
  have b6:fC Mf.y+(ofList (ofFn j)+R (2*t2) 1) =
    (ofList (ofFn W0)+R rem1 1) +
    (ofList (ofFn j)+R (2*t2) 1):=by
   calc fC Mf.y+(ofList (ofFn j)+R (2*t2) 1)
    = fC Mf.y+ofList (ofFn j)+R (2*t2) 1:=by abel
    _= (ofList (ofFn j)+R (2*t2) 1+R rem1 1)+ofList (ofFn W0):=e8
    _= _:=by abel
  exact aC b6
 by_cases e0:p33=0
 ·
  have a8:r=j:=by
   funext k;have hm:=v k;rw[e0,if_neg (by clear*-;omega),aZ] at hm;exact hm
  obtain ⟨Mf,h1,h2⟩:=a9 M0
   (by rw[c2,a8,e0,zA,rA (2*t2) rem1 1,aA])
   (by rw[c3,a8,e0,zA,rA (2*t2) rem1 1,aA])
  exact ⟨d0,Mf,h1,h2⟩
 ·
  have g1:1<=2*t2+rem1:=e5 (by clear*- e0;omega);let a2:List ℕ:=(finRange p33).map (λ i=>r ⟨off+2*i.1,by clear*- t;omega⟩);let w:List ℕ:=(finRange p33).map (λ i=>r ⟨off+2*i.1+1,by clear*- t;omega⟩);let a6:List ℕ:=(finRange p33).map (λ i=>j ⟨off+2*i.1,by clear*- t;omega⟩);let a5:List ℕ:=(finRange p33).map (λ i=>j ⟨off+2*i.1+1,by clear*- t;omega⟩)
  let o:List (ℕ × ℕ):=(finRange p33).map (λ i =>
   (r ⟨off+2*i.1,by clear*- t;omega⟩,r ⟨off+2*i.1+1,by clear*- t;omega⟩))
  let a4:=(fSl l 0 off (by clear*- t;omega)).map r ++
   (fSl l (off+2*p33) (l-(off+2*p33)) (by clear*- t;omega)).map r
  have b9:a4=(fSl l 0 off (by clear*- t;omega)).map j ++
    (fSl l (off+2*p33) (l-(off+2*p33)) (by clear*- t;omega)).map j:=by
   dsimp[a4];congr 1
   · exact map_congr_left λ k hk=>by have hk':=fSlM hk;have hm:=v k;rw[if_neg (by clear*- hk';omega)] at hm;clear*- hm;omega
   · exact map_congr_left λ k hk=>by have hk':=fSlM hk;have hm:=v k;rw[if_neg (by clear*- hk';omega)] at hm;clear*- hm;omega
  have d4:o.map Prod.fst=a2:=by simp[o,a2,map_map,fCd]
  have d2:o.map Prod.snd=w:=by simp[o,w,map_map,fCd]
  have c6:o.map (λ ab=>ab.1+1)=a6:=by
   simp only[o,a6,map_map,fCd];apply map_congr_left;intro i _
   have hm:=v ⟨off+2*i.1,by clear*- t;omega⟩;rw[if_pos (by dsimp;clear*-;omega)] at hm;exact hm
  have c5:o.map (λ ab=>ab.2+1)=a5:=by
   simp only[o,a5,map_map,fCd];apply map_congr_left;intro i _
   have hm:=v ⟨off+2*i.1+1,by clear*- t;omega⟩;rw[if_pos (by dsimp;clear*-;omega)] at hm;exact hm
  have d3:o.length=p33:=by simp[o]
  have d1:2*(p33+t2)+rem1=(2*p33+1)+(2*t2+rem1-1):=by clear*- g1;omega
  have g6:(M0.Vb.map (oL M0.y):MN) =
    ofList (o.map Prod.fst)+ofList (o.map Prod.snd)+R (2*o.length+1) 1 +
     ofList (a4 ++ List.replicate (2*t2+rem1-1) 1):=by
   rw[c3,Z139 t r,d1,rA];rw[d4,d2,d3];simp only[a2,w,a4,Z97,cR];abel
  obtain ⟨M1,e9,f7,_⟩:=M0.ia1pP o _ g6;rw[d4,d2,c6,c5,d3] at e9;rw[c6,c5] at f7
  have f2:fC M1.y=ofList (ofFn j)+R (2*t2) 1 +
    R rem1 1:=by
   have b6:fC M1.y+(ofList a2+ofList w+R (2*p33) 1) =
     (ofList (ofFn j)+R (2*t2) 1+R rem1 1) +
     (ofList a2+ofList w+R (2*p33) 1):=by
    have f9:R (2*(p33+t2)+rem1) 1 =
      R (2*p33) 1+R (2*t2) 1+R rem1 1:=by
     rw[<- rA,<- rA];congr 1;clear*-;omega
    calc fC M1.y+(ofList a2+ofList w+R (2*p33) 1)
     = fC M1.y+ofList a2+ofList w+R (2*p33) 1:=by abel
     _= fC M0.y+ofList a6+ofList a5:=e9
     _= (ofList (ofFn r)+R (2*(p33+t2)+rem1) 1)+ofList a6+ofList a5:=by rw[c2]
     _= ((ofList a6+ofList a5+ofList a4)+R (2*t2) 1+R rem1 1) +
        (ofList a2+ofList w+R (2*p33) 1):=by
         rw[Z139 t r,f9]
         have g4:∀(a b c d e f g h':MN),
          (a+b+c+(d+e+f))+g+h'=(g+h'+c+e+f)+(a+b+d):=λ _ _ _ _ _ _ _ _=>by abel
         exact g4 _ _ _ _ _ _ _ _
     _= _:=by rw[b9,<- Z139 t j]
   exact aC b6
  have f3:(M1.Vb.map (oL M1.y):MN) =
    ofList (ofFn j)+R (2*t2) 1+R rem1 1:=by
   rw[f7,Z97,b9,cR]
   have h5:{1}+R (2*t2+rem1-1) 1 =
     R (2*t2) 1+R rem1 1:=by
    rw[show ({1}:MN)=R 1 1 from rfl,<- rA,<- rA];congr 1;clear*- g1;omega
   rw[Z139 t j,aA _ (R (2*t2) 1),<- h5];dsimp only[a6,a5];ac_rfl
  obtain ⟨Mf,h1,h2⟩:=a9 M1 f2 f3;exact ⟨d0,Mf,h1,h2⟩
lemma Z141 {p q h:ℕ} {b c:MN} (hh:1<=h) (e7:2<=q) (e6:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (b4:b.card+c.card+2*h=p+q) (f8:b.card<=c.card) (b5:q<=(Z123 b).card) (c2:q<=(Z123 c).card):Rlz (p+q) {p,q} b c:=by
 classical
 have b6:∀ x∈b,1<=x:=λ x hx=>hb.1 x hx;have f2:=Z133 hb b4;let t2:=min h (Z124 b);let p33:=h-t2;have o:2*p33<=Z125 b:=by clear*- f2 f8;dsimp[t2,p33];omega
 obtain ⟨_,c7,_⟩:=Z129 b6;obtain ⟨d4,a7,d3⟩:=Z129 (λ x hx=>hc.1 x hx);by_cases t:p33=0\/1<=2*t2+b.count 1
 ·
  generalize hℓ_def:(Z123 b).card=l
  obtain ⟨W0,c9,d7,c4,a8,d8⟩ :=
   Z137 (l:=l) (t3:=0) (p33:=p33) b6 (by clear*- hℓ_def;omega) (nZ _) (by simpa using o)
  simp only[mRz,aZ,mul_zero] at c4 a8;have e1:0+2*p33<=l:=by have r:=(Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2)).2.1;clear*- r hℓ_def o;dsimp[Z125] at *;omega
  have f4':t2<=∑ k:Fin l,((W0 k-(if 0<=k.1/\k.1< 0+2*p33 then 3 else 2)) / 2):=by simpa only [nZ,true_and,zA,d8] using min_le_right h (Z124 b)
  obtain ⟨_,Mf,f0,_⟩:=Z140 (off:=0) (p33:=p33) (t2:=t2) (rem1:=b.count 1)
   e7 e6 (hℓ_def▸b5) e1 (by clear*- hh;dsimp[t2,p33];omega)
   (λ f5=>t.elim (λ h0=>by clear*- f5 h0;omega) id)
   hc c2 W0 c9 (λ k _ hk=>(d7 k (by clear*- hk;omega)).1) f4'
   (by have d5:=hb.2.1;clear*- a8 d5;omega)
   (by clear*- b4 c7 a7 hℓ_def;dsimp[t2,p33];omega)
  have v:=Mf.toR;rw[f0,c4] at v;exact v
 ·
  push Not at t;have b2:t2=0:=by clear*- t;omega
  have e3:b.count 1=0:=by clear*- t;omega
  have c3:Z124 b=0:=by clear*- hh b2;dsimp[t2] at b2;omega
  have d6:∀ u∈b,2<=u:=λ u j=>by
   have r:=hb.1 u j;have e9:u≠1:=λ f6=>by subst f6;have:=count_pos.mpr j;clear*- this e3;omega
   clear*- r e9;omega
  have a4:Z123 b=b:=filter_eq_self.mpr d6
  have c8:∀ u∈b,u=2\/u=3:=λ u j=>by
   have e8:(u-2) / 2<=((Z123 b).map (λ y=>(y-2) / 2)).sum :=
    single_le_sum (λ _ _=>nZ _) _ (mem_map_of_mem _ (a4.symm▸j))
   change (u-2) / 2<=Z124 b at e8;have h2:=d6 u j;clear*- e8 c3 h2;omega
  have e2:2∈b:=by
   by_contra hno2
   have c5:3 ∣ b.gcd:=Multiset.dvd_gcd.mpr λ u j=>by
    rcases c8 u j with rfl | rfl
    · exact absurd j hno2
    · exact dvd_refl 3
   rw[hb.2.2.2] at c5;clear*- c5;omega
  have d1:2*h<=b.count 3:=by
   have r:Z125 b=b.count 3:=by have e5:=(Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2)).2.2.1;have h5:=(Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2)).2.2.2;rw[Z131] at e5;clear*- e5 h5 c3;dsimp[Z124,Z125,Z127] at *;omega
   clear*- o b2 r;dsimp[p33] at o;omega
  have e4:R (2*h) 3+{2}<=b:=by
   have f9:R (2*h) 3<=b.erase 2:=le_iff_count.mpr λ u=>by
    by_cases j:u=3
    · subst j;rw[rCs,count_erase_of_ne (by decide:(3:ℕ)≠2)];exact d1
    · rw[rCt,if_neg (Ne.symm j)];exact nZ _
   rw[<- mEas e2,aCm (b.erase 2),aCm (R (2*h) 3)];exact add_le_add_right f9 {2}
  let e:List ℕ:=(b-(R (2*h) 3+{2})).toList;have i:R (2*h) 3+{2}+ofList e=b:=by simp only[e,coe_toList];rw[aCm,tsub_add_cancel_of_le e4]
  let s:MN:=R (2*h+1) 2+ofList e;obtain ⟨a5,a2,c1⟩:=Z76 s
  have e0:∀ u∈a5,2<=u:=λ u j=>by
   have j':u∈s:=a2▸mem_coe.mpr j;rcases mMa.mp j' with r | h2
   · rw[(mem_replicate.mp r).2]
   · exact d6 u (i▸mMa.mpr (Or.inr h2))
  have b9:a5.length=b.card:=by have r:=cA Multiset.card a2;have h2:=cA Multiset.card i;simp only[s,Multiset.coe_card,card_add,mCr,mCs] at r h2;clear*- r h2;omega
  have d9:a5.sum+2*h=p+q:=by have r:=cA Multiset.sum a2;have h2:=cA Multiset.sum i;have d5:=hb.2.1;simp only[s,sum_coe,sum_add,mSr,mSs,sM] at r h2;clear*- r h2 d5;omega
  obtain ⟨a6,w,c0⟩:=Z76 (Z123 c);have a9:a6.length=(Z123 c).card:=by have:=cA Multiset.card w;simpa using this
  have d0:a6.sum+c.count 1=p+q:=by have r:=cA Multiset.sum w;have f7:=hc.2.1;simp only[sum_coe] at r;clear*- r f7 d3;omega
  obtain ⟨_,M0,b7,b8⟩:=Z108 (c:=c) (by clear*- e7;omega) e6 (by clear*- hh;omega)
   a5 a6 e0 (λ u j=>(mMf.mp (w▸mem_coe.mpr j)).2)
   c1 c0 (by rw[b9,<- a4];exact b5) (by rw[a9];exact c2)
   d9 d0 (by rw[b9,a9];clear*- b4 a7;omega) (by rw[w];exact d4.symm)
  rw[a2] at b7 b8;obtain ⟨M1,f1,_,_⟩:=M0.im33e2 h e (by rw[b8];dsimp[s];ac_rfl)
  have d2:fC M1.y=b:=by
   have c6:fC M1.y+(R (2*h) 2+R (2*h) 1) =
     b+(R (2*h) 2+R (2*h) 1):=by
    have f3:R (2*h+1) 2=R (2*h) 2+{2}:=by rw[show ({2}:MN)=R 1 2 from rfl,<- rA]
    calc fC M1.y+(R (2*h) 2+R (2*h) 1)
     = fC M1.y+R (2*h) 2+R (2*h) 1:=by abel
     _= fC M0.y+R (2*h) 3:=f1
     _= (R (2*h+1) 2+ofList e+R (2*h) 1) +
       R (2*h) 3:=by rw[b7]
     _= (R (2*h) 3+{2}+ofList e) +
       (R (2*h) 2+R (2*h) 1):=by rw[f3];ac_rfl
     _= _:=by rw[i]
   exact aC c6
  have v:=M1.toR;rw[d2] at v;exact v
lemma Z142 {p q h:ℕ} {b c:MN} (hh:1<=h) (_hq2:2<=q) (b7:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (b9:b.card+c.card+2*h=p+q) (o:(Z123 b).card< q) (c0:(Z123 b).card<=(Z123 c).card) (g3:1<=b.count 1) (c7:2*h+1<=2*Z124 b+Z125 b):Rlz (p+q) {p,q} b c:=by
 classical
 have a2:∀ x∈b,1<=x:=λ x hx=>hb.1 x hx;obtain ⟨_,a6,h9⟩:=Z129 a2;obtain ⟨_,a8,u,e5⟩:=Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2);rw[Z131] at u;have c6:0< (Z123 b).card:=by obtain ⟨n,hn,h7⟩:=hb.2.2.1;exact cPe.mpr ⟨n,mMf.mpr ⟨hn,h7⟩⟩
 by_cases c8:2<=Z124 b\/h<=Z124 b
 ·
  let t2:=min h (Z124 b);let p33:=h-t2;have e4:2*p33<=Z125 b:=by clear*- c7;dsimp[t2,p33];omega
  obtain ⟨W0,a7,g7,d0,b2,e2⟩ :=
   Z137 (l:=(Z123 b).card) (t3:=0) (p33:=p33) a2 (by simp) (nZ _) (by simpa using e4)
  simp only[mRz,aZ,mul_zero] at d0 b2
  obtain ⟨B0,BP,BQ,j,_,b6,b4,r,v,t,a5,a9,_,_⟩ :=
   Z134 hc c6 o b7 c0
  refine Z121 (p33:=p33) (t2:=t2) (t3:=0) (r1:=b.count 1)
   c6 o b7 (by clear*- a8 e4;dsimp[Z125] at *;omega) (λ h6=>by clear*- c8 h6;dsimp[t2,p33] at *;omega)
   W0 B0 a7 j (λ k hk=>(g7 k hk).1) (by rw[e2];exact min_le_right _ _)
   BP BQ b6 b4 (by have:=hb.2.1;clear*- this b2;omega) r
   (by clear*- b9 a6 v;dsimp[t2,p33];omega) t a5 a9 (by simpa using d0) ?_
  by_cases c1:2<=b.count 1
  · left;exact c1
  · right;left;exact ⟨by clear*- g3 c1;omega,Or.inr rfl⟩
 ·
  push Not at c8;by_cases d6:Z124 b=1
  ·
   have g2:h-1<=b.count 3:=by clear*- hh c8 d6 c7 u e5;dsimp[Z124,Z125,Z127] at *;omega
   obtain ⟨W0,a7,_,d0,b2,e2⟩ :=
    Z137 (l:=(Z123 b).card-(h-1)) (t3:=h-1) (p33:=0) a2 rfl g2 (by omega)
   have hℓ_pos:0< (Z123 b).card-(h-1):=by clear*- hh d6 c7 a8;dsimp[Z125] at *;omega
   obtain ⟨B0,BP,BQ,j,_,b6,b4,r,v,t,a5,a9,_,_⟩ :=
    Z134 hc hℓ_pos (by clear*- o;omega) b7 (by clear*- c0;omega)
   refine Z121 (p33:=0) (t2:=1) (t3:=h-1) (r1:=b.count 1)
    hℓ_pos (by clear*- o;omega) b7 (nZ _) (by omega)
    W0 B0 a7 j (λ _ hk=>by omega) (by rw[e2,d6])
    BP BQ b6 b4 (by have:=hb.2.1;clear*- this b2;omega) r (by clear*- hh b9 a6 v hℓ_pos;omega) t a5 a9 d0 ?_
   by_cases c1:2<=b.count 1
   · left;exact c1
   · right;left;exact ⟨by clear*- g3 c1;omega,Or.inl (by omega)⟩
  ·
   have e8:Z124 b=0:=by clear*- c8 d6;omega
   have d7:Z127 b=0:=by clear*- e8 e5;dsimp[Z124,Z127] at *;omega
   have e:2*h+1<=b.count 3:=by clear*- e8 d7 c7 u;dsimp[Z125,Z127] at *;omega
   by_cases c1:2<=b.count 1
   ·
    obtain ⟨W0,a7,_,d0,b2,_⟩ :=
     Z137 (l:=(Z123 b).card-h) (t3:=h) (p33:=0) a2 rfl (by clear*- e;omega:h<=b.count 3) (by omega)
    have hℓ_pos:0< (Z123 b).card-h:=by clear*- hh e u a8;omega
    obtain ⟨B0,BP,BQ,j,_,b6,b4,r,v,t,a5,a9,_,_⟩ :=
     Z134 hc hℓ_pos (by clear*- o;omega) b7 (by clear*- c0;omega)
    exact Z121 (p33:=0) (t2:=0) (t3:=h) (r1:=b.count 1)
     hℓ_pos (by clear*- o;omega) b7 (nZ _) (by clear*-;omega)
     W0 B0 a7 j (λ _ hk=>by clear*- hk;omega) (nZ _)
     BP BQ b6 b4 (by have f2:=hb.2.1;clear*- f2 b2;omega) r
     (by clear*- b9 a6 v hℓ_pos;omega) t a5 a9 d0 (Or.inl c1)
   ·
    have b8:b.count 1=1:=by clear*- g3 c1;omega
    have d4:∀ x∈Z123 b,x=2\/x=3:=λ x hx=>by
     have h5:2<=x:=(mMf.mp hx).2
     have h0:(x-2) / 2<=((Z123 b).map (λ y=>(y-2) / 2)).sum :=
      single_le_sum (λ _ _=>nZ _) _ (mem_map_of_mem _ hx)
     change (x-2) / 2<=Z124 b at h0;clear*- h5 h0 e8;omega
    by_cases g4:1<=Z126 b
    ·
     obtain ⟨B0,BP,BQ,j,_,b6,b4,r,v,t,a5,a9,_,_⟩ :=
      Z134 hc c6 o b7 c0
     let l:=(Z123 b).card;have b5:=Z128 BP b6;have c5:=Z128 BQ b4
     have d1:(∑ k:Fin l,(B0 k-2))+2*l=∑ k:Fin l,B0 k:=by
      have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>show (B0 k-2)+2=B0 k by have:=j k;omega)
      rw[sD] at h1;simpa[fSn,sM,mC] using h1
     let kP:=(p-l)-BP.length;let kQ:=(2*h+1)-kP;have a4:kP+kQ=2*h+3*0+1:=by have d1':(∑ k:Fin (Z123 b).card,(B0 k-2))+2*(Z123 b).card=∑ k:Fin (Z123 b).card,B0 k:=d1;clear*- b9 b8 o b7 v b5 c5 t a5 r d1' a6;dsimp[kP,kQ,l];omega
     obtain ⟨pP,a3,a1,pQ,b3,b1,s,d3,c9,w,c3⟩ :=
      Z104 a4 (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩))
     have g6:a3=0:=by clear*- d3;omega
     have g5:b3=0:=by clear*- d3;omega
     have hℓ_eq:l=b.count 3+Z126 b:=by clear*- a8 u d7;dsimp[l,Z125,Z126,Z127] at *;omega
     let W0':Fin l->ℕ:=λ k=>if k.1< 2*h+Z126 b then 2 else 3;have f7:∀ k,2<=W0' k:=λ k=>by dsimp[W0'];split_ifs <;> decide
     have f5:∀ k:Fin l,k.1< 2*h+1->W0' k=2:=λ k hk=>by dsimp[W0'];rw[if_pos (by clear*- hk g4;omega)]
     have e6:ofList (ofFn W0') =
       R (2*h+Z126 b) 2+R (b.count 3-2*h) 3:=by
      have h1:ofFn W0'=List.replicate (2*h+Z126 b) 2 ++ List.replicate (b.count 3-2*h) 3:=by
       apply lEg
       · simp;clear*- hℓ_eq e;omega
       · intro i h1 h2;simp only[W0',getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
      rw[h1,Z97,cR,cR]
     have e0:b=R (b.count 3) 3+R (Z126 b) 2+{1}:=by
      obtain ⟨e1,_,_⟩:=Z129 a2
      have g1:Z123 b=R (b.count 3) 3+R (Z126 b) 2:=by
       have f0:=filter_add_not (λ x=>x%2=0) (Z123 b)
       have h3:(Z123 b).filter (λ x=>x%2=0)=R (Z126 b) 2:=by
        apply eq_replicate.mpr ⟨rfl,λ x hx=>by
         obtain ⟨h1,h2⟩:=mMf.mp hx;rcases d4 x h1 with rfl | rfl <;> (clear*- h2;omega)⟩
       have e3:(Z123 b).filter (λ x=>¬ x%2=0)=R (b.count 3) 3:=by
        have h8:((Z123 b).filter (λ x=>¬ x%2=0)).card=b.count 3:=by have d8:=cA Multiset.card f0;rw[card_add,h3,mCr] at d8;clear*- d8 hℓ_eq;dsimp[l] at hℓ_eq;omega
        apply eq_replicate.mpr ⟨h8,λ x hx=>by
         obtain ⟨h1,h2⟩:=mMf.mp hx;rcases d4 x h1 with rfl | rfl <;> (clear*- h2;omega)⟩
       rw[<- f0,h3,e3];abel
      conv_lhs=>rw[e1,g1,b8]
      rfl
     have e9':b+R (2*(pP+pQ)) 2 =
       ofList (ofFn W0')+R (2*(pP+pQ)+a3+b3) 3+R (a1+b1) 1:=by
      rw[e0,e6,s,g6,g5,c9,aZ,aZ,
        show R 1 1={1} from rfl,rA (2*h) (Z126 b) 2]
      have e3:R (b.count 3) 3=R (b.count 3-2*h) 3+R (2*h) 3:=by rw[<- rA];congr 1;clear*- e;omega
      rw[e3];abel
     have e7':(∑ k,W0' k)+(2*pP+3*a3+a1)+(2*pQ+3*b3+b1)=p+q:=by have h1:=cA Multiset.sum e6;have h2:=cA Multiset.sum e0;have f2:b.sum=p+q:=hb.2.1;simp only[sum_coe,lSo,sum_add,mSr,mSs,sM] at h1 h2;clear*- h1 h2 f2 e s g6 g5 c9;omega
     let m2P:=if a1=1 then 2*pP else 2*pP+1;let m2Q:=if a1=1 then 2*pQ+1 else 2*pQ
     refine Z138 c6 o b7 W0' B0 f7 j
      (m2P:=m2P) (m2Q:=m2Q) (pP:=pP) (pQ:=pQ) (a3:=a3) (b3:=b3) (a1:=a1) (b1:=b1)
      (by clear*- s hℓ_eq e g4;dsimp[m2P,m2Q,l];split_ifs <;> omega)
      (λ k hk=>f5 k (by clear*- hk s;dsimp[m2P,m2Q] at hk;split_ifs at hk <;> omega))
      (by clear*-;dsimp[m2P];split_ifs <;> omega) (by clear*-;dsimp[m2Q];split_ifs <;> omega)
      BP BQ b6 b4 e7' r
      (by clear*- w b5 t;dsimp[kP,l] at w ⊢;omega)
      (by clear*- w c3 a4 o b7 b9 b8 a6 v b5 c5 t;dsimp[kP,kQ,l] at w c3 ⊢;omega)
      t a5 a9 e9' ?_
     left;refine ⟨?_,?_⟩
     ·
      dsimp[m2P];split_ifs with h1
      · right;right;clear*- h1;omega
      · right;left;clear*-;omega
     ·
      dsimp[m2Q];split_ifs with h1
      · right;left;clear*-;omega
      · right;right;clear*- h1 c9;omega
    ·
     have g0:Z126 b=0:=by clear*- g4;omega
     have d2:(Z123 b).card=b.count 3:=by clear*- a8 u d7 g0;dsimp[Z125,Z126,Z127] at *;omega
     have d9:b=R (b.count 3) 3+{1}:=by
      obtain ⟨e1,_,_⟩:=Z129 a2
      have e3:Z123 b=R (b.count 3) 3:=by
       apply eq_replicate.mpr ⟨d2,λ x hx=>by
        rcases d4 x hx with rfl | rfl
        · exfalso;have j0:2∈(Z123 b).filter (λ y=>y%2=0):=mMf.mpr ⟨hx,rfl⟩;have h4:0< Z126 b:=cPe.mpr ⟨2,j0⟩;clear*- h4 g0;omega
        · rfl⟩
      conv_lhs=>rw[e1,e3,b8]
      rfl
     generalize hℓ2_def:b.count 3-h+1=ℓ2;have hℓ2_ge3:3<=ℓ2:=by clear*- hh e hℓ2_def;omega
     have hℓ2_lt:ℓ2< q:=by clear*- hh e d2 o hℓ2_def;omega
     have hℓ2_le:ℓ2<=(Z123 c).card:=by clear*- hh e d2 c0 hℓ2_def;omega
     obtain ⟨B0,BP,BQ,j,f9,b6,b4,r,v,t,a5,a9,_,_⟩ :=
      Z134 hc (by clear*- hℓ2_ge3;omega:0< ℓ2) hℓ2_lt b7 hℓ2_le
     have b5:=Z128 BP b6;have c5:=Z128 BQ b4
     have d1:(∑ k:Fin ℓ2,(B0 k-2))+2*ℓ2=∑ k:Fin ℓ2,B0 k:=by
      have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>show (B0 k-2)+2=B0 k by have:=j k;omega)
      rw[sD] at h1;simpa[fSn,sM,mC] using h1
     have f6:3*(B0 ⟨0,by clear*- hℓ2_ge3;omega⟩ - 2)<=∑ k:Fin ℓ2,(B0 k-2):=by
      calc 3*(B0 ⟨0,by clear*- hℓ2_ge3;omega⟩ - 2)<=ℓ2*(B0 ⟨0,by clear*- hℓ2_ge3;omega⟩ - 2):=Nat.mul_le_mul_right _ hℓ2_ge3
       _= ∑ _k:Fin ℓ2,(B0 ⟨0,by clear*- hℓ2_ge3;omega⟩ - 2):=by simp
       _<= ∑ k:Fin ℓ2,(B0 k-2):=sum_le_sum (λ k _=>Nat.sub_le_sub_right (f9 _ k (nZ _)) 2)
     let kP:=(p - ℓ2)-BP.length;let kQ:=(3*h)-kP;have f1:kP<=3*h:=by clear*- hh e d2 hℓ2_def hℓ2_lt b7 b9 a6 b8 v b5 c5 t a5 r d1;dsimp[kP];omega
     have a4:kP+kQ=2*1+3*(h-1)+1:=by clear*- hh f1;dsimp[kP,kQ];omega
     obtain ⟨pP,a3,a1,pQ,b3,b1,s,d3,c9,w,c3⟩ :=
      Z104 a4 (Or.inr (Or.inl ⟨rfl,Or.inl le_rfl⟩))
     let W0:Fin ℓ2->ℕ:=λ k=>if k.1< 2 then 2 else 3;have a7:∀ k,2<=W0 k:=λ k=>by dsimp[W0];split_ifs <;> decide
     have f4:ofList (ofFn W0)=R 2 2+R (ℓ2-2) 3:=by
      have h1:ofFn W0=List.replicate 2 2 ++ List.replicate (ℓ2-2) 3:=by
       apply lEg;· simp;clear*- hℓ2_ge3;omega
       · intro i h1 h2;simp only[W0,getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
      rw[h1,Z97,cR,cR]
     have e7:(∑ k,W0 k)+(2*pP+3*a3+a1)+(2*pQ+3*b3+b1)=p+q:=by have h1:=cA Multiset.sum f4;have h2:=cA Multiset.sum d9;have f2:b.sum=p+q:=hb.2.1;simp only[sum_coe,lSo,sum_add,mSr,mSs,sM] at h1 h2;clear*- e hℓ2_def h1 h2 f2 s d3 c9 hh;omega
     have e9':b+R (2*(pP+pQ)) 2 =
       ofList (ofFn W0)+R (2*(pP+pQ)+a3+b3) 3+R (a1+b1) 1:=by
      rw[d9,f4,s,c9,show R 1 1={1} from rfl]
      have e3:R (b.count 3) 3 =
        R (ℓ2-2) 3+R (2*1+a3+b3) 3:=by
       rw[<- rA];congr 1;clear*- e hℓ2_def d3 hh;omega
      rw[e3];abel
     have c4:(2*pP+3*a3+a1)+BP.length=p - ℓ2:=by clear*- b5 t w;dsimp[kP] at w;omega
     have d5:(2*pQ+3*b3+b1)+BQ.length=q - ℓ2:=by clear*- hℓ2_lt b7 e hh hℓ2_def b9 a6 d2 b8 v c4 w c3 a4;dsimp[kP,kQ] at w c3 a4;omega
     refine Z138 (by clear*- hℓ2_ge3;omega:0< ℓ2) hℓ2_lt b7 W0 B0 a7 j
      (m2P:=2*pP) (m2Q:=2*pQ) (pP:=pP) (pQ:=pQ) (a3:=a3) (b3:=b3) (a1:=a1) (b1:=b1)
      (by clear*- s hℓ2_ge3;omega) (λ k hk=>by dsimp[W0];rw[if_pos (by clear*- hk s;omega)]) le_rfl le_rfl
      BP BQ b6 b4 e7 r c4 d5
      t a5 a9 e9' ?_
     by_cases c2:pP=1
     ·
      by_cases f3:1<=3*a3+a1
      · left;exact ⟨Or.inr (Or.inr f3),Or.inl (by clear*- c2 s;omega)⟩
      ·
       right;left;refine ⟨by clear*- c2;omega,rfl,?_,Or.inl (by clear*- c2 s;omega)⟩
       have g9:p - ℓ2-BP.sum<=2:=by clear*- b5 c4 c2 f3;omega
       clear*- f6 g9;omega
     ·
      by_cases a2:1<=3*b3+b1
      · left;exact ⟨Or.inl (by clear*- c2 s;omega),Or.inr (Or.inr a2)⟩
      ·
       right;right;refine ⟨by clear*- c2 s;omega,rfl,?_,Or.inl (by clear*- c2 s;omega)⟩
       have g8:(∑ k:Fin ℓ2,(B0 k-2))-(p - ℓ2-BP.sum)<=2:=by clear*- d1 r c5 t a5 d5 c2 s a2;omega
       have f8:p - ℓ2-BP.sum<=∑ k:Fin ℓ2,(B0 k-2):=by clear*- a5;omega
       clear*- f6 g8 f8;omega
private lemma Z143:∃(y z:Perm (Fin 9)) (u v:Fin 9),¬ (y*z).SameCycle v u/\(∀ x:Fin 9,(y*z).SameCycle v x\/(y*z).SameCycle u x)/\oL (y*z) v=5/\oL (y*z) u=4/\fC y=R 3 3/\fC z=R 3 2+{3}/\z u=v/\z v=u:=by
 let y9:Perm (Fin 9):=swap 0 2*(swap 0 6*(swap 1 5*(swap 1 7*(swap 3 4*(swap 3 8*1)))));let z9:Perm (Fin 9):=swap 0 5*(swap 1 6*(swap 2 4*(swap 3 7*(swap 3 8*1))))
 let c2:Fin 9->Fin 9:=λ k =>
  if k.1< 5 then ⟨(k.1+1)%5,by omega⟩ else ⟨5+(k.1-5+1)%4,by omega⟩
 let b2:Fin 9->Fin 9:=λ k =>
  if k.1< 5 then ⟨(k.1+4)%5,by omega⟩ else ⟨5+(k.1-5+3)%4,by omega⟩
 let s:Perm (Fin 9):=⟨c2,b2,by decide,by decide⟩
 have i:y9*z9=s:=Equiv.ext (by decide)
 have w:∀(p:Perm (Fin 9)) (a b:Fin 9),p a=a->a≠b->¬ p.SameCycle a b:=by
  intro p a b c7 b9 r;obtain ⟨n,hn⟩:=r.exists_nat_pow_eq
  have a7:∀ m,(p^m) a=a:=λ m=>by
   induction m with | zero=>rfl | succ m ih=>rw[pow_succ',pM,ih,c7]
  exact b9 (by rw[<- hn,a7])
 have c0:fC (1:Perm (Fin 9))=R 9 1+0:=by simp[fC,fullCycleType]
 have q:∀(p:Perm (Fin 9)) (a b:Fin 9) (k:ℕ) (rest:MN),p a=a->p b=b->a≠b->fC p=R (k+2) 1+rest ->
   fC (swap a b*p)=R k 1+rest+{2}:=by
  intro p a b k rest ha hb b9 c1;have h1:=fcSm p (w p a b ha b9);rw[(Z8 p a).mpr ha,(Z8 p b).mpr hb,c1] at h1;have a6:R (k+2) 1=R k 1+{1,1}:=by rw[rA];rfl
  rw[a6] at h1;exact aC (b:=({1,1}:MN)) (by rw[h1];ac_rfl)
 have o:∀(p:Perm (Fin 9)) (a b c:Fin 9) (k:ℕ) (rest:MN),p a=a->p b=b->p c=c->a≠b->a≠c->b≠c->fC p=R (k+3) 1+rest ->
   fC (swap a c*(swap a b*p))=R k 1+rest+{3}:=by
  intro p a b c k rest ha hb hc c4 c3 c9 c1;let e:=swap a b*p
  have b8:fC e=R (k+1) 1+rest+{2} :=
   q p a b (k+1) rest ha hb c4 (by simpa[Nat.add_assoc] using c1)
  have b7:e a=b:=by simp[e,ha]
  have c5:e b=a:=by simp[e,hb]
  have b6:e c=c:=by simp[e,hc,sN c3.symm c9.symm]
  have c8:oL e a=2:=by
   have c6:Z0 e a={a,b}:=by
    ext x;simp only[Z1,mem_insert,Finset.mem_singleton];constructor
    ·
     intro r;obtain ⟨n,hn⟩:=r.exists_nat_pow_eq
     have a7:∀ m,(e^m) a=a\/(e^m) a=b:=λ m=>by
      induction m with
      | zero=>exact Or.inl rfl
      | succ m ih =>
       rcases ih with h | h
       · exact Or.inr (by rw[pow_succ',pM,h,b7])
       · exact Or.inl (by rw[pow_succ',pM,h,c5])
     rcases a7 n with h | h <;> [left;right] <;> rw[<- hn,h]
    ·
     rintro (rfl | rfl)
     · exact sR e _
     · exact scNp (k:=1) (by simpa using b7)
   unfold oL;rw[c6,card_pair c4]
  have h2:=fcSm e (λ h=>w e c a b6 c3.symm h.symm);rw[c8,(Z8 e c).mpr b6,b8] at h2;have a6:R (k+1) 1=R k 1+{1}:=by rw[rA];rfl
  have d0:({2,1}:MN)={2}+{1}:=rfl;rw[a6] at h2;exact aC (b:=({2,1}:MN)) (by rw[h2,d0];ac_rfl)
 have b5:fC y9=R 3 3:=by have h1:=o 1 3 8 4 6 0 rfl rfl rfl (by decide) (by decide) (by decide) c0;have h2:=o _ 1 7 5 3 (0+{3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1;have h3:=o _ 0 6 2 0 (0+{3}+{3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2;simpa[y9,show R 3 3=({3}+{3}+{3}:MN) from by decide] using h3
 have b4:fC z9=R 3 2+{3}:=by have h1:=o 1 3 8 7 6 0 rfl rfl rfl (by decide) (by decide) (by decide) c0;have h2:=q _ 2 4 4 (0+{3}) (by decide) (by decide) (by decide) h1;have h3:=q _ 1 6 2 (0+{3}+{2}) (by decide) (by decide) (by decide) h2;have h4:=q _ 0 5 0 (0+{3}+{2}+{2}) (by decide) (by decide) (by decide) h3;rw[h4,show R 3 2=({2}+{2}+{2}:MN) from rfl,mRz];simp only[zA,aCm,aA]
 have a5:∀ a:Fin 9,a.1< 5->(s a).1< 5:=by decide
 have a4:∀ a:Fin 9,5<=a.1->5<=(s a).1:=by decide
 have a9:∀ k:Fin 9,k.1< 5->(s^k.1) 0=k:=by decide
 have a8:∀ k:Fin 9,5<=k.1->(s^(k.1-5)) 5=k:=by decide
 have j:Z0 s 0=Finset.univ.filter (λ x:Fin 9=>x.1< 5):=by
  ext x;simp only[Z1,Finset.mem_filter,fMu,true_and];constructor
  ·
   intro r;obtain ⟨n,hn⟩:=r.exists_nat_pow_eq
   have a2:∀ m,((s^m) 0).1< 5:=λ m=>by
    induction m with | zero=>decide | succ m ih=>rw[pow_succ',pM];exact a5 _ ih
   rw[<- hn];exact a2 n
  · intro hx;exact scNp (k:=x.1) (a9 x hx)
 have t:Z0 s 5=Finset.univ.filter (λ x:Fin 9=>5<=x.1):=by
  ext x;simp only[Z1,Finset.mem_filter,fMu,true_and];constructor
  ·
   intro r;obtain ⟨n,hn⟩:=r.exists_nat_pow_eq
   have a2:∀ m,5<=((s^m) 5).1:=λ m=>by
    induction m with | zero=>decide | succ m ih=>rw[pow_succ',pM];exact a4 _ ih
   rw[<- hn];exact a2 n
  · intro hx;exact scNp (k:=x.1-5) (a8 x hx)
 refine ⟨y9,z9,5,0,?_,?_,?_,?_,b5,b4,by decide,by decide⟩
 · rw[i];intro h;have hm:(5:Fin 9)∈Z0 s 0:=Z1.mpr h;rw[j] at hm;simp at hm
 ·
  intro x;rw[i];by_cases hx:x.1< 5
  · left;rw[<- Z1,j];simp[hx]
  · right;rw[<- Z1,t];simp;omega
 · rw[i];unfold oL;rw[j];decide
 · rw[i];unfold oL;rw[t];decide
private lemma Z144 (h:ℕ) (r:1<=h) (k:ℕ):Rlz (12*h-3+2*k) {8*h-3+k,4*h+k} (R (4*h-1) 3+R k 2) (R (6*h-3+k) 2+{3}):=by
 have q:=Z94 9 5 4 3 3 3 (by omega) (by omega) Z143 (h-1) k;have hd:9+12*(h-1)+2*k=12*h-3+2*k:=by omega
 have i:5+8*(h-1)+k=8*h-3+k:=by omega
 have e:4+4*(h-1)+k=4*h+k:=by omega
 have o:3+4*(h-1)=4*h-1:=by omega
 have j:3+6*(h-1)+k=6*h-3+k:=by omega
 rwa[hd,i,e,o,j] at q
private lemma Z145 {p q h a k l l' pP pQ:ℕ} {b c:MN} (e0:q<=p) (e:q< p) (hℓ_lt:l< q) (w:2*h<=a) (t:1<=k) (hℓ_eq:l=a+k) (hℓ_ge4:4<=l) (d0:p+q=3*a+2*k) (d1:b=R a 3+R k 2) (hcard_ℓ:l+c.card+2*h=p+q) (o:Fin l->ℕ) (r BQ:List ℕ) (d9:∀ u∈r,1<=u) (d8:∀ u∈BQ,1<=u) (b6:(∑ j,o j)+r.sum+BQ.sum=p+q) (b7:l+r.length+BQ.length=c.card) (c4:r.sum<=p-l) (b2:p-l<=r.sum+∑ j,(o j-2)) (a6:ofList (ofFn o)+ofList r+ofList BQ=c) (a7:(∑ j:Fin l,(o j-2))+2*l=∑ j:Fin l,o j) (c7:r.length<=r.sum) (i:2*pP+1=(p-l)-r.length) (v:pP+pQ=h) (b8:1<=pQ) (hℓ'_def:l-1=l') (hℓ'_pos:0< l') (o':Fin l'->ℕ) (a5:∀ j,2<=o' j) (a9:ofList (ofFn o)={2}+ofList (ofFn o')) (s:(∑ j,o' j)+2=∑ j,o j) (a8:∑ j:Fin l',(o' j-2)=∑ j:Fin l,(o j-2)) (W0':Fin l'->ℕ) (b4:∀ j,2<=W0' j) (b5:∀ j:Fin l',j.1< 2*h+(k-1)->W0' j=2) (b9:ofList (ofFn W0')=R (2*h+(k-1)) 2+R (a-2*h) 3) (a2:(∑ j:Fin l',W0' j)+2*h+2=p+q) (c1:∑ j:Fin l',(W0' j-2)=a-2*h) (a4:3<=o' ⟨0,hℓ'_pos⟩->o' ⟨0,hℓ'_pos⟩=3/\r=[]/\3<=(p-l)-r.sum) (c0:1<=(p-l)-r.sum):Rlz (p+q) {p,q} b c:=by
 have c9':(∑ j,W0' j)+(2*1+(2*pP+3*0+0))+(2*0+(2*pQ+3*0+0))=p+q:=by clear*- a2 v;omega
 have a6':ofList (ofFn o')+ofList (2 :: r)+ofList BQ=c:=by rw[<- a6,a9,Z96];abel
 have d2':b+R (2*(pP+pQ)) 2 =
   ofList (ofFn W0')+R (1+0) 2 +
    R (2*(pP+pQ)+0+0) 3+R (0+0) 1:=by
  rw[d1,b9,v,mRz,aZ,aZ,aZ,
    show R 1 2={2} from rfl,rA (2*h) (k-1) 2]
  have e3:R k 2=R (k-1) 2+{2}:=by rw[show ({2}:MN)=R 1 2 from rfl,<- rA,nS t]
  have e2:R a 3=R (a-2*h) 3+R (2*h) 3:=by rw[<- rA,nS w]
  rw[e3,e2];abel
 have c2:(2 :: r).sum<=p-l':=by simp;clear*- c0 c4 hℓ'_def hℓ_ge4 hℓ_lt e;omega
 have c3:p-l'<=(2 :: r).sum+∑ j:Fin l',(o' j-2):=by simp;rw[a8];clear*- b2 a7 s hℓ'_def hℓ_ge4 hℓ_lt e;omega
 have d4:2*1+(2*pP+3*0+0)<=p-l':=by clear*- i hℓ'_def hℓ_ge4 hℓ_lt e;omega
 have d5:p-l'<=2*1+(2*pP+3*0+0)+∑ j:Fin l',(W0' j-2):=by rw[c1];clear*- i v c4 c7 b2 a7 s b6 d0 hℓ_eq hℓ'_def hℓ_ge4 hℓ_lt e t w hcard_ℓ b7;omega
 have c6:p-l'=0\/2*1+(2*pP+3*0+0)< p-l'\/(2 :: r).sum< p-l':=by
  by_cases c8:r.length=0
  · have:r=[]:=eN c8;subst this;right;right;simp;clear*- i hℓ'_def hℓ_ge4 hℓ_lt e;simp at i;omega
  · right;left;clear*- c8 i hℓ'_def hℓ_ge4 hℓ_lt e;omega
 have c5:q-l'=0\/p-l'< 2*1+(2*pP+3*0+0)+∑ j:Fin l',(W0' j-2) \/
   p-l'< (2 :: r).sum+∑ j:Fin l',(o' j-2):=by
  right;right;simp;rw[a8];clear*- b2 a7 s hℓ'_def hℓ_ge4 hℓ_lt e;omega
 have d3:o' ⟨0,hℓ'_pos⟩ - 2<=p-l'-(2 :: r).sum:=by
  by_cases h2:o' ⟨0,hℓ'_pos⟩=2
  · rw[h2];simp
  ·
   have h3:3<=o' ⟨0,hℓ'_pos⟩:=by have e1:=a5 ⟨0,hℓ'_pos⟩;clear*- h2 e1;omega
   obtain ⟨d6,_,d7⟩:=a4 h3;rw[d6];simp;clear*- d7 hℓ'_def hℓ_ge4 hℓ_lt e;omega
 refine Z115 hℓ'_pos (by clear*- hℓ'_def hℓ_ge4 hℓ_lt;omega) e0 W0' o' b4 a5
  (m2P:=2*pP) (m2Q:=2*pQ) (pP:=pP) (pQ:=pQ) (a3:=0) (b3:=0) (a1:=0) (b1:=0)
  (e2P:=1) (e2Q:=0) (by clear*- v w t hℓ_eq hℓ'_def;omega)
  (λ j hj=>b5 j (by clear*- hj v t;omega))
  (by clear*- v hℓ'_def hℓ_ge4 hℓ_eq w t;omega) le_rfl (2 :: r) BQ
  (λ x hx=>by rcases lC.mp hx with rfl | h;omega;exact d9 x h) d8
  c9' (by simp;clear*- b6 s;omega)
  (by simp;clear*- i hℓ'_def hℓ_ge4 hℓ_lt e;omega)
  (by clear*- i v hℓ'_def hℓ_ge4 hℓ_lt e hcard_ℓ b7;omega)
  d4 d5 c2 c3 c6 c5 a6' d2' ?_
 right;right;exact ⟨b8,rfl,rfl,d3,Or.inr (Or.inl (by clear*- hℓ'_def hℓ_ge4;omega))⟩
private lemma Z146 {p q h a k l:ℕ} {b c:MN} (hh:1<=h) (a2:q< p) (hℓ_lt:l< q) (_hk_pos:1<=k) (hℓ_eq:l=a+k) (hℓ_ge4:4<=l) (d5:p+q=3*a+2*k) (d6:b=R a 3+R k 2) (hcard_ℓ:l+c.card+2*h=p+q) (o:Fin l->ℕ) (e:List ℕ) (b2:∀ j,2<=o j) (c0:∀ i j:Fin l,i.1<=j.1->o i<=o j) (d2:∀ u∈e,1<=u) (c6:∀ u∈e,u<=2) (_hBP_le:e.length<=e.sum) (r:(∑ j,o j)+e.sum+([]:List ℕ).sum=p+q) (t:l+e.length+([]:List ℕ).length=c.card) (v:e.sum<=p-l) (c3:ofList (ofFn o)+ofList e+ofList []=c) (b4:(∑ j:Fin l,(o j-2))+2*l=∑ j:Fin l,o j) (c5:((p-l)-e.length)%2=1) (a6:(p-l)-e.sum=0) (b6:∑ j:Fin l,(o j-2)=1) (a9:∀(e' BQ':List ℕ),(∀ u∈e',1<=u)->(∀ u∈BQ',1<=u)->(∑ j,o j)+e'.sum+BQ'.sum=p+q->l+e'.length+BQ'.length=c.card->e'.sum<=p-l->p-l<=e'.sum+∑ j,(o j-2)->ofList (ofFn o)+ofList e'+ofList BQ'=c->((p-l)-e'.length)%2=0->Rlz (p+q) {p,q} b c):Rlz (p+q) {p,q} b c:=by
 by_cases c4:1∈e
 ·
  let e':=e.erase 1;have a7:ofList e'+{1}=ofList e:=by dsimp[e'];rw[<- Multiset.coe_erase];exact mEas (mem_coe.mpr c4)
  have c7':e'.length+1=e.length:=by have:=cA Multiset.card a7;simpa using this
  have b8':e'.sum+1=e.sum:=by have:=cA Multiset.sum a7;simpa using this
  refine a9 e' [1]
   (λ u hu=>d2 u (List.mem_of_mem_erase hu))
   (λ u hu=>by simp at hu;omega) ?_ ?_ ?_ ?_ ?_ ?_
  · simp at r ⊢;clear*- r b8';omega
  · simp at t ⊢;clear*- t c7';omega
  · clear*- v b8';omega
  · clear*- a6 b6 v b8';omega
  · rw[<- c3,<- a7];simp only[coe_nil,aZ,Z96];abel
  · clear*- c5 c7' v;omega
 ·
  have b9:∀ u∈e,u=2:=λ u hu=>by
   have h1:=d2 u hu;have h2:=c6 u hu;have c2:u≠1:=λ c8=>c4 (c8▸hu);omega
  have b7:ofList e=R e.length 2:=by have h1:e=List.replicate e.length 2:=eq_replicate_iff.mpr ⟨rfl,b9⟩;have h2:=cA ofList h1;rwa[cR] at h2
  have w:e.sum=2*e.length:=by have:=cA Multiset.sum b7;simpa[mC] using this
  have a8:o ⟨l-1,by omega⟩=3:=by
   have e1:o ⟨l-1,by omega⟩ - 2<=1:=by have:=Finset.single_le_sum (f:=λ i:Fin l=>o i-2) (λ _ _=>nZ _) (fMu ⟨l-1,by omega⟩);omega
   by_contra c2
   have d7:∀ j:Fin l,o j=2:=λ j=>by
    have hj:=j.2;have h1:=b2 j;have h2:=c0 j ⟨l-1,by omega⟩ (by simp;omega)
    clear*- h1 h2 e1 c2;omega
   have h0:∑ j:Fin l,(o j-2)=0:=sum_eq_zero (λ j _=>by rw[d7 j];rfl);omega
  have c1:∀ j:Fin l,j.1< l-1->o j=2:=λ j hj=>by
   have h1:=b2 j
   have d4:(o j-2)+(o ⟨l-1,by omega⟩ - 2)<=∑ i:Fin l,(o i-2):=by
    have c2:j≠⟨l-1,by omega⟩:=λ c8=>by have:=cA Fin.val c8;simp at this;omega
    have e0:({j,⟨l-1,by omega⟩}:Finset (Fin l)) ⊆ Finset.univ:=Finset.subset_univ _
    have d9:=Finset.sum_le_sum_of_subset (f:=λ i:Fin l=>o i-2) e0;rw[Finset.sum_pair c2] at d9;exact d9
   clear*- h1 d4 a8 b6;omega
  have d3:ofList (ofFn o)=R (l-1) 2+{3}:=by
   have h1:ofFn o=List.replicate (l-1) 2 ++ [3]:=by
    apply lEg;· simp;omega
    ·
     intro i h1 h2;by_cases d8:i< l-1
     · rw[getElem_append_left (by simp;exact d8)];simp[c1 ⟨i,by omega⟩ d8]
     ·
      have e2:i=l-1:=by simp at h1;omega
      subst e2;rw[List.getElem_append_right (by simp)];simp[a8]
   rw[h1,Z97,cR];rfl
  have s:e.length=2*h-1:=by simp at r t;clear*- a6 b6 b4 r t w hcard_ℓ hℓ_lt a2 v;omega
  have a4:a=4*h-1:=by simp at r t;clear*- a6 b6 b4 r t w s hcard_ℓ d5 hℓ_eq hℓ_lt a2 v;omega
  have a5:p=8*h-3+k:=by clear*- a6 w s hℓ_eq a4 hℓ_lt a2 v hh;omega
  have b5:q=4*h+k:=by simp at r;clear*- a6 b6 b4 r hℓ_eq a4 a5 hℓ_lt a2 v hh;omega
  have c9:p+q=12*h-3+2*k:=by clear*- a5 b5 hh;omega
  have d1:b=R (4*h-1) 3+R k 2:=by rw[d6,a4]
  have d0:c=R (6*h-3+k) 2+{3}:=by
   rw[<- c3,d3,b7];simp only[coe_nil,aZ];have e3:R (l-1) 2+R e.length 2=R (6*h-3+k) 2:=by rw[<- rA];congr 1;clear*- hℓ_eq a4 s hh;omega
   calc (R (l-1) 2+{3})+R e.length 2
    = (R (l-1) 2+R e.length 2)+{3}:=by abel
    _= _:=by rw[e3]
  rw[c9,a5,b5,d1,d0];exact Z144 h hh k
private lemma Z147 {p q h a k l:ℕ} {b c:MN} (hh:1<=h) (f6:q<=p) (r:q< p) (hℓ_lt:l< q) (a2:2*h<=a) (s:1<=k) (hℓ_eq:l=a+k) (hℓ_ge4:4<=l) (w:p+q=3*a+2*k) (d5:b=R a 3+R k 2) (hcard_ℓ:l+c.card+2*h=p+q) (o:Fin l->ℕ) (t BQ:List ℕ) (d3:∀ j,2<=o j) (c9:∀ i j:Fin l,i.1<=j.1->o i<=o j) (e1:o ⟨0,by omega⟩=2) (d6:∀ u∈t,1<=u) (c8:∀ u∈BQ,1<=u) (e4:∀ u∈t,u<=2) (a5:(∑ j,o j)+t.sum+BQ.sum=p+q) (a6:l+t.length+BQ.length=c.card) (a8:t.sum<=p-l) (d4:p-l<=t.sum+∑ j,(o j-2)) (c0:ofList (ofFn o)+ofList t+ofList BQ=c) (c1:(∑ j:Fin l,(o j-2))+2*l=∑ j:Fin l,o j) (e:((p-l)-t.length)%2=1) (d9:1<=∑ j:Fin l,(o j-2)) (d1:∀(t' BQ':List ℕ),(∀ u∈t',1<=u)->(∀ u∈BQ',1<=u)->(∑ j,o j)+t'.sum+BQ'.sum=p+q->l+t'.length+BQ'.length=c.card->t'.sum<=p-l->p-l<=t'.sum+∑ j,(o j-2)->ofList (ofFn o)+ofList t'+ofList BQ'=c->((p-l)-t'.length)%2=0->Rlz (p+q) {p,q} b c):Rlz (p+q) {p,q} b c:=by
 let kP:=(p-l)-t.length;let kQ:=2*h-kP;have a7:=Z128 t d6;have e0:=Z128 BQ c8;have b7:kP+kQ=2*h:=by clear*- r hℓ_lt hcard_ℓ a6 a7 e0 a8 d4 a5 c1;dsimp[kP,kQ];omega
 have e2:kQ%2=1:=by clear*- b7 e;omega
 generalize hℓ'_def:l-1=l';have hℓ'_pos:0< l':=by clear*- hℓ'_def hℓ_ge4;omega
 let o':Fin l'->ℕ:=λ j=>o ⟨j.1+1,by clear*- hℓ'_def hℓ_ge4;omega⟩
 have a9:∀ j,2<=o' j:=λ j=>d3 ⟨j.1+1,by clear*- hℓ'_def hℓ_ge4;omega⟩
 have d0:∀ j:Fin l',o' ⟨0,hℓ'_pos⟩<=o' j:=λ j =>
  c9 ⟨1,by clear*- hℓ_ge4;omega⟩ ⟨j.1+1,by clear*- hℓ'_def hℓ_ge4;omega⟩ (by dsimp;omega)
 have b2:ofList (ofFn o)={2}+ofList (ofFn o'):=by
  have h2:ofFn o=o ⟨0,by clear*- hℓ_ge4;omega⟩ :: ofFn o':=by
   apply lEg
   · simp;clear*- hℓ'_def hℓ_ge4;omega
   ·
    intro i h1' h2';cases i with
    | zero=>simp
    | succ i=>simp[o']
  rw[h2,e1,Z96]
 have v:(∑ j:Fin l',o' j)+2=∑ j:Fin l,o j:=by have:=cA Multiset.sum b2;simp only[sum_coe,lSo,sum_add,mSs] at this;clear*- this;omega
 have c7:∑ j:Fin l',(o' j-2)=∑ j:Fin l,(o j-2):=by
  have h1:(∑ j:Fin l',(o' j-2))+2*l'=∑ j:Fin l',o' j:=by have h2:=fCg rfl (λ j (_:j∈Finset.univ)=>nS (a9 j));rw[sD] at h2;simpa[fSn,sM,mC] using h2
  clear*- h1 v c1 hℓ'_def hℓ_ge4;omega
 let W0':Fin l'->ℕ:=λ j=>if j.1< 2*h+(k-1) then 2 else 3;have b9:∀ j,2<=W0' j:=λ j=>by dsimp[W0'];split_ifs <;> decide
 have c2:ofList (ofFn W0')=R (2*h+(k-1)) 2+R (a-2*h) 3:=by
  have h1:ofFn W0'=List.replicate (2*h+(k-1)) 2 ++ List.replicate (a-2*h) 3:=by
   apply lEg;· simp;clear*- hℓ'_def hℓ_eq a2 s;omega
   · intro i h1 h2;simp only[W0',getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
  rw[h1,Z97,cR,cR]
 have e9:(∑ j:Fin l',(W0' j-2))+2*l'=∑ j:Fin l',W0' j:=by have h1:=fCg rfl (λ j (_:j∈Finset.univ)=>nS (b9 j));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have a4:(∑ j:Fin l',W0' j)+2*h+2=p+q:=by have h1:=cA Multiset.sum c2;simp only[sum_coe,lSo,sum_add,mSr,sM] at h1;clear*- h1 w a2 s;omega
 have c3:∑ j:Fin l',(W0' j-2)=a-2*h:=by clear*- e9 a4 w hℓ'_def hℓ_eq a2 s;omega
 have b4:3<=o' ⟨0,hℓ'_pos⟩->o' ⟨0,hℓ'_pos⟩=3/\t=[]/\3<=(p-l)-t.sum:=by
  intro h3
  have f2:3*l'<=∑ j:Fin l',o' j:=by
   calc 3*l'=∑ _j:Fin l',(3:ℕ):=by simp[mC]
    _<= ∑ j:Fin l',o' j:=sum_le_sum (λ j _=>le_trans h3 (d0 j))
  have b6:∑ j:Fin l',o' j=3*l':=by clear*- f2 v a5 w hℓ_eq hℓ'_def hℓ_ge4 s;omega
  have f9:t.sum=0:=by clear*- b6 v a5 w hℓ_eq hℓ'_def hℓ_ge4 s;omega
  have c4:t=[]:=eN (Nat.eq_zero_of_le_zero (f9▸a7))
  have d7:o' ⟨0,hℓ'_pos⟩=3:=by
   by_contra g1
   have h4:4<=o' ⟨0,hℓ'_pos⟩:=by clear*- h3 g1;omega
   have f1:4*l'<=∑ j:Fin l',o' j:=by
    calc 4*l'=∑ _j:Fin l',(4:ℕ):=by simp[mC]
     _<= ∑ j:Fin l',o' j:=sum_le_sum (λ j _=>le_trans h4 (d0 j))
   clear*- f1 b6 hℓ'_def hℓ_ge4;omega
  have e3:3<=(p-l)-t.sum:=by
   have f8:BQ.sum=0:=by clear*- b6 v a5 w hℓ_eq hℓ'_def hℓ_ge4 s;omega
   have b5:BQ=[]:=eN (Nat.eq_zero_of_le_zero (f8▸e0));clear*- c4 b5 r hℓ_lt hcard_ℓ a6 e;subst c4 b5;simp at a6 ⊢;omega
  exact ⟨d7,c4,e3⟩
 by_cases d2:1<=(p-l)-t.sum
 ·
  exact Z145 (pP:=(kP-1) / 2) (pQ:=(kQ+1) / 2) f6 r hℓ_lt a2 s hℓ_eq hℓ_ge4 w d5 hcard_ℓ
   o t BQ d6 c8 a5 a6 a8 d4 c0 c1 a7
   (by clear*- e;dsimp[kP];omega) (by clear*- b7 e;dsimp[kP,kQ];omega)
   (by clear*- e2;omega)
   hℓ'_def hℓ'_pos
   o' a9 b2 v c7 W0' b9 (λ j hj=>by dsimp[W0'];rw[if_pos (by clear*- hj;omega)])
   c2 a4 c3 b4 d2
 ·
  have c6:(p-l)-t.sum=0:=by clear*- d2;omega
  by_cases b8:2<=∑ j:Fin l,(o j-2)\/1<=BQ.length
  ·
   have d8:o' ⟨0,hℓ'_pos⟩=2:=by
    by_contra g0
    have h3:3<=o' ⟨0,hℓ'_pos⟩:=by have:=a9 ⟨0,hℓ'_pos⟩;clear*- this g0;omega
    obtain ⟨_,_,f7⟩:=b4 h3;clear*- c6 f7;omega
   let pP:=(kP+1) / 2;let pQ:=(kQ-1) / 2;have c5:pP+pQ=h:=by clear*- b7 e;dsimp[pP,pQ];omega
   have f0':(∑ j,W0' j)+(2*0+(2*pP+3*0+0))+(2*1+(2*pQ+3*0+0))=p+q:=by clear*- a4 c5 b7 e;dsimp[pP,pQ];omega
   have c0':ofList (ofFn o')+ofList t+ofList (2 :: BQ)=c:=by rw[<- c0,b2,Z96];abel
   have f3':b+R (2*(pP+pQ)) 2 =
     ofList (ofFn W0')+R (0+1) 2 +
      R (2*(pP+pQ)+0+0) 3+R (0+0) 1:=by
    rw[d5,c2,c5,mRz,aZ,aZ,aZ,
      show R 1 2={2} from rfl,rA (2*h) (k-1) 2]
    have g5:R k 2=R (k-1) 2+{2}:=by rw[show ({2}:MN)=R 1 2 from rfl,<- rA,nS s]
    have g4:R a 3=R (a-2*h) 3+R (2*h) 3:=by rw[<- rA,nS a2]
    rw[g5,g4];abel
   have e5:t.sum<=p-l':=by clear*- a8 hℓ'_def hℓ_ge4 hℓ_lt r;omega
   have e6:p-l'<=t.sum+∑ j:Fin l',(o' j-2):=by rw[c7];clear*- c6 d9 a8 d4 hℓ'_def hℓ_ge4 hℓ_lt r;omega
   have f4:2*0+(2*pP+3*0+0)<=p-l':=by dsimp[pP,kP];clear*- e hℓ'_def hℓ_ge4 hℓ_lt r;omega
   have f5:p-l'<=2*0+(2*pP+3*0+0)+∑ j:Fin l',(W0' j-2):=by rw[c3];clear*- e a8 a7 d4 c1 v a5 w hℓ_eq hℓ'_def hℓ_ge4 hℓ_lt r s a2 hcard_ℓ a6;dsimp[pP,kP] at *;omega
   have e8:p-l'=0\/2*0+(2*pP+3*0+0)< p-l'\/t.sum< p-l':=by right;right;clear*- a8 hℓ'_def hℓ_ge4 hℓ_lt r;omega
   have e7:q-l'=0\/p-l'< 2*0+(2*pP+3*0+0)+∑ j:Fin l',(W0' j-2) \/
     p-l'< t.sum+∑ j:Fin l',(o' j-2):=by
    rcases b8 with g2 | c8'
    · right;right;rw[c7];clear*- c6 g2 a8 hℓ'_def hℓ_ge4 hℓ_lt r;omega
    · right;left;rw[c3];clear*- c8' e c6 a8 a7 w hℓ_eq hℓ'_def hℓ_ge4 hℓ_lt r a2 hcard_ℓ a6;dsimp[pP,kP] at *;omega
   refine Z115 (by clear*- hℓ'_def hℓ_ge4;omega:0< l') (by clear*- hℓ'_def hℓ_ge4 hℓ_lt;omega) f6 W0' o' b9 a9
    (m2P:=2*pP) (m2Q:=2*pQ) (pP:=pP) (pQ:=pQ) (a3:=0) (b3:=0) (a1:=0) (b1:=0)
    (e2P:=0) (e2Q:=1) (by clear*- c5 b7 e a2 s hℓ_eq hℓ'_def;omega) (λ j hj=>by dsimp[W0'];rw[if_pos (by clear*- hj c5 s;omega)])
    le_rfl (by clear*- c5 b7 e hℓ'_def hℓ_ge4 hℓ_eq a2 s;omega) t (2 :: BQ) d6
    (λ x hx=>by rcases lC.mp hx with rfl | h;omega;exact c8 x h)
    f0' (by simp;clear*- a5 v;omega)
    (by clear*- e hℓ'_def hℓ_ge4 hℓ_lt r;dsimp[pP,kP];omega)
    (by simp;clear*- b7 e hℓ'_def hℓ_ge4 hℓ_lt r hcard_ℓ a6;dsimp[pQ,kP,kQ] at *;omega)
    f4 f5 e5 e6 e8 e7 c0' f3' ?_
   right;left;exact ⟨by dsimp[pP];clear*- e;omega,rfl,rfl,by rw[d8];simp,Or.inr (Or.inl (by clear*- hℓ'_def hℓ_ge4;omega))⟩
  ·
   have g3:∑ j:Fin l,(o j-2)=1:=by clear*- d9 b8;omega
   have b5:BQ=[]:=eN (by clear*- b8;omega);subst b5
   exact Z146 hh r hℓ_lt s hℓ_eq hℓ_ge4 w d5 hcard_ℓ
    o t d3 c9 d6 e4 a7 a5 a6 a8 c0 c1 e c6 g3 d1
private lemma Z148 {p q h a k l:ℕ} {b c:MN} (hh:1<=h) (h7:q<=p) (a9:q< p) (hℓ_lt:l< q) (c5:2*h<=a) (d9:1<=k) (hℓ_eq:l=a+k) (hℓ_ge4:4<=l) (e2:p+q=3*a+2*k) (e3:b=R a 3+R k 2) (hc:Branch (p+q) c) (hcard_ℓ:l+c.card+2*h=p+q) (B0:Fin l->ℕ) (o BQ:List ℕ) (e9:∀ j,2<=B0 j) (h6:∀ u∈o,1<=u) (h5:∀ u∈BQ,1<=u) (e8:∀ u∈o,u<=2) (e7:∀ u∈BQ,u<=2) (b8:(∑ j,B0 j)+o.sum+BQ.sum=p+q) (d5:l+o.length+BQ.length=c.card) (g8:o.sum<=p-l) (h4:p-l<=o.sum+∑ j,(B0 j-2)) (b5:ofList (ofFn B0)+ofList o+ofList BQ=c) (g1:(∑ j:Fin l,(B0 j-2))+2*l=∑ j:Fin l,B0 j) (a2:((p-l)-o.length)%2=1) (a5:(2*h-((p-l)-o.length))%2=1) (g9:((p-l)-o.length)+(2*h-((p-l)-o.length))=2*h) (g7:∑ j:Fin l,(B0 j-2)=0) (b7:∀(o' BQ':List ℕ),(∀ u∈o',1<=u)->(∀ u∈BQ',1<=u)->(∑ j,B0 j)+o'.sum+BQ'.sum=p+q->l+o'.length+BQ'.length=c.card->o'.sum<=p-l->p-l<=o'.sum+∑ j,(B0 j-2)->ofList (ofFn B0)+ofList o'+ofList BQ'=c->((p-l)-o'.length)%2=0->Rlz (p+q) {p,q} b c):Rlz (p+q) {p,q} b c:=by
 let kP:=(p-l)-o.length;let kQ:=2*h-kP
 have e0:∀ j:Fin l,B0 j=2:=λ j=>by
  have h1:=e9 j
  have h2:B0 j-2<=∑ i:Fin l,(B0 i-2) :=
   Finset.single_le_sum (f:=λ i:Fin l=>B0 i-2) (λ _ _=>nZ _) (fMu j)
  omega
 have d2:ofList (ofFn B0)=R l 2:=by
  have h1:ofFn B0=List.replicate l 2:=by apply lEg;simp;intro i h1 _;simp[e0]
  rw[h1,cR]
 have c4:∀(L:List ℕ),(∀ u∈L,1<=u)->(∀ u∈L,u<=2)->ofList L=R (L.count 2) 2+R (L.count 1) 1 /\
   L.length=L.count 2+L.count 1/\L.sum=2*L.count 2+L.count 1:=by
  intro L h1 h2
  have hm:ofList L=R (L.count 2) 2+R (L.count 1) 1:=by
   induction L with
   | nil=>simp
   | cons x t ih =>
    have j3:=h1 x (by simp);have j2:=h2 x (by simp);have ht:=ih (λ u hu=>h1 u (lCo x hu)) (λ u hu=>h2 u (lCo x hu));rw[Z96,ht];by_cases hx:x=2
    ·
     subst hx;simp only[List.count_cons_self,List.count_cons_of_ne (by decide:(2:ℕ)≠1)]
     rw[rA (t.count 2) 1 2,show R 1 2={2} from rfl];abel
    ·
     have hx':x=1:=by omega
     subst hx';simp only[List.count_cons_self,List.count_cons_of_ne (by decide:(1:ℕ)≠2)]
     rw[rA (t.count 1) 1 1,show R 1 1={1} from rfl];abel
  refine ⟨hm,?_,?_⟩
  · have:=cA Multiset.card hm;simpa using this
  · have:=cA Multiset.sum hm;simpa[mC] using this
 obtain ⟨c1,b6,r⟩:=c4 o h6 e8;obtain ⟨c0,c2,a6⟩:=c4 BQ h5 e7;let u:=o.count 2;let s:=o.count 1;let v:=BQ.count 2;let w:=BQ.count 1;have e:o.sum=p-l:=by clear*- g8 h4 g7;omega
 have a8:BQ.sum=q-l:=by
  have g2:∑ j:Fin l,B0 j=2*l:=by rw[<- g1,g7,zA]
  clear*- b8 g2 e hℓ_lt a9;omega
 have a4:u=kP:=by dsimp[u,kP];clear*- b6 r e;omega
 have a7:v=kQ:=by dsimp[v,kQ,kP];clear*- b6 r e c2 a6 a8 hcard_ℓ d5 hℓ_lt a9;omega
 have c3:u+v=2*h:=by clear*- a4 a7 g9;omega
 have e6:1<=s+w:=by
  by_contra h0
  have e5:2 ∣ c.gcd:=Multiset.dvd_gcd.mpr λ x hx=>by
   rw[<- b5,d2,c1,c0] at hx;have f3:s=0:=by clear*- h0;omega
   have b2:w=0:=by clear*- h0;omega
   dsimp[s,w] at f3 b2;rw[f3,b2,mRz,aZ,aZ] at hx;simp only[mMa] at hx;rcases hx with (h1 | h2) | h3
   · rw[eq_of_mem_replicate h1]
   · rw[eq_of_mem_replicate h2]
   · rw[eq_of_mem_replicate h3]
  rw[hc.2.2.2] at e5;clear*- e5;omega
 by_cases b4:2<=s
 ·
  let o':=List.replicate (u+1) 2 ++ List.replicate (s-2) 1;let BQ':=List.replicate (v-1) 2 ++ List.replicate (w+2) 1
  refine b7 o' BQ'
   (λ x hx=>by simp[o'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
   (λ x hx=>by simp[BQ'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
   ?_ ?_ ?_ ?_ ?_ ?_
  · simp[o',BQ',mC];clear*- b8 r a6 b4 a7 a5;dsimp[u,v,s,w] at *;omega
  · simp[o',BQ'];clear*- d5 b6 c2 b4 a7 a5;dsimp[u,v,s,w] at *;omega
  · simp[o',mC];clear*- e r b4;dsimp[u,s] at *;omega
  · simp[o',mC];clear*- e r b4;dsimp[u,s] at *;omega
  ·
   rw[<- b5,c1,c0];simp only[o',BQ',Z97,cR];have c8:R (u+1) 2+R (v-1) 2=R u 2+R v 2:=by rw[<- rA,<- rA];congr 1;clear*- a7 a5;omega
   have c9:R (s-2) 1+R (w+2) 1=R s 1+R w 1:=by rw[<- rA,<- rA];congr 1;clear*- b4;omega
   calc ofList (ofFn B0)+(R (u+1) 2+R (s-2) 1)+(R (v-1) 2+R (w+2) 1)
    = ofList (ofFn B0)+(R (u+1) 2+R (v-1) 2) +
      (R (s-2) 1+R (w+2) 1):=by abel
    _= ofList (ofFn B0)+(R u 2+R v 2) +
      (R s 1+R w 1):=by rw[c8,c9]
    _= _:=by dsimp[u,v,s,w];abel
  · simp[o'];clear*- e r b4 a4 a2;dsimp[u,s,kP] at *;omega
 ·
  by_cases d3:2<=w
  ·
   let o':=List.replicate (u-1) 2 ++ List.replicate (s+2) 1;let BQ':=List.replicate (v+1) 2 ++ List.replicate (w-2) 1
   refine b7 o' BQ'
    (λ x hx=>by simp[o'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
    (λ x hx=>by simp[BQ'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
    ?_ ?_ ?_ ?_ ?_ ?_
   · simp[o',BQ',mC];clear*- b8 r a6 d3 a4 a2;dsimp[u,v,s,w] at *;omega
   · simp[o',BQ'];clear*- d5 b6 c2 d3 a4 a2;dsimp[u,v,s,w] at *;omega
   · simp[o',mC];clear*- e r a4 a2;dsimp[u,s] at *;omega
   · simp[o',mC];clear*- e r a4 a2;dsimp[u,s] at *;omega
   ·
    rw[<- b5,c1,c0];simp only[o',BQ',Z97,cR];have c8:R (u-1) 2+R (v+1) 2=R u 2+R v 2:=by rw[<- rA,<- rA];congr 1;clear*- a4 a2;omega
    have c9:R (s+2) 1+R (w-2) 1=R s 1+R w 1:=by rw[<- rA,<- rA];congr 1;clear*- d3;omega
    calc ofList (ofFn B0)+(R (u-1) 2+R (s+2) 1)+(R (v+1) 2+R (w-2) 1)
     = ofList (ofFn B0)+(R (u-1) 2+R (v+1) 2) +
       (R (s+2) 1+R (w-2) 1):=by abel
     _= ofList (ofFn B0)+(R u 2+R v 2) +
       (R s 1+R w 1):=by rw[c8,c9]
     _= _:=by dsimp[u,v,s,w];abel
   · simp[o'];clear*- e r a4 a2;dsimp[u,s,kP] at *;omega
  ·
   have d6:c=R (l+2*h) 2+R (s+w) 1:=by
    rw[<- b5,d2,c1,c0];have c8:R l 2+R u 2+R v 2=R (l+2*h) 2:=by rw[<- rA,<- rA];congr 1;clear*- c3;omega
    have c9:R s 1+R w 1=R (s+w) 1 :=
     (rA s w 1).symm
    calc R l 2+(R u 2+R s 1)+(R v 2+R w 1)
     = (R l 2+R u 2+R v 2) +
       (R s 1+R w 1):=by abel
     _= _:=by rw[c8,c9]
   have g0:a=4*h+(s+w):=by have g6:=cA Multiset.sum d6;have j0:c.sum=p+q:=hc.2.1;simp only[sum_add,mSr,sM,mul_one] at g6;clear*- g6 j0 e2 hℓ_eq;omega
   have d0:∀(uP s' vQ w' pP pQ a3 b3:ℕ),uP+vQ=2*h+1->s'+w'=s+w->2*uP+s'=p-(l-1)->2*vQ+w'=q-(l-1)->pP+pQ=h-1->a3+b3=1->2*pP+3*a3=uP->2*pQ+3*b3=vQ ->
     Rlz (p+q) {p,q} b c:=by
    intro uP s' vQ w' pP pQ a3 b3 c3' hs' e1' g5' c7' e4' h9' h8';generalize hℓ'_def:l-1=l';let W0':Fin l'->ℕ:=λ j=>if j.1< 2*(h-1)+k then 2 else 3;let B0':Fin l'->ℕ:=λ _=>2;let o':=List.replicate uP 2 ++ List.replicate s' 1;let BQ':=List.replicate vQ 2 ++ List.replicate w' 1
    have d1:ofList (ofFn W0') =
      R (2*(h-1)+k) 2+R (a-2*h+1) 3:=by
     have h1:ofFn W0'=List.replicate (2*(h-1)+k) 2 ++ List.replicate (a-2*h+1) 3:=by
      apply lEg;· simp;clear*- hℓ'_def hℓ_eq hℓ_ge4 hh c5;omega
      · intro i h1 h2;simp only[W0',getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
     rw[h1,Z97,cR,cR]
    have f0:ofList (ofFn B0')=R l' 2:=by
     have h1:ofFn B0'=List.replicate l' 2:=by apply lEg <;> simp[B0']
     rw[h1,cR]
    have f8':(∑ j,W0' j)+(2*pP+3*a3+0)+(2*pQ+3*b3+0)=p+q:=by have h1:=cA Multiset.sum d1;simp only[sum_coe,lSo,sum_add,mSr,sM] at h1;clear*- h1 e2 hh c5 c7' e4';omega
    have b8':(∑ j:Fin l',B0' j)+o'.sum+BQ'.sum=p+q:=by simp[B0',o',BQ'];clear*- hℓ'_def hℓ_lt a9 e1' g5';omega
    have b5':ofList (ofFn B0')+ofList o'+ofList BQ'=c:=by
     rw[f0,d6];simp only[o',BQ',Z97,cR];have c8:R l' 2+R uP 2+R vQ 2=R (l+2*h) 2:=by rw[<- rA,<- rA];congr 1;clear*- hℓ'_def hℓ_ge4 c3';omega
     have c9:R s' 1+R w' 1=R (s+w) 1:=by rw[<- rA,hs']
     calc R l' 2+(R uP 2+R s' 1)+(R vQ 2+R w' 1)
      = (R l' 2+R uP 2+R vQ 2) +
        (R s' 1+R w' 1):=by abel
      _= _:=by rw[c8,c9]
    have f9':b+R (2*(pP+pQ)) 2 =
      ofList (ofFn W0')+R (2*(pP+pQ)+a3+b3) 3+R (0+0) 1:=by
     rw[e3,d1,c7',mRz,aZ,rA (2*(h-1)) k 2]
     have j1:R a 3 =
       R (a-2*h+1) 3+R (2*(h-1)+a3+b3) 3:=by
      rw[<- rA];congr 1;clear*- hh c5 e4';omega
     rw[j1];abel
    refine Z138 (by clear*- hℓ'_def hℓ_ge4;omega:0< l') (by clear*- hℓ'_def hℓ_lt;omega) h7 W0' B0'
     (λ j=>by dsimp[W0'];split_ifs <;> omega) (λ _=>le_rfl)
     (m2P:=2*pP) (m2Q:=2*pQ+1) (pP:=pP) (pQ:=pQ) (a3:=a3) (b3:=b3) (a1:=0) (b1:=0)
     (by clear*- hℓ'_def hℓ_eq hh c5 d9 c7';omega) (λ j hj=>by dsimp[W0'];rw[if_pos (by clear*- hj c7' d9;omega)])
     le_rfl (by clear*- c7' hh;omega)
     o' BQ' (λ x hx=>by simp[o'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
     (λ x hx=>by simp[BQ'] at hx;rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega)
     f8' b8' (by simp[o'];clear*- hℓ'_def e1' h9';omega) (by simp[BQ'];clear*- hℓ'_def g5' h8';omega)
     (by simp[o'];clear*- hℓ'_def e1';omega) (by simp[o',B0'];clear*- hℓ'_def e1';omega)
     b5' f9' ?_
    by_cases f4:pP=0
    · left;exact ⟨Or.inl f4,Or.inr (Or.inl (by clear*- hℓ'_def hℓ_ge4;omega))⟩
    · right;left;exact ⟨by clear*- f4;omega,rfl,by simp[B0'],Or.inr (Or.inl (by clear*- hℓ'_def hℓ_ge4;omega))⟩
   by_cases d4:w=1
   ·
    have g4:3<=u:=by clear*- e a8 r a6 a9 hℓ_lt b4 d4 a4 a2 a7 a5;dsimp[u,v,s,w] at *;omega
    exact d0 u (s+1) (v+1) 0 ((u-3) / 2) ((v+1) / 2) 1 0
     (by clear*- c3;omega) (by clear*- d4;omega)
     (by clear*- e r hℓ_ge4 hℓ_lt a9;dsimp[u,s] at *;omega)
     (by clear*- a8 a6 d4 hℓ_ge4 hℓ_lt;dsimp[v,w] at *;omega)
     (by clear*- c3 g4 a4 a2 a7 a5;omega) rfl
     (by clear*- g4 a4 a2;omega) (by clear*- a7 a5;omega)
   ·
    have b2:w=0:=by clear*- d3 d4;omega
    have c6:s=1:=by clear*- e6 b4 b2;omega
    by_cases f1:3<=v
    ·
     exact d0 (u+1) 0 v 1 ((u+1) / 2) ((v-3) / 2) 0 1
      (by clear*- c3;omega) (by clear*- c6 b2;omega)
      (by clear*- e r c6 hℓ_ge4 hℓ_lt a9;dsimp[u,s] at *;omega)
      (by clear*- a8 a6 b2 hℓ_ge4 hℓ_lt;dsimp[v,w] at *;omega)
      (by clear*- c3 f1 a4 a2 a7 a5;omega) rfl
      (by clear*- a4 a2;omega) (by clear*- f1 a7 a5;omega)
    ·
     have g3:v=1:=by clear*- f1 a7 a5;omega
     have f2:u=2*h-1:=by clear*- c3 g3;omega
     have b9:a=4*h+1:=by clear*- g0 c6 b2;omega
     have d8:p=8*h+k:=by clear*- e r f2 c6 hℓ_eq b9 hℓ_lt a9;dsimp[u,s] at *;omega
     have d7:q=4*h+3+k:=by clear*- a8 a6 g3 b2 hℓ_eq b9 hℓ_lt;dsimp[v,w] at *;omega
     have f5:p+q=12*h+3+2*k:=by clear*- d8 d7;omega
     have f7:b=R (4*h+1) 3+R k 2:=by rw[e3,b9]
     have f6:c=R (6*h+1+k) 2+{1}:=by rw[d6,c6,b2,show R (1+0) 1={1} from rfl];congr 2;clear*- hℓ_eq b9;omega
     rw[f5,d8,d7,f7,f6];exact Z95 h hh k
lemma Z149 {p q h:ℕ} {b c:MN} (hh:1<=h) (h6:2<=q) (c2:q<=p) (f6:Nat.gcd p q=1) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (a7:b.card+c.card+2*h=p+q) (j2:b.card<=c.card) (e:b.count 1=0) (b8:Z124 b=0) (f3:(Z123 b).card< q) (f4:(Z123 b).card<=(Z123 c).card):Rlz (p+q) {p,q} b c:=by
 classical
 have e0:∀ x∈b,1<=x:=λ x hx=>hb.1 x hx
 have c6:q< p:=by
  by_contra h8
  have h9:p=q:=by clear*- h8 c2;omega
  subst h9;rw[Nat.gcd_self] at f6;clear*- f6 h6;omega
 obtain ⟨f9,o,f8⟩:=Z129 e0;obtain ⟨e4,c3,s,c0⟩:=Z130 (Z123 b) (λ x hx=>(mMf.mp hx).2);rw[Z131] at s;have h3:=Z133 hb a7;generalize c9:b.count 3=a;generalize b5:Z126 b=k;generalize hℓ_def:(Z123 b).card=l;have hℓ_lt:l< q:=hℓ_def▸f3;have hℓ_le:l<=(Z123 c).card:=hℓ_def▸f4;have hb_card_ℓ:b.card=l:=by rw[<- hℓ_def,o,e,aZ]
 have a8:2*h<=a:=by rw[<- c9];clear*- h3 j2 s b8 c0 e;dsimp[Z125,Z124] at *;omega
 have hℓ_eq:l=a+k:=by rw[<- hℓ_def,<- c9,<- b5];clear*- c3 s b8 c0;dsimp[Z126,Z125,Z124] at *;omega
 have b6:p+q=3*a+2*k:=by have j1:b.sum=p+q:=hb.2.1;rw[<- c9,<- b5];clear*- j1 f8 e4 c3 s b8 c0 e;dsimp[Z126,Z125,Z124] at *;omega
 have a2:1<=k:=by
  by_contra hk0
  have e7:3 ∣ b.gcd:=Multiset.dvd_gcd.mpr λ x hx=>by
   have g4:=e0 x hx;have e6:x≠1:=λ h1=>by subst h1;have e3:=count_pos.mpr hx;clear*- e3 e;omega
   have f2:x∈Z123 b:=mMf.mpr ⟨hx,by clear*- g4 e6;omega⟩
   have d9:(x-2) / 2<=((Z123 b).map (λ y=>(y-2) / 2)).sum :=
    single_le_sum (λ _ _=>nZ _) _ (mem_map_of_mem _ f2)
   change (x-2) / 2<=Z124 b at d9;have g9:x≠2:=λ h2=>by subst h2;have e3:0< Z126 b:=cPe.mpr ⟨2,mMf.mpr ⟨f2,rfl⟩⟩;clear*- e3 b5 hk0;omega
   have h4:x=3:=by clear*- g4 e6 g9 d9 b8;omega
   rw[h4]
  rw[hb.2.2.2] at e7;clear*- e7;omega
 have g0:3<=a:=by clear*- b6 hℓ_eq hℓ_lt c6;omega
 have hℓ_ge4:4<=l:=by clear*- hℓ_eq g0 a2;omega
 have d5:b=R a 3+R k 2:=by
  have d2:∀ x∈Z123 b,x=2\/x=3:=λ x hx=>by
   have h5:2<=x:=(mMf.mp hx).2
   have d9:(x-2) / 2<=((Z123 b).map (λ y=>(y-2) / 2)).sum :=
    single_le_sum (λ _ _=>nZ _) _ (mem_map_of_mem _ hx)
   change (x-2) / 2<=Z124 b at d9;clear*- h5 d9 b8;omega
  have d8:=filter_add_not (λ x=>x%2=0) (Z123 b)
  have g7:(Z123 b).filter (λ x=>x%2=0)=R k 2:=by
   apply eq_replicate.mpr ⟨b5,λ x hx=>by
    obtain ⟨h1,h2⟩:=mMf.mp hx;rcases d2 x h1 with rfl | rfl <;> (clear*- h2;omega)⟩
  have g1:(Z123 b).filter (λ x=>¬ x%2=0)=R a 3:=by
   have j0:((Z123 b).filter (λ x=>¬ x%2=0)).card=a:=by have g6:=cA Multiset.card d8;rw[card_add,g7,mCr] at g6;clear*- g6 hℓ_def hℓ_eq;omega
   apply eq_replicate.mpr ⟨j0,λ x hx=>by
    obtain ⟨h1,h2⟩:=mMf.mp hx;rcases d2 x h1 with rfl | rfl <;> (clear*- h2;omega)⟩
  rw[f9,e,mRz,aZ,<- d8,g7,g1];abel
 have hℓ_pos:0< l:=by clear*- hℓ_ge4;omega
 obtain ⟨B0,BP,BQ,a4,d1,b4,b2,r,a5,a6,a9,b7,d7,d6⟩ :=
  Z134 hc hℓ_pos hℓ_lt c2 hℓ_le
 have t:B0 ⟨0,hℓ_pos⟩=2:=by
  by_contra h7
  have h0:∀ j:Fin l,3<=B0 j:=λ j=>by have h1:=d1 ⟨0,hℓ_pos⟩ j (nZ _);have h2:=a4 ⟨0,hℓ_pos⟩;clear*- h1 h2 h7;omega
  have e8:3*l<=∑ j:Fin l,B0 j:=by
   calc 3*l=∑ _j:Fin l,(3:ℕ):=by simp[mC]
    _<= ∑ j:Fin l,B0 j:=sum_le_sum (λ j _=>h0 j)
  clear*- e8 r b6 hℓ_eq a2;omega
 have d3:∀ u∈BP,u<=2:=λ u hu=>t▸d7 u hu;have f1:∀ u∈BQ,u<=2:=λ u hu=>t▸d6 u hu;have c5:(∑ j:Fin l,(B0 j-2))+2*l=∑ j:Fin l,B0 j:=by have h1:=fCg rfl (λ j (_:j∈Finset.univ)=>nS (a4 j));rw[sD] at h1;simpa[fSn,sM,mC] using h1
 have v:∀(BP' BQ':List ℕ),(∀ u∈BP',1<=u)->(∀ u∈BQ',1<=u)->(∑ j,B0 j)+BP'.sum+BQ'.sum=p+q->l+BP'.length+BQ'.length=c.card->BP'.sum<=p-l->p-l<=BP'.sum+∑ j,(B0 j-2)->ofList (ofFn B0)+ofList BP'+ofList BQ'=c->((p-l)-BP'.length)%2=0 ->
   Rlz (p+q) {p,q} b c:=by
  intro BP' BQ' b4' b2' r' a5' a6' a9' b7' c4;have b9':=Z128 BP' b4';have d0':=Z128 BQ' b2';let w':=(p-l)-BP'.length;let kQ':=2*h-w';have c7':w'+kQ'=2*h:=by clear*- a7 hℓ_def hℓ_lt c2 a5' b9' d0' a6' a9' r' c5 o e;dsimp[w',kQ'];omega
  let pP:=w' / 2;let pQ:=kQ' / 2;have d4:pP+pQ=h:=by clear*- c7' c4;dsimp[pP,pQ];omega
  let W0:Fin l->ℕ:=λ j=>if j.1< 2*h+k then 2 else 3;have f0:∀ j,2<=W0 j:=λ j=>by dsimp[W0];split_ifs <;> decide
  have e1:ofList (ofFn W0)=R (2*h+k) 2+R (a-2*h) 3:=by
   have h1:ofFn W0=List.replicate (2*h+k) 2 ++ List.replicate (a-2*h) 3:=by
    apply lEg;· simp;clear*- hℓ_eq a8;omega
    · intro i h1 h2;simp only[W0,getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
   rw[h1,Z97,cR,cR]
  have g2:(∑ j,W0 j)+(2*pP+3*0+0)+(2*pQ+3*0+0)=p+q:=by have h1:=cA Multiset.sum e1;simp only[sum_coe,lSo,sum_add,mSr,sM] at h1;clear*- h1 b6 a8 d4;omega
  have g3':b+R (2*(pP+pQ)) 2 =
    ofList (ofFn W0)+R (2*(pP+pQ)+0+0) 3+R (0+0) 1:=by
   rw[d5,e1,d4,mRz,aZ,aZ,aZ,rA (2*h) k 2];have g1:R a 3=R (a-2*h) 3+R (2*h) 3:=by rw[<- rA,nS a8]
   rw[g1];abel
  have c8':(2*pP+3*0+0)+BP'.length=p-l:=by
   have e5:∀ {p l BPl BPs w':ℕ},BPl<=BPs->BPs<=p-l->w'=(p-l)-BPl ->
     w'%2=0->(2*(w' / 2)+3*0+0)+BPl=p-l:=by clear*-;omega
   exact e5 b9' a6' rfl c4
  have f7':(2*pQ+3*0+0)+BQ'.length=q-l:=by
   have g8:l+(l+BP'.length+BQ'.length)+2*h=p+q:=by clear*- a7 hℓ_def o e a5';omega
   have e5:∀ {p q l BPl BQl h w' kQ':ℕ},l< q->q<=p->l+(l+BPl+BQl)+2*h=p+q->w'+BPl=p-l->w'+kQ'=2*h ->
     w'%2=0->(2*(kQ' / 2)+3*0+0)+BQl=q-l:=by clear*-;omega
   exact e5 (w':=w') (kQ':=kQ') hℓ_lt c2 g8 (by clear*- c8' c4;dsimp[pP] at c8';omega) c7' c4
  refine Z138 (by clear*- hℓ_ge4;omega:0< l) hℓ_lt c2 W0 B0 f0 a4
   (m2P:=2*pP) (m2Q:=2*pQ+1) (pP:=pP) (pQ:=pQ) (a3:=0) (b3:=0) (a1:=0) (b1:=0)
   (by clear*- hℓ_eq a8 a2 d4;omega)
   (λ j hj=>by dsimp[W0];rw[if_pos (by clear*- hj d4 a2;omega)]) le_rfl (Nat.le_succ _)
   BP' BQ' b4' b2' g2 r' c8' f7'
   a6' a9' b7' g3' ?_
  by_cases f5:pP=0
  · left;exact ⟨Or.inl f5,Or.inr (Or.inl (by clear*- hℓ_ge4;omega))⟩
  · right;left;exact ⟨by clear*- f5;omega,rfl,by rw[t];simp,Or.inr (Or.inl (by clear*- hℓ_ge4;omega))⟩
 let w:=(p-l)-BP.length;let kQ:=2*h-w;have b9:=Z128 BP b4;have d0:=Z128 BQ b2;have c7:w+kQ=2*h:=by clear*- a7 hℓ_def o e hℓ_lt c2 a5 b9 d0 a6 a9 r c5;dsimp[w,kQ];omega
 by_cases g5:w%2=0
 · exact v BP BQ b4 b2 r a5 a6 a9 b7 g5
 ·
  have c1:w%2=1:=by clear*- g5;omega
  have e9:kQ%2=1:=by clear*- c7 c1;omega
  by_cases e2:1<=∑ j:Fin l,(B0 j-2)
  ·
   exact Z147 hh c2 c6 hℓ_lt a8 a2 hℓ_eq hℓ_ge4 b6 d5 (by clear*- a7 hℓ_def o e;omega)
    B0 BP BQ a4 d1 t b4 b2 d3 r a5 a6 a9 b7 c5 c1 e2 v
  ·
   exact Z148 hh c2 c6 hℓ_lt a8 a2 hℓ_eq hℓ_ge4 b6 d5 hc (by clear*- a7 hℓ_def o e;omega)
    B0 BP BQ a4 b4 b2 d3 f1 r a5 a6 a9 b7 c5 c1 e9 c7 (by clear*- e2;omega) v
lemma Z150 {l:ℕ} {b:MN} (c5:∀ u∈b,2<=u) {x t3 p33:ℕ} (hℓ_eq:l=b.card+1-t3) (e:x∈b) (b5:5<=x) (c4:t3<=(b.erase x).count 3) (c6:2*p33<=Z125 (b.erase x)-t3):∃ W0:Fin l->ℕ,(∀ k,2<=W0 k)/\W0 ⟨0,by have:=cPe.mpr ⟨x,e⟩;have:=count_le_card 3 (b.erase x);rw[card_erase_of_mem e,Nat.pred_eq_sub_one] at this;omega⟩=x-3/\W0 ⟨1,by have:=cPe.mpr ⟨x,e⟩;have:=count_le_card 3 (b.erase x);rw[card_erase_of_mem e,Nat.pred_eq_sub_one] at this;omega⟩=2/\(∀ k:Fin l,2<=k.1->k.1< 2+2*p33->3<=W0 k/\W0 k%2=1)/\b+{x-3,2}=ofList (ofFn W0)+{x}+R t3 3/\(∑ k,W0 k)+3*t3+1=b.sum/\∑ k:Fin l,((W0 k-(if 2<=k.1/\k.1< 2+2*p33 then 3 else 2)) / 2)=Z124 b-(if x%2=1 then 1 else 2):=by
 classical
 let b':=b.erase x;have s:∀ u∈b',2<=u:=λ u hu=>c5 u (mMe hu);have c2:∀ u∈b',1<=u:=λ u hu=>le_trans (by decide) (s u hu);have q:Z123 b'=b':=filter_eq_self.mpr s;have b8:b'.count 1=0:=count_eq_zero.mpr λ t=>by have h:=s 1 t;clear*- h;omega
 have b7:Z123 b=b:=filter_eq_self.mpr c5;have o:b'+{x}=b:=mEas e;have a2:b'.card+1=b.card:=by have:=cA Multiset.card o;simpa using this
 have w:t3<=b'.card:=le_trans c4 (count_le_card 3 b');have hℓ_split:l=(b'.card-t3)+2:=by clear*- hℓ_eq a2 w;omega
 obtain ⟨Wr,a9,b9,a6,r,c0⟩ :=
  Z137 (l:=b'.card-t3) c2 (by rw[q]) c4 c6
 simp only[b8,mRz,aZ] at a6 r
 let W0:Fin l->ℕ:=λ k =>
  if h0:k.1=0 then x-3
  else if t:k.1=1 then 2
  else Wr ⟨k.1-2,by have:=k.2;clear*- h0 t this hℓ_split;omega⟩
 have a4:ofFn W0=(x-3) :: 2 :: ofFn Wr:=by
  apply lEg
  · simp;clear*- hℓ_split;omega
  ·
   intro i t h2;rcases i with _ | _ | i
   · simp[W0]
   · simp[W0]
   · simp[W0]
 have v:ofList (ofFn W0)={x-3,2}+ofList (ofFn Wr):=by rw[a4,Z96,Z96];simp only[iC,<- singleton_add];abel
 have b4:∀ k,2<=W0 k:=λ k=>by
  dsimp[W0];split_ifs
  · clear*- b5;omega
  · exact le_rfl
  · exact a9 _
 have c3:b+{x-3,2}=ofList (ofFn W0)+{x}+R t3 3:=by
  conv_lhs=>rw[<- o,<- a6]
  rw[v];abel
 have b2:(∑ k,W0 k)+3*t3+1=b.sum:=by have t:=cA Multiset.sum v;have h2:=cA Multiset.sum o;simp only[sum_coe,lSo,sum_add,iC,sum_cons,mSs] at t h2;clear*- t h2 r b5;omega
 have c1:∑ k:Fin l,((W0 k-(if 2<=k.1/\k.1< 2+2*p33 then 3 else 2)) / 2) =
   Z124 b-(if x%2=1 then 1 else 2):=by
  have t:(ofFn (λ k:Fin l=>(W0 k-(if 2<=k.1/\k.1< 2+2*p33 then 3 else 2)) / 2)) =
    ((x-3-2) / 2) :: 0 :: ofFn (λ j:Fin (b'.card-t3)=>(Wr j-(if j.1< 2*p33 then 3 else 2)) / 2):=by
   apply lEg
   · simp;clear*- hℓ_split;omega
   ·
    intro i b6 d2;rcases i with _ | _ | i
    · simp[W0]
    · simp[W0]
    ·
     simp only[getElem_ofFn,List.getElem_cons_succ,W0];have c8:¬ (i+2=0):=Nat.succ_ne_zero _
     have c7:¬ (i+2=1):=by clear*-;omega
     rw[dif_neg c8,dif_neg c7];simp only[List.length_ofFn] at b6;have c9:(2<=i+2/\i+2< 2+2*p33)↔i< 2*p33:=by clear*-;omega
     have d0:(⟨i+1+1-2,by clear*- b6 hℓ_split;omega⟩:Fin (b'.card-t3))=⟨i,by clear*- b6 hℓ_split;omega⟩:=Fin.ext (by dsimp;clear*-;omega)
     simp only[c9,d0]
  have a7:∑ k:Fin l,((W0 k-(if 2<=k.1/\k.1< 2+2*p33 then 3 else 2)) / 2) =
    (x-5) / 2+Z124 b':=by
   rw[<- lSo,t];simp only[List.sum_cons,zA,lSo,c0];have:x-3-2=x-5:=by clear*-;omega
   rw[this]
  have a8:Z124 b=Z124 b'+(x-2) / 2:=by dsimp[Z124];rw[b7,q,<- o];simp
  rw[a7,a8];clear*- b5;split_ifs <;> omega
 refine ⟨W0,b4,by simp[W0],by simp[W0],?_,c3,b2,c1⟩
 intro k a5 d1;dsimp[W0];rw[dif_neg (by clear*- a5;omega),dif_neg (by clear*- a5;omega)];exact b9 ⟨k.1-2,by have:=k.2;clear*- a5 this hℓ_split;omega⟩ (by dsimp;clear*- a5 d1;omega)
lemma Z151 {l:ℕ} {b:MN} (b6:∀ u∈b,2<=u) {t3:ℕ} (hℓ_eq:l=b.card+1-t3) (h4:4∈b) (h3:3∈b) (b5:t3<=((b.erase 4).erase 3).count 3):∃ W0:Fin l->ℕ,(∀ k,2<=W0 k)/\(∀ k:Fin l,k.1< 3->W0 k=2)/\b+R 3 2=ofList (ofFn W0)+{3,4}+R t3 3/\(∑ k,W0 k)+3*t3+1=b.sum/\∑ k:Fin l,(if k.1< 3 then 0 else (W0 k-2) / 2)=Z124 b-1:=by
 classical
 have b4:3∈b.erase 4:=(mem_erase_of_ne (by decide:(3:ℕ)≠4)).mpr h3
 let b':=(b.erase 4).erase 3;have q:∀ u∈b',2<=u:=λ u hu=>b6 u (mMe (mMe hu));have a9:∀ u∈b',1<=u:=λ u hu=>by have:=q u hu;omega
 have o:Z123 b'=b':=filter_eq_self.mpr q;have a6:b'.count 1=0:=count_eq_zero.mpr λ t=>by have:=q 1 t;omega
 have a5:Z123 b=b:=filter_eq_self.mpr b6;have e:b'+{3,4}=b:=by have t:=mEas b4;have h2:=mEas h4;have c3:({3,4}:MN)={3}+{4}:=rfl;rw[c3,<- aA,t,h2]
 have b8:b'.card+2=b.card:=by have:=cA Multiset.card e;simpa using this
 have b7:t3<=b'.card:=le_trans b5 (count_le_card 3 b');have hℓ_split:l=(b'.card-t3)+3:=by omega
 obtain ⟨Wr,a2,_,v,w,a7⟩ :=
  Z137 (l:=b'.card-t3) (p33:=0) a9 (by rw[o]) b5 (by omega)
 simp only[a6,mRz,aZ] at v w;let W0:Fin l->ℕ:=λ k=>if h:k.1< 3 then 2 else Wr ⟨k.1-3,by omega⟩
 have s:ofFn W0=List.replicate 3 2 ++ ofFn Wr:=by
  apply lEg
  · simp;omega
  · intro i c2 c1;simp only[W0,getElem_ofFn,getElem_append,lLr,getElem_replicate]
 have r:ofList (ofFn W0)=R 3 2+ofList (ofFn Wr):=by rw[s,Z97,cR]
 have b2:b+R 3 2=ofList (ofFn W0)+{3,4}+R t3 3:=by
  conv_lhs=>rw[<- e,<- v]
  rw[r];abel
 have a4:(∑ k,W0 k)+3*t3+1=b.sum:=by have t:=cA Multiset.sum r;have h2:=cA Multiset.sum e;simp only[sum_coe,lSo,sum_add,mSr,iC,sum_cons,mSs,sM] at t h2;omega
 have a8:∑ k:Fin l,(if k.1< 3 then 0 else (W0 k-2) / 2)=Z124 b-1:=by
  have t:ofFn (λ k:Fin l=>if k.1< 3 then 0 else (W0 k-2) / 2) =
    List.replicate 3 0 ++ ofFn (λ j:Fin (b'.card-t3)=>(Wr j-2) / 2):=by
   apply lEg
   · simp;omega
   · intro i c2 c1;simp only[W0,getElem_ofFn,getElem_append,lLr,getElem_replicate];split_ifs <;> rfl
  have b9:∑ k:Fin l,(if k.1< 3 then 0 else (W0 k-2) / 2)=Z124 b':=by rw[<- lSo,t,sum_append,List.sum_replicate,smul_zero,zA,lSo];simpa using a7
  have c0:Z124 b=Z124 b'+1:=by dsimp[Z124];rw[a5,o,<- e];simp
  omega
 exact ⟨W0,λ k=>by dsimp[W0];split_ifs;omega;exact a2 _,
  λ k hk=>by dsimp[W0];rw[dif_pos hk],b2,a4,a8⟩
lemma Z152 {p q h x p33 t2:ℕ} {b c:MN} (hh:1<=h) (a4:2<=q) (c6:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (b9:b.card+c.card+2*h=p+q) (b7:b.count 1=0) (o:b.card+1=q) (b8:q<=(Z123 c).card) (s:x∈b) (c2:5<=x) (w:p33+t2=h-1) (e:2*p33<=Z125 (b.erase x)) (b2:t2<=Z124 b-(if x%2=1 then 1 else 2)):Rlz (p+q) {p,q} b c:=by
 classical
 have c3:∀ u∈b,2<=u:=λ u hu=>by
  have h1:=hb.1 u hu;have c4:u≠1:=λ d0=>by subst d0;have:=count_pos.mpr hu;clear*- this b7;omega
  clear*- h1 c4;omega
 obtain ⟨W0,a9,c1,c0,b4,a5,j,b5⟩ :=
  Z150 (l:=q) (t3:=0) (p33:=p33) c3 (by clear*- o;omega) s c2 (nZ _) (by simpa using e)
 simp only[mRz,aZ,mul_zero] at a5 j
 have b6:2+2*p33<=q:=by
  have h1:=(Z130 (Z123 (b.erase x)) (λ u hu=>(mMf.mp hu).2)).2.1;have h2:(Z123 (b.erase x)).card=(b.erase x).card:=by dsimp[Z123];rw[filter_eq_self.mpr (λ u hu=>c3 u (mMe hu))]
  have h3:(b.erase x).card+1=b.card:=by have:=cA Multiset.card (mEas s);simpa using this
  clear*- h1 h2 h3 o e;dsimp[Z125] at *;omega
 obtain ⟨_,a8,_⟩:=Z129 (λ u hu=>hc.1 u hu)
 obtain ⟨_,M2,v,r⟩:=Z140 (off:=2) (p33:=p33) (t2:=t2) (rem1:=1)
  a4 c6 le_rfl b6 (by clear*-;omega) (λ _=>by clear*-;omega)
  hc b8 W0 a9 (λ k c9 c8=>(b4 k c9 c8).1) (by rw[b5];exact b2)
  (by have d1:=hb.2.1;clear*- j d1;omega)
  (by clear*- hh w b9 o a8;omega)
 rw[show R 1 1={1} from rfl] at v r
 have t:ofFn W0=(x-3) :: 2 :: (fSl q 2 (q-2) (by clear*- a4;omega)).map W0:=by
  apply lEg
  · simp[fSl];clear*- a4;omega
  ·
   intro i d3 d2;rcases i with _ | _ | i
   · simp[c1]
   · simp[c0]
   · simp[fSl];congr 1;exact Fin.ext (by dsimp;clear*-;omega)
 have r':(M2.Vb.map (oL M2.y):MN) =
   {x-3}+{2}+{1}+ofList ((fSl q 2 (q-2) (by clear*- a4;omega)).map W0):=by
  rw[r,t];simp only[Z96];abel
 obtain ⟨M3,c5,_,_⟩:=M2.eo1P x c2 _ r'
 have a6:fC M3.y=b:=by
  have c7:({x-3,2,1}:MN)={x-3,2}+{1}:=by simp only[iC,<- singleton_add];abel
  have a7:fC M3.y+{x-3,2,1}=b+{x-3,2,1}:=by
   rw[c5,v,c7];calc (ofList (ofFn W0)+{1})+{x}
    = (ofList (ofFn W0)+{x})+{1}:=by abel
    _= (b+{x-3,2})+{1}:=by rw[<- a5]
    _= b+({x-3,2}+{1}):=by abel
  exact aC a7
 have a2:=M3.toR;rw[a6] at a2;exact a2
lemma Z153 {p q h t2:ℕ} {b c:MN} (hh:1<=h) (c3:2<=q) (c2:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (b7:b.card+c.card+2*h=p+q) (b5:b.count 1=0) (o:b.card+1=q) (b6:q<=(Z123 c).card) (h4:4∈b) (h3:3∈b) (a9:t2=h-1) (a8:t2<=Z124 b-1):Rlz (p+q) {p,q} b c:=by
 classical
 have c6:∀ u∈b,2<=u:=λ u hu=>by
  have h1:=hb.1 u hu;have b9:u≠1:=λ c4=>by subst c4;have:=count_pos.mpr hu;clear*- this b5;omega
  clear*- h1 b9;omega
 obtain ⟨W0,a7,v,a2,j,b4⟩:=Z151 (l:=q) (t3:=0) c6 (by clear*- o;omega) h4 h3 (nZ _);simp only[mRz,aZ,mul_zero] at a2 j
 have e:3<=q:=by
  have c7:({3,4}:MN)<=b:=by
   have c8:3∈b.erase 4:=(mem_erase_of_ne (by decide:(3:ℕ)≠4)).mpr h3
   have h1:=mEas c8;have h2:=mEas h4;have:((b.erase 4).erase 3)+{3,4}=b:=by rw[show ({3,4}:MN)={3}+{4} from rfl,<- aA,h1,h2]
   rw[<- this];exact le_add_left _ _
  have:=card_le_card c7;simp at this;clear*- this o;omega
 obtain ⟨_,a6,_⟩:=Z129 (λ u hu=>hc.1 u hu)
 have c1':t2<=∑ k:Fin q,((W0 k-(if 0<=k.1/\k.1< 0+2*0 then 3 else 2)) / 2) :=
  (b4▸a8).trans (sum_le_sum λ k _=>by simp only[Nat.mul_zero,Nat.add_zero,Nat.not_lt_zero,and_false,↓reduceIte];split_ifs <;> (clear*-;omega))
 obtain ⟨_,M1,t,r⟩:=Z140 (off:=0) (p33:=0) (t2:=t2) (rem1:=1)
  c3 c2 le_rfl (by simp) (by clear*-;omega) (by clear*-;omega)
  hc b6 W0 a7 (λ _ _ h=>by clear*- h;omega) c1'
  (by have c5:=hb.2.1;clear*- j c5;omega)
  (by clear*- hh a9 b7 o a6;omega)
 rw[show R 1 1={1} from rfl] at t r
 have s:ofFn W0=List.replicate 3 2 ++ (fSl q 3 (q-3) (by clear*- e;omega)).map W0:=by
  apply lEg
  · simp[fSl];clear*- e;omega
  ·
   intro i d0 c9;simp only[getElem_ofFn,getElem_append,lLr,getElem_replicate,List.getElem_map,fSl,List.getElem_finRange];split_ifs with b2
   · exact v ⟨i,by clear*- b2 e;omega⟩ b2
   · congr 1;exact Fin.ext (by dsimp;clear*- b2;omega)
 have r':(M1.Vb.map (oL M1.y):MN) =
   {1}+R 3 2+ofList ((fSl q 3 (q-3) (by clear*- e;omega)).map W0):=by
  rw[r,s,Z97,cR];abel
 obtain ⟨M2,c0,_,_⟩:=M1.e43P _ r'
 have a4:fC M2.y=b:=by
  have b8:({1,2,2,2}:MN)=R 3 2+{1}:=by decide
  have a5:fC M2.y+{1,2,2,2}=b+{1,2,2,2}:=by
   rw[c0,t,b8];calc (ofList (ofFn W0)+{1})+{3,4}
    = (ofList (ofFn W0)+{3,4})+{1}:=by abel
    _= (b+R 3 2)+{1}:=by rw[<- a2]
    _= b+(R 3 2+{1}):=by abel
  exact aC a5
 have w:=M2.toR;rw[a4] at w;exact w
lemma Z154 {p q x:ℕ} {b c:MN} (o:Bool) (d4:5<=x) (d6:2<=q) (d5:q<=p) (_hb:Branch (p+q) b) (hc:Branch (p+q) c) (c8:b.card+c.card+2*2=p+q) (_hr1_0:b.count 1=0) (c7:b.card+1=q) (c6:q<=(Z123 c).card) (hℓ_ge:(if o then 5 else 4)<=q) (W0:Fin q->ℕ) (d9:∀ k,2<=W0 k) (e:∀ k:Fin q,k.1< (if o then 5 else 4)->W0 k=if !o/\k.1=2 then x-3 else 2) (c5:(∑ k,W0 k)+3=p+q) (a4:b+(if o then R 5 2 else R 3 2+{x-3})=ofList (ofFn W0)+(if o then ({3,4}:MN) else {x})+R 2 3):Rlz (p+q) {p,q} b c:=by
 classical
 obtain ⟨a5,v,b8⟩:=Z76 (ofList (ofFn W0));obtain ⟨a7,t,b7⟩:=Z76 (Z123 c);obtain ⟨c2,b9,c1⟩:=Z129 (λ u hu=>hc.1 u hu);have b2:a5.length=q:=by have:=cA Multiset.card v;simpa using this
 have c3:a5.sum+3=p+q:=by
  have h1:a5.sum=∑ k,W0 k:=by have:=cA Multiset.sum v;simp only[sum_coe,lSo] at this;exact this
  clear*- h1 c5;omega
 have a8:a7.length=(Z123 c).card:=by have:=cA Multiset.card t;simpa using this
 have c0:a7.sum+c.count 1=p+q:=by have h1:=cA Multiset.sum t;have d8:c.sum=p+q:=hc.2.1;simp only[sum_coe] at h1;clear*- h1 d8 c1;omega
 obtain ⟨d0,M0,a6,a9⟩:=Z108 (c:=c) (by clear*- d6;omega) d5 (by decide:1<=3)
  a5 a7 (λ u hu=>by obtain ⟨k,rfl⟩:=List.mem_ofFn.mp (mem_coe.mp (v▸mem_coe.mpr hu));exact d9 k)
  (λ u hu=>(mMf.mp (t▸mem_coe.mpr hu)).2)
  b8 b7 (by clear*- b2;omega) (by clear*- a8 c6;omega) c3 c0 (by rw[b2,a8];clear*- c8 c7 b9;omega)
  (by rw[t];exact c2.symm)
 rw[v] at a6 a9;let m:=if o then 5 else 4;let j:List ℕ:=if o then List.replicate 3 2 else [x-3,2]
 have b6:ofFn W0=[2,2] ++ j ++ (fSl q m (q-m) (by clear*- hℓ_ge;dsimp[m];omega)).map W0:=by
  apply lEg
  ·
   cases o
   · simp only[bFt,↓reduceIte] at hℓ_ge;simp[m,j,fSl];clear*- hℓ_ge;omega
   · simp only[↓reduceIte] at hℓ_ge;simp[m,j,fSl];clear*- hℓ_ge;omega
  ·
   intro i d2 d1;cases o
   ·
    simp only[bFt,↓reduceIte] at hℓ_ge e;dsimp[m,j] at d2 d1 ⊢;rcases i with _ | _ | _ | _ | i
    · simpa using e ⟨0,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨1,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨2,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨3,by clear*- hℓ_ge;omega⟩ (by simp)
    · simp[fSl];congr 1;exact Fin.ext (by dsimp;clear*-;omega)
   ·
    simp only[↓reduceIte] at hℓ_ge e;dsimp[m,j] at d2 d1 ⊢;rcases i with _ | _ | _ | _ | _ | i
    · simpa using e ⟨0,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨1,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨2,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨3,by clear*- hℓ_ge;omega⟩ (by simp)
    · simpa using e ⟨4,by clear*- hℓ_ge;omega⟩ (by simp)
    · simp[fSl];congr 1;exact Fin.ext (by dsimp;clear*-;omega)
 have d3:(M0.Vb.map (oL M0.y):MN) =
   R 2 2+R 3 1 +
    ofList (j ++ (fSl q m (q-m) (by clear*- hℓ_ge;dsimp[m];omega)).map W0):=by
  rw[a9,b6];simp only[Z97,Z96,coe_nil,aZ];rw[show R 2 2=({2}+{2}:MN) from by decide];abel
 obtain ⟨M1,b5,r,_⟩:=M0.im33e1 1 _ d3
 rw[show R (2*1) 2=R 2 2 from rfl,
   show R (2*1) 1=R 2 1 from rfl,
   show R (2*1) 3=R 2 3 from rfl] at b5
 rw[show R (2*1) 3=({3}+{3}:MN) from by decide] at r
 cases o <;> dsimp[j] at r
 ·
  simp only[bFt,↓reduceIte] at hℓ_ge a4
  have r':(M1.Vb.map (oL M1.y):MN) =
    {x-3}+{2}+{1}+ofList ([3,3] ++ (fSl q m (q-m) (by clear*- hℓ_ge;dsimp[m];omega)).map W0):=by
   rw[r,show (3 ::ₘ {3}:MN)={3}+{3} from rfl];simp only[Z97,Z96,coe_nil,aZ];abel
  obtain ⟨M2,b4,_,_⟩:=M1.eo1P x d4 _ r'
  have w:fC M2.y=b:=by
   have d7:({x-3,2,1}:MN)={x-3}+{2}+{1}:=by simp only[iC,<- singleton_add];abel
   have c4:R 3 1=R 2 1+{1}:=rA 2 1 1;have e1:R 3 2=R 2 2+{2}:=rA 2 1 2
   have a2:fC M2.y+(R 2 2+R 2 1+{x-3,2,1}) =
     b+(R 2 2+R 2 1+{x-3,2,1}):=by
    calc fC M2.y+(R 2 2+R 2 1+{x-3,2,1})
     = (fC M2.y+{x-3,2,1})+R 2 2+R 2 1:=by abel
     _= (fC M1.y+{x})+R 2 2+R 2 1:=by rw[b4]
     _= (fC M1.y+R 2 2+R 2 1)+{x}:=by abel
     _= (fC M0.y+R 2 3)+{x}:=by rw[b5]
     _= (ofList (ofFn W0)+{x}+R 2 3)+(R 2 1+{1}):=by rw[a6,c4];abel
     _= (b+(R 3 2+{x-3}))+(R 2 1+{1}):=by rw[<- a4]
     _= _:=by rw[e1,d7];abel
   exact aC a2
  have s:=M2.toR;rw[w] at s;exact s
 ·
  simp only[↓reduceIte] at hℓ_ge a4
  have r':(M1.Vb.map (oL M1.y):MN) =
    {1}+R 3 2+ofList ([3,3] ++ (fSl q m (q-m) (by clear*- hℓ_ge;dsimp[m];omega)).map W0):=by
   rw[r,show (3 ::ₘ {3}:MN)={3}+{3} from rfl,
     show R 3 2=({2}+{2}+{2}:MN) from by decide]
   simp only[Z97,Z96,coe_nil,aZ];abel
  obtain ⟨M2,b4,_,_⟩:=M1.e43P _ r'
  have w:fC M2.y=b:=by
   have c9:({1,2,2,2}:MN)=R 3 2+{1}:=by decide
   have c4:R 3 1=R 2 1+{1}:=rA 2 1 1;have e0:R 5 2=R 2 2+R 3 2:=rA 2 3 2
   have a2:fC M2.y+(R 2 2+R 2 1+{1,2,2,2}) =
     b+(R 2 2+R 2 1+{1,2,2,2}):=by
    calc fC M2.y+(R 2 2+R 2 1+{1,2,2,2})
     = (fC M2.y+{1,2,2,2})+R 2 2+R 2 1:=by abel
     _= (fC M1.y+{3,4})+R 2 2+R 2 1:=by rw[b4]
     _= (fC M1.y+R 2 2+R 2 1)+{3,4}:=by abel
     _= (fC M0.y+R 2 3)+{3,4}:=by rw[b5]
     _= (ofList (ofFn W0)+{3,4}+R 2 3)+(R 2 1+{1}):=by rw[a6,c4];abel
     _= (b+R 5 2)+(R 2 1+{1}):=by rw[<- a4]
     _= _:=by rw[e0,c9];abel
   exact aC a2
  have s:=M2.toR;rw[w] at s;exact s
private lemma Z155 {b:MN} {x:ℕ} (r:x∈b) (j:(3:ℕ)≠x):1+b.count 3<=b.card:=by
 have e:R (b.count 3) 3<=b.erase x:=le_iff_count.mpr λ u=>by
  by_cases i:u=3
  · subst i;rw[rCs,count_erase_of_ne j]
  · rw[rCt,if_neg (Ne.symm i)];exact nZ _
 have q:=card_le_card e;have o:=cA Multiset.card (mEas r);simp only[mCr,card_add,mCs] at q o;clear*- q o;omega
private lemma Z156 {p q h:ℕ} {b c:MN} (e1:2<=q) (c6:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (c4:b.card+c.card+2*h=p+q) (c9:b.count 1=0) (d4:∀ u∈b,2<=u) (a4:Z123 b=b) (b8:(Z123 b).card< q) (e:Bool) (x:ℕ) (b7:5<=x) (a2:2<=h) (b2:if e then 4∈b/\3∈b else x∈b) (a5:(if e then h+1 else h)<=b.count 3) (hℓ2_ge:(if e then 5 else 4)<=b.card+3-h) (hℓ2_q:b.card+3-h<=q) (hℓ2_s2:b.card+3-h<=(Z123 c).card):Rlz (p+q) {p,q} b c:=by
 classical
 let ℓ2:=b.card+3-h;have hℓ2_pos:0< ℓ2:=by clear*- hℓ2_ge;dsimp[ℓ2];split_ifs at hℓ2_ge <;> omega
 let w:MN:=if e then (b.erase 4)-R (h+1) 3 else (b.erase x)-R h 3
 have s :
   (∀ u∈w,2<=u) /\
   w.card+(if e then 5 else 4)=ℓ2 /\
   w+(if e then ({3,4}:MN) else {x})+R (2+(h-2)) 3=b:=by
  cases e <;> dsimp[w]
  ·
   simp only[bFt,↓reduceIte] at b2 a5 ⊢;have b6:(b.erase x).count 3=b.count 3:=count_erase_of_ne (by clear*- b7;omega:(3:ℕ)≠x) b
   have c0:R h 3<=b.erase x:=le_iff_count.mpr λ u=>by
    by_cases hu:u=3
    · subst hu;rw[rCs,b6];exact a5
    · simp[rCt,Ne.symm hu]
   have b5:(b.erase x-R h 3)+R h 3=b.erase x:=tsub_add_cancel_of_le c0;have j:(b.erase x-R h 3)+{x}+R (2+(h-2)) 3=b:=by rw[show 2+(h-2)=h from by clear*- a2;omega,add_right_comm,b5,mEas b2]
   refine ⟨λ u hu=>d4 u (j▸mMa.mpr (Or.inl (mMa.mpr (Or.inl hu)))),?_,j⟩
   have hc':=cA Multiset.card j;simp only[card_add,mCs,mCr] at hc';clear*- hc' a2;dsimp[ℓ2];omega
  ·
   simp only[↓reduceIte] at b2 a5 hℓ2_ge ⊢;have b6:(b.erase 4).count 3=b.count 3:=count_erase_of_ne (by decide:(3:ℕ)≠4) b
   have c0:R (h+1) 3<=b.erase 4:=le_iff_count.mpr λ u=>by
    by_cases hu:u=3
    · subst hu;rw[rCs,b6];exact a5
    · rw[rCt,if_neg (Ne.symm hu)];exact nZ _
   have b5:(b.erase 4-R (h+1) 3)+R (h+1) 3=b.erase 4:=tsub_add_cancel_of_le c0
   have j:(b.erase 4-R (h+1) 3)+{3,4}+R (2+(h-2)) 3=b:=by
    have hr:R (h+1) 3=R (2+(h-2)) 3+{3}:=by rw[show ({3}:MN)=R 1 3 from rfl,<- rA];congr 1;clear*- a2;omega
    have e2:({3,4}:MN)={3}+{4}:=rfl
    calc (b.erase 4-R (h+1) 3)+{3,4}+R (2+(h-2)) 3
     = ((b.erase 4-R (h+1) 3)+(R (2+(h-2)) 3+{3}))+{4}:=by rw[e2];ac_rfl
     _= b.erase 4+{4}:=by rw[<- hr,b5]
     _= b:=mEas b2.1
   refine ⟨λ u hu=>d4 u (j▸mMa.mpr (Or.inl (mMa.mpr (Or.inl hu)))),?_,j⟩
   have hc':=cA Multiset.card j;have e0:({3,4}:MN).card=2:=by decide
   simp only[card_add,e0,mCr] at hc';change (b.erase 4-R (h+1) 3).card+5=b.card+3-h;clear*- hc' a2;omega
 let o:List ℕ:=if e then List.replicate 5 2 else [2,2,x-3,2];let t:=o ++ w.toList;have a8:t.length=ℓ2:=by have d2:=s.2.1;cases e <;> (simp[t,o] at d2 ⊢;clear*- d2;omega)
 let W0:Fin ℓ2->ℕ:=λ k=>t[k.1]'(by rw[a8];exact k.2);have c1:ofFn W0=t:=by apply lEg;simp[a8];intro i _ _;simp[W0]
 have a9:∀ k,2<=W0 k:=λ k=>by
  have hm:W0 k∈t:=lGm _
  rcases mem_append.mp hm with r | h2
  ·
   cases e
   ·
    simp only[o,bFt,↓reduceIte,lC,not_mem_nil,or_false] at r;rcases r with r | r | r | r
    · rw[r]
    · rw[r]
    · rw[r];clear*- b7;omega
    · rw[r]
   · simp only[o,↓reduceIte,List.mem_replicate] at r;clear*- r;omega
  · exact s.1 _ (by simpa using h2)
 have a7:∀ k:Fin ℓ2,k.1< (if e then 5 else 4)->W0 k=if !e/\k.1=2 then x-3 else 2:=λ k hk=>by
  cases e
  ·
   rcases k with ⟨v,hv⟩;dsimp[W0,t,o] at hk ⊢
   rcases v with _ | _ | _ | _ | v <;> (simp at hk ⊢;try omega)
  ·
   rcases k with ⟨v,hv⟩;dsimp[W0,t,o] at hk ⊢
   rcases v with _ | _ | _ | _ | _ | v <;> (simp at hk ⊢;try omega)
 have b9:(o:MN)=if e then R 5 2 else R 3 2+{x-3}:=by
  cases e
  · simp only[o,bFt,↓reduceIte];show ofList [2,2,x-3,2]=R 3 2+{x-3};simp only[Z96,coe_nil,aZ];rw[show R 3 2=({2}+{2}+{2}:MN) from by decide];ac_rfl
  · simp only[o,↓reduceIte];exact cR 5 2
 have b4':b+(if e then R 5 2 else R 3 2+{x-3}) =
   ofList (ofFn W0)+(if e then ({3,4}:MN) else {x})+R (2+(h-2)) 3:=by
  rw[c1,show t=o ++ w.toList from rfl,Z97,b9,coe_toList,<- s.2.2];abel
 have c3:(∑ k,W0 k)+(3*(h-2)+3)=p+q:=by
  have r:=cA Multiset.sum b4';have d3:b.sum=p+q:=hb.2.1;cases e
  · simp only[bFt,↓reduceIte] at r;simp only[sum_add,sum_coe,lSo,mSr,mSs,sM] at r;clear*- r d3 b7 a2;omega
  ·
   simp only[↓reduceIte] at r;have d9:({3,4}:MN).sum=7:=by decide
   simp only[sum_add,sum_coe,lSo,mSr,d9,sM] at r;clear*- r d3 a2;omega
 by_cases a6:ℓ2=q
 ·
  have c7:h=2:=by clear*- a4 b8 a6 a2;rw[a4] at b8;dsimp[ℓ2] at a6;omega
  subst c7;subst a6
  exact Z154 e b7 e1 c6 hb hc c4 c9 (by clear*-;dsimp[ℓ2];omega) hℓ2_s2
   hℓ2_ge W0 a9 a7 (by simpa using c3) (by simpa using b4')
 ·
  obtain ⟨B0,BP,BQ,c5,c2,d8,d7,c8,d0,d5,d6,d1,_,_⟩ :=
   Z134 hc hℓ2_pos (by clear*- hℓ2_q a6;omega) c6 hℓ2_s2
  exact Z120 e b7 hℓ2_pos hℓ2_ge (by clear*- hℓ2_q a6;omega) c6 W0 B0 a9 c5
   a7 (λ k=>c2 _ k (nZ _)) BP BQ d8 d7 c3 c8
   (by clear*- c4 d0 a2 hℓ2_pos;dsimp[ℓ2] at *;omega) d5 d6 d1 b4'
private lemma Z157 {p q h:ℕ} {b c:MN} (g2:q<=p) (e9:q< p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (g0:b.card+c.card+2*h=p+q) (f3:3<=b.card) (f4:∀ u∈b,2<=u) (j:Z123 b=b) (d9:b.count 1=0) (c7:(Z123 b).card< q) (f0:b.card=(Z123 c).card) (a8:c.card=b.card) (f1:2*Z124 b+Z125 b+b.card=c.card+2*h+b.count 1) (d4:1<=Z125 b) (c3:(p-b.card)%2=1) (f9:b.count 3=0):Rlz (p+q) {p,q} b c:=by
 classical
 have a7:Z125 b%2=0:=by clear*- a8 f1 d9;omega
 have r:2<=Z125 b:=by clear*- d4 a7;omega
 have g9:h=Z124 b+Z125 b / 2:=by clear*- a8 f1 d9 a7;omega
 obtain ⟨a5,a9,c9⟩:=Z76 ((Z123 b).filter (λ u=>u%2=1));have w:a5.length=Z125 b:=by have:=cA Multiset.card a9;simpa[Z125] using this
 have a4:∀ u∈a5,5<=u/\u%2=1:=λ u hu=>by
  have hu':=mMf.mp (a9▸mem_coe.mpr hu);have g8:=f4 u (j▸hu'.1);have g5:u≠3:=λ h8=>by subst h8;have h9:=count_pos.mpr (j▸hu'.1);clear*- h9 f9;omega
  exact ⟨by clear*- g8 g5 hu';omega,hu'.2⟩
 let e:=a5.reverse;have a2:e.length=Z125 b:=by simp[e,w]
 let o:=e[0]'(by clear*- a2 r;omega);let x_odd:=e[1]'(by clear*- a2 r;omega);have d0:o∈a5:=mem_reverse.mp (lGm _);have d2:x_odd∈a5:=mem_reverse.mp (lGm _);have d1:5<=o/\o%2=1:=a4 o d0;have b8:5<=x_odd/\x_odd%2=1:=a4 x_odd d2
 have e3:o<=x_odd:=by
  have h4:=List.pairwise_iff_getElem.mp c9 (Z125 b-2) (Z125 b-1) (by clear*- w r;omega) (by clear*- w r;omega) (by clear*- r;omega);have f6:o=a5[Z125 b-1]'(by clear*- w r;omega):=by simp[o,e,getElem_reverse,w]
  have f7:x_odd=a5[Z125 b-2]'(by clear*- w r;omega):=by
   have g6:Z125 b-1-1=Z125 b-2:=by clear*-;omega
   simp only[x_odd,e,getElem_reverse,w,g6]
  rw[f6,f7];exact h4
 let my:=(o-1) / 2;have b4:o=2*my+1:=by clear*- d1;dsimp[my];omega
 have d5:2<=my:=by clear*- d1;dsimp[my];omega
 have b6:e=o :: x_odd :: e.drop 2:=by
  apply lEg
  · simp;clear*- a2 r;omega
  · intro i j2 j1;rcases i with _ | _ | i <;> simp[o,x_odd]
 have b7:({o,x_odd}:MN)<=b:=by
  have h1:ofList e<=b:=by rw[show ofList e=ofList a5 from coe_reverse a5,a9,j];exact filter_le _ b
  rw[b6,Z96,Z96] at h1
  calc ({o,x_odd}:MN)={o}+{x_odd}:=rfl
   _<= {o}+({x_odd}+ofList (e.drop 2)):=by rw[<- aA];exact Multiset.le_add_right _ _
   _<= b:=h1
 have d6:2*my+1<=p-b.card:=by
  have e5:o+x_odd+2*(b.card-2)<=b.sum:=by
   have c1:=tsub_add_cancel_of_le b7
   have d3:2*(b - {o,x_odd}).card<=(b - {o,x_odd}).sum:=by
    have g7:∀ s:MN,(∀ u∈s,2<=u)->2*s.card<=s.sum:=λ s hs=>by
     induction s using induction_on with | empty=>simp | cons a t ih =>
      have h1:=hs a (by simp);have h2:=ih (λ u hu=>hs u (mem_cons_of_mem hu));simp;clear*- h1 h2;omega
    exact g7 _ (λ u hu=>f4 u (c1▸mMa.mpr (Or.inl hu)))
   have h1:=cA Multiset.sum c1;have h2:=cA Multiset.card c1;have b9:({o,x_odd}:MN).sum=o+x_odd:=by rw[iC,sum_cons,mSs]
   have h7:({o,x_odd}:MN).card=2:=by rw[iC,card_cons,mCs]
   rw[sum_add,b9] at h1;rw[card_add,h7] at h2;clear*- h1 h2 d3 f3;omega
  have f2:b.sum=p+q:=hb.2.1;clear*- e5 f2 b4 e3 e9 f3 c3;omega
 let m:=Z125 b / 2-1;let c5:=((Z123 b).filter (λ u=>u%2=0)).toList;let a6:=[x_odd-3,2] ++ e.drop 2 ++ c5
 have b2:ofList a6+{x_odd}+{2*my+1}=b+{x_odd-3,2}:=by
  have c6:=filter_add_not (λ u=>u%2=1) (Z123 b);have g4:(Z123 b).filter (λ u=>¬ u%2=1)=(Z123 b).filter (λ u=>u%2=0):=by congr 1;funext u;exact propext (by clear*-;omega)
  rw[g4,j] at c6;have h1:ofList e=(b.filter (λ u=>u%2=1)):=by rw[show ofList e=ofList a5 from coe_reverse a5,a9,j]
  have h2:ofList c5=(b.filter (λ u=>u%2=0)):=by simp[c5,j]
  rw[<- c6,<- h1,<- h2,b6];simp only[a6,Z97,Z96,coe_nil,aZ,<- b4];rw[show ({x_odd-3,2}:MN)={x_odd-3}+{2} from rfl];abel
 have c2:a6.length=b.card:=by have hc':=cA Multiset.card b2;simp at hc';clear*- hc';omega
 let W0:Fin b.card->ℕ:=λ k=>a6[k.1]'(by rw[c2];exact k.2);have b5:ofFn W0=a6:=by apply lEg;simp[c2];intro i _ _;simp[W0]
 have e6:∀ k,2<=W0 k:=λ k=>by
  have hm:W0 k∈a6:=lGm _
  rcases mem_append.mp hm with h1 | h2
  ·
   rcases mem_append.mp h1 with c4 | j0
   ·
    simp only[lC,not_mem_nil,or_false] at c4;rcases c4 with c4 | c4
    · rw[c4];clear*- b8;omega
    · rw[c4]
   · exact le_trans (by decide:2<=5) (a4 _ (mem_reverse.mp (mem_of_mem_drop j0))).1
  ·
   have h2':W0 k∈(Z123 b).filter (λ u=>u%2=0):=by simpa[c5] using h2
   exact f4 _ (j▸(mMf.mp h2').1)
 have g1:∀ k:Fin b.card,2<=k.1->k.1< 2+2*m->3<=W0 k:=λ k e1 g3=>by
  rcases k with ⟨v,hv⟩
  rcases v with _ | _ | v
  · dsimp at e1;clear*- e1;omega
  · dsimp at e1;clear*- e1;omega
  ·
   have c0:v< (e.drop 2).length:=by simp[a2];clear*- g3 r;dsimp[m] at g3;omega
   have d7:W0 ⟨v+2,hv⟩=(e.drop 2)[v]'c0:=by simp[W0,a6,getElem_append_left c0]
   rw[d7];exact le_trans (by decide:3<=5) (a4 _ (mem_reverse.mp (mem_of_mem_drop (lGm c0)))).1
 have e4:∑ k:Fin b.card,((W0 k-(if 2<=k.1/\k.1< 2+2*m then 3 else 2)) / 2) =
   Z124 b-(my-1)-1:=by
  have h6:∀ k:Fin b.card,(W0 k-(if 2<=k.1/\k.1< 2+2*m then 3 else 2)) / 2=(W0 k-2) / 2:=by
   intro k;split_ifs with hk
   ·
    rcases k with ⟨v,hv⟩
    rcases v with _ | _ | v
    · dsimp at hk;clear*- hk;omega
    · dsimp at hk;clear*- hk;omega
    ·
     have c0:v< (e.drop 2).length:=by simp[a2];clear*- hk r;dsimp[m] at hk;omega
     have d7:W0 ⟨v+2,hv⟩=(e.drop 2)[v]'c0:=by simp[W0,a6,getElem_append_left c0]
     rw[d7];have h5:=(a4 _ (mem_reverse.mp (mem_of_mem_drop (lGm c0)))).2;clear*- h5;omega
   · rfl
  rw[fCg rfl (λ k _=>h6 k)];have e8:=cA (λ s:MN=>(s.map (λ u=>(u-2) / 2)).sum) b2;have b9:(({x_odd-3,2}:MN).map (λ u=>(u-2) / 2)).sum=(x_odd-3-2) / 2:=by rw[iC,map_cons,sum_cons,map_singleton,mSs];rfl
  simp only[Multiset.map_add,sum_add,map_singleton,mSs,b9,map_coe,sum_coe] at e8;have h1:∑ k:Fin b.card,(W0 k-2) / 2=(a6.map (λ u=>(u-2) / 2)).sum:=by rw[<- b5,map_ofFn,lSo];rfl
  rw[h1];dsimp[Z124];rw[j];clear*- e8 b8 d5;omega
 obtain ⟨B0,BP,BQ,e7,_,_,_,d8,e0,_,_,e2,_,_⟩ :=
  Z134 hc (by clear*- f3;omega:0< b.card) (by rw[<- j];exact c7) g2 (by clear*- f0;omega)
 have h3:BP=[]:=eN (by clear*- e0 a8;omega);have h0:BQ=[]:=eN (by clear*- e0 a8;omega);subst h3 h0;simp at d8 e2
 have f8:(∑ k,W0 k)+(2*my+1)+1=p+q:=by
  have h1:=cA Multiset.sum b2;have f2:b.sum=p+q:=hb.2.1;have b9:({x_odd-3,2}:MN).sum=(x_odd-3)+2:=by rw[iC,sum_cons,mSs]
  rw[<- b5] at h1;simp only[sum_coe,lSo,sum_add,mSs,b9] at h1;clear*- h1 f2 b8;omega
 have c8:my<=Z124 b:=by
  have c1:=tsub_add_cancel_of_le b7;have h2:=cA (λ s:MN=>(s.map (λ u=>(u-2) / 2)).sum) c1;have b9:(({o,x_odd}:MN).map (λ u=>(u-2) / 2)).sum=(o-2) / 2+(x_odd-2) / 2:=by rw[iC,map_cons,sum_cons,map_singleton,mSs]
  dsimp[Z124];rw[j,<- h2,Multiset.map_add,sum_add,b9];clear*- d1 b8 b4;omega
 have f5:2+2*m<=b.card:=by have h1:=(Z130 (Z123 b) (λ u hu=>(mMf.mp hu).2)).2.1;clear*- h1 j r a7;dsimp[m,Z125] at *;rw[j] at *;omega
 exact Z122 (m:=m) (t2':=Z124 b-(my-1)-1) (my:=my) (x_odd:=x_odd)
  f5 (by rw[<- j];exact c7) g2 d5 b8.1
  W0 B0 e6 e7 (by simp[W0,a6]) (by simp[W0,a6]) g1 (by rw[e4])
  f8 d8 (by clear*- g0 a8 g9 r a7 d5 c8;dsimp[m];omega)
  c3 d6 e2 (by rw[b5,b2])
private lemma Z158 {p q h:ℕ} {b c:MN} (hh:1<=h) (g3:2<=q) (d8:q<=p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (c8:b.card+c.card+2*h=p+q) (e7:3<=b.card) (c5:∀ u∈b,2<=u) (i:Z123 b=b) (v:b.count 1=0) (a2:2<=Z124 b) (a4:(Z123 b).card< q) (_hr2_le:(Z123 b).card<=(Z123 c).card) (e:b.card+1<=(Z123 c).card) (b9:Z125 b=b.count 3+Z127 b) (e1:Z127 b<=Z124 b) (a7:2*Z124 b+Z125 b+b.card=c.card+2*h+b.count 1) (d1:1<=Z125 b) (c0:∀(B0:Fin b.card->ℕ) (BP BQ:List ℕ),(2<=Z124 b\/h<=Z124 b)->(∀ k,2<=B0 k)->(∀ u∈BP,1<=u)->(∀ u∈BQ,1<=u)->(∑ k,B0 k)+BP.sum+BQ.sum=p+q->b.card+BP.length+BQ.length=c.card->BP.sum<=p-b.card->p-b.card<=BP.sum+∑ k,(B0 k-2)->ofList (ofFn B0)+ofList BP+ofList BQ=c->((p-b.card)-BP.length)%2=0->Rlz (p+q) {p,q} b c) (w:∀(x p33 t2 t3:ℕ),x∈b->5<=x->p33+t2+t3=h-1->(1<=p33->2<=t2)->t3<=(b.erase x).count 3->2*p33<=Z125 (b.erase x)-t3->t2<=Z124 b-(if x%2=1 then 1 else 2)->b.card+1-t3<=(Z123 c).card->(1<=p33+t2\/t3=0)->Rlz (p+q) {p,q} b c) (e0:∀(t2 t3:ℕ),4∈b->3∈b->t2+t3=h-1->t3<=((b.erase 4).erase 3).count 3->t2<=Z124 b-1->3<=b.card+1-t3->b.card+1-t3<=(Z123 c).card->(1<=t2\/t3=0)->Rlz (p+q) {p,q} b c):Rlz (p+q) {p,q} b c:=by
 classical
 have j:(Z123 c).card<=c.card:=card_le_card (filter_le _ _)
 obtain ⟨B0,BP,BQ,b8,_,d7,d6,c6,c7,d2,d4,d9,_,_⟩ :=
  Z134 hc (by clear*- e7;omega:0< b.card) (by rw[<- i];exact a4) d8 (by clear*- e;omega)
 by_cases f7:((p-b.card)-BP.length)%2=0
 · exact c0 B0 BP BQ (Or.inl a2) b8 d7 d6 c6 c7 d2 d4 d9 f7
 ·
  by_cases c3:1<=Z127 b
  ·
   obtain ⟨x,f9⟩:=cPe.mp (by clear*- c3;omega:0< Z127 b);obtain ⟨f8,e4,c2⟩:=mMf.mp f9;have o:x∈b:=i▸f8;have b6:Z125 (b.erase x)=Z125 b-1:=by have h1:=cA (λ s:MN=>(s.filter (λ u=>u%2=1)).card) (mEas o);simp only[filter_add,card_add,Multiset.filter_singleton,c2,↓reduceIte,mCs] at h1;dsimp[Z125,Z123];rw[filter_eq_self.mpr c5,filter_eq_self.mpr (λ u hu=>c5 u (mMe hu))];clear*- h1;omega
   have a9:(b.erase x).count 3=b.count 3:=count_erase_of_ne (by clear*- e4;omega:(3:ℕ)≠x) b
   by_cases t:3<=Z124 b\/h-1<=Z124 b-1
   ·
    let t2:=min (h-1) (Z124 b-1);let p33:=(h-1)-t2
    exact w x p33 t2 0 o e4 (by clear*- hh;dsimp[t2,p33];omega)
     (λ e5=>by clear*- hh t e5;dsimp[t2,p33] at *;omega) (nZ _)
     (by rw[b6,Nat.sub_zero];clear*- hh a7 e j v;dsimp[t2,p33];omega)
     (by rw[if_pos c2];exact min_le_right _ _) (by simpa using e) (Or.inr rfl)
   ·
    have a8:Z124 b=2:=by clear*- a2 t;omega
    have b4:3<=h:=by clear*- a8 t;omega
    have r:h-2<=(b.erase x).count 3:=by rw[a9];clear*- b4 a8 e1 b9 a7 e j v;omega
    exact w x 0 1 (h-2) o e4 (by clear*- b4;omega) (by clear*-;omega) r (nZ _)
     (by rw[if_pos c2,a8]) (by clear*- e;omega) (Or.inl (by clear*-;omega))
  ·
   have c4:Z127 b=0:=by clear*- c3;omega
   have a5:b.count 3=Z125 b:=by clear*- b9 c4;omega
   have h3:3∈b:=count_pos.mp (by clear*- a5 d1;omega);by_cases d5:∃ x∈b,6<=x
   ·
    obtain ⟨x,o,b5⟩:=d5
    have c1:x%2=0:=by
     by_contra hodd
     have d0:0< Z127 b:=cPe.mpr
      ⟨x,mMf.mpr ⟨i.symm▸o,by clear*- b5;omega,by clear*- hodd;omega⟩⟩
     clear*- d0 c4;omega
    have b6:Z125 (b.erase x)=Z125 b:=by
     have h1:=cA (λ s:MN=>(s.filter (λ u=>u%2=1)).card) (mEas o)
     simp only[filter_add,card_add,Multiset.filter_singleton,show ¬ (x%2=1) by clear*- c1;omega,
          ↓reduceIte] at h1
     change (Multiset.filter (λ u=>u%2=1) (b.erase x)).card+0=_ at h1;rw[aZ] at h1;dsimp[Z125,Z123];rw[filter_eq_self.mpr c5,filter_eq_self.mpr (λ u hu=>c5 u (mMe hu))];exact h1
    have a9:(b.erase x).count 3=b.count 3:=count_erase_of_ne (by clear*- b5;omega:(3:ℕ)≠x) b
    by_cases t:3<=Z124 b\/h=1
    ·
     by_cases a6:4<=Z124 b\/h-1<=Z124 b-2
     ·
      let t2:=min (h-1) (Z124 b-2);let p33:=(h-1)-t2;by_cases b2:2*p33<=Z125 b
      ·
       exact w x p33 t2 0 o (by clear*- b5;omega) (by clear*- hh;dsimp[t2,p33];omega)
        (λ e5=>by clear*- hh a6 e5;dsimp[t2,p33] at *;omega) (nZ _)
        (by rw[b6,Nat.sub_zero];exact b2)
        (by rw[if_neg (by clear*- c1;omega)];exact min_le_right _ _) (by simpa using e) (Or.inr rfl)
      ·
       exact w x (h-Z124 b) (Z124 b-2) 1 o (by clear*- b5;omega)
        (by clear*- hh t a6 b2;dsimp[t2,p33] at b2;omega)
        (by clear*- hh t a6 b2;dsimp[t2,p33] at b2;omega)
        (by rw[a9];clear*- hh a7 e j v a5 t a6 b2;dsimp[t2,p33] at b2;omega)
        (by rw[b6];clear*- hh a7 e j v t a6 b2;dsimp[t2,p33] at b2;omega)
        (by rw[if_neg (by clear*- c1;omega)]) (by clear*- e;omega)
        (Or.inl (by clear*- hh t a6 b2;dsimp[t2,p33] at b2;omega))
     ·
      have c9:Z124 b=3:=by clear*- t a6;omega
      have b4:3<=h:=by clear*- c9 a6;omega
      have r:h-2<=(b.erase x).count 3:=by rw[a9];clear*- b4 c9 a5 a7 e j v;omega
      exact w x 0 1 (h-2) o (by clear*- b5;omega) (by clear*- b4;omega) (by clear*-;omega) r (nZ _)
       (by rw[if_neg (by clear*- c1;omega),c9]) (by clear*- e;omega) (Or.inl (by clear*-;omega))
    ·
     have a8:Z124 b=2:=by clear*- a2 t;omega
     have f6:2<=h:=by clear*- hh t;omega
     by_cases b7:h=2
     ·
      have r:1<=(b.erase x).count 3:=by
       rw[a9];clear*- b7 a8 a5 a7 e j v;omega
      obtain ⟨W0,e3,f4,f3,_,f2,e2,_⟩ :=
       Z150 (l:=b.card) (t3:=1) (p33:=0) c5 (by clear*-;omega) o (by clear*- b5;omega) r (by clear*-;omega)
      have e9:=Z128 BP d7;have e8:=Z128 BQ d6;have f5:(∑ k:Fin b.card,(B0 k-2))+2*b.card=∑ k:Fin b.card,B0 k:=by have h1:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (b8 k));rw[sD] at h1;simpa[fSn,sM,mC] using h1
      have d3:((p-b.card)-BP.length)%3=0\/((p-b.card)-BP.length)%3=1:=by clear*- c8 b7 c7 c6 f5 e9 e8 d2 d4 f7 a4 i d8;rw[i] at a4;omega
      exact Z118 (p33:=0) (t2:=0) (t3:=1) (r1_orig:=0)
       (by clear*- e7;omega) (by rw[<- i];exact a4) d8 (by clear*- b5;omega) (by clear*-;omega)
       W0 B0 e3 b8 f4 f3 (λ _ h1 h2=>by clear*- h1 h2;omega) (nZ _)
       BP BQ d7 d6 (by have g4:=hb.2.1;clear*- g4 e2;omega) c6
       (by clear*- c8 b7 c7;omega) d2 d4 d9 (by simpa using f2)
       (d3.elim (λ h0=>Or.inr (Or.inr (Or.inr (Or.inl h0)))) (λ h1=>Or.inr (Or.inr (Or.inr (Or.inr h1)))))
     ·
      have b4:3<=h:=by clear*- f6 b7;omega
      have f0:1+b.count 3<=b.card:=Z155 o (by clear*- b5;omega)
      exact Z156 g3 d8 hb hc c8 v c5 i a4 false x
       (by clear*- b5;omega) f6 o
       (by simp;clear*- b4 a8 a5 a7 e j v;omega)
       (by simp;clear*- b4 a8 a5 a7 e j v f0;omega)
       (by clear*- b4 i a4;rw[i] at a4;omega)
       (by clear*- b4 e;omega)
   ·
    push Not at d5
    have h4:4∈b:=by
     by_contra g0
     have f1:Z124 b=0:=by
      dsimp[Z124];rw[i,sum_eq_zero_iff];intro y hy;obtain ⟨u,hu,rfl⟩:=mem_map.mp hy;have h2:=c5 u hu;have h6:=d5 u hu;have g2:u≠4:=λ e6=>g0 (e6▸hu)
      have g1:u≠5:=λ e6=>by
       subst e6;have d0:0< Z127 b:=cPe.mpr
        ⟨5,mMf.mpr ⟨i.symm▸hu,by decide,rfl⟩⟩
       clear*- d0 c4;omega
      clear*- h2 h6 g2 g1;omega
     clear*- f1 a2;omega
    let t2:=min (h-1) (Z124 b-1);let t3:=(h-1)-t2
    have r:t3<=((b.erase 4).erase 3).count 3:=by
     rw[count_erase_self,count_erase_of_ne (by decide:(3:ℕ)≠4)]
     clear*- hh a2 a5 a7 e j v;dsimp[t2,t3];omega
    have hℓ3:3<=b.card+1-t3:=by
     have f0:=Z155 h4 (by decide:(3:ℕ)≠4)
     have r':t3<=b.count 3-1:=by
      rw[count_erase_self,count_erase_of_ne (by decide:(3:ℕ)≠4)] at r
      exact r
     clear*- f0 r' e7 hh;dsimp[t2,t3] at r' ⊢;omega
    exact e0 t2 t3 h4 h3 (by clear*- hh;dsimp[t2,t3];omega) r (min_le_right _ _) hℓ3
     (by clear*- e;omega) (if hh1:h=1 then Or.inr (by clear*- hh1;dsimp[t2,t3];omega) else Or.inl (by clear*- hh hh1 a2;dsimp[t2];omega))
private lemma Z159 {p q h:ℕ} {b c:MN} (c8:q<=p) (b8:q< p) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (b6:b.card+c.card+2*h=p+q) (s:3<=b.card) (d0:∀ u∈b,1<=u) (e:Z123 b=b) (c2:b.count 1=0) (c6:2<=Z124 b) (j:(Z123 b).card< q) (v:c.card=b.card) (d4:c.count 1=0) (e0:2*Z124 b+Z125 b+b.card=c.card+2*h+b.count 1) (_hkP_odd:(p-b.card)%2=1) (c4:2<=h) (d6:1<=b.count 3):Rlz (p+q) {p,q} b c:=by
 let l':=b.card-1;let t2:=min (h-1) (Z124 b);let p33:=(h-1)-t2;have a7:2*p33<=Z125 b-1:=by clear*- c4 v e0 c2;dsimp[t2,p33];omega
 obtain ⟨W0,c7,d1,c5,a8,d2⟩ :=
  Z137 (l:=l') (t3:=1) (p33:=p33) d0 (by rw[e]) d6 a7
 simp only[c2,mRz,aZ] at c5 a8;obtain ⟨Lc,a2,c0⟩:=Z76 c;have r:Lc.length=b.card:=by have w:=cA Multiset.card a2;simp at w;clear*- w v;omega
 have a9:Lc.sum=p+q:=by have:=hc.2.1;rw[<- a2] at this;simpa using this
 have b2:∀ u∈Lc,2<=u:=λ u hu=>by
  have hu':u∈c:=a2▸mem_coe.mpr hu;have w:=hc.1 u hu';have d8:u≠1:=λ e7=>by subst e7;have e8:=count_pos.mpr hu';clear*- e8 d4;omega
  clear*- w d8;omega
 let o:=Lc[l']'(by clear*- r s;dsimp[l'];omega);let B0:Fin l'->ℕ:=λ k=>Lc[k.1]'(by clear*- r s;dsimp[l'];omega)
 have a4:Lc=ofFn B0 ++ [o]:=by
  apply lEg
  · simp[l'];clear*- r s;omega
  ·
   intro i e6 f0;by_cases d7:i< l'
   · rw[getElem_append_left (by simp;exact d7)];simp[B0]
   ·
    have b5:i=l':=by clear*- e6 r s d7;dsimp[l'] at *;omega
    subst b5;rw[List.getElem_append_right (by simp)];simp[o]
 have b4:∀ k,2<=B0 k:=λ k=>b2 _ (lGm _)
 have b9:∀ u∈Lc,o<=u:=by
  intro u hu;obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hu;by_cases b5:i=l'
  · subst b5;exact le_rfl
  · exact List.pairwise_iff_getElem.mp c0 i l' hi (by clear*- r s;dsimp[l'];omega) (by clear*- hi r s b5;dsimp[l'] at *;omega)
 have a5:b.card*o<=p+q:=by
  have w:Lc.length*o<=Lc.sum:=by
   have d9:∀(L:List ℕ),(∀ u∈L,o<=u)->L.length*o<=L.sum:=λ L hL=>by
    induction L with | nil=>simp | cons a t ih =>
     have w:=hL a (by simp);have h2:=ih (λ u hu=>hL u (lCo a hu));simp[Nat.succ_mul];clear*- w h2;omega
   exact d9 Lc b9
  rw[r,a9] at w;exact w
 have a6:o<=p-l':=by
  have e1:∀ {n m d p q:ℕ},3<=n->n*m<=p+q->q< p->p+q=2*n+2*d ->
    n< q->m<=p-(n-1):=by
   intro n m d p q hn c3 c8' hd e4;clear*- hn c3 c8' hd e4;have e5:3<=p-(n-1):=by omega
   have w:(n-3)*3<=(n-3)*(p-(n-1)):=Nat.mul_le_mul_left _ e5;have h2:n*(p-(n-1))=(n-3)*(p-(n-1))+3*(p-(n-1)):=by rw[<- Nat.add_mul,nS hn]
   have e2:p+q<=n*(p-(n-1)):=by omega
   have c3':n*m<=n*(p-(n-1)):=le_trans c3 e2;exact Nat.le_of_mul_le_mul_left c3' (by omega)
  rw[e] at j;exact e1 (d:=h) s a5 b8 (by clear*- b6 v;omega) j
 have c1:(∑ k,B0 k)+([o]:List ℕ).sum+([]:List ℕ).sum=p+q:=by have w:=cA List.sum a4;simp only[sum_append,lSo,List.sum_cons,sum_nil,aZ] at w ⊢;clear*- w a9;omega
 have d3:(∑ k:Fin l',(B0 k-2))+2*l'=∑ k:Fin l',B0 k:=by have w:=fCg rfl (λ k (_:k∈Finset.univ)=>nS (b4 k));rw[sD] at w;simpa[fSn,sM,mC] using w
 have d5:ofList (ofFn B0)+ofList [o]+ofList []=c:=by rw[<- a2,a4,Z97];simp
 have b7:2<=o:=b2 _ (lGm _);have c9:Z125 b<=b.card:=by dsimp[Z125];rw[e];exact card_le_card (filter_le _ _)
 exact Z121 (p33:=p33) (t2:=t2) (t3:=1) (r1:=0)
  (by clear*- s;dsimp[l'];omega) (by clear*- e j s;rw[e] at j;dsimp[l'];omega) c8
  (by clear*- a7 c9 d6;dsimp[l'];omega) (λ e3=>by clear*- c6 e3;dsimp[t2,p33] at *;omega)
  W0 B0 c7 b4 (λ k hk=>(d1 k hk).1) (by rw[d2];exact min_le_right _ _)
  [o] [] (λ u hu=>by simp at hu;subst hu;exact le_trans (by decide:1<=2) b7) (by simp)
  (by have e9:=hb.2.1;clear*- e9 a8;omega) c1 (by clear*- b6 v s c4;dsimp[l',t2,p33];omega)
  (by simpa using a6) (by simp;clear*- d3 c1 e j s;rw[e] at j;dsimp[l'] at *;omega)
  d5 (by simpa using c5)
  (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by clear*- c4;dsimp[t2,p33];omega,rfl,
   by simp;clear*- e j b8 s;rw[e] at j;dsimp[l'];omega,
   by simp;clear*- b6 v e j s c4;rw[e] at j;dsimp[l',t2,p33];omega⟩))))
lemma Z160 {p q h:ℕ} {b c:MN} (hh:1<=h) (f0:2<=q) (b4:q<=p) (j2:Nat.gcd p q=1) (hb:Branch (p+q) b) (hc:Branch (p+q) c) (v:b.card+c.card+2*h=p+q) (j5:b.card<=c.card) (c1:3<=b.card) (b5:b.count 1=0) (h6:1<=Z124 b) (i:(Z123 b).card< q) (a5:(Z123 b).card<=(Z123 c).card):Rlz (p+q) {p,q} b c:=by
 classical
 have c3:q< p:=by
  by_contra m1;have j3:p=q:=by clear*- b4 m1;omega
  subst j3;rw[Nat.gcd_self] at j2;clear*- f0 j2;omega
 have c6:∀ u∈b,2<=u:=λ u hu=>by
  have h1:=hb.1 u hu;have k4:u≠1:=λ j3=>by subst j3;have m2:=count_pos.mpr hu;clear*- m2 b5;omega
  clear*- h1 k4;omega
 have e:Z123 b=b:=filter_eq_self.mpr c6;have e6:∀ u∈b,1<=u:=λ u hu=>le_trans (by decide:1<=2) (c6 u hu);obtain ⟨_,g0,b9,f1⟩:=Z130 (Z123 b) (λ u hu=>(mMf.mp hu).2);rw[Z131] at b9;have d7:=Z133 hb v;have d2:1<=Z125 b:=by have h1:=Z132 e6 hb.2.2.2;clear*- h1 b5;omega
 have b6:∀(B0:Fin b.card->ℕ) (BP BQ:List ℕ),(2<=Z124 b\/h<=Z124 b)->(∀ k,2<=B0 k)->(∀ u∈BP,1<=u)->(∀ u∈BQ,1<=u)->(∑ k,B0 k)+BP.sum+BQ.sum=p+q->b.card+BP.length+BQ.length=c.card->BP.sum<=p-b.card->p-b.card<=BP.sum+∑ k,(B0 k-2)->ofList (ofFn B0)+ofList BP+ofList BQ=c->((p-b.card)-BP.length)%2=0 ->
   Rlz (p+q) {p,q} b c:=by
  intro B0 BP BQ j4 o b2 a9 t r a7 a8 w g2;let t2:=min h (Z124 b);let p33:=h-t2;have c2:2*p33<=Z125 b:=by clear*- d7 j5 b5;dsimp[t2,p33];omega
  obtain ⟨W0,a6,e7,b7,a4,d0⟩ :=
   Z137 (l:=b.card) (t3:=0) (p33:=p33) e6 (by rw[e];simp) (nZ _) (by simpa using c2)
  simp only[b5,mRz,aZ,mul_zero] at b7 a4
  exact Z121 (p33:=p33) (t2:=t2) (t3:=0) (r1:=0)
   (by clear*- c1;omega) (by rw[<- e];exact i) b4
   (by clear*- g0 c2 e;dsimp[Z125] at *;rw[e] at *;omega) (λ k7=>by clear*- j4 k7;dsimp[t2,p33] at *;omega)
   W0 B0 a6 o (λ k hk=>(e7 k hk).1) (by rw[d0];exact min_le_right _ _)
   BP BQ b2 a9 (by have:=hb.2.1;clear*- this a4;omega) t
   (by clear*- v r;dsimp[t2,p33];omega) a7 a8 w (by simpa using b7) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,g2⟩))))
 have c9:∀(x p33 t2 t3:ℕ),x∈b->5<=x->p33+t2+t3=h-1->(1<=p33->2<=t2)->t3<=(b.erase x).count 3->2*p33<=Z125 (b.erase x)-t3->t2<=Z124 b-(if x%2=1 then 1 else 2)->b.card+1-t3<=(Z123 c).card->(1<=p33+t2\/t3=0) ->
   Rlz (p+q) {p,q} b c:=by
  intro x p33 t2 t3 e2 h8 d5 g9 g5 c2 c7 hℓ_s2 h9;let l:=b.card+1-t3
  have e8:2+2*p33<=l:=by
   obtain ⟨_,h1,g8,_⟩:=Z130 (Z123 (b.erase x)) (λ u hu=>(mMf.mp hu).2);rw[Z131] at g8;have h2:(Z123 (b.erase x)).card=(b.erase x).card:=by dsimp[Z123];rw[filter_eq_self.mpr (λ u hu=>c6 u (mMe hu))]
   have h3:(b.erase x).card+1=b.card:=by have:=cA Multiset.card (mEas e2);simpa using this
   clear*- h1 g8 h2 h3 g5 c2;dsimp[l,Z125] at *;omega
  by_cases hℓ_q:l=q
  ·
   have f5:t3=0:=by clear*- e i hℓ_q;rw[e] at i;dsimp[l] at hℓ_q;omega
   subst f5
   exact Z152 hh f0 b4 hb hc v b5 (by simpa[l] using hℓ_q) (by rw[<- hℓ_q];exact hℓ_s2)
    e2 h8 (by simpa using d5) (by simpa using c2) c7
  ·
   have hℓ_lt:l< q:=by clear*- e i hℓ_q;rw[e] at i;dsimp[l] at hℓ_q ⊢;omega
   obtain ⟨W0,a6,e0,d9,e7,b7,a4,d0⟩ :=
    Z150 (l:=l) c6 rfl e2 h8 g5 c2
   obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,_,_⟩ :=
    Z134 hc (by clear*- e8;omega:0< l) hℓ_lt b4 hℓ_s2
   exact Z118 (p33:=p33) (t2:=t2) (t3:=t3) (r1_orig:=0)
    e8 hℓ_lt b4 h8 g9 W0 B0 a6 o e0 d9 (λ k m0 k9=>(e7 k m0 k9).1)
    (by rw[d0];exact c7) BP BQ b2 a9 (by have:=hb.2.1;clear*- this a4;omega) t
    (by clear*- hh d5 v r e8;dsimp[l];omega) a7 a8 w (by simpa using b7)
    (h9.elim (λ h1=>Or.inr (Or.inl h1)) (λ h2=>Or.inr (Or.inr (Or.inl h2))))
 have e9:∀(t2 t3:ℕ),4∈b->3∈b->t2+t3=h-1->t3<=((b.erase 4).erase 3).count 3->t2<=Z124 b-1->3<=b.card+1-t3->b.card+1-t3<=(Z123 c).card->(1<=t2\/t3=0) ->
   Rlz (p+q) {p,q} b c:=by
  intro t2 t3 h4 h3 d5 g5 c7 hℓ3 hℓ_s2 h9;let l:=b.card+1-t3;by_cases hℓ_q:l=q
  ·
   have f5:t3=0:=by clear*- e i hℓ_q;rw[e] at i;dsimp[l] at hℓ_q;omega
   subst f5
   exact Z153 hh f0 b4 hb hc v b5 (by simpa[l] using hℓ_q) (by rw[<- hℓ_q];exact hℓ_s2)
    h4 h3 (by simpa using d5) c7
  ·
   have hℓ_lt:l< q:=by clear*- e i hℓ_q;rw[e] at i;dsimp[l] at hℓ_q ⊢;omega
   obtain ⟨W0,a6,c5,b7,a4,d0⟩:=Z151 (l:=l) c6 rfl h4 h3 g5
   obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,_,_⟩ :=
    Z134 hc (by clear*- hℓ3;omega:0< l) hℓ_lt b4 hℓ_s2
   exact Z119 (t2:=t2) (t3:=t3) (r1_orig:=0)
    hℓ3 hℓ_lt b4 W0 B0 a6 o c5 (by rw[d0];exact c7)
    BP BQ b2 a9 (by rw[aZ,a4,hb.2.1]) t (by clear*- hh d5 v r hℓ3;dsimp[l];omega) a7 a8 w
    (by simpa using b7)
    (h9.elim (λ h1=>Or.inr (Or.inl h1)) (λ h2=>Or.inr (Or.inr (Or.inl h2))))
 by_cases c4:Z124 b=1
 ·
  have d3:∀ u∈b,u<=5:=λ u hu=>by
   have k2:(u-2) / 2<=((Z123 b).map (λ y=>(y-2) / 2)).sum :=
    single_le_sum (λ _ _=>nZ _) _ (mem_map_of_mem _ (e.symm▸hu))
   change (u-2) / 2<=Z124 b at k2;clear*- k2 c4;omega
  have g1:∃ u∈b,u=4\/u=5:=by
   by_contra k0;push Not at k0
   have j6:Z124 b=0:=by dsimp[Z124];rw[e,sum_eq_zero_iff];intro y hy;obtain ⟨u,hu,rfl⟩:=mem_map.mp hy;have h2:=c6 u hu;have h5:=d3 u hu;have hn:=k0 u hu;clear*- h2 h5 hn;omega
   clear*- j6 c4;omega
  by_cases k3:h=1
  ·
   subst k3;by_cases s:b.card=(Z123 c).card
   ·
    by_cases c8:1<=c.count 1
    ·
     obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,g2⟩ :=
      Z136 (l:=b.card) hc s (by clear*- c1;omega) (by rw[<- e];exact i) b4 c8 true
     exact b6 B0 BP BQ (Or.inr (by clear*- c4;omega)) o b2 a9 t r a7 a8 w (by simpa using g2)
    · obtain ⟨_,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu);clear*- a2 c8 s v e i c3;rw[e] at i;omega
   ·
    have e3:b.card+1<=(Z123 c).card:=by clear*- e a5 s;rw[e] at a5;omega
    obtain ⟨u,f9,rfl | rfl⟩:=g1
    ·
     by_cases h5:5∈b
     · exact c9 5 0 0 0 h5 le_rfl rfl (by clear*-;omega) (nZ _) (nZ _) (nZ _) (by simpa using e3) (Or.inr rfl)
     ·
      have h3:3∈b:=by
       have k8:Z127 b=0:=by
        by_contra g4
        obtain ⟨y,hy⟩:=cPe.mp (by clear*- g4;omega:0< Z127 b);obtain ⟨g3,h7,_⟩:=mMf.mp hy;have e1:y∈b:=e▸g3;have f3:=d3 y e1;have f4:y=5:=by clear*- h7 f3;omega
        subst f4;exact h5 e1
       have j9:0< b.count 3:=by clear*- d2 b9 k8;dsimp[Z125,Z127] at *;omega
       exact count_pos.mp j9
      exact e9 0 0 f9 h3 rfl (nZ _) (nZ _) (by clear*- c1;omega) (by simpa using e3) (Or.inr rfl)
    · exact c9 5 0 0 0 f9 le_rfl rfl (by clear*-;omega) (nZ _) (nZ _) (nZ _) (by simpa using e3) (Or.inr rfl)
  ·
   have c0:2<=h:=by clear*- hh k3;omega
   by_cases h5:5∈b
   ·
    have j0:Z127 b=1:=by
     have k5:1<=Z127 b:=cPe.mpr ⟨5,mMf.mpr ⟨e.symm▸h5,by decide⟩⟩
     clear*- k5 f1 c4;dsimp[Z127,Z124] at *;omega
    have f7:2*h-3+(c.card-b.card)<=b.count 3:=by clear*- c0 d7 b5 c4 b9 j0 j5;dsimp[Z125,Z127] at *;omega
    by_cases j:3<=h\/b.card< (Z123 c).card
    ·
     have j7:1+b.count 3<=b.card:=Z155 h5 (by decide:(3:ℕ)≠5)
     obtain ⟨_,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu);refine Z156 f0 b4 hb hc v b5 c6 e i false 5 le_rfl c0 h5 ?_ ?_ ?_ ?_
     · clear*- j c0 f7 a2;rcases j with h3 | e4 <;> simp <;> omega
     · clear*- j c0 f7 a2 j7;rcases j with h3 | e4 <;> simp <;> omega
     · clear*- j c0 e i;rw[e] at i;rcases j with h3 | e4 <;> omega
     · clear*- j c0 e a5;rw[e] at a5;rcases j with h3 | e4 <;> omega
    ·
     have b8:h=2:=by clear*- c0 j;omega
     have s:b.card=(Z123 c).card:=by clear*- e a5 j;rw[e] at a5;omega
     have f8:1<=(b.erase 5).count 3:=by rw[count_erase_of_ne (by decide:(3:ℕ)≠5)];clear*- b8 f7;omega
     obtain ⟨W0,a6,e0,d9,_,b7,a4,_⟩ :=
      Z150 (l:=b.card) (t3:=1) (p33:=0) c6 (by clear*-;omega) h5 le_rfl f8 (by clear*-;omega)
     by_cases c8:1<=c.count 1
     ·
      obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,d4⟩ :=
       Z136 (l:=b.card) hc s (by clear*- c1;omega) (by rw[<- e];exact i) b4 c8 false
      exact Z118 (p33:=0) (t2:=0) (t3:=1) (r1_orig:=0)
       (by clear*- c1;omega) (by rw[<- e];exact i) b4 le_rfl (by clear*-;omega)
       W0 B0 a6 o e0 d9 (λ _ h1 h2=>by clear*- h1 h2;omega) (nZ _)
       BP BQ b2 a9 (by have e5:=hb.2.1;clear*- e5 a4;omega) t
       (by clear*- v b8 r;omega) a7 a8 w (by simpa using b7)
       (by simp only[bFt,↓reduceIte] at d4;rcases d4 with h0 | h1;exact Or.inr (Or.inr (Or.inr (Or.inl h0)));exact Or.inr (Or.inr (Or.inr (Or.inr h1))))
     ·
      obtain ⟨_,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu)
      obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,_,_⟩ :=
       Z134 hc (by clear*- c1;omega:0< b.card) (by rw[<- e];exact i) b4 (by clear*- s;omega)
      have f6:((p-b.card)-BP.length)%3=0:=by clear*- a2 c8 s r v b8 e i c3;rw[e] at i;omega
      exact Z118 (p33:=0) (t2:=0) (t3:=1) (r1_orig:=0)
       (by clear*- c1;omega) (by rw[<- e];exact i) b4 le_rfl (by clear*-;omega)
       W0 B0 a6 o e0 d9 (λ _ h1 h2=>by clear*- h1 h2;omega) (nZ _)
       BP BQ b2 a9 (by have e5:=hb.2.1;clear*- e5 a4;omega) t
       (by clear*- v b8 r;omega) a7 a8 w (by simpa using b7)
       (Or.inr (Or.inr (Or.inr (Or.inl f6))))
   ·
    have h4:4∈b:=by obtain ⟨u,hu,rfl | rfl⟩:=g1;exact hu;exact absurd hu h5
    have j1:Z127 b=0:=by
     by_contra g4
     obtain ⟨y,hy⟩:=cPe.mp (by clear*- g4;omega:0< Z127 b);obtain ⟨g3,h7,_⟩:=mMf.mp hy;have e1:y∈b:=e▸g3;have f3:=d3 y e1;have f4:y=5:=by clear*- h7 f3;omega
     subst f4;exact h5 e1
    have d8:b.count 3=2*h-2+(c.card-b.card):=by clear*- c0 d7 b5 c4 b9 j1 j5;dsimp[Z125,Z127] at *;omega
    have h3:3∈b:=count_pos.mp (by clear*- c0 d8;omega);by_cases j:3<=h\/b.card< (Z123 c).card
    ·
     have j8:1+b.count 3<=b.card:=Z155 h4 (by decide:(3:ℕ)≠4)
     obtain ⟨_,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu);refine Z156 f0 b4 hb hc v b5 c6 e i true 5 le_rfl c0 ⟨h4,h3⟩ ?_ ?_ ?_ ?_
     · clear*- j c0 d8 a2;rcases j with h3' | e4 <;> simp <;> omega
     · clear*- j c0 d8 a2 j8;rcases j with h3' | e4 <;> simp <;> omega
     · clear*- j c0 e i;rw[e] at i;rcases j with h3' | e4 <;> omega
     · clear*- j c0 e a5;rw[e] at a5;rcases j with h3' | e4 <;> omega
    ·
     have b8:h=2:=by clear*- c0 j;omega
     have s:b.card=(Z123 c).card:=by clear*- e a5 j;rw[e] at a5;omega
     have f8:1<=((b.erase 4).erase 3).count 3:=by rw[count_erase_self,count_erase_of_ne (by decide:(3:ℕ)≠4)];clear*- b8 d8;omega
     obtain ⟨W0,a6,c5,b7,a4,_⟩:=Z151 (l:=b.card) (t3:=1) c6 (by clear*-;omega) h4 h3 f8;by_cases c8:1<=c.count 1
     ·
      obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,d4⟩ :=
       Z136 (l:=b.card) hc s (by clear*- c1;omega) (by rw[<- e];exact i) b4 c8 false
      exact Z119 (t2:=0) (t3:=1) (r1_orig:=0)
       c1 (by rw[<- e];exact i) b4 W0 B0 a6 o c5 (nZ _)
       BP BQ b2 a9 (by have e5:=hb.2.1;clear*- e5 a4;omega) t
       (by clear*- v b8 r;omega) a7 a8 w (by simpa using b7)
       (by simp only[bFt,↓reduceIte] at d4;rcases d4 with h0 | h1;exact Or.inr (Or.inr (Or.inr (Or.inl h0)));exact Or.inr (Or.inr (Or.inr (Or.inr h1))))
     ·
      obtain ⟨_,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu)
      obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,_,_⟩ :=
       Z134 hc (by clear*- c1;omega:0< b.card) (by rw[<- e];exact i) b4 (by clear*- s;omega)
      have f6:((p-b.card)-BP.length)%3=0:=by clear*- a2 c8 s r v b8 e i c3;rw[e] at i;omega
      exact Z119 (t2:=0) (t3:=1) (r1_orig:=0)
       c1 (by rw[<- e];exact i) b4 W0 B0 a6 o c5 (nZ _)
       BP BQ b2 a9 (by have e5:=hb.2.1;clear*- e5 a4;omega) t
       (by clear*- v b8 r;omega) a7 a8 w (by simpa using b7)
       (Or.inr (Or.inr (Or.inr (Or.inl f6))))
 ·
  have d1:2<=Z124 b:=by clear*- h6 c4;omega
  by_cases s:b.card=(Z123 c).card
  ·
   by_cases c8:1<=c.count 1
   ·
    obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,g2⟩ :=
     Z136 (l:=b.card) hc s (by clear*- c1;omega) (by rw[<- e];exact i) b4 c8 true
    exact b6 B0 BP BQ (Or.inl d1) o b2 a9 t r a7 a8 w (by simpa using g2)
   ·
    obtain ⟨m3,a2,_⟩:=Z129 (λ u hu=>hc.1 u hu);have g6:c.count 1=0:=by clear*- c8;omega
    have d6:c.card=b.card:=by clear*- a2 g6 s;omega
    by_cases g7:(p-b.card)%2=0
    ·
     obtain ⟨B0,BP,BQ,o,_,b2,a9,t,r,a7,a8,w,_,_⟩ :=
      Z134 hc (by clear*- c1;omega:0< b.card) (by rw[<- e];exact i) b4 (by clear*- s;omega)
     have k6:BP.length=0:=by clear*- r d6;omega
     exact b6 B0 BP BQ (Or.inl d1) o b2 a9 t r a7 a8 w (by rw[k6];simpa using g7)
    ·
     have f2:(p-b.card)%2=1:=by clear*- g7;omega
     have c0:2<=h:=by clear*- hh v d6 e i c3;rw[e] at i;omega
     by_cases k1:1<=b.count 3
     · exact Z159 b4 c3 hb hc v c1 e6 e b5 d1 i d6 g6 d7 f2 c0 k1
     · exact Z157 b4 c3 hb hc v c1 c6 e b5 i s d6 d7 d2 f2 (by clear*- k1;omega)
  ·
   exact Z158 hh f0 b4 hb hc v c1 c6 e b5 d1 i a5
    (by clear*- e a5 s;rw[e] at a5;omega) b9 f1 d7 d2 b6 c9 e9
theorem Z161 {p q h:ℕ} (hh:1<=h) (s:2<=q) (r:q<=p) (a4:Nat.gcd p q=1) {b c:MN} (v:Branch (p+q) b) (t:Branch (p+q) c) (e:b.card+c.card+2*h=p+q) (b4:3<=b.card) (a5:b.card<=c.card):Rlz (p+q) {p,q} b c:=by
 by_cases o:q<=(Z123 b).card/\q<=(Z123 c).card
 · exact Z141 hh s r v t e a5 o.1 o.2
 ·
  by_cases a2:(Z123 c).card< q/\(Z123 c).card< (Z123 b).card
  ·
   apply Z74;obtain ⟨_,a7,_⟩:=Z129 (λ u hu=>t.1 u hu);obtain ⟨_,a8,_⟩:=Z129 (λ u hu=>v.1 u hu);have b2:=Z133 t (by omega:c.card+b.card+2*h=p+q);exact Z142 hh s r t v (by omega) a2.1 (by omega) (by omega) (by omega)
  ·
   have i:(Z123 b).card< q:=by omega
   have j:(Z123 b).card<=(Z123 c).card:=by omega
   by_cases a9:1<=b.count 1
   · have b5:=Z133 v e;exact Z142 hh s r v t e i j a9 (by omega)
   ·
    have w:b.count 1=0:=by omega
    by_cases a6:Z124 b=0
    · exact Z149 hh s r a4 v t e a5 w a6 i j
    · exact Z160 hh s r a4 v t e a5 b4 w (by omega) i j
theorem theorem_H1:∀(d:ℕ),6<=d->∀ a b c:MN,Branch d a->Branch d b->Branch d c->a.card=2->a.card<=b.card->b.card<=c.card->(∃ h:ℕ,(d-a.card)+(d-b.card)+(d-c.card)=2*(d+h-1))->((1-1 / (a.lcm:ℚ))+(1-1 / (b.lcm:ℚ))+(1-1 / (c.lcm:ℚ))≠2)->∃ x y z:Perm (Fin d),fC x=a/\fC y=b/\fC z=c/\x*y*z=1/\Transitive x y z:=by
 intro d hd a b c ha hb hc a9 a8 c3 ⟨h,b9⟩ _
 rw[card_eq_two] at a9;obtain ⟨u,v,rfl⟩:=a9;have a5:0< u:=ha.1 u (by simp);have a4:0< v:=ha.1 v (by simp);have e:u+v=d:=by simpa[iC] using ha.2.1
 have o:Nat.gcd u v=1:=by
  have r:Nat.gcd u v ∣ ({u,v}:MN).gcd:=Multiset.dvd_gcd.mpr λ x hx=>by
   simp only[iC,mem_cons,mem_singleton] at hx;rcases hx with b6 | b5
   · rw[b6];exact Nat.gcd_dvd_left u v
   · rw[b5];exact Nat.gcd_dvd_right u v
  rw[ha.2.2.2] at r;exact Nat.eq_one_of_dvd_one r
 suffices a2:∀ {p q:ℕ},1<=q->q<=p->p+q=d->Nat.gcd p q=1 ->
   Rlz (p+q) {p,q} b c by
  by_cases b7:v<=u
  · have i:=a2 a4 b7 e o;rw[e] at i;exact i
  ·
   have b8:u<=v:=by omega
   have i:=a2 a5 b8 (by omega) (by rw[Nat.gcd_comm];exact o);rw[aCm v u,e,pair_comm v u] at i;exact i
 intro p q hq a7 c1 a6;subst c1
 have b4:b.card<=p+q:=by
  have r:b.card<=b.sum:=by
   have w:∀ s:MN,(∀ n∈s,1<=n)->s.card<=s.sum:=λ s hs=>by
    induction s using induction_on with | empty=>simp | cons x t ih =>
     have:=hs x (by simp);have:=ih (λ n hn=>hs n (mem_cons_of_mem hn));simp;omega
   exact w b (λ n hn=>hb.1 n hn)
  rw[hb.2.1] at r;exact r
 have b2:c.card<=p+q:=by
  have r:c.card<=c.sum:=by
   have w:∀ s:MN,(∀ n∈s,1<=n)->s.card<=s.sum:=λ s hs=>by
    induction s using induction_on with | empty=>simp | cons x t ih =>
     have:=hs x (by simp);have:=ih (λ n hn=>hs n (mem_cons_of_mem hn));simp;omega
   exact w c (λ n hn=>hc.1 n hn)
  rw[hc.2.1] at r;exact r
 have j:b.card+c.card+2*h=p+q:=by simp only[iC,card_cons,mCs] at b9 a8;omega
 by_cases c0:q=1
 · subst c0;exact Z48 (by omega) hb hc j
 ·
  by_cases c2:h=0
  · subst c2;exact Z79 hq a7 hb hc (by omega)
  ·
   by_cases c5:b.card=2
   · exact Z49 (h:=h) (by omega) hq hd a6 hb hc c5 (by omega)
   ·
    have c4:3<=b.card:=by simp at a8;omega
    exact Z161 (by omega) (by omega) a7 a6 hb hc j c4 c3
end ZieveH1
theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1.H1 := by exact ZieveH1.theorem_H1
