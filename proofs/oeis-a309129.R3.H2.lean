import OMAReductions.R_oeis_a309129_R3
import Mathlib
section
namespace OMA.R_oeis_a309129_R3_H2_R1
open OMA.S_oeis_a309129 OMA.R_oeis_a309129_R3
def H1:Prop:=
 ∀m:ℕ,7392< m → Squarefree m → m % 8≠ 7 → IsTerm m → False
def H2:Prop:=
 ∀m:ℕ,7392< m → Squarefree m → m % 8= 7 → IsTerm m → False
def H3:Prop:=
 ∀m f:ℕ,7392< f ^ 2* m → Squarefree m → Squarefree f → 1< f → Odd f →
  Nat.Coprime f m →
  (∀p:ℕ,p.Prime → p∣ f → p ^ 4≤ f ^ 2* m) →
  (∀p:ℕ,p.Prime → p∣ f →∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0) →
  IsTerm (f ^ 2* m) → False
section
set_option maxRecDepth 200000 in
private theorem tbl17_valid:
  ∀pm∈ ([(3,4),(5,18),(7,104),(11,1476),(13,5658),(17,107286),(19,324876),
   (23,8047776),(29,332473074),(31,1843574856),(37,96068509338),
   (41,1870503675702),(43,5117392458156),(47,136111353015328),
   (53,5310023542746834),(59,420134283961986372),
   (61,1662926210933060154)]:List (ℕ×ℕ)),
   pm.1.Prime∧pm.1≠ 2∧pm.1≤ 61∧
   ∀r:Fin pm.1,((pm.2>>> r.val) &&& 1)= 1 →
    r.val≠ 0∧∃x:Fin pm.1,(x.val* x.val+ r.val) % pm.1= 0:=by
 decide+kernel
private theorem tbl17_nodup:
  (([(3,4),(5,18),(7,104),(11,1476),(13,5658),(17,107286),(19,324876),
   (23,8047776),(29,332473074),(31,1843574856),(37,96068509338),
   (41,1870503675702),(43,5117392458156),(47,136111353015328),
   (53,5310023542746834),(59,420134283961986372),
   (61,1662926210933060154)]:List (ℕ×ℕ)).map Prod.fst).Nodup:=by
 decide
set_option maxRecDepth 200000 in
private theorem low_7392_check:
  ∀i:Fin 5544,
   ∃pm∈ ([(3,4),(5,18),(7,104),(11,1476),(13,5658),(17,107286),(19,324876),
    (23,8047776),(29,332473074),(31,1843574856),(37,96068509338),
    (41,1870503675702),(43,5117392458156),(47,136111353015328),
    (53,5310023542746834),(59,420134283961986372),
    (61,1662926210933060154)]:List (ℕ×ℕ)),
    pm.1* pm.1≤ 1849+ i.val∧((pm.2>>> ((1849+ i.val) % pm.1)) &&& 1)= 1:=by
 decide+kernel
set_option maxRecDepth 200000 in
private theorem two_splits_1848_check:
  ∀i:Fin 1848,
   2≤ (([(3,4),(5,18),(7,104),(11,1476),(13,5658),(17,107286),(19,324876),
    (23,8047776),(29,332473074),(31,1843574856),(37,96068509338),
    (41,1870503675702),(43,5117392458156),(47,136111353015328),
    (53,5310023542746834),(59,420134283961986372),
    (61,1662926210933060154)]:List (ℕ×ℕ)).filter
    (fun pm=> ((pm.2>>> ((1+ i.val) % pm.1)) &&& 1)== 1)).length:=by
 decide+kernel
private theorem split_of_tbl_hit{n p:ℕ}
  (hhit:(n % p≠ 0)∧∃x:ℕ,(x* x+ n % p) % p= 0):
  ¬p∣ n∧IsSquare ((-(n:ℤ):ZMod p)):=by
 refine⟨by rw[Nat.dvd_iff_mod_eq_zero];exact hhit.1,?_⟩
 obtain⟨x,hx⟩:=hhit.2
 have hdvd:p∣ x* x+ n % p:=Nat.dvd_of_mod_eq_zero hx
 have hz:((x* x+ n % p:ℕ):ZMod p)= 0:=(ZMod.natCast_eq_zero_iff _ p).mpr hdvd
 push_cast at hz
 rw[ZMod.natCast_mod]at hz
 refine⟨(x:ZMod p),?_⟩
 rw[Int.cast_natCast]
 linear_combination-hz
private theorem not_term_low{k:ℕ}(hlo:1848< k) (hhi:k≤ 7392):¬IsTerm k:=by
 intro ht
 let idx:Fin 5544:=⟨k - 1849,by omega⟩
 obtain⟨pm,hmem,hsq,hbit⟩:=low_7392_check idx
 have hk_eq:1849+ idx.val= k:=by dsimp[idx];omega
 rw[hk_eq]at hsq hbit
 obtain⟨hpr,hne2,-,hval⟩:=tbl17_valid pm hmem
 have hlt:k % pm.1< pm.1:=Nat.mod_lt k hpr.pos
 obtain⟨hr0,x,hx⟩:=hval ⟨k % pm.1,hlt⟩ hbit
 obtain⟨hnd,hsqz⟩:=split_of_tbl_hit ⟨hr0,x.val,hx⟩
 exact ht.2 pm.1 hpr hne2 hsq hnd hsqz
private theorem two_splits_le_1848{n:ℕ}(hn1:0< n) (hn2:n≤ 1848) (p:ℕ):
  ∃q:ℕ,q.Prime∧q≠ 2∧q≠ p∧q≤ 61∧¬q∣ n∧IsSquare ((-(n:ℤ):ZMod q)):=by
 let idx:Fin 1848:=⟨n - 1,by omega⟩
 have hlen:=two_splits_1848_check idx
 have hn_eq:1+ idx.val= n:=by dsimp[idx];omega
 rw[hn_eq]at hlen
 set L:=([(3,4),(5,18),(7,104),(11,1476),(13,5658),(17,107286),(19,324876),
   (23,8047776),(29,332473074),(31,1843574856),(37,96068509338),
   (41,1870503675702),(43,5117392458156),(47,136111353015328),
   (53,5310023542746834),(59,420134283961986372),
   (61,1662926210933060154)]:List (ℕ×ℕ))
 set F:=L.filter (fun pm=> ((pm.2>>> (n % pm.1)) &&& 1)== 1)
 have hnodupF:(F.map Prod.fst).Nodup:=
  tbl17_nodup.sublist ((List.filter_sublist).map Prod.fst)
 match hF:F with
 | []=> simp at hlen
 | [_]=> simp at hlen
 | a::b::rest=>
  have hab:a.1≠ b.1:=by
   simp only[List.map_cons,List.nodup_cons,List.mem_cons,not_or]at hnodupF
   exact hnodupF.1.1
  have hmemF:∀x∈ F,x∈ L∧((x.2>>> (n % x.1)) &&& 1)= 1:=by
   intro x hx
   have:=List.mem_filter.mp hx
   exact⟨this.1,by simpa using this.2⟩
  have haF:a∈ F:=by rw[hF];simp
  have hbF:b∈ F:=by rw[hF];simp
  by_cases hap:a.1≠ p
  ·obtain⟨haL,habit⟩:=hmemF a haF
   obtain⟨hpr,hne2,hle,hval⟩:=tbl17_valid a haL
   obtain⟨hr0,x,hx⟩:=hval ⟨n % a.1,Nat.mod_lt n hpr.pos⟩ habit
   obtain⟨hnd,hsqz⟩:=split_of_tbl_hit ⟨hr0,x.val,hx⟩
   exact⟨a.1,hpr,hne2,hap,hle,hnd,hsqz⟩
  ·have hbp:b.1≠ p:=by intro h;exact hab (by omega)
   obtain⟨hbL,hbbit⟩:=hmemF b hbF
   obtain⟨hpr,hne2,hle,hval⟩:=tbl17_valid b hbL
   obtain⟨hr0,x,hx⟩:=hval ⟨n % b.1,Nat.mod_lt n hpr.pos⟩ hbbit
   obtain⟨hnd,hsqz⟩:=split_of_tbl_hit ⟨hr0,x.val,hx⟩
   exact⟨b.1,hpr,hne2,hbp,hle,hnd,hsqz⟩
private theorem sq_mul_isSquare{p q n:ℕ}(hsq:IsSquare ((-(n:ℤ):ZMod q))):
  IsSquare ((-((p ^ 2* n:ℕ):ℤ):ZMod q)):=by
 obtain⟨r,hr⟩:=hsq
 refine⟨(p:ZMod q)* r,?_⟩
 push_cast
 have hr':-(n:ZMod q)= r* r:=by simpa[Int.cast_natCast] using hr
 calc-((p:ZMod q) ^ 2* (n:ZMod q))
     = (p:ZMod q) ^ 2* (-(n:ZMod q)):=by ring
   _= (p:ZMod q) ^ 2* (r* r):=by rw[hr']
   _= ((p:ZMod q)* r)* ((p:ZMod q)* r):=by ring
end
theorem main:H1 → H2 → H3 → OMA.R_oeis_a309129_R3.H2:=by
 classical
 intro hH1 hH2 hH3
 intro k₀ hk₀ _ _ _ ht₀
 have hex:∃k:ℕ,1848< k∧IsTerm k:=⟨k₀,hk₀,ht₀⟩
 let k:=Nat.find hex
 have hk_spec:1848< k∧IsTerm k:=Nat.find_spec hex
 have hk_min:∀n:ℕ,n< k →¬(1848< n∧IsTerm n):=fun n hn=> Nat.find_min hex hn
 have hk_gt:7392< k:=by
  by_contra hle
  exact not_term_low hk_spec.1 (by omega) hk_spec.2
 have hsq_dvd:∀p:ℕ,p.Prime → p ^ 2∣ k →
   p≠ 2∧¬p ^ 3∣ k∧p ^ 4≤ k∧
   IsSquare ((-((k/ p ^ 2:ℕ):ℤ):ZMod p)):=by
  intro p hp hp2
  set n:=k/ p ^ 2
  have hkn:p ^ 2* n= k:=Nat.mul_div_cancel' hp2
  have hn_pos:0< n:=by
   have hk0:0< k:=hk_spec.2.1
   have:p ^ 2≤ k:=Nat.le_of_dvd hk0 hp2
   exact Nat.div_pos this (pow_pos hp.pos 2)
  have hn_lt:n< k:=by
   have hp4:4≤ p ^ 2:=by have:=hp.two_le;nlinarith
   nlinarith
  have hn_gt:1848< n:=by
   by_contra hle
   obtain⟨q,hq,hq2,hqp,hq61,hqnd,hqsq⟩:=two_splits_le_1848 hn_pos (by omega) p
   have hq_sqk:q* q≤ k:=by nlinarith
   have hq_ndk:¬q∣ k:=by
    rw[← hkn]
    intro hd
    rcases hq.dvd_mul.mp hd with hd1 | hd2
    ·exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd1))
    ·exact hqnd hd2
   have hq_sqk':IsSquare ((-(k:ℤ):ZMod q)):=by
    rw[← hkn]
    exact sq_mul_isSquare hqsq
   exact hk_spec.2.2 q hq hq2 hq_sqk hq_ndk hq_sqk'
  have hn_not:¬IsTerm n:=fun htn=> hk_min n hn_lt ⟨hn_gt,htn⟩
  unfold IsTerm at hn_not
  push Not at hn_not
  obtain⟨q,hq,hq2,hq_le,hq_nd,hq_sq⟩:=hn_not hn_pos
  have hqp:q= p:=by
   by_contra hne
   have hq_sqk:q* q≤ k:=le_trans hq_le (le_of_lt hn_lt)
   have hq_ndk:¬q∣ k:=by
    rw[← hkn]
    intro hd
    rcases hq.dvd_mul.mp hd with hd1 | hd2
    ·exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd1))
    ·exact hq_nd hd2
   have hq_sqk':IsSquare ((-(k:ℤ):ZMod q)):=by
    rw[← hkn]
    exact sq_mul_isSquare hq_sq
   exact hk_spec.2.2 q hq hq2 hq_sqk hq_ndk hq_sqk'
  subst hqp
  refine⟨hq2,?_,?_,hq_sq⟩
  ·intro hp3
   apply hq_nd
   obtain⟨t,ht⟩:=hp3
   have:q ^ 2* n= q ^ 2* (q* t):=by rw[hkn,ht];ring
   have hn_eq:n= q* t:=mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) this
   exact⟨t,hn_eq⟩
  ·have:q ^ 4= q ^ 2* (q* q):=by ring
   rw[this,← hkn]
   exact Nat.mul_le_mul_left (q ^ 2) hq_le
 let S:Finset ℕ:=k.primeFactors.filter (fun p=> p ^ 2∣ k)
 let f:ℕ:=∏p∈ S,p
 have hf_pos:0< f:=Finset.prod_pos fun p hp=>
  (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
 have hf2_dvd:f ^ 2∣ k:=by
  have hpow:f ^ 2=∏p∈ S,p ^ 2:=by
   dsimp[f]
   rw[Finset.prod_pow]
  rw[hpow]
  have hsub:∀T:Finset ℕ,(∀p∈ T,p.Prime∧p ^ 2∣ k) → (∏p∈ T,p ^ 2)∣ k:=by
   intro T
   refine Finset.induction_on T (fun _=> by simp) ?_
   intro a s has ih hT
   rw[Finset.prod_insert has]
   have ha:=hT a (Finset.mem_insert_self a s)
   have hs:(∏p∈ s,p ^ 2)∣ k:=ih fun p hp=> hT p (Finset.mem_insert_of_mem hp)
   have hcop_as:Nat.Coprime (a ^ 2) (∏p∈ s,p ^ 2):=by
    refine Nat.Coprime.prod_right fun p hp=> ?_
    have hp':=(hT p (Finset.mem_insert_of_mem hp)).1
    have hne:a≠ p:=fun h=> has (h▸ hp)
    exact((Nat.coprime_primes ha.1 hp').mpr hne).pow 2 2
   exact hcop_as.mul_dvd_of_dvd_of_dvd ha.2 hs
  exact hsub S fun p hp=> ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
   (Finset.mem_filter.mp hp).2⟩
 let m:ℕ:=k/ f ^ 2
 have hkm:f ^ 2* m= k:=Nat.mul_div_cancel' hf2_dvd
 have hp_dvd_f_iff:∀p:ℕ,p.Prime → (p∣ f ↔ p∈ S):=by
  intro p hp
  constructor
  ·intro hpf
   obtain⟨q,hqS,hpq⟩:=(hp.prime.dvd_finsetProd_iff id).mp hpf
   have hq:=(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
   have heq:p= q:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
   exact heq▸ hqS
  ·intro hpS
   exact Finset.dvd_prod_of_mem _ hpS
 have hsq_f:Squarefree f:=by
  rw[Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hpf:p∣ f:=dvd_trans (dvd_mul_left p p) hp2
  have hpS:p∈ S:=(hp_dvd_f_iff p hp).mp hpf
  have hfac:f= p*∏q∈ S.erase p,q:=(Finset.mul_prod_erase S id hpS).symm
  have hp_rest:p∣∏q∈ S.erase p,q:=by
   have:p* p∣ p*∏q∈ S.erase p,q:=by rwa[← hfac]
   exact(mul_dvd_mul_iff_left hp.ne_zero).mp this
  obtain⟨q,hq_er,hpq⟩:=(hp.prime.dvd_finsetProd_iff id).mp hp_rest
  have hqS:=Finset.mem_of_mem_erase hq_er
  have hq:=(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
  have heq:p= q:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  exact(Finset.ne_of_mem_erase hq_er) heq.symm
 have hf_odd:Odd f:=by
  rw[Nat.odd_iff]
  by_contra hne
  have h2f:2∣ f:=by omega
  have h2S:2∈ S:=(hp_dvd_f_iff 2 Nat.prime_two).mp h2f
  have h22:2 ^ 2∣ k:=(Finset.mem_filter.mp h2S).2
  exact(hsq_dvd 2 Nat.prime_two h22).1 rfl
 have hcop:Nat.Coprime f m:=by
  rw[Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain⟨p,hp,hpg⟩:=Nat.exists_prime_and_dvd hne
  have hpf:p∣ f:=hpg.trans (Nat.gcd_dvd_left f m)
  have hpm:p∣ m:=hpg.trans (Nat.gcd_dvd_right f m)
  have hpS:p∈ S:=(hp_dvd_f_iff p hp).mp hpf
  have hp2:p ^ 2∣ k:=(Finset.mem_filter.mp hpS).2
  have hp3:p ^ 3∣ k:=by
   rw[← hkm]
   have h1:p ^ 2∣ f ^ 2:=pow_dvd_pow_of_dvd hpf 2
   have:p ^ 2* p∣ f ^ 2* m:=mul_dvd_mul h1 hpm
   simpa[pow_succ] using this
  exact(hsq_dvd p hp hp2).2.1 hp3
 have hsq_m:Squarefree m:=by
  rw[Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2m
  have hp2k:p ^ 2∣ k:=by
   rw[← hkm]
   exact dvd_trans (by simpa[sq] using hp2m) (dvd_mul_left m (f ^ 2))
  have hpS:p∈ S:=Finset.mem_filter.mpr
   ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_pow_self p (by decide:2≠ 0)) hp2k,
    hk_spec.2.1.ne'⟩,hp2k⟩
  have hpf:p∣ f:=(hp_dvd_f_iff p hp).mpr hpS
  have hpm:p∣ m:=dvd_trans (dvd_mul_left p p) hp2m
  have h1:p∣ Nat.gcd f m:=Nat.dvd_gcd hpf hpm
  rw[hcop.gcd_eq_one]at h1
  exact hp.not_dvd_one h1
 by_cases hf1:f= 1
 ·have hmk:m= k:=by rw[← hkm,hf1];ring
  rw[← hmk]at hk_gt hk_spec
  by_cases h8:m % 8= 7
  ·exact hH2 m hk_gt hsq_m h8 hk_spec.2
  ·exact hH1 m hk_gt hsq_m h8 hk_spec.2
 ·have hf_gt1:1< f:=by omega
  have hmin:∀p:ℕ,p.Prime → p∣ f → p ^ 4≤ f ^ 2* m:=by
   intro p hp hpf
   rw[hkm]
   have hpS:p∈ S:=(hp_dvd_f_iff p hp).mp hpf
   exact(hsq_dvd p hp (Finset.mem_filter.mp hpS).2).2.2.1
  have hsplit:∀p:ℕ,p.Prime → p∣ f →∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0:=by
   intro p hp hpf
   have:Fact p.Prime:=⟨hp⟩
   have hpS:p∈ S:=(hp_dvd_f_iff p hp).mp hpf
   have hsq_quot:=(hsq_dvd p hp (Finset.mem_filter.mp hpS).2).2.2.2
   obtain⟨g,hfg⟩:=hpf
   have hpg:¬p∣ g:=by
    intro h
    apply Nat.squarefree_iff_prime_squarefree.mp hsq_f p hp
    rw[hfg]
    obtain⟨u,rfl⟩:=h
    exact⟨u,by ring⟩
   have hpm:¬p∣ m:=by
    intro h
    have h1:p∣ Nat.gcd f m:=Nat.dvd_gcd (⟨g,hfg⟩) h
    rw[hcop.gcd_eq_one]at h1
    exact hp.not_dvd_one h1
   have hquot:k/ p ^ 2= g ^ 2* m:=by
    have hk_eq:k= p ^ 2* (g ^ 2* m):=by rw[← hkm,hfg];ring
    rw[hk_eq,Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
   rw[hquot]at hsq_quot
   obtain⟨r,hr⟩:=hsq_quot
   have hg0:(g:ZMod p)≠ 0:=by
    intro hz
    exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
   have hm0:(m:ZMod p)≠ 0:=by
    intro hz
    exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hz)
   let t:ZMod p:=r* (g:ZMod p)⁻¹
   have hsqt:t ^ 2+ (m:ZMod p)= 0:=by
    have hr':-((g:ZMod p) ^ 2* (m:ZMod p))= r* r:=by
     simpa[Int.cast_natCast] using hr
    have hmul:(t ^ 2+ (m:ZMod p))* (g:ZMod p) ^ 2= 0:=by
     dsimp[t]
     have hginv:(g:ZMod p)⁻¹* (g:ZMod p)= 1:=inv_mul_cancel₀ hg0
     calc((r* (g:ZMod p)⁻¹) ^ 2+ (m:ZMod p))* (g:ZMod p) ^ 2
         = r* r* ((g:ZMod p)⁻¹* (g:ZMod p)) ^ 2+ (g:ZMod p) ^ 2* (m:ZMod p):=by ring
       _= r* r+ (g:ZMod p) ^ 2* (m:ZMod p):=by rw[hginv];ring
       _= -((g:ZMod p) ^ 2* (m:ZMod p))+ (g:ZMod p) ^ 2* (m:ZMod p):=by rw[← hr']
       _= 0:=by ring
    exact(mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hg0)
   have ht0:t≠ 0:=by
    intro hz
    rw[hz]at hsqt
    simp at hsqt
    exact hm0 hsqt
   exact⟨t,ht0,hsqt⟩
  exact hH3 m f (by rw[hkm];exact hk_gt) hsq_m hsq_f hf_gt1 hf_odd hcop hmin hsplit
   (by rw[hkm];exact hk_spec.2)
end OMA.R_oeis_a309129_R3_H2_R1
end
section
namespace A309129Order
def hasOneClassPerGenus(D:ℕ):Prop:=
 0< D∧(D % 4= 0∨D % 4= 3)∧
  ∀a b c:ℤ,
   0< a →
   b ^ 2 - 4* a* c= -(D:ℤ) →
   Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)= 1 →
   |b|≤ a →
   a≤ c →
   (|b|= a → 0≤ b) →
   (a= c → 0≤ b) →
   b= 0∨b= a∨a= c
end A309129Order
namespace OneClassTheory
open A309129Order
private theorem residue_four(x:ℤ):
  x^2 % 4= 0∧x%2=0∨x^2 % 4= 1∧x%2=1:=by
 have hh:x%2= 0∨x%2= 1:=by omega
 rcases hh with h|h
 ·have he:x^2= 4*(x/2)^2:=by
   conv_lhs=> rw[show x=2*(x/2) by omega]
   ring
  omega
 ·have he:x^2= 4*((x/2)^2+x/2)+1:=by
   conv_lhs=> rw[show x=2*(x/2)+1 by omega]
   ring
  omega
private theorem h_center{a:ℤ}(ha:0< a) (b:ℤ):
  ∃r:ℤ,|b - 2*a*r|≤ a:=by
 use (b+a)/(2*a)
 have he:=Int.emod_add_mul_ediv (b+a) (2*a)
 have h₀:=Int.emod_nonneg (b+a) (show 2*a≠0 by omega)
 have h₁:=Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
 rw[abs_le]
 constructor<;> omega
private def Pr(a b c:ℤ):Prop:=
 ∀d:ℤ,d∣ a → d∣ b → d∣ c → d∣ 1
private theorem pr_gcd{a b c:ℤ}(h:Pr a b c):
  Int.gcd a (Int.gcd b c)= 1:=by
 have ha:=Int.gcd_dvd_left a (Int.gcd b c)
 have hd:=Int.gcd_dvd_right a (Int.gcd b c)
 have he:=h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
 exact Nat.dvd_one.mp (by exact_mod_cast he)
private theorem shift_pr{a b c:ℤ}(h:Pr a b c) (r:ℤ):
  Pr a (b-2*a*r) (c-b*r+a*r^2):=by
 intro d ha hb hc
 have hb':d∣ b:=by
  have:=dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
  rwa[sub_add_cancel]at this
 have hc':d∣ c:=by
  have:=dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
  rwa[add_sub_cancel_right,sub_add_cancel]at this
 exact h d ha hb' hc'
private theorem coprime_prime{p:ℕ}(hp:p.Prime) {t:ℤ}(ht:¬(p:ℤ)∣ t):
  IsCoprime t (p:ℤ):=by
 apply Int.isCoprime_iff_gcd_eq_one.mpr
 have hd:=Int.gcd_dvd_right t (p:ℤ)
 rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd:Int.gcd t (p:ℤ)∣ p) with h|h
 ·exact h
 ·exact False.elim (ht (h▸ Int.gcd_dvd_left t (p:ℤ)))
private theorem split_aux{n:ℕ}(h4:n%4=0∨n%4=3)
  {a t:ℤ}(ha:0< a) (ho:IsCoprime 2 a)
  (ht:IsCoprime t a) (hd:a∣ t^2+(n:ℤ)):
  ∃b c:ℤ,b^2-4*a*c= -(n:ℤ)∧IsCoprime b a∧|b|≤ a:=by
 have hodd:a%2=1:=by
  obtain⟨u,v,huv⟩:=ho
  by_contra he
  have hh:(2:ℤ)∣ a:=by omega
  have hi:=dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
  rw[huv]at hi
  omega
 let z:ℤ:=n%4
 let w:=t+a*(t+z)
 have hw:w%2=z%2:=by
  dsimp only[w]
  rw[Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
  omega
 obtain⟨r,hr⟩:=h_center ha w
 let b:=w-2*a*r
 have hb:b%2=z%2:=by unfold b;rw[mul_assoc];omega
 have hdiv4:(4:ℤ)∣ b^2+(n:ℤ):=by
  have:=residue_four b
  dsimp only[z]at hb
  omega
 let j:=t+z-2*r
 have he:b=t+a*j:=by dsimp only[b,w,j];ring
 have hdiva:a∣ b^2+(n:ℤ):=by
  rw[show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw[he];ring]
  exact dvd_add hd (dvd_mul_right _ _)
 have hc:IsCoprime (4:ℤ) a:=by
  rw[show(4:ℤ)=2^2 by decide]
  exact ho.pow_left
 obtain⟨c,hc⟩:=hc.mul_dvd hdiv4 hdiva
 refine⟨b,c,by linarith only[hc],?_,hr⟩
 obtain⟨u,v,huv⟩:=ht
 exact⟨u,v-u*j,by rw[he];linear_combination huv⟩
private theorem pr_cop{a b:ℤ}(h:IsCoprime b a) (c:ℤ):Pr a b c:=by
 intro d ha hb _
 obtain⟨u,v,h⟩:=h
 rw[← h]
 exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
private def Candidate(n p a:ℕ):Prop:=
 0< (a:ℤ)∧∃b c x y:ℤ,b^2-4*(a:ℤ)*c= -(n:ℤ)∧
  Pr a b c∧(a:ℤ)*x^2+b*x*y+c*y^2= (p:ℤ)
private theorem reduce{n p:ℕ}(hn:0< n) (hex:∃a:ℕ,Candidate n p a):
  ∃a b c x y:ℤ,0< a∧b^2-4*a*c= -(n:ℤ)∧|b|≤ a∧a≤ c∧0≤ b∧
   Pr a b c∧a*x^2+b*x*y+c*y^2= (p:ℤ):=by
 classical
 let m:=Nat.find hex
 obtain⟨ha,b,c,x,y,hD,hP,hval⟩:Candidate n p m:=Nat.find_spec hex
 let a:=(m:ℤ)
 obtain⟨r,hr⟩:=h_center ha b
 let B:=b-2*a*r
 let C:=c-b*r+a*r^2
 let X:=x+r*y
 have hd:B^2-4*a*C= -(n:ℤ):=by
  dsimp only[B,C,a]
  linear_combination hD
 have hpr:Pr a B C:=shift_pr hP r
 have hv:a*X^2+B*X*y+C*y^2= (p:ℤ):=by
  dsimp only[X,B,C,a]
  linear_combination hval
 have hc:0< C:=by
  by_contra! h
  have hh:0< (n:ℤ):=by exact_mod_cast hn
  nlinarith only[hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0≤ a from ha.le) h]
 have hmin:a≤ C:=by
  have hcand:Candidate n p C.toNat:=by
   unfold Candidate
   rw[Int.toNat_of_nonneg hc.le]
   refine⟨hc,B,a,y,X,?_,fun d h₁ h₂ h₃=> hpr d h₃ h₂ h₁,?_⟩
   ·linear_combination hd
   ·linear_combination hv
  have h:=Nat.find_min' hex hcand
  change m≤ C.toNat at h
  unfold a
  omega
 by_cases hb:0≤ B
 ·exact⟨a,B,C,X,y,ha,hd,hr,hmin,hb,hpr,hv⟩
 ·have hpr':Pr a (-B) C:=fun d h₁ h₂ h₃=> hpr d h₁ (dvd_neg.mp h₂) h₃
  exact⟨a,-B,C,-X,y,ha,by rwa[neg_sq],by rwa[abs_neg],hmin,by omega,hpr',
   by rwa[neg_sq,neg_mul_neg]⟩
private theorem odd_cop{p:ℕ}(hp:p.Prime) (ho:p≠ 2):IsCoprime 2 (p:ℤ):=by
 apply coprime_prime hp
 intro hd
 exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)
theorem no_small_split{n p:ℕ}(h:hasOneClassPerGenus n) (hp:p.Prime) (ho:p≠ 2) (hs:∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (n:ℤ)):n≤ 4* p ^ 2:=by
 by_contra! hlt'
 obtain⟨t,ht,hd⟩:=hs
 let a:=(p:ℤ)
 have ha:1< a:=by unfold a;exact_mod_cast hp.one_lt
 have hlt:4*a^2< (n:ℤ):=by unfold a;exact_mod_cast hlt'
 obtain⟨b,c,hD,hcop,hb⟩:=split_aux h.2.1 (by omega:0< a)
  (odd_cop hp ho) (coprime_prime hp ht) hd
 have hh:¬a∣ b:=by
  intro h
  obtain⟨u,v,huv⟩:=hcop
  have:=dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_left a v)
  rw[huv]at this
  exact(not_le_of_gt ha) (Int.le_of_dvd (by decide) this)
 have hc:a< c:=by
  by_contra! h
  nlinarith only[hlt,hD,sq_nonneg b,mul_le_mul_of_nonneg_left h (show 0≤ a by omega)]
 have he:|b|≠ a:=by
  intro e
  apply hh
  rcases abs_choice b with h|h
  ·rw[← h,e]
  ·apply dvd_neg.mp
   rw[← h,e]
 have ham:=h.2.2 a b c (by omega) hD (by
  simpa[Int.gcd] using pr_gcd (pr_cop hcop c)) hb hc.le
  (fun e=> False.elim (he e)) (fun e=> False.elim (hc.ne e))
 rcases ham with e|e|e
 ·exact hh (by rw[e];exact dvd_zero _)
 ·exact hh (by rw[e])
 ·exact hc.ne e
private theorem interval_packing{ι:Type*} [Fintype ι] {B:ℝ}(f:ι → ℝ)
  (hn:∀i,0≤ f i) (hb:∀i,f i≤ B)
  (hgap:∀i j,i≠ j → 1≤ |f i-f j|):
  Fintype.card ι≤ ⌊B⌋₊+1:=by
 let index (i:ι):Fin (⌊B⌋₊+1):=
  ⟨⌊f i⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
 have hinj:Function.Injective index:=by
  intro i j hij
  by_contra hne
  have he:⌊f i⌋₊=⌊f j⌋₊:=congrArg Fin.val hij
  have hi:=Nat.floor_le (hn i)
  have hj:=Nat.floor_le (hn j)
  have hti:=Nat.lt_floor_add_one (f i)
  have htj:=Nat.lt_floor_add_one (f j)
  rw[he]at hi hti
  have hlt:|f i-f j|< 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  exact(not_lt_of_ge (hgap i j hne)) hlt
 simpa using Fintype.card_le_of_injective index hinj
private theorem polar{u v:ℝ}(hu:0< u) (hv:0< v):
  ∃r t:ℝ,0< r∧0< t∧t< Real.pi/2∧
   r^2=u^2+v^2∧r* Real.cos t= u∧r* Real.sin t= v:=by
 let w:=1+(v/u)^2
 have hw:0< w:=by unfold w;positivity
 have hs:0< Real.sqrt w:=by positivity
 refine⟨u*Real.sqrt w,Real.arctan (v/u),by positivity,
  Real.arctan_pos.mpr (by positivity),Real.arctan_lt_pi_div_two _,?_,?_,?_⟩
 ·rw[mul_pow,Real.sq_sqrt hw.le]
  dsimp only[w]
  field_simp
 ·rw[Real.cos_arctan]
  change u* Real.sqrt w* (1/ Real.sqrt w)= _
  field_simp
 ·rw[Real.sin_arctan]
  change u* Real.sqrt w* (v/ u/ Real.sqrt w)= _
  field_simp
private theorem angles(P:Finset ℕ) (u v:ℕ → ℝ) {A B:ℝ}(hA:0< A) (hB:0< B)
  (hn:∀i∈ P,0< u i∧0< v i∧u i^2+ v i^2≤ A*B∧A≤ 2*u i*v i)
  (hd:∀i∈ P,∀j∈ P,i≠ j → A≤ |u i*v j-v i*u j|):
  (P.card:ℝ)≤ Real.pi/2*B:=by
 classical
 rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
 ·rw[h,Finset.card_empty,Nat.cast_zero];positivity
 choose r t hr ht ht' he hcos hsin using
  fun i:P=> polar (hn i i.property).1 (hn i i.property).2.1
 have hr2 (i:P):(r i)^2≤ A*B:=(he i).trans_le (hn i i.property).2.2.1
 have ends (i:P):1≤ B*(2*t i)∧1≤ B*(Real.pi-2*t i):=by
  have hh:A≤ (r i)^2* Real.sin (2*t i):=by
   rw[Real.sin_two_mul,show r i^2*(2*Real.sin (t i)*Real.cos (t i))=
    2*(r i*Real.cos (t i))*(r i*Real.sin (t i)) by ring,hcos,hsin]
   exact(hn i i.property).2.2.2
  have aux (z:ℝ) (hz:0≤ z) (hs:Real.sin z= Real.sin (2*t i)):1≤ B*z:=by
   apply le_of_mul_le_mul_left _ hA
   rw[mul_one,← mul_assoc]
   rw[← hs]at hh
   exact hh.trans ((mul_le_mul_of_nonneg_left (Real.sin_le hz) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hr2 i) hz))
  exact⟨aux _ (by linarith[ht i]:0≤ 2*t i) rfl,
   aux _ (by linarith[ht' i]) (Real.sin_pi_sub _)⟩
 let f (i:P):=B*t i-1/2
 have h0 (i:P):0≤ f i:=by dsimp only[f];linarith[(ends i).1]
 have h1 (i:P):f i≤ Real.pi/2*B-1:=by dsimp only[f];linarith[(ends i).2]
 have h2 (i j:P) (hij:i≠ j):1≤ |f i-f j|:=by
  have hdet:=hd i i.property j j.property (fun e=> hij (Subtype.ext e))
  rw[← hcos i,← hsin j,← hsin i,← hcos j,
   show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j))=
    r i*r j*Real.sin (t j-t i) by rw[Real.sin_sub];ring,
   abs_mul,abs_of_pos (mul_pos (hr i) (hr j))]at hdet
  have hb:r i*r j≤ A*B:=by nlinarith only[hr2 i,hr2 j,sq_nonneg (r i-r j)]
  rw[abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only[f];ring,abs_mul,abs_of_pos hB]
  apply le_of_mul_le_mul_left _ hA
  rw[mul_one,← mul_assoc]
  exact hdet.trans (mul_le_mul hb Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
 have hs:=interval_packing f h0 h1 h2
 rw[Fintype.card_coe]at hs
 have hu:(P.card:ℝ)≤ (⌊Real.pi/2*B-1⌋₊:ℝ)+1:=by exact_mod_cast hs
 linarith only[hu,Nat.floor_le ((h0 ⟨k,hk⟩).trans (h1 ⟨k,hk⟩))]
private def Vector(a b k d p:ℕ):Prop:=
 ∃x y:ℤ,0< x∧0< y∧(d= 1∨x%2=y%2)∧
  (a:ℤ)*x^2+ (b:ℤ)*y^2= (k:ℤ)*p
private def Lattice(m k d p:ℕ):Prop:=
 ∃a b:ℕ,a*b=m∧a.Coprime b∧Vector a b k d p
private theorem det_gap{a b k d x y u v:ℤ} {p q:ℕ}
  (hp:p.Prime) (hq:q.Prime) (hne:p≠ q) (hk:¬(p:ℤ)∣ k)
  (hd:d=1∨d=2) (he:d=1∨x%2=y%2) (hf:d=1∨u%2=v%2)
  (h:a*x^2+b*y^2= k*p) (g:a*u^2+b*v^2= k*q):
  d≤ |x*v-y*u|:=by
 have hn:x*v-y*u≠ 0:=by
  intro hz
  let z:=a*x*u+b*y*v
  have hz2:z^2=k^2*(p:ℤ)*q:=by
   rw[show k^2*(p:ℤ)*q=k*p*(k*q) by ring,← h,← g]
   dsimp only[z]
   linear_combination-a*b*(x*v-y*u)*hz
  have hpr:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hq':¬(p:ℤ)∣ q:=by
   intro hd'
   exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast hd') |>.resolve_left hp.ne_one)
  have hh:¬(p:ℤ)∣ k^2*(q:ℤ):=hpr.not_dvd_mul (fun h=> hk (hpr.dvd_of_dvd_pow h)) hq'
  obtain⟨l,hl⟩:=hpr.dvd_of_dvd_pow (show(p:ℤ)∣ z^2 by
   rw[hz2];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply hh
  use l^2
  apply mul_left_cancel₀ hpr.ne_zero
  rw[hl]at hz2
  linear_combination-hz2
 have hh:=abs_pos.mpr hn
 rcases hd with hd|hd
 ·omega
 have he':=he.resolve_left (by omega)
 have hf':=hf.resolve_left (by omega)
 have hh':x*v%2=y*u%2:=by rw[Int.mul_emod x,Int.mul_emod y,he',hf']
 rcases abs_choice (x*v-y*u) with e|e<;> omega
private theorem prime_not_k{p k:ℕ}(hp:p.Prime) (ho:2< p) (hk:k∣ 4):
  ¬p∣ k:=by
 intro h
 have hd:p∣ 2^2:=h.trans hk
 exact(not_le_of_gt ho) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd))
private theorem vector_flip{a b k d p:ℕ}(h:Vector a b k d p):Vector b a k d p:=by
 obtain⟨x,y,hx,hy,hd,he⟩:=h
 exact⟨y,x,hy,hx,hd.imp_right Eq.symm,by rwa[add_comm]⟩
private theorem vector_count{n X a b k d:ℕ}(hn:0< n) (hX:0< X)
  (hk:k∣ 4) (hd:d=1∨d=2) (hm:4*d^2*(a*b)=k^2*n)
  (P:Finset ℕ) (hp:∀i∈ P,i.Prime∧2< i∧i≤ X)
  (hr:∀i∈ P,Vector a b k d i):
  (P.card:ℝ)≤ Real.pi* X/ Real.sqrt n:=by
 classical
 have hk0:=Nat.pos_of_dvd_of_pos hk (by decide)
 have hd0:0< d:=by omega
 have hab:0< 4*d^2*(a*b):=hm.symm▸ (by positivity:0< k^2*n)
 have hab':=Nat.pos_of_mul_pos_left hab
 have ha:=Nat.pos_of_mul_pos_right hab'
 have hb:=Nat.pos_of_mul_pos_left hab'
 let A:=Real.sqrt a
 let B:=Real.sqrt b
 let S:=Real.sqrt n
 have hA:0< A:=by unfold A;positivity
 have hB:0< B:=by unfold B;positivity
 have hS:0< S:=by unfold S;positivity
 have habS:2*d*A*B= (k:ℝ)*S:=by
  have hh:(2*d*A*B)^2= ((k:ℝ)*S)^2:=by
   unfold A B S
   simp only[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
   rw[show(2:ℝ)^2=4 by norm_num,mul_assoc (4*(d:ℝ)^2)]
   exact_mod_cast hm
  exact(sq_eq_sq₀ (by positivity) (by positivity)).mp hh
 have heX:d*A*B*(2*X/S)= (k:ℝ)*X:=by
  rw[← mul_div_assoc,div_eq_iff hS.ne']
  linear_combination (X:ℝ)*habS
 have hrr:∀i∈ P,∃x y:ℤ,0< x∧0< y∧(d=1∨x%2=y%2)∧
   (a:ℤ)*x^2+(b:ℤ)*y^2=(k:ℤ)*i:=hr
 choose! x y hx hy he hf using hrr
 rw[show Real.pi* X/ Real.sqrt n= Real.pi/2*(2*X/S) by dsimp only[S];ring]
 apply angles P (fun i=> A*x i) (fun i=> B*y i)
  (A:=(d:ℝ)*A*B) (by positivity) (by positivity)
 ·intro i hi
  have hx1:(1:ℝ)≤ x i:=by exact_mod_cast (show 1≤ x i from hx i hi)
  have hy1:(1:ℝ)≤ y i:=by exact_mod_cast (show 1≤ y i from hy i hi)
  have hx0:=hx i hi
  have hy0:=hy i hi
  refine⟨by positivity,by positivity,?_,?_⟩
  ·rw[heX,mul_pow,mul_pow,show A^2=(a:ℝ) from Real.sq_sqrt (by positivity),
    show B^2=(b:ℝ) from Real.sq_sqrt (by positivity)]
   have hh:(a:ℝ)*(x i:ℝ)^2+(b:ℝ)*(y i:ℝ)^2=(k:ℝ)*i:=by exact_mod_cast hf i hi
   rw[hh]
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hp i hi).2.2) (by positivity)
  ·calc(d:ℝ)*A*B≤ 2*A*B:=by gcongr;exact_mod_cast (show d≤ 2 by omega)
         _≤ 2*A*B*((x i:ℝ)*y i):=le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hx1 hy1)
         _= _:=by ring
 ·intro i hi j hj hij
  have hg:=det_gap (d:=(d:ℤ)) (hp i hi).1 (hp j hj).1 hij
   (by exact_mod_cast prime_not_k (hp i hi).1 (hp i hi).2.1 hk:¬(i:ℤ)∣ k)
   (by exact_mod_cast hd) (by exact_mod_cast he i hi) (by exact_mod_cast he j hj)
   (hf i hi) (hf j hj)
  have hg':(d:ℝ)≤ |(x i:ℝ)*y j-(y i:ℝ)*x j|:=by exact_mod_cast hg
  rw[show A*x i*(B*y j)-B*y i*(A*x j)=((x i:ℝ)*y j-(y i:ℝ)*x j)*A*B by ring,
   abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hB]
  gcongr
private theorem pair_inj{a b c d m:ℕ}(hm:1< m)
  (h:a*b=m) (hc:a.Coprime b) (g:c*d=m) (gc:c.Coprime d)
  (he:a.primeFactors=c.primeFactors):a=c∧b=d:=by
 have ha:a≠ 0:=by intro e;rw[e,zero_mul]at h;omega
 have hC:c≠ 0:=by intro e;rw[e,zero_mul]at g;omega
 have haD:a.Coprime d:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpd
  have hpc:=(Nat.mem_primeFactors.mp (he▸ Nat.mem_primeFactors.mpr ⟨hp,hpa,ha⟩:
   p∈ c.primeFactors)).2.1
  exact(Nat.dvd_gcd hpc hpd).trans (by rw[gc.gcd_eq_one])
 have hcB:c.Coprime b:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpc hpb
  have hpa:=(Nat.mem_primeFactors.mp (he.symm▸ Nat.mem_primeFactors.mpr ⟨hp,hpc,hC⟩:
   p∈ a.primeFactors)).2.1
  exact(Nat.dvd_gcd hpa hpb).trans (by rw[hc.gcd_eq_one])
 have eq:=Nat.dvd_antisymm (haD.dvd_of_dvd_mul_right (m:=c) (by rw[g,← h];exact dvd_mul_right _ _))
  (hcB.dvd_of_dvd_mul_right (by rw[h,← g];exact dvd_mul_right _ _))
 subst c
 exact⟨rfl,mul_left_cancel₀ ha (h.trans g.symm)⟩
private theorem factor_key{m a b:ℕ}(hm:1< m) (h:a*b=m):
  a.primeFactors∈ m.primeFactors.powerset:=by
 apply Finset.mem_powerset.mpr
 intro p hp
 obtain⟨hp,hpa,_⟩:=Nat.mem_primeFactors.mp hp
 exact Nat.mem_primeFactors.mpr ⟨hp,h▸ dvd_mul_of_dvd_left hpa b,by omega⟩
private theorem lattice_count{n X m k d:ℕ}(hn:0< n) (hX:0< X)
  (hk:k∣ 4) (hd:d=1∨d=2) (hm:1< m) (he:4*d^2*m=k^2*n)
  (P:Finset ℕ) (hp:∀i∈ P,i.Prime∧2< i∧i≤ X)
  (hr:∀i∈ P,Lattice m k d i):
  (P.card:ℝ)≤ 2^m.primeFactors.card/ 2* (Real.pi* X/ Real.sqrt n):=by
 classical
 unfold Lattice at hr
 choose! a b h hc hv using hr
 let f (i:ℕ):=(a i).primeFactors
 let g (i:ℕ):=(b i).primeFactors
 let S:=m.primeFactors.powerset
 have h' (i:ℕ) (hi:i∈ P):b i*a i=m:=by rw[mul_comm,h i hi]
 have hneq (i:ℕ) (hi:i∈ P):f i≠ g i:=by
  intro e
  have hh:=(pair_inj hm (h i hi) (hc i hi) (h' i hi) (hc i hi).symm e).1
  have hh':=hc i hi
  rw[hh,Nat.coprime_self]at hh'
  have hh'':=h i hi
  rw[hh,hh',one_mul]at hh''
  omega
 let F (t:Finset ℕ):=P.filter (fun i=> f i=t)
 let G (t:Finset ℕ):=P.filter (fun i=> g i=t)
 have bound (t:Finset ℕ):((F t).card:ℝ)+(G t).card≤ Real.pi*X/Real.sqrt n:=by
  have hdj:Disjoint (F t) (G t):=by
   apply Finset.disjoint_left.mpr
   intro i hi hj
   obtain⟨hi,e⟩:=Finset.mem_filter.mp hi
   exact hneq i hi (e.trans (Finset.mem_filter.mp hj).2.symm)
  rw[← Nat.cast_add,← Finset.card_union_of_disjoint hdj]
  have aux (i:ℕ) (hi:i∈ F t∪ G t):
    i∈ P∧∃u v:ℕ,u*v=m∧u.Coprime v∧u.primeFactors=t∧Vector u v k d i:=by
   rcases Finset.mem_union.mp hi with hi|hi
   ·obtain⟨hi,e⟩:=Finset.mem_filter.mp hi
    exact⟨hi,a i,b i,h i hi,hc i hi,e,hv i hi⟩
   ·obtain⟨hi,e⟩:=Finset.mem_filter.mp hi
    exact⟨hi,b i,a i,h' i hi,(hc i hi).symm,e,vector_flip (hv i hi)⟩
  rcases (F t∪ G t).eq_empty_or_nonempty with e|⟨j,hj⟩
  ·rw[e,Finset.card_empty,Nat.cast_zero];positivity
  obtain⟨_,u,v,huv,huv',hu,hv'⟩:=aux j hj
  apply vector_count (a:=u) (b:=v) hn hX hk hd (by rw[huv,he]) _
   (fun i hi=> hp i (aux i hi).1)
  intro i hi
  obtain⟨_,U,V,hUV,hUV',hU,hV⟩:=aux i hi
  obtain⟨rfl,rfl⟩:=pair_inj hm huv huv' hUV hUV' (hu.trans hU.symm)
  exact hV
 have hs:=Finset.sum_le_sum (s:=S) (fun t _=> bound t)
 have hf:P.card=∑t∈ S,(F t).card:=
  Finset.card_eq_sum_card_fiberwise (f:=f) (fun i hi=> factor_key hm (h i hi))
 have hg:P.card=∑t∈ S,(G t).card:=
  Finset.card_eq_sum_card_fiberwise (f:=g) (fun i hi=> factor_key hm (h' i hi))
 rw[Finset.sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,← hf,← hg,
  Finset.sum_const,nsmul_eq_mul,show S.card=2^m.primeFactors.card from Finset.card_powerset _,
  Nat.cast_pow,Nat.cast_ofNat]at hs
 linarith only[hs]
private theorem nonzero_coord{a b k n p:ℕ}(hp:p.Prime) (ho:2< p)
  (hpn:¬p∣ n) (hk:k∣ 4) (hm:a*b∣ n)
  (y:ℤ) (he:(b:ℤ)*y^2= (k:ℤ)*p):False:=by
 have hb:¬(p:ℤ)∣ b:=by
  intro hd
  exact hpn ((dvd_mul_of_dvd_right (by exact_mod_cast hd) a).trans hm)
 have hpr:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
 have hy:(p:ℤ)∣ y^2:=(hpr.dvd_or_dvd (show(p:ℤ)∣ b*y^2 by
  rw[he];exact dvd_mul_left _ _)).resolve_left hb
 obtain⟨z,hz⟩:=hpr.dvd_of_dvd_pow hy
 rw[hz]at he
 apply prime_not_k hp ho hk
 suffices hh:(p:ℤ)∣ k by exact_mod_cast hh
 use (b:ℤ)*z^2
 apply mul_left_cancel₀ hpr.ne_zero
 linear_combination-he
private theorem to_lattice{a b k d n p:ℕ}(hp:p.Prime) (ho:2< p)
  (hpn:¬p∣ n) (hk:k∣ 4) (hm:a*b∣ n)
  (he:k= 1∨a%2=1)
  {x y:ℤ}(hpar:d=1∨x%2=y%2)
  (hv:(a:ℤ)*x^2+ (b:ℤ)*y^2= (k:ℤ)*p):
  Lattice (a*b) k d p:=by
 have hx:x≠ 0:=by
  intro e
  apply nonzero_coord hp ho hpn hk hm y
  simpa[e] using hv
 have hy:y≠ 0:=by
  intro e
  apply nonzero_coord hp ho hpn hk (show b*a∣ n by rwa[mul_comm]) x
  simpa[e] using hv
 have hc:a.Coprime b:=by
  apply Nat.coprime_of_dvd'
  intro q hq hqa hqb
  have hd:(q:ℤ)∣ (a:ℤ)*x^2+(b:ℤ)*y^2:=
   dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hqa) _) (dvd_mul_of_dvd_left (by exact_mod_cast hqb) _)
  rw[hv]at hd
  have hkp:q∣ k*p:=by exact_mod_cast hd
  rcases hq.dvd_mul.mp hkp with hqk|hqp
  ·rcases he with e|e
   ·rwa[e]at hqk
   have hh:=hq.dvd_of_dvd_pow (show q∣ 2^2 from hqk.trans hk)
   have e2:=((Nat.dvd_prime Nat.prime_two).mp hh).resolve_left hq.ne_one
   rw[e2]at hqa
   omega
  ·have hqp':=((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
   subst q
   exact False.elim (hpn ((dvd_mul_of_dvd_left hqa b).trans hm))
 refine⟨a,b,rfl,hc,|x|,|y|,abs_pos.mpr hx,abs_pos.mpr hy,?_,by rwa[sq_abs,sq_abs]⟩
 rcases abs_choice x with e|e<;> rcases abs_choice y with f|f<;> omega
private def Choices(n p:ℕ):Prop:=
 (¬4∣ n∧Lattice n 4 2 p)∨
 (4∣ n∧Lattice (n/4) 1 1 p)∨
 (4∣ n∧¬8∣ n∧Lattice (n/4) 2 2 p)∨
 (32∣ n∧Lattice (n/16) 1 2 p)
private theorem div_four{n p a b:ℕ}(hp:p.Prime) (ho:2< p)
  (hpn:¬p∣ n) (hm:16*(a*b)=n)
  {x y:ℤ}(hpar:x%2=y%2)
  (hv:(a:ℤ)*x^2+(b:ℤ)*y^2=(p:ℤ)):Choices n p:=by
 have hp2:=hp.eq_two_or_odd
 have hpodd:(p:ℤ)%2=1:=by
  have hmod:=hp2.resolve_left (by omega)
  omega
 have heven:2∣ a*b:=by
  by_contra he
  have ha:(a:ℤ)%2= 1:=by
   have hh:¬2∣ a:=fun e=> he (dvd_mul_of_dvd_left e b)
   omega
  have hb:(b:ℤ)%2= 1:=by
   have hh:¬2∣ b:=fun e=> he (dvd_mul_of_dvd_right e a)
   omega
  have heq:x^2%2=y^2%2:=by rw[sq,sq,Int.mul_emod,Int.mul_emod y,hpar]
  have eq:=congrArg (fun z:ℤ=> z%2) hv
  change((a:ℤ)*x^2+(b:ℤ)*y^2)%2=(p:ℤ)%2 at eq
  rw[Int.add_emod,Int.mul_emod,Int.mul_emod (b:ℤ),ha,hb,one_mul,one_mul,heq]at eq
  omega
 have hdiv:a*b∣ n:=hm▸ dvd_mul_left _ _
 refine Or.inr (Or.inr (Or.inr ⟨by omega,?_⟩))
 rw[show n/16=a*b by omega]
 exact to_lattice hp ho hpn (by decide:1∣ 4) hdiv (Or.inl rfl)
  (Or.inr hpar) (by simpa using hv)
private theorem div_two{n p a b:ℕ}(hp:p.Prime) (ho:2< p)
  (hpn:¬p∣ n) (hm:4*(a*b)=n) (hab:2∣ a+b)
  {x y:ℤ}(hpar:x%2=y%2)
  (hv:(a:ℤ)*x^2+(b:ℤ)*y^2=2*(p:ℤ)):Choices n p:=by
 by_cases ha:2∣ a
 ·have hb:2∣ b:=by omega
  obtain⟨u,rfl⟩:=ha
  obtain⟨v,rfl⟩:=hb
  apply div_four (a:=u) (b:=v) hp ho hpn (by linarith only[hm]) hpar
  push_cast at hv
  linarith only[hv]
 have hodd:(a*b)%2=1:=by rw[Nat.mul_mod,show a%2=1 by omega,show b%2=1 by omega]
 refine Or.inr (Or.inr (Or.inl ⟨by omega,by omega,?_⟩))
 rw[show n/4=a*b by omega]
 exact to_lattice hp ho hpn (by decide:2∣ 4) (hm▸ dvd_mul_left _ _:a*b∣ n)
  (Or.inr (by omega)) (Or.inr hpar) (by simpa using hv)
private theorem diagonal{n p:ℕ}(hp:p.Prime) (ho:2< p)
  (hpn:¬p∣ n) {A B x y:ℤ}(hA:0< A) (hB:0< B) (hm:A*B=n)
  (hab:4∣ A+B) (hpar:x%2=y%2)
  (hv:A*x^2+B*y^2=4*(p:ℤ)):Choices n p:=by
 let a:=A.toNat
 let b:=B.toNat
 have ea:(a:ℤ)=A:=Int.toNat_of_nonneg hA.le
 have eb:(b:ℤ)=B:=Int.toNat_of_nonneg hB.le
 rw[← ea,← eb]at hm hab hv
 have he:a*b=n:=by exact_mod_cast hm
 by_cases ha:2∣ a
 ·have hb:2∣ b:=by omega
  obtain⟨u,hu⟩:=ha
  obtain⟨v,hv'⟩:=hb
  rw[hu,hv']at he hab hv
  push_cast at hv hab
  apply div_two (a:=u) (b:=v) hp ho hpn (by linarith only[he]) (by omega) hpar
  linarith only[hv]
 have hodd:(a*b)%2=1:=by rw[Nat.mul_mod,show a%2=1 by omega,show b%2=1 by omega]
 refine Or.inl ⟨by omega,?_⟩
 rw[← he]
 exact to_lattice hp ho hpn (dvd_refl 4) (dvd_of_eq he) (Or.inr (by omega)) (Or.inr hpar)
  (by simpa using hv)
private theorem choices{n p:ℕ}(h:hasOneClassPerGenus n)
  (hp:p.Prime) (ho:2< p)
  (hs:∃t:ZMod p,t≠ 0∧t ^ 2+ (n:ZMod p)= 0):Choices n p:=by
 obtain⟨t,ht,he⟩:=hs
 let:Fact p.Prime:=⟨hp⟩
 have hpn:¬p∣ n:=by
  intro hd
  rw[(ZMod.natCast_eq_zero_iff n p).mpr hd,add_zero]at he
  exact ht (eq_zero_of_pow_eq_zero he)
 have hnd:¬(p:ℤ)∣ (t.val:ℤ):=by
  rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using ht
 have hd:(p:ℤ)∣ (t.val:ℤ)^2+n:=by
  rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using he
 obtain⟨e,f,hD,hcop,_⟩:=split_aux h.2.1 (by exact_mod_cast hp.pos:0< (p:ℤ))
  (odd_cop hp (by omega)) (coprime_prime hp hnd) hd
 obtain⟨a,b,c,x,y,ha,hdisc,hab,hac,hb,hpr,hv⟩:=
  reduce (p:=p) h.1 ⟨p,by exact_mod_cast hp.pos,e,f,1,0,hD,pr_cop hcop f,by ring⟩
 have ham:=h.2.2 a b c ha hdisc (by simpa[Int.gcd] using pr_gcd hpr)
  hab hac (fun _=> hb) (fun _=> hb)
 rw[abs_of_nonneg hb]at hab
 rcases ham with e|e|e
 ·subst b
  have hc:=ha.trans_le hac
  let A:=a.toNat
  let C:=c.toNat
  have ea:(A:ℤ)=a:=Int.toNat_of_nonneg ha.le
  have ec:(C:ℤ)=c:=Int.toNat_of_nonneg hc.le
  have heq:4*(A*C)=n:=by
   have hh:4*((A:ℤ)*C)=(n:ℤ):=by rw[ea,ec];linarith only[hdisc]
   exact_mod_cast hh
  refine Or.inr (Or.inl ⟨by omega,?_⟩)
  rw[show n/4=A*C by omega]
  apply to_lattice hp ho hpn (by decide:1∣ 4) (heq▸ dvd_mul_left _ _:A*C∣ n)
   (Or.inl rfl) (x:=x) (y:=y) (Or.inl rfl)
  rw[ea,ec]
  simpa using hv
 ·subst b
  apply diagonal hp ho hpn ha (by omega:0< 4*c-a) (by linarith only[hdisc])
   (by omega) (by omega:(2*x+y)%2=y%2)
  linear_combination 4*hv
 ·subst c
  apply diagonal hp ho hpn (by omega:0< 2*a+b) (by omega:0< 2*a-b)
   (by linarith only[hdisc]) (by omega) (by omega:(x+y)%2=(x-y)%2)
  linear_combination 4*hv
private theorem factor_bound{n m:ℕ}(hn:0< n) (hm:m∣ n):
  (2:ℝ)^m.primeFactors.card/ 2≤ 2^(n.primeFactors.erase 2).card:=by
 have hsub:m.primeFactors⊆ insert 2 (n.primeFactors.erase 2):=by
  intro p hp
  obtain⟨hp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h=>
   Finset.mem_erase.mpr ⟨h,Nat.mem_primeFactors.mpr ⟨hp,hd.trans hm,hn.ne'⟩⟩)
 have hc:=Finset.card_le_card hsub
 rw[Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]at hc
 rw[div_le_iff₀ (by norm_num:(0:ℝ)<2),← pow_succ]
 exact pow_le_pow_right₀ (by norm_num) hc
private theorem factor_bound_odd{n m:ℕ}(hn:0< n) (hm:m∣ n) (ho:¬2∣ m):
  (2:ℝ)^m.primeFactors.card/ 2≤ 2^(n.primeFactors.erase 2).card/ 2:=by
 have hsub:m.primeFactors⊆ n.primeFactors.erase 2:=by
  intro p hp
  obtain⟨hp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact Finset.mem_erase.mpr ⟨fun e=> ho (e▸ hd),Nat.mem_primeFactors.mpr ⟨hp,hd.trans hm,hn.ne'⟩⟩
 exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
  (Finset.card_le_card hsub)) (by norm_num)
theorem count_split{n X:ℕ}(hn:7392< n) (hX:0< X) (h:hasOneClassPerGenus n)
  (P:Finset ℕ) (hp:∀p∈ P,p.Prime∧2< p∧p≤ X∧∃t:ZMod p,t≠ 0∧t ^ 2+ (n:ZMod p)= 0):
  (P.card:ℝ)≤ (Real.pi* ((if 32∣ n then (2:ℝ) else if 4∣ n then 1 else 1/2)* 2 ^ (n.primeFactors.erase 2).card)/ Real.sqrt (n:ℝ))* (X:ℝ):=by
 classical
 have hp' (i:ℕ) (hi:i∈ P):i.Prime∧2< i∧i≤ X:=
  ⟨(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2.1⟩
 have hc (i:ℕ) (hi:i∈ P):=choices h (hp i hi).1 (hp i hi).2.1 (hp i hi).2.2.2
 have hn0:=h.1
 let L:ℝ:=Real.pi* X/ Real.sqrt n
 let T:ℝ:=2 ^ (n.primeFactors.erase 2).card
 have hL:0≤ L:=by unfold L;positivity
 have bound {m k d:ℕ} {C:ℝ}(hk:k∣ 4) (hd:d=1∨d=2) (hm:1< m)
   (he:4*d^2*m=k^2*n) (hf:(2:ℝ)^m.primeFactors.card/2≤ C)
   (Q:Finset ℕ) (hs:Q⊆ P) (hr:∀i∈ Q,Lattice m k d i):
   (Q.card:ℝ)≤ C*L:=
  (lattice_count hn0 hX hk hd hm he Q (fun i hi=> hp' i (hs hi)) hr).trans
   (mul_le_mul_of_nonneg_right hf hL)
 rw[show(Real.pi* ((if 32∣ n then (2:ℝ) else if 4∣ n then 1 else 1/2)* T)
   / Real.sqrt n)* X= (if 32∣ n then (2:ℝ) else if 4∣ n then 1 else 1/2)*T*L by
   unfold L;ring]
 by_cases h4:4∣ n
 ·have hm4:n/4∣ n:=⟨4,by omega⟩
  let f:=Lattice (n/4) 1 1
  let Q:=P.filter f
  let R:=P.filter (fun i=>¬f i)
  have hQ:Q⊆ P:=Finset.filter_subset _ _
  have hR:R⊆ P:=Finset.filter_subset _ _
  have hx (i:ℕ) (hi:i∈ R):
    (¬8∣ n∧Lattice (n/4) 2 2 i)∨(32∣ n∧Lattice (n/16) 1 2 i):=by
   rcases hc i (hR hi) with H|H|H|H
   ·exact False.elim (H.1 h4)
   ·exact False.elim ((Finset.mem_filter.mp hi).2 H.2)
   ·exact Or.inl H.2
   ·exact Or.inr H
  have qa:=bound (m:=n/4) (k:=1) (d:=1) (by decide) (by decide) (by omega)
   (by norm_num;omega) (factor_bound hn0 hm4) Q hQ (fun i hi=> (Finset.mem_filter.mp hi).2)
  have hsum:(P.card:ℝ)= Q.card+ (R.card:ℝ):=by
   exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=P) f).symm
  rw[hsum]
  by_cases h32:32∣ n
  ·rw[if_pos h32]
   have hm16:n/16∣ n:=⟨16,by omega⟩
   have ra:=bound (m:=n/16) (k:=1) (d:=2) (by decide) (by decide) (by omega)
    (by norm_num;omega) (factor_bound hn0 hm16) R hR (fun i hi=>
     ((hx i hi).resolve_left (by rintro⟨hh,_⟩;omega)).2)
   unfold T
   linarith only[qa,ra]
  rw[if_neg h32,if_pos h4,one_mul]
  by_cases h8:8∣ n
  ·have hR0:R= ∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact(hx i hi).elim (fun hh=> hh.1 h8) (fun hh=> h32 hh.1)
   rw[hR0,Finset.card_empty,Nat.cast_zero,add_zero]
   exact qa
  have hf:=factor_bound_odd hn0 hm4 (by omega)
  have qb:=bound (m:=n/4) (k:=1) (d:=1) (by decide) (by decide) (by omega)
   (by norm_num;omega) hf Q hQ (fun i hi=> (Finset.mem_filter.mp hi).2)
  have rb:=bound (m:=n/4) (k:=2) (d:=2) (by decide) (by decide) (by omega)
   (by norm_num;omega) hf R hR (fun i hi=> ((hx i hi).resolve_right (fun hh=> h32 hh.1)).2)
  unfold T
  linarith only[qb,rb]
 ·have hodd:¬2∣ n:=by have:=h.2.1;omega
  rw[if_neg (by omega:¬32∣ n),if_neg h4,one_div,inv_mul_eq_div]
  apply bound (m:=n) (k:=4) (d:=2) (by decide) (by decide) (by omega)
   (by norm_num) (factor_bound_odd hn0 (dvd_refl n) hodd) P (Finset.Subset.refl _)
  intro i hi
  rcases hc i hi with H|H|H|H
  ·exact H.2
  ·exact False.elim (h4 H.1)
  ·exact False.elim (h4 H.1)
  ·have:=H.1
   omega
end OneClassTheory
namespace A309129Not7
open OMA.S_oeis_a309129 A309129Order
private theorem ramified{m x u y:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hu:u∣ m+x^2) (h4:¬4∣ u) (h2:2∣ u → 2∣ y) (hxy:x∣ y)
  (hpr:∀p:ℕ,p.Prime → p≠ 2 → p∣ u → p*p≤ m):u∣ y:=by
 have aux (p:ℕ) (hp:p.Prime) (hne:p≠ 2) (hd:p∣ u):p∣ x:=by
  have hh:=hd.trans hu
  have hpm:p∣ m:=by
   by_contra hn
   apply ht.2 p hp hne (hpr p hp hne hd) hn
   have h:=(ZMod.natCast_eq_zero_iff _ p).mpr hh
   push_cast at h ⊢
   exact⟨(x:ZMod p),by rw[← sq];linear_combination-h⟩
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
 have su:Squarefree u:=by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases h:p= 2
  ·subst p
   exact h4 hd
  have hpx:=aux p hp h ((dvd_mul_right p p).trans hd)
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  have hh:p*p∣ x^2:=by rw[sq];exact mul_dvd_mul hpx hpx
  exact(Nat.dvd_add_left hh).mp (hd.trans hu)
 have he:u= Nat.gcd u y:=by
  apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
  intro p hp
  refine⟨fun h=> Nat.dvd_gcd h ?_,fun h=> h.trans (Nat.gcd_dvd_left _ _)⟩
  by_cases hne:p= 2
  ·subst p
   exact h2 h
  exact(aux p hp hne h).trans hxy
 exact he▸ Nat.gcd_dvd_right u y
private theorem large{m x u:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hm:m%4= 1∨m%4= 2) (hu:u∣ m+x^2) (hx:0< x)
  (hl:2*x< u) (hb:u^2< 4*m):m< u^2∧u%2=1:=by
 have h4:¬4∣ u:=by
  intro h
  have hc:=Nat.dvd_iff_mod_eq_zero.mp (h.trans hu)
  have hxx:x^2%4=0∨x^2%4=1:=by
   rw[Nat.pow_mod]
   have hx4:=Nat.mod_lt x (by decide:0< 4)
   interval_cases x%4<;> decide
  omega
 by_contra hh
 have hd:u∣ 2*x:=by
  refine ramified ht hs hu h4 (fun _=> dvd_mul_right _ _) (dvd_mul_left _ _) ?_
  intro p hp hne hpu
  by_contra! h
  obtain⟨k,hk⟩:=hpu
  have h1:k= 1:=by
   by_contra hk'
   have h2:2*p≤ u:=by
    have h0:0< k:=Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    rw[hk,mul_comm 2]
    exact Nat.mul_le_mul_left p (by omega)
   nlinarith
  rw[h1,mul_one]at hk
  subst u
  exact hh ⟨by nlinarith,hp.eq_two_or_odd.resolve_left hne⟩
 exact(not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)
private theorem strict_four{m a x c:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hm:m%4= 1∨m%4= 2) (hx:0< x) (hxa:2*x< a) (hac:a< c)
  (he:a*c=m+x^2):False:=by
 have ha:3*a^2< 4*m:=by nlinarith
 obtain⟨hl,ho⟩:=large ht hs hm (show a∣ m+x^2 by rw[← he];exact dvd_mul_right _ _)
  hx hxa (by omega)
 have hc:4*c< 5*a:=by
  by_contra! h
  nlinarith
 have hc':c^2< 4*m:=by nlinarith
 have hco:=(large ht hs hm (show c∣ m+x^2 by rw[← he];exact dvd_mul_left _ _)
  hx (by omega) hc').2
 let u:=a+c-2*x
 have hu:u+2*x=a+c:=by dsimp[u];omega
 have h1:a-x+x=a:=by omega
 have heq:u*a=m+(a-x)^2:=by
  nlinarith[congrArg (fun z=> z*a) hu,congrArg (fun z=> z^2) h1,congrArg (fun z=> z*x) h1]
 have h2:u*a< 2*m:=by nlinarith
 have hb:u^2< 4*m:=by
  have hu':u< 2*a:=by
   by_contra! h
   nlinarith
  nlinarith
 have hodd:=(large ht hs hm (show u∣ m+(a-x)^2 by rw[← heq];exact dvd_mul_right _ _)
   (by omega) (by omega) hb).2
 omega
private theorem strict_three{m a b c:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hm:m%8=3) (hb:0< b) (hba:b< a) (hac:a< c)
  (he:4*a*c=m+b^2):False:=by
 have ha:¬2∣ a:=by
  rintro⟨d,rfl⟩
  have hd:8∣ m+b^2:=⟨d*c,by linarith⟩
  have h:=Nat.dvd_iff_mod_eq_zero.mp hd
  have hh:b^2%8=0∨b^2%8=1∨b^2%8=4:=by
   rw[Nat.pow_mod]
   have hb8:=Nat.mod_lt b (by decide:0< 8)
   interval_cases b%8<;> decide
  omega
 have hdiv:a∣ m+b^2:=⟨4*c,by linarith⟩
 have hd:a∣ b:=by
  refine ramified ht hs hdiv (fun h=> ha (dvd_trans (by decide:2∣ 4) h))
   (fun h=> (ha h).elim) (dvd_refl _) ?_
  intro p hp _ hpa
  have h:=Nat.le_of_dvd (show 0<a by omega) hpa
  nlinarith
 exact hba.not_ge (Nat.le_of_dvd hb hd)
theorem mod8_3_one_class{m:ℕ}(hm:0< m) (hs:Squarefree m)
  (h3:m % 8= 3) (ht:IsTerm m):hasOneClassPerGenus m:=by
 refine⟨hm,Or.inr (by omega),?_⟩
 intro a b c _ hD _ hb hac hb' _
 by_contra! h
 have he:|b|< a:=lt_of_le_of_ne hb (by
  intro e
  have hh:=hb' e
  rw[abs_of_nonneg hh]at e
  exact h.2.1 e)
 have hc:a< c:=lt_of_le_of_ne hac h.2.2
 have hb0:=abs_pos.mpr h.1
 apply strict_three (a:=a.toNat) (b:=|b|.toNat) (c:=c.toNat) ht hs h3
  (by omega) (by omega) (by omega)
 apply Int.ofNat_inj.mp
 push_cast
 rw[Int.toNat_of_nonneg (show 0≤a by omega),Int.toNat_of_nonneg (show 0≤c by omega),
  Int.toNat_of_nonneg hb0.le,sq_abs]
 linarith
theorem mod4_12_one_class{m:ℕ}(hm:0< m) (hs:Squarefree m)
  (h4:m % 4= 1∨m % 4= 2) (ht:IsTerm m):hasOneClassPerGenus (4* m):=by
 refine⟨by omega,Or.inl (by omega),?_⟩
 intro a b c _ hD _ hb hac hb' _
 by_contra! h
 have he:|b|< a:=lt_of_le_of_ne hb (by
  intro e
  have hh:=hb' e
  rw[abs_of_nonneg hh]at e
  exact h.2.1 e)
 have hc:a< c:=lt_of_le_of_ne hac h.2.2
 push_cast at hD
 have h2:(2:ℤ)∣ |b|:=by
  have hp:Prime (2:ℤ):=Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  apply hp.dvd_of_dvd_pow (n:=2)
  rw[sq_abs]
  exact⟨2*(a*c-m),by linarith only[hD]⟩
 obtain⟨x,hx⟩:=h2
 have hx0:=abs_pos.mpr h.1
 apply strict_four (a:=a.toNat) (x:=x.toNat) (c:=c.toNat) ht hs
  (by omega) (by omega) (by omega) (by omega)
 apply Int.ofNat_inj.mp
 push_cast
 rw[Int.toNat_of_nonneg (show 0≤a by omega),Int.toNat_of_nonneg (show 0≤c by omega),
  Int.toNat_of_nonneg (show 0≤x by omega)]
 have heq:b^2=(2*x)^2:=by rw[← hx,sq_abs]
 linarith only[hD,heq]
end A309129Not7
namespace A004432Spacing
open Real Finset MeasureTheory
private abbrev deriv_weight{x:ℝ}(hx:0< x):
  HasDerivAt (fun t:ℝ=> log t/t) ((1-log x)/x^2) x:=by
 simpa only[inv_mul_cancel₀ hx.ne',mul_one] using
  (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'
abbrev affine_weight_bound(v:ℕ → ℝ) (hv:∀p,0≤ v p) {a b A B:ℝ}
  (ha:exp 1≤ a) (hab:a≤ b)
  (hN:∀t∈ Set.Icc a b,∑k∈ Icc 0 ⌊t⌋₊,v k≤ A+B*t):
  ∑k∈ Ioc ⌊a⌋₊ ⌊b⌋₊,(log (k:ℝ)/k)*v k≤
   A*(log a/a)+B*(log a+(log b^2-log a^2)/2):=by
 let f (t:ℝ):=log t/t
 let N (t:ℝ):=∑k∈ Icc 0 ⌊t⌋₊,v k
 let G (t:ℝ):=A+B*t
 let H (t:ℝ):=A*(log t/t)+B*(log t-log t^2/2)
 have ha0:=(exp_pos 1).trans_le ha
 have hloga:1≤ log a:=by
  simpa only[log_exp] using log_le_log (exp_pos 1) ha
 have hpos (t:ℝ) (ht:t∈ Set.Icc a b):0< t:=ha0.trans_le ht.1
 have hdiff (t:ℝ) (ht:t∈ Set.Icc a b):DifferentiableAt ℝ f t:=
  (deriv_weight (hpos t ht)).differentiableAt
 have hdf (t:ℝ) (ht:t∈ Set.Icc a b):deriv f t=(1-log t)/t^2:=
  (deriv_weight (hpos t ht)).deriv
 have hcont:ContinuousOn (fun t:ℝ=> (1-log t)/t^2) (Set.Icc a b):=by
  refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht=> ?_))
   (continuousOn_pow 2) fun t ht=> (pow_pos (hpos t ht) 2).ne'
  exact(hpos t ht).ne'
 have hfint:IntegrableOn (deriv f) (Set.Icc a b):=
  hcont.integrableOn_Icc.congr_fun (fun t ht=> (hdf t ht).symm) measurableSet_Icc
 have hGcont:ContinuousOn G (Set.Icc a b):=by dsimp[G];fun_prop
 have hGint:IntegrableOn (fun t=> deriv f t*G t) (Set.Icc a b):=
  (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht=> by rw[hdf t ht];rfl) measurableSet_Icc
 have hNint:IntegrableOn (fun t=> deriv f t*N t) (Set.Icc a b):=
  integrableOn_mul_sum_Icc v ha0.le hfint
 have hmono:∫ t in Set.Ioc a b,deriv f t*G t≤ ∫ t in Set.Ioc a b,deriv f t*N t:=by
  refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
   (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht=> ?_
  have hmem:t∈ Set.Icc a b:=⟨ht.1.le,ht.2⟩
  have hneg:deriv f t≤ 0:=by
   rw[hdf t hmem]
   exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
  exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
 have hintegral:∫ t in Set.Ioc a b,deriv f t*G t= H b-H a:=by
  rw[←intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  ·intro t ht
   rw[Set.uIcc_of_le hab]at ht
   have h:=Real.hasDerivAt_log (hpos t ht).ne'
   have hd:=((deriv_weight (hpos t ht)).const_mul A).add
    ((h.sub ((h.pow 2).div_const 2)).const_mul B)
   rw[hdf t ht]
   apply hd.congr_deriv
   dsimp[G]
   field_simp[(hpos t ht).ne']<;> ring
  ·exact(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
 have hb0:=ha0.trans_le hab
 have hfb:0≤ f b:=div_nonneg (by linarith[log_le_log ha0 hab]) hb0.le
 have hfN:=mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
 have hdrop:0≤ f a*N a:=mul_nonneg (div_nonneg (by linarith) ha0.le)
  (sum_nonneg fun k _=> hv k)
 have he:=sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
 change(∑k∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k)=
  f b*N b-f a*N a-∫ t in Set.Ioc a b,deriv f t*N t at he
 have he':f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2):=by
  dsimp[f,G,H]
  field_simp[ha0.ne',hb0.ne']<;> ring
 rw[←he']
 change(∑k∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k)≤ _
 rw[he]
 rw[hintegral]at hmono
 linarith
def OddSplit(n p:ℕ):Prop:=
 p.Prime∧2< p∧∃t:ZMod p,t≠ 0∧t^2+(n:ZMod p)=0
open Classical in
noncomputable def splitInd(n p:ℕ):ℝ:=if OddSplit n p then 1 else 0
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
def cq(q:ℕ):ℕ:=q/ 4
abbrev OK(c:ℕ):Type:=QuadraticAlgebra ℤ (-(c:ℤ)) 0
abbrev Fp2(c p:ℕ):Type:=QuadraticAlgebra (ZMod p) (-(c:ZMod p)) 0
def IsInert(c p:ℕ):Prop:=∀r:ZMod p,r ^ 2≠-(c:ZMod p)+ 0* r
instance instFactField{c p:ℕ} [h:Fact (IsInert c p)]:
  Fact (∀r:ZMod p,r ^ 2≠-(c:ZMod p)+ 0* r):=h
noncomputable def A(x:ℕ):ℝ:=∑p∈ Nat.primesLE x,Real.log p/ p
open Classical in
noncomputable def Iinert(q x:ℕ):ℝ:=
 ∑p∈ (Nat.primesLE x).filter (fun p=> IsInert (cq q) p),Real.log p/ p
noncomputable def B:ℝ:=∑' p:Nat.Primes,Real.log (p:ℕ)/ ((p:ℕ):ℝ) ^ 2
def Sof(R:ℕ):ℕ:=R/ 12
def Jof(R:ℕ):ℕ:=(R+ 47)/ 48
noncomputable def A0(q R:ℕ):ℕ:=⌈Real.sqrt (R* Real.sqrt q)⌉₊
noncomputable def B0(q R:ℕ):ℕ:=⌈Real.sqrt (R/ Real.sqrt q)⌉₊
abbrev Row(R:ℕ):Type:=Fin R×Fin (Sof R)
abbrev Node(q R:ℕ):Type:=Fin (2* A0 q R+ 1)×Fin (2* B0 q R+ 1)
abbrev Col(q R:ℕ):Type:=Node q R×Fin (Jof R)
noncomputable def node(q R:ℕ) (n:Node q R):OK (cq q):=
 ⟨(n.1:ℤ) - A0 q R,(n.2:ℤ) - B0 q R⟩
noncomputable def M(q R:ℕ):Matrix (Row R) (Col q R) (OK (cq q)):=
 fun rs zk=>
  ((rs.1:ℕ).descFactorial (zk.2:ℕ):OK (cq q))* node q R zk.1 ^ ((rs.1:ℕ) - zk.2)*
   star (node q R zk.1) ^ (rs.2:ℕ)
noncomputable def minor(q R:ℕ) (f:Row R → Col q R):OK (cq q):=
 ((M q R).submatrix id f).det
noncomputable def Delta(q R:ℕ) (f:Row R → Col q R):ℝ:=
 ((QuadraticAlgebra.norm (minor q R f):ℤ):ℝ)
end A004432Det
end
section
open Real
namespace A004432Det
structure AnalyticSetting(q:ℕ):Prop where
 large:32768≤ q
 four:4∣ q
def LemmaTwoA:Prop:=
 ∀m:ℕ,2≤ m → Real.log m - 7/ 3< A m∧A m< Real.log m+ 3/ 2
def LemmaTwoTheta:Prop:=
 ∀x:ℝ,1≤ x → Chebyshev.theta x< 3/ 2* x
def LemmaTwoB:Prop:=
 Summable (fun p:Nat.Primes=> Real.log (p:ℕ)/ ((p:ℕ):ℝ) ^ 2)∧B< 2/ 3
def Nonvanishing:Prop:=
 ∀q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4< R → R≤ q ^ 5 →
  ∃f:Row R → Col q R,minor q R f≠ 0
def SizeBound:Prop:=
 ∀q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4< R → R≤ q ^ 5 →
  ∀f:Row R → Col q R,minor q R f≠ 0 →
   Real.log (Delta q R f)/ ((R:ℝ) ^ 2* Sof R)≤
    9/ 16* Real.log R+ 25/ 96* Real.log q+ 25/ 24* Real.log 2+ 6* Real.log R/ R
def DivisibilityBound:Prop:=
 ∀q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4< R → R≤ q ^ 5 →
  ∀f:Row R → Col q R,minor q R f≠ 0 →
   Iinert q R - Iinert q R/ (2* Sof R) - 79/ 18≤
    Real.log (Delta q R f)/ ((R:ℝ) ^ 2* Sof R)
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable{c p:ℕ}
def redHom(c p:ℕ):OK c →+* Fp2 c p where
 toFun z:=⟨(z.re:ZMod p),(z.im:ZMod p)⟩
 map_one':=by ext<;> simp
 map_mul' z w:=by ext<;> simp
 map_zero':=by ext<;> simp
 map_add' z w:=by ext<;> simp
@[simp] theorem redHom_re(z:OK c):(redHom c p z).re= (z.re:ZMod p):=rfl
@[simp] theorem redHom_im(z:OK c):(redHom c p z).im= (z.im:ZMod p):=rfl
abbrev redHom_star(z:OK c):redHom c p (star z)= star (redHom c p z):=by
 ext<;> simp
abbrev natCast_dvd_of_redHom_eq_zero{w:OK c}(h:redHom c p w= 0):(p:OK c)∣ w:=by
 have hre:(w.re:ZMod p)= 0:=by simpa using congrArg QuadraticAlgebra.re h
 have him:(w.im:ZMod p)= 0:=by simpa using congrArg QuadraticAlgebra.im h
 rw[show(p:OK c)= algebraMap ℤ (OK c) (p:ℤ) by simp,algebraMap_dvd_iff]
 exact⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp:Fact p.Prime] [hi:Fact (IsInert c p)]
instance:CharP (Fp2 c p) p:=charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq:star (ω:Fp2 c p)= -ω:=by
 ext<;> simp
abbrev omega_sq_eq:(ω:Fp2 c p) ^ 2= algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
 ext<;> simp[pow_two]
abbrev omega_pow_ne_omega:(ω:Fp2 c p) ^ p≠ ω:=by
 intro h
 have:NeZero p:=⟨hp.out.ne_zero⟩
 set F:=Fp2 c p
 set ι:=algebraMap (ZMod p) F
 have hP:(X ^ p - X:F[X])≠ 0:=FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
 have hnot:(ω:F)∉ Finset.univ.image ι:=by
  simp only[Finset.mem_image,Finset.mem_univ,true_and,not_exists]
  intro x hx
  have had:(0:ZMod p)= 1:=congrArg QuadraticAlgebra.im hx
  exact zero_ne_one had
 set Z:Finset F:=insert ω (Finset.univ.image ι)
 have hcard:Z.card= p+ 1:=by
  rw[Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ algebraMap_injective,
   Finset.card_univ,ZMod.card]
 have hsub:Z.val⊆ (X ^ p - X:F[X]).roots:=by
  intro z hz
  rw[mem_roots hP,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
  rcases Finset.mem_insert.mp hz with rfl | hz
  ·exact h
  ·obtain⟨x,-,rfl⟩:=Finset.mem_image.mp hz
   rw[← map_pow,ZMod.pow_card]
 have:=card_le_degree_of_subset_roots hsub
 rw[hcard,FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt]at this
 omega
abbrev omega_pow_eq_star:(ω:Fp2 c p) ^ p= star ω:=by
 set u:=(ω:Fp2 c p) ^ p with hu
 have hu2:u ^ 2= algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
  calc
    u ^ 2= ((ω:Fp2 c p)^2)^p:=by rw[hu,←pow_mul,←pow_mul,mul_comm]
    _= (algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)))^p:=by rw[omega_sq_eq]
    _= _:=by rw[←map_pow,ZMod.pow_card]
 have hprod:(u - ω)* (u - star ω)= 0:=by
  rw[star_omega_eq]
  linear_combination hu2 - omega_sq_eq (c:=c) (p:=p)
 rcases mul_eq_zero.mp hprod with h | h
 ·exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
 ·exact sub_eq_zero.mp h
abbrev pow_char_eq_star(w:Fp2 c p):w ^ p= star w:=by
 have hw:w= algebraMap (ZMod p) (Fp2 c p) w.re+ algebraMap (ZMod p) (Fp2 c p) w.im* ω:=by
  ext<;> simp
 rw[hw,add_pow_char,mul_pow,← map_pow,← map_pow,ZMod.pow_card,ZMod.pow_card,
  omega_pow_eq_star]
 ext<;> simp
end field
abbrev frobenius_dvd(hp:p.Prime) (hi:IsInert c p) (z:OK c):
  (p:OK c)∣ z ^ p - star z:=by
 have:=Fact.mk hp
 have:=Fact.mk hi
 apply natCast_dvd_of_redHom_eq_zero
 rw[map_sub,map_pow,redHom_star,pow_char_eq_star,sub_self]
end A004432Det
end
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero{K:Type*} [Field K] {m n:Type*} [Fintype m]
  [DecidableEq m] [Fintype n] (A:Matrix m n K) (hA:LinearIndependent K A.row):
  ∃f:m → n,Function.Injective f∧(A.submatrix id f).det≠ 0:=by
 classical
 obtain⟨κ,a,ha,hspan,hli⟩:=exists_linearIndependent' K A.col
 have:Finite κ:=Finite.of_injective a ha
 have:Fintype κ:=Fintype.ofFinite κ
 have hcard:Fintype.card m= Fintype.card κ:=by
  rw[linearIndependent_iff_card_eq_finrank_span.mp hli,Set.finrank,hspan,
   ← rank_eq_finrank_span_cols,hA.rank_matrix]
 let e:m ≃ κ:=Fintype.equivOfCardEq hcard
 refine⟨a ∘ e,ha.comp e.injective,?_⟩
 have hcol:(A.submatrix id (a ∘ e)).col= A.col ∘ a ∘ e:=by
  ext j i;rfl
 have hli':LinearIndependent K (A.submatrix id (a ∘ e)).col:=by
  rw[hcol];exact hli.comp e e.injective
 exact((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map{S F:Type*} [CommRing S] [CommRing F] (φ:S →+* F)
  {m n:Type*} [Fintype m] [DecidableEq m] (A:Matrix m n S) (f:m → n)
  (h:((A.map φ).submatrix id f).det≠ 0):(A.submatrix id f).det≠ 0:=by
 intro h0
 apply h
 rw[submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,h0,map_zero]
abbrev exists_det_submatrix_ne_zero_of_map{S F:Type*} [CommRing S] [Field F] (φ:S →+* F)
  {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] (A:Matrix m n S)
  (hA:LinearIndependent F (A.map φ).row):
  ∃f:m → n,Function.Injective f∧(A.submatrix id f).det≠ 0:=by
 obtain⟨f,hf,hdet⟩:=exists_det_submatrix_ne_zero (A.map φ) hA
 exact⟨f,hf,det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative{K:Type*} [Field K] {G:K[X]}
  (hG:G≠ 0) {t:K} {J:ℕ}(hJ:∀m,m< J → m≠ 0 → (m:K)≠ 0)
  (hvan:∀k< J,(derivative^[k] G).eval t= 0):J≤ G.rootMultiplicity t:=by
 rcases J with _ | n
 ·exact Nat.zero_le _
 ·refine Nat.succ_le_of_lt
   (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
    (fun m hm=> hvan m (Nat.lt_succ_of_le hm)) ?_)
  intro m hm hm0
  exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative{K:Type*} [Field K] {G:K[X]}
  (hG:G≠ 0) (Z:Finset K) {J:ℕ}(hJ:∀m,m< J → m≠ 0 → (m:K)≠ 0)
  (hvan:∀z∈ Z,∀k< J,(derivative^[k] G).eval z= 0):
  Z.card* J≤ G.natDegree:=by
 classical
 have hle:J• Z.val≤ G.roots:=by
  rw[Multiset.le_iff_count]
  intro a
  rw[Multiset.count_nsmul,count_roots]
  by_cases ha:a∈ Z
  ·rw[Multiset.count_eq_one_of_mem Z.nodup ha,mul_one]
   exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
  ·rw[Multiset.count_eq_zero_of_notMem ha,mul_zero]
   exact Nat.zero_le _
 calc Z.card* J= Multiset.card (J• Z.val):=by
       rw[Multiset.card_nsmul,mul_comm];rfl
   _≤ Multiset.card G.roots:=Multiset.card_le_card hle
   _≤ G.natDegree:=card_roots' G
abbrev eq_zero_of_iterate_derivative_charP{K:Type*} [Field K] (p:ℕ) [CharP K p]
  {G:K[X]}(Z:Finset K) {J:ℕ}(hJp:J≤ p) (hdeg:G.natDegree< Z.card* J)
  (hvan:∀z∈ Z,∀k< J,(derivative^[k] G).eval z= 0):G= 0:=by
 by_contra hG
 refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
 intro m hm hm0 h
 rw[CharP.cast_eq_zero_iff K p]at h
 have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
 omega
abbrev descFactorial_add_mul_cast{K:Type*} [CommRing K] (R:ℕ) [CharP K R]
  (r s k:ℕ):(((r+ R* s).descFactorial k:ℕ):K)= ((r.descFactorial k:ℕ):K):=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
  by_cases hk:k≤ r
  ·rw[show r+ R* s - k= (r - k)+ R* s by omega,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K R,zero_mul,add_zero]
  ·rw[Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero,mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul{K:Type*} [CommRing K] (R:ℕ) [CharP K R]
  (r s k:ℕ) (x:K):
  (derivative^[k] (X ^ (r+ R* s):K[X])).eval x
   = ((r.descFactorial k:ℕ):K)* x ^ (r - k)* (x ^ R) ^ s:=by
 rw[iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_natCast,eval_pow,eval_X,
  descFactorial_add_mul_cast R]
 by_cases hk:k≤ r
 ·rw[show r+ R* s - k= (r - k)+ R* s by omega,pow_add,pow_mul,mul_assoc]
 ·rw[Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
  simp
def derivMatrix{K:Type*} [CommRing K] {ι:Type*}(R S J:ℕ) (x w:ι → K):
  Matrix (Fin R×Fin S) (ι×Fin J) K:=
 fun p c=> (((p.1:ℕ).descFactorial c.2:ℕ):K)* x c.1 ^ ((p.1:ℕ) - c.2)
  * w c.1 ^ (p.2:ℕ)
abbrev add_mul_injective{R S:ℕ} {p q:Fin R×Fin S}
  (h:(p.1:ℕ)+ R* p.2= q.1+ R* q.2):p= q:=by
 have hR:0< R:=p.1.pos
 have h1:(p.1:ℕ)= q.1:=by
  have:=congrArg (· % R) h
  simpa[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1.isLt,Nat.mod_eq_of_lt q.1.isLt]
   using this
 have h2:(p.2:ℕ)= q.2:=by
  have:=congrArg (·/ R) h
  simpa[Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt p.1.isLt,Nat.div_eq_of_lt q.1.isLt]
   using this
 exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent{K:Type*} [Field K] (R:ℕ) [CharP K R]
  {S J:ℕ} {ι:Type*} [Fintype ι] (hJR:J≤ R) (hRS:R* S≤ Fintype.card ι* J)
  (x:ι → K) (hx:Function.Injective x):
  LinearIndependent K (derivMatrix R S J x (fun i=> x i ^ R)).row:=by
 classical
 rw[Fintype.linearIndependent_iff]
 intro g hg p
 have hRS0:0< R* S:=Nat.mul_pos p.1.pos p.2.pos
 let G:K[X]:=∑q:Fin R×Fin S,C (g q)* X ^ ((q.1:ℕ)+ R* q.2)
 have hval:∀i:ι,∀k:Fin J,(derivative^[k] G).eval (x i)= 0:=by
  intro i k
  have h1:=congrFun hg (i,k)
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]at h1
  rw[← h1,iterate_derivative_sum,eval_finsetSum]
  refine Finset.sum_congr rfl fun q _=> ?_
  rw[iterate_derivative_C_mul,eval_mul,eval_C,eval_iterate_derivative_X_pow_add_mul R]
  simp only[Matrix.row,derivMatrix,mul_assoc]
 have hdeg:G.natDegree< (Finset.univ.image x).card* J:=by
  rw[Finset.card_image_of_injective _ hx,Finset.card_univ]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=R* S - 1) ?_)
   (by omega)
  intro q _
  refine(natDegree_C_mul_X_pow_le _ _).trans ?_
  have hq1:=q.1.isLt
  have hq2:=q.2.isLt
  have:R* (q.2:ℕ)+ R≤ R* S:=by
   rw[← Nat.mul_succ];exact Nat.mul_le_mul_left _ hq2
  omega
 have hG:G= 0:=by
  refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
  intro z hz k hk
  obtain⟨i,-,rfl⟩:=Finset.mem_image.mp hz
  exact hval i ⟨k,hk⟩
 have hcoeff:=congrArg (fun P:K[X]=> P.coeff ((p.1:ℕ)+ R* p.2)) hG
 simp only[G,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero]at hcoeff
 rw[Finset.sum_eq_single p]at hcoeff
 ·simpa using hcoeff
 ·intro q _ hqp
  split_ifs with h
  ·exact absurd (add_mul_injective h).symm hqp
  ·exact mul_zero _
 ·intro hp;exact absurd (Finset.mem_univ p) hp
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev Jof_le{R:ℕ}(hR:1≤ R):Jof R≤ R:=by
 unfold Jof;omega
abbrev le_A0_mul_B0{q:ℕ}(R:ℕ) (hq:0< q):R≤ A0 q R* B0 q R:=by
 have hsq:0< √(q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hq)
 have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg _
 have key:(R:ℝ)≤ (A0 q R:ℝ)* B0 q R:=by
  calc(R:ℝ)= √((R:ℝ)* √q)* √((R:ℝ)/ √q):=by
        rw[← Real.sqrt_mul (by positivity),
          show(R:ℝ)* √q* (R/ √q)= R* R by field_simp,Real.sqrt_mul_self hR0]
    _≤ A0 q R* B0 q R:=
        mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
 exact_mod_cast key
abbrev four_mul_le_card_node{q:ℕ}(R:ℕ) (hq:0< q):
  4* R≤ Fintype.card (Node q R):=by
 have h:=le_A0_mul_B0 R hq
 simp only[Node,Fintype.card_prod,Fintype.card_fin]
 nlinarith
abbrev R_mul_Sof_le{q:ℕ}(R:ℕ) (hq:0< q):
  R* Sof R≤ Fintype.card (Node q R)* Jof R:=by
 have hn:=four_mul_le_card_node R hq
 have h12:12* Sof R≤ R:=by unfold Sof;omega
 have h48:R≤ 48* Jof R:=by unfold Jof;omega
 refine Nat.le_of_mul_le_mul_left ?_ (show 0< 48 by norm_num)
 calc 48* (R* Sof R)= 4* R* (12* Sof R):=by ring
   _≤ 4* R* R:=Nat.mul_le_mul_left _ h12
   _≤ Fintype.card (Node q R)* (48* Jof R):=Nat.mul_le_mul hn h48
   _= 48* (Fintype.card (Node q R)* Jof R):=by ring
abbrev two_ceil_sqrt_add_one_le{x:ℝ} {R:ℕ}(hx:16* x≤ (R:ℝ) ^ 2)
  (hR:6≤ R):2* ⌈√x⌉₊+ 1≤ R:=by
 have hR6:(6:ℝ)≤ R:=by exact_mod_cast hR
 have hs:√x≤ (R:ℝ)/ 4:=by
  rw[Real.sqrt_le_left (by positivity)]
  have:((R:ℝ)/ 4) ^ 2= (R:ℝ) ^ 2/ 16:=by ring
  rw[this];linarith
 have hc:(⌈√x⌉₊:ℝ)< √x+ 1:=Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
 have:((2* ⌈√x⌉₊+ 1:ℕ):ℝ)< R:=by push_cast;linarith
 exact(by exact_mod_cast this:2* ⌈√x⌉₊+ 1< R).le
abbrev sixteen_mul_lt{q R:ℕ}(hq:3≤ q) (hR:q ^ 4< R):16* q< R∧16≤ R:=by
 have h9:9≤ q* q:=Nat.mul_le_mul hq hq
 have h27:27≤ q* q* q:=Nat.mul_le_mul h9 hq
 have h4:q ^ 4= q* q* q* q:=by ring
 have:16* q≤ q* q* q* q:=Nat.mul_le_mul_right q (by omega)
 constructor<;> nlinarith
abbrev two_A0_add_one_le{q R:ℕ}(hq:3≤ q) (hR:q ^ 4< R):2* A0 q R+ 1≤ R:=by
 obtain⟨h16q,h16⟩:=sixteen_mul_lt hq hR
 have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg _
 have hsq:√(q:ℝ)≤ q:=
  Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1≤ q by omega)))
 have h16q':(16:ℝ)* q< R:=by exact_mod_cast h16q
 have hmain:16* ((R:ℝ)* √q)≤ (R:ℝ) ^ 2:=by
  have:16* √(q:ℝ)≤ R:=by linarith
  nlinarith[mul_le_mul_of_nonneg_left this hR0]
 exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le{q R:ℕ}(hq:3≤ q) (hR:q ^ 4< R):2* B0 q R+ 1≤ R:=by
 obtain⟨-,h16⟩:=sixteen_mul_lt hq hR
 have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg _
 have h16':(16:ℝ)≤ R:=by exact_mod_cast h16
 have h1:(1:ℝ)≤ √(q:ℝ):=by
  rw[Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
  rw[one_pow];exact_mod_cast (show 1≤ q by omega)
 have hdiv:(R:ℝ)/ √q≤ R:=div_le_self hR0 h1
 have hmain:16* ((R:ℝ)/ √q)≤ (R:ℝ) ^ 2:=by nlinarith
 exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective{q R:ℕ}(hA:2* A0 q R+ 1≤ R) (hB:2* B0 q R+ 1≤ R):
  Function.Injective (fun n:Node q R=> redHom (cq q) R (node q R n)):=by
 intro n n' h
 have hre:=congrArg QuadraticAlgebra.re h
 have him:=congrArg QuadraticAlgebra.im h
 simp only[redHom_re,redHom_im,node]at hre him
 push_cast at hre him
 rw[sub_left_inj]at hre him
 have h1:=n.1.isLt
 have h1':=n'.1.isLt
 have h2:=n.2.isLt
 have h2':=n'.2.isLt
 rw[ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  at hre him
 exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M(q R:ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)]:
  (M q R).map (redHom (cq q) R)=
   derivMatrix R (Sof R) (Jof R) (fun n=> redHom (cq q) R (node q R n))
    (fun n=> redHom (cq q) R (node q R n) ^ R):=by
 refine Matrix.ext fun rs zk=> ?_
 simp only[Matrix.map_apply,M,derivMatrix,map_mul,map_pow,map_natCast,redHom_star,
  pow_char_eq_star]
abbrev nonvanishing:Nonvanishing:=by
 intro q R hq hR hi h4 _h5
 have:=Fact.mk hR
 have:=Fact.mk hi
 have hq3:3≤ q:=le_trans (by norm_num) hq.large
 have hLI:LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row:=by
  rw[map_redHom_M]
  exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
   (R_mul_Sof_le R (by omega)) _
   (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
 obtain⟨f,-,hf⟩:=exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
 exact⟨f,hf⟩
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod{n:Type*} [Fintype n] [DecidableEq n]
  (A:Matrix n n ℂ) (b:n → ℝ) (hb:∀i j,‖A i j‖≤ b i):
  ‖A.det‖≤ ((Fintype.card n).factorial:ℝ)*∏i,b i:=by
 calc ‖A.det‖= ‖∑σ:Perm n,Perm.sign σ•∏i,A (σ i) i‖:=by rw[det_apply]
   _≤∑σ:Perm n,‖Perm.sign σ•∏i,A (σ i) i‖:=norm_sum_le _ _
   _=∑σ:Perm n,∏i,‖A (σ i) i‖:=by
       refine sum_congr rfl fun σ _=> ?_
       rcases Int.units_eq_one_or (Perm.sign σ) with h | h<;> simp[h,norm_prod]
   _≤∑σ:Perm n,∏i,b (σ i):=by
       gcongr with σ _ i _
       exact hb (σ i) i
   _=∑_σ:Perm n,∏i,b i:=by
       refine sum_congr rfl fun σ _=> ?_
       exact Equiv.prod_comp σ b
   _= ((Fintype.card n).factorial:ℝ)*∏i,b i:=by
       simp[Fintype.card_perm]
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi(c:ℕ):ℂ:=⟨0,Real.sqrt c⟩
abbrev psi_mul_psi{c:ℕ}(_hc:1≤ c):
  psi c* psi c= (-(c:ℤ))• (1:ℂ)+ (0:ℤ)• psi c:=by
 have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
 apply Complex.ext<;> simp[psi,zsmul_eq_mul,hs]
noncomputable def emb(c:ℕ) (hc:1≤ c):OK c →ₐ[ℤ] ℂ:=
 QuadraticAlgebra.lift ⟨psi c,psi_mul_psi hc⟩
abbrev emb_apply{c:ℕ}(hc:1≤ c) (z:OK c):
  emb c hc z= (z.re:ℂ)+ (z.im:ℂ)* psi c:=by
 simp[emb,zsmul_eq_mul]
abbrev normSq_emb{c:ℕ}(hc:1≤ c) (z:OK c):
  Complex.normSq (emb c hc z)= ((QuadraticAlgebra.norm z:ℤ):ℝ):=by
 have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
 rw[emb_apply,Complex.normSq_apply,QuadraticAlgebra.norm_def]
 simp only[psi,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
  Complex.intCast_re,Complex.intCast_im]
 push_cast
 linear_combination (z.im:ℝ)^2* hs
abbrev norm_emb_sq{c:ℕ}(hc:1≤ c) (z:OK c):
  ‖emb c hc z‖ ^ 2= ((QuadraticAlgebra.norm z:ℤ):ℝ):=by
 rw[← normSq_emb hc z,Complex.normSq_eq_norm_sq]
abbrev norm_emb_star{c:ℕ}(hc:1≤ c) (z:OK c):
  ‖emb c hc (star z)‖= ‖emb c hc z‖:=by
 have h:‖emb c hc (star z)‖ ^ 2= ‖emb c hc z‖ ^ 2:=by
  rw[norm_emb_sq,norm_emb_sq,QuadraticAlgebra.norm_star]
 exact(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul{q:ℕ}(h:4∣ q):4* cq q= q:=by
 unfold cq;omega
abbrev two_mul_sum_le(R S:ℕ):
  2*∑i:Fin R×Fin S,((i.1:ℕ)+ (i.2:ℕ))≤ R* S* (R+ S):=by
 have hR:=Finset.sum_range_id_mul_two R
 have hS:=Finset.sum_range_id_mul_two S
 have eR:∑i:Fin R,(i:ℕ)=∑i∈ range R,i:=Fin.sum_univ_eq_sum_range (fun i=> i) R
 have eS:∑i:Fin S,(i:ℕ)=∑i∈ range S,i:=Fin.sum_univ_eq_sum_range (fun i=> i) S
 have hsum:∑i:Fin R×Fin S,((i.1:ℕ)+ (i.2:ℕ))=
   S*∑i:Fin R,(i:ℕ)+ R*∑i:Fin S,(i:ℕ):=by
  rw[Fintype.sum_prod_type]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   smul_eq_mul,Finset.mul_sum]
 rw[hsum,eR,eS]
 have h1:R* (R - 1)≤ R* R:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
 have h2:S* (S - 1)≤ S* S:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
 nlinarith
noncomputable def Tof(q R:ℕ):ℝ:=2* Real.sqrt (R* Real.sqrt q)
abbrev params{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R):
  181≤ Real.sqrt q∧100≤ Real.sqrt (R/ Real.sqrt q)∧
   Real.sqrt (R* Real.sqrt q)= Real.sqrt (R/ Real.sqrt q)* Real.sqrt q∧
   10000* Real.sqrt q≤ R:=by
 have hqR:(32768:ℝ)≤ q:=by exact_mod_cast hq
 have hq4R:(q:ℝ) ^ 4< R:=by exact_mod_cast hq4
 set u:ℝ:=Real.sqrt q with hu
 have hu0:0≤ u:=Real.sqrt_nonneg _
 have hu2:u ^ 2= q:=Real.sq_sqrt (by positivity)
 have hu181:181≤ u:=by nlinarith
 have huq:u≤ q:=by nlinarith
 have hq3:(10000:ℝ)≤ (q:ℝ) ^ 3:=by
  have:=pow_le_pow_left₀ (by norm_num) hqR 3
  norm_num at this;linarith
 have hRu:10000* u≤ R:=by
  have:10000* (q:ℝ)≤ (q:ℝ) ^ 4:=by nlinarith
  linarith
 have ht0:0≤ Real.sqrt (R/ u):=Real.sqrt_nonneg _
 have ht2:Real.sqrt (R/ u) ^ 2= R/ u:=Real.sq_sqrt (by positivity)
 refine⟨hu181,?_,?_,hRu⟩
 ·have h:(10000:ℝ)≤ R/ u:=by rw[le_div_iff₀ (by linarith)];linarith
  nlinarith
 ·have h:(Real.sqrt (R/ u)* u) ^ 2= R* u:=by
   rw[mul_pow,ht2];field_simp
  rw[← h,Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R):1≤ Tof q R:=by
 obtain⟨hu,ht,hst,-⟩:=params hq hq4
 unfold Tof;rw[hst];nlinarith
abbrev Tof_le{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R):Tof q R≤ R:=by
 obtain⟨hu,-,-,hRu⟩:=params hq hq4
 have hs0:0≤ Real.sqrt (R* Real.sqrt q):=Real.sqrt_nonneg _
 have hs2:Real.sqrt (R* Real.sqrt q) ^ 2= R* Real.sqrt q:=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
 have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg _
 unfold Tof
 nlinarith
abbrev log_Tof{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R):
  Real.log (Tof q R)= Real.log 2+ Real.log R/ 2+ Real.log q/ 4:=by
 obtain⟨hu,-,-,hRu⟩:=params hq hq4
 have hR:(0:ℝ)< R:=by linarith
 have hq0:(0:ℝ)< q:=by exact_mod_cast (show 0< q by omega)
 have hs:0< Real.sqrt (R* Real.sqrt q):=Real.sqrt_pos.mpr (by positivity)
 unfold Tof
 rw[Real.log_mul (by norm_num) hs.ne',Real.log_sqrt (by positivity),
  Real.log_mul hR.ne' (by positivity),Real.log_sqrt hq0.le]
 ring
abbrev node_sq_le{u t a b c:ℝ}(hu:181≤ u) (ht:100≤ t) (hc:c=u^2/4)
  (ha:a^2≤(t*u+1)^2) (hb:b^2≤(t+1)^2):
  a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2:=by
 have hbig:(100:ℝ)*181≤ t*u:=mul_le_mul ht hu (by norm_num) (by linarith)
 have hA:(t*u+1)^2≤ (3/2*(t*u))^2:=
  pow_le_pow_left₀ (by linarith) (by linarith) 2
 have hB:(t+1)^2≤ (2*t)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
 have hB':=mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity:0≤ u^2/4)
 rw[hc]
 nlinarith only[ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le{x A s:ℝ}(hx0:0≤ x) (hx:x≤ 2* A) (hA:A< s+ 1):
  (x - A) ^ 2≤ (s+ 1) ^ 2:=by
 have h1:(x - A) ^ 2≤ A ^ 2:=by nlinarith
 nlinarith
abbrev norm_node_le{q R:ℕ}(hq:32768≤ q) (hq4div:4∣ q) (hq4:q ^ 4< R)
  (hc1:1≤ cq q) (n:Node q R):‖emb (cq q) hc1 (node q R n)‖≤ Tof q R:=by
 obtain⟨hu,ht,hst,-⟩:=params hq hq4
 have hcR:4* (cq q:ℝ)= q:=by exact_mod_cast cq_four_mul hq4div
 have hu2:Real.sqrt q ^ 2= q:=Real.sq_sqrt (Nat.cast_nonneg _)
 have hc:(cq q:ℝ)= Real.sqrt q ^ 2/ 4:=by rw[hu2];linarith
 have hi:((n.1:ℕ):ℝ)≤ 2* (A0 q R:ℝ):=by
  have:=n.1.isLt;exact_mod_cast (by omega:(n.1:ℕ)≤ 2* A0 q R)
 have hj:((n.2:ℕ):ℝ)≤ 2* (B0 q R:ℝ):=by
  have:=n.2.isLt;exact_mod_cast (by omega:(n.2:ℕ)≤ 2* B0 q R)
 have hA0:(A0 q R:ℝ)< Real.sqrt (R* Real.sqrt q)+ 1:=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
 have hB0:(B0 q R:ℝ)< Real.sqrt (R/ Real.sqrt q)+ 1:=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
 rw[hst]at hA0
 have ha:=sq_sub_le (Nat.cast_nonneg _) hi hA0
 have hb:=sq_sub_le (Nat.cast_nonneg _) hj hB0
 have key:((QuadraticAlgebra.norm (node q R n):ℤ):ℝ)≤ Tof q R ^ 2:=by
  rw[QuadraticAlgebra.norm_def]
  unfold Tof
  rw[hst]
  simp only[node]
  push_cast
  exact node_sq_le hu ht hc ha hb
 rw[← norm_emb_sq hc1]at key
 have hT0:0≤ Tof q R:=by unfold Tof;positivity
 exact(pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound(q R:ℕ) (i:Row R):ℝ:=
 Tof q R ^ ((i.1:ℕ)+ (i.2:ℕ))* ((R:ℝ)/ Tof q R) ^ Jof R
abbrev entry_real_le{R T e:ℝ} {r s k J Rn:ℕ}(hRn:(Rn:ℝ)= R) (hT1:1≤ T)
  (hRT:1≤ R/ T) (he0:0≤ e) (he:e≤ T) (hr:r< Rn) (hk:k≤ J):
  ((r.descFactorial k:ℕ):ℝ)* e ^ (r - k)* e ^ s≤ T ^ (r+ s)* (R/ T) ^ J:=by
 have hT0:0< T:=by linarith
 have hR0:0≤ R:=by
  have:=(le_div_iff₀ hT0).mp hRT
  linarith
 by_cases hkr:k≤ r
 ·have hd:((r.descFactorial k:ℕ):ℝ)≤ R ^ k:=by
   have h1:r.descFactorial k≤ r ^ k:=Nat.descFactorial_le_pow r k
   have h2:r ^ k≤ Rn ^ k:=Nat.pow_le_pow_left hr.le k
   rw[← hRn];exact_mod_cast h1.trans h2
  have hRk:R ^ k= (R/ T) ^ k* T ^ k:=by
   rw[div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
  have hpow:T ^ (r - k)* T ^ k= T ^ r:=by
   rw[← pow_add,Nat.sub_add_cancel hkr]
  calc((r.descFactorial k:ℕ):ℝ)* e ^ (r - k)* e ^ s
      ≤ R ^ k* T ^ (r - k)* T ^ s:=by
        have h1:=pow_le_pow_left₀ he0 he (r - k)
        have h2:=pow_le_pow_left₀ he0 he s
        have h3:0≤ R ^ k:=pow_nonneg hR0 k
        have h4:0≤ T ^ (r - k):=by positivity
        exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
          (mul_nonneg h3 h4)
    _= (R/ T) ^ k* (T ^ (r - k)* T ^ k)* T ^ s:=by rw[hRk];ring
    _= (R/ T) ^ k* T ^ (r+ s):=by rw[hpow,pow_add];ring
    _≤ (R/ T) ^ J* T ^ (r+ s):=by
        gcongr
    _= T ^ (r+ s)* (R/ T) ^ J:=by ring
 ·have hd:r.descFactorial k= 0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  rw[hd]
  have:0≤ T ^ (r+ s)* (R/ T) ^ J:=by positivity
  simpa using this
abbrev norm_entry_le{q R:ℕ}(hq:32768≤ q) (hq4div:4∣ q) (hq4:q ^ 4< R)
  (hc1:1≤ cq q) (f:Row R → Col q R) (i j:Row R):
  ‖emb (cq q) hc1 (M q R i (f j))‖≤ rowBound q R i:=by
 have hT1:=one_le_Tof hq hq4
 have hTR:=Tof_le hq hq4
 have hRT:1≤ (R:ℝ)/ Tof q R:=by rw[le_div_iff₀ (by linarith)];linarith
 have he:=norm_node_le hq hq4div hq4 hc1 (f j).1
 unfold M rowBound
 rw[map_mul,map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,norm_pow,
  norm_emb_star,Complex.norm_natCast]
 exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le{q R:ℕ}(hq:32768≤ q) (hq4div:4∣ q) (hq4:q ^ 4< R)
  (hc1:1≤ cq q) (f:Row R → Col q R):
  ‖emb (cq q) hc1 (minor q R f)‖≤
   ((R* Sof R).factorial:ℝ)*∏i,rowBound q R i:=by
 have h:=norm_det_le_factorial_mul_prod
  ((emb (cq q) hc1:OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
  (fun i j=> norm_entry_le hq hq4div hq4 hc1 f i j)
 have hcard:Fintype.card (Row R)= R* Sof R:=by simp[Row]
 rw[hcard,← RingHom.map_det]at h
 exact h
abbrev log_rowBound{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R) (i:Row R):
  Real.log (rowBound q R i)= (((i.1:ℕ)+ (i.2:ℕ):ℕ):ℝ)* Real.log (Tof q R)+
   (Jof R:ℝ)* (Real.log R - Real.log (Tof q R)):=by
 have hT0:0< Tof q R:=by linarith[one_le_Tof hq hq4]
 have hR0:(0:ℝ)< R:=by linarith[Tof_le hq hq4]
 unfold rowBound
 rw[Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
  Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound{q R:ℕ}(hq:32768≤ q) (hq4:q ^ 4< R) (i:Row R):
  1≤ rowBound q R i:=by
 have hT1:=one_le_Tof hq hq4
 have hTR:=Tof_le hq hq4
 have hRT:1≤ (R:ℝ)/ Tof q R:=by rw[le_div_iff₀ (by linarith)];linarith
 exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le{q R:ℕ}(hq:32768≤ q) (hq4div:4∣ q) (hq4:q ^ 4< R)
  (f:Row R → Col q R):
  Real.log (Delta q R f)≤
   2* (Real.log ((R* Sof R).factorial:ℝ)+∑i,Real.log (rowBound q R i)):=by
 have hc1:1≤ cq q:=by have:=cq_four_mul hq4div;omega
 have hD:=norm_minor_le hq hq4div hq4 hc1 f
 have hb1:=one_le_rowBound hq hq4
 have hprod1:1≤∏i,rowBound q R i:=by
  exact Finset.one_le_prod (fun i _=> hb1 i)
 have hfac1:(1:ℝ)≤ ((R* Sof R).factorial:ℝ):=by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
 have hP1:=one_le_mul_of_one_le_of_one_le hfac1 hprod1
 have hlogP:Real.log (((R* Sof R).factorial:ℝ)*∏i,rowBound q R i)=
   Real.log ((R* Sof R).factorial:ℝ)+∑i,Real.log (rowBound q R i):=by
  rw[Real.log_mul (by positivity) (by linarith),
   Real.log_prod (fun i _=> (by linarith[hb1 i]:rowBound q R i≠ 0))]
 rw[← hlogP]
 have hDelta:Delta q R f= ‖emb (cq q) hc1 (minor q R f)‖ ^ 2:=by
  rw[norm_emb_sq];rfl
 have hle:Delta q R f≤ (((R* Sof R).factorial:ℝ)*∏i,rowBound q R i) ^ 2:=by
  rw[hDelta];exact pow_le_pow_left₀ (norm_nonneg _) hD 2
 rcases (show(0:ℝ)≤ Delta q R f by rw[hDelta];positivity).eq_or_lt with h0 | h0
 ·rw[← h0,Real.log_zero]
  have:=Real.log_nonneg hP1
  linarith
 ·calc Real.log (Delta q R f)
       ≤ Real.log ((((R* Sof R).factorial:ℝ)*∏i,rowBound q R i) ^ 2):=
         Real.log_le_log h0 hle
     _= 2* Real.log (((R* Sof R).factorial:ℝ)*∏i,rowBound q R i):=by
         rw[Real.log_pow];norm_num
abbrev final_arith{R S J lR lT lN sm lF lB Y l2 lq:ℝ}(hR:0< R) (hS:0< S)
  (hS12:S* 12≤ R) (hJ48:J* 48≤ R+ 47) (hlT0:0≤ lT) (hlTR:lT≤ lR)
  (hlN:lN≤ 2* lR) (hsm:2* sm≤ R* S* (R+ S)) (hlF:lF≤ R* S* lN)
  (hlB:lB= sm* lT+ R* S* (J* (lR - lT)))
  (hY:Y≤ 2* (lF+ lB)) (hlT:lT= l2+ lR/ 2+ lq/ 4):
  Y/ (R ^ 2* S)≤ 9/ 16* lR+ 25/ 96* lq+ 25/ 24* l2+ 6* lR/ R:=by
 rw[div_le_iff₀ (by positivity)]
 have hRS0:0≤ R* S:=by positivity
 have pa:2* lF≤ 4* (R* S* lR):=by nlinarith
 have pb:2* sm* lT≤ 13/ 12* (R ^ 2* S* lT):=by
  have h1:=mul_le_mul_of_nonneg_right hsm hlT0
  have h2:R* S* (R+ S)≤ 13/ 12* (R ^ 2* S):=by nlinarith
  have h3:=mul_le_mul_of_nonneg_right h2 hlT0
  linarith
 have pc:2* (R* S* (J* (lR - lT)))≤ R ^ 2* S* (lR - lT)/ 24+ 2* (R* S* lR):=by
  have hd:0≤ lR - lT:=by linarith
  have h1:J≤ R/ 48+ 1:=by linarith
  have h2:0≤ R* S* (lR - lT):=mul_nonneg hRS0 hd
  have h3:0≤ R* S* lT:=mul_nonneg hRS0 hlT0
  have h4:=mul_le_mul_of_nonneg_left h1 h2
  nlinarith
 have hrhs:(9/ 16* lR+ 25/ 96* lq+ 25/ 24* l2+ 6* lR/ R)* (R ^ 2* S)=
   R ^ 2* S* (25/ 24* lT+ lR/ 24)+ 6* (R* S* lR):=by
  rw[hlT];field_simp;ring
 rw[hrhs,hlB]at*
 nlinarith
abbrev sizeBound:A004432Det.SizeBound:=by
 intro q R hq _hRp _hRi hq4 _hR5 f _hf
 have hq0:=hq.large
 have hq4div:=hq.four
 have hT1:=one_le_Tof hq0 hq4
 have hTR:=Tof_le hq0 hq4
 have hR0:(0:ℝ)< R:=by linarith
 have hS1:1≤ Sof R:=by
  have h:(12:ℝ)≤ R:=by
   obtain⟨hu,-,-,hRu⟩:=params hq0 hq4
   linarith
  have:12≤ R:=by exact_mod_cast h
  unfold Sof;omega
 have hSpos:(0:ℝ)< Sof R:=by exact_mod_cast hS1
 have hS12:(Sof R:ℝ)* 12≤ R:=by exact_mod_cast Nat.div_mul_le_self R 12
 have hJ48:(Jof R:ℝ)* 48≤ R+ 47:=by
  have:(R+ 47)/ 48* 48≤ R+ 47:=Nat.div_mul_le_self _ _
  exact_mod_cast this
 have hNR:((R* Sof R:ℕ):ℝ)= R* Sof R:=by push_cast;ring
 have hNpos:(0:ℝ)< ((R* Sof R:ℕ):ℝ):=by rw[hNR];positivity
 have hlogfac:Real.log ((R* Sof R).factorial:ℝ)≤
   (R:ℝ)* Sof R* Real.log ((R* Sof R:ℕ):ℝ):=by
  have h:((R* Sof R).factorial:ℝ)≤ ((R* Sof R:ℕ):ℝ) ^ (R* Sof R):=by
   exact_mod_cast Nat.factorial_le_pow _
  calc Real.log ((R* Sof R).factorial:ℝ)
      ≤ Real.log (((R* Sof R:ℕ):ℝ) ^ (R* Sof R)):=Real.log_le_log (by positivity) h
    _= (R:ℝ)* Sof R* Real.log ((R* Sof R:ℕ):ℝ):=by
        rw[Real.log_pow,hNR]
 have hlN:Real.log ((R* Sof R:ℕ):ℝ)≤ 2* Real.log R:=by
  have h:((R* Sof R:ℕ):ℝ)≤ (R:ℝ) ^ 2:=by
   rw[hNR]
   have:(Sof R:ℝ)≤ R:=by linarith
   nlinarith
  calc Real.log ((R* Sof R:ℕ):ℝ)≤ Real.log ((R:ℝ) ^ 2):=Real.log_le_log hNpos h
    _= 2* Real.log R:=by rw[Real.log_pow];norm_num
 have hsumb:∑i:Row R,Real.log (rowBound q R i)=
   ((∑i:Row R,((i.1:ℕ)+ (i.2:ℕ)):ℕ):ℝ)* Real.log (Tof q R)+
    (R:ℝ)* Sof R* ((Jof R:ℝ)* (Real.log R - Real.log (Tof q R))):=by
  simp only[log_rowBound hq0 hq4,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul]
  simp[Row,Finset.sum_add_distrib]
  ring
 have hsum2:2* ((∑i:Row R,((i.1:ℕ)+ (i.2:ℕ)):ℕ):ℝ)≤
   (R:ℝ)* Sof R* (R+ Sof R):=by
  exact_mod_cast two_mul_sum_le R (Sof R)
 exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
  (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
  (log_Tof hq0 hq4)
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
abbrev det_eq_one_of_fst_unitriangular{K:Type*} [CommRing K] {R S:ℕ}
  (U:Matrix (Fin R×Fin S) (Fin R×Fin S) K) (hdiag:∀i,U i i= 1)
  (hlow:∀i j,i≠ j →¬(j.1< i.1) → U i j= 0):U.det= 1:=by
 classical
 let e:Fin R×Fin S ≃ Lex (Fin R×Fin S):=toLex
 rw[← det_reindex_self e U]
 have htri:(reindex e e U).IsLowerTriangular:=by
  intro i j hij
  have hij':i< j:=hij
  simp only[reindex_apply,submatrix_apply]
  apply hlow
  ·intro h
   exact(ne_of_lt hij') (e.symm.injective h)
  ·intro h
   have h1:(ofLex j).1< (ofLex i).1:=h
   rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2,-⟩
   ·exact absurd (h1.trans h2) (lt_irrefl _)
   ·exact absurd (h2▸ h1) (lt_irrefl _)
 rw[det_of_isLowerTriangular _ htri]
 refine Finset.prod_eq_one fun i _=> ?_
 simp only[reindex_apply,submatrix_apply]
 exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular{K:Type*} [CommRing K] {R S:ℕ} {ι:Type*}
  (U:Matrix (Fin R×Fin S) (Fin R×Fin S) K) (hdiag:∀i,U i i= 1)
  (hlow:∀i j,i≠ j →¬(j.1< i.1) → U i j= 0)
  (M:Matrix (Fin R×Fin S) ι K) (f:Fin R×Fin S → ι):
  ((U* M).submatrix id f).det= (M.submatrix id f).det:=by
 have h:(U* M).submatrix id f= U* M.submatrix id f:=by
  ext i j
  simp[Matrix.mul_apply]
 rw[h,det_mul,det_eq_one_of_fst_unitriangular U hdiag hlow,one_mul]
abbrev pow_sum_dvd_det{K:Type*} [CommRing K] {m:Type*} [Fintype m] [DecidableEq m]
  (A:Matrix m m K) (x:K) (e:m → ℕ) (h:∀i j,x ^ e i∣ A i j):
  x ^ (∑i,e i)∣ A.det:=by
 rw[det_apply]
 refine Finset.dvd_sum fun σ _=> ?_
 rw[Units.smul_def,zsmul_eq_mul]
 apply Dvd.dvd.mul_left
 rw[← Equiv.sum_comp σ e,← Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_dvd_prod_of_dvd _ _ fun i _=> h (σ i) i
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable{K:Type*} [CommRing K]
abbrev iterate_derivative_add'(k:ℕ) (a b:K[X]):
  derivative^[k] (a+ b)= derivative^[k] a+ derivative^[k] b:=by
 simp_rw[← Module.End.pow_apply,map_add]
abbrev pow_dvd_eval_iterate_derivative(p:ℕ) {z t:K}(hz:(p:K)∣ z ^ p - t):
  ∀(h k:ℕ) (G:K[X]),(p:K) ^ h∣ (derivative^[k] (G* (X ^ p - C t) ^ h)).eval z:=by
 intro h
 induction h with
 | zero=> intro k G;simp
 | succ h ih=>
  intro k
  induction k with
  | zero=>
   intro G
   simp only[Function.iterate_zero,id_eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
   exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
  | succ k ihk=>
   intro G
   have hd:derivative (G* (X ^ p - C t) ^ (h+ 1))=
     derivative G* (X ^ p - C t) ^ (h+ 1)+
      C (p:K)* ((G* C ((h+ 1:ℕ):K)* X ^ (p - 1))* (X ^ p - C t) ^ h):=by
    rw[derivative_mul,derivative_pow,derivative_sub,derivative_X_pow,derivative_C,
     Nat.add_one_sub_one]
    ring
   rw[Function.iterate_succ_apply,hd,iterate_derivative_add',iterate_derivative_C_mul,
    eval_add,eval_mul,eval_C]
   exact dvd_add (ihk _) (by rw[pow_succ'];exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row(p r s h:ℕ) (hph:p* h≤ r) (t:K):
  C (t ^ s)* X ^ (r - p* h)* (X ^ p - C t) ^ h=
   ∑i∈ range (h+ 1),C ((-1) ^ i* (h.choose i:K)* t ^ (s+ i))* X ^ (r - p* i):=by
 rw[show(X ^ p - C t:K[X])= -C t+ X ^ p by ring,add_pow,mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 have hih:i≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 have hpi:p* i≤ p* h:=Nat.mul_le_mul_left p hih
 have hsplit:r - p* i= (r - p* h)+ p* (h - i):=by
  rw[Nat.mul_sub]
  generalize p* i= a at*
  generalize p* h= b at*
  omega
 rw[hsplit]
 simp only[map_mul,map_pow,map_neg,map_one,map_natCast,pow_add,pow_mul]
 ring
abbrev eval_iterate_derivative_row(p r s h k:ℕ) (hph:p* h≤ r) (z t:K):
  (derivative^[k] (C (t ^ s)* X ^ (r - p* h)* (X ^ p - C t) ^ h)).eval z=
   ∑i∈ range (h+ 1),(-1) ^ i* (h.choose i:K)*
    (((r - p* i).descFactorial k:ℕ)* z ^ (r - p* i - k)* t ^ (s+ i)):=by
 rw[expand_row p r s h hph,iterate_derivative_sum,eval_finsetSum]
 refine sum_congr rfl fun i _=> ?_
 rw[iterate_derivative_C_mul,iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_C,
  eval_mul,eval_natCast,eval_pow,eval_X]
 ring
end poly
def hgt(p S r s:ℕ):ℕ:=min (r/ p) (S - 1 - s)
abbrev mul_hgt_le(p S r s:ℕ):p* hgt p S r s≤ r:=
 (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat(K:Type*) [CommRing K] (R S p:ℕ):Matrix (Fin R×Fin S) (Fin R×Fin S) K:=
 fun a b=>
  if (a.2:ℕ)≤ b.2∧(b.2:ℕ) - a.2≤ hgt p S a.1 a.2∧(b.1:ℕ)+ p* ((b.2:ℕ) - a.2)= a.1
  then (-1) ^ ((b.2:ℕ) - a.2)* ((hgt p S a.1 a.2).choose ((b.2:ℕ) - a.2):K) else 0
abbrev Umat_diag(K:Type*) [CommRing K] (R S p:ℕ) (a:Fin R×Fin S):
  Umat K R S p a a= 1:=by
 simp[Umat]
abbrev Umat_low(K:Type*) [CommRing K] (R S p:ℕ) (hp:0< p) (a b:Fin R×Fin S)
  (hab:a≠ b) (hlt:¬(b.1< a.1)):Umat K R S p a b= 0:=by
 unfold Umat
 rw[if_neg]
 rintro⟨h1,-,h3⟩
 rcases Nat.eq_zero_or_pos ((b.2:ℕ) - a.2) with h0 | h0
 ·apply hab
  rw[h0,mul_zero,add_zero]at h3
  exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
 ·apply hlt
  have:0< p* ((b.2:ℕ) - a.2):=Nat.mul_pos hp h0
  show(b.1:ℕ)< a.1
  omega
variable (q R:ℕ)
noncomputable def Mtil(p:ℕ):Matrix (Row R) (Col q R) (OK (cq q)):=fun rs zk=>
 (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2:ℕ))*
   X ^ ((rs.1:ℕ) - p* hgt p (Sof R) rs.1 rs.2)*
   (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul(p:ℕ) (rs:Row R) (zk:Col q R) (y:Fin (Sof R)):
  ∑x:Fin R,Umat (OK (cq q)) R (Sof R) p rs (x,y)* M q R (x,y) zk=
   if (rs.2:ℕ)≤ y∧(y:ℕ) - rs.2≤ hgt p (Sof R) rs.1 rs.2 then
    (-1) ^ ((y:ℕ) - rs.2)* ((hgt p (Sof R) rs.1 rs.2).choose ((y:ℕ) - rs.2):OK (cq q))*
     ((((rs.1:ℕ) - p* ((y:ℕ) - rs.2)).descFactorial zk.2:ℕ)*
      node q R zk.1 ^ ((rs.1:ℕ) - p* ((y:ℕ) - rs.2) - zk.2)*
      star (node q R zk.1) ^ (y:ℕ))
   else 0:=by
 obtain⟨r,s⟩:=rs
 set h:=hgt p (Sof R) r s
 split_ifs with hc
 ·have hle:p* ((y:ℕ) - s)≤ r:=
   (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
  have hlt:(r:ℕ) - p* ((y:ℕ) - s)< R:=by omega
  rw[sum_eq_single ⟨(r:ℕ) - p* ((y:ℕ) - s),hlt⟩]
  ·rw[Umat,if_pos ⟨hc.1,hc.2,by simp only;omega⟩]
   rfl
  ·intro x _ hx
   rw[Umat,if_neg,zero_mul]
   rintro⟨-,-,h3⟩
   apply hx
   ext
   simp only at h3 ⊢
   omega
  ·simp
 ·refine sum_eq_zero fun x _=> ?_
  rw[Umat,if_neg (fun h'=> hc ⟨h'.1,h'.2.1⟩),zero_mul]
abbrev Umat_mul_M(p:ℕ):Umat (OK (cq q)) R (Sof R) p* M q R= Mtil q R p:=by
 refine Matrix.ext fun rs zk=> ?_
 obtain⟨r,s⟩:=rs
 set h:=hgt p (Sof R) r s with hh
 rw[Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
 simp_rw[sum_fst_Umat_mul q R p (r,s) zk]
 rw[Mtil,eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
 set F:ℕ → OK (cq q):=fun y=>
  if (s:ℕ)≤ y∧y - s≤ h then
   (-1) ^ (y - s)* (h.choose (y - s):OK (cq q))*
    ((((r:ℕ) - p* (y - s)).descFactorial zk.2:ℕ)*
     node q R zk.1 ^ ((r:ℕ) - p* (y - s) - zk.2)* star (node q R zk.1) ^ y)
  else 0 with hF
 have hS:(s:ℕ)+ (h+ 1)≤ Sof R:=by
  have:h≤ Sof R - 1 - s:=min_le_right _ _
  have:=s.isLt
  omega
 refine(Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
 have hsub:Ico (s:ℕ) (s+ (h+ 1))⊆ range (Sof R):=by
  intro y hy
  simp only[mem_Ico]at hy
  simp only[mem_range]
  omega
 rw[← sum_subset hsub]
 ·rw[sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i hi=> ?_
  have hi':i≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw[hF]
  simp only[Nat.add_sub_cancel_left,le_add_iff_nonneg_right,zero_le,true_and,hi',if_true]
 ·intro y _ hy
  simp only[mem_Ico,not_and,not_lt]at hy
  rw[hF]
  simp only
  rw[if_neg]
  rintro⟨h1,h2⟩
  have:=hy h1
  omega
abbrev minor_eq_det_Mtil{p:ℕ}(hp:0< p) (f:Row R → Col q R):
  minor q R f= ((Mtil q R p).submatrix id f).det:=by
 rw[minor,← Umat_mul_M q R p,det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
  (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor{p:ℕ}(hp:p.Prime) (hi:IsInert (cq q) p) (f:Row R → Col q R):
  (p:OK (cq q)) ^ (∑i:Row R,hgt p (Sof R) i.1 i.2)∣ minor q R f:=by
 classical
 rw[minor_eq_det_Mtil q R hp.pos]
 refine pow_sum_dvd_det _ _ (fun i:Row R=> hgt p (Sof R) i.1 i.2) fun i j=> ?_
 exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor{p:ℕ}(hp:p.Prime) (hi:IsInert (cq q) p)
  (f:Row R → Col q R):
  (p:ℤ) ^ (2*∑i:Row R,hgt p (Sof R) i.1 i.2)∣ QuadraticAlgebra.norm (minor q R f):=by
 obtain⟨y,hy⟩:=pow_dvd_minor q R hp hi f
 rw[hy,map_mul,map_pow,QuadraticAlgebra.norm_natCast,← pow_mul]
 exact dvd_mul_right _ _
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real(n:ℕ):2*∑j∈ range n,(j:ℝ)= n* ((n:ℝ) - 1):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  ring
abbrev two_mul_sum_min_ge(k S:ℕ):
  2* (S:ℝ)* k - (k:ℝ) ^ 2 - k≤ 2*∑j∈ range S,((min k j:ℕ):ℝ):=by
 rcases le_total S k with hSk | hkS
 ·have:∑j∈ range S,((min k j:ℕ):ℝ)=∑j∈ range S,(j:ℝ):=
   sum_congr rfl fun j hj=> by
    rw[min_eq_right (by have:=mem_range.mp hj;omega)]
  rw[this,two_mul_sum_range_id_real]
  have:(S:ℝ)≤ k:=by exact_mod_cast hSk
  nlinarith
 ·rw[← sum_range_add_sum_Ico _ hkS]
  have h1:∑j∈ range k,((min k j:ℕ):ℝ)=∑j∈ range k,(j:ℝ):=
   sum_congr rfl fun j hj=> by
    rw[min_eq_right (by have:=mem_range.mp hj;omega)]
  have h2:∑j∈ Ico k S,((min k j:ℕ):ℝ)=∑j∈ Ico k S,(k:ℝ):=
   sum_congr rfl fun j hj=> by
    rw[min_eq_left (mem_Ico.mp hj).1]
  rw[h1,h2,mul_add,two_mul_sum_range_id_real,sum_const,Nat.card_Ico,nsmul_eq_mul,
   Nat.cast_sub hkS]
  ring_nf
  exact le_refl _
abbrev floor_sum_ge(p:ℕ) (hp:0< p) (R:ℕ):
  (R:ℝ)* ((R:ℝ) - p)≤ 2* p*∑r∈ range R,((r/ p:ℕ):ℝ):=by
 induction R using Nat.strong_induction_on with
 | _ R ih=>
  rcases lt_or_ge R p with hRp | hRp
  ·have h0:0≤∑r∈ range R,((r/ p:ℕ):ℝ):=sum_nonneg fun _ _=> Nat.cast_nonneg _
   have:((R:ℝ) - p)< 0:=by
    have:(R:ℝ)< p:=by exact_mod_cast hRp
    linarith
   have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg _
   have hp0:(0:ℝ)≤ p:=Nat.cast_nonneg _
   nlinarith
  ·obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le hRp
   have hm:m< p+ m:=by omega
   have ihm:=ih m hm
   rw[sum_range_add]
   have hzero:∑x∈ range p,((x/ p:ℕ):ℝ)= 0:=
    sum_eq_zero fun x hx=> by rw[Nat.div_eq_of_lt (mem_range.mp hx),Nat.cast_zero]
   have hstep:∀x:ℕ,(((p+ x)/ p:ℕ):ℝ)= ((x/ p:ℕ):ℝ)+ 1:=fun x=> by
    rw[add_comm p x,Nat.add_div_right x hp,Nat.cast_add,Nat.cast_one]
   rw[hzero,sum_congr rfl fun x _=> hstep x,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,Nat.cast_add]
   nlinarith
abbrev sum_range_sq_le(R:ℕ):∑r∈ range R,((r:ℝ)) ^ 2≤ (R:ℝ) ^ 3/ 3:=by
 induction R with
 | zero=> simp
 | succ R ih=>
  rw[sum_range_succ]
  push_cast
  have:(0:ℝ)≤ R:=Nat.cast_nonneg _
  nlinarith
abbrev sum_range_le(R:ℕ):∑r∈ range R,(r:ℝ)≤ (R:ℝ) ^ 2/ 2:=by
 induction R with
 | zero=> simp
 | succ R ih=>
  rw[sum_range_succ]
  push_cast
  have:(0:ℝ)≤ R:=Nat.cast_nonneg _
  nlinarith
abbrev two_mul_sum_hgt_ge(p R S:ℕ) (hp:0< p):
  (S:ℝ)* R* (R - p)/ p - (R:ℝ) ^ 3/ (3* p ^ 2) - (R:ℝ) ^ 2/ (2* p)≤
   2*∑i:Fin R×Fin S,(hgt p S i.1 i.2:ℝ):=by
 have hp':(0:ℝ)< p:=by exact_mod_cast hp
 have hrow:∀r:Fin R,∑s:Fin S,(hgt p S r s:ℝ)=
   ((∑j∈ range S,min ((r:ℕ)/ p) j:ℕ):ℝ):=by
  intro r
  rw[← Nat.cast_sum]
  congr 1
  rw[Fin.sum_univ_eq_sum_range (fun s=> hgt p S r s) S]
  exact sum_range_reflect (fun j=> min ((r:ℕ)/ p) j) S
 have hper:∀r:ℕ,2* (S:ℝ)* ((r/ p:ℕ):ℝ) - ((r:ℝ)/ p) ^ 2 - (r:ℝ)/ p≤
   2* ((∑j∈ range S,min (r/ p) j:ℕ):ℝ):=by
  intro r
  have hk0:(0:ℝ)≤ ((r/ p:ℕ):ℝ):=Nat.cast_nonneg _
  have hk:((r/ p:ℕ):ℝ)≤ (r:ℝ)/ p:=Nat.cast_div_le
  generalize r/ p= k at hk hk0 ⊢
  have h1:=two_mul_sum_min_ge k S
  rw[Nat.cast_sum]
  nlinarith
 rw[Fintype.sum_prod_type]
 simp_rw[hrow]
 rw[Fin.sum_univ_eq_sum_range (fun r=> ((∑j∈ range S,min (r/ p) j:ℕ):ℝ)) R]
 have hfl:(R:ℝ)* (R - p)≤ 2* p*∑r∈ range R,((r/ p:ℕ):ℝ):=
  floor_sum_ge p hp R
 have hsum:=sum_le_sum fun r (_:r∈ range R)=> hper r
 rw[← mul_sum]at hsum
 have e1:∑r∈ range R,(2* (S:ℝ)* ((r/ p:ℕ):ℝ) - ((r:ℝ)/ p) ^ 2 - (r:ℝ)/ p)=
   2* S*∑r∈ range R,((r/ p:ℕ):ℝ) - (∑r∈ range R,(r:ℝ) ^ 2)/ p ^ 2 -
    (∑r∈ range R,(r:ℝ))/ p:=by
  rw[sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_div,sum_div]
  simp only[div_pow]
 rw[e1]at hsum
 have a1:(S:ℝ)* R* (R - p)/ p≤ 2* S*∑r∈ range R,((r/ p:ℕ):ℝ):=by
  rw[div_le_iff₀ hp']
  have:(0:ℝ)≤ S:=Nat.cast_nonneg _
  nlinarith
 have a2:(∑r∈ range R,(r:ℝ) ^ 2)/ p ^ 2≤ (R:ℝ) ^ 3/ (3* p ^ 2):=by
  rw[show(R:ℝ) ^ 3/ (3* p ^ 2)= (R:ℝ) ^ 3/ 3/ p ^ 2 by ring]
  exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
 have a3:(∑r∈ range R,(r:ℝ))/ p≤ (R:ℝ) ^ 2/ (2* p):=by
  rw[show(R:ℝ) ^ 2/ (2* p)= (R:ℝ) ^ 2/ 2/ p by ring]
  exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
 linarith
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq:log 4= 2* log 2:=by
 rw[show(4:ℝ)= 2 ^ 2 by norm_num,Real.log_pow]
 norm_num
abbrev log_four_lt_three_halves:log 4< 3/ 2:=by
 rw[log_four_eq]
 linarith[log_two_lt_d9]
abbrev log_three_lt:log 3< 5/ 3* log 2:=by
 have h:log ((3:ℝ) ^ 3)< log ((2:ℝ) ^ 5):=
  Real.log_lt_log (by norm_num) (by norm_num)
 rw[Real.log_pow,Real.log_pow]at h
 push_cast at h
 linarith
abbrev log_five_lt:log 5< 7/ 3* log 2:=by
 have h:log ((5:ℝ) ^ 3)< log ((2:ℝ) ^ 7):=
  Real.log_lt_log (by norm_num) (by norm_num)
 rw[Real.log_pow,Real.log_pow]at h
 push_cast at h
 linarith
abbrev three_halves_lt_log_seven:3/ 2< log 7:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)]
 have h3:exp 3< 49:=by
  have he:exp 3= exp 1 ^ 3:=by
   rw[← Real.exp_nat_mul]
   norm_num
  rw[he]
  have h1:=exp_one_lt_d9
  have h0:=(exp_pos 1).le
  calc exp 1 ^ 3< (2.7182818286:ℝ) ^ 3:=by gcongr
    _< 49:=by norm_num
 have hsq:exp (3/ 2) ^ 2= exp 3:=by
  rw[← Real.exp_nat_mul]
  norm_num
 nlinarith[exp_pos (3/ 2)]
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul{x:ℝ}(hx:0< x):Chebyshev.theta x< 3/ 2* x:=
 (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
  (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta{s:Finset ℕ} {n:ℕ}(hs:s⊆ Nat.primesLE n):
  ∑p∈ s,log (p:ℝ)≤ Chebyshev.theta n:=by
 rw[Chebyshev.theta_eq_sum_primesLE_log]
 exact sum_le_sum_of_subset_of_nonneg hs fun p _ _=> log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul{s:Finset ℕ} {n:ℕ}(hs:s⊆ Nat.primesLE n)
  (hn:0< n):∑p∈ s,log (p:ℝ)< 3/ 2* n:=
 (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound:ℝ:=
 log 2/ 4+ log 3/ 9+ log 5/ 25+ (log 5+ 1)/ 10
abbrev sumLogDivSqBound_lt:sumLogDivSqBound< 2/ 3:=by
 unfold sumLogDivSqBound
 linarith[log_three_lt,log_five_lt,log_two_lt_d9]
abbrev two_mul_log_div_sq_le{n:ℝ}(hn:7≤ n):
  2* (log n/ n ^ 2)≤ (log (n - 2)+ 1)/ (n - 2) - (log n+ 1)/ n:=by
 have ha:0< n - 2:=by linarith
 have hn0:0< n:=by linarith
 have h1:(n - 2)* log n - 2≤ (n - 2)* log (n - 2):=by
  have h:=Real.log_le_sub_one_of_pos (div_pos hn0 ha)
  rw[Real.log_div hn0.ne' ha.ne']at h
  have h':n/ (n - 2) - 1= 2/ (n - 2):=by field_simp;ring
  rw[h']at h
  have h'':=mul_le_mul_of_nonneg_left h ha.le
  rw[mul_div_cancel₀ _ ha.ne']at h''
  nlinarith
 have hl:3/ 2≤ log n:=
  (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
 have h2:n≤ (n - 2)* log n:=by nlinarith
 have key:(n - 2)* ((n - 2)* (2* log n+ (log n+ 1)* n))≤
   (n - 2)* ((log (n - 2)+ 1)* n ^ 2):=by
  nlinarith[mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
 have key':(n - 2)* (2* log n+ (log n+ 1)* n)≤ (log (n - 2)+ 1)* n ^ 2:=
  le_of_mul_le_mul_left key ha
 have hq:(2* log n+ (log n+ 1)* n)/ n ^ 2≤ (log (n - 2)+ 1)/ (n - 2):=by
  rw[div_le_div_iff₀ (by positivity) ha]
  linarith
 have he:(2* log n+ (log n+ 1)* n)/ n ^ 2= 2* (log n/ n ^ 2)+ (log n+ 1)/ n:=by
  field_simp
 linarith
abbrev sum_odd_tail_le(K:ℕ):
  ∑k∈ range K,log ((2* k+ 7:ℕ):ℝ)/ ((2* k+ 7:ℕ):ℝ) ^ 2≤
   (log 5+ 1)/ 10:=by
 set G:ℕ → ℝ:=fun k=> (log ((2* k+ 5:ℕ):ℝ)+ 1)/ ((2* k+ 5:ℕ):ℝ) with hG
 have hstep:∀k,2* (log ((2* k+ 7:ℕ):ℝ)/ ((2* k+ 7:ℕ):ℝ) ^ 2)≤
   G k - G (k+ 1):=by
  intro k
  have h7:(7:ℝ)≤ ((2* k+ 7:ℕ):ℝ):=by push_cast;linarith[k.cast_nonneg (α:=ℝ)]
  have h:=two_mul_log_div_sq_le h7
  have e1:((2* k+ 7:ℕ):ℝ) - 2= ((2* k+ 5:ℕ):ℝ):=by push_cast;ring
  have e2:((2* (k+ 1)+ 5:ℕ):ℝ)= ((2* k+ 7:ℕ):ℝ):=by push_cast;ring
  rw[e1]at h
  simp only[hG,e2]
  exact h
 have htel:=Finset.sum_range_sub' G K
 have hGK:0≤ G K:=by
  simp only[hG]
  have:(1:ℝ)≤ ((2* K+ 5:ℕ):ℝ):=by push_cast;linarith[K.cast_nonneg (α:=ℝ)]
  exact div_nonneg (by linarith[Real.log_nonneg this]) (by linarith)
 have hG0:G 0= (log 5+ 1)/ 5:=by norm_num[hG]
 have hsum:=Finset.sum_le_sum fun k (_:k∈ range K)=> hstep k
 rw[← Finset.mul_sum,htel,hG0]at hsum
 linarith
abbrev sum_log_div_sq_le{s:Finset ℕ}(hs:∀p∈ s,p.Prime):
  ∑p∈ s,log (p:ℝ)/ (p:ℝ) ^ 2≤ sumLogDivSqBound:=by
 set f:ℕ → ℝ:=fun p=> log (p:ℝ)/ (p:ℝ) ^ 2 with hf
 have hf0:∀p,0≤ f p:=fun p=> div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
 set K:=s.sup id+ 1
 set img:=(range K).image (fun k=> 2* k+ 7)
 have hsub:s⊆ {2,3,5}∪ img:=by
  intro p hp
  have hpp:=hs p hp
  have hle:p≤ s.sup id:=Finset.le_sup (f:=id) hp
  rcases hpp.eq_two_or_odd' with h2 | hodd
  ·simp[h2]
  ·by_cases h35:p= 3∨p= 5
   ·rcases h35 with h | h<;> simp[h]
   ·have h7:7≤ p:=by
     have h2le:=hpp.two_le
     obtain⟨j,hj⟩:=hodd
     push Not at h35
     have h4:p≠ 4:=by omega
     have h6:p≠ 6:=by omega
     omega
    apply Finset.mem_union_right
    simp only[img,Finset.mem_image,Finset.mem_range]
    obtain⟨j,hj⟩:=hodd
    refine⟨(p - 7)/ 2,by omega,by omega⟩
 have hdisj:Disjoint ({2,3,5}:Finset ℕ) img:=by
  rw[Finset.disjoint_left]
  intro a ha hb
  simp only[img,Finset.mem_image]at hb
  obtain⟨k,_,rfl⟩:=hb
  simp at ha
 have hinj:Set.InjOn (fun k=> 2* k+ 7) (range K:Set ℕ):=by
  intro a _ b _ h
  simp only at h
  omega
 calc∑p∈ s,f p≤∑p∈ {2,3,5}∪ img,f p:=
       sum_le_sum_of_subset_of_nonneg hsub fun p _ _=> hf0 p
   _=∑p∈ ({2,3,5}:Finset ℕ),f p+∑p∈ img,f p:=sum_union hdisj
   _= (log 2/ 4+ log 3/ 9+ log 5/ 25)+
         ∑k∈ range K,log ((2* k+ 7:ℕ):ℝ)/ ((2* k+ 7:ℕ):ℝ) ^ 2:=by
       rw[sum_image hinj]
       simp only[hf]
       norm_num
       ring
   _≤ (log 2/ 4+ log 3/ 9+ log 5/ 25)+ (log 5+ 1)/ 10:=by
       linarith[sum_odd_tail_le K]
   _= sumLogDivSqBound:=by unfold sumLogDivSqBound;ring
abbrev sum_log_div_sq_lt_two_thirds{s:Finset ℕ}(hs:∀p∈ s,p.Prime):
  ∑p∈ s,log (p:ℝ)/ (p:ℝ) ^ 2< 2/ 3:=
 (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
abbrev summable_log_div_sq:
  Summable fun p:Nat.Primes=> log ((p:ℕ):ℝ)/ ((p:ℕ):ℝ) ^ 2:=by
 refine summable_of_sum_le (c:=sumLogDivSqBound)
  (fun p=> div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u=> ?_
 have h:=sum_log_div_sq_le (s:=u.map (Function.Embedding.subtype _))
  (by intro p hp;obtain⟨q,_,rfl⟩:=Finset.mem_map.mp hp;exact q.2)
 exact(Finset.sum_map u (Function.Embedding.subtype _)
  fun p:ℕ=> log (p:ℝ)/ (p:ℝ) ^ 2).symm.trans_le h
abbrev tsum_log_div_sq_lt_two_thirds:
  ∑' p:Nat.Primes,log ((p:ℕ):ℝ)/ ((p:ℕ):ℝ) ^ 2< 2/ 3:=by
 refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
 refine tsum_le_of_sum_le' ?_ fun u=> ?_
 ·unfold sumLogDivSqBound
  have h2:=Real.log_nonneg (show(1:ℝ)≤ 2 by norm_num)
  have h3:=Real.log_nonneg (show(1:ℝ)≤ 3 by norm_num)
  have h5:=Real.log_nonneg (show(1:ℝ)≤ 5 by norm_num)
  positivity
 ·have h:=sum_log_div_sq_le (s:=u.map (Function.Embedding.subtype _))
   (by intro p hp;obtain⟨q,_,rfl⟩:=Finset.mem_map.mp hp;exact q.2)
  exact(Finset.sum_map u (Function.Embedding.subtype _)
  fun p:ℕ=> log (p:ℝ)/ (p:ℝ) ^ 2).symm.trans_le h
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero{c:ℕ}(hc:1≤ c) {z:OK c}(hz:z≠ 0):
  0< QuadraticAlgebra.norm z:=by
 rw[QuadraticAlgebra.norm_def]
 have hc':(1:ℤ)≤ c:=by exact_mod_cast hc
 rcases eq_or_ne z.im 0 with him | him
 ·have hre:z.re≠ 0:=by
   intro hre
   exact hz (QuadraticAlgebra.ext hre him)
  rw[him]
  simp only[mul_zero,sub_zero,add_zero]
  exact mul_self_pos.mpr hre
 ·have h1:0< z.im* z.im:=mul_self_pos.mpr him
  have hcpos:(0:ℤ)< c:=by omega
  nlinarith only[mul_pos hcpos h1,sq_nonneg z.re]
variable (q R:ℕ)
abbrev divisibility_of_subset(hq:AnalyticSetting q) (hq4:q ^ 4< R)
  (f:Row R → Col q R) (hf:minor q R f≠ 0) (P:Finset ℕ) (hPR:P⊆ Nat.primesLE R)
  (hPi:∀p∈ P,IsInert (cq q) p):
  (∑p∈ P,Real.log p/ p) - (∑p∈ P,Real.log p/ p)/ (2* Sof R) - 79/ 18≤
   Real.log (Delta q R f)/ ((R:ℝ) ^ 2* Sof R):=by
 classical
 have hPp:∀p∈ P,p.Prime:=fun p hp=> Nat.prime_of_mem_primesLE (hPR hp)
 have hR:144≤ R:=by
  have h1:32768≤ q:=hq.large
  have:144≤ q ^ 4:=le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
  omega
 have hS0:0< Sof R:=by unfold Sof;omega
 have hS13:R≤ 13* Sof R:=by unfold Sof;omega
 set S:=Sof R with hSdef
 set H:ℕ → ℕ:=fun p=>∑i:Row R,hgt p (Sof R) i.1 i.2 with hH
 set N:=QuadraticAlgebra.norm (minor q R f) with hN
 have hc:1≤ cq q:=by unfold cq;have:=hq.large;omega
 have hNpos:0< N:=norm_pos_of_ne_zero hc hf
 have hdvd:∏p∈ P,(p:ℤ) ^ (2* H p)∣ N:=by
  refine Finset.prod_dvd_of_coprime ?_ fun p hp=> pow_two_mul_dvd_norm_minor q R (hPp p hp)
   (hPi p hp) f
  intro p hp p' hp' hne
  exact(Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
 have hle:∏p∈ P,(p:ℤ) ^ (2* H p)≤ N:=Int.le_of_dvd hNpos hdvd
 have hpow:∀p∈ P,(0:ℝ)< (p:ℝ) ^ (2* H p):=fun p hp=>
  pow_pos (by exact_mod_cast (hPp p hp).pos) _
 have hlog:∑p∈ P,2* (H p:ℝ)* Real.log p≤ Real.log (Delta q R f):=by
  have e:∑p∈ P,2* (H p:ℝ)* Real.log p= Real.log (∏p∈ P,(p:ℝ) ^ (2* H p)):=by
   rw[Real.log_prod (fun p hp=> (hpow p hp).ne')]
   refine sum_congr rfl fun p _=> ?_
   rw[Real.log_pow]
   push_cast
   ring
  rw[e,Delta]
  refine Real.log_le_log (prod_pos hpow) ?_
  rw[← hN]
  exact_mod_cast hle
 have hR0:(0:ℝ)< R:=by exact_mod_cast (show 0< R by omega)
 have hSr:(0:ℝ)< S:=by exact_mod_cast hS0
 have hterm:∀p∈ P,
   (S:ℝ)* R ^ 2* (Real.log p/ p) - S* R* Real.log p - (R:ℝ) ^ 3/ 3* (Real.log p/ p ^ 2)
    - (R:ℝ) ^ 2/ 2* (Real.log p/ p)≤ 2* (H p:ℝ)* Real.log p:=by
  intro p hp
  have hp0:(0:ℝ)< p:=by exact_mod_cast (hPp p hp).pos
  have hlogp:0≤ Real.log p:=Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
  have h13:=two_mul_sum_hgt_ge p R S (hPp p hp).pos
  have hHc:(H p:ℝ)=∑i:Fin R×Fin S,(hgt p S i.1 i.2:ℝ):=by
   rw[hH]
   push_cast
   rfl
  rw[← hHc]at h13
  have e:(S:ℝ)* R ^ 2* (Real.log p/ p) - S* R* Real.log p -
    (R:ℝ) ^ 3/ 3* (Real.log p/ p ^ 2) - (R:ℝ) ^ 2/ 2* (Real.log p/ p)=
    ((S:ℝ)* R* (R - p)/ p - (R:ℝ) ^ 3/ (3* p ^ 2) - (R:ℝ) ^ 2/ (2* p))*
     Real.log p:=by
   field_simp
  rw[e]
  exact mul_le_mul_of_nonneg_right h13 hlogp
 have hsum:=sum_le_sum hterm
 rw[sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
  ← mul_sum]at hsum
 have hθ:∑p∈ P,Real.log p< 3/ 2* R:=
  A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
 have hB:∑p∈ P,Real.log p/ (p:ℝ) ^ 2< 2/ 3:=
  A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
 have hI:0≤∑p∈ P,Real.log p/ p:=sum_nonneg fun p hp=>
  div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
 set I:=∑p∈ P,Real.log p/ p
 set θ:=∑p∈ P,Real.log p
 set B:=∑p∈ P,Real.log p/ (p:ℝ) ^ 2
 have t1:(S:ℝ)* R* θ≤ S* R* (3/ 2* R):=
  mul_le_mul_of_nonneg_left hθ.le (by positivity)
 have t2:(R:ℝ) ^ 3/ 3* B≤ (R:ℝ) ^ 3/ 3* (2/ 3):=
  mul_le_mul_of_nonneg_left hB.le (by positivity)
 have t3:(R:ℝ) ^ 3≤ (R:ℝ) ^ 2* (13* S):=by
  rw[pow_succ]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
 rw[le_div_iff₀ (by positivity)]
 have e:(I - I/ (2* S) - 79/ 18)* ((R:ℝ) ^ 2* S)=
   S* R ^ 2* I - (R:ℝ) ^ 2/ 2* I - 79/ 18* R ^ 2* S:=by
  field_simp
 rw[e]
 nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound:DivisibilityBound:=by
 classical
 intro q R hq _ _ hq4 _ f hf
 unfold Iinert
 exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
  fun p hp=> (mem_filter.mp hp).2
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
abbrev log_factorial_eq_sum(m:ℕ):
  log ((m !:ℕ):ℝ)=∑p∈ primesLE m,((m !).factorization p:ℝ)* log (p:ℝ):=by
 rw[Real.log_nat_eq_sum_factorization]
 refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _=> by simp)
 intro p hp
 rw[Nat.support_factorization,Nat.mem_primeFactors]at hp
 exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1,hp.1⟩
abbrev factorization_factorial_mul_le{p:ℕ}(hp:p.Prime) (m:ℕ):
  (p - 1)* (m !).factorization p≤ m:=by
 have:=Fact.mk hp
 rw[Nat.factorization_def _ hp,sub_one_mul_padicValNat_factorial]
 exact Nat.sub_le _ _
abbrev div_le_factorization_factorial{p:ℕ}(hp:p.Prime) (m:ℕ):
  m/ p≤ (m !).factorization p:=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·simp
 have hb:Nat.log p m< m+ 1:=Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
 rw[Nat.factorization_factorial hp hb]
 have h1:1∈ Ico 1 (m+ 1):=by simp;omega
 have:=Finset.single_le_sum (f:=fun i=> m/ p ^ i) (fun _ _=> Nat.zero_le _) h1
 simpa using this
abbrev factorization_factorial_mul_log_le{p:ℕ}(hp:p.Prime) (m:ℕ):
  ((m !).factorization p:ℝ)* log (p:ℝ)≤
   m* (log (p:ℝ)/ p)+ 2* m* (log (p:ℝ)/ (p:ℝ) ^ 2):=by
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have hp1:(0:ℝ)< (p:ℝ) - 1:=by linarith
 have hl:0≤ log (p:ℝ):=log_natCast_nonneg p
 have hv:((p:ℝ) - 1)* ((m !).factorization p:ℝ)≤ m:=by
  have:=(Nat.cast_le (α:=ℝ)).mpr (factorization_factorial_mul_le hp m)
  rwa[Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]at this
 have hdiv:((m !).factorization p:ℝ)≤ m/ ((p:ℝ) - 1):=by
  rw[le_div_iff₀ hp1];linarith
 have hfrac:(m:ℝ)/ ((p:ℝ) - 1)≤ m/ p+ 2* m/ (p:ℝ) ^ 2:=by
  have hm:(0:ℝ)≤ m:=m.cast_nonneg
  have hp0:(0:ℝ)< p:=by linarith
  rw[div_add_div _ _ hp0.ne' (by positivity),div_le_div_iff₀ hp1 (by positivity)]
  nlinarith[mul_nonneg hm (sub_nonneg.mpr hp2),mul_nonneg (mul_nonneg hm hp0.le)
   (sub_nonneg.mpr hp2)]
 calc((m !).factorization p:ℝ)* log (p:ℝ)≤ (m/ p+ 2* m/ (p:ℝ) ^ 2)* log p:=
       mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
   _= m* (log (p:ℝ)/ p)+ 2* m* (log (p:ℝ)/ (p:ℝ) ^ 2):=by ring
abbrev mul_log_div_sub_le{p:ℕ}(hp:p.Prime) (m:ℕ):
  m* (log (p:ℝ)/ p) - log (p:ℝ)≤ ((m !).factorization p:ℝ)* log (p:ℝ):=by
 have hp0:(0:ℝ)< p:=by exact_mod_cast hp.pos
 have hl:0≤ log (p:ℝ):=log_natCast_nonneg p
 have hfl:(m:ℝ)/ p - 1≤ ((m/ p:ℕ):ℝ):=by
  rw[← Nat.floor_div_eq_div (K:=ℝ)]
  exact(Nat.sub_one_lt_floor _).le
 have hv:(m:ℝ)/ p - 1≤ ((m !).factorization p:ℝ):=
  hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
 calc m* (log (p:ℝ)/ p) - log (p:ℝ)= ((m:ℝ)/ p - 1)* log p:=by ring
   _≤ ((m !).factorization p:ℝ)* log (p:ℝ):=mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial(m:ℕ):
  (m:ℝ)* log m - m≤ log ((m !:ℕ):ℝ):=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·simp
 have hm0:(0:ℝ)< m:=by exact_mod_cast hm
 have hf0:(0:ℝ)< (m !:ℕ):=by exact_mod_cast m.factorial_pos
 have h:=Real.pow_div_factorial_le_exp (m:ℝ) hm0.le m
 have h':=Real.log_le_log (by positivity) h
 rw[Real.log_exp,Real.log_div (by positivity) hf0.ne',Real.log_pow]at h'
 linarith
abbrev log_factorial_le_mul_log(m:ℕ):log ((m !:ℕ):ℝ)≤ m* log m:=by
 have hf0:(0:ℝ)< (m !:ℕ):=by exact_mod_cast m.factorial_pos
 have h:((m !:ℕ):ℝ)≤ (m:ℝ) ^ m:=by exact_mod_cast Nat.factorial_le_pow m
 have:=Real.log_le_log hf0 h
 rwa[Real.log_pow]at this
abbrev log_sub_lt_sum_log_div{m:ℕ}(hm:1≤ m):
  log (m:ℝ) - 7/ 3<∑p∈ primesLE m,log (p:ℝ)/ p:=by
 have hm0:(0:ℝ)< m:=by exact_mod_cast hm
 have hB:=sum_log_div_sq_lt_two_thirds (s:=primesLE m) fun p hp=> prime_of_mem_primesLE hp
 have hsum:log ((m !:ℕ):ℝ)≤
   m*∑p∈ primesLE m,log (p:ℝ)/ p+
    2* m*∑p∈ primesLE m,log (p:ℝ)/ (p:ℝ) ^ 2:=by
  rw[log_factorial_eq_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p hp=>
   factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
 have hlow:=mul_log_sub_le_log_factorial m
 have:(m:ℝ)* (log m - 7/ 3)< m*∑p∈ primesLE m,log (p:ℝ)/ p:=by
  nlinarith
 exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add{m:ℕ}(hm:1≤ m):
  ∑p∈ primesLE m,log (p:ℝ)/ p< log (m:ℝ)+ 3/ 2:=by
 have hm0:(0:ℝ)< m:=by exact_mod_cast hm
 have hθ:=sum_log_lt_three_halves_mul (s:=primesLE m) (n:=m) (subset_refl _) hm
 have hsum:m*∑p∈ primesLE m,log (p:ℝ)/ p -∑p∈ primesLE m,log (p:ℝ)≤
   log ((m !:ℕ):ℝ):=by
  rw[log_factorial_eq_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun p hp=> mul_log_div_sub_le (prime_of_mem_primesLE hp) m
 have hup:=log_factorial_le_mul_log m
 have:(m:ℝ)*∑p∈ primesLE m,log (p:ℝ)/ p< m* (log m+ 3/ 2):=by
  nlinarith
 exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_Ioc_eq_sub{m n:ℕ}(hmn:m≤ n):
  ∑p∈ (Ioc m n).filter Nat.Prime,log (p:ℝ)/ p=
   ∑p∈ primesLE n,log (p:ℝ)/ p -∑p∈ primesLE m,log (p:ℝ)/ p:=by
 rw[eq_sub_iff_add_eq,← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p=> m< p)]
 congr 2
 ·ext p
  by_cases hp:p.Prime<;> simp only[mem_filter,mem_Ioc,mem_primesLE,hp,and_true,
   and_false,false_and]
  omega
 ·ext p
  by_cases hp:p.Prime<;> simp only[mem_filter,mem_primesLE,not_lt,hp,and_true,
   and_false,false_and]
  omega
abbrev log_sub_log_sub_lt_sum_Ioc{m n:ℕ}(hm:1≤ m) (hmn:m≤ n):
  log (n:ℝ) - log (m:ℝ) - 23/ 6<∑p∈ (Ioc m n).filter Nat.Prime,log (p:ℝ)/ p:=by
 rw[sum_Ioc_eq_sub hmn]
 linarith[log_sub_lt_sum_log_div (hm.trans hmn),sum_log_div_lt_log_add hm]
abbrev sum_log_div_lt_log_add_of_subset{s:Finset ℕ} {n:ℕ}(hs:s⊆ primesLE n)
  (hn:1≤ n):∑p∈ s,log (p:ℝ)/ p< log (n:ℝ)+ 3/ 2:=
 (sum_le_sum_of_subset_of_nonneg hs fun p _ _=>
  div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)
end A004432Det.Primes
end
section
namespace A004432Det.Primes
abbrev lemmaTwoTheta:A004432Det.LemmaTwoTheta:=fun _ hx=>
 theta_lt_three_halves_mul (by linarith)
abbrev lemmaTwoA:A004432Det.LemmaTwoA:=fun _ hm=>
 ⟨log_sub_lt_sum_log_div (by omega),sum_log_div_lt_log_add (by omega)⟩
abbrev lemmaTwoB:A004432Det.LemmaTwoB:=
 ⟨summable_log_div_sq,tsum_log_div_sq_lt_two_thirds⟩
end A004432Det.Primes
end
namespace A004432Det
abbrev inert_weight_bound{n R:ℕ}(hn:8192≤ n) (hR:R.Prime)
  (hi:IsInert n R) (hlo:(4*n)^4< R) (hhi:R≤ (4*n)^5):
  Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18≤
   9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R:=by
 have hq:AnalyticSetting (4*n):=⟨by omega,dvd_mul_right _ _⟩
 have he:IsInert (cq (4*n)) R:=by simpa[cq] using hi
 obtain⟨f,hf⟩:=nonvanishing _ _ hq hR he hlo hhi
 exact(divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432DetComparison
open Real
private abbrev density_mul{m s t:ℝ}(hs:0< s)
  (h:64* m* t≤ s):m/ s* t≤ 1/ 64:=by
 rw[div_mul_eq_mul_div,div_le_iff₀ hs]
 linarith
abbrev split_weight_four_five{m s t a:ℝ}(hm:0≤ m) (hs:0< s)
  (ht:0≤ t) (ha:s≤ a) (h:64* m* t≤ s):
  2*m*(4*t/a)+ (5*m/s)*(4*t+ ((5*t)^2 - (4*t)^2)/2)≤
   1+ 20/64+ (45/128)*t:=by
 have ha0:=hs.trans_le ha
 have hfirst:2*m*(4*t/a)≤ 1:=by
  rw[show 2*m*(4*t/a)= (8*m*t)/a by ring,div_le_one ha0]
  nlinarith only[h,ha,mul_nonneg hm ht]
 have hK:=density_mul hs h
 have hK₂:=mul_le_mul_of_nonneg_right hK ht
 calc
   _= 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)):=by ring
   _≤ 1+(20*(1/64)+(45/2)*((1/64)*t)):=add_le_add hfirst
     (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
       (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
   _= _:=by ring
abbrev split_weight_critical{m s t y l:ℝ}(hm:0≤ m) (hs:0< s)
  (hy₀:0≤ y) (hy:y≤ 5*t) (hl:l≤ t/2) (h:64*m*t≤ s):
  2*m*(l/(s/2))+ (5*m/s)*(l+ (y^2 - l^2)/2)≤ (25/128)*y+ 9/128:=by
 have hK:=density_mul hs h
 have hK₀:=div_nonneg hm hs.le
 have hKl:=mul_le_mul_of_nonneg_left hl hK₀
 have hKy:=mul_le_mul_of_nonneg_left hy hK₀
 have hKyy:=mul_le_mul_of_nonneg_right hKy hy₀
 have hKty:=mul_le_mul_of_nonneg_right hK hy₀
 have hKll:=mul_nonneg hK₀ (sq_nonneg l)
 have hL:m/s*l≤ 1/128:=calc
  _≤ m/s*(t/2):=hKl
  _= (m/s*t)/2:=by ring
  _≤ (1/64)/2:=div_le_div_of_nonneg_right hK (by norm_num)
  _= _:=by norm_num
 have hY:m/s*y*y≤ (5/64)*y:=calc
  _≤ m/s*(5*t)*y:=hKyy
  _= 5*(m/s*t*y):=by ring
  _≤ 5*((1/64)*y):=mul_le_mul_of_nonneg_left hKty (by norm_num)
  _= _:=by ring
 rw[show 2*m*(l/(s/2))= 4*(m/s)*l by field_simp[hs.ne']<;> ring]
 calc
   _= 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2):=by ring
   _≤ 9*(m/s*l)+(5/2)*(m/s*y*y):=sub_le_self _ (mul_nonneg (by norm_num) hKll)
   _≤ 9*(1/128)+(5/2)*((5/64)*y):=
     add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
       (mul_le_mul_of_nonneg_left hY (by norm_num))
   _= _:=by ring
abbrev determinant_errors{R S I:ℝ}(hR:1024≤ R) (hS:R≤ 16*S)
  (hI:I≤ Real.log R+ 3/2):
  I/(2*S)+ 6*Real.log R/R≤ 1:=by
 have hR₀:0< R:=by linarith
 have hS₀:0< 2*S:=by linarith
 have hlog:0≤ Real.log R:=Real.log_nonneg (by linarith)
 have hs₀:=Real.sqrt_pos.mpr hR₀
 have hsq:=Real.sq_sqrt hR₀.le
 have hs:32≤ Real.sqrt R:=Real.le_sqrt_of_sq_le (by norm_num;exact hR)
 have hy:Real.log R≤ 2*Real.sqrt R:=by
  have hlog':=Real.log_le_sub_one_of_pos hs₀
  rw[Real.log_sqrt hR₀.le]at hlog'
  linarith
 have hfrac:I/(2*S)≤ (8*(Real.log R+ 3/2))/R:=by
  rw[div_le_div_iff₀ hS₀ hR₀]
  have hr:=mul_le_mul_of_nonneg_right hI hR₀.le
  have hr':=mul_le_mul_of_nonneg_left hS (by linarith:0≤ Real.log R+ 3/2)
  nlinarith only[hr,hr']
 calc
   I/(2*S)+ 6*Real.log R/R≤ (8*(Real.log R+ 3/2))/R+ 6*Real.log R/R:=
     add_le_add_left hfrac _
   _≤ 1:=by
     rw[← add_div,div_le_one hR₀]
     have hr:=mul_le_mul_of_nonneg_right hs hs₀.le
     nlinarith only[hy,hs,hsq,hr]
abbrev conductor_log{n:ℕ}(hn:2^30≤ n):22≤ Real.log (4*(n:ℝ)):=by
 have hq:(2:ℝ)^32≤ 4*(n:ℝ):=by exact_mod_cast (show 2^32≤ 4*n by omega)
 have h:=Real.log_le_log (by positivity) hq
 rw[Real.log_pow]at h
 norm_num at h
 linarith[Real.log_two_gt_d9]
abbrev auxiliary_mass_gap{t S A B:ℝ}(ht:22≤ t) (hA:5*t-7/3< A)
  (hB:B< 4*t+3/2) (hS:S≤ 1+20/64+(45/128)*t):S< A-B:=by
 linarith
abbrev critical_mass_gap{t y S W A I E₁ E₂:ℝ}
  (ht:22≤ t) (hy:4*t≤ y) (hS:S≤ (25/128)*y+9/128)
  (hW:W≤ t/4+1) (hA:y-7/3< A) (he:A= I+S+W)
  (hd:I-E₁-79/18≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
  (herr:E₁+E₂≤ 1):False:=by
 linarith[Real.log_two_lt_d9]
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
def Inert(n p:ℕ):Prop:=∀r:ZMod p,r^2≠-(n:ZMod p)+ 0*r
def Split(n p:ℕ):Prop:=
 p.Prime∧2< p∧∃r:ZMod p,r≠ 0∧r^2+(n:ZMod p)=0
noncomputable def weight(p:ℕ):ℝ:=log (p:ℝ)/p
noncomputable def total(R:ℕ):ℝ:=∑p∈ Nat.primesLE R,weight p
open Classical in
noncomputable def inertMass(n R:ℕ):ℝ:=
 ∑p∈ (Nat.primesLE R).filter (Inert n),weight p
open Classical in
noncomputable def splitIndicator(n p:ℕ):ℝ:=if Split n p then 1 else 0
noncomputable def splitInterval(n L R:ℕ):ℝ:=
 ∑p∈ Ioc L R,weight p* splitIndicator n p
private abbrev weight_nonneg(p:ℕ):0≤ weight p:=
 div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
abbrev split_or_dvd{p n:ℕ}(hp:p.Prime) (hodd:2< p) (hi:¬Inert n p):
  Split n p∨p∣ n:=by
 classical
 unfold Inert at hi
 push Not at hi
 obtain⟨r,hr⟩:=hi
 have hr':r^2= -(n:ZMod p):=by simpa using hr
 by_cases hz:r=0
 ·right
  apply (ZMod.natCast_eq_zero_iff n p).mp
  simpa[hz] using hr'.symm
 ·exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩
private abbrev factor_log_le{n:ℕ}(hn:0< n):
  (∑p∈ n.primeFactors,log (p:ℝ))≤ log n:=by
 have hpos:0<∏p∈ n.primeFactors,p:=
  Finset.prod_pos fun p hp=> (Nat.mem_primeFactors.mp hp).1.pos
 have hle:=Nat.le_of_dvd hn n.prod_primeFactors_dvd
 have hlog:=Real.log_le_log (show 0< ((∏p∈ n.primeFactors,p:ℕ):ℝ) by
  exact_mod_cast hpos) (show((∏p∈ n.primeFactors,p:ℕ):ℝ)≤ n by
  exact_mod_cast hle)
 rw[Nat.cast_prod,Real.log_prod]at hlog
 ·exact hlog
 ·intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
open Classical in
private noncomputable def exceptional(n R:ℕ):Finset ℕ:=
 (Nat.primesLE R).filter fun p=>¬Inert n p∧¬Split n p
abbrev exceptional_weight{n:ℕ}(hn:0< n) (R:ℕ):
  (∑p∈ exceptional n R,weight p)≤ log n/4+1:=by
 classical
 let E:=exceptional n R
 let H:=E.filter (fun p=> 3< p)
 let L:=E.filter (fun p=>¬3< p)
 have hex {p}(hp:p∈ E):p∈ Nat.primesLE R∧¬Inert n p∧¬Split n p:=
  Finset.mem_filter.mp hp
 have hsub:H⊆ n.primeFactors:=by
  intro p hp
  obtain⟨hE,hp3⟩:=Finset.mem_filter.mp hp
  obtain⟨hpR,hi,hs⟩:=hex hE
  have hprime:=Nat.prime_of_mem_primesLE hpR
  exact Nat.mem_primeFactors.mpr
   ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
 have hH:(∑p∈ H,weight p)≤ log n/4:=by
  calc
    _≤∑p∈ H,log (p:ℝ)/4:=by
      apply Finset.sum_le_sum
      intro p hp
      have hp4:4≤ p:=(Finset.mem_filter.mp hp).2
      exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
    _= (∑p∈ H,log (p:ℝ))/4:=(Finset.sum_div _ _ _).symm
    _≤ (∑p∈ n.primeFactors,log (p:ℝ))/4:=by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _=> log_natCast_nonneg p)
        (by norm_num)
    _≤ log n/4:=div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
 have hlow:L⊆ ({2,3}:Finset ℕ):=by
  intro p hp
  obtain⟨hpE,hp3⟩:=Finset.mem_filter.mp hp
  have hp2:=(Nat.prime_of_mem_primesLE (hex hpE).1).two_le
  simp only[Finset.mem_insert,Finset.mem_singleton]
  omega
 have hL:=Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _=> weight_nonneg p
 have hsmall:(∑p∈ ({2,3}:Finset ℕ),weight p)≤ 1:=by
  norm_num[weight]<;> linarith[Real.log_two_lt_d9,Real.log_three_lt_d9]
 have heq:(∑p∈ H,weight p)+(∑p∈ L,weight p)=∑p∈ E,weight p:=
  Finset.sum_filter_add_sum_filter_not _ _ _
 change(∑p∈ E,weight p)≤ _
 rw[←heq]
 exact add_le_add hH (hL.trans hsmall)
abbrev split_interval_filter(n L R:ℕ):
  splitInterval n L R=∑p∈ (Ioc L R).filter (Split n),weight p:=by
 classical
 rw[Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases h:Split n p<;> simp[splitIndicator,h]
abbrev total_le{n L R:ℕ}(hn:0< n) (hcut:∀p,Split n p → L< p):
  total R≤ inertMass n R+ splitInterval n L R+ (log n/4+1):=by
 classical
 let P:=Nat.primesLE R
 have hsplit:P.filter (Split n)=(Ioc L R).filter (Split n):=by
  ext p
  simp only[P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
  exact⟨fun h=> ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h=> ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
 have hcover:(∑p∈ P,weight p)≤ (∑p∈ P.filter (Inert n),weight p)+
   (∑p∈ P.filter (Split n),weight p)+ (∑p∈ exceptional n R,weight p):=by
  change _≤ _+_+(∑p∈ P.filter (fun p=>¬Inert n p∧¬Split n p),weight p)
  simp only[Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hi:Inert n p<;> by_cases hs:Split n p<;>
   simp[hi,hs,weight_nonneg]
 rw[hsplit,←split_interval_filter]at hcover
 exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)
abbrev inert_le_total(n R:ℕ):inertMass n R≤ total R:=by
 classical
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  fun p _ _=> weight_nonneg p
abbrev interval_total_eq{L R:ℕ}(hle:L≤ R):
  (∑p∈ (Ioc L R).filter Nat.Prime,weight p)=total R-total L:=by
 classical
 let P:=Nat.primesLE R
 have hhi:P.filter (fun p=> L<p)=(Ioc L R).filter Nat.Prime:=by
  ext p
  simp only[P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
  exact⟨fun h=> ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h=> ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
 have hlo:P.filter (fun p=>¬L<p)=Nat.primesLE L:=by
  ext p
  simp only[P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
  exact⟨fun h=> ⟨h.2,h.1.2⟩,fun h=> ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
 have he:=Finset.sum_filter_add_sum_filter_not P (fun p=> L<p) weight
 rw[hhi,hlo]at he
 exact eq_sub_iff_add_eq.mpr he
abbrev full_interval_of_no_inert{n L R:ℕ}(hn:0< n) (hnL:n≤ L) (hL:2≤ L)
  (h:¬∃p,p.Prime∧Inert n p∧L< p∧p≤ R):
  (∑p∈ (Ioc L R).filter Nat.Prime,weight p)=splitInterval n L R:=by
 classical
 rw[split_interval_filter]
 have heq:(Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n):=by
  ext p
  simp only[Finset.mem_filter,Finset.mem_Ioc]
  constructor
  ·rintro⟨hp,hprime⟩
   have hi:¬Inert n p:=fun he=> h ⟨p,hprime,he,hp.1,hp.2⟩
   have hnd:¬p∣ n:=fun hd=> (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
   exact⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
  ·exact fun hp=> ⟨hp.1,hp.2.1⟩
 rw[heq]
abbrev lower_cutoff{n:ℕ}(hfour:¬4∣ n)
  (hsmall:∀p,Split n p →¬4*p^2<n):
  ∀p,Split n p → ⌊Real.sqrt n/2⌋₊< p:=by
 intro p hp
 have hne:n≠ 4*p^2:=fun e=> hfour ⟨p^2,e⟩
 have hlt:n< 4*p^2:=lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
 have hlt':(n:ℝ)< 4*(p:ℝ)^2:=by exact_mod_cast hlt
 have hs:=(Real.sqrt_lt (Nat.cast_nonneg n)
  (show 0≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only[hlt'])
 apply (Nat.floor_lt (show 0≤ Real.sqrt n/2 by positivity)).mpr
 linarith
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real A004432DetComparison
abbrev exclude_of_multiplicity{n:ℕ} {m:ℝ}(hn:2^30≤ n) (hfour:¬4∣ n)
  (hm:0≤ m) (hdensity:64*m*log (4*(n:ℝ))≤ Real.sqrt n)
  (hsmall:∀p,Split n p →¬4*p^2<n)
  (hcount:∀{a b:ℝ},exp 1≤ a → a≤ b →
   splitInterval n ⌊a⌋₊ ⌊b⌋₊≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
    (log a+(log b^2-log a^2)/2))
  (hprimes:∀k:ℕ,2≤ k → log k-7/3< total k∧total k< log k+3/2)
  (hdet:∀R:ℕ,R.Prime → Inert n R → (4*n)^4< R → R≤ (4*n)^5 →
   inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18≤
    9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R):False:=by
 let q:=4*n
 let s:=Real.sqrt (n:ℝ)
 let t:=log (q:ℝ)
 have hn0:0< n:=by omega
 have hnR:0< (n:ℝ):=by exact_mod_cast hn0
 have hs0:0< s:=Real.sqrt_pos.mpr hnR
 have hnq:n≤ q:=by dsimp[q];omega
 have hq4:q≤ q^4:=Nat.le_pow (by decide)
 have hq45:q^4≤ q^5:=Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
 have hnqR:(n:ℝ)≤ q:=by exact_mod_cast hnq
 have h6:(6:ℝ)≤ s:=Real.le_sqrt_of_sq_le (by
  exact_mod_cast (show 6^2≤ n by omega))
 have hsN:s≤ n:=Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
 have hlowR:s≤ ((q^4:ℕ):ℝ):=hsN.trans (by exact_mod_cast hnq.trans hq4)
 have he:exp 1≤ s/2:=by linarith[Real.exp_one_lt_three]
 have he':exp 1≤ ((q^4:ℕ):ℝ):=by linarith
 have ht:22≤ t:=by simpa[t,q] using conductor_log hn
 have hd:64*m*t≤ s:=by simpa[t,q,s] using hdensity
 have hlogpow (j:ℕ):log ((q^j:ℕ):ℝ)=(j:ℝ)*t:=by
  rw[Nat.cast_pow,Real.log_pow]
 have h45R:((q^4:ℕ):ℝ)≤ ((q^5:ℕ):ℝ):=by exact_mod_cast hq45
 have hS':=hcount he' h45R
 rw[Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow]at hS'
 norm_num only[Nat.cast_ofNat]at hS'
 have hS:=hS'.trans (split_weight_four_five hm hs0 (by linarith:0≤ t) hlowR hd)
 have h2q:2≤ q^4:=by omega
 have hA:=(hprimes (q^5) (h2q.trans hq45)).1
 have hB:=(hprimes (q^4) h2q).2
 rw[hlogpow]at hA hB
 norm_num only[Nat.cast_ofNat]at hA hB
 have hgap:=auxiliary_mass_gap ht hA hB hS
 obtain⟨R,hRp,hRi,hRlo,hRhi⟩:
   ∃R,R.Prime∧Inert n R∧q^4<R∧R≤q^5:=by
  by_contra h
  have hfull:=full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
  exact(ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
 let y:=log (R:ℝ)
 let I:=inertMass n R
 let L:=⌊s/2⌋₊
 let S:=splitInterval n L R
 have hRlow:1024≤ R:=by omega
 have hR0:0< (R:ℝ):=by exact_mod_cast hRp.pos
 have hlow':((q^4:ℕ):ℝ)≤ R:=by exact_mod_cast hRlo.le
 have hRloglo:=Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
  exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
 have hRloghi:=Real.log_le_log hR0 (show(R:ℝ)≤ ((q^5:ℕ):ℝ) by
  exact_mod_cast hRhi)
 rw[hlogpow]at hRloglo hRloghi
 have hylo:4*t≤ y:=by simpa only[Nat.cast_ofNat] using hRloglo
 have hyhi:y≤ 5*t:=by simpa only[Nat.cast_ofNat] using hRloghi
 have hhalf:log (s/2)≤ t/2:=by
  calc
    _≤ log s:=Real.log_le_log (by positivity) (by linarith)
    _= log (n:ℝ)/2:=Real.log_sqrt hnR.le
    _≤ t/2:=div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
 have hScrit:=hcount he (show s/2≤ (R:ℝ) by linarith)
 rw[Nat.floor_natCast]at hScrit
 have hScrit':S≤ 25/128*y+9/128:=hScrit.trans
  (split_weight_critical hm hs0 (by linarith:0≤ y) hyhi hhalf hd)
 have hpR:=hprimes R (by omega)
 have htotal:total R≤ I+S+(log n/4+1):=total_le hn0 (lower_cutoff hfour hsmall)
 have hlogn:log (n:ℝ)≤ t:=Real.log_le_log hnR hnqR
 have hW:total R-(I+S)≤ t/4+1:=by linarith
 have hwidth:(R:ℝ)≤ 16*((R/12:ℕ):ℝ):=by
  exact_mod_cast (show R≤ 16*(R/12) by omega)
 have herr:=determinant_errors (show(1024:ℝ)≤ R by exact_mod_cast hRlow)
  hwidth ((inert_le_total n R).trans hpR.2.le)
 exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
  (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
  ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr
end A004432PrimeMass
namespace A003171DetBridge
open Finset Real A004432DetComparison A004432PrimeMass
private theorem determinant_errors_half{R S I:ℝ}(hR:4096≤ R) (hS:R≤ 16* S)
  (hI:I≤ Real.log R+ 3/ 2):
  I/ (2* S)+ 6* Real.log R/ R≤ 1/ 2:=by
 have hR₀:0< R:=by linarith
 have hS₀:0< 2* S:=by linarith
 have hlog:0≤ Real.log R:=Real.log_nonneg (by linarith)
 have hs₀:=Real.sqrt_pos.mpr hR₀
 have hsq:=Real.sq_sqrt hR₀.le
 have hs:64≤ Real.sqrt R:=Real.le_sqrt_of_sq_le (by norm_num;exact hR)
 have hy:Real.log R≤ 2* Real.sqrt R:=by
  have hlog':=Real.log_le_sub_one_of_pos hs₀
  rw[Real.log_sqrt hR₀.le]at hlog'
  linarith
 have hfrac:I/ (2* S)≤ (8* (Real.log R+ 3/ 2))/ R:=by
  rw[div_le_div_iff₀ hS₀ hR₀]
  have hr:=mul_le_mul_of_nonneg_right hI hR₀.le
  have hr':=mul_le_mul_of_nonneg_left hS (by linarith:0≤ Real.log R+ 3/ 2)
  nlinarith only[hr,hr']
 calc
   I/ (2* S)+ 6* Real.log R/ R≤ (8* (Real.log R+ 3/ 2))/ R+ 6* Real.log R/ R:=
     add_le_add_left hfrac _
   _≤ 1/ 2:=by
     rw[← add_div,div_le_iff₀ hR₀]
     have hr:=mul_le_mul_of_nonneg_right hs hs₀.le
     nlinarith only[hy,hs,hsq,hr]
private theorem log_le_pow2{p:ℝ}(hp:0< p) (k:ℕ):
  Real.log p≤ (k:ℝ)* Real.log 2+ p/ (2:ℝ) ^ k - 1:=by
 have h2k:(0:ℝ)< (2:ℝ) ^ k:=by positivity
 have h1:=Real.log_le_sub_one_of_pos (div_pos hp h2k)
 rw[Real.log_div hp.ne' h2k.ne',Real.log_pow]at h1
 linarith
private theorem weight_le_one_tenth{p:ℕ}(hp:37≤ p):weight p≤ 1/ 10:=by
 unfold weight
 have hpR:(37:ℝ)≤ (p:ℝ):=by exact_mod_cast hp
 have hp0:(0:ℝ)< (p:ℝ):=by linarith
 rw[div_le_iff₀ hp0]
 have h1:=Real.log_le_sub_one_of_pos (show 0< (p:ℝ)/ 37 by positivity)
 rw[Real.log_div hp0.ne' (by norm_num)]at h1
 have h37:=log_le_pow2 (show(0:ℝ)< 37 by norm_num) 5
 have h2:=Real.log_two_lt_d9
 norm_num at h37
 linarith
private theorem small_ramified_sum:
  (∑p∈ ({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ),weight p)≤ 2.45:=by
 have h2:Real.log 2< 0.6931471808:=Real.log_two_lt_d9
 have w2:weight 2≤ 0.3466:=by unfold weight;norm_num;linarith
 have w3:weight 3≤ 0.379:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 3 by norm_num) 2;norm_num at h ⊢;linarith
 have w5:weight 5≤ 0.328:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 5 by norm_num) 2;norm_num at h ⊢;linarith
 have w7:weight 7≤ 0.280:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 7 by norm_num) 3;norm_num at h ⊢;linarith
 have w11:weight 11≤ 0.224:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 11 by norm_num) 3;norm_num at h ⊢;linarith
 have w13:weight 13≤ 0.199:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 13 by norm_num) 4;norm_num at h ⊢;linarith
 have w17:weight 17≤ 0.167:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 17 by norm_num) 4;norm_num at h ⊢;linarith
 have w19:weight 19≤ 0.156:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 19 by norm_num) 4;norm_num at h ⊢;linarith
 have w23:weight 23≤ 0.139:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 23 by norm_num) 5;norm_num at h ⊢;linarith
 have w29:weight 29≤ 0.117:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 29 by norm_num) 5;norm_num at h ⊢;linarith
 have w31:weight 31≤ 0.111:=by
  unfold weight;have h:=log_le_pow2 (show(0:ℝ)< 31 by norm_num) 5;norm_num at h ⊢;linarith
 repeat rw[Finset.sum_insert (by decide)]
 rw[Finset.sum_singleton]
 linarith
open Classical in
private theorem exceptional_weight_small_omega{D R:ℕ}(hD:0< D)
  (hr:((Nat.primeFactors D).filter (·≠ 2)).card≤ 11):
  (∑p∈ (Nat.primesLE R).filter (fun p=>¬Inert D p∧¬Split D p),weight p)≤ 3.65:=by
 classical
 let E:=(Nat.primesLE R).filter (fun p=>¬Inert D p∧¬Split D p)
 let S:Finset ℕ:={2,3,5,7,11,13,17,19,23,29,31}
 have hEsub:E⊆ insert 2 ((Nat.primeFactors D).filter (·≠ 2)):=by
  intro p hp
  have hp':=Finset.mem_filter.mp hp
  have hprime:p.Prime:=(Nat.mem_primesLE.mp hp'.1).2
  by_cases h2:p= 2
  ·exact Finset.mem_insert.mpr (Or.inl h2)
  ·apply Finset.mem_insert_of_mem
   refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,?_,hD.ne'⟩,h2⟩
   by_contra hnd
   have hp2:2< p:=by have:=hprime.two_le;omega
   have hne0:(-(D:ZMod p))≠ 0:=by
    intro hz
    have hzero:(D:ZMod p)= 0:=neg_eq_zero.mp hz
    exact hnd ((ZMod.natCast_eq_zero_iff D p).mp hzero)
   by_cases hsq:IsSquare (-(D:ZMod p))
   ·obtain⟨t,ht⟩:=hsq
    have ht0:t≠ 0:=by intro h0;rw[h0,mul_zero]at ht;exact hne0 ht
    apply hp'.2.2
    refine⟨hprime,hp2,t,ht0,?_⟩
    rw[sq,← ht,neg_add_cancel]
   ·apply hp'.2.1
    intro r hr
    apply hsq
    refine⟨r,?_⟩
    rw[← sq]
    simpa using hr.symm
 have hEcard:E.card≤ 12:=by
  calc E.card≤ (insert 2 ((Nat.primeFactors D).filter (·≠ 2))).card:=Finset.card_le_card hEsub
    _≤ ((Nat.primeFactors D).filter (·≠ 2)).card+ 1:=Finset.card_insert_le _ _
    _≤ 12:=by omega
 have hsplit:(∑p∈ E,weight p)= (∑p∈ E.filter (·∈ S),weight p)+
   (∑p∈ E.filter (·∉ S),weight p):=(Finset.sum_filter_add_sum_filter_not E (·∈ S) weight).symm
 have h1:(∑p∈ E.filter (·∈ S),weight p)≤∑p∈ S,weight p:=
  Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=> (Finset.mem_filter.mp hp).2)
   (fun p _ _=> div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
 have h2:(∑p∈ E.filter (·∉ S),weight p)≤ 1.2:=by
  have hge37:∀p∈ E.filter (·∉ S),37≤ p:=by
   intro p hp
   obtain⟨hpE,hpS⟩:=Finset.mem_filter.mp hp
   have hpr:p.Prime:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hpE).1).2
   by_contra! hlt
   have hmem:∀q:ℕ,q< 37 → q.Prime → q∈ S:=by decide
   exact hpS (hmem p hlt hpr)
  calc(∑p∈ E.filter (·∉ S),weight p)
      ≤∑_p∈ E.filter (·∉ S),((1:ℝ)/ 10):=
        Finset.sum_le_sum fun p hp=> weight_le_one_tenth (hge37 p hp)
    _= ((E.filter (·∉ S)).card:ℝ)* (1/ 10):=by simp
    _≤ 12* (1/ 10):=by
        have hc:((E.filter (·∉ S)).card:ℝ)≤ 12:=by
          exact_mod_cast (Finset.card_filter_le E (·∉ S)).trans hEcard
        linarith
    _= 1.2:=by norm_num
 have hS:=small_ramified_sum
 linarith
private theorem split_to_int{n p:ℕ}(hs:Split n p):
  p.Prime∧p≠ 2∧∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (n:ℤ):=by
 obtain⟨hp,ho,r,hr0,heq⟩:=hs
 have:NeZero p:=⟨hp.ne_zero⟩
 refine⟨hp,by omega,(r.val:ℤ),?_,?_⟩
 ·intro hd
  have hz:((r.val:ℤ):ZMod p)= 0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw[Int.cast_natCast,ZMod.natCast_zmod_val]at hz
  exact hr0 hz
 ·apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simpa[ZMod.natCast_zmod_val] using heq
private theorem log_ge_22_5{D:ℕ}(hD:1652555776≤ D):
  22.5≤ Real.log ((4* D:ℕ):ℝ):=by
 have hge:(2:ℝ) ^ 32* (3/ 2:ℝ)≤ ((4* D:ℕ):ℝ):=by
  have:6442450944≤ 4* D:=by omega
  have hR:(6442450944:ℝ)≤ ((4* D:ℕ):ℝ):=by exact_mod_cast this
  linarith
 have hlog:=Real.log_le_log (by positivity) hge
 rw[Real.log_mul (by positivity) (by norm_num),Real.log_pow]at hlog
 have h2:0.6931471803< Real.log 2:=Real.log_two_gt_d9
 have h32:(1/ 3:ℝ)≤ Real.log (3/ 2:ℝ):=by
  have hinv:=Real.log_le_sub_one_of_pos (show(0:ℝ)< 2/ 3 by norm_num)
  have hneg:Real.log (2/ 3:ℝ)= -Real.log (3/ 2:ℝ):=by
   rw[← Real.log_inv];norm_num
  linarith
 have hcast:((4* D:ℕ):ℝ)= 4* (D:ℝ):=by push_cast;ring
 norm_num at hlog
 rw[← hcast]at hlog
 linarith
theorem contra_large_3171{D h:ℕ}(hD:1652555776≤ D) (_hh:0< h)
  (hno_small:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< D →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ)))
  (hcard:∀X:ℕ,Real.sqrt (D:ℝ)/ 4≤ (X:ℝ) →∀P:Finset ℕ,
   (∀p∈ P,p.Prime∧2< p∧p≤ X∧
    ∃t:ZMod p,t≠ 0∧t ^ 2+ (D:ZMod p)= 0) →
   (P.card:ℝ)≤ Real.pi* (h:ℝ)* ((X:ℝ)/ Real.sqrt (D:ℝ)))
  (hbound:(((Nat.primeFactors D).filter (·≠ 2)).card≤ 11∧
        (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ))∨
       (h:ℝ)* 32* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ)):False:=by
 classical
 let q:=4* D
 let s:=Real.sqrt (D:ℝ)
 let t:=Real.log (q:ℝ)
 have hD0:0< D:=by omega
 have hDR:0< (D:ℝ):=by exact_mod_cast hD0
 have hs0:0< s:=Real.sqrt_pos.mpr hDR
 have hDq:D≤ q:=by dsimp[q];omega
 have hq4:q≤ q ^ 4:=Nat.le_pow (by decide)
 have hq45:q ^ 4≤ q ^ 5:=Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
 have hDqR:(D:ℝ)≤ q:=by exact_mod_cast hDq
 have hs40k:(40000:ℝ)≤ s:=Real.le_sqrt_of_sq_le (by exact_mod_cast (show 40000 ^ 2≤ D by omega))
 have hsN:s≤ D:=Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
 have hlowR:s≤ ((q ^ 4:ℕ):ℝ):=hsN.trans (by exact_mod_cast hDq.trans hq4)
 have he:Real.exp 1≤ s/ 2:=by linarith[Real.exp_one_lt_three]
 have he':Real.exp 1≤ ((q ^ 4:ℕ):ℝ):=by linarith
 have ht:22.5≤ t:=by simpa[t,q] using log_ge_22_5 hD
 have ht0:0< t:=by linarith
 have hpi:Real.pi< 3.1416:=Real.pi_lt_d4
 have hpi0:0< Real.pi:=Real.pi_pos
 have hlog2:Real.log 2< 0.6931471808:=Real.log_two_lt_d9
 have habel_of_C:∀{C:ℝ},0< C → (h:ℝ)* C* t≤ s →
   ∀{a b:ℝ},s/ 2≤ a → a≤ b →
   splitInterval D ⌊a⌋₊ ⌊b⌋₊≤ (Real.pi/ (C* t))*
    (Real.log a+ (Real.log b ^ 2 - Real.log a ^ 2)/ 2):=by
  intro C hC hCs a b ha hab
  have hae:Real.exp 1≤ a:=he.trans ha
  have hEq:splitInterval D ⌊a⌋₊ ⌊b⌋₊=
    ∑k∈ Ioc ⌊a⌋₊ ⌊b⌋₊,(Real.log (k:ℝ)/ k)* A004432Spacing.splitInd D k:=rfl
  rw[hEq]
  have hB:=A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
   (fun p=> by unfold A004432Spacing.splitInd;split_ifs<;> norm_num)
   (A:=0) (B:=Real.pi/ (C* t)) hae hab (by
    intro u hu
    have hu0:0< u:=(Real.exp_pos 1).trans_le (hae.trans hu.1)
    have hfl_ge:s/ 4≤ (⌊u⌋₊:ℝ):=by
     have hlt:=Nat.lt_floor_add_one u
     linarith[ha,hu.1,hs40k]
    let P:=(Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
    have hP (p:ℕ) (hp:p∈ P):=Finset.mem_filter.mp hp
    have H:=hcard ⌊u⌋₊ hfl_ge P
     (fun p hp=> ⟨(hP p hp).2.1,(hP p hp).2.2.1,(Finset.mem_Icc.mp (hP p hp).1).2,
      (hP p hp).2.2.2⟩)
    have hc:(∑k∈ Icc 0 ⌊u⌋₊,A004432Spacing.splitInd D k)= (P.card:ℝ):=by
     simp[A004432Spacing.splitInd,P,Finset.sum_boole]
    rw[hc,zero_add]
    have hfl_le:(⌊u⌋₊:ℝ)≤ u:=Nat.floor_le hu0.le
    have hstep1:Real.pi* (h:ℝ)* ((⌊u⌋₊:ℝ)/ s)≤ Real.pi* (h:ℝ)* (u/ s):=
     mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfl_le hs0.le) (by positivity)
    have hstep2:Real.pi* (h:ℝ)* (u/ s)≤ Real.pi/ (C* t)* u:=by
     have hCt:0< C* t:=by positivity
     rw[show Real.pi* (h:ℝ)* (u/ s)= (Real.pi* u)* ((h:ℝ)/ s) by ring,
       show Real.pi/ (C* t)* u= (Real.pi* u)* (1/ (C* t)) by ring]
     apply mul_le_mul_of_nonneg_left _ (by positivity)
     rw[div_le_div_iff₀ hs0 hCt,one_mul]
     linarith
    exact H.trans (hstep1.trans hstep2))
  simpa[zero_mul,zero_add] using hB
 have h28:(h:ℝ)* 28* t≤ s:=by
  rcases hbound with⟨_,h1⟩ | h2
  ·exact h1
  ·have:(0:ℝ)≤ (h:ℝ)* t:=by positivity
   linarith
 have hlogpow (j:ℕ):Real.log ((q ^ j:ℕ):ℝ)= (j:ℝ)* t:=by
  rw[Nat.cast_pow,Real.log_pow]
 have h45R:((q ^ 4:ℕ):ℝ)≤ ((q ^ 5:ℕ):ℝ):=by exact_mod_cast hq45
 have hSaux:=habel_of_C (C:=28) (by norm_num) h28 (by linarith) h45R
 rw[Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow]at hSaux
 have h45_cast:((4:ℕ):ℝ)= 4∧((5:ℕ):ℝ)= 5:=by norm_num
 rw[h45_cast.1,h45_cast.2]at hSaux
 have hSaux_lt:splitInterval D (q ^ 4) (q ^ 5)< t - 23/ 6:=by
  have hcoeff:Real.pi/ (28* t)≤ 3.1416/ (28* t):=
   div_le_div_of_nonneg_right hpi.le (by positivity)
  have hpos:0≤ 4* t+ ((5* t) ^ 2 - (4* t) ^ 2)/ 2:=by nlinarith
  have hmul:=mul_le_mul_of_nonneg_right hcoeff hpos
  have hsimp:3.1416/ (28* t)* (4* t+ ((5* t) ^ 2 - (4* t) ^ 2)/ 2)=
    3.1416/ 28* (4+ 9/ 2* t):=by field_simp;ring
  linarith
 have h2q:2≤ q ^ 4:=by omega
 have hA:5* t - 7/ 3< total (q ^ 5):=by
  have h:=(A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
  rw[hlogpow]at h;norm_num only[Nat.cast_ofNat]at h;exact h
 have hB:total (q ^ 4)< 4* t+ 3/ 2:=by
  have h:=(A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
  rw[hlogpow]at h;norm_num only[Nat.cast_ofNat]at h;exact h
 have hgap:splitInterval D (q ^ 4) (q ^ 5)< total (q ^ 5) - total (q ^ 4):=by linarith only[hSaux_lt,hA,hB]
 obtain⟨R,hRp,hRi,hRlo,hRhi⟩:
   ∃R,R.Prime∧Inert D R∧q ^ 4< R∧R≤ q ^ 5:=by
  by_contra hno
  have hfull:=full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
  exact(ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
 let y:=Real.log (R:ℝ)
 let I:=inertMass D R
 let L:=⌊s/ 2⌋₊
 let S:=splitInterval D L R
 have hRlow:4096≤ R:=by
  have hq_ge:4096≤ q:=by dsimp[q];omega
  exact le_trans hq_ge (le_trans hq4 hRlo.le)
 have hR0:0< (R:ℝ):=by exact_mod_cast hRp.pos
 have hlow':((q ^ 4:ℕ):ℝ)≤ R:=by exact_mod_cast hRlo.le
 have hRloglo:=Real.log_le_log (show 0< ((q ^ 4:ℕ):ℝ) by
  exact_mod_cast hD0.trans_le (hDq.trans hq4)) hlow'
 have hRloghi:=Real.log_le_log hR0 (show(R:ℝ)≤ ((q ^ 5:ℕ):ℝ) by exact_mod_cast hRhi)
 rw[hlogpow]at hRloglo hRloghi
 have hylo:4* t≤ y:=by simpa only[Nat.cast_ofNat] using hRloglo
 have hyhi:y≤ 5* t:=by simpa only[Nat.cast_ofNat] using hRloghi
 have hpR:=A004432Det.Primes.lemmaTwoA R (by omega)
 have hwidth:(R:ℝ)≤ 16* ((R/ 12:ℕ):ℝ):=by
  exact_mod_cast (show R≤ 16* (R/ 12) by omega)
 have herr:=determinant_errors_half (show(4096:ℝ)≤ R by exact_mod_cast hRlow)
  hwidth ((inert_le_total D R).trans hpR.2.le)
 have hdet:I - I/ (2* ((R/ 12:ℕ):ℝ)) - 79/ 18≤
   9/ 16* y+ 25/ 96* t+ 25/ 24* Real.log 2+ 6* y/ R:=by
  have hmass:A004432Det.Iinert (4* D) R= I:=by
   change inertMass ((4* D)/ 4) R= inertMass D R
   rw[show(4* D)/ 4= D by omega]
  have bound:=A004432Det.inert_weight_bound (by omega:8192≤ D) hRp hRi hRlo hRhi
  rw[hmass]at bound
  simpa[y,t,q,A004432Det.Sof] using bound
 have hsmall_empty:(Icc 0 L).filter (Split D)= ∅:=by
  rw[Finset.filter_eq_empty_iff]
  intro p hp hs
  obtain⟨hpr,ho,ht'⟩:=split_to_int hs
  have hpL:p≤ L:=(Finset.mem_Icc.mp hp).2
  have hpR':(p:ℝ)≤ s/ 2:=
   (show(p:ℝ)≤ (L:ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
  have h4leR:(4:ℝ)* (p:ℝ) ^ 2≤ (D:ℝ):=by
   have hsq:(2* (p:ℝ)) ^ 2≤ s ^ 2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
   rw[Real.sq_sqrt hDR.le]at hsq
   linarith
  have h4leN:4* p ^ 2≤ D:=by exact_mod_cast h4leR
  have h4ne:4* p ^ 2≠ D:=by
   intro heq
   obtain⟨u,hnd,hd'⟩:=ht'
   have hpn:(p:ℤ)∣ (D:ℤ):=by
    rw[← heq];push_cast;exact⟨4* (p:ℤ),by ring⟩
   have hpu2:(p:ℤ)∣ u ^ 2:=by
    have:=dvd_sub hd' hpn;simpa using this
   exact hnd ((Int.prime_iff_natAbs_prime.mpr (by simpa using hpr)).dvd_of_dvd_pow hpu2)
  exact hno_small p hpr ho (lt_of_le_of_ne h4leN h4ne) ht'
 have htotal_decomp:total R≤ I+ S+
   ∑p∈ (Nat.primesLE R).filter (fun p=>¬Inert D p∧¬Split D p),weight p:=by
  let P:=Nat.primesLE R
  have hcover:(∑p∈ P,weight p)≤ (∑p∈ P.filter (Inert D),weight p)+
    (∑p∈ P.filter (Split D),weight p)+ (∑p∈ P.filter (fun p=>¬Inert D p∧¬Split D p),weight p):=by
   simp only[Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro p _
   have hw:0≤ weight p:=div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
   by_cases hi:Inert D p<;> by_cases hs:Split D p<;> simp[hi,hs,hw]
  have hsplit_sub:P.filter (Split D)⊆ (Ioc L R).filter (Split D):=by
   intro p hp
   simp only[P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]at hp ⊢
   by_cases hL:L< p
   ·exact⟨⟨hL,hp.1.1⟩,hp.2⟩
   ·exfalso
    have hmem:p∈ (Icc 0 L).filter (Split D):=
     Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,hp.2⟩
    rw[hsmall_empty]at hmem
    exact Finset.notMem_empty p hmem
  have hsplit_le:(∑p∈ P.filter (Split D),weight p)≤ S:=by
   change(∑p∈ P.filter (Split D),weight p)≤ splitInterval D L R
   rw[split_interval_filter]
   exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _=>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hIeq:(∑p∈ P.filter (Inert D),weight p)= I:=rfl
  have hteq:(∑p∈ P,weight p)= total R:=rfl
  rw[hIeq,hteq]at hcover
  linarith only[hcover,hsplit_le]
 have hlogs_eq:Real.log (s/ 2)= t/ 2 - 2* Real.log 2:=by
  dsimp[t,q,s]
  have hmul:((4* D:ℕ):ℝ)= (4:ℝ)* (D:ℝ):=by push_cast;ring
  rw[hmul,Real.log_mul (by norm_num) hDR.ne',Real.log_div hs0.ne' (by norm_num),
    Real.log_sqrt hDR.le,show(4:ℝ)= 2 ^ 2 by norm_num,Real.log_pow]
  ring
 have hlogs_lo:0.4* t≤ Real.log (s/ 2):=by linarith
 have hlogs_hi:Real.log (s/ 2)≤ t/ 2:=by linarith[Real.log_pos (by norm_num:(1:ℝ)< 2)]
 have hchord:y ^ 2≤ (9* y - 20* t)* t:=by nlinarith
 have hnum_ub:Real.log (s/ 2)+ (y ^ 2 - Real.log (s/ 2) ^ 2)/ 2≤
   t/ 2+ ((9* y - 20* t)* t - (0.4* t) ^ 2)/ 2:=by
  have hsq_lo:(0.4* t) ^ 2≤ Real.log (s/ 2) ^ 2:=
   pow_le_pow_left₀ (by positivity) hlogs_lo 2
  linarith
 have hsplit_of_C:∀{C:ℝ},0< C → (h:ℝ)* C* t≤ s →
   S≤ (3.1416/ C)* (1/ 2+ (9* y - 20.16* t)/ 2):=by
  intro C hC hCs
  have hSc:=habel_of_C hC hCs (le_refl _) (show s/ 2≤ (R:ℝ) by linarith)
  rw[Nat.floor_natCast]at hSc
  have hnonneg:0≤ Real.log (s/ 2)+ (y ^ 2 - Real.log (s/ 2) ^ 2)/ 2:=by
   have:Real.log (s/ 2) ^ 2≤ y ^ 2:=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
   linarith
  have hcoeff:Real.pi/ (C* t)≤ 3.1416/ (C* t):=
   div_le_div_of_nonneg_right hpi.le (by positivity)
  have h1:S≤ 3.1416/ (C* t)* (t/ 2+ ((9* y - 20* t)* t - (0.4* t) ^ 2)/ 2):=by
   calc S≤ Real.pi/ (C* t)* (Real.log (s/ 2)+ (y ^ 2 - Real.log (s/ 2) ^ 2)/ 2):=hSc
     _≤ 3.1416/ (C* t)* (Real.log (s/ 2)+ (y ^ 2 - Real.log (s/ 2) ^ 2)/ 2):=
         mul_le_mul_of_nonneg_right hcoeff hnonneg
     _≤ 3.1416/ (C* t)* (t/ 2+ ((9* y - 20* t)* t - (0.4* t) ^ 2)/ 2):=
         mul_le_mul_of_nonneg_left hnum_ub (by positivity)
  have hsimp:3.1416/ (C* t)* (t/ 2+ ((9* y - 20* t)* t - (0.4* t) ^ 2)/ 2)=
    (3.1416/ C)* (1/ 2+ (9* y - 20.16* t)/ 2):=by field_simp;ring
  linarith
 have hpR1:y - 7/ 3< total R:=hpR.1
 rcases hbound with⟨hr11,hC28⟩ | hC32
 ·have hS28:=hsplit_of_C (C:=28) (by norm_num) hC28
  have hW:=exceptional_weight_small_omega (R:=R) hD0 hr11
  linarith only[hpR1,htotal_decomp,hdet,herr,hW,hS28,hyhi,ht,hlog2]
 ·have hS32:=hsplit_of_C (C:=32) (by norm_num) hC32
  have hW:=exceptional_weight hD0 R
  change(∑p∈ (Nat.primesLE R).filter (fun p=>¬Inert D p∧¬Split D p),weight p)≤ Real.log (D:ℝ)/ 4+ 1 at hW
  have hlogD:Real.log (D:ℝ)≤ t:=Real.log_le_log hDR hDqR
  linarith only[hpR1,htotal_decomp,hdet,herr,hW,hlogD,hS32,hyhi,ht,hlog2]
end A003171DetBridge
namespace A003171Sieve
private structure SieveRow where
 p:ℕ
 depth:ℕ
 mask:ℕ
 deriving DecidableEq
private def ValidRow(d:SieveRow):Prop:=
 d.p.Prime∧d.p≠ 2∧131072+ d.p≤ d.p* 2 ^ d.depth∧
 ∀r:Fin d.p,d.mask.testBit r.val= false →
  ∃t:Fin d.p,0< t.val∧(t.val ^ 2+ r.val) % d.p= 0
private instance (d:SieveRow):Decidable (ValidRow d):=by unfold ValidRow;infer_instance
private lemma int_split_of_bit{n:ℕ} {d:SieveRow}(h:ValidRow d)
  (hbit:d.mask.testBit (n % d.p)= false):
  d.p.Prime∧d.p≠ 2∧∃t:ℤ,¬(d.p:ℤ)∣ t∧(d.p:ℤ)∣ t ^ 2+ (n:ℤ):=by
 obtain⟨hp,ho,_,hr⟩:=h
 obtain⟨t,ht0,he⟩:=hr ⟨n % d.p,Nat.mod_lt _ hp.pos⟩ hbit
 refine⟨hp,ho,(t.val:ℤ),?_,?_⟩
 ·intro hd
  have hd':d.p∣ t.val:=by exact_mod_cast hd
  exact(not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
 ·have hmod:(t.val ^ 2+ n) % d.p= 0:=by
   have:(t.val ^ 2+ n) % d.p= (t.val ^ 2+ n % d.p) % d.p:=by
    simp[Nat.add_mod]
   rw[this,he]
  exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
private def tile(p mask:ℕ):ℕ → ℕ
 | 0=> mask
 | k+ 1=>
  let old:=tile p mask k
  old ||| (old<<< (p* 2 ^ k))
private abbrev tile_keeps(p mask k i:ℕ) (hi:i< p* 2 ^ k)
  (hbit:mask.testBit (i % p)= true):(tile p mask k).testBit i= true:=by
 induction k generalizing i with
 | zero=>
  have hlt:i< p:=by simpa using hi
  simpa only[tile,Nat.mod_eq_of_lt hlt] using hbit
 | succ k ih=>
  let t:=p* 2 ^ k
  have he:p* 2 ^ (k+ 1)= t+ t:=by dsimp[t];rw[pow_succ];ring
  rw[he]at hi
  by_cases hlt:i< t
  ·have hx:=ih i hlt hbit
   simp[tile,Nat.testBit_or,hx]
  ·have hle:t≤ i:=by omega
   have hsub:(i - t) % p= i % p:=by
    calc
      _= ((i - t)+ p* 2 ^ k) % p:=by simp[Nat.add_mod]
      _= i % p:=congrArg (fun a=> a % p) (Nat.sub_add_cancel hle)
   have hx:=ih (i - t) (by change i - t< t;omega) (by rw[hsub];exact hbit)
   change((tile p mask k) ||| (tile p mask k<<< t)).testBit i= true
   simp[Nat.testBit_or,Nat.testBit_shiftLeft,hle,hx]
private def rows34:List SieveRow:=[
 ⟨3,16,3⟩,
 ⟨5,15,13⟩,
 ⟨7,15,23⟩,
 ⟨11,14,571⟩,
 ⟨13,14,2533⟩,
 ⟨17,13,23785⟩,
 ⟨19,13,199411⟩,
 ⟨23,13,340831⟩,
 ⟨29,13,204397837⟩,
 ⟨31,13,303908791⟩,
 ⟨37,12,41370444133⟩,
 ⟨41,12,328519579849⟩,
 ⟨43,12,3678700564051⟩,
 ⟨47,12,4626135339999⟩,
 ⟨53,12,3697175711994157⟩,
 ⟨59,12,156326468341437115⟩,
 ⟨61,12,642916798280633797⟩,
 ⟨67,11,61808106872519771731⟩,
 ⟨71,11,20052041432995567487⟩,
 ⟨73,11,384875580742593342625⟩,
 ⟨79,11,89932533647391829339959⟩,
 ⟨83,11,2911111237809585785085595⟩,
 ⟨89,11,92163013807473543562719433⟩,
 ⟨97,11,6380052750319376475725948065⟩,
 ⟨101,11,984868415575749434490170416525⟩,
 ⟨103,11,1760368345969468176824550810519⟩,
 ⟨107,11,50079290986288516948354744811035⟩,
 ⟨109,11,176014145500707040523653282164037⟩,
 ⟨113,11,1797644397492755318821822240789609⟩,
 ⟨127,11,30790515292689894969866990722818747159⟩,
 ⟨131,10,736595995152387833549853625256200223419⟩,
 ⟨137,10,30179077125861480759279369339831925617769⟩,
 ⟨139,10,264983527547230301571683161851591864167155⟩,
 ⟨149,10,271771707175801987860979625893642796133580045⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev rows34_cert:rows34.all (fun d=> decide (ValidRow d))= true:=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev rows34_lt131072:rows34.all (fun d=> decide (4* d.p ^ 2< 131072))= true:=by
 decide+kernel
private abbrev row34_valid(d:SieveRow) (hd:d∈ rows34):ValidRow d:=
 of_decide_eq_true ((List.all_eq_true.mp rows34_cert) d hd)
private def step1(base:ℕ):List (ℕ×ℕ) → ℕ → ℕ
 | [],s=> s
 | (p,tmask)::rest,s=>
  if s= 0 then 0 else step1 base rest (s &&& (tmask>>> (base % p)))
private def tiledRows(ds:List SieveRow):List (ℕ×ℕ):=
 ds.map fun d=> (d.p,tile d.p d.mask d.depth)
private lemma step1_keeps(base k:ℕ) (hk:k< 131072):
  ∀(ds:List SieveRow),
   (∀d∈ ds,ValidRow d∧4* d.p ^ 2< base) →
   (∀d∈ ds,d.mask.testBit ((base+ k) % d.p)= true) →
   ∀s:ℕ,s.testBit k= true → (step1 base (tiledRows ds) s).testBit k= true:=by
 intro ds
 induction ds with
 | nil=>
  intro _ _ s hs
  exact hs
 | cons d rest ih=>
  intro hv hbits s hs
  have hs_ne:s≠ 0:=by intro h0;rw[h0]at hs;simp at hs
  simp only[tiledRows,List.map_cons,step1,if_neg hs_ne]
  obtain⟨hd,_⟩:=hv d (by simp)
  have hbit:=hbits d (by simp)
  have hK:(tile d.p d.mask d.depth>>> (base % d.p)).testBit k= true:=by
   have hmod:(base % d.p+ k) % d.p= (base+ k) % d.p:=by simp[Nat.add_mod]
   have hlt:=Nat.mod_lt base hd.1.pos
   have hwidth:=hd.2.2.1
   have ht:=tile_keeps d.p d.mask d.depth (base % d.p+ k) (by omega) (by rw[hmod];exact hbit)
   simpa[Nat.testBit_shiftRight] using ht
  exact ih (fun x hx=> hv x (by simp[hx])) (fun x hx=> hbits x (by simp[hx]))
   (s &&& (tile d.p d.mask d.depth>>> (base % d.p))) (by simp[hs,hK])
private def maskMod03(base width:ℕ):ℕ:=
 (tile 4 9 16>>> (base % 4)) &&& (2 ^ width - 1)
private lemma maskMod03_bit{base width k:ℕ}(hk:k< width) (hw:width≤ 131072)
  (h03:(base+ k) % 4= 0∨(base+ k) % 4= 3):
  (maskMod03 base width).testBit k= true:=by
 have hb4:(9:ℕ).testBit ((base+ k) % 4)= true:=by
  rcases h03 with h | h<;> (rw[h];decide)
 have hmod:(base % 4+ k) % 4= (base+ k) % 4:=by simp[Nat.add_mod]
 have hlt:base % 4< 4:=Nat.mod_lt _ (by decide)
 have ht:=tile_keeps 4 9 16 (base % 4+ k) (by omega) (by rw[hmod];exact hb4)
 simp[maskMod03,Nat.testBit_shiftRight,ht,hk]
private def band1OK(base width cnt:ℕ):Prop:=
 width≤ 131072∧
 ((rows34.take cnt).all (fun d=> decide (4* d.p ^ 2< base))= true)∧
 let m:=maskMod03 base width
 step1 base (tiledRows (rows34.take cnt)) m= 0
private instance (base width cnt:ℕ):Decidable (band1OK base width cnt):=by
 unfold band1OK;infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bands3171_cert:
  band1OK 7393 207 12∧band1OK 7600 1400 13∧band1OK 9000 3000 14∧
  band1OK 12000 3000 15∧band1OK 15000 5000 17∧band1OK 20000 15000 18∧
  band1OK 35000 30000 23∧band1OK 65000 66072 30:=by
 decide+kernel
private def chunk3171(b:ℕ):Bool:=
 let tds:=tiledRows rows34
 let m:=(tile 4 9 16) &&& (2 ^ 131072 - 1)
 (List.range 64).all fun k=>
  let j:=b* 64+ k
  if j= 0 then true else step1 (j* 131072) tds m== 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert0(b:Fin 50):chunk3171 b.val= true:=by
 fin_cases b<;> decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert1(b:Fin 50):chunk3171 (50+ b.val)= true:=by
 fin_cases b<;> decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert2(b:Fin 50):chunk3171 (100+ b.val)= true:=by
 fin_cases b<;> decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert3(b:Fin 47):chunk3171 (150+ b.val)= true:=by
 fin_cases b<;> decide+kernel
private theorem high3171_cert(b:Fin 197):chunk3171 b.val= true:=by
 by_cases h0:b.val< 50
 ·exact high3171_cert0 ⟨b.val,h0⟩
 by_cases h1:b.val< 100
 ·simpa[show 50+ (b.val - 50)= b.val by omega] using high3171_cert1 ⟨b.val - 50,by omega⟩
 by_cases h2:b.val< 150
 ·simpa[show 100+ (b.val - 100)= b.val by omega] using high3171_cert2 ⟨b.val - 100,by omega⟩
 ·simpa[show 150+ (b.val - 150)= b.val by omega] using high3171_cert3 ⟨b.val - 150,by omega⟩
private lemma band1_apply{base width cnt D:ℕ}(hb:band1OK base width cnt)
  (hlo:base≤ D) (hhi:D< base+ width) (h03:D % 4= 0∨D % 4= 3)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< D →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ))):False:=by
 obtain⟨hw,hall,hzero⟩:=hb
 let ds:=rows34.take cnt
 have hvalid:∀d∈ ds,ValidRow d∧4* d.p ^ 2< base:=fun d hd=>
  ⟨row34_valid d (List.mem_of_mem_take hd),of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
 let k:=D - base
 have hbk:base+ k= D:=by omega
 have hbits:∀d∈ ds,d.mask.testBit ((base+ k) % d.p)= true:=by
  intro d hd
  rw[hbk]
  cases hb':d.mask.testBit (D % d.p) with
  | true=> rfl
  | false=>
   obtain⟨hvd,h4b⟩:=hvalid d hd
   obtain⟨hp,ho,ht⟩:=int_split_of_bit hvd hb'
   exact absurd ht (hno d.p hp ho (by omega))
 have hm:=maskMod03_bit (show k< width by omega) hw (by rw[hbk];exact h03)
 have hk:=step1_keeps base k (by omega) ds hvalid hbits (maskMod03 base width) hm
 dsimp only[ds]at hk
 dsimp only at hzero
 rw[hzero]at hk
 exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk)
theorem low_range_false{D:ℕ}(hgt:7392< D) (hlt:D< 1652555776)
  (h03:D % 4= 0∨D % 4= 3)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< D →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ))):False:=by
 by_cases hmid:D< 131072
 ·obtain⟨b1,b2,b3,b4,b5,b6,b7,b8⟩:=bands3171_cert
  by_cases h1:D< 7600
  ·exact band1_apply b1 (by omega) h1 h03 hno
  by_cases h2:D< 9000
  ·exact band1_apply b2 (by omega) h2 h03 hno
  by_cases h3:D< 12000
  ·exact band1_apply b3 (by omega) h3 h03 hno
  by_cases h4:D< 15000
  ·exact band1_apply b4 (by omega) h4 h03 hno
  by_cases h5:D< 20000
  ·exact band1_apply b5 (by omega) h5 h03 hno
  by_cases h6:D< 35000
  ·exact band1_apply b6 (by omega) h6 h03 hno
  by_cases h7:D< 65000
  ·exact band1_apply b7 (by omega) h7 h03 hno
  exact band1_apply b8 (by omega) hmid h03 hno
 ·let j:=D/ 131072
  let k:=D % 131072
  have hk:k< 131072:=Nat.mod_lt _ (by decide)
  have hjk:j* 131072+ k= D:=by dsimp[j,k];omega
  have hj0:0< j:=by dsimp[j];omega
  have hj:j< 197* 64:=by dsimp[j];omega
  have hbase4:(j* 131072) % 4= 0:=by omega
  have hm:((tile 4 9 16) &&& (2 ^ 131072 - 1)).testBit k= true:=by
   have hm':=maskMod03_bit (base:=j* 131072) (width:=131072) hk (le_refl _) (by rw[hjk];exact h03)
   simpa only[maskMod03,hbase4,Nat.shiftRight_zero] using hm'
  have hchunk:=high3171_cert ⟨j/ 64,by omega⟩
  dsimp only[chunk3171]at hchunk
  have hmem:j % 64∈ List.range 64:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall:=(List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq:j/ 64* 64+ j % 64= j:=by omega
  rw[hjeq,if_neg (show j≠ 0 by omega),beq_iff_eq]at hall
  have hvalid:∀d∈ rows34,ValidRow d∧4* d.p ^ 2< j* 131072:=by
   intro d hd
   have h4:=of_decide_eq_true ((List.all_eq_true.mp rows34_lt131072) d hd)
   exact⟨row34_valid d hd,by omega⟩
  have hbits:∀d∈ rows34,d.mask.testBit ((j* 131072+ k) % d.p)= true:=by
   intro d hd
   rw[hjk]
   cases hb':d.mask.testBit (D % d.p) with
   | true=> rfl
   | false=>
    obtain⟨hvd,h4b⟩:=hvalid d hd
    obtain⟨hp,ho,ht⟩:=int_split_of_bit hvd hb'
    exact absurd ht (hno d.p hp ho (by omega))
  have hk':=step1_keeps (j* 131072) k hk rows34 hvalid hbits ((tile 4 9 16) &&& (2 ^ 131072 - 1)) hm
  rw[hall]at hk'
  exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
private structure QRRow where
 p:ℕ
 depth:ℕ
 mqr:ℕ
 mnqr:ℕ
 deriving DecidableEq
private def ValidQRRow(d:QRRow):Prop:=
 d.p.Prime∧d.p≠ 2∧4* d.p ^ 2< 1652555776∧512+ d.p≤ d.p* 2 ^ d.depth∧
 (∀r:Fin d.p,d.mqr.testBit r.val= false ↔ (0< r.val∧∃t:Fin d.p,(t.val ^ 2) % d.p= r.val))∧
 (∀r:Fin d.p,d.mnqr.testBit r.val= false ↔ (0< r.val∧d.mqr.testBit r.val= true))
private instance (d:QRRow):Decidable (ValidQRRow d):=by unfold ValidQRRow;infer_instance
private def qrRows25:List QRRow:=[
 ⟨3,8,5,3⟩,
 ⟨5,7,13,19⟩,
 ⟨7,7,105,23⟩,
 ⟨11,6,1477,571⟩,
 ⟨13,6,2533,5659⟩,
 ⟨17,5,23785,107287⟩,
 ⟨19,5,324877,199411⟩,
 ⟨23,5,8047777,340831⟩,
 ⟨29,5,204397837,332473075⟩,
 ⟨31,5,1843574857,303908791⟩,
 ⟨37,4,41370444133,96068509339⟩,
 ⟨41,4,328519579849,1870503675703⟩,
 ⟨43,4,5117392458157,3678700564051⟩,
 ⟨47,4,136111353015329,4626135339999⟩,
 ⟨53,4,3697175711994157,5310023542746835⟩,
 ⟨59,4,420134283961986373,156326468341437115⟩,
 ⟨61,4,642916798280633797,1662926210933060155⟩,
 ⟨67,4,85765845717156641197,61808106872519771731⟩,
 ⟨71,4,2341131200001827039361,20052041432995567487⟩,
 ⟨73,4,384875580742593342625,9059857384996697084767⟩,
 ⟨79,3,514530376159922758013129,89932533647391829339959⟩,
 ⟨83,3,6760295319107447612563813,2911111237809585785085595⟩,
 ⟨89,3,92163013807473543562719433,526807005835216593886842679⟩,
 ⟨97,3,6380052750319376475725948065,152076272278209298711361952607⟩,
 ⟨101,3,984868415575749434490170416525,1550432784880709368503235994227⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev qrRows25_cert:qrRows25.all (fun d=> decide (ValidQRRow d))= true:=by
 decide+kernel
private abbrev qrRow_valid(d:QRRow) (hd:d∈ qrRows25):ValidQRRow d:=
 of_decide_eq_true ((List.all_eq_true.mp qrRows25_cert) d hd)
private lemma int_split_of_qr_bit{L q:ℕ} {d:QRRow}(h:ValidQRRow d)
  (hL:L % d.p≠ 0)
  (hbit:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit (q % d.p)= false):
  d.p.Prime∧d.p≠ 2∧4* d.p ^ 2< 1652555776∧
   ∃t:ℤ,¬(d.p:ℤ)∣ t∧(d.p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ):=by
 obtain⟨hp,ho,h4,_,hmqr,hmnqr⟩:=h
 have:Fact d.p.Prime:=⟨hp⟩
 let a:ℕ:=d.p - L % d.p
 have ha_lt:a< d.p:=by
  have:=Nat.mod_lt L hp.pos
  dsimp[a];omega
 have ha_pos:0< a:=by
  have:=Nat.mod_lt L hp.pos
  dsimp[a];omega
 have ha_mod:(a:ZMod d.p)= -(L:ZMod d.p):=by
  have h1:a+ L % d.p= d.p:=by have:=Nat.mod_lt L hp.pos;dsimp[a];omega
  have h2:((a+ L % d.p:ℕ):ZMod d.p)= 0:=by rw[h1,ZMod.natCast_self]
  have h3:((L % d.p:ℕ):ZMod d.p)= (L:ZMod d.p):=ZMod.natCast_mod L d.p
  push_cast at h2
  rw[h3]at h2
  exact eq_neg_of_add_eq_zero_left h2
 have ha_nz:(a:ZMod d.p)≠ 0:=by
  intro hz
  have:=(ZMod.natCast_eq_zero_iff a d.p).mp hz
  exact absurd (Nat.le_of_dvd ha_pos this) (not_le_of_gt ha_lt)
 have hsq_prod:∃u:ZMod d.p,u≠ 0∧u ^ 2= (a:ZMod d.p)* (q:ZMod d.p):=by
  cases hLbit:d.mqr.testBit a with
  | false=>
   have hbit':d.mqr.testBit (q % d.p)= false:=by
    simpa only[a,hLbit,↓reduceIte] using hbit
   obtain⟨_,t1,ht1⟩:=(hmqr ⟨a,ha_lt⟩).mp hLbit
   obtain⟨hqpos,t2,ht2⟩:=(hmqr ⟨q % d.p,Nat.mod_lt _ hp.pos⟩).mp hbit'
   dsimp only at hqpos
   have ht1Z:((t1.val:ZMod d.p) ^ 2)= (a:ZMod d.p):=by
    have h':((t1.val ^ 2 % d.p:ℕ):ZMod d.p)= (a:ZMod d.p):=by rw[ht1]
    rw[ZMod.natCast_mod]at h'
    simpa using h'
   have ht2Z:((t2.val:ZMod d.p) ^ 2)= (q:ZMod d.p):=by
    have h':((t2.val ^ 2 % d.p:ℕ):ZMod d.p)= ((q % d.p:ℕ):ZMod d.p):=by rw[ht2]
    rw[ZMod.natCast_mod,ZMod.natCast_mod]at h'
    simpa using h'
   have hq_nz:(q:ZMod d.p)≠ 0:=by
    intro hz
    have:=(ZMod.natCast_eq_zero_iff q d.p).mp hz
    exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
   refine⟨(t1.val:ZMod d.p)* (t2.val:ZMod d.p),?_,?_⟩
   ·intro h0
    have:((t1.val:ZMod d.p)* (t2.val:ZMod d.p)) ^ 2= 0:=by rw[h0];ring
    rw[mul_pow,ht1Z,ht2Z]at this
    exact mul_ne_zero ha_nz hq_nz this
   ·rw[mul_pow,ht1Z,ht2Z]
  | true=>
   have hbit':d.mnqr.testBit (q % d.p)= false:=by
    simpa only[a,hLbit,Bool.true_eq_false,↓reduceIte] using hbit
   obtain⟨hqpos,hqmqr⟩:=(hmnqr ⟨q % d.p,Nat.mod_lt _ hp.pos⟩).mp hbit'
   dsimp only at hqpos hqmqr
   have hq_nz:(q:ZMod d.p)≠ 0:=by
    intro hz
    have:=(ZMod.natCast_eq_zero_iff q d.p).mp hz
    exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
   have hnot_sq:∀x:ℕ,x< d.p → 0< x → d.mqr.testBit x= true →¬IsSquare (x:ZMod d.p):=by
    intro x hxlt hxpos hxbit ⟨r,hr⟩
    have hr_eq:(r.val ^ 2) % d.p= x:=by
     have hz:((r.val ^ 2:ℕ):ZMod d.p)= (x:ZMod d.p):=by
      push_cast;rw[ZMod.natCast_zmod_val,sq,← hr]
     have hmod:=congrArg ZMod.val hz
     rw[ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hxlt]at hmod
     exact hmod
    have hfalse:=(hmqr ⟨x,hxlt⟩).mpr ⟨hxpos,⟨r.val,r.val_lt⟩,hr_eq⟩
    rw[hxbit]at hfalse
    exact Bool.noConfusion hfalse
   have ha_nsq:¬IsSquare ((a:ℤ):ZMod d.p):=by
    simpa using hnot_sq a ha_lt ha_pos hLbit
   have hq_nsq:¬IsSquare (((q % d.p:ℕ):ℤ):ZMod d.p):=by
    simpa using hnot_sq (q % d.p) (Nat.mod_lt _ hp.pos) hqpos hqmqr
   have hla:legendreSym d.p (a:ℤ)= -1:=
    (legendreSym.eq_neg_one_iff d.p).mpr ha_nsq
   have hlq:legendreSym d.p ((q % d.p:ℕ):ℤ)= -1:=
    (legendreSym.eq_neg_one_iff d.p).mpr hq_nsq
   have hlprod:legendreSym d.p ((a:ℤ)* ((q % d.p:ℕ):ℤ))= 1:=by
    rw[legendreSym.mul,hla,hlq];norm_num
   have hsqZ:IsSquare (((a:ℤ)* ((q % d.p:ℕ):ℤ):ℤ):ZMod d.p):=
    (legendreSym.eq_one_iff d.p (by
     push_cast;exact mul_ne_zero ha_nz hq_nz)).mp hlprod
   obtain⟨u,hu⟩:=hsqZ
   push_cast at hu
   refine⟨u,?_,by rw[sq,← hu]⟩
   intro h0
   rw[h0,mul_zero]at hu
   exact mul_ne_zero ha_nz hq_nz hu
 obtain⟨u,hu0,husq⟩:=hsq_prod
 rw[ha_mod,neg_mul]at husq
 refine⟨hp,ho,h4,(u.val:ℤ),?_,?_⟩
 ·intro hd
  have hz:((u.val:ℤ):ZMod d.p)= 0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw[Int.cast_natCast,ZMod.natCast_zmod_val]at hz
  exact hu0 hz
 ·apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw[ZMod.natCast_zmod_val,husq,neg_add_cancel]
private def tiledQRRows(ds:List QRRow):List (ℕ×ℕ×ℕ×ℕ):=
 ds.map fun d=> (d.p,d.mqr,tile d.p d.mqr d.depth,tile d.p d.mnqr d.depth)
private def stepQR(L qmin:ℕ):List (ℕ×ℕ×ℕ×ℕ) → ℕ → ℕ
 | [],s=> s
 | (p,mqr,tqr,tnqr)::rest,s=>
  if s= 0 then 0 else
  let rem:=L % p
  if rem= 0 then stepQR L qmin rest s
  else
   let tmask:=if mqr.testBit (p - rem)= false then tqr else tnqr
   stepQR L qmin rest (s &&& (tmask>>> (qmin % p)))
private lemma stepQR_keeps(L qmin k:ℕ) (hk:k< 512)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* (qmin+ k):ℕ):ℤ))):
  ∀(ds:List QRRow),(∀d∈ ds,ValidQRRow d) →
   ∀s:ℕ,s.testBit k= true → (stepQR L qmin (tiledQRRows ds) s).testBit k= true:=by
 intro ds
 induction ds with
 | nil=>
  intro _ s hs;exact hs
 | cons d rest ih=>
  intro hv s hs
  have hs_ne:s≠ 0:=by intro h0;rw[h0]at hs;simp at hs
  simp only[tiledQRRows,List.map_cons,stepQR,if_neg hs_ne]
  by_cases hrem:L % d.p= 0
  ·rw[if_pos hrem]
   exact ih (fun x hx=> hv x (by simp[hx])) s hs
  ·rw[if_neg hrem]
   have hd:=hv d (by simp)
   have hbit:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit ((qmin+ k) % d.p)= true:=by
    cases hb:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit ((qmin+ k) % d.p) with
    | true=> rfl
    | false=>
     obtain⟨hp,ho,h4,ht⟩:=int_split_of_qr_bit hd hrem hb
     exact absurd ht (hno d.p hp ho h4)
   have hK:((if d.mqr.testBit (d.p - L % d.p)= false then tile d.p d.mqr d.depth else tile d.p d.mnqr d.depth)>>> (qmin % d.p)).testBit k= true:=by
    have hmod:(qmin % d.p+ k) % d.p= (qmin+ k) % d.p:=by simp[Nat.add_mod]
    have hlt:=Nat.mod_lt qmin hd.1.pos
    have hwidth:=hd.2.2.2.1
    split_ifs at hbit ⊢
    ·have ht:=tile_keeps d.p d.mqr d.depth (qmin % d.p+ k) (by omega) (by rw[hmod];exact hbit)
     simpa[Nat.testBit_shiftRight] using ht
    ·have ht:=tile_keeps d.p d.mnqr d.depth (qmin % d.p+ k) (by omega) (by rw[hmod];exact hbit)
     simpa[Nat.testBit_shiftRight] using ht
   exact ih (fun x hx=> hv x (by simp[hx])) _ (by simp[hs,hK])
private def oddPrimes86:List ℕ:=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449]
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_complete:
  ∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → p∈ oddPrimes86:=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_pw:oddPrimes86.Pairwise (·< ·):=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_gt2:oddPrimes86.all (fun p=> decide (2< p))= true:=by decide+kernel
private def minTail:List ℕ → ℕ → ℕ
 | _,0=> 1
 | [],_+ 1=> 0
 | p::ps,k+ 1=> p* minTail ps k
private lemma minTail_le_odd_prod:
  ∀(l:List ℕ),
   l.Pairwise (·< ·) →
   (∀x∈ l,x≤ 449) →
   (∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀a∈ l,a≤ p → p∈ l)) →
   ∀(qs:List ℕ),
    qs.Pairwise (·< ·) →
    (∀q∈ qs,q.Prime∧q≠ 2) →
    (∀a∈ l.head?,∀q∈ qs,a≤ q) →
    minTail l qs.length≤ qs.prod:=by
 intro l
 induction l with
 | nil=>
  intro _ _ _ qs _ _ _
  cases qs with
  | nil=> simp[minTail]
  | cons _ _=> simp[minTail]
 | cons a rest ih=>
  intro hpw hle449 hcomp qs hqpw hqpr hge
  cases qs with
  | nil=> simp[minTail]
  | cons q qrest=>
   simp only[List.length_cons,minTail,List.prod_cons]
   have haq:a≤ q:=hge a rfl q (by simp)
   have hpw_rest:=(List.pairwise_cons.mp hpw).2
   have hqpw_rest:=(List.pairwise_cons.mp hqpw).2
   have hle449_rest:∀x∈ rest,x≤ 449:=fun x hx=> hle449 x (by simp[hx])
   have hcomp_rest:∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀b∈ rest,b≤ p → p∈ rest):=by
    intro p hp449 hpr ho b hb hbp
    have hab:a< b:=(List.pairwise_cons.mp hpw).1 b hb
    have hmem:p∈ a::rest:=hcomp p hp449 hpr ho a (by simp) (by omega)
    rcases List.mem_cons.mp hmem with rfl | hrest
    ·omega
    ·exact hrest
   have hge_rest:∀b∈ rest.head?,∀r∈ qrest,b≤ r:=by
    intro b hb r hr
    cases rest with
    | nil=> simp at hb
    | cons b' rest'=>
     simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
     subst b'
     have hqr:q< r:=(List.pairwise_cons.mp hqpw).1 r hr
     have hb449:b≤ 449:=hle449_rest b (by simp)
     by_contra! hlt
     have hr449:r≤ 449:=by omega
     have hr_pr:=hqpr r (by simp[hr])
     have hr_mem:r∈ a::b::rest':=hcomp r hr449 hr_pr.1 hr_pr.2 a (by simp) (by omega)
     rcases List.mem_cons.mp hr_mem with rfl | hr_rest
     ·omega
     ·rcases List.mem_cons.mp hr_rest with rfl | hr'
      ·omega
      ·have:=(List.pairwise_cons.mp hpw_rest).1 r hr'
       omega
   exact Nat.mul_le_mul haq (ih hpw_rest hle449_rest hcomp_rest qrest hqpw_rest
    (fun x hx=> hqpr x (by simp[hx])) hge_rest)
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_le449:oddPrimes86.all (fun p=> decide (p≤ 449))= true:=by decide+kernel
private def checkRangeSlices(tqr:List (ℕ×ℕ×ℕ×ℕ)) (L qmin qmax:ℕ):ℕ → Bool
 | 0=> true
 | fuel+ 1=>
  if qmax< qmin then true else
  let w:=min 512 (qmax - qmin+ 1)
  stepQR L qmin tqr (2 ^ w - 1)== 0 &&
  checkRangeSlices tqr L (qmin+ 512) qmax fuel
private def checkRange(tqr:List (ℕ×ℕ×ℕ×ℕ)) (L qmin qmax:ℕ):Bool:=
 if qmax< qmin then true else
 let width:=qmax - qmin+ 1
 if 16384< width then false else
 checkRangeSlices tqr L qmin qmax 32
private def checkDFS(tqr:List (ℕ×ℕ×ℕ×ℕ)) (maxD:ℕ):
  List ℕ → ℕ → ℕ → ℕ → Bool
 | _,0,curL,lo_q=>
  let qmin:=max lo_q ((1652555776+ curL - 1)/ curL)
  let qmax:=maxD/ curL
  checkRange tqr curL qmin qmax
 | [],_+ 1,_,_=> true
 | p::rest,rem+ 1,curL,lo_q=>
  if maxD< curL* minTail (p::rest) (rem+ 2) then true
  else
   checkDFS tqr maxD rest rem (curL* p) (p+ 2) &&
   checkDFS tqr maxD rest (rem+ 1) curL lo_q
private def runWindow(mult r maxD:ℕ):Bool:=
 let tqr:=tiledQRRows qrRows25
 checkDFS tqr maxD oddPrimes86 (r - 1) mult 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_8:runWindow 1 8 7500000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_9:runWindow 1 9 34000000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_10:runWindow 1 10 152000000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_7:runWindow 4 7 7500000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_8:runWindow 4 8 34000000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_9:runWindow 4 9 152000000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_10:runWindow 4 10 676000000000= true:=by decide+kernel
private lemma checkRangeSlices_sound(L qmax:ℕ):
  ∀(fuel qmin q:ℕ),
   qmin≤ q → q≤ qmax → q< qmin+ 512* fuel →
   checkRangeSlices (tiledQRRows qrRows25) L qmin qmax fuel= true →
   (∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
    ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ))) →
   False:=by
 intro fuel
 induction fuel with
 | zero=>
  intro qmin q h1 _ h3 _ _
  omega
 | succ fuel ih=>
  intro qmin q h1 h2 h3 hchk hno
  dsimp only[checkRangeSlices]at hchk
  have hnotlt:¬qmax< qmin:=by omega
  rw[if_neg hnotlt,Bool.and_eq_true,beq_iff_eq]at hchk
  obtain⟨hstep,hrest⟩:=hchk
  by_cases hlt:q< qmin+ 512
  ·let k:=q - qmin
   have hqk:qmin+ k= q:=by omega
   have hk_lt:k< min 512 (qmax - qmin+ 1):=by omega
   have hk_bit:(2 ^ min 512 (qmax - qmin+ 1) - 1).testBit k= true:=by simp[hk_lt]
   have hk':=stepQR_keeps L qmin k (by omega) (by rw[hqk];exact hno) qrRows25 qrRow_valid
    (2 ^ min 512 (qmax - qmin+ 1) - 1) hk_bit
   rw[hstep]at hk'
   exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  ·exact ih (qmin+ 512) q (by omega) h2 (by omega) hrest hno
private lemma checkRange_sound{L qmin qmax q:ℕ}
  (hqmin:qmin≤ q) (hqmax:q≤ qmax)
  (hchk:checkRange (tiledQRRows qrRows25) L qmin qmax= true)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ))):False:=by
 dsimp only[checkRange]at hchk
 have hnotlt:¬qmax< qmin:=by omega
 rw[if_neg hnotlt]at hchk
 have hw:¬16384< qmax - qmin+ 1:=by
  intro hbig
  rw[if_pos hbig]at hchk
  exact Bool.noConfusion hchk
 rw[if_neg hw]at hchk
 exact checkRangeSlices_sound L qmax 32 qmin q hqmin hqmax (by omega) hchk hno
private lemma checkDFS_sound(maxD:ℕ):
  ∀(l:List ℕ),
   l.Pairwise (·< ·) →
   (∀x∈ l,x≤ 449) →
   (∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀a∈ l,a≤ p → p∈ l)) →
   ∀(rem curL lo_q:ℕ),
    0< curL →
    checkDFS (tiledQRRows qrRows25) maxD l rem curL lo_q= true →
    ∀(sub:List ℕ) (p_last q:ℕ),
     sub.Sublist l →
     sub.length= rem →
     (sub++ [p_last]).Pairwise (·< ·) →
     (∀x∈ sub++ [p_last],x.Prime∧x≠ 2) →
     (∀a∈ l.head?,∀x∈ sub++ [p_last],a≤ x) →
     lo_q≤ p_last →
     p_last≤ q →
     1652555776≤ curL* sub.prod* q →
     curL* sub.prod* q≤ maxD →
     (∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
      ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((curL* sub.prod* q:ℕ):ℤ))) →
     False:=by
 intro l
 induction l with
 | nil=>
  intro _ _ _ rem curL lo_q hcur hchk sub p_last q hsub hlen _ _ _ hlo hpq hDlo hDhi hno
  cases hsub
  simp at hlen
  subst hlen
  simp only[List.prod_nil,mul_one]at hDlo hDhi hno
  dsimp only[checkDFS]at hchk
  have hqmin:max lo_q ((1652555776+ curL - 1)/ curL)≤ q:=by
   apply max_le (le_trans hlo hpq)
   exact(Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
  have hqmax:q≤ maxD/ curL:=Nat.le_div_iff_mul_le hcur |>.mpr (by rw[mul_comm];exact hDhi)
  exact checkRange_sound hqmin hqmax hchk hno
 | cons a rest ih=>
  intro hpw hle449 hcomp rem curL lo_q hcur hchk sub p_last q hsub hlen hqpw hqpr hge hlo hpq hDlo hDhi hno
  cases rem with
  | zero=>
   have hsub_nil:sub= []:=List.eq_nil_of_length_eq_zero hlen
   subst hsub_nil
   simp only[List.prod_nil,mul_one]at hDlo hDhi hno
   dsimp only[checkDFS]at hchk
   have hqmin:max lo_q ((1652555776+ curL - 1)/ curL)≤ q:=by
    apply max_le (le_trans hlo hpq)
    exact(Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
   have hqmax:q≤ maxD/ curL:=Nat.le_div_iff_mul_le hcur |>.mpr (by rw[mul_comm];exact hDhi)
   exact checkRange_sound hqmin hqmax hchk hno
  | succ rem'=>
   dsimp only[checkDFS]at hchk
   have hmin_le:minTail (a::rest) (rem'+ 2)≤ (sub++ [p_last]).prod:=by
    have hlen_app:(sub++ [p_last]).length= rem'+ 2:=by simp[hlen]
    rw[← hlen_app]
    exact minTail_le_odd_prod (a::rest) hpw hle449 hcomp (sub++ [p_last]) hqpw hqpr hge
   have hprod_le:(sub++ [p_last]).prod≤ sub.prod* q:=by
    rw[List.prod_append,List.prod_singleton]
    exact Nat.mul_le_mul_left _ hpq
   have hnot_prune:¬maxD< curL* minTail (a::rest) (rem'+ 2):=by
    have:curL* minTail (a::rest) (rem'+ 2)≤ curL* sub.prod* q:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left curL (hmin_le.trans hprod_le)
    omega
   rw[if_neg hnot_prune,Bool.and_eq_true]at hchk
   obtain⟨hchk1,hchk2⟩:=hchk
   have hpw_rest:=(List.pairwise_cons.mp hpw).2
   have hle449_rest:∀x∈ rest,x≤ 449:=fun x hx=> hle449 x (by simp[hx])
   have hcomp_rest:∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀b∈ rest,b≤ p → p∈ rest):=by
    intro p hp449 hpr ho b hb hbp
    have hab:a< b:=(List.pairwise_cons.mp hpw).1 b hb
    have hmem:p∈ a::rest:=hcomp p hp449 hpr ho a (by simp) (by omega)
    rcases List.mem_cons.mp hmem with rfl | hrest
    ·omega
    ·exact hrest
   cases hsub with
   | cons _ hsub'=>
    have hge_rest:∀b∈ rest.head?,∀x∈ sub++ [p_last],b≤ x:=by
     intro b hb x hx
     cases rest with
     | nil=> simp at hb
     | cons b' rest'=>
      simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
      subst b'
      have hb449:b≤ 449:=hle449_rest b (by simp)
      have hax:a≤ x:=hge a rfl x hx
      have hane:a≠ x:=by
       rcases List.mem_append.mp hx with hxs | hxp
       ·have hx_rest:x∈ b::rest':=hsub'.subset hxs
        have:=(List.pairwise_cons.mp hpw).1 x hx_rest
        omega
       ·simp only[List.mem_singleton]at hxp
        cases sub with
        | nil=> simp at hlen
        | cons y ys=>
         have hy_rest:y∈ b::rest':=hsub'.subset (by simp)
         have hay:a< y:=(List.pairwise_cons.mp hpw).1 y hy_rest
         have hyp:y< p_last:=(List.pairwise_cons.mp hqpw).1 p_last (by simp)
         omega
      by_contra! hlt
      have hxpr:=hqpr x hx
      have hx_mem:x∈ a::b::rest':=hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) hax
      rcases List.mem_cons.mp hx_mem with rfl | hx_rest
      ·exact hane rfl
      ·rcases List.mem_cons.mp hx_rest with rfl | hx'
       ·omega
       ·have:=(List.pairwise_cons.mp hpw_rest).1 x hx'
        omega
    exact ih hpw_rest hle449_rest hcomp_rest (rem'+ 1) curL lo_q hcur hchk2
     sub p_last q hsub' hlen hqpw hqpr hge_rest hlo hpq hDlo hDhi hno
   | cons_cons _ hsub'=>
    rename_i sub'
    have ha_pr:=hqpr a (by simp)
    have ha_pos:0< a:=ha_pr.1.pos
    have hlen':sub'.length= rem':=by simpa using hlen
    have hqpw':(sub'++ [p_last]).Pairwise (·< ·):=(List.pairwise_cons.mp hqpw).2
    have hqpr':∀x∈ sub'++ [p_last],x.Prime∧x≠ 2:=fun x hx=> hqpr x (by simp[hx])
    have ha_lt_p:a< p_last:=(List.pairwise_cons.mp hqpw).1 p_last (by simp)
    have ha_odd:a % 2= 1:=Nat.odd_iff.mp (ha_pr.1.odd_of_ne_two ha_pr.2)
    have hp_pr:=hqpr p_last (by simp)
    have hp_odd:p_last % 2= 1:=Nat.odd_iff.mp (hp_pr.1.odd_of_ne_two hp_pr.2)
    have hlo':a+ 2≤ p_last:=by omega
    have hge_rest:∀b∈ rest.head?,∀x∈ sub'++ [p_last],b≤ x:=by
     intro b hb x hx
     cases rest with
     | nil=> simp at hb
     | cons b' rest'=>
      simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
      subst b'
      have hb449:b≤ 449:=hle449_rest b (by simp)
      have hax:a< x:=(List.pairwise_cons.mp hqpw).1 x hx
      by_contra! hlt
      have hxpr:=hqpr' x hx
      have hx_mem:x∈ a::b::rest':=hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) (by omega)
      rcases List.mem_cons.mp hx_mem with rfl | hx_rest
      ·omega
      ·rcases List.mem_cons.mp hx_rest with rfl | hx'
       ·omega
       ·have:=(List.pairwise_cons.mp hpw_rest).1 x hx'
        omega
    have hmul_eq:curL* (a::sub').prod* q= (curL* a)* sub'.prod* q:=by
     rw[List.prod_cons];ring
    rw[hmul_eq]at hDlo hDhi hno
    exact ih hpw_rest hle449_rest hcomp_rest rem' (curL* a) (a+ 2) (Nat.mul_pos hcur ha_pos) hchk1
     sub' p_last q hsub' hlen' hqpw' hqpr' hge_rest hlo' hpq hDlo hDhi hno
private lemma sublist_of_sorted_subset{l s:List ℕ}(hl:l.Pairwise (·< ·)) (hs:s.Pairwise (·< ·))
  (hsub:∀x∈ s,x∈ l):s.Sublist l:=by
 induction l generalizing s with
 | nil=>
  cases s with
  | nil=> exact List.Sublist.slnil
  | cons x _=> exact absurd (hsub x (by simp)) (by simp)
 | cons a rest ih=>
  have hpw_rest:=(List.pairwise_cons.mp hl).2
  cases s with
  | nil=> exact List.nil_sublist _
  | cons x xs=>
   have hxmem:=hsub x (by simp)
   rcases List.mem_cons.mp hxmem with rfl | hxrest
   ·apply List.Sublist.cons_cons
    apply ih hpw_rest (List.pairwise_cons.mp hs).2
    intro y hy
    have hxy:x< y:=(List.pairwise_cons.mp hs).1 y hy
    rcases List.mem_cons.mp (hsub y (by simp[hy])) with rfl | hyr
    ·omega
    ·exact hyr
   ·apply List.Sublist.cons
    apply ih hpw_rest hs
    intro y hy
    have hax:a< x:=(List.pairwise_cons.mp hl).1 x hxrest
    have hxy:x≤ y:=by
     rcases List.mem_cons.mp hy with rfl | hy'
     ·exact le_refl _
     ·exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy')
    rcases List.mem_cons.mp (hsub y hy) with rfl | hyr
    ·omega
    ·exact hyr
private lemma mult_odd_prod_dvd{mult D:ℕ}(hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult):
  mult* (((Nat.primeFactors D).filter (·≠ 2)).sort (·≤ ·)).prod∣ D:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqmem:∀x,x∈ qs ↔ x∈ S:=fun x=> Finset.mem_sort (·≤ ·)
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2∧x∣ D:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((hqmem x).mp hx)
  have hpf:=Nat.mem_primeFactors.mp hxS.1
  exact⟨hpf.1,hxS.2,hpf.2.1⟩
 have hcop_list:∀(y:ℕ) (l:List ℕ),(∀z∈ l,y.Coprime z) → y.Coprime l.prod:=by
  intro y l
  induction l with
  | nil=> intro _;simp
  | cons z zs ih=>
   intro hz
   rw[List.prod_cons]
   exact(hz z (by simp)).mul_right (ih fun w hw=> hz w (by simp[hw]))
 have hcop_prod:∀l:List ℕ,l.Nodup → (∀x∈ l,x.Prime∧x≠ 2∧x∣ D) → l.prod∣ D:=by
  intro l
  induction l with
  | nil=> intro _ _;exact one_dvd D
  | cons x xs ih=>
   intro hnd hx
   obtain⟨hxnot,hxsnd⟩:=List.nodup_cons.mp hnd
   have hxd:=(hx x (by simp)).2.2
   have hxsd:=ih hxsnd (fun y hy=> hx y (by simp[hy]))
   have hcop:Nat.Coprime x xs.prod:=by
    apply hcop_list
    intro y hy
    have hxpr:=(hx x (by simp)).1
    have hypr:=(hx y (by simp[hy])).1
    exact(Nat.coprime_primes hxpr hypr).mpr (fun heq=> hxnot (heq▸ hy))
   rw[List.prod_cons]
   exact hcop.mul_dvd_of_dvd_of_dvd hxd hxsd
 have hqd:qs.prod∣ D:=hcop_prod qs (S.sort_nodup (·≤ ·)) hqpr
 have hcop_m:Nat.Coprime mult qs.prod:=by
  apply hcop_list
  intro x hx
  have hxpr:=(hqpr x hx).1
  exact((Nat.Prime.coprime_iff_not_dvd hxpr).mpr (hmult_pow2 x hxpr (hqpr x hx).2.1)).symm
 exact hcop_m.mul_dvd_of_dvd_of_dvd hmult_dvd hqd
private lemma pairwise_lt_of_le_nodup:∀{l:List ℕ},l.Pairwise (·≤ ·) → l.Nodup → l.Pairwise (·< ·)
 | [],_,_=> List.Pairwise.nil
 | a::as,hle,hnd=> by
  rw[List.pairwise_cons]at hle ⊢
  rw[List.nodup_cons]at hnd
  exact⟨fun b hb=> lt_of_le_of_ne (hle.1 b hb) (fun h=> hnd.1 (h▸ hb)),
   pairwise_lt_of_le_nodup hle.2 hnd.2⟩
def primorialOdd(r:ℕ):ℕ:=minTail oddPrimes86 r
theorem mult_primorialOdd_le{mult r D:ℕ}(hDpos:0< D) (hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult)
  (hrcard:r≤ ((Nat.primeFactors D).filter (·≠ 2)).card):
  mult* primorialOdd r≤ D:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqlen:qs.length= S.card:=by simp[qs,S]
 have hqpw:qs.Pairwise (·< ·):=
  pairwise_lt_of_le_nodup (Finset.pairwise_sort S (·≤ ·)) (S.sort_nodup (·≤ ·))
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((Finset.mem_sort (·≤ ·)).mp hx)
  exact⟨(Nat.mem_primeFactors.mp hxS.1).1,hxS.2⟩
 have htake_len:(qs.take r).length= r:=by
  dsimp only[S]at hqlen
  rw[List.length_take,hqlen];omega
 have htake_pw:(qs.take r).Pairwise (·< ·):=hqpw.sublist (List.take_sublist r qs)
 have htake_pr:∀x∈ qs.take r,x.Prime∧x≠ 2:=
  fun x hx=> hqpr x (List.mem_of_mem_take hx)
 have htake_ge:∀a∈ oddPrimes86.head?,∀x∈ qs.take r,a≤ x:=by
  intro a ha x hx
  simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
  subst ha
  have hxpr:=htake_pr x hx
  have:=hxpr.1.two_le;omega
 have hmin:primorialOdd r≤ (qs.take r).prod:=by
  unfold primorialOdd
  conv_lhs=> rw[← htake_len]
  exact minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
   (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
   (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
   (qs.take r) htake_pw htake_pr htake_ge
 have hprod_le:(qs.take r).prod≤ qs.prod:=by
  have hsp:=List.take_append_drop r qs
  have hdrop_pos:1≤ (qs.drop r).prod:=by
   apply Nat.succ_le_of_lt
   apply List.prod_pos
   intro x hx
   exact(hqpr x (List.mem_of_mem_drop hx)).1.pos
  calc(qs.take r).prod= (qs.take r).prod* 1:=(mul_one _).symm
    _≤ (qs.take r).prod* (qs.drop r).prod:=Nat.mul_le_mul_left _ hdrop_pos
    _= (qs.take r++ qs.drop r).prod:=(List.prod_append).symm
    _= qs.prod:=by rw[hsp]
 have hdvd:mult* qs.prod∣ D:=mult_odd_prod_dvd hmult_dvd hmult_pow2
 exact(Nat.mul_le_mul_left mult (hmin.trans hprod_le)).trans (Nat.le_of_dvd hDpos hdvd)
set_option maxRecDepth 100000 in
private abbrev odd11_le40_complete:
  ∀p:ℕ,p≤ 40 → p.Prime → p≠ 2 → p∈ oddPrimes86.take 11:=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev odd11_card:(oddPrimes86.take 11).toFinset.card= 11:=by decide+kernel
theorem mult_primorialOdd11_pow41_le{mult D:ℕ}(hDpos:0< D) (hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult)
  (hrcard:11≤ ((Nat.primeFactors D).filter (·≠ 2)).card):
  mult* primorialOdd 11* 41 ^ (((Nat.primeFactors D).filter (·≠ 2)).card - 11)≤ D:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqlen:qs.length= S.card:=by simp[qs,S]
 have hqpw:qs.Pairwise (·< ·):=
  pairwise_lt_of_le_nodup (Finset.pairwise_sort S (·≤ ·)) (S.sort_nodup (·≤ ·))
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((Finset.mem_sort (·≤ ·)).mp hx)
  exact⟨(Nat.mem_primeFactors.mp hxS.1).1,hxS.2⟩
 have htake_len:(qs.take 11).length= 11:=by
  dsimp only[S]at hqlen
  rw[List.length_take,hqlen];omega
 have htake_pw:(qs.take 11).Pairwise (·< ·):=hqpw.sublist (List.take_sublist 11 qs)
 have htake_pr:∀x∈ qs.take 11,x.Prime∧x≠ 2:=
  fun x hx=> hqpr x (List.mem_of_mem_take hx)
 have htake_ge:∀a∈ oddPrimes86.head?,∀x∈ qs.take 11,a≤ x:=by
  intro a ha x hx
  simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
  subst ha
  have hxpr:=htake_pr x hx
  have:=hxpr.1.two_le;omega
 have hmin:primorialOdd 11≤ (qs.take 11).prod:=by
  unfold primorialOdd
  conv_lhs=> rw[← htake_len]
  exact minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
   (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
   (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
   (qs.take 11) htake_pw htake_pr htake_ge
 have hdrop_ge41:∀x∈ qs.drop 11,41≤ x:=by
  intro x hx
  by_contra! hlt41
  have hpw_app:(qs.take 11++ qs.drop 11).Pairwise (·< ·):=by
   rwa[List.take_append_drop]
  have hlt_x:∀y∈ qs.take 11,y< x:=fun y hy=>
   (List.pairwise_append.mp hpw_app).2.2 y hy x hx
  have hsub11:(qs.take 11++ [x]).toFinset⊆ (oddPrimes86.take 11).toFinset:=by
   intro y hy
   rw[List.mem_toFinset]at hy ⊢
   rcases List.mem_append.mp hy with hyt | hyx
   ·have hypr:=htake_pr y hyt
    have hylt:=hlt_x y hyt
    exact odd11_le40_complete y (by omega) hypr.1 hypr.2
   ·simp only[List.mem_singleton]at hyx
    rw[hyx]
    have hxpr:=hqpr x (List.mem_of_mem_drop hx)
    exact odd11_le40_complete x (by omega) hxpr.1 hxpr.2
  have hnd_app:(qs.take 11++ [x]).Nodup:=by
   rw[List.nodup_append]
   refine⟨(S.sort_nodup (·≤ ·)).sublist (List.take_sublist 11 qs),List.nodup_singleton x,?_⟩
   intro y hy z hz hEq
   simp only[List.mem_singleton]at hz
   rw[← hEq]at hz
   exact lt_irrefl _ (hz▸ hlt_x y hy)
  have hcard_le:=Finset.card_le_card hsub11
  rw[List.toFinset_card_of_nodup hnd_app,odd11_card]at hcard_le
  simp[htake_len]at hcard_le
 have hdrop_prod:41 ^ (S.card - 11)≤ (qs.drop 11).prod:=by
  have hlen_drop:(qs.drop 11).length= S.card - 11:=by rw[List.length_drop,hqlen]
  rw[← hlen_drop]
  have haux:∀l:List ℕ,(∀x∈ l,41≤ x) → 41 ^ l.length≤ l.prod:=by
   intro l
   induction l with
   | nil=> intro _;simp
   | cons y ys ih=>
    intro hy
    rw[List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (hy y (by simp)) (ih fun z hz=> hy z (by simp[hz]))
  exact haux (qs.drop 11) hdrop_ge41
 have hq_prod:(qs.take 11).prod* (qs.drop 11).prod= qs.prod:=by
  rw[← List.prod_append,List.take_append_drop]
 have hdvd:mult* qs.prod∣ D:=mult_odd_prod_dvd hmult_dvd hmult_pow2
 calc mult* primorialOdd 11* 41 ^ (S.card - 11)
     ≤ mult* (qs.take 11).prod* (qs.drop 11).prod:=
       Nat.mul_le_mul (Nat.mul_le_mul_left mult hmin) hdrop_prod
   _= mult* qs.prod:=by rw[mul_assoc,hq_prod]
   _≤ D:=Nat.le_of_dvd hDpos hdvd
set_option maxRecDepth 100000 in
private abbrev no_prime_450_456:∀k:Fin 7,¬(450+ k.val).Prime:=by decide+kernel
set_option maxRecDepth 16384 in
theorem window_false{mult r maxD D:ℕ}(hmult_pos:0< mult) (hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult)
  (hr:2≤ r)
  (hrcard:((Nat.primeFactors D).filter (·≠ 2)).card= r)
  (hDlo:1652555776≤ D) (hDhi:D≤ maxD)
  (hp449:mult* minTail oddPrimes86 (r - 2)* (449* 457)> maxD)
  (hchk:runWindow mult r maxD= true)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ))):False:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqlen:qs.length= r:=by simpa[qs,S] using hrcard
 have hqpw:qs.Pairwise (·< ·):=
  pairwise_lt_of_le_nodup (Finset.pairwise_sort S (·≤ ·)) (S.sort_nodup (·≤ ·))
 have hqmem:∀x,x∈ qs ↔ x∈ S:=fun x=> Finset.mem_sort (·≤ ·)
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((hqmem x).mp hx)
  exact⟨(Nat.mem_primeFactors.mp hxS.1).1,hxS.2⟩
 have hq_nonempty:qs≠ []:=by intro he;rw[he]at hqlen;simp at hqlen;omega
 let sub:=qs.dropLast
 let p_last:=qs.getLast hq_nonempty
 have hqeq:sub++ [p_last]= qs:=List.dropLast_append_getLast hq_nonempty
 have hsub_len:sub.length= r - 1:=by
  have:=congrArg List.length hqeq
  simp[hqlen]at this
  omega
 have hprod_dvd:mult* qs.prod∣ D:=mult_odd_prod_dvd hmult_dvd hmult_pow2
 have hprod_sub_dvd:mult* sub.prod∣ D:=by
  obtain⟨k,hk⟩:=hprod_dvd
  refine⟨p_last* k,?_⟩
  rw[hk,← hqeq,List.prod_append,List.prod_singleton]
  ring
 obtain⟨q,hDq⟩:=hprod_sub_dvd
 have hDpos:0< D:=by omega
 have hp_last_dvd_q:p_last∣ q:=by
  obtain⟨k,hk⟩:=hprod_dvd
  refine⟨k,?_⟩
  have h1:(mult* sub.prod)* (p_last* k)= (mult* sub.prod)* q:=by
   rw[← hDq,hk,← hqeq,List.prod_append,List.prod_singleton];ring
  have hms_pos:0< mult* sub.prod:=by
   apply Nat.mul_pos hmult_pos
   apply List.prod_pos
   intro x hx
   exact(hqpr x (hqeq▸ List.mem_append_left _ hx)).1.pos
  exact(Nat.mul_left_cancel hms_pos h1).symm
 have hq_pos:0< q:=by
  by_contra! hq0
  have:q= 0:=by omega
  rw[this,mul_zero]at hDq
  omega
 have hpq:p_last≤ q:=Nat.le_of_dvd hq_pos hp_last_dvd_q
 have hsub_le449:∀x∈ sub,x≤ 449:=by
  intro x hx
  by_contra! hgt449
  have hsub_ne:sub≠ []:=by intro he;rw[he]at hx;simp at hx
  let pre:=sub.dropLast
  let p_pen:=sub.getLast hsub_ne
  have hsub_eq:pre++ [p_pen]= sub:=List.dropLast_append_getLast hsub_ne
  have hpre_len:pre.length= r - 2:=by
   have:=congrArg List.length hsub_eq
   simp[hsub_len]at this
   omega
  have hsub_pw:sub.Pairwise (·< ·):=(List.pairwise_append.mp (hqeq▸ hqpw)).1
  have hx_le_pen:x≤ p_pen:=by
   rw[← hsub_eq]at hx hsub_pw
   rcases List.mem_append.mp hx with hxp | hxl
   ·exact Nat.le_of_lt ((List.pairwise_append.mp hsub_pw).2.2 x hxp p_pen (by simp))
   ·simp only[List.mem_singleton]at hxl;omega
  have hpen_lt_last:p_pen< p_last:=by
   have hpw':=List.pairwise_append.mp (hqeq▸ hqpw)
   exact hpw'.2.2 p_pen (List.getLast_mem hsub_ne) p_last (by simp)
  have hlast_pr:=hqpr p_last (hqeq▸ List.mem_append_right _ (by simp))
  have hpen_ge:449≤ p_pen:=by omega
  have hlast_ge:457≤ p_last:=by
   by_contra! hlt457
   have h:=no_prime_450_456 ⟨p_last - 450,by omega⟩
   have heq:450+ (p_last - 450)= p_last:=by omega
   rw[heq]at h
   exact h hlast_pr.1
  have hpre_prod:minTail oddPrimes86 (r - 2)≤ pre.prod:=by
   rw[← hpre_len]
   apply minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
    (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
    (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
    pre
   ·exact(List.pairwise_append.mp (hsub_eq▸ hsub_pw)).1
   ·intro y hy
    exact hqpr y (hqeq▸ List.mem_append_left _ (hsub_eq▸ List.mem_append_left _ hy))
   ·intro a ha y hy
    simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
    subst ha
    have hypr:=hqpr y (hqeq▸ List.mem_append_left _ (hsub_eq▸ List.mem_append_left _ hy))
    have:=hypr.1.two_le;omega
  have hprod_ge:mult* minTail oddPrimes86 (r - 2)* (449* 457)≤ mult* qs.prod:=by
   have hq_prod_eq:qs.prod= pre.prod* (p_pen* p_last):=by
    rw[← hqeq,← hsub_eq,List.prod_append,List.prod_append,List.prod_singleton,List.prod_singleton]
    ring
   calc mult* minTail oddPrimes86 (r - 2)* (449* 457)
       ≤ mult* pre.prod* (p_pen* p_last):=
         Nat.mul_le_mul (Nat.mul_le_mul_left mult hpre_prod) (Nat.mul_le_mul hpen_ge hlast_ge)
     _= mult* qs.prod:=by rw[hq_prod_eq];ring
  have hle_D:mult* qs.prod≤ D:=Nat.le_of_dvd hDpos hprod_dvd
  omega
 have hsub_sublist:sub.Sublist oddPrimes86:=by
  apply sublist_of_sorted_subset oddPrimes86_pw (List.pairwise_append.mp (hqeq▸ hqpw)).1
  intro x hx
  have hxpr:=hqpr x (hqeq▸ List.mem_append_left _ hx)
  exact oddPrimes86_complete x (hsub_le449 x hx) hxpr.1 hxpr.2
 have hge_all:∀a∈ oddPrimes86.head?,∀x∈ sub++ [p_last],a≤ x:=by
  intro a ha x hx
  simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
  subst ha
  have hxpr:=hqpr x (hqeq▸ hx)
  have:=hxpr.1.two_le;omega
 have hlo3:3≤ p_last:=by
  have hp:=hqpr p_last (hqeq▸ by simp)
  have:=hp.1.two_le;omega
 have hDlo':1652555776≤ mult* sub.prod* q:=by rw[← hDq];exact hDlo
 have hDhi':mult* sub.prod* q≤ maxD:=by rw[← hDq];exact hDhi
 have hno':∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((mult* sub.prod* q:ℕ):ℤ)):=by
  rw[← hDq];exact hno
 exact checkDFS_sound maxD oddPrimes86 oddPrimes86_pw
  (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
  (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
  (r - 1) mult 3 hmult_pos hchk sub p_last q hsub_sublist hsub_len (hqeq▸ hqpw)
  (hqeq▸ hqpr) hge_all hlo3 hpq hDlo' hDhi' hno'
set_option maxRecDepth 100000 in
theorem all_windows_false{D:ℕ}(hDlo:1652555776≤ D) (hnot32:¬32∣ D)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ)))
  (hcase:
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 7500000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 34000000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 7500000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 34000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 676000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 6∧D≤ 7500000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 34000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 152000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 676000000000)):False:=by
 have hnd1:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 1:=fun p hp _ hd=> hp.ne_one (Nat.dvd_one.mp hd)
 have hnd4:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 4:=by
  intro p hp ho hd
  have h2:p∣ 2 ^ 2:=by simpa using hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
 rcases hcase with⟨_,hr,hhi⟩ | ⟨_,hr,hhi⟩ | ⟨_,hr,hhi⟩ |
  ⟨h4,hr,hhi⟩ | ⟨h4,hr,hhi⟩ | ⟨h4,hr,hhi⟩ | ⟨h4,hr,hhi⟩ |
  ⟨h32,hr,hhi⟩ | ⟨h32,hr,hhi⟩ | ⟨h32,hr,hhi⟩ | ⟨h32,hr,hhi⟩
 ·exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_8 hno
 ·exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_9 hno
 ·exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_10 hno
 ·exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_7 hno
 ·exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_8 hno
 ·exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_9 hno
 ·exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_10 hno
 ·exact(hnot32 h32).elim
 ·exact(hnot32 h32).elim
 ·exact(hnot32 h32).elim
 ·exact(hnot32 h32).elim
end A003171Sieve
namespace A003171Cutoff
private lemma log_4D_mul_sqrt_le{D0 D:ℕ}(hD0:3≤ D0) (hD:D0≤ D):
  Real.sqrt (D0:ℝ)* Real.log ((4* D:ℕ):ℝ)≤
   Real.log ((4* D0:ℕ):ℝ)* Real.sqrt (D:ℝ):=by
 have hD0R:(0:ℝ)< (D0:ℝ):=by exact_mod_cast (show 0< D0 by omega)
 have hleR:(D0:ℝ)≤ (D:ℝ):=by exact_mod_cast hD
 have hs0:0< Real.sqrt (D0:ℝ):=Real.sqrt_pos.mpr hD0R
 let u:ℝ:=Real.sqrt ((D:ℝ)/ (D0:ℝ))
 have hu1:1≤ u:=by
  rw[Real.le_sqrt (by norm_num) (by positivity),one_pow,one_le_div hD0R]
  exact hleR
 have hu0:0< u:=by linarith
 have hcastD:((4* D:ℕ):ℝ)= ((4* D0:ℕ):ℝ)* u ^ 2:=by
  dsimp[u]
  rw[Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
 have hlogD:Real.log ((4* D:ℕ):ℝ)= Real.log ((4* D0:ℕ):ℝ)+ 2* Real.log u:=by
  rw[hcastD,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num
 have hlogu:Real.log u≤ u - 1:=Real.log_le_sub_one_of_pos hu0
 have hlog4D0_ge2:(2:ℝ)≤ Real.log ((4* D0:ℕ):ℝ):=by
  have h12:(12:ℝ)≤ ((4* D0:ℕ):ℝ):=by exact_mod_cast (show 12≤ 4* D0 by omega)
  have he2:Real.exp 2≤ 12:=by
   have h1:Real.exp 1< 3:=Real.exp_one_lt_three
   have h2:Real.exp 2= Real.exp 1 ^ 2:=by
    rw[show(2:ℝ)= ((2:ℕ):ℝ)* 1 by norm_num,Real.exp_nat_mul]
   rw[h2];nlinarith[Real.exp_pos 1]
  have hlog:=Real.log_le_log (Real.exp_pos 2) (he2.trans h12)
  rwa[Real.log_exp]at hlog
 have hprod:Real.sqrt (D0:ℝ)* u= Real.sqrt (D:ℝ):=by
  dsimp[u]
  rw[← Real.sqrt_mul hD0R.le,mul_div_cancel₀ _ hD0R.ne']
 have hmain:Real.log ((4* D:ℕ):ℝ)≤ Real.log ((4* D0:ℕ):ℝ)* u:=by
  nlinarith
 calc Real.sqrt (D0:ℝ)* Real.log ((4* D:ℕ):ℝ)
     ≤ Real.sqrt (D0:ℝ)* (Real.log ((4* D0:ℕ):ℝ)* u):=
       mul_le_mul_of_nonneg_left hmain hs0.le
   _= Real.log ((4* D0:ℕ):ℝ)* (Real.sqrt (D0:ℝ)* u):=by ring
   _= Real.log ((4* D0:ℕ):ℝ)* Real.sqrt (D:ℝ):=by rw[hprod]
private lemma exp_ge_poly4{x:ℝ}(hx:0≤ x):
  1+ x+ x ^ 2/ 2+ x ^ 3/ 6+ x ^ 4/ 24≤ Real.exp x:=by
 have h:=Real.sum_le_exp_of_nonneg hx 5
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]at h
 norm_num at h
 linarith
private lemma log_le_of_exp_decomp{x:ℝ}(hx:0< x) (m:ℕ) (f:ℝ) (hf:0≤ f)
  (hle:x≤ (2.7182818283:ℝ) ^ m* (1+ f+ f ^ 2/ 2+ f ^ 3/ 6+ f ^ 4/ 24)):
  Real.log x≤ (m:ℝ)+ f:=by
 have he1:(2.7182818283:ℝ)≤ Real.exp 1:=Real.exp_one_gt_d9.le
 have hem:(2.7182818283:ℝ) ^ m≤ Real.exp (m:ℝ):=by
  rw[show(m:ℝ)= (m:ℝ)* 1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) he1 m
 have hef:1+ f+ f ^ 2/ 2+ f ^ 3/ 6+ f ^ 4/ 24≤ Real.exp f:=exp_ge_poly4 hf
 have hprod:x≤ Real.exp ((m:ℝ)+ f):=by
  rw[Real.exp_add]
  exact hle.trans (mul_le_mul hem hef (by positivity) (Real.exp_pos _).le)
 have hlog:=Real.log_le_log hx hprod
 rwa[Real.log_exp]at hlog
private lemma bound_C_of_D0{D D0 h:ℕ} {C:ℝ}(hC:0≤ C) (hD0:3≤ D0) (hD:D0≤ D)
  (h1:(h:ℝ)* C* Real.log ((4* D0:ℕ):ℝ)≤ Real.sqrt (D0:ℝ)):
  (h:ℝ)* C* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=by
 have hmono:=log_4D_mul_sqrt_le hD0 hD
 have hD0R:(0:ℝ)< Real.sqrt (D0:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0< D0 by omega))
 have hmul:Real.sqrt (D0:ℝ)* ((h:ℝ)* C* Real.log ((4* D:ℕ):ℝ))≤
   Real.sqrt (D0:ℝ)* Real.sqrt (D:ℝ):=by
  calc Real.sqrt (D0:ℝ)* ((h:ℝ)* C* Real.log ((4* D:ℕ):ℝ))
      = (h:ℝ)* C* (Real.sqrt (D0:ℝ)* Real.log ((4* D:ℕ):ℝ)):=by ring
    _≤ (h:ℝ)* C* (Real.log ((4* D0:ℕ):ℝ)* Real.sqrt (D:ℝ)):=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _= ((h:ℝ)* C* Real.log ((4* D0:ℕ):ℝ))* Real.sqrt (D:ℝ):=by ring
    _≤ Real.sqrt (D0:ℝ)* Real.sqrt (D:ℝ):=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
 exact le_of_mul_le_mul_left hmul hD0R
private lemma bound_C28_of_D0{D D0 h:ℕ}(hD0:3≤ D0) (hD:D0≤ D)
  (hmax:ℕ) (hh:h≤ hmax) (s0:ℕ) (hs0:s0 ^ 2≤ D0)
  (m:ℕ) (f:ℝ) (hf:0≤ f)
  (hexp:((4* D0:ℕ):ℝ)≤ (2.7182818283:ℝ) ^ m* (1+ f+ f ^ 2/ 2+ f ^ 3/ 6+ f ^ 4/ 24))
  (hineq:(hmax:ℝ)* 28* ((m:ℝ)+ f)≤ (s0:ℝ)):
  (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=by
 have hlog0:Real.log ((4* D0:ℕ):ℝ)≤ (m:ℝ)+ f:=
  log_le_of_exp_decomp (by exact_mod_cast (show 0< 4* D0 by omega)) m f hf hexp
 have hsqrt0:(s0:ℝ)≤ Real.sqrt (D0:ℝ):=
  Real.le_sqrt_of_sq_le (by exact_mod_cast hs0)
 have hlog0_nn:0≤ Real.log ((4* D0:ℕ):ℝ):=
  Real.log_nonneg (by exact_mod_cast (show 1≤ 4* D0 by omega))
 have hhR:(h:ℝ)≤ (hmax:ℝ):=by exact_mod_cast hh
 have h1:(h:ℝ)* 28* Real.log ((4* D0:ℕ):ℝ)≤ Real.sqrt (D0:ℝ):=by
  have hm_nn:0≤ (m:ℝ)+ f:=by positivity
  have ha:(h:ℝ)* 28* Real.log ((4* D0:ℕ):ℝ)≤ (hmax:ℝ)* 28* ((m:ℝ)+ f):=by
   nlinarith
  linarith
 exact bound_C_of_D0 (by norm_num) hD0 hD h1
private lemma nat_linear_le_pow3(k:ℕ) (hk:1≤ k):
  32768* (35+ 4* k)≤ 1926231* 3 ^ k:=by
 induction k with
 | zero=> omega
 | succ n ih=>
  cases n with
  | zero=> norm_num
  | succ m=>
   have ih':=ih (by omega)
   have hpow:3 ^ (m+ 2)= 3* 3 ^ (m+ 1):=by rw[pow_succ']
   omega
private lemma bound_C32_large_r{D mult r h:ℕ}(hmult_pos:0< mult) (hmult_le:mult≤ 32)
  (hr12:12≤ r)
  (hD_ge:mult* 3710368266255* 41 ^ (r - 11)≤ D)
  (hh:(h:ℝ)≤ ((2 ^ (10+ (r - 11)):ℕ):ℝ)* Real.sqrt (mult:ℝ)):
  (h:ℝ)* 32* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=by
 let k:=r - 11
 have hk1:1≤ k:=by dsimp[k];omega
 let D0:=mult* 3710368266255* 41 ^ k
 have hD0_ge3:3≤ D0:=by
  have h1:1≤ 41 ^ k:=Nat.one_le_pow k 41 (by decide)
  dsimp[D0]
  nlinarith
 have hlog_base:Real.log ((4* mult* 3710368266255:ℕ):ℝ)≤ 35:=by
  have hle:((4* mult* 3710368266255:ℕ):ℝ)≤ (2.7182818283:ℝ) ^ (35:ℕ)* (1+ 0+ 0 ^ 2/ 2+ 0 ^ 3/ 6+ 0 ^ 4/ 24):=by
   have hm:((4* mult* 3710368266255:ℕ):ℝ)≤ ((4* 32* 3710368266255:ℕ):ℝ):=by
    exact_mod_cast (show 4* mult* 3710368266255≤ 4* 32* 3710368266255 by omega)
   have hnum:((4* 32* 3710368266255:ℕ):ℝ)≤ (2.7182818283:ℝ) ^ (35:ℕ)* (1+ 0+ 0 ^ 2/ 2+ 0 ^ 3/ 6+ 0 ^ 4/ 24):=by
    norm_num
   exact hm.trans hnum
  have h:=log_le_of_exp_decomp (by exact_mod_cast (show 0< 4* mult* 3710368266255 by omega)) 35 0 (le_refl 0) hle
  simpa using h
 have hlog41:Real.log (41:ℝ)≤ 4:=by
  have hle:(41:ℝ)≤ (2.7182818283:ℝ) ^ (4:ℕ)* (1+ 0+ 0 ^ 2/ 2+ 0 ^ 3/ 6+ 0 ^ 4/ 24):=by
   norm_num
  have h:=log_le_of_exp_decomp (by norm_num) 4 0 (le_refl 0) hle
  simpa using h
 have hlogD0:Real.log ((4* D0:ℕ):ℝ)≤ 35+ 4* (k:ℝ):=by
  have hcast:((4* D0:ℕ):ℝ)= ((4* mult* 3710368266255:ℕ):ℝ)* (41:ℝ) ^ k:=by
   dsimp[D0];push_cast;ring
  rw[hcast,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  nlinarith
 have hsqrtD0:Real.sqrt (mult:ℝ)* (1926231:ℝ)* (6:ℝ) ^ k≤ Real.sqrt (D0:ℝ):=by
  rw[Real.le_sqrt (by positivity) (by positivity)]
  have hcast:((D0:ℕ):ℝ)= (mult:ℝ)* (3710368266255:ℝ)* (41:ℝ) ^ k:=by
   dsimp[D0];push_cast;ring
  rw[hcast,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg mult)]
  have h1:(1926231:ℝ) ^ 2≤ 3710368266255:=by norm_num
  have h2:((6:ℝ) ^ k) ^ 2≤ (41:ℝ) ^ k:=by
   rw[← pow_mul,mul_comm,pow_mul]
   exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hm_nn:(0:ℝ)≤ (mult:ℝ):=Nat.cast_nonneg mult
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hm_nn) h2 (by positivity) (by positivity)
 have hnatR:(32768:ℝ)* (35+ 4* (k:ℝ))≤ 1926231* (3:ℝ) ^ k:=by
  exact_mod_cast nat_linear_le_pow3 k hk1
 have h1:(h:ℝ)* 32* Real.log ((4* D0:ℕ):ℝ)≤ Real.sqrt (D0:ℝ):=by
  have hlogD0_nn:0≤ Real.log ((4* D0:ℕ):ℝ):=
   Real.log_nonneg (by exact_mod_cast (show 1≤ 4* D0 by omega))
  have hpow2:((2 ^ (10+ k):ℕ):ℝ)* 32= 32768* (2:ℝ) ^ k:=by
   push_cast;rw[pow_add];ring
  have hstep1:(h:ℝ)* 32* Real.log ((4* D0:ℕ):ℝ)≤
    (((2 ^ (10+ k):ℕ):ℝ)* Real.sqrt (mult:ℝ))* 32* (35+ 4* (k:ℝ)):=by
   have ha:(h:ℝ)* 32≤ ((2 ^ (10+ k):ℕ):ℝ)* Real.sqrt (mult:ℝ)* 32:=by nlinarith
   exact mul_le_mul ha hlogD0 hlogD0_nn (by positivity)
  have hstep2:(((2 ^ (10+ k):ℕ):ℝ)* Real.sqrt (mult:ℝ))* 32* (35+ 4* (k:ℝ))=
    Real.sqrt (mult:ℝ)* (2:ℝ) ^ k* (32768* (35+ 4* (k:ℝ))):=by
   rw[show(((2 ^ (10+ k):ℕ):ℝ)* Real.sqrt (mult:ℝ))* 32=
    Real.sqrt (mult:ℝ)* (((2 ^ (10+ k):ℕ):ℝ)* 32) by ring,hpow2]
   ring
  have hstep3:Real.sqrt (mult:ℝ)* (2:ℝ) ^ k* (32768* (35+ 4* (k:ℝ)))≤
    Real.sqrt (mult:ℝ)* (1926231:ℝ)* (6:ℝ) ^ k:=by
   have h6:(2:ℝ) ^ k* (3:ℝ) ^ k= (6:ℝ) ^ k:=by rw[← mul_pow];norm_num
   calc Real.sqrt (mult:ℝ)* (2:ℝ) ^ k* (32768* (35+ 4* (k:ℝ)))
       ≤ Real.sqrt (mult:ℝ)* (2:ℝ) ^ k* (1926231* (3:ℝ) ^ k):=
         mul_le_mul_of_nonneg_left hnatR (by positivity)
     _= Real.sqrt (mult:ℝ)* 1926231* ((2:ℝ) ^ k* (3:ℝ) ^ k):=by ring
     _= Real.sqrt (mult:ℝ)* 1926231* (6:ℝ) ^ k:=by rw[h6]
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hsqrtD0))
 exact bound_C_of_D0 (by norm_num) hD0_ge3 hD_ge h1
theorem analytic_bound_of_outside_windows{D:ℕ}
  (hD:1652555776≤ D)
  (h03:D % 4= 0∨D % 4= 3)
  (hprim10:∀mult:ℕ,mult∣ D → (∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult) →
   10≤ ((Nat.primeFactors D).filter (·≠ 2)).card → mult* 100280245065≤ D)
  (hprim11:∀mult:ℕ,mult∣ D → (∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult) →
   11≤ ((Nat.primeFactors D).filter (·≠ 2)).card →
   mult* 3710368266255* 41 ^ (((Nat.primeFactors D).filter (·≠ 2)).card - 11)≤ D)
  (hout:¬(
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 7500000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 34000000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 7500000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 34000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 676000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 6∧D≤ 7500000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 34000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 152000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 676000000000))):
  let r:ℕ:=((Nat.primeFactors D).filter (·≠ 2)).card
  let h:ℕ:=if 32∣ D then 2 ^ (r+ 1) else if 4∣ D then 2 ^ r else 2 ^ (r - 1)
  (r≤ 11∧(h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ))∨
  (h:ℝ)* 32* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=by
 intro r h
 have hnd1:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 1:=fun p hp _ hd=> hp.ne_one (Nat.dvd_one.mp hd)
 have hnd4:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 4:=by
  intro p hp ho hd
  have h2:p∣ 2 ^ 2:=by simpa using hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
 have hnd32:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 32:=by
  intro p hp ho hd
  have h2:p∣ 2 ^ 5:=by simpa using hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
 by_cases hr12:12≤ r
 ·right
  by_cases h32:32∣ D
  ·have hh_eq:h= 2 ^ (r+ 1):=by dsimp[h];rw[if_pos h32]
   have hge:=hprim11 32 h32 hnd32 (by omega)
   apply bound_C32_large_r (mult:=32) (r:=r) (by decide) (by decide) hr12 hge
   rw[hh_eq]
   have h4le:(4:ℝ)≤ Real.sqrt 32:=Real.le_sqrt_of_sq_le (by norm_num)
   have hexp:r+ 1= (10+ (r - 11))+ 2:=by omega
   conv_lhs=> rw[hexp,pow_add]
   push_cast
   nlinarith[pow_nonneg (by norm_num:(0:ℝ)≤ 2) (10+ (r - 11))]
  ·by_cases h4:4∣ D
   ·have hh_eq:h= 2 ^ r:=by dsimp[h];rw[if_neg h32,if_pos h4]
    have hge:=hprim11 4 h4 hnd4 (by omega)
    apply bound_C32_large_r (mult:=4) (r:=r) (by decide) (by decide) hr12 hge
    rw[hh_eq]
    have h2eq:(2:ℝ)= Real.sqrt 4:=by norm_num
    have hexp:r= (10+ (r - 11))+ 1:=by omega
    conv_lhs=> rw[hexp,pow_add]
    push_cast
    rw[← h2eq]
   ·have hh_eq:h= 2 ^ (r - 1):=by dsimp[h];rw[if_neg h32,if_neg h4]
    have hge:=hprim11 1 (one_dvd D) hnd1 (by omega)
    apply bound_C32_large_r (mult:=1) (r:=r) (by decide) (by decide) hr12 hge
    rw[hh_eq]
    conv_lhs=> rw[show r - 1= 10+ (r - 11) by omega]
    simp
 ·left
  have hr11:r≤ 11:=by omega
  refine⟨hr11,?_⟩
  have h64:h≤ 64 → 1652555776≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 64 hh 40651 (by decide) 22 (68/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h128:h≤ 128 → 7500000000≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 128 hh 86602 (by decide) 24 (16/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h256:h≤ 256 → 34000000000≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 256 hh 184390 (by decide) 25 (72/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h512:h≤ 512 → 152000000000≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 512 hh 389871 (by decide) 27 (19/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h1024:h≤ 1024 → 676000000000≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 1024 hh 822192 (by decide) 28 (67/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h2048:h≤ 2048 → 3208967842080≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 2048 hh 1791359 (by decide) 31 (23/ 100) (by norm_num) (by norm_num) (by norm_num)
  have h4096:h≤ 4096 → 118731784520160≤ D → (h:ℝ)* 28* Real.log ((4* D:ℕ):ℝ)≤ Real.sqrt (D:ℝ):=
   fun hh hD'=> bound_C28_of_D0 (by decide) hD' 4096 hh 10896411 (by decide) 34 (0/ 100) (by norm_num) (by norm_num) (by norm_num)
  by_cases h32:32∣ D
  ·have hh_eq:h= 2 ^ (r+ 1):=by dsimp[h];rw[if_pos h32]
   by_cases hr5:r≤ 5
   ·exact h64 (by rw[hh_eq];exact(Nat.pow_le_pow_right (show 0< 2 by decide) (show r+ 1≤ 6 by omega)).trans (by decide)) hD
   by_cases hr6:r= 6
   ·have hgt:7500000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32,hr6,hle⟩))))))))
    exact h128 (by rw[hh_eq,hr6];decide) (by omega)
   by_cases hr7:r= 7
   ·have hgt:34000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32,hr7,hle⟩)))))))))
    exact h256 (by rw[hh_eq,hr7];decide) (by omega)
   by_cases hr8:r= 8
   ·have hgt:152000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32,hr8,hle⟩))))))))))
    exact h512 (by rw[hh_eq,hr8];decide) (by omega)
   by_cases hr9:r= 9
   ·have hgt:676000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h32,hr9,hle⟩))))))))))
    exact h1024 (by rw[hh_eq,hr9];decide) (by omega)
   by_cases hr10:r= 10
   ·have hge:=hprim10 32 h32 hnd32 (by omega)
    exact h2048 (by rw[hh_eq,hr10];decide) hge
   ·have hr11eq:r= 11:=by omega
    have hge:=hprim11 32 h32 hnd32 (by omega)
    change 32* 3710368266255* 41 ^ (r - 11)≤ D at hge
    rw[hr11eq,Nat.sub_self,pow_zero,mul_one]at hge
    exact h4096 (by rw[hh_eq,hr11eq];decide) hge
  ·by_cases h4:4∣ D
   ·have hh_eq:h= 2 ^ r:=by dsimp[h];rw[if_neg h32,if_pos h4]
    by_cases hr6:r≤ 6
    ·exact h64 (by rw[hh_eq];exact(Nat.pow_le_pow_right (show 0< 2 by decide) hr6).trans (by decide)) hD
    by_cases hr7:r= 7
    ·have hgt:7500000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,hr7,hle⟩))))
     exact h128 (by rw[hh_eq,hr7];decide) (by omega)
    by_cases hr8:r= 8
    ·have hgt:34000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,hr8,hle⟩)))))
     exact h256 (by rw[hh_eq,hr8];decide) (by omega)
    by_cases hr9:r= 9
    ·have hgt:152000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,hr9,hle⟩))))))
     exact h512 (by rw[hh_eq,hr9];decide) (by omega)
    by_cases hr10:r= 10
    ·have hgt:676000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4,hr10,hle⟩)))))))
     exact h1024 (by rw[hh_eq,hr10];decide) (by omega)
    ·have hr11eq:r= 11:=by omega
     have hge:=hprim11 4 h4 hnd4 (by omega)
     change 4* 3710368266255* 41 ^ (r - 11)≤ D at hge
     rw[hr11eq,Nat.sub_self,pow_zero,mul_one]at hge
     exact h2048 (by rw[hh_eq,hr11eq];decide) (by omega)
   ·have hodd:D % 2= 1:=by
     rcases h03 with h0 | h3
     ·exfalso;exact h4 (Nat.dvd_of_mod_eq_zero h0)
     ·omega
    have hh_eq:h= 2 ^ (r - 1):=by dsimp[h];rw[if_neg h32,if_neg h4]
    by_cases hr7:r≤ 7
    ·exact h64 (by rw[hh_eq];exact(Nat.pow_le_pow_right (show 0< 2 by decide) (show r - 1≤ 6 by omega)).trans (by decide)) hD
    by_cases hr8:r= 8
    ·have hgt:7500000000< D:=by by_contra! hle;exact hout (Or.inl ⟨hodd,hr8,hle⟩)
     exact h128 (by rw[hh_eq,hr8];decide) (by omega)
    by_cases hr9:r= 9
    ·have hgt:34000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inl ⟨hodd,hr9,hle⟩))
     exact h256 (by rw[hh_eq,hr9];decide) (by omega)
    by_cases hr10:r= 10
    ·have hgt:152000000000< D:=by by_contra! hle;exact hout (Or.inr (Or.inr (Or.inl ⟨hodd,hr10,hle⟩)))
     exact h512 (by rw[hh_eq,hr10];decide) (by omega)
    ·have hr11eq:r= 11:=by omega
     have hge:=hprim11 1 (one_dvd D) hnd1 (by omega)
     change 1* 3710368266255* 41 ^ (r - 11)≤ D at hge
     rw[hr11eq,Nat.sub_self,pow_zero,mul_one]at hge
     exact h1024 (by rw[hh_eq,hr11eq];decide) (by omega)
end A003171Cutoff
private theorem order_bound_no32:
  ∀D:ℕ,¬32∣ D → A309129Order.hasOneClassPerGenus D → D≤ 7392:=by
 intro D hnot32 hD
 by_contra! hgt
 have h03:D % 4= 0∨D % 4= 3:=hD.2.1
 have hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< D →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ)):=by
  intro p hp ho h4 hs
  have hle:=OneClassTheory.no_small_split hD hp ho hs
  omega
 by_cases hlow:D< 1652555776
 ·exact A003171Sieve.low_range_false hgt hlow h03 hno
 ·have hDlo:1652555776≤ D:=by omega
  have hno165:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 1652555776 →
    ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ)):=
   fun p hp ho h4=> hno p hp ho (by omega)
  have hout:¬(
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 7500000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 34000000000)∨
   (D % 2= 1∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 7500000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 34000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 152000000000)∨
   (4∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 10∧D≤ 676000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 6∧D≤ 7500000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 7∧D≤ 34000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 8∧D≤ 152000000000)∨
   (32∣ D∧((Nat.primeFactors D).filter (·≠ 2)).card= 9∧D≤ 676000000000)):=
   fun hcase=> A003171Sieve.all_windows_false hDlo hnot32 hno165 hcase
  have hprim10:∀mult:ℕ,mult∣ D → (∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult) →
    10≤ ((Nat.primeFactors D).filter (·≠ 2)).card → mult* 100280245065≤ D:=by
   intro mult hmd hmp hr10
   have h:=A003171Sieve.mult_primorialOdd_le (by omega) hmd hmp hr10
   have heq:A003171Sieve.primorialOdd 10= 100280245065:=by decide
   rwa[heq]at h
  have hprim11:∀mult:ℕ,mult∣ D → (∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult) →
    11≤ ((Nat.primeFactors D).filter (·≠ 2)).card →
    mult* 3710368266255* 41 ^ (((Nat.primeFactors D).filter (·≠ 2)).card - 11)≤ D:=by
   intro mult hmd hmp hr11
   have h:=A003171Sieve.mult_primorialOdd11_pow41_le (by omega) hmd hmp hr11
   have hle:3710368266255≤ A003171Sieve.primorialOdd 11:=by decide
   exact(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left mult hle)).trans h
  have hbound:=A003171Cutoff.analytic_bound_of_outside_windows hDlo h03 hprim10 hprim11 hout
  let r:ℕ:=((Nat.primeFactors D).filter (·≠ 2)).card
  let h:ℕ:=if 32∣ D then 2 ^ (r+ 1) else if 4∣ D then 2 ^ r else 2 ^ (r - 1)
  have hh_pos:0< h:=by
   dsimp[h];split_ifs<;> positivity
  have hcard_eq:(D.primeFactors.erase 2).card= r:=by
   dsimp[r]
   congr 1
   ext p
   simp[Finset.mem_erase,Finset.mem_filter,and_comm]
  have hh_cast:((if 32∣ D then (2:ℝ) else if 4∣ D then 1 else 1/ 2)*
    2 ^ (D.primeFactors.erase 2).card)= (h:ℝ):=by
   rw[hcard_eq]
   dsimp[h]
   rw[if_neg hnot32,if_neg hnot32]
   by_cases h4:4∣ D
   ·rw[if_pos h4,if_pos h4];push_cast;ring
   ·rw[if_neg h4,if_neg h4]
    have hr_pos:1≤ r:=by
     have hodd:D % 2= 1:=by
      rcases h03 with h0 | h3
      ·exfalso;exact h4 (Nat.dvd_of_mod_eq_zero h0)
      ·omega
     obtain⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd (show D≠ 1 by omega)
     have hp2:p≠ 2:=by
      intro hp_eq
      subst hp_eq
      have:=Nat.dvd_iff_mod_eq_zero.mp hpd
      omega
     have hmem:p∈ (Nat.primeFactors D).filter (·≠ 2):=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hp2⟩
     exact Finset.card_pos.mpr ⟨p,hmem⟩
    have hr_eq:(2:ℝ) ^ r= 2* (2:ℝ) ^ (r - 1):=by
     conv_lhs=> rw[show r= (r - 1)+ 1 by omega,pow_succ']
    rw[hr_eq];push_cast;ring
  have hcard:∀X:ℕ,Real.sqrt (D:ℝ)/ 4≤ (X:ℝ) →∀P:Finset ℕ,
    (∀p∈ P,p.Prime∧2< p∧p≤ X∧
     ∃t:ZMod p,t≠ 0∧t ^ 2+ (D:ZMod p)= 0) →
    (P.card:ℝ)≤ Real.pi* (h:ℝ)* ((X:ℝ)/ Real.sqrt (D:ℝ)):=by
   intro X hX P hP
   have hXpos:0< X:=by
    have hs:(0:ℝ)< Real.sqrt (D:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0< D by omega))
    have hXR:(0:ℝ)< (X:ℝ):=by linarith
    exact_mod_cast hXR
   have hc:=OneClassTheory.count_split hgt hXpos hD P hP
   rw[hh_cast]at hc
   linarith[show(Real.pi* (h:ℝ)/ Real.sqrt (D:ℝ))* (X:ℝ)=
    Real.pi* (h:ℝ)* ((X:ℝ)/ Real.sqrt (D:ℝ)) by ring]
  exact A003171DetBridge.contra_large_3171 hDlo hh_pos hno hcard hbound
theorem sub_H1:OMA.R_oeis_a309129_R3_H2_R1.H1:=by
 intro m hm hsq h8 ht
 have hnot4:¬4∣ m:=fun h=> Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two h
 have hnot32m:¬32∣ m:=fun h=> hnot4 (dvd_trans (by decide:4∣ 32) h)
 have hnot32_4m:¬32∣ 4* m:=by
  intro h
  obtain⟨k,hk⟩:=h
  exact hnot4 ⟨2* k,by omega⟩
 have hm4:m % 4≠ 0:=fun h=> hnot4 (Nat.dvd_of_mod_eq_zero h)
 have hcases:m % 4= 1∨m % 4= 2∨m % 8= 3:=by omega
 rcases hcases with h1 | h2 | h3
 ·have hle:=order_bound_no32 (4* m) hnot32_4m
   (A309129Not7.mod4_12_one_class (by omega) hsq (Or.inl h1) ht)
  omega
 ·have hle:=order_bound_no32 (4* m) hnot32_4m
   (A309129Not7.mod4_12_one_class (by omega) hsq (Or.inr h2) ht)
  omega
 ·have hle:=order_bound_no32 m hnot32m
   (A309129Not7.mod8_3_one_class (by omega) hsq h3 ht)
  omega
end
section
namespace A309129Mod7
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators
noncomputable section
private theorem residue_four(x:ℤ):
  x^2 % 4= 0∧x%2=0∨x^2 % 4= 1∧x%2=1:=by
 have hh:x%2= 0∨x%2= 1:=by omega
 rcases hh with h|h
 ·have he:x^2= 4*(x/2)^2:=by
   conv_lhs=> rw[show x=2*(x/2) by omega]
   ring
  omega
 ·have he:x^2= 4*((x/2)^2+x/2)+1:=by
   conv_lhs=> rw[show x=2*(x/2)+1 by omega]
   ring
  omega
private theorem h_center{a:ℤ}(ha:0< a) (b:ℤ):
  ∃r:ℤ,|b - 2*a*r|≤ a:=by
 use (b+a)/(2*a)
 have he:=Int.emod_add_mul_ediv (b+a) (2*a)
 have h₀:=Int.emod_nonneg (b+a) (show 2*a≠0 by omega)
 have h₁:=Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
 rw[abs_le]
 constructor<;> omega
private def Pr(a b c:ℤ):Prop:=
 ∀d:ℤ,d∣ a → d∣ b → d∣ c → d∣ 1
private theorem shift_pr{a b c:ℤ}(h:Pr a b c) (r:ℤ):
  Pr a (b-2*a*r) (c-b*r+a*r^2):=by
 intro d ha hb hc
 have hb':d∣ b:=by
  have:=dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
  rwa[sub_add_cancel]at this
 have hc':d∣ c:=by
  have:=dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
  rwa[add_sub_cancel_right,sub_add_cancel]at this
 exact h d ha hb' hc'
private theorem coprime_prime{p:ℕ}(hp:p.Prime) {t:ℤ}(ht:¬(p:ℤ)∣ t):
  IsCoprime t (p:ℤ):=by
 apply Int.isCoprime_iff_gcd_eq_one.mpr
 have hd:=Int.gcd_dvd_right t (p:ℤ)
 rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd:Int.gcd t (p:ℤ)∣ p) with h|h
 ·exact h
 ·exact False.elim (ht (h▸ Int.gcd_dvd_left t (p:ℤ)))
private theorem split_aux{n:ℕ}(h4:n%4=0∨n%4=3)
  {a t:ℤ}(ha:0< a) (ho:IsCoprime 2 a)
  (ht:IsCoprime t a) (hd:a∣ t^2+(n:ℤ)):
  ∃b c:ℤ,b^2-4*a*c= -(n:ℤ)∧IsCoprime b a∧|b|≤ a:=by
 have hodd:a%2=1:=by
  obtain⟨u,v,huv⟩:=ho
  by_contra he
  have hh:(2:ℤ)∣ a:=by omega
  have hi:=dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
  rw[huv]at hi
  omega
 let z:ℤ:=n%4
 let w:=t+a*(t+z)
 have hw:w%2=z%2:=by
  dsimp only[w]
  rw[Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
  omega
 obtain⟨r,hr⟩:=h_center ha w
 let b:=w-2*a*r
 have hb:b%2=z%2:=by unfold b;rw[mul_assoc];omega
 have hdiv4:(4:ℤ)∣ b^2+(n:ℤ):=by
  have:=residue_four b
  dsimp only[z]at hb
  omega
 let j:=t+z-2*r
 have he:b=t+a*j:=by dsimp only[b,w,j];ring
 have hdiva:a∣ b^2+(n:ℤ):=by
  rw[show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw[he];ring]
  exact dvd_add hd (dvd_mul_right _ _)
 have hc:IsCoprime (4:ℤ) a:=by
  rw[show(4:ℤ)=2^2 by decide]
  exact ho.pow_left
 obtain⟨c,hc⟩:=hc.mul_dvd hdiv4 hdiva
 refine⟨b,c,by linarith only[hc],?_,hr⟩
 obtain⟨u,v,huv⟩:=ht
 exact⟨u,v-u*j,by rw[he];linear_combination huv⟩
private theorem pr_cop{a b:ℤ}(h:IsCoprime b a) (c:ℤ):Pr a b c:=by
 intro d ha hb _
 obtain⟨u,v,h⟩:=h
 rw[← h]
 exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
private def Candidate(n p a:ℕ):Prop:=
 0< (a:ℤ)∧∃b c x y:ℤ,b^2-4*(a:ℤ)*c= -(n:ℤ)∧
  Pr a b c∧(a:ℤ)*x^2+b*x*y+c*y^2= (p:ℤ)
private theorem reduce{n p:ℕ}(hn:0< n) (hex:∃a:ℕ,Candidate n p a):
  ∃a b c x y:ℤ,0< a∧b^2-4*a*c= -(n:ℤ)∧|b|≤ a∧a≤ c∧0≤ b∧
   Pr a b c∧a*x^2+b*x*y+c*y^2= (p:ℤ):=by
 classical
 let m:=Nat.find hex
 obtain⟨ha,b,c,x,y,hD,hP,hval⟩:Candidate n p m:=Nat.find_spec hex
 let a:=(m:ℤ)
 obtain⟨r,hr⟩:=h_center ha b
 let B:=b-2*a*r
 let C:=c-b*r+a*r^2
 let X:=x+r*y
 have hd:B^2-4*a*C= -(n:ℤ):=by
  dsimp only[B,C,a]
  linear_combination hD
 have hpr:Pr a B C:=shift_pr hP r
 have hv:a*X^2+B*X*y+C*y^2= (p:ℤ):=by
  dsimp only[X,B,C,a]
  linear_combination hval
 have hc:0< C:=by
  by_contra! h
  have hh:0< (n:ℤ):=by exact_mod_cast hn
  nlinarith only[hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0≤ a from ha.le) h]
 have hmin:a≤ C:=by
  have hcand:Candidate n p C.toNat:=by
   unfold Candidate
   rw[Int.toNat_of_nonneg hc.le]
   refine⟨hc,B,a,y,X,?_,fun d h₁ h₂ h₃=> hpr d h₃ h₂ h₁,?_⟩
   ·linear_combination hd
   ·linear_combination hv
  have h:=Nat.find_min' hex hcand
  change m≤ C.toNat at h
  unfold a
  omega
 by_cases hb:0≤ B
 ·exact⟨a,B,C,X,y,ha,hd,hr,hmin,hb,hpr,hv⟩
 ·have hpr':Pr a (-B) C:=fun d h₁ h₂ h₃=> hpr d h₁ (dvd_neg.mp h₂) h₃
  exact⟨a,-B,C,-X,y,ha,by rwa[neg_sq],by rwa[abs_neg],hmin,by omega,hpr',
   by rwa[neg_sq,neg_mul_neg]⟩
private theorem odd_cop{p:ℕ}(hp:p.Prime) (ho:p≠ 2):IsCoprime 2 (p:ℤ):=by
 apply coprime_prime hp
 intro hd
 exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)
private theorem interval_packing{ι:Type*} [Fintype ι] {B:ℝ}(f:ι → ℝ)
  (hn:∀i,0≤ f i) (hb:∀i,f i≤ B)
  (hgap:∀i j,i≠ j → 1≤ |f i-f j|):
  Fintype.card ι≤ ⌊B⌋₊+1:=by
 let index (i:ι):Fin (⌊B⌋₊+1):=
  ⟨⌊f i⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
 have hinj:Function.Injective index:=by
  intro i j hij
  by_contra hne
  have he:⌊f i⌋₊=⌊f j⌋₊:=congrArg Fin.val hij
  have hi:=Nat.floor_le (hn i)
  have hj:=Nat.floor_le (hn j)
  have hti:=Nat.lt_floor_add_one (f i)
  have htj:=Nat.lt_floor_add_one (f j)
  rw[he]at hi hti
  have hlt:|f i-f j|< 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  exact(not_lt_of_ge (hgap i j hne)) hlt
 simpa using Fintype.card_le_of_injective index hinj
private theorem polar{u v:ℝ}(hu:0< u) (hv:0< v):
  ∃r t:ℝ,0< r∧0< t∧t< Real.pi/2∧
   r^2=u^2+v^2∧r* Real.cos t= u∧r* Real.sin t= v:=by
 let w:=1+(v/u)^2
 have hw:0< w:=by unfold w;positivity
 have hs:0< Real.sqrt w:=by positivity
 refine⟨u*Real.sqrt w,Real.arctan (v/u),by positivity,
  Real.arctan_pos.mpr (by positivity),Real.arctan_lt_pi_div_two _,?_,?_,?_⟩
 ·rw[mul_pow,Real.sq_sqrt hw.le]
  dsimp only[w]
  field_simp
 ·rw[Real.cos_arctan]
  change u* Real.sqrt w* (1/ Real.sqrt w)= _
  field_simp
 ·rw[Real.sin_arctan]
  change u* Real.sqrt w* (v/ u/ Real.sqrt w)= _
  field_simp
private theorem angles(P:Finset ℕ) (u v:ℕ → ℝ) {A B:ℝ}(hA:0< A) (hB:0< B)
  (hn:∀i∈ P,0< u i∧0< v i∧u i^2+ v i^2≤ A*B∧A≤ 2*u i*v i)
  (hd:∀i∈ P,∀j∈ P,i≠ j → A≤ |u i*v j-v i*u j|):
  (P.card:ℝ)≤ Real.pi/2*B:=by
 classical
 rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
 ·rw[h,Finset.card_empty,Nat.cast_zero];positivity
 choose r t hr ht ht' he hcos hsin using
  fun i:P=> polar (hn i i.property).1 (hn i i.property).2.1
 have hr2 (i:P):(r i)^2≤ A*B:=(he i).trans_le (hn i i.property).2.2.1
 have ends (i:P):1≤ B*(2*t i)∧1≤ B*(Real.pi-2*t i):=by
  have hh:A≤ (r i)^2* Real.sin (2*t i):=by
   rw[Real.sin_two_mul,show r i^2*(2*Real.sin (t i)*Real.cos (t i))=
    2*(r i*Real.cos (t i))*(r i*Real.sin (t i)) by ring,hcos,hsin]
   exact(hn i i.property).2.2.2
  have aux (z:ℝ) (hz:0≤ z) (hs:Real.sin z= Real.sin (2*t i)):1≤ B*z:=by
   apply le_of_mul_le_mul_left _ hA
   rw[mul_one,← mul_assoc]
   rw[← hs]at hh
   exact hh.trans ((mul_le_mul_of_nonneg_left (Real.sin_le hz) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hr2 i) hz))
  exact⟨aux _ (by linarith[ht i]:0≤ 2*t i) rfl,
   aux _ (by linarith[ht' i]) (Real.sin_pi_sub _)⟩
 let f (i:P):=B*t i-1/2
 have h0 (i:P):0≤ f i:=by dsimp only[f];linarith[(ends i).1]
 have h1 (i:P):f i≤ Real.pi/2*B-1:=by dsimp only[f];linarith[(ends i).2]
 have h2 (i j:P) (hij:i≠ j):1≤ |f i-f j|:=by
  have hdet:=hd i i.property j j.property (fun e=> hij (Subtype.ext e))
  rw[← hcos i,← hsin j,← hsin i,← hcos j,
   show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j))=
    r i*r j*Real.sin (t j-t i) by rw[Real.sin_sub];ring,
   abs_mul,abs_of_pos (mul_pos (hr i) (hr j))]at hdet
  have hb:r i*r j≤ A*B:=by nlinarith only[hr2 i,hr2 j,sq_nonneg (r i-r j)]
  rw[abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only[f];ring,abs_mul,abs_of_pos hB]
  apply le_of_mul_le_mul_left _ hA
  rw[mul_one,← mul_assoc]
  exact hdet.trans (mul_le_mul hb Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
 have hs:=interval_packing f h0 h1 h2
 rw[Fintype.card_coe]at hs
 have hu:(P.card:ℝ)≤ (⌊Real.pi/2*B-1⌋₊:ℝ)+1:=by exact_mod_cast hs
 linarith only[hu,Nat.floor_le ((h0 ⟨k,hk⟩).trans (h1 ⟨k,hk⟩))]
private theorem det_gap{a b k d x y u v:ℤ} {p q:ℕ}
  (hp:p.Prime) (hq:q.Prime) (hne:p≠ q) (hk:¬(p:ℤ)∣ k)
  (hd:d=1∨d=2) (he:d=1∨x%2=y%2) (hf:d=1∨u%2=v%2)
  (h:a*x^2+b*y^2= k*p) (g:a*u^2+b*v^2= k*q):
  d≤ |x*v-y*u|:=by
 have hn:x*v-y*u≠ 0:=by
  intro hz
  let z:=a*x*u+b*y*v
  have hz2:z^2=k^2*(p:ℤ)*q:=by
   rw[show k^2*(p:ℤ)*q=k*p*(k*q) by ring,← h,← g]
   dsimp only[z]
   linear_combination-a*b*(x*v-y*u)*hz
  have hpr:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hq':¬(p:ℤ)∣ q:=by
   intro hd'
   exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast hd') |>.resolve_left hp.ne_one)
  have hh:¬(p:ℤ)∣ k^2*(q:ℤ):=hpr.not_dvd_mul (fun h=> hk (hpr.dvd_of_dvd_pow h)) hq'
  obtain⟨l,hl⟩:=hpr.dvd_of_dvd_pow (show(p:ℤ)∣ z^2 by
   rw[hz2];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply hh
  use l^2
  apply mul_left_cancel₀ hpr.ne_zero
  rw[hl]at hz2
  linear_combination-hz2
 have hh:=abs_pos.mpr hn
 rcases hd with hd|hd
 ·omega
 have he':=he.resolve_left (by omega)
 have hf':=hf.resolve_left (by omega)
 have hh':x*v%2=y*u%2:=by rw[Int.mul_emod x,Int.mul_emod y,he',hf']
 rcases abs_choice (x*v-y*u) with e|e<;> omega
private theorem polar_any{u v:ℝ}(hu:0< u) :
  ∃r t:ℝ,0< r∧-(Real.pi/2)< t∧t< Real.pi/2∧
   r^2=u^2+v^2∧r* Real.cos t= u∧r* Real.sin t= v:=by
 let w:=1+(v/u)^2
 have hw:0< w:=by unfold w;positivity
 have hs:0< Real.sqrt w:=by positivity
 refine⟨u*Real.sqrt w,Real.arctan (v/u),by positivity,
  Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _,?_,?_,?_⟩
 ·rw[mul_pow,Real.sq_sqrt hw.le]
  dsimp only[w]
  field_simp
 ·rw[Real.cos_arctan]
  change u* Real.sqrt w* (1/ Real.sqrt w)= _
  field_simp
 ·rw[Real.sin_arctan]
  change u* Real.sqrt w* (v/ u/ Real.sqrt w)= _
  field_simp
private theorem circle(P:Finset ℕ) (u v:ℕ → ℝ) {A B:ℝ}(hA:0< A) (hB:0< B)
  (hB1:1≤ Real.pi*B)
  (hn:∀i∈ P,0< u i∧u i^2+ v i^2≤ A*B)
  (hd:∀i∈ P,∀j∈ P,i≠ j → A≤ |u i*v j-v i*u j|):
  (P.card:ℝ)≤ Real.pi*B:=by
 classical
 rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
 ·rw[h,Finset.card_empty,Nat.cast_zero];positivity
 choose r t hr ht ht' he hcos hsin using
  fun i:P=> polar_any (v:=v i) (hn i i.property).1
 have hr2 (i:P):(r i)^2≤ A*B:=(he i).trans_le (hn i i.property).2
 have gap (i j:P) (hij:i≠ j):1≤ B*|Real.sin (t j-t i)|:=by
  have hdet:=hd i i.property j j.property (fun e=> hij (Subtype.ext e))
  rw[← hcos i,← hsin j,← hsin i,← hcos j,
   show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j))=
    r i*r j*Real.sin (t j-t i) by rw[Real.sin_sub];ring,
   abs_mul,abs_of_pos (mul_pos (hr i) (hr j))]at hdet
  have hb:r i*r j≤ A*B:=by nlinarith only[hr2 i,hr2 j,sq_nonneg (r i-r j)]
  apply le_of_mul_le_mul_left _ hA
  rw[mul_one,← mul_assoc]
  exact hdet.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
 have hi:(univ:Finset P).Nonempty:=⟨⟨k,hk⟩,mem_univ _⟩
 obtain⟨l,_,hl⟩:=Finset.exists_min_image univ t hi
 let f (i:P):=B*(t i-t l)
 have h0 (i:P):0≤ f i:=mul_nonneg hB.le (sub_nonneg.mpr (hl i (mem_univ _)))
 have h1 (i:P):f i≤ Real.pi*B-1:=by
  by_cases h:l=i
  ·simp[f,h];linarith
  have hh:=gap l i h
  rw[← Real.sin_pi_sub]at hh
  have hpos:0≤ Real.pi-(t i-t l):=by linarith[ht l,ht' i]
  have hb:=hh.trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
  rw[abs_of_nonneg hpos]at hb
  dsimp[f]
  linarith
 have h2 (i j:P) (hij:i≠ j):1≤ |f i-f j|:=by
  rw[abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only[f];ring,abs_mul,abs_of_pos hB]
  exact(gap i j hij).trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
 have hs:=interval_packing f h0 h1 h2
 rw[Fintype.card_coe]at hs
 have hu:(P.card:ℝ)≤ (⌊Real.pi*B-1⌋₊:ℝ)+1:=by exact_mod_cast hs
 linarith only[hu,Nat.floor_le (sub_nonneg.mpr hB1)]
private def chart(m d j p:ℕ):Prop:=
 ∃b c x y:ℤ,0<b∧b≤(d:ℤ)*2^j∧b%2=1∧(d:ℤ)∣ b∧
  b^2+ m= 4*((d:ℤ)*2^j)*c∧0< y∧
  (j=0 → (d:ℤ)≤ 2*((d:ℤ)*2^j)*x+b*y)∧
  (2*((d:ℤ)*2^j)*x+b*y)^2+(m:ℤ)*y^2=4*((d:ℤ)*2^j)*p
private theorem residue_unique{d j m:ℕ}(_hd:0< d) (ho:Odd d)
  {b c r t:ℤ}(hb:0< b) (hb':b≤ (d:ℤ)*2^j) (hbo:b%2=1) (hbd:(d:ℤ)∣ b)
  (hbc:b^2+ m=4*((d:ℤ)*2^j)*c)
  (hr:0< r) (hr':r≤ (d:ℤ)*2^j) (hro:r%2=1) (hrd:(d:ℤ)∣ r)
  (hrt:r^2+ m=4*((d:ℤ)*2^j)*t):b=r:=by
 have hc:IsCoprime (2:ℤ) d:=by
  exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
 let A:=(d:ℤ)*2^j
 have step (x y:ℤ) (hx:x%2=1) (hdx:(d:ℤ)∣ 2*y) (z:ℤ)
   (he:x*y=2^j*z):2*A∣ 2*y:=by
  have hu:IsCoprime 2 x:=⟨-(x/2),1,by omega⟩
  have h1:(2:ℤ)^j∣ y:=hu.pow_left.dvd_of_dvd_mul_left ⟨z,he⟩
  have h2:(d:ℤ)∣ y:=hc.symm.dvd_of_dvd_mul_left hdx
  exact mul_dvd_mul_left _ (hc.symm.pow_right.mul_dvd h2 h1)
 let u:=(b-r)/2
 let v:=(b+r)/2
 have hu:2*u=b-r:=by dsimp[u];omega
 have hv:2*v=b+r:=by dsimp[v];omega
 have hh:u*v= 2^j*((d:ℤ)*(c-t)):=by
  have hz:(2*u)*(2*v)=(b-r)*(b+r):=by rw[hu,hv]
  linarith only[hz,hbc,hrt]
 have h1:2*A∣ b-r∨2*A∣ b+r:=by
  by_cases h:v%2=1
  ·left
   rw[← hu]
   exact step v u h (by rw[hu];exact dvd_sub hbd hrd) _ (by rw[mul_comm];exact hh)
  right
  rw[← hv]
  exact step u v (by omega) (by rw[hv];exact dvd_add hbd hrd) _ hh
 change b≤ A at hb'
 change r≤ A at hr'
 rcases h1 with h|h
 ·rcases lt_trichotomy b r with hlt|heq|hgt
  ·have h':=Int.le_of_dvd (show 0< -(b-r) by omega) (dvd_neg.mpr h)
   omega
  ·exact heq
  ·have h':=Int.le_of_dvd (show 0< b-r by omega) h
   omega
 ·have h':=Int.le_of_dvd (show 0< b+r by omega) h
  omega
private theorem nz_pair{m a p:ℕ}(hp:p.Prime) (hp2:2< p)
  (hap:a< p) (ha:0< a) (hn:¬p∣ m) {z y:ℤ}
  (he:z^2+(m:ℤ)*y^2=4*(a:ℤ)*p):z≠ 0∧y≠ 0:=by
 have hpr:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
 have hpa:¬(p:ℤ)∣ a:=by
  exact_mod_cast (Nat.not_dvd_of_pos_of_lt ha hap)
 have hp4:¬(p:ℤ)∣ 4:=by
  have h2:¬(p:ℤ)∣ 2:=fun h=> by have:=Int.le_of_dvd (by decide:(0:ℤ)<2) h;omega
  exact hpr.not_dvd_mul h2 h2
 have hk:=hpr.not_dvd_mul hp4 hpa
 have aux (b x:ℤ) (hb:¬(p:ℤ)∣ b) (hx:b*x^2=4*(a:ℤ)*p):False:=by
  have hh:(p:ℤ)∣ b*x^2:=by rw[hx];exact dvd_mul_left _ _
  obtain⟨w,hw⟩:=hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hh).resolve_left hb)
  rw[hw]at hx
  apply hk
  refine⟨b*w^2,?_⟩
  apply mul_left_cancel₀ hpr.ne_zero
  linear_combination-hx
 constructor
 ·intro h
  rw[h]at he
  exact aux m y (by exact_mod_cast hn) (by simpa using he)
 ·intro h
  rw[h]at he
  exact aux 1 z hpr.not_dvd_one (by simpa using he)
private theorem abs_dvd_aux{a b:ℤ}(h:a∣ b):a∣ |b|:=by
 rcases abs_choice b with h'|h'<;> simp[h',h]
private theorem to_chart{m a d j p:ℕ}(hp:p.Prime) (hp2:2<p) (hpm:¬p∣ m)
  (hap:a<p) (ha:0<a) (had:a=d*2^j)
  {b c x y:ℤ}(hb:0<b) (hb':b≤ a) (hbo:b%2=1) (hbd:(d:ℤ)∣ b)
  (hbc:b^2+ m=4*(a:ℤ)*c)
  (he:(2*(a:ℤ)*x+b*y)^2+(m:ℤ)*y^2=4*(a:ℤ)*p):chart m d j p:=by
 have hex:∃X Y:ℤ,0<Y∧
   (2*(a:ℤ)*X+b*Y)^2+(m:ℤ)*Y^2=4*(a:ℤ)*p:=by
  rcases lt_or_gt_of_ne (nz_pair hp hp2 hap ha hpm he).2 with h|h
  ·exact⟨-x,-y,by omega,by linear_combination he⟩
  exact⟨x,y,h,he⟩
 obtain⟨X,Y,hY,hXY⟩:=hex
 have ea:(d:ℤ)*2^j=a:=by exact_mod_cast had.symm
 unfold chart
 simp only[ea]
 by_cases hj:j=0
 ·have ead:(a:ℤ)=d:=by simp[had,hj]
  have eb:b=a:=by
   have:=Int.le_of_dvd hb hbd
   omega
  subst b
  have hz:=(nz_pair hp hp2 hap ha hpm hXY).1
  have hv:(a:ℤ)≤ |2*(a:ℤ)*X+a*Y|:=
   Int.le_of_dvd (abs_pos.mpr hz)
    (abs_dvd_aux (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)))
  rw[le_abs]at hv
  rcases hv with h|h
  ·exact⟨a,c,X,Y,hb,hb',hbo,hbd,hbc,hY,fun _=> by omega,hXY⟩
  ·exact⟨a,c,-X-Y,Y,hb,hb',hbo,hbd,hbc,hY,fun _=> by linarith,by linear_combination hXY⟩
 exact⟨b,c,X,Y,hb,hb',hbo,hbd,hbc,hY,fun e=> (hj e).elim,hXY⟩
private theorem chart_count{m X d j:ℕ}(hm:0< m) (hX:0< X)
  (hd:0< d) (ho:Odd d) (P:Finset ℕ)
  (hp:∀i∈ P,i.Prime∧2< i∧i≤ X∧m< i^2∧d*2^j< i)
  (hr:∀i∈ P,chart m d j i):
  (P.card:ℝ)≤ (if j=0 then (1:ℝ) else 2)* (Real.pi*X/Real.sqrt m):=by
 classical
 rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
 ·rw[h,card_empty,Nat.cast_zero];split<;> positivity
 unfold chart at hr
 choose! b c x y hb hb' hbo hbd hbc hy hz he using hr
 let a:=(d:ℤ)*2^j
 let z (i:ℕ):=2*a*x i+b i*y i
 let s:=Real.sqrt m
 have hs:0< s:=by unfold s;positivity
 have ha:0< a:=by unfold a;positivity
 let A:=2*(a:ℝ)*s
 let B:=(2:ℝ)*X/s
 have hA:0< A:=by dsimp[A];positivity
 have hB:0< B:=by dsimp[B];positivity
 let u (i:ℕ):=(y i:ℝ)*s
 let v (i:ℕ):=(z i:ℝ)
 have hn (i:ℕ) (hi:i∈ P):0< u i∧(u i)^2+(v i)^2≤ A*B:=by
  have hy':=hy i hi
  refine⟨by dsimp[u];positivity,?_⟩
  have heq:(z i:ℝ)^2+(m:ℝ)*(y i:ℝ)^2=4*(a:ℝ)*i:=by exact_mod_cast he i hi
  have he':A*B=4*(a:ℝ)*X:=by unfold A B;field_simp;ring
  have hs2:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
  unfold u v
  rw[mul_pow,hs2,he']
  have hh:(i:ℝ)≤ X:=by exact_mod_cast (hp i hi).2.2.1
  linarith only[heq,mul_le_mul_of_nonneg_left hh (show 0≤ (a:ℝ) by positivity)]
 have hdet (i:ℕ) (hi:i∈ P) (l:ℕ) (hl:l∈ P) (hil:i≠ l):
   A≤ |u i*v l-v i*u l|:=by
  have hpa:¬(i:ℤ)∣ a:=by
   intro h
   have h':(d:ℤ)*2^j< i:=by exact_mod_cast (hp i hi).2.2.2.2
   exact h'.not_ge (Int.le_of_dvd ha h)
  have hpr:Prime (i:ℤ):=Int.prime_iff_natAbs_prime.mpr (by simpa using (hp i hi).1)
  have hi2:=(hp i hi).2.1
  have hp2:¬(i:ℤ)∣ 2:=fun h=> by have:=Int.le_of_dvd (by decide:(0:ℤ)<2) h;omega
  have hpk:¬(i:ℤ)∣ 4*a:=hpr.not_dvd_mul (hpr.not_dvd_mul hp2 hp2) hpa
  have hg:1≤ |z i*y l-y i*z l|:=det_gap (a:=1) (b:=m) (k:=4*a) (d:=1)
   (hp i hi).1 (hp l hl).1 hil hpk (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
   (by rw[one_mul];exact he i hi) (by rw[one_mul];exact he l hl)
  have hbe:=residue_unique hd ho (hb i hi) (hb' i hi) (hbo i hi) (hbd i hi)
   (hbc i hi) (hb l hl) (hb' l hl) (hbo l hl) (hbd l hl) (hbc l hl)
  have hdiv:2*a∣ z i*y l-y i*z l:=by
   refine⟨x i*y l-y i*x l,?_⟩
   unfold z
   rw[hbe]
   ring
  have hgg:2*(a:ℝ)≤ |(z i:ℝ)*y l-(y i:ℝ)*z l|:=by
   exact_mod_cast (Int.le_of_dvd (show 0< |z i*y l-y i*z l| by omega) (abs_dvd_aux hdiv))
  unfold A u v
  rw[abs_sub_comm,show(z i:ℝ)*((y l:ℝ)*s)-(y i:ℝ)*s*z l=
    ((z i:ℝ)*y l-(y i:ℝ)*z l)*s by ring,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right hgg hs.le
 split_ifs with hj
 ·rw[show(1:ℝ)*(Real.pi*X/Real.sqrt m)=Real.pi/2*B by dsimp[B,s];ring]
  apply angles P u v hA hB _ hdet
  intro i hi
  have hv:(a:ℝ)≤ v i:=by
   have ha':a= (d:ℤ):=by simp[a,hj]
   rw[ha']
   dsimp[v,z,a]
   exact_mod_cast hz i hi hj
  have hu:1≤ (y i:ℝ):=by exact_mod_cast (show 1≤ y i from hy i hi)
  have h0:0< (a:ℝ):=by positivity
  refine⟨(hn i hi).1,h0.trans_le hv,(hn i hi).2,?_⟩
  unfold A u
  nlinarith only[mul_le_mul_of_nonneg_right
   (mul_le_mul hu hv h0.le (by linarith:0≤(y i:ℝ))) hs.le]
 ·have hk':=hp k hk
  have hkm:(m:ℝ)< (k:ℝ)^2:=by exact_mod_cast hk'.2.2.2.1
  have hkX:(k:ℝ)≤ X:=by exact_mod_cast hk'.2.2.1
  have hsm:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
  have hb1:1≤ B:=by
   rw[show B=2*X/s by rfl,le_div_iff₀ hs]
   nlinarith
  rw[show(2:ℝ)*(Real.pi*X/Real.sqrt m)=Real.pi*B by dsimp[B,s];ring]
  exact circle P u v hA hB
   (one_le_mul_of_one_le_of_one_le (by linarith[Real.pi_gt_three]) hb1) hn hdet
private theorem ramified{m x u y:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hu:u∣ m+x^2) (h4:¬4∣ u) (h2:2∣ u → 2∣ y) (hxy:x∣ y)
  (hpr:∀p:ℕ,p.Prime → p≠ 2 → p∣ u → p*p≤ m):u∣ y:=by
 have aux (p:ℕ) (hp:p.Prime) (hne:p≠ 2) (hd:p∣ u):p∣ x:=by
  have hh:=hd.trans hu
  have hpm:p∣ m:=by
   by_contra hn
   apply ht.2 p hp hne (hpr p hp hne hd) hn
   have h:=(ZMod.natCast_eq_zero_iff _ p).mpr hh
   push_cast at h ⊢
   exact⟨(x:ZMod p),by rw[← sq];linear_combination-h⟩
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
 have su:Squarefree u:=by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases h:p= 2
  ·subst p
   exact h4 hd
  have hpx:=aux p hp h ((dvd_mul_right p p).trans hd)
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  have hh:p*p∣ x^2:=by rw[sq];exact mul_dvd_mul hpx hpx
  exact(Nat.dvd_add_left hh).mp (hd.trans hu)
 have he:u= Nat.gcd u y:=by
  apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
  intro p hp
  refine⟨fun h=> Nat.dvd_gcd h ?_,fun h=> h.trans (Nat.gcd_dvd_left _ _)⟩
  by_cases hne:p= 2
  ·subst p
   exact h2 h
  exact(aux p hp hne h).trans hxy
 exact he▸ Nat.gcd_dvd_right u y
private theorem odd_part{m a b c:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (ha:0<a) (hab:b≤ a) (hac:a≤ c) (he:b^2+ m= 4*a*c):
  ∃d j:ℕ,d∣ m∧Odd d∧a=d*2^j∧d∣ b∧2*a^2≤ m:=by
 have hh:2*a^2≤ m:=by nlinarith
 obtain⟨j,d,ho,h⟩:=Nat.exists_eq_two_pow_mul_odd ha.ne'
 have ha':d∣ a:=⟨2^j,by rw[h,mul_comm]⟩
 have hd:d∣ m+b^2 :=by
  rw[add_comm,he]
  exact ha'.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
 have h2:¬2∣ d:=by rw[Nat.odd_iff]at ho;omega
 have hb:d∣ b:=by
  refine ramified ht hs hd (fun h=> h2 (dvd_trans (by decide:2∣ 4) h))
   (fun h=> (h2 h).elim) (dvd_refl _) ?_
  intro p _ _ hp
  have:=Nat.le_of_dvd ha (hp.trans ha')
  nlinarith
 exact⟨d,j,(Nat.dvd_add_left (hb.trans (dvd_pow_self _ (by decide:2≠0)))).mp hd,
  ho,by rw[h,mul_comm],hb,hh⟩
private theorem hit_chart{m p:ℕ}(ht:IsTerm m) (hsq:Squarefree m) (h8:m%8=7)
  (hp:p.Prime) (ho:2<p) (hs:∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0):
  m< p^2∧∃d j:ℕ,d∣ m∧2*(d*2^j)^2≤ m∧chart m d j p:=by
 have large:m< p^2:=by
  obtain⟨t,ht',he⟩:=hs
  let:Fact p.Prime:=⟨hp⟩
  by_contra! h
  apply ht.2 p hp (by omega) (by nlinarith)
  ·intro hd
   rw[(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero]at he
   exact ht' (eq_zero_of_pow_eq_zero he)
  ·exact⟨t,by push_cast;linear_combination-he⟩
 refine⟨large,?_⟩
 obtain⟨t,ht0,he⟩:=hs
 let:Fact p.Prime:=⟨hp⟩
 have hpn:¬p∣ m:=by
  intro hd
  rw[(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero]at he
  exact ht0 (eq_zero_of_pow_eq_zero he)
 have hnd:¬(p:ℤ)∣ (t.val:ℤ):=by
  rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using ht0
 have hd:(p:ℤ)∣ (t.val:ℤ)^2+m:=by
  rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using he
 obtain⟨e,f,hD,hcop,_⟩:=split_aux (n:=m) (by omega) (by exact_mod_cast hp.pos:0< (p:ℤ))
  (odd_cop hp (by omega)) (coprime_prime hp hnd) hd
 obtain⟨a,b,c,x,y,ha,hdisc,hab,hac,hb,_,hv⟩:=
  reduce (p:=p) ht.1 ⟨p,by exact_mod_cast hp.pos,e,f,1,0,hD,pr_cop hcop f,by ring⟩
 rw[abs_of_nonneg hb]at hab
 have h4:b^2+(m:ℤ)=4*(a*c):=by linarith
 have hbo:b%2=1:=by rcases residue_four b with h|h<;> omega
 have hnat:b.toNat^2+m=4*a.toNat*c.toNat:=by
  apply Int.ofNat_inj.mp
  push_cast
  rw[Int.toNat_of_nonneg hb,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg (by omega:0≤ c)]
  linarith
 obtain⟨d,j,hd,_,had,hbd,hsize⟩:=odd_part ht hsq (by omega) (by omega) (by omega) hnat
 refine⟨d,j,hd,had▸ hsize,?_⟩
 apply to_chart hp ho hpn (a:=a.toNat) (by nlinarith) (by omega) had (b:=b) (c:=c)
  (x:=x) (y:=y) (by omega) (by omega) hbo
 ·have hh:=Int.natCast_dvd_natCast.mpr hbd
  rwa[Int.toNat_of_nonneg hb]at hh
 ·rw[Int.toNat_of_nonneg ha.le];linarith
 ·rw[Int.toNat_of_nonneg ha.le]
  linear_combination 4*a*hv+y^2*hdisc
private def balance(w:ℕ → ℝ) (S T:Finset ℕ):=
 (∑q∈ S,w q) - 2*∑q∈ T,w q
private theorem moments(w:ℕ → ℝ) (S:Finset ℕ):
  (∑T∈ S.powerset,balance w S T)= 0∧
  (∑T∈ S.powerset,(balance w S T)^2)=
   (2:ℝ)^S.card*∑q∈ S,(w q)^2:=by
 induction S using Finset.induction_on with
 | empty=> simp[balance]
 | @insert p S hp ih=>
  have h1 (T:Finset ℕ):balance w (insert p S) T= balance w S T+ w p:=by
   unfold balance
   rw[sum_insert hp]
   ring
  have h2 (T:Finset ℕ) (hT:T∈ S.powerset):
    balance w (insert p S) (insert p T)= balance w S T - w p:=by
   rw[h1]
   unfold balance
   rw[sum_insert (notMem_mono (mem_powerset.mp hT) hp)]
   ring
  constructor
  ·rw[sum_powerset_insert hp,← sum_add_distrib]
   calc
     _=∑T∈ S.powerset,2* balance w S T:=by
       apply sum_congr rfl
       intro T hT
       rw[h2 T hT,h1]
       ring
     _= _:=by rw[← mul_sum,ih.1,mul_zero]
  ·rw[sum_powerset_insert hp,← sum_add_distrib]
   calc
     _=∑T∈ S.powerset,(2* (balance w S T)^2+ 2*(w p)^2):=by
       apply sum_congr rfl
       intro T hT
       rw[h2 T hT,h1]
       ring
     _= _:=by
       rw[sum_add_distrib,← mul_sum,ih.2,sum_const,nsmul_eq_mul,card_powerset,
         card_insert_of_notMem hp,sum_insert hp,pow_succ]
       push_cast
       ring
private theorem balance_sum(w:ℕ → ℝ) (S:Finset ℕ) (hs:S.Nonempty):
  (∑T∈ S.powerset,max (balance w S T) 0)≤
   (2:ℝ)^(S.card-1)*Real.sqrt (∑q∈ S,(w q)^2):=by
 have hc:=sum_mul_sq_le_sq_mul_sq S.powerset (fun _=> (1:ℝ)) (fun T=> |balance w S T|)
 simp only[one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,card_powerset,
  Nat.cast_pow,Nat.cast_ofNat,(moments w S).2]at hc
 have h:(∑T∈ S.powerset,|balance w S T|)≤
   (2:ℝ)^S.card*Real.sqrt (∑q∈ S,(w q)^2):=by
  apply le_of_sq_le_sq _ (by positivity)
  rw[mul_pow,Real.sq_sqrt (by positivity)]
  linarith only[hc]
 have he:2*(∑T∈ S.powerset,max (balance w S T) 0)=
   ∑T∈ S.powerset,|balance w S T|:=by
  conv_rhs=> rw[← add_zero (∑T∈ S.powerset,|balance w S T|),← (moments w S).1]
  rw[mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rcases le_total (balance w S T) 0 with h|h
  ·rw[max_eq_right h,abs_of_nonpos h];ring
  ·rw[max_eq_left h,abs_of_nonneg h];ring
 have h2:(2:ℝ)^S.card=2*2^(S.card-1):=by
  conv_lhs=> rw[show S.card=S.card-1+1 by have:=card_pos.mpr hs;omega,pow_succ']
 rw[h2]at h
 linarith
private theorem aggregate{m X d:ℕ}(hm:0< m) (hX:0< X)
  (hd:0< d) (ho:Odd d) (P:Finset ℕ)
  (hp:∀i∈ P,i.Prime∧2< i∧i≤ X∧m< i^2)
  (hr:∀i∈ P,∃j:ℕ,2*(d*2^j)^2≤ m∧chart m d j i):
  (P.card:ℝ)≤ max ((Real.log m - 2*Real.log d)/ Real.log 2) 0*
   (Real.pi*X/Real.sqrt m):=by
 classical
 let V:=Real.pi*X/Real.sqrt m
 have hv:0≤ V:=by dsimp[V];positivity
 rcases P.eq_empty_or_nonempty with h|h
 ·rw[h,card_empty,Nat.cast_zero];exact mul_nonneg (le_max_right ..) hv
 choose! j hj hc using hr
 obtain⟨k,hk,hmax⟩:=exists_max_image P j h
 let F (u:ℕ):=P.filter (fun i=> j i=u)
 have he:P.card=∑u∈ range (j k+1),(F u).card:=
  card_eq_sum_card_fiberwise (f:=j) (fun i hi=> mem_range.mpr (Nat.lt_succ_of_le (hmax i hi)))
 have count (u:ℕ):((F u).card:ℝ)≤ (if u=0 then (1:ℝ) else 2)*V:=by
  refine chart_count hm hX hd ho (F u) ?_ ?_
  ·intro i hi
   obtain⟨hi',hu⟩:=mem_filter.mp hi
   subst u
   obtain⟨hi1,hi2,hi3,hi4⟩:=hp i hi'
   exact⟨hi1,hi2,hi3,hi4,by nlinarith[hj i hi']⟩
  ·intro i hi
   obtain⟨hi',hu⟩:=mem_filter.mp hi
   subst u
   exact hc i hi'
 have hcount:(P.card:ℝ)≤ (1+2*(j k:ℝ))*V:=by
  rw[he,Nat.cast_sum]
  refine(sum_le_sum (fun u _=> count u)).trans_eq ?_
  rw[sum_range_succ']
  simp
  ring
 have hl:1+2*(j k:ℝ)≤ (Real.log m - 2*Real.log d)/Real.log 2:=by
  have hh:2*((d:ℝ)*2^(j k))^2≤ m:=by exact_mod_cast hj k hk
  have hs:=Real.log_le_log (by positivity) hh
  rw[Real.log_mul (by norm_num) (by positivity),Real.log_pow,
   Real.log_mul (by positivity) (by positivity),Real.log_pow]at hs
  rw[le_div_iff₀ (Real.log_pos (by norm_num))]
  push_cast at hs
  linarith
 exact hcount.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left hl) hv)
private theorem bits_log{n:ℕ}(hs:Squarefree n):
  (∑p∈ n.primeFactors,Real.log (p:ℝ)/Real.log 2)= Real.log n/ Real.log 2:=by
 rw[← sum_div,← Real.log_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
 intro p hp
 exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
theorem count_split_mod7{m X:ℕ}(hm:1652555776≤ m) (hsq:Squarefree m)
  (h8:m % 8= 7) (ht:IsTerm m) (hX:0< X) (P:Finset ℕ)
  (hP:∀p∈ P,p.Prime∧2< p∧p≤ X∧∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0):
  (P.card:ℝ)≤ Real.pi* ((2 ^ (m.primeFactors.card - 1):ℝ)*
   Real.sqrt (∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2))*
   ((X:ℝ)/ Real.sqrt (m:ℝ)):=by
 classical
 have hc (p:ℕ) (hp:p∈ P):=hit_chart ht hsq h8 (hP p hp).1
  (hP p hp).2.1 (hP p hp).2.2.2
 choose! d j hd hj hr using fun p hp=> (hc p hp).2
 let S:=m.primeFactors
 let key (i:ℕ):=(d i).primeFactors
 let F (T:Finset ℕ):=P.filter (fun i=> key i=T)
 let w (p:ℕ):=Real.log (p:ℝ)/ Real.log 2
 let V:=Real.pi* X/ Real.sqrt m
 have hV:0≤ V:=by dsimp[V];positivity
 have he:P.card=∑T∈ S.powerset,(F T).card:=
  card_eq_sum_card_fiberwise (f:=key) (fun i hi=>
   mem_powerset.mpr (Nat.primeFactors_mono (hd i hi) hsq.ne_zero))
 have bound (T:Finset ℕ):
   ((F T).card:ℝ)≤ max (balance w S T) 0* V:=by
  rcases (F T).eq_empty_or_nonempty with h|⟨k,hk⟩
  ·rw[h,card_empty,Nat.cast_zero];exact mul_nonneg (le_max_right ..) hV
  obtain⟨hk,htk⟩:=mem_filter.mp hk
  have hdk:=hsq.squarefree_of_dvd (hd k hk)
  have hodd:Odd (d k):=by
   have hnd:¬2∣ d k:=fun h=> by have:=h.trans (hd k hk);omega
   rw[Nat.odd_iff]
   omega
  have hb:balance w S T= (Real.log m - 2*Real.log (d k))/Real.log 2:=by
   rw[← htk]
   unfold balance w S key
   rw[bits_log hsq,bits_log hdk]
   ring
  rw[hb]
  apply aggregate ht.1 hX (Nat.pos_of_ne_zero hdk.ne_zero) hodd
  ·intro i hi
   have hi':=(mem_filter.mp hi).1
   exact⟨(hP i hi').1,(hP i hi').2.1,(hP i hi').2.2.1,(hc i hi').1⟩
  ·intro i hi
   obtain⟨hi,hti⟩:=mem_filter.mp hi
   have heq:d k= d i:=by
    have h1:=Nat.prod_primeFactors_of_squarefree hdk
    have h2:=Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (hd i hi))
    have hh:(d k).primeFactors= (d i).primeFactors:=htk.trans hti.symm
    exact h1.symm.trans ((congrArg (fun s:Finset ℕ=>∏p∈ s,p) hh).trans h2)
   rw[heq]
   exact⟨j i,hj i hi,hr i hi⟩
 have hS:S.Nonempty:=by
  obtain⟨p,hp,hpm⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  exact⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,hsq.ne_zero⟩⟩
 rw[he,Nat.cast_sum]
 refine(sum_le_sum (fun T _=> bound T)).trans ?_
 rw[← sum_mul]
 refine(mul_le_mul_of_nonneg_right (balance_sum w S hS) hV).trans_eq ?_
 dsimp only[V,S,w]
 ring
end
end A309129Mod7
namespace A309129Param
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators
noncomputable section
private theorem ramified{m x u y:ℕ}(ht:IsTerm m) (hs:Squarefree m)
  (hu:u∣ m+x^2) (h4:¬4∣ u) (h2:2∣ u → 2∣ y) (hxy:x∣ y)
  (hpr:∀p:ℕ,p.Prime → p≠ 2 → p∣ u → p*p≤ m):u∣ y:=by
 have aux (p:ℕ) (hp:p.Prime) (hne:p≠ 2) (hd:p∣ u):p∣ x:=by
  have hh:=hd.trans hu
  have hpm:p∣ m:=by
   by_contra hn
   apply ht.2 p hp hne (hpr p hp hne hd) hn
   have h:=(ZMod.natCast_eq_zero_iff _ p).mpr hh
   push_cast at h ⊢
   exact⟨(x:ZMod p),by rw[← sq];linear_combination-h⟩
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
 have su:Squarefree u:=by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases h:p= 2
  ·subst p
   exact h4 hd
  have hpx:=aux p hp h ((dvd_mul_right p p).trans hd)
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  have hh:p*p∣ x^2:=by rw[sq];exact mul_dvd_mul hpx hpx
  exact(Nat.dvd_add_left hh).mp (hd.trans hu)
 have he:u= Nat.gcd u y:=by
  apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
  intro p hp
  refine⟨fun h=> Nat.dvd_gcd h ?_,fun h=> h.trans (Nat.gcd_dvd_left _ _)⟩
  by_cases hne:p= 2
  ·subst p
   exact h2 h
  exact(aux p hp hne h).trans hxy
 exact he▸ Nat.gcd_dvd_right u y
private theorem lift_two{m:ℕ}(hm:m%8=7) (j:ℕ):
  ∃b c:ℕ,Odd b∧b≤ 2^(j+1)∧m+b^2=4*2^(j+1)*c:=by
 induction j with
 | zero=>
  exact⟨1,m/8+1,by decide,by decide,by norm_num;omega⟩
 | succ j ih=>
  obtain⟨b,c,hb,hb',hc⟩:=ih
  let A:ℕ:=2^(j+1)
  have h2:2∣ A:=dvd_pow_self _ (by omega)
  change b≤ A at hb'
  change m+b^2=4*A*c at hc
  rw[pow_succ]
  change∃x y:ℕ,Odd x∧x≤ A*2∧m+x^2=4*(A*2)*y
  by_cases h:2∣ c
  ·obtain⟨u,hu⟩:=h
   exact⟨b,u,hb,by omega,by rw[hc,hu];ring⟩
  rw[Nat.odd_iff]at hb
  let x:=2*A-b
  have hx:x+b=2*A:=by dsimp[x];omega
  have hc':2∣ c+A-b:=by omega
  obtain⟨u,hu⟩:=hc'
  have huv:c+A=b+2*u:=by omega
  refine⟨x,u,Nat.odd_iff.mpr (by omega),by omega,?_⟩
  nlinarith only[hc,congrArg (fun z=> z^2) hx,congrArg (fun z=> z*b) hx,
   congrArg (fun z=> z*A) huv]
theorem dyadic{m:ℕ}(hm:7392< m) (hm':m≤ 86000000000000)
  (hs:Squarefree m) (h8:m%8=7) (ht:IsTerm m):
  ∃j t u v:ℕ,6≤ j∧j≤ 23∧t≤ j∧Odd u∧Odd v∧
   (2^j)^2≤ m∧m< 4*(2^j)^2∧u*v≤ 2^j∧
   m+(u*v)^2=4*2^j*2^t*u:=by
 let j:=Nat.log 4 m
 have h1:4^j≤ m:=Nat.pow_log_le_self _ (by omega)
 have h2:m< 4^(j+1):=Nat.lt_pow_succ_log_self (by decide:1<4) _
 have hj:6≤ j:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<4) (show j+1≤ 6 by omega)
  omega
 have hj':j≤ 23:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<4) (show 24≤ j by omega)
  omega
 let A:ℕ:=2^j
 have ha:0< A:=by dsimp[A];positivity
 have he:4^j=A^2:=by dsimp[A];rw[← pow_mul,mul_comm,pow_mul];norm_num
 rw[pow_succ',he]at h2
 rw[he]at h1
 obtain⟨b,c,hb,hb',hc⟩:=lift_two h8 (j-1)
 rw[Nat.sub_add_cancel (by omega:1≤ j)]at hb' hc
 change b≤ A at hb'
 change m+b^2=4*A*c at hc
 have hc0:c≠ 0:=by intro h;rw[h]at hc;omega
 have hca:4*c≤ 5*A:=by
  by_contra! h
  nlinarith
 have hc2:c^2≤ m:=by
  rcases le_total c A with h|h
  ·nlinarith
  ·nlinarith
 obtain⟨t,u,ho,hcu⟩:=Nat.exists_eq_two_pow_mul_odd hc0
 have htu:2^t≤ c:=Nat.le_of_dvd (by omega) ⟨u,hcu⟩
 have htj:t≤ j:=by
  by_contra! h
  have hh:=Nat.pow_le_pow_right (by decide:0<2) (show j+1≤ t by omega)
  rw[pow_succ]at hh
  change A*2≤ 2^t at hh
  omega
 have hu:u∣ c:=⟨2^t,by rw[hcu,mul_comm]⟩
 have hu':u∣ m+b^2:=by rw[hc];exact hu.trans (dvd_mul_left _ _)
 have hu2:¬2∣ u:=by rw[Nat.odd_iff]at ho;omega
 have hub:u∣ b:=by
  refine ramified ht hs hu' (fun h=> hu2 (dvd_trans (by decide:2∣ 4) h))
   (fun h=> (hu2 h).elim) (dvd_refl _) ?_
  intro p _ _ h
  have:=Nat.le_of_dvd (show 0<c by omega) (h.trans hu)
  nlinarith
 obtain⟨v,hv⟩:=hub
 rw[hv]at hb hb' hc
 refine⟨j,t,u,v,hj,hj',htj,ho,(Nat.odd_mul.mp hb).2,h1,h2,hb',?_⟩
 rw[hc,hcu,mul_assoc]
 dsimp[A]
 ring
end
end A309129Param
namespace A004432Spacing
open Real Finset MeasureTheory
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open Real
namespace A004432Det
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable{c p:ℕ}
section field
variable [hp:Fact p.Prime] [hi:Fact (IsInert c p)]
instance:CharP (Fp2 c p) p:=charP_of_injective_algebraMap algebraMap_injective p
end field
end A004432Det
end
section
namespace A004432Det
open Matrix Module
end A004432Det
end
section
namespace A004432Det
open Polynomial
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable{K:Type*} [CommRing K]
end poly
variable (q R:ℕ)
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
variable (q R:ℕ)
end A004432Det.Divisibility
namespace A004432Det
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
end A004432Det.Primes
end
section
namespace A004432Det.Primes
end A004432Det.Primes
end
namespace A004432Det
end A004432Det
namespace A004432DetComparison
open Real
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real A004432DetComparison
end A004432PrimeMass
namespace A003171DetBridge
open Finset Real A004432DetComparison A004432PrimeMass
end A003171DetBridge
namespace A309129HighR
private def tile(p mask:ℕ):ℕ → ℕ
 | 0=> mask
 | k+ 1=>
  let old:=tile p mask k
  old ||| (old<<< (p* 2 ^ k))
private abbrev tile_keeps(p mask k i:ℕ) (hi:i< p* 2 ^ k)
  (hbit:mask.testBit (i % p)= true):(tile p mask k).testBit i= true:=by
 induction k generalizing i with
 | zero=>
  have hlt:i< p:=by simpa using hi
  simpa only[tile,Nat.mod_eq_of_lt hlt] using hbit
 | succ k ih=>
  let t:=p* 2 ^ k
  have he:p* 2 ^ (k+ 1)= t+ t:=by dsimp[t];rw[pow_succ];ring
  rw[he]at hi
  by_cases hlt:i< t
  ·have hx:=ih i hlt hbit
   simp[tile,Nat.testBit_or,hx]
  ·have hle:t≤ i:=by omega
   have hsub:(i - t) % p= i % p:=by
    calc
      _= ((i - t)+ p* 2 ^ k) % p:=by simp[Nat.add_mod]
      _= i % p:=congrArg (fun a=> a % p) (Nat.sub_add_cancel hle)
   have hx:=ih (i - t) (by change i - t< t;omega) (by rw[hsub];exact hbit)
   change((tile p mask k) ||| (tile p mask k<<< t)).testBit i= true
   simp[Nat.testBit_or,Nat.testBit_shiftLeft,hle,hx]
private structure QRRow where
 p:ℕ
 depth:ℕ
 mqr:ℕ
 mnqr:ℕ
 deriving DecidableEq
private def ValidQRRow(d:QRRow):Prop:=
 d.p.Prime∧d.p≠ 2∧4* d.p ^ 2< 86000000000001∧512+ d.p≤ d.p* 2 ^ d.depth∧
 (∀r:Fin d.p,d.mqr.testBit r.val= false ↔ (0< r.val∧∃t:Fin d.p,(t.val ^ 2) % d.p= r.val))∧
 (∀r:Fin d.p,d.mnqr.testBit r.val= false ↔ (0< r.val∧d.mqr.testBit r.val= true))
private instance (d:QRRow):Decidable (ValidQRRow d):=by unfold ValidQRRow;infer_instance
private def qrRows30:List QRRow:=[
 ⟨3,8,5,3⟩,
 ⟨5,7,13,19⟩,
 ⟨7,7,105,23⟩,
 ⟨11,6,1477,571⟩,
 ⟨13,6,2533,5659⟩,
 ⟨17,5,23785,107287⟩,
 ⟨19,5,324877,199411⟩,
 ⟨23,5,8047777,340831⟩,
 ⟨29,5,204397837,332473075⟩,
 ⟨31,5,1843574857,303908791⟩,
 ⟨37,4,41370444133,96068509339⟩,
 ⟨41,4,328519579849,1870503675703⟩,
 ⟨43,4,5117392458157,3678700564051⟩,
 ⟨47,4,136111353015329,4626135339999⟩,
 ⟨53,4,3697175711994157,5310023542746835⟩,
 ⟨59,4,420134283961986373,156326468341437115⟩,
 ⟨61,4,642916798280633797,1662926210933060155⟩,
 ⟨67,4,85765845717156641197,61808106872519771731⟩,
 ⟨71,4,2341131200001827039361,20052041432995567487⟩,
 ⟨73,4,384875580742593342625,9059857384996697084767⟩,
 ⟨79,3,514530376159922758013129,89932533647391829339959⟩,
 ⟨83,3,6760295319107447612563813,2911111237809585785085595⟩,
 ⟨89,3,92163013807473543562719433,526807005835216593886842679⟩,
 ⟨97,3,6380052750319376475725948065,152076272278209298711361952607⟩,
 ⟨101,3,984868415575749434490170416525,1550432784880709368503235994227⟩,
 ⟨103,3,8380836455856367035149074832489,1760368345969468176824550810519⟩,
 ⟨107,3,112179985842924846443223265477093,50079290986288516948354744811035⟩,
 ⟨109,3,176014145500707040523653282164037,473022961816146413042658758988475⟩,
 ⟨113,3,1797644397492755318821822240789609,8586949319576899938239170417650583⟩,
 ⟨127,3,139350668167779336761820312993065358569,30790515292689894969866990722818747159⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev qrRows30_cert:qrRows30.all (fun d=> decide (ValidQRRow d))= true:=by
 decide+kernel
private abbrev qrRow_valid(d:QRRow) (hd:d∈ qrRows30):ValidQRRow d:=
 of_decide_eq_true ((List.all_eq_true.mp qrRows30_cert) d hd)
private lemma int_split_of_qr_bit{L q:ℕ} {d:QRRow}(h:ValidQRRow d)
  (hL:L % d.p≠ 0)
  (hbit:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit (q % d.p)= false):
  d.p.Prime∧d.p≠ 2∧4* d.p ^ 2< 86000000000001∧
   ∃t:ℤ,¬(d.p:ℤ)∣ t∧(d.p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ):=by
 obtain⟨hp,ho,h4,_,hmqr,hmnqr⟩:=h
 have:Fact d.p.Prime:=⟨hp⟩
 let a:ℕ:=d.p - L % d.p
 have ha_lt:a< d.p:=by
  have:=Nat.mod_lt L hp.pos
  dsimp[a];omega
 have ha_pos:0< a:=by
  have:=Nat.mod_lt L hp.pos
  dsimp[a];omega
 have ha_mod:(a:ZMod d.p)= -(L:ZMod d.p):=by
  have h1:a+ L % d.p= d.p:=by have:=Nat.mod_lt L hp.pos;dsimp[a];omega
  have h2:((a+ L % d.p:ℕ):ZMod d.p)= 0:=by rw[h1,ZMod.natCast_self]
  have h3:((L % d.p:ℕ):ZMod d.p)= (L:ZMod d.p):=ZMod.natCast_mod L d.p
  push_cast at h2
  rw[h3]at h2
  exact eq_neg_of_add_eq_zero_left h2
 have ha_nz:(a:ZMod d.p)≠ 0:=by
  intro hz
  have:=(ZMod.natCast_eq_zero_iff a d.p).mp hz
  exact absurd (Nat.le_of_dvd ha_pos this) (not_le_of_gt ha_lt)
 have hsq_prod:∃u:ZMod d.p,u≠ 0∧u ^ 2= (a:ZMod d.p)* (q:ZMod d.p):=by
  cases hLbit:d.mqr.testBit a with
  | false=>
   have hbit':d.mqr.testBit (q % d.p)= false:=by
    simpa only[a,hLbit,↓reduceIte] using hbit
   obtain⟨_,t1,ht1⟩:=(hmqr ⟨a,ha_lt⟩).mp hLbit
   obtain⟨hqpos,t2,ht2⟩:=(hmqr ⟨q % d.p,Nat.mod_lt _ hp.pos⟩).mp hbit'
   dsimp only at hqpos
   have ht1Z:((t1.val:ZMod d.p) ^ 2)= (a:ZMod d.p):=by
    have h':((t1.val ^ 2 % d.p:ℕ):ZMod d.p)= (a:ZMod d.p):=by rw[ht1]
    rw[ZMod.natCast_mod]at h'
    simpa using h'
   have ht2Z:((t2.val:ZMod d.p) ^ 2)= (q:ZMod d.p):=by
    have h':((t2.val ^ 2 % d.p:ℕ):ZMod d.p)= ((q % d.p:ℕ):ZMod d.p):=by rw[ht2]
    rw[ZMod.natCast_mod,ZMod.natCast_mod]at h'
    simpa using h'
   have hq_nz:(q:ZMod d.p)≠ 0:=by
    intro hz
    have:=(ZMod.natCast_eq_zero_iff q d.p).mp hz
    exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
   refine⟨(t1.val:ZMod d.p)* (t2.val:ZMod d.p),?_,?_⟩
   ·intro h0
    have:((t1.val:ZMod d.p)* (t2.val:ZMod d.p)) ^ 2= 0:=by rw[h0];ring
    rw[mul_pow,ht1Z,ht2Z]at this
    exact mul_ne_zero ha_nz hq_nz this
   ·rw[mul_pow,ht1Z,ht2Z]
  | true=>
   have hbit':d.mnqr.testBit (q % d.p)= false:=by
    simpa only[a,hLbit,Bool.true_eq_false,↓reduceIte] using hbit
   obtain⟨hqpos,hqmqr⟩:=(hmnqr ⟨q % d.p,Nat.mod_lt _ hp.pos⟩).mp hbit'
   dsimp only at hqpos hqmqr
   have hq_nz:(q:ZMod d.p)≠ 0:=by
    intro hz
    have:=(ZMod.natCast_eq_zero_iff q d.p).mp hz
    exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
   have hnot_sq:∀x:ℕ,x< d.p → 0< x → d.mqr.testBit x= true →¬IsSquare (x:ZMod d.p):=by
    intro x hxlt hxpos hxbit ⟨r,hr⟩
    have hr_eq:(r.val ^ 2) % d.p= x:=by
     have hz:((r.val ^ 2:ℕ):ZMod d.p)= (x:ZMod d.p):=by
      push_cast;rw[ZMod.natCast_zmod_val,sq,← hr]
     have hmod:=congrArg ZMod.val hz
     rw[ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hxlt]at hmod
     exact hmod
    have hfalse:=(hmqr ⟨x,hxlt⟩).mpr ⟨hxpos,⟨r.val,r.val_lt⟩,hr_eq⟩
    rw[hxbit]at hfalse
    exact Bool.noConfusion hfalse
   have ha_nsq:¬IsSquare ((a:ℤ):ZMod d.p):=by
    simpa using hnot_sq a ha_lt ha_pos hLbit
   have hq_nsq:¬IsSquare (((q % d.p:ℕ):ℤ):ZMod d.p):=by
    simpa using hnot_sq (q % d.p) (Nat.mod_lt _ hp.pos) hqpos hqmqr
   have hla:legendreSym d.p (a:ℤ)= -1:=
    (legendreSym.eq_neg_one_iff d.p).mpr ha_nsq
   have hlq:legendreSym d.p ((q % d.p:ℕ):ℤ)= -1:=
    (legendreSym.eq_neg_one_iff d.p).mpr hq_nsq
   have hlprod:legendreSym d.p ((a:ℤ)* ((q % d.p:ℕ):ℤ))= 1:=by
    rw[legendreSym.mul,hla,hlq];norm_num
   have hsqZ:IsSquare (((a:ℤ)* ((q % d.p:ℕ):ℤ):ℤ):ZMod d.p):=
    (legendreSym.eq_one_iff d.p (by
     push_cast;exact mul_ne_zero ha_nz hq_nz)).mp hlprod
   obtain⟨u,hu⟩:=hsqZ
   push_cast at hu
   refine⟨u,?_,by rw[sq,← hu]⟩
   intro h0
   rw[h0,mul_zero]at hu
   exact mul_ne_zero ha_nz hq_nz hu
 obtain⟨u,hu0,husq⟩:=hsq_prod
 rw[ha_mod,neg_mul]at husq
 refine⟨hp,ho,h4,(u.val:ℤ),?_,?_⟩
 ·intro hd
  have hz:((u.val:ℤ):ZMod d.p)= 0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw[Int.cast_natCast,ZMod.natCast_zmod_val]at hz
  exact hu0 hz
 ·apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw[ZMod.natCast_zmod_val,husq,neg_add_cancel]
private def tiledQRRows(ds:List QRRow):List (ℕ×ℕ×ℕ×ℕ):=
 ds.map fun d=> (d.p,d.mqr,tile d.p d.mqr d.depth,tile d.p d.mnqr d.depth)
private def stepQR(L qmin:ℕ):List (ℕ×ℕ×ℕ×ℕ) → ℕ → ℕ
 | [],s=> s
 | (p,mqr,tqr,tnqr)::rest,s=>
  if s= 0 then 0 else
  let rem:=L % p
  if rem= 0 then stepQR L qmin rest s
  else
   let tmask:=if mqr.testBit (p - rem)= false then tqr else tnqr
   stepQR L qmin rest (s &&& (tmask>>> (qmin % p)))
private lemma stepQR_keeps(L qmin k:ℕ) (hk:k< 512)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* (qmin+ k):ℕ):ℤ))):
  ∀(ds:List QRRow),(∀d∈ ds,ValidQRRow d) →
   ∀s:ℕ,s.testBit k= true → (stepQR L qmin (tiledQRRows ds) s).testBit k= true:=by
 intro ds
 induction ds with
 | nil=>
  intro _ s hs;exact hs
 | cons d rest ih=>
  intro hv s hs
  have hs_ne:s≠ 0:=by intro h0;rw[h0]at hs;simp at hs
  simp only[tiledQRRows,List.map_cons,stepQR,if_neg hs_ne]
  by_cases hrem:L % d.p= 0
  ·rw[if_pos hrem]
   exact ih (fun x hx=> hv x (by simp[hx])) s hs
  ·rw[if_neg hrem]
   have hd:=hv d (by simp)
   have hbit:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit ((qmin+ k) % d.p)= true:=by
    cases hb:(if d.mqr.testBit (d.p - L % d.p)= false then d.mqr else d.mnqr).testBit ((qmin+ k) % d.p) with
    | true=> rfl
    | false=>
     obtain⟨hp,ho,h4,ht⟩:=int_split_of_qr_bit hd hrem hb
     exact absurd ht (hno d.p hp ho h4)
   have hK:((if d.mqr.testBit (d.p - L % d.p)= false then tile d.p d.mqr d.depth else tile d.p d.mnqr d.depth)>>> (qmin % d.p)).testBit k= true:=by
    have hmod:(qmin % d.p+ k) % d.p= (qmin+ k) % d.p:=by simp[Nat.add_mod]
    have hlt:=Nat.mod_lt qmin hd.1.pos
    have hwidth:=hd.2.2.2.1
    split_ifs at hbit ⊢
    ·have ht:=tile_keeps d.p d.mqr d.depth (qmin % d.p+ k) (by omega) (by rw[hmod];exact hbit)
     simpa[Nat.testBit_shiftRight] using ht
    ·have ht:=tile_keeps d.p d.mnqr d.depth (qmin % d.p+ k) (by omega) (by rw[hmod];exact hbit)
     simpa[Nat.testBit_shiftRight] using ht
   exact ih (fun x hx=> hv x (by simp[hx])) _ (by simp[hs,hK])
private def oddPrimes86:List ℕ:=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449]
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_complete:
  ∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → p∈ oddPrimes86:=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_pw:oddPrimes86.Pairwise (·< ·):=by decide+kernel
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_gt2:oddPrimes86.all (fun p=> decide (2< p))= true:=by decide+kernel
private def minTail:List ℕ → ℕ → ℕ
 | _,0=> 1
 | [],_+ 1=> 0
 | p::ps,k+ 1=> p* minTail ps k
private lemma minTail_le_odd_prod:
  ∀(l:List ℕ),
   l.Pairwise (·< ·) →
   (∀x∈ l,x≤ 449) →
   (∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀a∈ l,a≤ p → p∈ l)) →
   ∀(qs:List ℕ),
    qs.Pairwise (·< ·) →
    (∀q∈ qs,q.Prime∧q≠ 2) →
    (∀a∈ l.head?,∀q∈ qs,a≤ q) →
    minTail l qs.length≤ qs.prod:=by
 intro l
 induction l with
 | nil=>
  intro _ _ _ qs _ _ _
  cases qs with
  | nil=> simp[minTail]
  | cons _ _=> simp[minTail]
 | cons a rest ih=>
  intro hpw hle449 hcomp qs hqpw hqpr hge
  cases qs with
  | nil=> simp[minTail]
  | cons q qrest=>
   simp only[List.length_cons,minTail,List.prod_cons]
   have haq:a≤ q:=hge a rfl q (by simp)
   have hpw_rest:=(List.pairwise_cons.mp hpw).2
   have hqpw_rest:=(List.pairwise_cons.mp hqpw).2
   have hle449_rest:∀x∈ rest,x≤ 449:=fun x hx=> hle449 x (by simp[hx])
   have hcomp_rest:∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀b∈ rest,b≤ p → p∈ rest):=by
    intro p hp449 hpr ho b hb hbp
    have hab:a< b:=(List.pairwise_cons.mp hpw).1 b hb
    have hmem:p∈ a::rest:=hcomp p hp449 hpr ho a (by simp) (by omega)
    rcases List.mem_cons.mp hmem with rfl | hrest
    ·omega
    ·exact hrest
   have hge_rest:∀b∈ rest.head?,∀r∈ qrest,b≤ r:=by
    intro b hb r hr
    cases rest with
    | nil=> simp at hb
    | cons b' rest'=>
     simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
     subst b'
     have hqr:q< r:=(List.pairwise_cons.mp hqpw).1 r hr
     have hb449:b≤ 449:=hle449_rest b (by simp)
     by_contra! hlt
     have hr449:r≤ 449:=by omega
     have hr_pr:=hqpr r (by simp[hr])
     have hr_mem:r∈ a::b::rest':=hcomp r hr449 hr_pr.1 hr_pr.2 a (by simp) (by omega)
     rcases List.mem_cons.mp hr_mem with rfl | hr_rest
     ·omega
     ·rcases List.mem_cons.mp hr_rest with rfl | hr'
      ·omega
      ·have:=(List.pairwise_cons.mp hpw_rest).1 r hr'
       omega
   exact Nat.mul_le_mul haq (ih hpw_rest hle449_rest hcomp_rest qrest hqpw_rest
    (fun x hx=> hqpr x (by simp[hx])) hge_rest)
set_option maxRecDepth 100000 in
private abbrev oddPrimes86_le449:oddPrimes86.all (fun p=> decide (p≤ 449))= true:=by decide+kernel
private def checkRangeSlices(tqr:List (ℕ×ℕ×ℕ×ℕ)) (L qmin qmax:ℕ):ℕ → Bool
 | 0=> true
 | fuel+ 1=>
  if qmax< qmin then true else
  let w:=min 512 (qmax - qmin+ 1)
  stepQR L qmin tqr (2 ^ w - 1)== 0 &&
  checkRangeSlices tqr L (qmin+ 512) qmax fuel
private def checkRange(tqr:List (ℕ×ℕ×ℕ×ℕ)) (L qmin qmax:ℕ):Bool:=
 if qmax< qmin then true else
 let width:=qmax - qmin+ 1
 if 16384< width then false else
 checkRangeSlices tqr L qmin qmax 32
private def checkDFS(tqr:List (ℕ×ℕ×ℕ×ℕ)) (maxD:ℕ):
  List ℕ → ℕ → ℕ → ℕ → Bool
 | _,0,curL,lo_q=>
  let qmin:=max lo_q ((86000000000001+ curL - 1)/ curL)
  let qmax:=maxD/ curL
  checkRange tqr curL qmin qmax
 | [],_+ 1,_,_=> true
 | p::rest,rem+ 1,curL,lo_q=>
  if maxD< curL* minTail (p::rest) (rem+ 2) then true
  else
   checkDFS tqr maxD rest rem (curL* p) (p+ 2) &&
   checkDFS tqr maxD rest (rem+ 1) curL lo_q
private def runWindow(mult r maxD:ℕ):Bool:=
 let tqr:=tiledQRRows qrRows30
 checkDFS tqr maxD oddPrimes86 (r - 1) mult 3
private lemma checkRangeSlices_sound(L qmax:ℕ):
  ∀(fuel qmin q:ℕ),
   qmin≤ q → q≤ qmax → q< qmin+ 512* fuel →
   checkRangeSlices (tiledQRRows qrRows30) L qmin qmax fuel= true →
   (∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
    ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ))) →
   False:=by
 intro fuel
 induction fuel with
 | zero=>
  intro qmin q h1 _ h3 _ _
  omega
 | succ fuel ih=>
  intro qmin q h1 h2 h3 hchk hno
  dsimp only[checkRangeSlices]at hchk
  have hnotlt:¬qmax< qmin:=by omega
  rw[if_neg hnotlt,Bool.and_eq_true,beq_iff_eq]at hchk
  obtain⟨hstep,hrest⟩:=hchk
  by_cases hlt:q< qmin+ 512
  ·let k:=q - qmin
   have hqk:qmin+ k= q:=by omega
   have hk_lt:k< min 512 (qmax - qmin+ 1):=by omega
   have hk_bit:(2 ^ min 512 (qmax - qmin+ 1) - 1).testBit k= true:=by simp[hk_lt]
   have hk':=stepQR_keeps L qmin k (by omega) (by rw[hqk];exact hno) qrRows30 qrRow_valid
    (2 ^ min 512 (qmax - qmin+ 1) - 1) hk_bit
   rw[hstep]at hk'
   exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  ·exact ih (qmin+ 512) q (by omega) h2 (by omega) hrest hno
private lemma checkRange_sound{L qmin qmax q:ℕ}
  (hqmin:qmin≤ q) (hqmax:q≤ qmax)
  (hchk:checkRange (tiledQRRows qrRows30) L qmin qmax= true)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((L* q:ℕ):ℤ))):False:=by
 dsimp only[checkRange]at hchk
 have hnotlt:¬qmax< qmin:=by omega
 rw[if_neg hnotlt]at hchk
 have hw:¬16384< qmax - qmin+ 1:=by
  intro hbig
  rw[if_pos hbig]at hchk
  exact Bool.noConfusion hchk
 rw[if_neg hw]at hchk
 exact checkRangeSlices_sound L qmax 32 qmin q hqmin hqmax (by omega) hchk hno
private lemma checkDFS_sound(maxD:ℕ):
  ∀(l:List ℕ),
   l.Pairwise (·< ·) →
   (∀x∈ l,x≤ 449) →
   (∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀a∈ l,a≤ p → p∈ l)) →
   ∀(rem curL lo_q:ℕ),
    0< curL →
    checkDFS (tiledQRRows qrRows30) maxD l rem curL lo_q= true →
    ∀(sub:List ℕ) (p_last q:ℕ),
     sub.Sublist l →
     sub.length= rem →
     (sub++ [p_last]).Pairwise (·< ·) →
     (∀x∈ sub++ [p_last],x.Prime∧x≠ 2) →
     (∀a∈ l.head?,∀x∈ sub++ [p_last],a≤ x) →
     lo_q≤ p_last →
     p_last≤ q →
     86000000000001≤ curL* sub.prod* q →
     curL* sub.prod* q≤ maxD →
     (∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
      ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((curL* sub.prod* q:ℕ):ℤ))) →
     False:=by
 intro l
 induction l with
 | nil=>
  intro _ _ _ rem curL lo_q hcur hchk sub p_last q hsub hlen _ _ _ hlo hpq hDlo hDhi hno
  cases hsub
  simp at hlen
  subst hlen
  simp only[List.prod_nil,mul_one]at hDlo hDhi hno
  dsimp only[checkDFS]at hchk
  have hqmin:max lo_q ((86000000000001+ curL - 1)/ curL)≤ q:=by
   apply max_le (le_trans hlo hpq)
   exact(Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
  have hqmax:q≤ maxD/ curL:=Nat.le_div_iff_mul_le hcur |>.mpr (by rw[mul_comm];exact hDhi)
  exact checkRange_sound hqmin hqmax hchk hno
 | cons a rest ih=>
  intro hpw hle449 hcomp rem curL lo_q hcur hchk sub p_last q hsub hlen hqpw hqpr hge hlo hpq hDlo hDhi hno
  cases rem with
  | zero=>
   have hsub_nil:sub= []:=List.eq_nil_of_length_eq_zero hlen
   subst hsub_nil
   simp only[List.prod_nil,mul_one]at hDlo hDhi hno
   dsimp only[checkDFS]at hchk
   have hqmin:max lo_q ((86000000000001+ curL - 1)/ curL)≤ q:=by
    apply max_le (le_trans hlo hpq)
    exact(Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
   have hqmax:q≤ maxD/ curL:=Nat.le_div_iff_mul_le hcur |>.mpr (by rw[mul_comm];exact hDhi)
   exact checkRange_sound hqmin hqmax hchk hno
  | succ rem'=>
   dsimp only[checkDFS]at hchk
   have hmin_le:minTail (a::rest) (rem'+ 2)≤ (sub++ [p_last]).prod:=by
    have hlen_app:(sub++ [p_last]).length= rem'+ 2:=by simp[hlen]
    rw[← hlen_app]
    exact minTail_le_odd_prod (a::rest) hpw hle449 hcomp (sub++ [p_last]) hqpw hqpr hge
   have hprod_le:(sub++ [p_last]).prod≤ sub.prod* q:=by
    rw[List.prod_append,List.prod_singleton]
    exact Nat.mul_le_mul_left _ hpq
   have hnot_prune:¬maxD< curL* minTail (a::rest) (rem'+ 2):=by
    have:curL* minTail (a::rest) (rem'+ 2)≤ curL* sub.prod* q:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left curL (hmin_le.trans hprod_le)
    omega
   rw[if_neg hnot_prune,Bool.and_eq_true]at hchk
   obtain⟨hchk1,hchk2⟩:=hchk
   have hpw_rest:=(List.pairwise_cons.mp hpw).2
   have hle449_rest:∀x∈ rest,x≤ 449:=fun x hx=> hle449 x (by simp[hx])
   have hcomp_rest:∀p:ℕ,p≤ 449 → p.Prime → p≠ 2 → (∀b∈ rest,b≤ p → p∈ rest):=by
    intro p hp449 hpr ho b hb hbp
    have hab:a< b:=(List.pairwise_cons.mp hpw).1 b hb
    have hmem:p∈ a::rest:=hcomp p hp449 hpr ho a (by simp) (by omega)
    rcases List.mem_cons.mp hmem with rfl | hrest
    ·omega
    ·exact hrest
   cases hsub with
   | cons _ hsub'=>
    have hge_rest:∀b∈ rest.head?,∀x∈ sub++ [p_last],b≤ x:=by
     intro b hb x hx
     cases rest with
     | nil=> simp at hb
     | cons b' rest'=>
      simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
      subst b'
      have hb449:b≤ 449:=hle449_rest b (by simp)
      have hax:a≤ x:=hge a rfl x hx
      have hane:a≠ x:=by
       rcases List.mem_append.mp hx with hxs | hxp
       ·have hx_rest:x∈ b::rest':=hsub'.subset hxs
        have:=(List.pairwise_cons.mp hpw).1 x hx_rest
        omega
       ·simp only[List.mem_singleton]at hxp
        cases sub with
        | nil=> simp at hlen
        | cons y ys=>
         have hy_rest:y∈ b::rest':=hsub'.subset (by simp)
         have hay:a< y:=(List.pairwise_cons.mp hpw).1 y hy_rest
         have hyp:y< p_last:=(List.pairwise_cons.mp hqpw).1 p_last (by simp)
         omega
      by_contra! hlt
      have hxpr:=hqpr x hx
      have hx_mem:x∈ a::b::rest':=hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) hax
      rcases List.mem_cons.mp hx_mem with rfl | hx_rest
      ·exact hane rfl
      ·rcases List.mem_cons.mp hx_rest with rfl | hx'
       ·omega
       ·have:=(List.pairwise_cons.mp hpw_rest).1 x hx'
        omega
    exact ih hpw_rest hle449_rest hcomp_rest (rem'+ 1) curL lo_q hcur hchk2
     sub p_last q hsub' hlen hqpw hqpr hge_rest hlo hpq hDlo hDhi hno
   | cons_cons _ hsub'=>
    rename_i sub'
    have ha_pr:=hqpr a (by simp)
    have ha_pos:0< a:=ha_pr.1.pos
    have hlen':sub'.length= rem':=by simpa using hlen
    have hqpw':(sub'++ [p_last]).Pairwise (·< ·):=(List.pairwise_cons.mp hqpw).2
    have hqpr':∀x∈ sub'++ [p_last],x.Prime∧x≠ 2:=fun x hx=> hqpr x (by simp[hx])
    have ha_lt_p:a< p_last:=(List.pairwise_cons.mp hqpw).1 p_last (by simp)
    have ha_odd:a % 2= 1:=Nat.odd_iff.mp (ha_pr.1.odd_of_ne_two ha_pr.2)
    have hp_pr:=hqpr p_last (by simp)
    have hp_odd:p_last % 2= 1:=Nat.odd_iff.mp (hp_pr.1.odd_of_ne_two hp_pr.2)
    have hlo':a+ 2≤ p_last:=by omega
    have hge_rest:∀b∈ rest.head?,∀x∈ sub'++ [p_last],b≤ x:=by
     intro b hb x hx
     cases rest with
     | nil=> simp at hb
     | cons b' rest'=>
      simp only[List.head?_cons,Option.mem_def,Option.some.injEq]at hb
      subst b'
      have hb449:b≤ 449:=hle449_rest b (by simp)
      have hax:a< x:=(List.pairwise_cons.mp hqpw).1 x hx
      by_contra! hlt
      have hxpr:=hqpr' x hx
      have hx_mem:x∈ a::b::rest':=hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) (by omega)
      rcases List.mem_cons.mp hx_mem with rfl | hx_rest
      ·omega
      ·rcases List.mem_cons.mp hx_rest with rfl | hx'
       ·omega
       ·have:=(List.pairwise_cons.mp hpw_rest).1 x hx'
        omega
    have hmul_eq:curL* (a::sub').prod* q= (curL* a)* sub'.prod* q:=by
     rw[List.prod_cons];ring
    rw[hmul_eq]at hDlo hDhi hno
    exact ih hpw_rest hle449_rest hcomp_rest rem' (curL* a) (a+ 2) (Nat.mul_pos hcur ha_pos) hchk1
     sub' p_last q hsub' hlen' hqpw' hqpr' hge_rest hlo' hpq hDlo hDhi hno
private lemma sublist_of_sorted_subset{l s:List ℕ}(hl:l.Pairwise (·< ·)) (hs:s.Pairwise (·< ·))
  (hsub:∀x∈ s,x∈ l):s.Sublist l:=by
 induction l generalizing s with
 | nil=>
  cases s with
  | nil=> exact List.Sublist.slnil
  | cons x _=> exact absurd (hsub x (by simp)) (by simp)
 | cons a rest ih=>
  have hpw_rest:=(List.pairwise_cons.mp hl).2
  cases s with
  | nil=> exact List.nil_sublist _
  | cons x xs=>
   have hxmem:=hsub x (by simp)
   rcases List.mem_cons.mp hxmem with rfl | hxrest
   ·apply List.Sublist.cons_cons
    apply ih hpw_rest (List.pairwise_cons.mp hs).2
    intro y hy
    have hxy:x< y:=(List.pairwise_cons.mp hs).1 y hy
    rcases List.mem_cons.mp (hsub y (by simp[hy])) with rfl | hyr
    ·omega
    ·exact hyr
   ·apply List.Sublist.cons
    apply ih hpw_rest hs
    intro y hy
    have hax:a< x:=(List.pairwise_cons.mp hl).1 x hxrest
    have hxy:x≤ y:=by
     rcases List.mem_cons.mp hy with rfl | hy'
     ·exact le_refl _
     ·exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy')
    rcases List.mem_cons.mp (hsub y hy) with rfl | hyr
    ·omega
    ·exact hyr
private lemma mult_odd_prod_dvd{mult D:ℕ}(hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult):
  mult* (((Nat.primeFactors D).filter (·≠ 2)).sort (·≤ ·)).prod∣ D:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqmem:∀x,x∈ qs ↔ x∈ S:=fun x=> Finset.mem_sort (·≤ ·)
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2∧x∣ D:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((hqmem x).mp hx)
  have hpf:=Nat.mem_primeFactors.mp hxS.1
  exact⟨hpf.1,hxS.2,hpf.2.1⟩
 have hcop_list:∀(y:ℕ) (l:List ℕ),(∀z∈ l,y.Coprime z) → y.Coprime l.prod:=by
  intro y l
  induction l with
  | nil=> intro _;simp
  | cons z zs ih=>
   intro hz
   rw[List.prod_cons]
   exact(hz z (by simp)).mul_right (ih fun w hw=> hz w (by simp[hw]))
 have hcop_prod:∀l:List ℕ,l.Nodup → (∀x∈ l,x.Prime∧x≠ 2∧x∣ D) → l.prod∣ D:=by
  intro l
  induction l with
  | nil=> intro _ _;exact one_dvd D
  | cons x xs ih=>
   intro hnd hx
   obtain⟨hxnot,hxsnd⟩:=List.nodup_cons.mp hnd
   have hxd:=(hx x (by simp)).2.2
   have hxsd:=ih hxsnd (fun y hy=> hx y (by simp[hy]))
   have hcop:Nat.Coprime x xs.prod:=by
    apply hcop_list
    intro y hy
    have hxpr:=(hx x (by simp)).1
    have hypr:=(hx y (by simp[hy])).1
    exact(Nat.coprime_primes hxpr hypr).mpr (fun heq=> hxnot (heq▸ hy))
   rw[List.prod_cons]
   exact hcop.mul_dvd_of_dvd_of_dvd hxd hxsd
 have hqd:qs.prod∣ D:=hcop_prod qs (S.sort_nodup (·≤ ·)) hqpr
 have hcop_m:Nat.Coprime mult qs.prod:=by
  apply hcop_list
  intro x hx
  have hxpr:=(hqpr x hx).1
  exact((Nat.Prime.coprime_iff_not_dvd hxpr).mpr (hmult_pow2 x hxpr (hqpr x hx).2.1)).symm
 exact hcop_m.mul_dvd_of_dvd_of_dvd hmult_dvd hqd
private lemma pairwise_lt_of_le_nodup:∀{l:List ℕ},l.Pairwise (·≤ ·) → l.Nodup → l.Pairwise (·< ·)
 | [],_,_=> List.Pairwise.nil
 | a::as,hle,hnd=> by
  rw[List.pairwise_cons]at hle ⊢
  rw[List.nodup_cons]at hnd
  exact⟨fun b hb=> lt_of_le_of_ne (hle.1 b hb) (fun h=> hnd.1 (h▸ hb)),
   pairwise_lt_of_le_nodup hle.2 hnd.2⟩
set_option maxRecDepth 100000 in
private abbrev no_prime_450_456:∀k:Fin 7,¬(450+ k.val).Prime:=by decide+kernel
set_option maxRecDepth 16384 in
theorem window_false{mult r maxD D:ℕ}(hmult_pos:0< mult) (hmult_dvd:mult∣ D)
  (hmult_pow2:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ mult)
  (hr:2≤ r)
  (hrcard:((Nat.primeFactors D).filter (·≠ 2)).card= r)
  (hDlo:86000000000001≤ D) (hDhi:D≤ maxD)
  (hp449:mult* minTail oddPrimes86 (r - 2)* (449* 457)> maxD)
  (hchk:runWindow mult r maxD= true)
  (hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (D:ℤ))):False:=by
 let S:=(Nat.primeFactors D).filter (·≠ 2)
 let qs:=S.sort (·≤ ·)
 have hqlen:qs.length= r:=by simpa[qs,S] using hrcard
 have hqpw:qs.Pairwise (·< ·):=
  pairwise_lt_of_le_nodup (Finset.pairwise_sort S (·≤ ·)) (S.sort_nodup (·≤ ·))
 have hqmem:∀x,x∈ qs ↔ x∈ S:=fun x=> Finset.mem_sort (·≤ ·)
 have hqpr:∀x∈ qs,x.Prime∧x≠ 2:=by
  intro x hx
  have hxS:=Finset.mem_filter.mp ((hqmem x).mp hx)
  exact⟨(Nat.mem_primeFactors.mp hxS.1).1,hxS.2⟩
 have hq_nonempty:qs≠ []:=by intro he;rw[he]at hqlen;simp at hqlen;omega
 let sub:=qs.dropLast
 let p_last:=qs.getLast hq_nonempty
 have hqeq:sub++ [p_last]= qs:=List.dropLast_append_getLast hq_nonempty
 have hsub_len:sub.length= r - 1:=by
  have:=congrArg List.length hqeq
  simp[hqlen]at this
  omega
 have hprod_dvd:mult* qs.prod∣ D:=mult_odd_prod_dvd hmult_dvd hmult_pow2
 have hprod_sub_dvd:mult* sub.prod∣ D:=by
  obtain⟨k,hk⟩:=hprod_dvd
  refine⟨p_last* k,?_⟩
  rw[hk,← hqeq,List.prod_append,List.prod_singleton]
  ring
 obtain⟨q,hDq⟩:=hprod_sub_dvd
 have hDpos:0< D:=by omega
 have hp_last_dvd_q:p_last∣ q:=by
  obtain⟨k,hk⟩:=hprod_dvd
  refine⟨k,?_⟩
  have h1:(mult* sub.prod)* (p_last* k)= (mult* sub.prod)* q:=by
   rw[← hDq,hk,← hqeq,List.prod_append,List.prod_singleton];ring
  have hms_pos:0< mult* sub.prod:=by
   apply Nat.mul_pos hmult_pos
   apply List.prod_pos
   intro x hx
   exact(hqpr x (hqeq▸ List.mem_append_left _ hx)).1.pos
  exact(Nat.mul_left_cancel hms_pos h1).symm
 have hq_pos:0< q:=by
  by_contra! hq0
  have:q= 0:=by omega
  rw[this,mul_zero]at hDq
  omega
 have hpq:p_last≤ q:=Nat.le_of_dvd hq_pos hp_last_dvd_q
 have hsub_le449:∀x∈ sub,x≤ 449:=by
  intro x hx
  by_contra! hgt449
  have hsub_ne:sub≠ []:=by intro he;rw[he]at hx;simp at hx
  let pre:=sub.dropLast
  let p_pen:=sub.getLast hsub_ne
  have hsub_eq:pre++ [p_pen]= sub:=List.dropLast_append_getLast hsub_ne
  have hpre_len:pre.length= r - 2:=by
   have:=congrArg List.length hsub_eq
   simp[hsub_len]at this
   omega
  have hsub_pw:sub.Pairwise (·< ·):=(List.pairwise_append.mp (hqeq▸ hqpw)).1
  have hx_le_pen:x≤ p_pen:=by
   rw[← hsub_eq]at hx hsub_pw
   rcases List.mem_append.mp hx with hxp | hxl
   ·exact Nat.le_of_lt ((List.pairwise_append.mp hsub_pw).2.2 x hxp p_pen (by simp))
   ·simp only[List.mem_singleton]at hxl;omega
  have hpen_lt_last:p_pen< p_last:=by
   have hpw':=List.pairwise_append.mp (hqeq▸ hqpw)
   exact hpw'.2.2 p_pen (List.getLast_mem hsub_ne) p_last (by simp)
  have hlast_pr:=hqpr p_last (hqeq▸ List.mem_append_right _ (by simp))
  have hpen_ge:449≤ p_pen:=by omega
  have hlast_ge:457≤ p_last:=by
   by_contra! hlt457
   have h:=no_prime_450_456 ⟨p_last - 450,by omega⟩
   have heq:450+ (p_last - 450)= p_last:=by omega
   rw[heq]at h
   exact h hlast_pr.1
  have hpre_prod:minTail oddPrimes86 (r - 2)≤ pre.prod:=by
   rw[← hpre_len]
   apply minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
    (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
    (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
    pre
   ·exact(List.pairwise_append.mp (hsub_eq▸ hsub_pw)).1
   ·intro y hy
    exact hqpr y (hqeq▸ List.mem_append_left _ (hsub_eq▸ List.mem_append_left _ hy))
   ·intro a ha y hy
    simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
    subst ha
    have hypr:=hqpr y (hqeq▸ List.mem_append_left _ (hsub_eq▸ List.mem_append_left _ hy))
    have:=hypr.1.two_le;omega
  have hprod_ge:mult* minTail oddPrimes86 (r - 2)* (449* 457)≤ mult* qs.prod:=by
   have hq_prod_eq:qs.prod= pre.prod* (p_pen* p_last):=by
    rw[← hqeq,← hsub_eq,List.prod_append,List.prod_append,List.prod_singleton,List.prod_singleton]
    ring
   calc mult* minTail oddPrimes86 (r - 2)* (449* 457)
       ≤ mult* pre.prod* (p_pen* p_last):=
         Nat.mul_le_mul (Nat.mul_le_mul_left mult hpre_prod) (Nat.mul_le_mul hpen_ge hlast_ge)
     _= mult* qs.prod:=by rw[hq_prod_eq];ring
  have hle_D:mult* qs.prod≤ D:=Nat.le_of_dvd hDpos hprod_dvd
  omega
 have hsub_sublist:sub.Sublist oddPrimes86:=by
  apply sublist_of_sorted_subset oddPrimes86_pw (List.pairwise_append.mp (hqeq▸ hqpw)).1
  intro x hx
  have hxpr:=hqpr x (hqeq▸ List.mem_append_left _ hx)
  exact oddPrimes86_complete x (hsub_le449 x hx) hxpr.1 hxpr.2
 have hge_all:∀a∈ oddPrimes86.head?,∀x∈ sub++ [p_last],a≤ x:=by
  intro a ha x hx
  simp only[oddPrimes86,List.head?_cons,Option.mem_def,Option.some.injEq]at ha
  subst ha
  have hxpr:=hqpr x (hqeq▸ hx)
  have:=hxpr.1.two_le;omega
 have hlo3:3≤ p_last:=by
  have hp:=hqpr p_last (hqeq▸ by simp)
  have:=hp.1.two_le;omega
 have hDlo':86000000000001≤ mult* sub.prod* q:=by rw[← hDq];exact hDlo
 have hDhi':mult* sub.prod* q≤ maxD:=by rw[← hDq];exact hDhi
 have hno':∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< 86000000000001 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ ((mult* sub.prod* q:ℕ):ℤ)):=by
  rw[← hDq];exact hno
 exact checkDFS_sound maxD oddPrimes86 oddPrimes86_pw
  (fun y hy=> of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
  (fun p hp hpr ho _ _ _=> oddPrimes86_complete p hp hpr ho)
  (r - 1) mult 3 hmult_pos hchk sub p_last q hsub_sublist hsub_len (hqeq▸ hqpw)
  (hqeq▸ hqpr) hge_all hlo3 hpq hDlo' hDhi' hno'
private def run(i r L v:ℕ):=
 checkDFS (tiledQRRows qrRows30) 305000000000000 (oddPrimes86.drop i) r L v
private theorem join_run{i r L v p:ℕ}
  (eq:oddPrimes86.drop i= p::oddPrimes86.drop (i+1))
  (h1:run (i+1) r (L*p) (p+2)= true)
  (h2:run (i+1) (r+1) L v= true):run i (r+1) L v= true:=by
 unfold run at*
 rw[eq,checkDFS]
 split
 ·rfl
 ·exact Bool.and_eq_true_iff.mpr ⟨h1,h2⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem win11:runWindow 1 11 305000000000000= true:=by
 have w0:run 8 2 111546435 25= true:=by decide+kernel
 have w1:run 9 2 140645505 31= true:=by decide+kernel
 have w2:run 10 2 150345195 33= true:=by decide+kernel
 have w3:run 11 2 179444265 39= true:=by decide+kernel
 have w4:run 12 2 198843645 43= true:=by decide+kernel
 have w5:run 12 3 4849845 21= true:=by decide+kernel
 have w6:run 9 2 170255085 31= true:=by decide+kernel
 have w7:run 10 2 181996815 33= true:=by decide+kernel
 have w8:run 11 2 217222005 39= true:=by decide+kernel
 have w9:run 11 3 5870865 25= true:=by decide+kernel
 have w10:run 10 2 229474245 33= true:=by decide+kernel
 have w11:run 10 3 7402395 31= true:=by decide+kernel
 have w12:run 10 3 7912905 33= true:=by decide+kernel
 have w13:run 10 4 255255 19= true:=by decide+kernel
 have w14:run 9 2 190285095 31= true:=by decide+kernel
 have w15:run 10 2 203408205 33= true:=by decide+kernel
 have w16:run 10 3 6561555 25= true:=by decide+kernel
 have w17:run 9 3 8273265 31= true:=by decide+kernel
 have w18:run 10 3 8843835 33= true:=by decide+kernel
 have w19:run 10 4 285285 21= true:=by decide+kernel
 have w20:run 9 3 10015005 31= true:=by decide+kernel
 have w21:run 9 4 345345 25= true:=by decide+kernel
 have w22:run 8 5 15015 15= true:=by decide+kernel
 have w23:run 9 2 248834355 31= true:=by decide+kernel
 have w24:run 9 3 8580495 25= true:=by decide+kernel
 have w25:run 9 3 10818885 31= true:=by decide+kernel
 have w26:run 9 4 373065 21= true:=by decide+kernel
 have w27:run 9 3 13096545 31= true:=by decide+kernel
 have w28:run 9 4 451605 25= true:=by decide+kernel
 have w29:run 8 5 19635 19= true:=by decide+kernel
 have w30:run 8 4 504735 25= true:=by decide+kernel
 have w31:run 8 5 21945 21= true:=by decide+kernel
 have w32:run 7 6 1155 13= true:=by decide+kernel
 have w33:run 9 2 294076965 31= true:=by decide+kernel
 have w34:run 9 3 10140585 25= true:=by decide+kernel
 have w35:run 9 3 12785955 31= true:=by decide+kernel
 have w36:run 9 4 440895 21= true:=by decide+kernel
 have w37:run 8 4 533715 25= true:=by decide+kernel
 have w38:run 8 5 23205 19= true:=by decide+kernel
 have w39:run 6 6 1365 15= true:=by decide+kernel
 have w40:run 5 7 105 9= true:=by decide+kernel
 have w41:run 8 3 15935205 25= true:=by decide+kernel
 have w42:run 8 4 692835 21= true:=by decide+kernel
 have w43:run 7 5 36465 19= true:=by decide+kernel
 have w44:run 6 6 2145 15= true:=by decide+kernel
 have w45:run 5 7 165 13= true:=by decide+kernel
 have w46:run 4 8 15 7= true:=by decide+kernel
 have w47:run 5 6 3003 15= true:=by decide+kernel
 have w48:run 5 7 231 13= true:=by decide+kernel
 have w49:run 4 8 21 9= true:=by decide+kernel
 have w50:run 3 9 3 5= true:=by decide+kernel
 have w51:run 1 10 1 3= true:=by decide+kernel
 exact(join_run (i:=0) (r:=9) (L:=1) (v:=3) (p:=3) rfl (join_run (i:=1) (r:=8) (L:=3) (v:=5) (p:=5) rfl (join_run (i:=2) (r:=7) (L:=15) (v:=7) (p:=7) rfl (join_run (i:=3) (r:=6) (L:=105) (v:=9) (p:=11) rfl (join_run (i:=4) (r:=5) (L:=1155) (v:=13) (p:=13) rfl (join_run (i:=5) (r:=4) (L:=15015) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=3) (L:=255255) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=2) (L:=4849845) (v:=21) (p:=23) rfl w0 (join_run (i:=8) (r:=2) (L:=4849845) (v:=21) (p:=29) rfl w1 (join_run (i:=9) (r:=2) (L:=4849845) (v:=21) (p:=31) rfl w2 (join_run (i:=10) (r:=2) (L:=4849845) (v:=21) (p:=37) rfl w3 (join_run (i:=11) (r:=2) (L:=4849845) (v:=21) (p:=41) rfl w4 w5))))) (join_run (i:=7) (r:=3) (L:=255255) (v:=19) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=5870865) (v:=25) (p:=29) rfl w6 (join_run (i:=9) (r:=2) (L:=5870865) (v:=25) (p:=31) rfl w7 (join_run (i:=10) (r:=2) (L:=5870865) (v:=25) (p:=37) rfl w8 w9))) (join_run (i:=8) (r:=3) (L:=255255) (v:=19) (p:=29) rfl (join_run (i:=9) (r:=2) (L:=7402395) (v:=31) (p:=31) rfl w10 w11) (join_run (i:=9) (r:=3) (L:=255255) (v:=19) (p:=31) rfl w12 w13)))) (join_run (i:=6) (r:=4) (L:=15015) (v:=15) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=285285) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=6561555) (v:=25) (p:=29) rfl w14 (join_run (i:=9) (r:=2) (L:=6561555) (v:=25) (p:=31) rfl w15 w16)) (join_run (i:=8) (r:=3) (L:=285285) (v:=21) (p:=29) rfl w17 (join_run (i:=9) (r:=3) (L:=285285) (v:=21) (p:=31) rfl w18 w19))) (join_run (i:=7) (r:=4) (L:=15015) (v:=15) (p:=23) rfl (join_run (i:=8) (r:=3) (L:=345345) (v:=25) (p:=29) rfl w20 w21) w22))) (join_run (i:=5) (r:=5) (L:=1155) (v:=13) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=19635) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=373065) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=8580495) (v:=25) (p:=29) rfl w23 w24) (join_run (i:=8) (r:=3) (L:=373065) (v:=21) (p:=29) rfl w25 w26)) (join_run (i:=7) (r:=4) (L:=19635) (v:=19) (p:=23) rfl (join_run (i:=8) (r:=3) (L:=451605) (v:=25) (p:=29) rfl w27 w28) w29)) (join_run (i:=6) (r:=5) (L:=1155) (v:=13) (p:=19) rfl (join_run (i:=7) (r:=4) (L:=21945) (v:=21) (p:=23) rfl w30 w31) w32))) (join_run (i:=4) (r:=6) (L:=105) (v:=9) (p:=13) rfl (join_run (i:=5) (r:=5) (L:=1365) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=23205) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=440895) (v:=21) (p:=23) rfl (join_run (i:=8) (r:=2) (L:=10140585) (v:=25) (p:=29) rfl w33 w34) (join_run (i:=8) (r:=3) (L:=440895) (v:=21) (p:=29) rfl w35 w36)) (join_run (i:=7) (r:=4) (L:=23205) (v:=19) (p:=23) rfl w37 w38)) w39) w40)) (join_run (i:=3) (r:=7) (L:=15) (v:=7) (p:=11) rfl (join_run (i:=4) (r:=6) (L:=165) (v:=13) (p:=13) rfl (join_run (i:=5) (r:=5) (L:=2145) (v:=15) (p:=17) rfl (join_run (i:=6) (r:=4) (L:=36465) (v:=19) (p:=19) rfl (join_run (i:=7) (r:=3) (L:=692835) (v:=21) (p:=23) rfl w41 w42) w43) w44) w45) w46)) (join_run (i:=2) (r:=8) (L:=3) (v:=5) (p:=7) rfl (join_run (i:=3) (r:=7) (L:=21) (v:=9) (p:=11) rfl (join_run (i:=4) (r:=6) (L:=231) (v:=13) (p:=13) rfl w47 w48) w49) w50)) w51)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem win12:runWindow 1 12 1580000000000000= true:=by decide+kernel
set_option maxRecDepth 100000 in
theorem high_r11_r12_false{m:ℕ}
  (hlo:86000000000000< m) (hodd:m % 2= 1) (_hsq:Squarefree m)
  (ht:OMA.S_oeis_a309129.IsTerm m)
  (hcase:(m.primeFactors.card= 11∧m≤ 305000000000000)∨
       (m.primeFactors.card= 12∧m≤ 1580000000000000)):False:=by
 have he:m.primeFactors.filter (·≠ 2)= m.primeFactors:=by
  refine Finset.filter_true_of_mem (fun p hp=> ?_)
  have hd:=(Nat.mem_primeFactors.mp hp).2.1
  rintro rfl
  omega
 have hno:∀p:ℕ,p.Prime → p≠ 2 → 4*p^2< 86000000000001 →
   ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t^2+(m:ℤ)):=by
  rintro p hp hp2 hsize ⟨t,ht',he⟩
  have hh:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  push_cast at hh
  let:Fact p.Prime:=⟨hp⟩
  apply ht.2 p hp hp2 (by nlinarith)
  ·intro hd
   rw[(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero]at hh
   exact ht' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hh))
  ·exact⟨t,by push_cast;linear_combination-hh⟩
 have hnd1:∀p:ℕ,p.Prime → p≠ 2 →¬p∣ 1:=fun _ h _=> h.not_dvd_one
 rcases hcase with⟨hr,hhi⟩|⟨hr,hhi⟩
 ·exact window_false (by decide) (one_dvd m) hnd1 (by decide) (by rw[he];exact hr)
   hlo hhi (by decide) win11 hno
 ·exact window_false (by decide) (one_dvd m) hnd1 (by decide) (by rw[he];exact hr)
   hlo hhi (by decide) win12 hno
end A309129HighR
namespace A309129Mod7Sieve
open OMA.S_oeis_a309129
private def survTbl33:List (ℕ×ℕ):=
[
 (3,3),
 (5,13),
 (7,23),
 (11,571),
 (13,2533),
 (17,23785),
 (19,199411),
 (23,340831),
 (29,204397837),
 (31,303908791),
 (37,41370444133),
 (41,328519579849),
 (43,3678700564051),
 (47,4626135339999),
 (53,3697175711994157),
 (59,156326468341437115),
 (61,642916798280633797),
 (67,61808106872519771731),
 (71,20052041432995567487),
 (73,384875580742593342625),
 (79,89932533647391829339959),
 (83,2911111237809585785085595),
 (89,92163013807473543562719433),
 (97,6380052750319376475725948065),
 (101,984868415575749434490170416525),
 (103,1760368345969468176824550810519),
 (107,50079290986288516948354744811035),
 (109,176014145500707040523653282164037),
 (113,1797644397492755318821822240789609),
 (127,30790515292689894969866990722818747159),
 (131,736595995152387833549853625256200223419),
 (137,30179077125861480759279369339831925617769),
 (139,264983527547230301571683161851591864167155)
]
private def hasRootMod(p r:ℕ):ℕ → Bool
 | 0=> false
 | x+ 1=> if (x* x+ r) % p== 0 then true else hasRootMod p r x
private def checkSurvMask(p mask:ℕ):ℕ → Bool
 | 0=> true
 | r+ 1=>
  let ok:=if !(mask.testBit r) then r != 0 && hasRootMod p r p else true
  if ok then checkSurvMask p mask r else false
private def checkSurvTbl33:Bool:=
 survTbl33.all fun pm=> pm.1 != 2 && pm.1≤ 139 && checkSurvMask pm.1 pm.2 pm.1
private theorem survTbl33_primes:∀pm∈ survTbl33,pm.1.Prime:=by decide+kernel
private theorem survTbl33_ok:checkSurvTbl33= true:=by decide+kernel
private theorem hasRootMod_sound(p r:ℕ):
  ∀n,hasRootMod p r n= true →∃x:ℕ,x< n∧(x* x+ r) % p= 0:=by
 intro n
 induction n with
 | zero=> intro h;simp[hasRootMod]at h
 | succ x ih=>
  intro h
  simp only[hasRootMod]at h
  split_ifs at h with heq
  ·exact⟨x,by omega,beq_iff_eq.mp heq⟩
  ·obtain⟨y,hy,hyr⟩:=ih h
   exact⟨y,by omega,hyr⟩
private theorem checkSurvMask_sound(p mask:ℕ):
  ∀n,checkSurvMask p mask n= true →
   ∀r< n,mask.testBit r= false → r≠ 0∧∃x:ℕ,(x* x+ r) % p= 0:=by
 intro n
 induction n with
 | zero=> intro _ r hr;omega
 | succ k ih=>
  intro h r hr hbit
  simp only[checkSurvMask]at h
  set ok:=if !(mask.testBit k) then k != 0 && hasRootMod p k p else true
  have ⟨hok,hnext⟩:ok= true∧checkSurvMask p mask k= true:=by
   cases ho:ok<;> simp[ho]at h
   exact⟨rfl,h⟩
  by_cases heq:r= k
  ·subst heq
   dsimp only[ok]at hok
   rw[hbit]at hok
   simp only[Bool.not_false,↓reduceIte,Bool.and_eq_true,bne_iff_ne]at hok
   obtain⟨x,_,hx⟩:=hasRootMod_sound p r p hok.2
   exact⟨hok.1,x,hx⟩
  ·exact ih hnext r (by omega) hbit
private theorem survTbl33_valid:
  ∀pm∈ survTbl33,pm.1.Prime∧pm.1≠ 2∧pm.1≤ 139∧
   ∀r< pm.1,pm.2.testBit r= false → r≠ 0∧∃x:ℕ,(x* x+ r) % pm.1= 0:=by
 intro pm hpm
 have hpr:=survTbl33_primes pm hpm
 have hall:=List.all_eq_true.mp survTbl33_ok pm hpm
 simp only[Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]at hall
 exact⟨hpr,hall.1.1,hall.1.2,checkSurvMask_sound pm.1 pm.2 pm.1 hall.2⟩
private def remTbl17:List (ℕ×ℕ):=survTbl33.drop 16
private theorem isTerm_mul_sq_surv{m p survM r:ℕ}
  (hmem:(p,survM)∈ survTbl33) (hsq:p* p≤ m) (ht:IsTerm m)
  (c:ZMod p) (hc:c≠ 0) (hr_lt:r< p) (hr_eq:(r:ZMod p)= c ^ 2* (m:ZMod p)):
  survM.testBit r= true:=by
 by_contra hne
 have hfalse:survM.testBit r= false:=Bool.eq_false_iff.mpr hne
 obtain⟨hp,hne2,-,hval⟩:=survTbl33_valid (p,survM) hmem
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨hr0,x,hx⟩:=hval r hr_lt hfalse
 have hr_nz:(r:ZMod p)≠ 0:=by
  intro hz
  have hd:=(ZMod.natCast_eq_zero_iff r p).mp hz
  exact absurd (Nat.le_of_dvd (by omega) hd) (not_le_of_gt hr_lt)
 have hm_nz:(m:ZMod p)≠ 0:=by
  intro hm0
  rw[hm0,mul_zero]at hr_eq
  exact hr_nz hr_eq
 have hnd:¬p∣ m:=fun hd=> hm_nz ((ZMod.natCast_eq_zero_iff m p).mpr hd)
 have hxz:((x:ZMod p)) ^ 2= -(r:ZMod p):=by
  have hd:p∣ x* x+ r:=Nat.dvd_of_mod_eq_zero hx
  have hz:=(ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  linear_combination hz
 apply ht.2 p hp hne2 hsq hnd
 refine⟨c⁻¹* (x:ZMod p),?_⟩
 rw[Int.cast_natCast]
 have hcc:c⁻¹* c= 1:=inv_mul_cancel₀ hc
 have h1:(c⁻¹* (x:ZMod p))* (c⁻¹* (x:ZMod p))= (c⁻¹) ^ 2* ((x:ZMod p)) ^ 2:=by ring
 rw[h1,hxz,hr_eq]
 calc(-(m:ZMod p))= -((c⁻¹* c) ^ 2* (m:ZMod p)):=by rw[hcc,one_pow,one_mul]
   _= (c⁻¹) ^ 2* -(c ^ 2* (m:ZMod p)):=by ring
private def inv2Pow(p:ℕ):ℕ → ℕ
 | 0=> 1 % p
 | q+ 1=> (((p+ 1)/ 2)* inv2Pow p q) % p
private theorem inv2Pow_mul{p:ℕ}(hp:p.Prime) (hne2:p≠ 2):
  ∀q:ℕ,(2:ZMod p) ^ q* (inv2Pow p q:ZMod p)= 1:=by
 have hodd:p % 2= 1:=Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
 have hhalf:(2:ZMod p)* (((p+ 1)/ 2:ℕ):ZMod p)= 1:=by
  have hnat:2* ((p+ 1)/ 2)= p+ 1:=by omega
  have hz:((2* ((p+ 1)/ 2):ℕ):ZMod p)= ((p+ 1:ℕ):ZMod p):=by rw[hnat]
  push_cast at hz
  simpa[ZMod.natCast_self] using hz
 intro q
 induction q with
 | zero=> simp[inv2Pow]
 | succ k ih=>
  simp only[inv2Pow,ZMod.natCast_mod,Nat.cast_mul,pow_succ]
  calc(2:ZMod p) ^ k* 2* ((((p+ 1)/ 2:ℕ):ZMod p)* (inv2Pow p k:ZMod p))
      = (2* (((p+ 1)/ 2:ℕ):ZMod p))* ((2:ZMod p) ^ k* (inv2Pow p k:ZMod p)):=by ring
    _= 1:=by rw[hhalf,ih,one_mul]
private theorem inv2Pow_ne_zero{p:ℕ}(hp:p.Prime) (hne2:p≠ 2) (q:ℕ):
  (inv2Pow p q:ZMod p)≠ 0:=by
 have:Fact p.Prime:=⟨hp⟩
 intro hz
 have h:=inv2Pow_mul hp hne2 q
 rw[hz,mul_zero]at h
 exact zero_ne_one h
private theorem lt_two_pow_of_testBit_false:
  ∀k n:ℕ,(∀j≥ k,n.testBit j= false) → n< 2 ^ k:=by
 intro k
 induction k with
 | zero=>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
   intro h
   by_cases hn:n= 0
   ·omega
   ·have h0:n.testBit 0= false:=h 0 (Nat.zero_le 0)
    rw[Nat.testBit_zero]at h0
    have heven:n % 2= 0:=by
     have:decide (n % 2= 1)= false:=by simpa using h0
     have:¬n % 2= 1:=of_decide_eq_false this
     omega
    have hdiv:n/ 2< 2 ^ 0:=by
     apply ih (n/ 2) (by omega)
     intro j _
     rw[← Nat.testBit_succ]
     exact h (j+ 1) (Nat.zero_le _)
    omega
 | succ k ih=>
  intro n h
  have hdiv:n/ 2< 2 ^ k:=by
   apply ih (n/ 2)
   intro j hj
   rw[← Nat.testBit_succ]
   exact h (j+ 1) (by omega)
  rw[pow_succ']
  omega
private def tileMaskGo(width:ℕ):ℕ → ℕ → ℕ → ℕ
 | 0,_,acc=> acc
 | fuel+ 1,cur,acc=>
  if cur≥ width then acc
  else tileMaskGo width fuel (cur* 2) (acc ||| (acc<<< cur))
private def tileMask(p pat width:ℕ):ℕ:=
 if pat== 0 then 0
 else (tileMaskGo width 13 p pat) &&& ((1<<< width) - 1)
private theorem tileMask_testBit(p pat width:ℕ) (hp:0< p) (hpat:pat< 2 ^ p)
  (hw:width≤ p* 2 ^ 13):
  ∀i< width,(tileMask p pat width).testBit i= pat.testBit (i % p):=by
 intro i hi
 dsimp[tileMask]
 split_ifs with hp0
 ·have h0:pat= 0:=beq_iff_eq.mp hp0
  subst h0;simp
 ·rw[Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.and_true]
  have hgo:∀fuel cur acc:ℕ,0< cur → p∣ cur →
    (∀k< cur,acc.testBit k= pat.testBit (k % p)) →
    (∀k≥ cur,acc.testBit k= false) →
    width≤ cur* 2 ^ fuel →
    ∀k< width,(tileMaskGo width fuel cur acc).testBit k= pat.testBit (k % p):=by
   intro fuel
   induction fuel with
   | zero=>
    intro cur acc _ _ hlt _ hw' k hk
    simp only[tileMaskGo];exact hlt k (by omega)
   | succ f ih=>
    intro cur acc hcur hpd hlt hge hw' k hk
    simp only[tileMaskGo]
    split_ifs with hcw
    ·exact hlt k (by omega)
    ·apply ih (cur* 2) (acc ||| (acc<<< cur)) (by omega) (dvd_mul_of_dvd_left hpd 2)
     ·intro r hr
      rw[Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hrc:r< cur
      ·have hnot:¬(cur≤ r):=by omega
       simp[hnot,hlt r hrc]
      ·have hge':cur≤ r:=by omega
       have hsub:r - cur< cur:=by omega
       have hmod:(r - cur) % p= r % p:=by
        obtain⟨q,hq⟩:=hpd
        have hr_eq:r= (r - cur)+ p* q:=by omega
        conv_rhs=> rw[hr_eq,Nat.add_mul_mod_self_left]
       simp[hge',hge r hge',hlt (r - cur) hsub,hmod]
     ·intro r hr
      rw[Nat.testBit_or,Nat.testBit_shiftLeft]
      have h1:r≥ cur:=by omega
      have h2:r - cur≥ cur:=by omega
      simp[h1,hge r h1,hge (r - cur) h2]
     ·have:cur* 2 ^ (f+ 1)= (cur* 2)* 2 ^ f:=by ring
      omega
     ·exact hk
  have hlt0:∀k< p,pat.testBit k= pat.testBit (k % p):=fun k hk=> by rw[Nat.mod_eq_of_lt hk]
  have hge0:∀k≥ p,pat.testBit k= false:=fun k hk=>
   Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) hk))
  exact hgo 13 p pat hp (dvd_refl p) hlt0 hge0 hw i hi
private inductive BTree
 | leaf (val:ℕ)
 | node (l r:BTree)
private def btreeGet:ℕ → ℕ → BTree → ℕ
 | _,_,.leaf v=> v
 | 0,_,_=> 0
 | d+ 1,idx,.node l r=>
  if idx &&& 1== 0 then btreeGet d (idx>>> 1) l
  else btreeGet d (idx>>> 1) r
private def btreeBuild(f:ℕ → ℕ):ℕ → ℕ → ℕ → BTree
 | 0,base,_=> .leaf (f base)
 | d+ 1,base,stride=>
  .node (btreeBuild f d base (stride* 2)) (btreeBuild f d (base+ stride) (stride* 2))
private theorem btreeGet_btreeBuild(f:ℕ → ℕ):
  ∀d base stride idx,idx< 2 ^ d →
   btreeGet d idx (btreeBuild f d base stride)= f (base+ stride* idx):=by
 intro d
 induction d with
 | zero=>
  intro base stride idx hidx
  have h0:idx= 0:=by omega
  subst h0;simp[btreeBuild,btreeGet]
 | succ d ih=>
  intro base stride idx hidx
  simp only[btreeBuild,btreeGet]
  have hbit:(idx &&& 1== 0)= (idx % 2== 0):=by rw[Nat.and_one_is_mod]
  rw[hbit]
  have hdiv:idx/ 2< 2 ^ d:=by rw[pow_succ']at hidx;omega
  split_ifs with h
  ·have hm:idx % 2= 0:=beq_iff_eq.mp h
   rw[Nat.shiftRight_eq_div_pow,pow_one,ih base (stride* 2) (idx/ 2) hdiv]
   congr 1
   have hidx_eq:idx= 2* (idx/ 2):=by omega
   conv_rhs=> rw[hidx_eq]
   ring
  ·have hm:idx % 2= 1:=by
    have:=beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h);omega
   rw[Nat.shiftRight_eq_div_pow,pow_one,ih (base+ stride) (stride* 2) (idx/ 2) hdiv]
   congr 1
   have hidx_eq:idx= 2* (idx/ 2)+ 1:=by omega
   conv_rhs=> rw[hidx_eq]
   ring
private def buildPatUGo(p survM s2 vp:ℕ):ℕ → ℕ → ℕ
 | 0,acc=> acc
 | k+ 1,acc=>
  let uv:=(1+ 2* k) % p
  let mv:=(uv* (s2+ p - (vp* uv) % p)) % p
  let acc':=if survM.testBit mv then acc ||| (1<<< k) else acc
  buildPatUGo p survM s2 vp k acc'
private def buildPatUNorm(p survM s2 r:ℕ):ℕ:=
 buildPatUGo p survM s2 ((r* r) % p) p 0
private def buildPatVGo(p survM s2 r:ℕ):ℕ → ℕ → ℕ
 | 0,acc=> acc
 | k+ 1,acc=>
  let vv:=(1+ 2* k) % p
  let mv:=(r* (s2+ p - (r* ((vv* vv) % p)) % p)) % p
  let acc':=if survM.testBit mv then acc ||| (1<<< k) else acc
  buildPatVGo p survM s2 r k acc'
private def buildPatVNorm(p survM s2 r:ℕ):ℕ:=
 buildPatVGo p survM s2 r p 0
private theorem buildPatUGo_spec(p survM s2 vp:ℕ):
  ∀n acc,
   (∀k< n,acc.testBit k= false) →
   (∀k≥ n,(buildPatUGo p survM s2 vp n acc).testBit k= acc.testBit k)∧
   (∀k< n,(buildPatUGo p survM s2 vp n acc).testBit k=
    survM.testBit (((1+ 2* k) % p* (s2+ p - (vp* ((1+ 2* k) % p)) % p)) % p)):=by
 intro n
 induction n with
 | zero=>
  intro acc _
  exact⟨fun k _=> rfl,fun k hk=> (Nat.not_lt_zero k hk).elim⟩
 | succ r ih=>
  intro acc hacc
  simp only[buildPatUGo]
  set uv:=(1+ 2* r) % p
  set mv:=(uv* (s2+ p - (vp* uv) % p)) % p
  set acc':=if survM.testBit mv then acc ||| (1<<< r) else acc
  have hacc'_lt:∀k< r,acc'.testBit k= false:=by
   intro k hk;dsimp[acc'];split_ifs
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft,hacc k (by omega)]
    have:¬r≤ k:=by omega
    simp[this]
   ·exact hacc k (by omega)
  have hacc'_r:acc'.testBit r= survM.testBit mv:=by
   dsimp[acc'];split_ifs with hb
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft,hb];simp
   ·rw[Bool.eq_false_iff.mpr hb,hacc r (by omega)]
  have hacc'_gt:∀k> r,acc'.testBit k= acc.testBit k:=by
   intro k hk;dsimp[acc'];split_ifs
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft]
    have h1:r≤ k:=by omega
    obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (show k - r≠ 0 by omega)
    simp[h1,hm,Nat.testBit_succ]
   ·rfl
  obtain⟨hih_ge,hih_lt⟩:=ih acc' hacc'_lt
  constructor
  ·intro k hk;rw[hih_ge k (by omega),hacc'_gt k (by omega)]
  ·intro k hk
   by_cases hkr:k< r
   ·exact hih_lt k hkr
   ·have heq:k= r:=by omega
    subst heq;rw[hih_ge k (le_refl k),hacc'_r]
private theorem buildPatUNorm_spec(p survM s2 r:ℕ):
  buildPatUNorm p survM s2 r< 2 ^ p∧
  ∀k< p,(buildPatUNorm p survM s2 r).testBit k=
   survM.testBit (((1+ 2* k) % p* (s2+ p - (((r* r) % p)* ((1+ 2* k) % p)) % p)) % p):=by
 obtain⟨hge,hlt⟩:=buildPatUGo_spec p survM s2 ((r* r) % p) p 0 (fun _ _=> by simp)
 refine⟨?_,hlt⟩
 apply lt_two_pow_of_testBit_false p
 intro k hk;dsimp only[buildPatUNorm];rw[hge k hk];simp
private theorem buildPatVGo_spec(p survM s2 r:ℕ):
  ∀n acc,
   (∀k< n,acc.testBit k= false) →
   (∀k≥ n,(buildPatVGo p survM s2 r n acc).testBit k= acc.testBit k)∧
   (∀k< n,(buildPatVGo p survM s2 r n acc).testBit k=
    survM.testBit ((r* (s2+ p - (r* (((1+ 2* k) % p* ((1+ 2* k) % p)) % p)) % p)) % p)):=by
 intro n
 induction n with
 | zero=>
  intro acc _
  exact⟨fun k _=> rfl,fun k hk=> (Nat.not_lt_zero k hk).elim⟩
 | succ r0 ih=>
  intro acc hacc
  simp only[buildPatVGo]
  set vv:=(1+ 2* r0) % p
  set mv:=(r* (s2+ p - (r* ((vv* vv) % p)) % p)) % p
  set acc':=if survM.testBit mv then acc ||| (1<<< r0) else acc
  have hacc'_lt:∀k< r0,acc'.testBit k= false:=by
   intro k hk;dsimp[acc'];split_ifs
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft,hacc k (by omega)]
    have:¬r0≤ k:=by omega
    simp[this]
   ·exact hacc k (by omega)
  have hacc'_r:acc'.testBit r0= survM.testBit mv:=by
   dsimp[acc'];split_ifs with hb
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft,hb];simp
   ·rw[Bool.eq_false_iff.mpr hb,hacc r0 (by omega)]
  have hacc'_gt:∀k> r0,acc'.testBit k= acc.testBit k:=by
   intro k hk;dsimp[acc'];split_ifs
   ·rw[Nat.testBit_or,Nat.testBit_shiftLeft]
    have h1:r0≤ k:=by omega
    obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (show k - r0≠ 0 by omega)
    simp[h1,hm,Nat.testBit_succ]
   ·rfl
  obtain⟨hih_ge,hih_lt⟩:=ih acc' hacc'_lt
  constructor
  ·intro k hk;rw[hih_ge k (by omega),hacc'_gt k (by omega)]
  ·intro k hk
   by_cases hkr:k< r0
   ·exact hih_lt k hkr
   ·have heq:k= r0:=by omega
    subst heq;rw[hih_ge k (le_refl k),hacc'_r]
private theorem buildPatVNorm_spec(p survM s2 r:ℕ):
  buildPatVNorm p survM s2 r< 2 ^ p∧
  ∀k< p,(buildPatVNorm p survM s2 r).testBit k=
   survM.testBit ((r* (s2+ p - (r* (((1+ 2* k) % p* ((1+ 2* k) % p)) % p)) % p)) % p):=by
 obtain⟨hge,hlt⟩:=buildPatVGo_spec p survM s2 r p 0 (fun _ _=> by simp)
 refine⟨?_,hlt⟩
 apply lt_two_pow_of_testBit_false p
 intro k hk;dsimp only[buildPatVNorm];rw[hge k hk];simp
private def patRowsU0:List (ℕ×ℕ×ℕ×List ℕ):=
[
 (3,3,1,[3,7]),
 (5,13,2,[14,29,23]),
 (7,23,2,[57,47,91,124]),
 (11,571,3,[183,1395,830,1957,1276,747]),
 (13,2533,3,[1772,4343,7018,2779,1879,7649,7516]),
 (17,23785,4,[59694,46535,119653,80754,116570,40377,75708,31689,85399]),
 (19,199411,4,[138045,454193,118543,464803,185047,206462,347124,373593,309934,163784]),
 (23,340831,4,[1767507,2083597,5077706,8019512,5648337,2550942,6990694,3538272,4836787,3086581,1089263,7420191]),
 (29,204397837,4,[146597794,460178769,260175245,485776197,455241397,372633662,445898314,341525991,133721196,113689596,363776155,224123568,290748123,28015446,172980523]),
 (31,303908791,4,[601592349,835114411,510309321,858894252,1684911655,1806601413,2007035998,425000533,2026475354,369076370,34597247,1488572853,1314036926,1335092995,1734132720,750246504]),
 (37,41370444133,5,[19233950660,77918623071,136509899568,23168645429,96828014361,37684573939,134578324617,111365491810,67617233074,129195380711,48179426112,41390854078,6853436031,82133703213,1505607066,27573842155,115458456268,124521850127,92674581716]),
 (41,328519579849,5,[753977680874,979015080739,46992388341,266010637356,1884019865413,1399544097499,374831603023,987896691955,1628381835657,1690912104334,1250354629053,677616929461,2132815553598,2085011277268,448157052792,1066407776799,1668321573648,1488867903346,1503756426912,1780158660814,76216527939]),
 (43,3678700564051,5,[3857781530097,7856735554653,8167923689571,941074778869,3548027532334,6237322532742,8330511020666,6357666716907,6885629219593,5490740506981,2937399384474,1888295545985,415894600022,2856102683977,2155812718392,2599037630164,7092164636578,4707093861567,258163231675,7794731851716,4142628152287,6094088366644]),
 (47,4626135339999,5,[21620588819739,25962886686405,133943630853074,78913360055610,30527986504359,137086139044424,42549315627795,14678802925422,52472620558420,70883736421205,45316733101225,54980794821611,64076276379196,126646990462816,16383549480386,78470891616392,89027658189051,53657127089174,114799690317007,72686327420317,58249177751341,85356128140220,139864015901875,102316113191287]),
 (53,3697175711994157,5,[3393897356832262,8677120236060885,7013791891827035,3513357278043701,3898672898010826,4924198492667280,806138079229467,7690772697586403,4506329715526588,342867075805137,8893197128545136,3135172806153451,7570390260308122,763014193457254,2936583295169398,8740110770980231,6068669193968582,1624865829789885,520861394223935,3591786477254056,6650658848404596,7614716980926312,6329228063190440,6016541986027887,763760336488397,2175241832613889,7938845319697951]),
 (59,156326468341437115,5,[13666554651768735,424482198361873115,179719884813686210,322892014092910405,47252470658000426,109668875945219933,453902513554972324,519774458156169580,293832995160166494,554933904812232934,473670577378193369,145856771520203655,139314380763708470,314628628752011183,241690781263705627,53239726955948185,259439007926758678,572249373458097187,299713112900848720,337042547186545445,394438615307166676,75226574446198506,532262823087293069,525089136693172539,164120452756104565,255708575538274509,287964983375626936,126361046976615280,474112260310113722,68322599915727331])
]
private def patRowsU1:List (ℕ×ℕ×ℕ×List ℕ):=
[
 (3,3,1,[6,7]),
 (5,13,2,[21,30,15]),
 (7,23,2,[57,91,124,47]),
 (11,571,3,[1896,505,1327,1653,1722,998]),
 (13,2533,3,[6483,3060,5753,5069,7878,1530,3183]),
 (17,23785,4,[59694,80754,75708,85399,40377,119653,46535,116570,31689]),
 (19,199411,4,[386754,405319,97941,40946,317037,481882,287675,493468,258854,240361]),
 (23,340831,4,[1767507,3086581,2550942,5648337,1089263,2083597,4836787,6990694,8019512,7420191,5077706,3538272]),
 (29,204397837,4,[390289501,432400614,3006189,474541854,312015345,384792192,204959192,253682247,522736618,184107679,301196073,127225651,216200307,429806908,58121606]),
 (31,303908791,4,[601592349,1684911655,2026475354,1314036926,750246504,1488572853,425000533,858894252,835114411,1806601413,369076370,1335092995,1734132720,34597247,2007035998,510309321]),
 (37,41370444133,5,[118205264955,53934513228,104024506017,52576413560,108700576213,32904091109,26967256614,90012357308,99525913306,63110572055,59345591115,49038067357,71672087427,92117278291,113203499382,85667442024,12194318841,124603249070,16588896134]),
 (41,328519579849,5,[753977680874,2132815553598,1488867903346,1399544097499,987896691955,1780158660814,1250354629053,46992388341,448157052792,1066407776799,266010637356,1690912104334,76216527939,1628381835657,1884019865413,1668321573648,2085011277268,979015080739,677616929461,1503756426912,374831603023]),
 (43,3678700564051,5,[4938313589262,4975165416979,2403596047987,1235958815559,4439782403948,6023921387224,3364456096173,5038835103946,1523522091661,992379698556,3240337133135,6806053318071,3078638714538,7621737103840,8698662059793,5722610643961,6397550695719,7395253293213,1492424205778,8650672245022,3663605356592,3991882384102]),
 (47,4626135339999,5,[21620588819739,58249177751341,14678802925422,126646990462816,16383549480386,42549315627795,85356128140220,25962886686405,72686327420317,52472620558420,64076276379196,78470891616392,137086139044424,139864015901875,133943630853074,114799690317007,70883736421205,54980794821611,89027658189051,30527986504359,102316113191287,78913360055610,53657127089174,45316733101225]),
 (53,3697175711994157,5,[5613301965017593,5651274463506954,572687709764827,4398501185204126,6442666311268231,7487726099590893,2731578469708707,7714105928147464,2106095301891404,6455083735059243,3492856786224081,3824815426181466,3187614795214134,6549657159061107,7949163665373421,226847270769894,4290851231678654,5655040047113587,4917222108013254,7263886069785693,7270974146452741,6959802414220722,2127706786183857,2825637231753477,4973737977355836,1782399821929436,3629556332318304]),
 (59,156326468341437115,5,[562794198188525664,22965473498273953,496757161596941463,420888846240566540,553814906449993169,211040772588974411,351196815937788491,274807118191607361,65872693763475454,344733339177264616,367030557580273393,197024305788360324,98561629609678069,152376048457348082,235782371863129294,403137015837454734,122970399125392231,508486246192882434,449426214206499448,243725497554205628,84403761866164627,393281269739964178,441696629252981887,493921906765873469,371098258534217129,399164590092646967,190049831763304232,487353489437010646,33312948510898204,232031192444374639])
]
private def patRowsV0:List (ℕ×ℕ×ℕ×List ℕ):=
[
 (3,3,2,[7,7,5]),
 (5,13,3,[31,27,21,14,27]),
 (7,23,3,[127,93,62,85,107,99,54]),
 (11,571,4,[2047,1831,1421,1397,942,762,1619,476,854,1273,1675]),
 (13,2533,4,[8191,7447,7239,6579,1980,4953,2546,2794,1884,6939,3758,5349,5805]),
 (17,23785,5,[131071,94877,44778,103763,89205,72625,61726,28012,123535,56438,108843,52134,14296,108235,83909,96317,40690]),
 (19,199411,5,[524287,429963,476439,208294,292721,81892,191162,124732,385085,367309,286161,471655,306601,121052,234830,162034,477847,186202,438379]),
 (23,340831,5,[8388607,4696817,3087482,1301988,1736492,5718389,7904399,7541863,5884365,3582646,5149881,2998746,7629591,884568,6043165,1423060,6610323,4907945,7023211,6387523,4079934,3777230,2291618]),
 (29,204397837,5,[536870911,439989131,361425461,108678092,383953133,256226398,65739512,87994260,490226583,366547829,317474537,128275644,244731182,458624347,474830407,60420920,464782779,459333851,156167762,164845938,282965857,303561993,354925717,149888738,260875838,217229798,413399203,74839492,505092879]),
 (31,303908791,5,[2147483647,1528030317,664448242,1161707089,1437714133,976664110,1557276061,1623056003,375123252,243048248,803243002,1660037027,914845878,417160588,1282140953,1986085687,1468831989,1666796899,2101645663,701229514,829806406,2032806479,99054544,1018695326,464079596,1252520617,1846368315,756511834,1892596103,1272190441,325991268]),
 (37,41370444133,6,[137438953471,126453125591,87097793605,101791586749,37038505762,111082215283,64486750238,72866700769,111894976011,122597104167,49099189978,68204253438,12594556648,99547887261,21354603492,24400678580,134500901215,109834086707,10525563336,24790381684,5836700496,101371185981,114701919659,50572119162,61038562702,121984085191,28409812780,52606091142,46337290858,124154446567,74708673745,96008547149,39602602898,108108872339,32563193148,80023105705,83151783769]),
 (41,328519579849,6,[2199023255551,1555917931693,762871214874,1596730787741,1955861401031,680868627186,1112241004161,904351965846,2102747419439,477247369708,1045606538654,1826136582443,607579725154,437163796300,837423513222,535314401916,1464284540501,1190173061457,1742975342419,1491298695605,1986836181735,779214024026,2032668525879,1616963091517,2045538174071,1864853559451,1243996982025,963641177102,1016579103342,65929950688,668559027122,1137619891745,600855498658,273976436728,1812733485259,233894927576,1542656846285,378996226100,1368288154361,1850745106155,368147028820]),
 (43,3678700564051,6,[8796093022207,7648304044411,8322347068495,1670438041868,4801314766289,8038174461847,5918115150901,5037318166857,737775656616,6656614587779,3524741736806,3047044183322,8049965601367,7535678753499,3394533905222,4049686576046,1636759193076,1455962716756,5322471237465,3349856812678,238862847840,6314418267117,6786976801187,7298968827435,2642070677298,1984538051484,5973499468725,522540854512,4231697863902,1912519169516,2724914295538,7735755916423,5911969656885,3172345825850,3078322579866,5396017107129,4336124251262,8487610720495,6200087039533,6834543564643,4512534178497,667774285512,6352849479453]),
 (47,4626135339999,6,[140737488355327,77170205850161,5338555198864,46513555364138,59551765187126,84091872112409,87758291174905,64543435187886,28178206589644,40117911330578,125528374618663,47410837896298,121526800773307,104495636400253,129234067704023,73348703180449,101384426051101,51927325945466,69750716368766,104531575841917,6229706877648,115892990473035,129520913291735,39118228415714,98868142861261,19753693444036,84278488380057,73500813315489,23192229770324,107181266726723,49219845218714,13096667663336,123500978873607,132357828346639,116119204273355,130640392766903,109557883540195,33871531162044,132621276888207,60361661756342,26514904013836,29672386764716,91597222099301,78567434852209,21196693205348,49777030779226,59088033603286]),
 (53,3697175711994157,6,[9007199254740991,7797496659212731,8638281128591791,812054828951784,7159654649609939,6881698395417027,7051977314252307,174725641989920,6069070180023861,8181036172910871,907389083079576,3059093684850538,7720841227865819,5566099830426745,5092814737702153,6676669760062397,1118985555653624,1458428261093012,5793461603079461,3101511679632410,960534362141400,3849322387072694,3035190655435370,4295952442890334,7267388826104179,4097431561907758,6575466434217821,1506548893977428,7305212089206259,3425388107618950,8876659332371007,2495228060948322,1535910984082900,1400274470712292,3418582435140742,2699378186853682,8798191946494047,3514938342598598,3874623311181942,4683311792904353,8473022287219471,6297470808375117,4601858743554881,1906254046540908,2171658159201724,6159644073560309,5318834361324777,4071787388493262,6821046223485827,5887631126981349,7508030706427563,865305152186648,6235011715280013]),
 (59,156326468341437115,6,[576460752303423487,522086690232622055,516845572616970663,321330327511420273,120959233224011180,284364128845173374,481780872067166123,403579138872810701,529519446464062679,362732176551946373,336657212841558441,60726068214230872,327586656105422473,558854024893985823,214037361030115578,322391676109575409,30161240969389744,266480543404321390,389140211285101365,518799706865608295,154510588130343202,222095292872426822,107190064376207860,484586028933369067,81944277407483428,559475614633995807,281725819949234366,184457080003516298,123485399167626092,166038651020918162,396549510910597133,80345383425570244,156211165991860898,237177109327891094,5605099214519872,311548192287578705,130658813676380252,322608388998046449,243060937562197974,51637906589185896,207472479139480634,469074688622588427,412728120119104237,134661949241865180,151931587598556866,438097534657212739,206071252898136538,555427481458513263,490353362338661275,112323425544800140,438176932942539075,317357071174137649,382379549102568341,358501128238476537,415991119053929757,243718660250262582,64404122663098680,533475793783002935,492732697154456411])
]
private def patRowsV1:List (ℕ×ℕ×ℕ×List ℕ):=
[
 (3,3,2,[7,5,7]),
 (5,13,3,[31,14,27,27,21]),
 (7,23,3,[127,107,93,99,62,54,85]),
 (11,571,4,[2047,1619,1831,476,1421,854,1397,1273,942,1675,762]),
 (13,2533,4,[8191,2794,7447,1884,7239,6939,6579,3758,1980,5349,4953,5805,2546]),
 (17,23785,5,[131071,56438,94877,108843,44778,52134,103763,14296,89205,108235,72625,83909,61726,96317,28012,40690,123535]),
 (19,199411,5,[524287,286161,429963,471655,476439,306601,208294,121052,292721,234830,81892,162034,191162,477847,124732,186202,385085,438379,367309]),
 (23,340831,5,[8388607,7629591,4696817,884568,3087482,6043165,1301988,1423060,1736492,6610323,5718389,4907945,7904399,7023211,7541863,6387523,5884365,4079934,3582646,3777230,5149881,2291618,2998746]),
 (29,204397837,5,[536870911,60420920,439989131,464782779,361425461,459333851,108678092,156167762,383953133,164845938,256226398,282965857,65739512,303561993,87994260,354925717,490226583,149888738,366547829,260875838,317474537,217229798,128275644,413399203,244731182,74839492,458624347,505092879,474830407]),
 (31,303908791,5,[2147483647,1468831989,1528030317,1666796899,664448242,2101645663,1161707089,701229514,1437714133,829806406,976664110,2032806479,1557276061,99054544,1623056003,1018695326,375123252,464079596,243048248,1252520617,803243002,1846368315,1660037027,756511834,914845878,1892596103,417160588,1272190441,1282140953,325991268,1986085687]),
 (37,41370444133,6,[137438953471,24790381684,126453125591,5836700496,87097793605,101371185981,101791586749,114701919659,37038505762,50572119162,111082215283,61038562702,64486750238,121984085191,72866700769,28409812780,111894976011,52606091142,122597104167,46337290858,49099189978,124154446567,68204253438,74708673745,12594556648,96008547149,99547887261,39602602898,21354603492,108108872339,24400678580,32563193148,134500901215,80023105705,109834086707,83151783769,10525563336]),
 (41,328519579849,6,[2199023255551,779214024026,1555917931693,2032668525879,762871214874,1616963091517,1596730787741,2045538174071,1955861401031,1864853559451,680868627186,1243996982025,1112241004161,963641177102,904351965846,1016579103342,2102747419439,65929950688,477247369708,668559027122,1045606538654,1137619891745,1826136582443,600855498658,607579725154,273976436728,437163796300,1812733485259,837423513222,233894927576,535314401916,1542656846285,1464284540501,378996226100,1190173061457,1368288154361,1742975342419,1850745106155,1491298695605,368147028820,1986836181735]),
 (43,3678700564051,6,[8796093022207,6786976801187,7648304044411,7298968827435,8322347068495,2642070677298,1670438041868,1984538051484,4801314766289,5973499468725,8038174461847,522540854512,5918115150901,4231697863902,5037318166857,1912519169516,737775656616,2724914295538,6656614587779,7735755916423,3524741736806,5911969656885,3047044183322,3172345825850,8049965601367,3078322579866,7535678753499,5396017107129,3394533905222,4336124251262,4049686576046,8487610720495,1636759193076,6200087039533,1455962716756,6834543564643,5322471237465,4512534178497,3349856812678,667774285512,238862847840,6352849479453,6314418267117]),
 (47,4626135339999,6,[140737488355327,98868142861261,77170205850161,19753693444036,5338555198864,84278488380057,46513555364138,73500813315489,59551765187126,23192229770324,84091872112409,107181266726723,87758291174905,49219845218714,64543435187886,13096667663336,28178206589644,123500978873607,40117911330578,132357828346639,125528374618663,116119204273355,47410837896298,130640392766903,121526800773307,109557883540195,104495636400253,33871531162044,129234067704023,132621276888207,73348703180449,60361661756342,101384426051101,26514904013836,51927325945466,29672386764716,69750716368766,91597222099301,104531575841917,78567434852209,6229706877648,21196693205348,115892990473035,49777030779226,129520913291735,59088033603286,39118228415714]),
 (53,3697175711994157,6,[9007199254740991,1506548893977428,7797496659212731,7305212089206259,8638281128591791,3425388107618950,812054828951784,8876659332371007,7159654649609939,2495228060948322,6881698395417027,1535910984082900,7051977314252307,1400274470712292,174725641989920,3418582435140742,6069070180023861,2699378186853682,8181036172910871,8798191946494047,907389083079576,3514938342598598,3059093684850538,3874623311181942,7720841227865819,4683311792904353,5566099830426745,8473022287219471,5092814737702153,6297470808375117,6676669760062397,4601858743554881,1118985555653624,1906254046540908,1458428261093012,2171658159201724,5793461603079461,6159644073560309,3101511679632410,5318834361324777,960534362141400,4071787388493262,3849322387072694,6821046223485827,3035190655435370,5887631126981349,4295952442890334,7508030706427563,7267388826104179,865305152186648,4097431561907758,6235011715280013,6575466434217821]),
 (59,156326468341437115,6,[576460752303423487,396549510910597133,522086690232622055,80345383425570244,516845572616970663,156211165991860898,321330327511420273,237177109327891094,120959233224011180,5605099214519872,284364128845173374,311548192287578705,481780872067166123,130658813676380252,403579138872810701,322608388998046449,529519446464062679,243060937562197974,362732176551946373,51637906589185896,336657212841558441,207472479139480634,60726068214230872,469074688622588427,327586656105422473,412728120119104237,558854024893985823,134661949241865180,214037361030115578,151931587598556866,322391676109575409,438097534657212739,30161240969389744,206071252898136538,266480543404321390,555427481458513263,389140211285101365,490353362338661275,518799706865608295,112323425544800140,154510588130343202,438176932942539075,222095292872426822,317357071174137649,107190064376207860,382379549102568341,484586028933369067,358501128238476537,81944277407483428,415991119053929757,559475614633995807,243718660250262582,281725819949234366,64404122663098680,184457080003516298,533475793783002935,123485399167626092,492732697154456411,166038651020918162])
]
private def checkPatListU(p survM s2:ℕ):ℕ → List ℕ → Bool
 | _,[]=> true
 | r,pat::rest=>
  if pat== buildPatUNorm p survM s2 r then checkPatListU p survM s2 (r+ 1) rest else false
private def checkPatListV(p survM s2:ℕ):ℕ → List ℕ → Bool
 | _,[]=> true
 | r,pat::rest=>
  if pat== buildPatVNorm p survM s2 r then checkPatListV p survM s2 (r+ 1) rest else false
private def checkPatRowsU(s2:ℕ) (rows:List (ℕ×ℕ×ℕ×List ℕ)):Bool:=
 rows.all fun row=>
  let (p,survM,d,pats):=row
  p≤ 59 && survTbl33.any (fun pm=> pm.1== p && pm.2== survM) && pats.length== (p+ 1)/ 2 &&
   (p+ 1)/ 2≤ 2 ^ d && checkPatListU p survM s2 0 pats
private def checkPatRowsV(s2:ℕ) (rows:List (ℕ×ℕ×ℕ×List ℕ)):Bool:=
 rows.all fun row=>
  let (p,survM,d,pats):=row
  p≤ 59 && survTbl33.any (fun pm=> pm.1== p && pm.2== survM) && pats.length== p &&
   p≤ 2 ^ d && checkPatListV p survM s2 0 pats
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem patRows_ok:
  checkPatRowsU 1 patRowsU0= true∧checkPatRowsU 2 patRowsU1= true∧
  checkPatRowsV 1 patRowsV0= true∧checkPatRowsV 2 patRowsV1= true:=by
 have hu0:checkPatRowsU 1 patRowsU0= true:=by decide+kernel
 have hu1:checkPatRowsU 2 patRowsU1= true:=by decide+kernel
 have hv0:checkPatRowsV 1 patRowsV0= true:=by decide+kernel
 have hv1:checkPatRowsV 2 patRowsV1= true:=by decide+kernel
 exact⟨hu0,hu1,hv0,hv1⟩
private theorem checkPatListU_sound(p survM s2:ℕ):
  ∀L r0,checkPatListU p survM s2 r0 L= true →
   ∀idx< L.length,L.getD idx 0= buildPatUNorm p survM s2 (r0+ idx):=by
 intro L
 induction L with
 | nil=> intro r0 _ idx hidx;simp at hidx
 | cons pat rest ih=>
  intro r0 hchk idx hidx
  simp only[checkPatListU]at hchk
  split_ifs at hchk with heq
  cases idx with
  | zero=> simpa using beq_iff_eq.mp heq
  | succ k=>
   have hrec:=ih (r0+ 1) hchk k (by simpa using hidx)
   have hadd:r0+ 1+ k= r0+ (k+ 1):=by omega
   simpa[hadd] using hrec
private theorem checkPatListV_sound(p survM s2:ℕ):
  ∀L r0,checkPatListV p survM s2 r0 L= true →
   ∀idx< L.length,L.getD idx 0= buildPatVNorm p survM s2 (r0+ idx):=by
 intro L
 induction L with
 | nil=> intro r0 _ idx hidx;simp at hidx
 | cons pat rest ih=>
  intro r0 hchk idx hidx
  simp only[checkPatListV]at hchk
  split_ifs at hchk with heq
  cases idx with
  | zero=> simpa using beq_iff_eq.mp heq
  | succ k=>
   have hrec:=ih (r0+ 1) hchk k (by simpa using hidx)
   have hadd:r0+ 1+ k= r0+ (k+ 1):=by omega
   simpa[hadd] using hrec
private def tiledTrees(rows:List (ℕ×ℕ×ℕ×List ℕ)):List (ℕ×ℕ×BTree):=
 rows.map fun row=>
  let (p,_,d,pats):=row
  (p,d,btreeBuild (fun r=> tileMask p (pats.getD r 0) (4096+ p)) d 0 1)
private def checkSingleU(S V u:ℕ):List (ℕ×ℕ) → Bool
 | []=> false
 | (p,survM)::rest=>
  let uv:=u % p
  let mv:=(uv* (S % p+ p - ((V % p)* uv) % p)) % p
  if !(survM.testBit mv) then true
  else checkSingleU S V u rest
private def checkBitsU(remTbl:List (ℕ×ℕ)) (S V u0:ℕ):ℕ → ℕ → ℕ → Bool
 | _,_,0=> true
 | 0,k,_=> checkSingleU S V (u0+ 2* k) remTbl
 | d+ 1,base,mask=>
  let half:=1<<< d
  let lo:=mask &&& ((1<<< half) - 1)
  let hi:=mask>>> half
  checkBitsU remTbl S V u0 d base lo && checkBitsU remTbl S V u0 d (base+ half) hi
private def checkSingleV(S u v:ℕ):List (ℕ×ℕ) → Bool
 | []=> false
 | (p,survM)::rest=>
  let up:=u % p
  if up== 0 then checkSingleV S u v rest
  else
   let vv:=v % p
   let mv:=(up* (S % p+ p - (up* ((vv* vv) % p)) % p)) % p
   if !(survM.testBit mv) then true
   else checkSingleV S u v rest
private def checkBitsV(remTbl:List (ℕ×ℕ)) (S u v0:ℕ):ℕ → ℕ → ℕ → Bool
 | _,_,0=> true
 | 0,k,_=> checkSingleV S u (v0+ 2* k) remTbl
 | d+ 1,base,mask=>
  let half:=1<<< d
  let lo:=mask &&& ((1<<< half) - 1)
  let hi:=mask>>> half
  checkBitsV remTbl S u v0 d base lo && checkBitsV remTbl S u v0 d (base+ half) hi
private def applyLazyU(v koff:ℕ):List (ℕ×ℕ×ℕ×BTree) → ℕ → ℕ
 | _,0=> 0
 | [],mask=> mask
 | (p,invA,d,tree)::rest,mask=>
  let r0:=((v % p)* invA) % p
  let r:=min r0 (p - r0)
  let tm:=btreeGet d r tree
  applyLazyU v koff rest (mask &&& (tm>>> (koff % p)))
private def applyLazyV(u off:ℕ):List (ℕ×ℕ×ℕ×BTree) → ℕ → ℕ
 | _,0=> 0
 | [],mask=> mask
 | (p,invA2,d,tree)::rest,mask=>
  let r:=((u % p)* invA2) % p
  if r== 0 then applyLazyV u off rest mask
  else
   let tm:=btreeGet d r tree
   applyLazyV u off rest (mask &&& (tm>>> (off % p)))
private def applyTlist(koff:ℕ):List (ℕ×ℕ) → ℕ → ℕ
 | _,0=> 0
 | [],mask=> mask
 | (p,tm)::rest,mask=>
  applyTlist koff rest (mask &&& (tm>>> (koff % p)))
private def checkSlicesUGo(tlist remTbl:List (ℕ×ℕ)) (S V u_lo k0 cnt:ℕ):ℕ → ℕ → Bool
 | 0,_=> true
 | fuel+ 1,off=>
  if cnt≤ off then true
  else
   let w:=min 4096 (cnt - off)
   let m1:=applyTlist (k0+ off) tlist ((1<<< w) - 1)
   if m1== 0 then
    checkSlicesUGo tlist remTbl S V u_lo k0 cnt fuel (off+ 4096)
   else if checkBitsU remTbl S V (u_lo+ 2* off) 12 0 m1 then
    checkSlicesUGo tlist remTbl S V u_lo k0 cnt fuel (off+ 4096)
   else false
private def checkIntervalU(invList:List (ℕ×ℕ×ℕ×BTree)) (remTbl:List (ℕ×ℕ))
  (S v u_lo k0 cnt:ℕ):Bool:=
 if cnt≤ 4096 then
  let m1:=applyLazyU v k0 invList ((1<<< cnt) - 1)
  if m1== 0 then true else checkBitsU remTbl S (v* v) u_lo 12 0 m1
 else
  let tlist:=invList.map fun(p,invA,d,tree)=>
   let r0:=((v % p)* invA) % p
   let r:=min r0 (p - r0)
   (p,btreeGet d r tree)
  checkSlicesUGo tlist remTbl S (v* v) u_lo k0 cnt (cnt/ 4096+ 1) 0
private def checkSlicesVGo(tlist remTbl:List (ℕ×ℕ)) (S u cnt:ℕ):ℕ → ℕ → Bool
 | 0,_=> true
 | fuel+ 1,off=>
  if cnt≤ off then true
  else
   let w:=min 4096 (cnt - off)
   let m1:=applyTlist off tlist ((1<<< w) - 1)
   if m1== 0 then
    checkSlicesVGo tlist remTbl S u cnt fuel (off+ 4096)
   else if checkBitsV remTbl S u (1+ 2* off) 12 0 m1 then
    checkSlicesVGo tlist remTbl S u cnt fuel (off+ 4096)
   else false
private def checkIntervalV(invList:List (ℕ×ℕ×ℕ×BTree)) (remTbl:List (ℕ×ℕ))
  (S u cnt:ℕ):Bool:=
 if cnt≤ 4096 then
  let m1:=applyLazyV u 0 invList ((1<<< cnt) - 1)
  if m1== 0 then true else checkBitsV remTbl S u 1 12 0 m1
 else
  let tlist:=invList.filterMap fun(p,invA2,d,tree)=>
   let r:=((u % p)* invA2) % p
   if r== 0 then none else some (p,btreeGet d r tree)
  checkSlicesVGo tlist remTbl S u cnt (cnt/ 4096+ 1) 0
private def loopV(invList:List (ℕ×ℕ×ℕ×BTree)) (remTbl:List (ℕ×ℕ))
  (A S u_lo k0 u_hi:ℕ):ℕ → ℕ → Bool
 | 0,_=> true
 | fuel+ 1,v=>
  let uh0:=min u_hi (A/ v)
  let uh:=if uh0== 0 then 0 else if uh0 % 2== 0 then uh0 - 1 else uh0
  let ok:=if uh< u_lo then true else checkIntervalU invList remTbl S v u_lo k0 ((uh - u_lo)/ 2+ 1)
  if ok then loopV invList remTbl A S u_lo k0 u_hi fuel (v+ 2) else false
private def loopU(invList:List (ℕ×ℕ×ℕ×BTree)) (remTbl:List (ℕ×ℕ))
  (A S:ℕ):ℕ → ℕ → Bool
 | 0,_=> true
 | fuel+ 1,u=>
  let vh0:=A/ u
  let vh:=if vh0== 0 then 0 else if vh0 % 2== 0 then vh0 - 1 else vh0
  let ok:=if vh== 0 then true else checkIntervalV invList remTbl S u ((vh+ 1)/ 2)
  if ok then loopU invList remTbl A S fuel (u+ 2) else false
private def checkSegV(trees:List (ℕ×ℕ×BTree)) (seg:ℕ×ℕ×ℕ×ℕ):Bool:=
 let (j,t,v_start,n_steps):=seg
 let A:=1<<< j
 let lo_m:=max 7393 (A* A)
 let hi_m:=min (4* A* A - 1) 86000000000000
 let S:=4* A* (1<<< t)
 let rlo:=lo_m/ S+ 1
 let u_lo:=if rlo % 2== 0 then rlo+ 1 else rlo
 let rhi:=(A* A+ hi_m)/ S
 let u_hi:=if rhi== 0 then 0 else if rhi % 2== 0 then rhi - 1 else rhi
 let k0:=(u_lo - 1)/ 2
 let q:=(j+ t+ 2)/ 2
 let invList:=trees.map fun(p,d,tree)=> (p,inv2Pow p q,d,tree)
 let remTbl:=if j≤ 7 then [] else remTbl17
 loopV invList remTbl A S u_lo k0 u_hi n_steps v_start
private def checkSegU(trees:List (ℕ×ℕ×BTree)) (seg:ℕ×ℕ×ℕ×ℕ):Bool:=
 let (j,t,u_start,n_steps):=seg
 let A:=1<<< j
 let S:=4* A* (1<<< t)
 let q:=(j+ t+ 2)/ 2
 let invList:=trees.map fun(p,d,tree)=>
  let ia:=inv2Pow p q
  (p,(ia* ia) % p,d,tree)
 let remTbl:=if j≤ 7 then [] else remTbl17
 loopU invList remTbl A S n_steps u_start
private def runBatchV0(L:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 let trees:=tiledTrees patRowsU0
 L.all (checkSegV trees)
private def runBatchV1(L:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 let trees:=tiledTrees patRowsU1
 L.all (checkSegV trees)
private def runBatchU0(L:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 let trees:=tiledTrees patRowsV0
 L.all (checkSegU trees)
private def runBatchU1(L:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 let trees:=tiledTrees patRowsV1
 L.all (checkSegU trees)
private def batch0:List (ℕ×ℕ×ℕ×ℕ):=[(6,0,1,1),(6,2,1,4),(7,1,1,4),(8,0,1,2),(8,2,1,8),(9,1,1,4),(9,3,1,15),(10,0,1,2),(10,2,1,8),(10,4,1,30),(11,1,1,4),(11,3,1,16),(12,0,1,2),(12,2,1,8),(12,4,1,32),(13,1,1,4),(13,3,1,16),(13,5,1,63),(14,0,1,2),(14,2,1,8),(14,4,1,32),(14,6,1,126),(15,1,1,4),(15,3,1,16),(15,5,1,64),(16,0,1,2),(16,2,1,8),(16,4,1,32),(16,6,1,128),(17,1,1,4),(17,3,1,16),(17,5,1,64)]
private def batch1:List (ℕ×ℕ×ℕ×ℕ):=[(17,7,1,255),(18,0,1,2),(18,2,1,8),(18,4,1,32),(18,6,1,128)]
private def batch2:List (ℕ×ℕ×ℕ×ℕ):=[(18,8,1,510),(19,1,1,4),(19,3,1,16),(19,5,1,64)]
private def batch3:List (ℕ×ℕ×ℕ×ℕ):=[(19,7,1,256),(20,0,1,2),(20,2,1,8),(20,4,1,32)]
private def batch4:List (ℕ×ℕ×ℕ×ℕ):=[(20,6,1,128),(20,8,1,512)]
private def batch5:List (ℕ×ℕ×ℕ×ℕ):=[(21,1,1,4),(21,3,1,16)]
private def batch6:List (ℕ×ℕ×ℕ×ℕ):=[(21,5,1,64),(21,7,1,256)]
private def batch7:List (ℕ×ℕ×ℕ×ℕ):=[(21,9,1,511)]
private def batch8:List (ℕ×ℕ×ℕ×ℕ):=[(21,9,1023,512)]
private def batch9:List (ℕ×ℕ×ℕ×ℕ):=[(22,0,1,2)]
private def batch10:List (ℕ×ℕ×ℕ×ℕ):=[(22,2,1,8)]
private def batch11:List (ℕ×ℕ×ℕ×ℕ):=[(22,4,1,32)]
private def batch12:List (ℕ×ℕ×ℕ×ℕ):=[(22,6,1,128)]
private def batch13:List (ℕ×ℕ×ℕ×ℕ):=[(22,8,1,256)]
private def batch14:List (ℕ×ℕ×ℕ×ℕ):=[(22,8,513,256)]
private def batch15:List (ℕ×ℕ×ℕ×ℕ):=[(22,10,1,682)]
private def batch16:List (ℕ×ℕ×ℕ×ℕ):=[(22,10,1365,682)]
private def batch17:List (ℕ×ℕ×ℕ×ℕ):=[(22,10,2729,682)]
private def batch18:List (ℕ×ℕ×ℕ×ℕ):=[(23,1,1,4)]
private def batch19:List (ℕ×ℕ×ℕ×ℕ):=[(23,3,1,16)]
private def batch20:List (ℕ×ℕ×ℕ×ℕ):=[(23,5,1,64)]
private def batch21:List (ℕ×ℕ×ℕ×ℕ):=[(23,7,1,256)]
private def batch22:List (ℕ×ℕ×ℕ×ℕ):=[(23,9,1,512)]
private def batch23:List (ℕ×ℕ×ℕ×ℕ):=[(23,9,1025,512)]
private def batch24:List (ℕ×ℕ×ℕ×ℕ):=[(6,1,1,2),(7,0,1,2),(7,2,1,7),(8,1,1,4),(8,3,1,14),(9,0,1,2),(9,2,1,8),(10,1,1,4),(10,3,1,16),(11,0,1,2),(11,2,1,8),(11,4,1,31),(12,1,1,4),(12,3,1,16),(12,5,1,62),(13,0,1,2),(13,2,1,8),(13,4,1,32),(14,1,1,4),(14,3,1,16),(14,5,1,64),(15,0,1,2),(15,2,1,8),(15,4,1,32),(15,6,1,127),(16,1,1,4),(16,3,1,16),(16,5,1,64),(16,7,1,254),(17,0,1,2),(17,2,1,8),(17,4,1,32)]
private def batch25:List (ℕ×ℕ×ℕ×ℕ):=[(17,6,1,128),(18,1,1,4),(18,3,1,16),(18,5,1,64),(18,7,1,256),(19,0,1,2),(19,2,1,8),(19,4,1,32)]
private def batch26:List (ℕ×ℕ×ℕ×ℕ):=[(19,6,1,128),(19,8,1,511),(20,1,1,4)]
private def batch27:List (ℕ×ℕ×ℕ×ℕ):=[(20,3,1,16),(20,5,1,64),(20,7,1,256)]
private def batch28:List (ℕ×ℕ×ℕ×ℕ):=[(20,9,1,511)]
private def batch29:List (ℕ×ℕ×ℕ×ℕ):=[(20,9,1023,511),(21,0,1,2)]
private def batch30:List (ℕ×ℕ×ℕ×ℕ):=[(21,2,1,8),(21,4,1,32)]
private def batch31:List (ℕ×ℕ×ℕ×ℕ):=[(21,6,1,128)]
private def batch32:List (ℕ×ℕ×ℕ×ℕ):=[(21,8,1,512)]
private def batch33:List (ℕ×ℕ×ℕ×ℕ):=[(22,1,1,4)]
private def batch34:List (ℕ×ℕ×ℕ×ℕ):=[(22,3,1,16)]
private def batch35:List (ℕ×ℕ×ℕ×ℕ):=[(22,5,1,64)]
private def batch36:List (ℕ×ℕ×ℕ×ℕ):=[(22,7,1,256)]
private def batch37:List (ℕ×ℕ×ℕ×ℕ):=[(22,9,1,512)]
private def batch38:List (ℕ×ℕ×ℕ×ℕ):=[(22,9,1025,512)]
private def batch39:List (ℕ×ℕ×ℕ×ℕ):=[(23,0,1,2)]
private def batch40:List (ℕ×ℕ×ℕ×ℕ):=[(23,2,1,8)]
private def batch41:List (ℕ×ℕ×ℕ×ℕ):=[(23,4,1,32)]
private def batch42:List (ℕ×ℕ×ℕ×ℕ):=[(23,6,1,128)]
private def batch43:List (ℕ×ℕ×ℕ×ℕ):=[(23,8,1,256)]
private def batch44:List (ℕ×ℕ×ℕ×ℕ):=[(23,8,513,256)]
private def batch45:List (ℕ×ℕ×ℕ×ℕ):=[(6,4,3,1),(6,6,1,1),(7,3,5,8),(7,5,3,1),(7,7,1,1),(8,4,5,8),(8,6,3,1),(8,8,1,1),(9,5,5,8),(9,7,3,1),(9,9,1,1),(10,6,5,8),(10,8,3,1),(10,10,1,1),(11,5,17,32),(11,7,5,8),(11,9,3,1),(11,11,1,1),(12,6,17,32),(12,8,5,8),(12,10,3,1),(12,12,1,1),(13,7,17,32),(13,9,5,8),(13,11,3,1),(13,13,1,1),(14,8,17,32),(14,10,5,8),(14,12,3,1),(14,14,1,1),(15,7,65,128),(15,9,17,32),(15,11,5,8),(15,13,3,1),(15,15,1,1),(16,8,65,128),(16,10,17,32),(16,12,5,8),(16,14,3,1),(16,16,1,1),(17,9,65,128),(17,11,17,32),(17,13,5,8),(17,15,3,1),(17,17,1,1)]
private def batch46:List (ℕ×ℕ×ℕ×ℕ):=[(18,10,65,128),(18,12,17,32),(18,14,5,8),(18,16,3,1),(18,18,1,1),(19,9,257,512)]
private def batch47:List (ℕ×ℕ×ℕ×ℕ):=[(19,11,65,128),(19,13,17,32),(19,15,5,8),(19,17,3,1),(19,19,1,1)]
private def batch48:List (ℕ×ℕ×ℕ×ℕ):=[(20,10,257,512),(20,12,65,128)]
private def batch49:List (ℕ×ℕ×ℕ×ℕ):=[(20,14,17,32),(20,16,5,8),(20,18,3,1),(20,20,1,1)]
private def batch50:List (ℕ×ℕ×ℕ×ℕ):=[(21,11,257,512)]
private def batch51:List (ℕ×ℕ×ℕ×ℕ):=[(21,13,65,128),(21,15,17,32)]
private def batch52:List (ℕ×ℕ×ℕ×ℕ):=[(21,17,5,8),(21,19,3,1),(21,21,1,1)]
private def batch53:List (ℕ×ℕ×ℕ×ℕ):=[(22,12,257,512)]
private def batch54:List (ℕ×ℕ×ℕ×ℕ):=[(22,14,65,128)]
private def batch55:List (ℕ×ℕ×ℕ×ℕ):=[(22,16,17,32)]
private def batch56:List (ℕ×ℕ×ℕ×ℕ):=[(22,18,5,8),(22,20,3,1)]
private def batch57:List (ℕ×ℕ×ℕ×ℕ):=[(22,22,1,1)]
private def batch58:List (ℕ×ℕ×ℕ×ℕ):=[(23,11,1025,626)]
private def batch59:List (ℕ×ℕ×ℕ×ℕ):=[(23,13,257,156)]
private def batch60:List (ℕ×ℕ×ℕ×ℕ):=[(23,15,65,39)]
private def batch61:List (ℕ×ℕ×ℕ×ℕ):=[(23,17,17,10)]
private def batch62:List (ℕ×ℕ×ℕ×ℕ):=[(23,19,5,2)]
private def batch63:List (ℕ×ℕ×ℕ×ℕ):=[(6,3,5,3),(6,5,1,1),(7,4,3,4),(7,6,1,1),(8,5,3,4),(8,7,1,1),(9,4,9,16),(9,6,3,4),(9,8,1,1),(10,5,9,16),(10,7,3,4),(10,9,1,1),(11,6,9,16),(11,8,3,4),(11,10,1,1),(12,7,9,16),(12,9,3,4),(12,11,1,1),(13,6,33,64),(13,8,9,16),(13,10,3,4),(13,12,1,1),(14,7,33,64),(14,9,9,16),(14,11,3,4),(14,13,1,1),(15,8,33,64),(15,10,9,16),(15,12,3,4),(15,14,1,1),(16,9,33,64),(16,11,9,16),(16,13,3,4),(16,15,1,1),(17,8,129,256),(17,10,33,64),(17,12,9,16),(17,14,3,4),(17,16,1,1)]
private def batch64:List (ℕ×ℕ×ℕ×ℕ):=[(18,9,129,256),(18,11,33,64),(18,13,9,16),(18,15,3,4),(18,17,1,1),(19,10,129,256),(19,12,33,64)]
private def batch65:List (ℕ×ℕ×ℕ×ℕ):=[(19,14,9,16),(19,16,3,4),(19,18,1,1),(20,11,129,256),(20,13,33,64),(20,15,9,16)]
private def batch66:List (ℕ×ℕ×ℕ×ℕ):=[(20,17,3,4),(20,19,1,1)]
private def batch67:List (ℕ×ℕ×ℕ×ℕ):=[(21,10,513,512)]
private def batch68:List (ℕ×ℕ×ℕ×ℕ):=[(21,10,1537,512)]
private def batch69:List (ℕ×ℕ×ℕ×ℕ):=[(21,12,129,256),(21,14,33,64)]
private def batch70:List (ℕ×ℕ×ℕ×ℕ):=[(21,16,9,16),(21,18,3,4)]
private def batch71:List (ℕ×ℕ×ℕ×ℕ):=[(21,20,1,1)]
private def batch72:List (ℕ×ℕ×ℕ×ℕ):=[(22,11,513,512)]
private def batch73:List (ℕ×ℕ×ℕ×ℕ):=[(22,11,1537,512)]
private def batch74:List (ℕ×ℕ×ℕ×ℕ):=[(22,13,129,256)]
private def batch75:List (ℕ×ℕ×ℕ×ℕ):=[(22,15,33,64)]
private def batch76:List (ℕ×ℕ×ℕ×ℕ):=[(22,17,9,16)]
private def batch77:List (ℕ×ℕ×ℕ×ℕ):=[(22,19,3,4)]
private def batch78:List (ℕ×ℕ×ℕ×ℕ):=[(22,21,1,1)]
private def batch79:List (ℕ×ℕ×ℕ×ℕ):=[(23,10,2049,625)]
private def batch80:List (ℕ×ℕ×ℕ×ℕ):=[(23,10,3299,626)]
private def batch81:List (ℕ×ℕ×ℕ×ℕ):=[(23,12,513,313)]
private def batch82:List (ℕ×ℕ×ℕ×ℕ):=[(23,14,129,78)]
private def batch83:List (ℕ×ℕ×ℕ×ℕ):=[(23,16,33,20)]
private def batch84:List (ℕ×ℕ×ℕ×ℕ):=[(23,18,9,5)]
private def batch85:List (ℕ×ℕ×ℕ×ℕ):=[(23,20,3,1)]
private def batch86:List (ℕ×ℕ×ℕ×ℕ):=[(23,22,1,1)]
private def allV0:List (ℕ×ℕ×ℕ×ℕ):=batch0++ batch1++ batch2++ batch3++ batch4++ batch5++ batch6++ batch7++ batch8++ batch9++ batch10++ batch11++ batch12++ batch13++ batch14++ batch15++ batch16++ batch17++ batch18++ batch19++ batch20++ batch21++ batch22++ batch23
private def allV1:List (ℕ×ℕ×ℕ×ℕ):=batch24++ batch25++ batch26++ batch27++ batch28++ batch29++ batch30++ batch31++ batch32++ batch33++ batch34++ batch35++ batch36++ batch37++ batch38++ batch39++ batch40++ batch41++ batch42++ batch43++ batch44
private def allU0:List (ℕ×ℕ×ℕ×ℕ):=batch45++ batch46++ batch47++ batch48++ batch49++ batch50++ batch51++ batch52++ batch53++ batch54++ batch55++ batch56++ batch57++ batch58++ batch59++ batch60++ batch61++ batch62
private def allU1:List (ℕ×ℕ×ℕ×ℕ):=batch63++ batch64++ batch65++ batch66++ batch67++ batch68++ batch69++ batch70++ batch71++ batch72++ batch73++ batch74++ batch75++ batch76++ batch77++ batch78++ batch79++ batch80++ batch81++ batch82++ batch83++ batch84++ batch85++ batch86
private def findSeg(j t start:ℕ):List (ℕ×ℕ×ℕ×ℕ) → Option ℕ
 | []=> none
 | (sj,st,sstart,scnt)::rest=>
  if sj== j && st== t && sstart== start && 0< scnt then some scnt
  else findSeg j t start rest
private theorem findSeg_sound(j t start:ℕ):
  ∀segs cnt,findSeg j t start segs= some cnt →
   (j,t,start,cnt)∈ segs∧0< cnt:=by
 intro segs
 induction segs with
 | nil=> intro cnt h;simp[findSeg]at h
 | cons hd rest ih=>
  intro cnt h
  obtain⟨sj,st,sstart,scnt⟩:=hd
  simp only[findSeg]at h
  split_ifs at h with hcond
  ·injection h with hcnt
   subst hcnt
   simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]at hcond
   obtain⟨⟨⟨rfl,rfl⟩,rfl⟩,hpos⟩:=hcond
   exact⟨by simp,hpos⟩
  ·obtain⟨hmem,hpos⟩:=ih cnt h
   exact⟨by simp[hmem],hpos⟩
private def coversRange(j t:ℕ) (segs:List (ℕ×ℕ×ℕ×ℕ)):ℕ → ℕ → ℕ → Bool
 | _,_,0=> true
 | 0,_,_=> false
 | fuel+ 1,start,rem=>
  match findSeg j t start segs with
  | none=> false
  | some cnt=>
   if rem≤ cnt then true
   else coversRange j t segs fuel (start+ 2* cnt) (rem - cnt)
private def checkCoverJT(j t:ℕ):Bool:=
 let A:=1<<< j
 let lo_m:=max 7393 (A* A)
 let hi_m:=min (4* A* A - 1) 86000000000000
 if hi_m< lo_m then true
 else
  let S:=4* A* (1<<< t)
  let rlo:=lo_m/ S+ 1
  let u_lo:=if rlo % 2== 0 then rlo+ 1 else rlo
  let rhi:=(A* A+ hi_m)/ S
  let u_hi:=if rhi== 0 then 0 else if rhi % 2== 0 then rhi - 1 else rhi
  if u_hi< u_lo then true
  else
   let n_u:=(u_hi - u_lo)/ 2+ 1
   let rv:=A/ u_lo
   let v_max:=if rv== 0 then 0 else if rv % 2== 0 then rv - 1 else rv
   if v_max== 0 then true
   else
    let n_v:=(v_max+ 1)/ 2
    let s:=(j+ t+ 2) % 2
    if n_v≤ n_u then
     coversRange j t (if s== 0 then allV0 else allV1) 16 1 n_v
    else
     coversRange j t (if s== 0 then allU0 else allU1) 16 u_lo n_u
private theorem cover_all_ok:
  (List.range 18).all (fun i=> (List.range (6+ i+ 1)).all (fun t=> checkCoverJT (6+ i) t))= true:=by
 decide+kernel
private theorem coversRange_sound(j t:ℕ) (segs:List (ℕ×ℕ×ℕ×ℕ)):
  ∀fuel rem start x,start % 2= 1 → x % 2= 1 → start≤ x → x< start+ 2* rem →
   coversRange j t segs fuel start rem= true →
   ∃st cnt,(j,t,st,cnt)∈ segs∧st % 2= 1∧st≤ x∧x< st+ 2* cnt:=by
 intro fuel
 induction fuel with
 | zero=>
  intro rem start x _ _ _ _ hcov
  cases rem with
  | zero=> omega
  | succ _=> simp[coversRange]at hcov
 | succ f ih=>
  intro rem start x hst hx hle hlt hcov
  cases rem with
  | zero=> omega
  | succ r=>
   simp only[coversRange]at hcov
   cases hfind:findSeg j t start segs with
   | none=> rw[hfind]at hcov;simp at hcov
   | some scnt=>
    rw[hfind]at hcov
    obtain⟨hmem,hcnt_pos⟩:=findSeg_sound j t start segs scnt hfind
    dsimp only at hcov
    by_cases hxcur:x< start+ 2* scnt
    ·exact⟨start,scnt,hmem,hst,hle,hxcur⟩
    ·split_ifs at hcov with hdone
     ·omega
     ·exact ih (r+ 1 - scnt) (start+ 2* scnt) x (by omega) hx (by omega) (by omega) hcov
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_V0_ok:∀seg∈ allV0,checkSegV (tiledTrees patRowsU0) seg= true:=by
 have hb0:runBatchV0 batch0= true:=by decide+kernel
 have hb1:runBatchV0 batch1= true:=by decide+kernel
 have hb2:runBatchV0 batch2= true:=by decide+kernel
 have hb3:runBatchV0 batch3= true:=by decide+kernel
 have hb4:runBatchV0 batch4= true:=by decide+kernel
 have hb5:runBatchV0 batch5= true:=by decide+kernel
 have hb6:runBatchV0 batch6= true:=by decide+kernel
 have hb7:runBatchV0 batch7= true:=by decide+kernel
 have hb8:runBatchV0 batch8= true:=by decide+kernel
 have hb9:runBatchV0 batch9= true:=by decide+kernel
 have hb10:runBatchV0 batch10= true:=by decide+kernel
 have hb11:runBatchV0 batch11= true:=by decide+kernel
 have hb12:runBatchV0 batch12= true:=by decide+kernel
 have hb13:runBatchV0 batch13= true:=by decide+kernel
 have hb14:runBatchV0 batch14= true:=by decide+kernel
 have hb15:runBatchV0 batch15= true:=by decide+kernel
 have hb16:runBatchV0 batch16= true:=by decide+kernel
 have hb17:runBatchV0 batch17= true:=by decide+kernel
 have hb18:runBatchV0 batch18= true:=by decide+kernel
 have hb19:runBatchV0 batch19= true:=by decide+kernel
 have hb20:runBatchV0 batch20= true:=by decide+kernel
 have hb21:runBatchV0 batch21= true:=by decide+kernel
 have hb22:runBatchV0 batch22= true:=by decide+kernel
 have hb23:runBatchV0 batch23= true:=by decide+kernel
 intro seg hseg
 dsimp only[allV0]at hseg
 simp only[List.mem_append,or_assoc]at hseg
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb0 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb1 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb2 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb3 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb4 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb5 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb6 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb7 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb8 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb9 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb10 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb11 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb12 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb13 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb14 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb15 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb16 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb17 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb18 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb19 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb20 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb21 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb22 seg h
 exact List.all_eq_true.mp hb23 seg hseg
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_V1_ok:∀seg∈ allV1,checkSegV (tiledTrees patRowsU1) seg= true:=by
 have hb24:runBatchV1 batch24= true:=by decide+kernel
 have hb25:runBatchV1 batch25= true:=by decide+kernel
 have hb26:runBatchV1 batch26= true:=by decide+kernel
 have hb27:runBatchV1 batch27= true:=by decide+kernel
 have hb28:runBatchV1 batch28= true:=by decide+kernel
 have hb29:runBatchV1 batch29= true:=by decide+kernel
 have hb30:runBatchV1 batch30= true:=by decide+kernel
 have hb31:runBatchV1 batch31= true:=by decide+kernel
 have hb32:runBatchV1 batch32= true:=by decide+kernel
 have hb33:runBatchV1 batch33= true:=by decide+kernel
 have hb34:runBatchV1 batch34= true:=by decide+kernel
 have hb35:runBatchV1 batch35= true:=by decide+kernel
 have hb36:runBatchV1 batch36= true:=by decide+kernel
 have hb37:runBatchV1 batch37= true:=by decide+kernel
 have hb38:runBatchV1 batch38= true:=by decide+kernel
 have hb39:runBatchV1 batch39= true:=by decide+kernel
 have hb40:runBatchV1 batch40= true:=by decide+kernel
 have hb41:runBatchV1 batch41= true:=by decide+kernel
 have hb42:runBatchV1 batch42= true:=by decide+kernel
 have hb43:runBatchV1 batch43= true:=by decide+kernel
 have hb44:runBatchV1 batch44= true:=by decide+kernel
 intro seg hseg
 dsimp only[allV1]at hseg
 simp only[List.mem_append,or_assoc]at hseg
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb24 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb25 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb26 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb27 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb28 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb29 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb30 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb31 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb32 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb33 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb34 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb35 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb36 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb37 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb38 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb39 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb40 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb41 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb42 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb43 seg h
 exact List.all_eq_true.mp hb44 seg hseg
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_U0_ok:∀seg∈ allU0,checkSegU (tiledTrees patRowsV0) seg= true:=by
 have hb45:runBatchU0 batch45= true:=by decide+kernel
 have hb46:runBatchU0 batch46= true:=by decide+kernel
 have hb47:runBatchU0 batch47= true:=by decide+kernel
 have hb48:runBatchU0 batch48= true:=by decide+kernel
 have hb49:runBatchU0 batch49= true:=by decide+kernel
 have hb50:runBatchU0 batch50= true:=by decide+kernel
 have hb51:runBatchU0 batch51= true:=by decide+kernel
 have hb52:runBatchU0 batch52= true:=by decide+kernel
 have hb53:runBatchU0 batch53= true:=by decide+kernel
 have hb54:runBatchU0 batch54= true:=by decide+kernel
 have hb55:runBatchU0 batch55= true:=by decide+kernel
 have hb56:runBatchU0 batch56= true:=by decide+kernel
 have hb57:runBatchU0 batch57= true:=by decide+kernel
 have hb58:runBatchU0 batch58= true:=by decide+kernel
 have hb59:runBatchU0 batch59= true:=by decide+kernel
 have hb60:runBatchU0 batch60= true:=by decide+kernel
 have hb61:runBatchU0 batch61= true:=by decide+kernel
 have hb62:runBatchU0 batch62= true:=by decide+kernel
 intro seg hseg
 dsimp only[allU0]at hseg
 simp only[List.mem_append,or_assoc]at hseg
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb45 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb46 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb47 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb48 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb49 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb50 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb51 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb52 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb53 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb54 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb55 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb56 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb57 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb58 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb59 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb60 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb61 seg h
 exact List.all_eq_true.mp hb62 seg hseg
set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
private theorem batches_U1_ok:∀seg∈ allU1,checkSegU (tiledTrees patRowsV1) seg= true:=by
 have hb63:runBatchU1 batch63= true:=by decide+kernel
 have hb64:runBatchU1 batch64= true:=by decide+kernel
 have hb65:runBatchU1 batch65= true:=by decide+kernel
 have hb66:runBatchU1 batch66= true:=by decide+kernel
 have hb67:runBatchU1 batch67= true:=by decide+kernel
 have hb68:runBatchU1 batch68= true:=by decide+kernel
 have hb69:runBatchU1 batch69= true:=by decide+kernel
 have hb70:runBatchU1 batch70= true:=by decide+kernel
 have hb71:runBatchU1 batch71= true:=by decide+kernel
 have hb72:runBatchU1 batch72= true:=by decide+kernel
 have hb73:runBatchU1 batch73= true:=by decide+kernel
 have hb74:runBatchU1 batch74= true:=by decide+kernel
 have hb75:runBatchU1 batch75= true:=by decide+kernel
 have hb76:runBatchU1 batch76= true:=by decide+kernel
 have hb77:runBatchU1 batch77= true:=by decide+kernel
 have hb78:runBatchU1 batch78= true:=by decide+kernel
 have hb79:runBatchU1 batch79= true:=by decide+kernel
 have hb80:runBatchU1 batch80= true:=by decide+kernel
 have hb81:runBatchU1 batch81= true:=by decide+kernel
 have hb82:runBatchU1 batch82= true:=by decide+kernel
 have hb83:runBatchU1 batch83= true:=by decide+kernel
 have hb84:runBatchU1 batch84= true:=by decide+kernel
 have hb85:runBatchU1 batch85= true:=by decide+kernel
 have hb86:runBatchU1 batch86= true:=by decide+kernel
 intro seg hseg
 dsimp only[allU1]at hseg
 simp only[List.mem_append,or_assoc]at hseg
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb63 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb64 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb65 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb66 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb67 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb68 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb69 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb70 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb71 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb72 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb73 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb74 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb75 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb76 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb77 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb78 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb79 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb80 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb81 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb82 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb83 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb84 seg h
 rcases hseg with h | hseg
 ·exact List.all_eq_true.mp hb85 seg h
 exact List.all_eq_true.mp hb86 seg hseg
private theorem batches_ok:
  (∀seg∈ allV0,checkSegV (tiledTrees patRowsU0) seg= true)∧
  (∀seg∈ allV1,checkSegV (tiledTrees patRowsU1) seg= true)∧
  (∀seg∈ allU0,checkSegU (tiledTrees patRowsV0) seg= true)∧
  (∀seg∈ allU1,checkSegU (tiledTrees patRowsV1) seg= true):=
 ⟨batches_V0_ok,batches_V1_ok,batches_U0_ok,batches_U1_ok⟩
private theorem quad_u_mod{p S V u:ℕ}(hp:0< p) (hle:u* V≤ S):
  (u* (S - u* V)) % p= ((u % p)* (S % p+ p - ((V % p)* (u % p)) % p)) % p:=by
 apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
 have hsub:((V % p)* (u % p)) % p≤ S % p+ p:=by
  have:=Nat.mod_lt ((V % p)* (u % p)) hp;omega
 simp only[Nat.cast_mul,Nat.cast_sub hle,Nat.cast_sub hsub,Nat.cast_add,
   ZMod.natCast_mod,ZMod.natCast_self]
 ring
private theorem quad_v_mod{p S u v:ℕ}(hp:0< p) (hle:u* (v* v)≤ S):
  (u* (S - u* (v* v))) % p=
   ((u % p)* (S % p+ p - ((u % p)* (((v % p)* (v % p)) % p)) % p)) % p:=by
 apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
 have hsub:((u % p)* (((v % p)* (v % p)) % p)) % p≤ S % p+ p:=by
  have:=Nat.mod_lt ((u % p)* (((v % p)* (v % p)) % p)) hp;omega
 simp only[Nat.cast_mul,Nat.cast_sub hle,Nat.cast_sub hsub,Nat.cast_add,
   ZMod.natCast_mod,ZMod.natCast_self]
 ring
private theorem checkSingleU_sound{S V u m:ℕ}(hle:u* V≤ S) (hm:m= u* (S - u* V))
  (ht:IsTerm m):
  ∀L:List (ℕ×ℕ),(∀pm∈ L,pm∈ survTbl33∧pm.1* pm.1≤ m) →
   checkSingleU S V u L= true → False:=by
 intro L
 induction L with
 | nil=> intro _ h;simp[checkSingleU]at h
 | cons hd rest ih=>
  intro hsub hrun
  obtain⟨p,survM⟩:=hd
  simp only[checkSingleU]at hrun
  obtain⟨hmem,hsq⟩:=hsub (p,survM) (by simp)
  obtain⟨hp,_,_,_⟩:=survTbl33_valid (p,survM) hmem
  split_ifs at hrun with hnot
  ·have hfalse:survM.testBit ((u % p* (S % p+ p - (V % p* (u % p)) % p)) % p)= false:=by
    simpa using hnot
   have htrue:=isTerm_mul_sq_surv hmem hsq ht (1:ZMod p)
    (by have:Fact p.Prime:=⟨hp⟩;exact one_ne_zero)
    (Nat.mod_lt m hp.pos) (by rw[ZMod.natCast_mod,one_pow,one_mul])
   rw[hm,quad_u_mod hp.pos hle]at htrue
   rw[hfalse]at htrue;exact Bool.noConfusion htrue
  ·exact ih (fun pm hpm=> hsub pm (by simp[hpm])) hrun
private theorem checkSingleV_sound{S u v m:ℕ}(hle:u* (v* v)≤ S)
  (hm:m= u* (S - u* (v* v))) (ht:IsTerm m):
  ∀L:List (ℕ×ℕ),(∀pm∈ L,pm∈ survTbl33∧pm.1* pm.1≤ m) →
   checkSingleV S u v L= true → False:=by
 intro L
 induction L with
 | nil=> intro _ h;simp[checkSingleV]at h
 | cons hd rest ih=>
  intro hsub hrun
  obtain⟨p,survM⟩:=hd
  simp only[checkSingleV]at hrun
  obtain⟨hmem,hsq⟩:=hsub (p,survM) (by simp)
  obtain⟨hp,_,_,_⟩:=survTbl33_valid (p,survM) hmem
  split_ifs at hrun with hup0 hnot
  ·exact ih (fun pm hpm=> hsub pm (by simp[hpm])) hrun
  ·have hfalse:survM.testBit ((u % p* (S % p+ p - (u % p* ((v % p* (v % p)) % p)) % p)) % p)= false:=by
    simpa using hnot
   have htrue:=isTerm_mul_sq_surv hmem hsq ht (1:ZMod p)
    (by have:Fact p.Prime:=⟨hp⟩;exact one_ne_zero)
    (Nat.mod_lt m hp.pos) (by rw[ZMod.natCast_mod,one_pow,one_mul])
   rw[hm,quad_v_mod hp.pos hle]at htrue
   rw[hfalse]at htrue;exact Bool.noConfusion htrue
  ·exact ih (fun pm hpm=> hsub pm (by simp[hpm])) hrun
private theorem checkBitsU_sound{remTbl:List (ℕ×ℕ)} {S V u0 m:ℕ}
  (ht:IsTerm m) (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m):
  ∀d base mask k,
   k< 2 ^ d →
   mask.testBit k= true →
   (u0+ 2* (base+ k))* V≤ S →
   m= (u0+ 2* (base+ k))* (S - (u0+ 2* (base+ k))* V) →
   checkBitsU remTbl S V u0 d base mask= true → False:=by
 intro d
 induction d with
 | zero=>
  intro base mask k hk hbit hle hm hrun
  have hk0:k= 0:=by omega
  subst hk0
  cases mask with
  | zero=> simp at hbit
  | succ _=>
   simp only[checkBitsU]at hrun
   rw[add_zero]at hle hm
   exact checkSingleU_sound hle hm ht remTbl hrem hrun
 | succ d ih=>
  intro base mask k hk hbit hle hm hrun
  cases mask with
  | zero=> simp at hbit
  | succ n=>
   simp only[checkBitsU,Bool.and_eq_true]at hrun
   obtain⟨hlo_run,hhi_run⟩:=hrun
   have hhalf:1<<< d= 2 ^ d:=by rw[Nat.shiftLeft_eq,one_mul]
   rw[hhalf]at hlo_run hhi_run
   by_cases hlt:k< 2 ^ d
   ·have hlo_bit:((n+ 1) &&& ((1<<< 2 ^ d) - 1)).testBit k= true:=by
     rw[Nat.testBit_and,hbit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
     simp[hlt]
    exact ih base _ k hlt hlo_bit hle hm hlo_run
   ·have hk':k - 2 ^ d< 2 ^ d:=by rw[pow_succ']at hk;omega
    have hhi_bit:((n+ 1)>>> 2 ^ d).testBit (k - 2 ^ d)= true:=by
     rw[Nat.testBit_shiftRight]
     have heq:2 ^ d+ (k - 2 ^ d)= k:=by omega
     rwa[heq]
    have hbase_eq:base+ 2 ^ d+ (k - 2 ^ d)= base+ k:=by omega
    exact ih (base+ 2 ^ d) _ (k - 2 ^ d) hk' hhi_bit (hbase_eq.symm▸ hle) (hbase_eq.symm▸ hm) hhi_run
private theorem checkBitsV_sound{remTbl:List (ℕ×ℕ)} {S u v0 m:ℕ}
  (ht:IsTerm m) (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m):
  ∀d base mask k,
   k< 2 ^ d →
   mask.testBit k= true →
   u* ((v0+ 2* (base+ k))* (v0+ 2* (base+ k)))≤ S →
   m= u* (S - u* ((v0+ 2* (base+ k))* (v0+ 2* (base+ k)))) →
   checkBitsV remTbl S u v0 d base mask= true → False:=by
 intro d
 induction d with
 | zero=>
  intro base mask k hk hbit hle hm hrun
  have hk0:k= 0:=by omega
  subst hk0
  cases mask with
  | zero=> simp at hbit
  | succ _=>
   simp only[checkBitsV]at hrun
   rw[add_zero]at hle hm
   exact checkSingleV_sound hle hm ht remTbl hrem hrun
 | succ d ih=>
  intro base mask k hk hbit hle hm hrun
  cases mask with
  | zero=> simp at hbit
  | succ n=>
   simp only[checkBitsV,Bool.and_eq_true]at hrun
   obtain⟨hlo_run,hhi_run⟩:=hrun
   have hhalf:1<<< d= 2 ^ d:=by rw[Nat.shiftLeft_eq,one_mul]
   rw[hhalf]at hlo_run hhi_run
   by_cases hlt:k< 2 ^ d
   ·have hlo_bit:((n+ 1) &&& ((1<<< 2 ^ d) - 1)).testBit k= true:=by
     rw[Nat.testBit_and,hbit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
     simp[hlt]
    exact ih base _ k hlt hlo_bit hle hm hlo_run
   ·have hk':k - 2 ^ d< 2 ^ d:=by rw[pow_succ']at hk;omega
    have hhi_bit:((n+ 1)>>> 2 ^ d).testBit (k - 2 ^ d)= true:=by
     rw[Nat.testBit_shiftRight]
     have heq:2 ^ d+ (k - 2 ^ d)= k:=by omega
     rwa[heq]
    have hbase_eq:base+ 2 ^ d+ (k - 2 ^ d)= base+ k:=by omega
    exact ih (base+ 2 ^ d) _ (k - 2 ^ d) hk' hhi_bit (hbase_eq.symm▸ hle) (hbase_eq.symm▸ hm) hhi_run
private theorem scaled_u_bit_true{m p survM s2 q u v K:ℕ}
  (hmem:(p,survM)∈ survTbl33) (hsq:p* p≤ m) (ht:IsTerm m)
  (hle:u* (v* v)≤ s2* (2 ^ q) ^ 2) (hm:m= u* (s2* (2 ^ q) ^ 2 - u* (v* v)))
  (hu:u= 1+ 2* K):
  let r0:=((v % p)* inv2Pow p q) % p
  let r:=min r0 (p - r0)
  (buildPatUNorm p survM s2 r).testBit (K % p)= true:=by
 obtain⟨hp,hne2,-,-⟩:=survTbl33_valid (p,survM) hmem
 dsimp only at hp hne2
 dsimp only
 set r0:=((v % p)* inv2Pow p q) % p
 set r:=min r0 (p - r0)
 rw[(buildPatUNorm_spec p survM s2 r).2 (K % p) (Nat.mod_lt K hp.pos)]
 set mv:=((1+ 2* (K % p)) % p* (s2+ p - (((r* r) % p)* ((1+ 2* (K % p)) % p)) % p)) % p
 have hmv_lt:mv< p:=Nat.mod_lt _ hp.pos
 have hr_sq:((r:ZMod p)) ^ 2= ((v:ZMod p)* (inv2Pow p q:ZMod p)) ^ 2:=by
  have hr0_z:(r0:ZMod p)= (v:ZMod p)* (inv2Pow p q:ZMod p):=by
   dsimp[r0];simp[ZMod.natCast_mod]
  have hr0_lt:r0< p:=Nat.mod_lt _ hp.pos
  dsimp[r]
  rcases le_total r0 (p - r0) with hle' | hle'
  ·rw[min_eq_left hle',hr0_z]
  ·rw[min_eq_right hle',Nat.cast_sub (by omega:r0≤ p),ZMod.natCast_self,zero_sub,neg_sq,hr0_z]
 have hia:=inv2Pow_mul hp hne2 q
 have hmv_eq:(mv:ZMod p)= (inv2Pow p q:ZMod p) ^ 2* (m:ZMod p):=by
  have hsub:(((r* r) % p)* ((1+ 2* (K % p)) % p)) % p≤ s2+ p:=by
   have:=Nat.mod_lt (((r* r) % p)* ((1+ 2* (K % p)) % p)) hp.pos;omega
  have hu_z:(((1+ 2* (K % p)) % p:ℕ):ZMod p)= (u:ZMod p):=by
   rw[hu,ZMod.natCast_mod];push_cast;simp[ZMod.natCast_mod]
  dsimp only[mv]
  rw[ZMod.natCast_mod,Nat.cast_mul,hu_z,Nat.cast_sub hsub,Nat.cast_add,ZMod.natCast_self,
    add_zero,ZMod.natCast_mod,Nat.cast_mul,hu_z,ZMod.natCast_mod,Nat.cast_mul,← sq,hr_sq]
  rw[hm,Nat.cast_mul,Nat.cast_sub hle]
  push_cast
  calc(u:ZMod p)* ((s2:ZMod p) - ((v:ZMod p)* (inv2Pow p q:ZMod p)) ^ 2* (u:ZMod p))
      = (u:ZMod p)* ((s2:ZMod p)* ((2:ZMod p) ^ q* (inv2Pow p q:ZMod p)) ^ 2 -
          ((v:ZMod p)* (inv2Pow p q:ZMod p)) ^ 2* (u:ZMod p)):=by rw[hia,one_pow,mul_one]
    _= (inv2Pow p q:ZMod p) ^ 2* ((u:ZMod p)* ((s2:ZMod p)* ((2:ZMod p) ^ q) ^ 2 -
          (u:ZMod p)* ((v:ZMod p)* (v:ZMod p)))):=by ring
 exact isTerm_mul_sq_surv hmem hsq ht (inv2Pow p q:ZMod p) (inv2Pow_ne_zero hp hne2 q) hmv_lt hmv_eq
private theorem scaled_v_bit_true{m p survM s2 q u v K:ℕ}
  (hmem:(p,survM)∈ survTbl33) (hsq:p* p≤ m) (ht:IsTerm m)
  (hle:u* (v* v)≤ s2* (2 ^ q) ^ 2) (hm:m= u* (s2* (2 ^ q) ^ 2 - u* (v* v)))
  (hv:v= 1+ 2* K):
  let r:=((u % p)* ((inv2Pow p q* inv2Pow p q) % p)) % p
  (buildPatVNorm p survM s2 r).testBit (K % p)= true:=by
 obtain⟨hp,hne2,-,-⟩:=survTbl33_valid (p,survM) hmem
 dsimp only at hp hne2
 have:Fact p.Prime:=⟨hp⟩
 dsimp only
 set r:=((u % p)* ((inv2Pow p q* inv2Pow p q) % p)) % p
 rw[(buildPatVNorm_spec p survM s2 r).2 (K % p) (Nat.mod_lt K hp.pos)]
 set mv:=(r* (s2+ p - (r* (((1+ 2* (K % p)) % p* ((1+ 2* (K % p)) % p)) % p)) % p)) % p
 have hmv_lt:mv< p:=Nat.mod_lt _ hp.pos
 have hr_z:(r:ZMod p)= (u:ZMod p)* (inv2Pow p q:ZMod p) ^ 2:=by
  dsimp[r];simp[ZMod.natCast_mod,sq]
 have hia:=inv2Pow_mul hp hne2 q
 have hmv_eq:(mv:ZMod p)= ((inv2Pow p q:ZMod p) ^ 2) ^ 2* (m:ZMod p):=by
  have hsub:(r* (((1+ 2* (K % p)) % p* ((1+ 2* (K % p)) % p)) % p)) % p≤ s2+ p:=by
   have:=Nat.mod_lt (r* (((1+ 2* (K % p)) % p* ((1+ 2* (K % p)) % p)) % p)) hp.pos;omega
  have hv_z:(((1+ 2* (K % p)) % p:ℕ):ZMod p)= (v:ZMod p):=by
   rw[hv,ZMod.natCast_mod];push_cast;simp[ZMod.natCast_mod]
  dsimp only[mv]
  rw[ZMod.natCast_mod,Nat.cast_mul,hr_z,Nat.cast_sub hsub,Nat.cast_add,ZMod.natCast_self,
    add_zero,ZMod.natCast_mod,Nat.cast_mul,hr_z,ZMod.natCast_mod,Nat.cast_mul,hv_z]
  rw[hm,Nat.cast_mul,Nat.cast_sub hle]
  push_cast
  calc(u:ZMod p)* (inv2Pow p q:ZMod p) ^ 2*
        ((s2:ZMod p) - (u:ZMod p)* (inv2Pow p q:ZMod p) ^ 2* ((v:ZMod p)* (v:ZMod p)))
      = (u:ZMod p)* (inv2Pow p q:ZMod p) ^ 2*
        ((s2:ZMod p)* ((2:ZMod p) ^ q* (inv2Pow p q:ZMod p)) ^ 2 -
          (u:ZMod p)* (inv2Pow p q:ZMod p) ^ 2* ((v:ZMod p)* (v:ZMod p))):=by
            rw[hia,one_pow,mul_one]
    _= ((inv2Pow p q:ZMod p) ^ 2) ^ 2* ((u:ZMod p)* ((s2:ZMod p)* ((2:ZMod p) ^ q) ^ 2 -
          (u:ZMod p)* ((v:ZMod p)* (v:ZMod p)))):=by ring
 exact isTerm_mul_sq_surv hmem hsq ht ((inv2Pow p q:ZMod p) ^ 2)
  (pow_ne_zero 2 (inv2Pow_ne_zero hp hne2 q)) hmv_lt hmv_eq
private theorem applyTlist_bit{koff k:ℕ}:
  ∀(L:List (ℕ×ℕ)) (mask:ℕ),
   (∀pm∈ L,(pm.2>>> (koff % pm.1)).testBit k= true) →
   mask.testBit k= true →
   (applyTlist koff L mask).testBit k= true:=by
 intro L
 induction L with
 | nil=>
  intro mask _ hbit
  cases mask with
  | zero=> simp at hbit
  | succ _=> simpa[applyTlist] using hbit
 | cons hd rest ih=>
  intro mask hL hbit
  cases mask with
  | zero=> simp at hbit
  | succ n=>
   obtain⟨p,tm⟩:=hd
   simp only[applyTlist]
   apply ih
   ·exact fun pm hpm=> hL pm (by simp[hpm])
   ·rw[Nat.testBit_and,hbit,hL (p,tm) (by simp)];rfl
private theorem applyLazyU_bit{v koff k:ℕ}:
  ∀(L:List (ℕ×ℕ×ℕ×BTree)) (mask:ℕ),
   (∀x∈ L,
    let (p,invA,d,tree):=x
    let r0:=((v % p)* invA) % p
    let r:=min r0 (p - r0)
    ((btreeGet d r tree)>>> (koff % p)).testBit k= true) →
   mask.testBit k= true →
   (applyLazyU v koff L mask).testBit k= true:=by
 intro L
 induction L with
 | nil=>
  intro mask _ hbit
  cases mask with
  | zero=> simp at hbit
  | succ _=> simpa[applyLazyU] using hbit
 | cons hd rest ih=>
  intro mask hL hbit
  cases mask with
  | zero=> simp at hbit
  | succ n=>
   obtain⟨p,invA,d,tree⟩:=hd
   simp only[applyLazyU]
   apply ih
   ·exact fun x hx=> hL x (by simp[hx])
   ·rw[Nat.testBit_and,hbit,hL (p,invA,d,tree) (by simp)];rfl
private theorem applyLazyV_bit{u off k:ℕ}:
  ∀(L:List (ℕ×ℕ×ℕ×BTree)) (mask:ℕ),
   (∀x∈ L,
    let (p,invA2,d,tree):=x
    let r:=((u % p)* invA2) % p
    r≠ 0 → ((btreeGet d r tree)>>> (off % p)).testBit k= true) →
   mask.testBit k= true →
   (applyLazyV u off L mask).testBit k= true:=by
 intro L
 induction L with
 | nil=>
  intro mask _ hbit
  cases mask with
  | zero=> simp at hbit
  | succ _=> simpa[applyLazyV] using hbit
 | cons hd rest ih=>
  intro mask hL hbit
  cases mask with
  | zero=> simp at hbit
  | succ n=>
   obtain⟨p,invA2,d,tree⟩:=hd
   simp only[applyLazyV]
   split_ifs with hr0
   ·exact ih (n+ 1) (fun x hx=> hL x (by simp[hx])) hbit
   ·apply ih
    ·exact fun x hx=> hL x (by simp[hx])
    ·have hne:((u % p)* invA2) % p≠ 0:=by
      intro h0;exact hr0 (beq_iff_eq.mpr h0)
     rw[Nat.testBit_and,hbit,hL (p,invA2,d,tree) (by simp) hne];rfl
private theorem checkIntervalU_sound{rows:List (ℕ×ℕ×ℕ×List ℕ)} {remTbl:List (ℕ×ℕ)}
  {s2 q v u_lo k0 cnt k m:ℕ}
  (hrows:checkPatRowsU s2 rows= true)
  (hm_lo:7392< m) (hk:k< cnt) (hu_lo:u_lo= 1+ 2* k0)
  (hle:(u_lo+ 2* k)* (v* v)≤ s2* (2 ^ q) ^ 2)
  (hm:m= (u_lo+ 2* k)* (s2* (2 ^ q) ^ 2 - (u_lo+ 2* k)* (v* v)))
  (ht:IsTerm m)
  (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m)
  (hchk:checkIntervalU
   ((tiledTrees rows).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
   remTbl (s2* (2 ^ q) ^ 2) v u_lo k0 cnt= true):False:=by
 set invList:=(tiledTrees rows).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree)
 have htree_ok:∀off i:ℕ,i< 4096 → off+ i= k →
   ∀x∈ invList,
    let (p,invA,d,tree):=x
    let r0:=((v % p)* invA) % p
    let r:=min r0 (p - r0)
    ((btreeGet d r tree)>>> ((k0+ off) % p)).testBit i= true:=by
  intro off i hi hoff x hx
  obtain⟨⟨p0,d0,tree⟩,hmem_t,rfl⟩:=List.mem_map.mp hx
  obtain⟨⟨p,survM,d,pats⟩,hmem_r,heq_t⟩:=List.mem_map.mp hmem_t
  injection heq_t with hp_eq hrest_eq
  injection hrest_eq with hd_eq htree_eq
  subst hp_eq hd_eq htree_eq
  have hrow:=List.all_eq_true.mp hrows (p,survM,d,pats) hmem_r
  simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true]at hrow
  obtain⟨⟨⟨⟨hp59,⟨⟨p1,s1⟩,hmem33',heq_ps⟩⟩,hplen⟩,hpowd⟩,hpatok⟩:=hrow
  obtain⟨rfl,rfl⟩:=heq_ps
  have hmem33:(p1,s1)∈ survTbl33:=hmem33'
  obtain⟨hp,hne2,_,_⟩:=survTbl33_valid (p1,s1) hmem33
  dsimp only at hp hne2
  have hodd:p1 % 2= 1:=Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  have hsq:p1* p1≤ m:=by nlinarith
  set r0:=((v % p1)* inv2Pow p1 q) % p1
  set r:=min r0 (p1 - r0)
  have hr0_lt:r0< p1:=Nat.mod_lt _ hp.pos
  have hr_lt:r< (p1+ 1)/ 2:=by dsimp[r];omega
  have hr_d:r< 2 ^ d:=lt_of_lt_of_le hr_lt hpowd
  dsimp only
  rw[btreeGet_btreeBuild _ d 0 1 r hr_d,zero_add,one_mul]
  have hget:pats.getD r 0= buildPatUNorm p1 s1 s2 r:=by
   have:=checkPatListU_sound p1 s1 s2 pats 0 hpatok r (by omega)
   simpa using this
  rw[hget,Nat.testBit_shiftRight]
  have hpat_lt:=(buildPatUNorm_spec p1 s1 s2 r).1
  have hidx_lt:(k0+ off) % p1+ i< 4096+ p1:=by have:=Nat.mod_lt (k0+ off) hp.pos;omega
  have hw13:4096+ p1≤ p1* 2 ^ 13:=by have:=hp.two_le;omega
  rw[tileMask_testBit p1 _ (4096+ p1) hp.pos hpat_lt hw13 _ hidx_lt]
  have hmod:((k0+ off) % p1+ i) % p1= (k0+ k) % p1:=by
   rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod,add_assoc,hoff]
  rw[hmod]
  exact scaled_u_bit_true hmem33 hsq ht hle hm (by omega)
 unfold checkIntervalU at hchk
 by_cases hW:cnt≤ 4096
 ·rw[if_pos hW]at hchk
  dsimp only at hchk
  have hinit:((1<<< cnt) - 1).testBit k= true:=by
   rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hk
  have hm1_bit:(applyLazyU v k0 invList ((1<<< cnt) - 1)).testBit k= true:=
   applyLazyU_bit invList _ (by simpa using htree_ok 0 k (by omega) (by omega)) hinit
  by_cases hm0:(applyLazyU v k0 invList ((1<<< cnt) - 1)== 0)= true
  ·have h0:applyLazyU v k0 invList ((1<<< cnt) - 1)= 0:=beq_iff_eq.mp hm0
   rw[h0]at hm1_bit;simp at hm1_bit
  ·rw[if_neg hm0]at hchk
   exact checkBitsU_sound ht hrem 12 0 _ k (by omega) hm1_bit (by simpa using hle) (by simpa using hm) hchk
 ·rw[if_neg hW]at hchk
  dsimp only at hchk
  set tlist:=invList.map fun(p,invA,d,tree)=>
   let r0:=((v % p)* invA) % p
   let r:=min r0 (p - r0)
   (p,btreeGet d r tree)
  have hgo:∀fuel off,off≤ k → k< off+ 4096* fuel →
    checkSlicesUGo tlist remTbl (s2* (2 ^ q) ^ 2) (v* v) u_lo k0 cnt fuel off= true → False:=by
   intro fuel
   induction fuel with
   | zero=> intro off h1 h2 _;omega
   | succ f ih=>
    intro off hge hlt hrun
    simp only[checkSlicesUGo]at hrun
    by_cases hdone:cnt≤ off
    ·omega
    ·rw[if_neg hdone]at hrun
     by_cases hm0:(applyTlist (k0+ off) tlist ((1<<< min 4096 (cnt - off)) - 1)== 0)= true
     ·rw[if_pos hm0]at hrun
      by_cases hcur:k< off+ 4096
      ·let i:=k - off
       have hi:i< min 4096 (cnt - off):=by dsimp[i];omega
       have hinit:((1<<< min 4096 (cnt - off)) - 1).testBit i= true:=by
        rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
       have htlist_ok:∀pm∈ tlist,(pm.2>>> ((k0+ off) % pm.1)).testBit i= true:=by
        intro pm hpm
        obtain⟨⟨p,invA,d,tree⟩,hx,rfl⟩:=List.mem_map.mp hpm
        exact htree_ok off i (by omega) (by dsimp[i];omega) (p,invA,d,tree) hx
       have hm1_bit:(applyTlist (k0+ off) tlist ((1<<< min 4096 (cnt - off)) - 1)).testBit i= true:=
        applyTlist_bit tlist _ htlist_ok hinit
       have h0:=beq_iff_eq.mp hm0
       rw[h0]at hm1_bit;simp at hm1_bit
      ·exact ih (off+ 4096) (by omega) (by omega) hrun
     ·rw[if_neg hm0]at hrun
      by_cases hbits:checkBitsU remTbl (s2* (2 ^ q) ^ 2) (v* v) (u_lo+ 2* off) 12 0
        (applyTlist (k0+ off) tlist ((1<<< min 4096 (cnt - off)) - 1))= true
      ·rw[if_pos hbits]at hrun
       by_cases hcur:k< off+ 4096
       ·let i:=k - off
        have hi:i< min 4096 (cnt - off):=by dsimp[i];omega
        have hinit:((1<<< min 4096 (cnt - off)) - 1).testBit i= true:=by
         rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
        have htlist_ok:∀pm∈ tlist,(pm.2>>> ((k0+ off) % pm.1)).testBit i= true:=by
         intro pm hpm
         obtain⟨⟨p,invA,d,tree⟩,hx,rfl⟩:=List.mem_map.mp hpm
         exact htree_ok off i (by omega) (by dsimp[i];omega) (p,invA,d,tree) hx
        have hm1_bit:(applyTlist (k0+ off) tlist ((1<<< min 4096 (cnt - off)) - 1)).testBit i= true:=
         applyTlist_bit tlist _ htlist_ok hinit
        have heq:u_lo+ 2* off+ 2* (0+ i)= u_lo+ 2* k:=by dsimp[i];omega
        exact checkBitsU_sound ht hrem 12 0 _ i (by omega) hm1_bit
         (heq.symm▸ hle) (heq.symm▸ hm) hbits
       ·exact ih (off+ 4096) (by omega) (by omega) hrun
      ·rw[if_neg hbits]at hrun;simp at hrun
  exact hgo (cnt/ 4096+ 1) 0 (Nat.zero_le k) (by omega) hchk
private theorem checkIntervalV_sound{rows:List (ℕ×ℕ×ℕ×List ℕ)} {remTbl:List (ℕ×ℕ)}
  {s2 q u cnt k m:ℕ}
  (hrows:checkPatRowsV s2 rows= true)
  (hm_lo:7392< m) (hk:k< cnt)
  (hle:u* ((1+ 2* k)* (1+ 2* k))≤ s2* (2 ^ q) ^ 2)
  (hm:m= u* (s2* (2 ^ q) ^ 2 - u* ((1+ 2* k)* (1+ 2* k))))
  (ht:IsTerm m)
  (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m)
  (hchk:checkIntervalV
   ((tiledTrees rows).map fun(p,d,tree)=>
    let ia:=inv2Pow p q
    (p,(ia* ia) % p,d,tree))
   remTbl (s2* (2 ^ q) ^ 2) u cnt= true):False:=by
 set invList:=(tiledTrees rows).map fun(p,d,tree)=>
  let ia:=inv2Pow p q
  (p,(ia* ia) % p,d,tree)
 have htree_ok:∀off i:ℕ,i< 4096 → off+ i= k →
   ∀x∈ invList,
    let (p,invA2,d,tree):=x
    let r:=((u % p)* invA2) % p
    r≠ 0 → ((btreeGet d r tree)>>> (off % p)).testBit i= true:=by
  intro off i hi hoff x hx
  obtain⟨⟨p0,d0,tree⟩,hmem_t,rfl⟩:=List.mem_map.mp hx
  obtain⟨⟨p,survM,d,pats⟩,hmem_r,heq_t⟩:=List.mem_map.mp hmem_t
  injection heq_t with hp_eq hrest_eq
  injection hrest_eq with hd_eq htree_eq
  subst hp_eq hd_eq htree_eq
  have hrow:=List.all_eq_true.mp hrows (p,survM,d,pats) hmem_r
  simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true]at hrow
  obtain⟨⟨⟨⟨hp59,⟨⟨p1,s1⟩,hmem33',heq_ps⟩⟩,hplen⟩,hpowd⟩,hpatok⟩:=hrow
  obtain⟨rfl,rfl⟩:=heq_ps
  have hmem33:(p1,s1)∈ survTbl33:=hmem33'
  obtain⟨hp,_,_,_⟩:=survTbl33_valid (p1,s1) hmem33
  dsimp only at hp
  have hsq:p1* p1≤ m:=by nlinarith
  intro _
  set r:=((u % p1)* ((inv2Pow p1 q* inv2Pow p1 q) % p1)) % p1
  have hr_lt:r< p1:=Nat.mod_lt _ hp.pos
  have hr_d:r< 2 ^ d:=lt_of_lt_of_le hr_lt hpowd
  dsimp only
  rw[btreeGet_btreeBuild _ d 0 1 r hr_d,zero_add,one_mul]
  have hget:pats.getD r 0= buildPatVNorm p1 s1 s2 r:=by
   have:=checkPatListV_sound p1 s1 s2 pats 0 hpatok r (by omega)
   simpa using this
  rw[hget,Nat.testBit_shiftRight]
  have hpat_lt:=(buildPatVNorm_spec p1 s1 s2 r).1
  have hidx_lt:off % p1+ i< 4096+ p1:=by have:=Nat.mod_lt off hp.pos;omega
  have hw13:4096+ p1≤ p1* 2 ^ 13:=by have:=hp.two_le;omega
  rw[tileMask_testBit p1 _ (4096+ p1) hp.pos hpat_lt hw13 _ hidx_lt]
  have hmod:(off % p1+ i) % p1= k % p1:=by
   rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod,hoff]
  rw[hmod]
  exact scaled_v_bit_true hmem33 hsq ht hle hm rfl
 unfold checkIntervalV at hchk
 by_cases hW:cnt≤ 4096
 ·rw[if_pos hW]at hchk
  dsimp only at hchk
  have hinit:((1<<< cnt) - 1).testBit k= true:=by
   rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hk
  have hm1_bit:(applyLazyV u 0 invList ((1<<< cnt) - 1)).testBit k= true:=
   applyLazyV_bit invList _ (by simpa using htree_ok 0 k (by omega) (by omega)) hinit
  by_cases hm0:(applyLazyV u 0 invList ((1<<< cnt) - 1)== 0)= true
  ·have h0:applyLazyV u 0 invList ((1<<< cnt) - 1)= 0:=beq_iff_eq.mp hm0
   rw[h0]at hm1_bit;simp at hm1_bit
  ·rw[if_neg hm0]at hchk
   exact checkBitsV_sound ht hrem 12 0 _ k (by omega) hm1_bit (by simpa using hle) (by simpa using hm) hchk
 ·rw[if_neg hW]at hchk
  dsimp only at hchk
  set tlist:=invList.filterMap fun(p,invA2,d,tree)=>
   let r:=((u % p)* invA2) % p
   if r== 0 then none else some (p,btreeGet d r tree)
  have hgo:∀fuel off,off≤ k → k< off+ 4096* fuel →
    checkSlicesVGo tlist remTbl (s2* (2 ^ q) ^ 2) u cnt fuel off= true → False:=by
   intro fuel
   induction fuel with
   | zero=> intro off h1 h2 _;omega
   | succ f ih=>
    intro off hge hlt hrun
    simp only[checkSlicesVGo]at hrun
    by_cases hdone:cnt≤ off
    ·omega
    ·rw[if_neg hdone]at hrun
     by_cases hm0:(applyTlist off tlist ((1<<< min 4096 (cnt - off)) - 1)== 0)= true
     ·rw[if_pos hm0]at hrun
      by_cases hcur:k< off+ 4096
      ·let i:=k - off
       have hi:i< min 4096 (cnt - off):=by dsimp[i];omega
       have hinit:((1<<< min 4096 (cnt - off)) - 1).testBit i= true:=by
        rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
       have htlist_ok:∀pm∈ tlist,(pm.2>>> (off % pm.1)).testBit i= true:=by
        intro pm hpm
        obtain⟨⟨p,invA2,d,tree⟩,hx,hsome⟩:=List.mem_filterMap.mp hpm
        dsimp only at hsome
        by_cases hr0:(((u % p)* invA2) % p== 0)= true
        ·rw[if_pos hr0]at hsome;simp at hsome
        ·rw[if_neg hr0]at hsome
         injection hsome with hpm_eq
         subst hpm_eq
         have hne:((u % p)* invA2) % p≠ 0:=fun h0=> hr0 (beq_iff_eq.mpr h0)
         exact htree_ok off i (by omega) (by dsimp[i];omega) (p,invA2,d,tree) hx hne
       have hm1_bit:(applyTlist off tlist ((1<<< min 4096 (cnt - off)) - 1)).testBit i= true:=
        applyTlist_bit tlist _ htlist_ok hinit
       have h0:=beq_iff_eq.mp hm0
       rw[h0]at hm1_bit;simp at hm1_bit
      ·exact ih (off+ 4096) (by omega) (by omega) hrun
     ·rw[if_neg hm0]at hrun
      by_cases hbits:checkBitsV remTbl (s2* (2 ^ q) ^ 2) u (1+ 2* off) 12 0
        (applyTlist off tlist ((1<<< min 4096 (cnt - off)) - 1))= true
      ·rw[if_pos hbits]at hrun
       by_cases hcur:k< off+ 4096
       ·let i:=k - off
        have hi:i< min 4096 (cnt - off):=by dsimp[i];omega
        have hinit:((1<<< min 4096 (cnt - off)) - 1).testBit i= true:=by
         rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
        have htlist_ok:∀pm∈ tlist,(pm.2>>> (off % pm.1)).testBit i= true:=by
         intro pm hpm
         obtain⟨⟨p,invA2,d,tree⟩,hx,hsome⟩:=List.mem_filterMap.mp hpm
         dsimp only at hsome
         by_cases hr0:(((u % p)* invA2) % p== 0)= true
         ·rw[if_pos hr0]at hsome;simp at hsome
         ·rw[if_neg hr0]at hsome
          injection hsome with hpm_eq
          subst hpm_eq
          have hne:((u % p)* invA2) % p≠ 0:=fun h0=> hr0 (beq_iff_eq.mpr h0)
          exact htree_ok off i (by omega) (by dsimp[i];omega) (p,invA2,d,tree) hx hne
        have hm1_bit:(applyTlist off tlist ((1<<< min 4096 (cnt - off)) - 1)).testBit i= true:=
         applyTlist_bit tlist _ htlist_ok hinit
        have heq:1+ 2* off+ 2* (0+ i)= 1+ 2* k:=by dsimp[i];omega
        exact checkBitsV_sound ht hrem 12 0 _ i (by omega) hm1_bit
         (heq.symm▸ hle) (heq.symm▸ hm) hbits
       ·exact ih (off+ 4096) (by omega) (by omega) hrun
      ·rw[if_neg hbits]at hrun;simp at hrun
  exact hgo (cnt/ 4096+ 1) 0 (Nat.zero_le k) (by omega) hchk
private theorem loopV_sound{rows:List (ℕ×ℕ×ℕ×List ℕ)} {remTbl:List (ℕ×ℕ)}
  {s2 q A u_lo k0 u_hi u v m:ℕ}
  (hrows:checkPatRowsU s2 rows= true) (hm_lo:7392< m)
  (hu_odd:u % 2= 1) (hv_odd:v % 2= 1) (hulo:u_lo= 1+ 2* k0)
  (hu_lo:u_lo≤ u) (hu_hi:u≤ u_hi) (huv:u* v≤ A)
  (hle:u* (v* v)≤ s2* (2 ^ q) ^ 2)
  (hm:m= u* (s2* (2 ^ q) ^ 2 - u* (v* v))) (ht:IsTerm m)
  (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m):
  ∀fuel v0,v0 % 2= 1 → v0≤ v → v< v0+ 2* fuel →
   loopV ((tiledTrees rows).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
    remTbl A (s2* (2 ^ q) ^ 2) u_lo k0 u_hi fuel v0= true → False:=by
 intro fuel
 induction fuel with
 | zero=> intro v0 _ h1 h2 _;omega
 | succ f ih=>
  intro v0 hv0_odd hge hlt hrun
  simp only[loopV]at hrun
  set uh0:=min u_hi (A/ v0)
  set uh:=if uh0== 0 then 0 else if uh0 % 2== 0 then uh0 - 1 else uh0
  set ok:=if uh< u_lo then true else
   checkIntervalU ((tiledTrees rows).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
    remTbl (s2* (2 ^ q) ^ 2) v0 u_lo k0 ((uh - u_lo)/ 2+ 1)
  have ⟨hok,hnext⟩:ok= true∧
    loopV ((tiledTrees rows).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
     remTbl A (s2* (2 ^ q) ^ 2) u_lo k0 u_hi f (v0+ 2)= true:=by
   cases ho:ok<;> simp[ho]at hrun
   exact⟨rfl,hrun⟩
  by_cases heq:v= v0
  ·subst heq
   have huv_le:u≤ A/ v:=(Nat.le_div_iff_mul_le (by omega)).mpr huv
   have huh0:u≤ uh0:=le_min hu_hi huv_le
   have huh_ge:u≤ uh:=by
    dsimp[uh]
    by_cases h0:(uh0== 0)= true
    ·have:=beq_iff_eq.mp h0;omega
    ·rw[if_neg h0]
     by_cases he:(uh0 % 2== 0)= true
     ·rw[if_pos he];have:=beq_iff_eq.mp he;omega
     ·rw[if_neg he];omega
   have hnot_lt:¬uh< u_lo:=by omega
   dsimp only[ok]at hok
   rw[if_neg hnot_lt]at hok
   let k:=(u - u_lo)/ 2
   have hk:k< (uh - u_lo)/ 2+ 1:=by dsimp[k];omega
   have hu_eq:u_lo+ 2* k= u:=by dsimp[k];omega
   exact checkIntervalU_sound hrows hm_lo hk hulo (hu_eq.symm▸ hle) (hu_eq.symm▸ hm) ht hrem hok
  ·exact ih (v0+ 2) (by omega) (by omega) (by omega) hnext
private theorem loopU_sound{rows:List (ℕ×ℕ×ℕ×List ℕ)} {remTbl:List (ℕ×ℕ)}
  {s2 q A u v m:ℕ}
  (hrows:checkPatRowsV s2 rows= true) (hm_lo:7392< m)
  (hu_odd:u % 2= 1) (hv_odd:v % 2= 1) (huv:u* v≤ A)
  (hle:u* (v* v)≤ s2* (2 ^ q) ^ 2)
  (hm:m= u* (s2* (2 ^ q) ^ 2 - u* (v* v))) (ht:IsTerm m)
  (hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m):
  ∀fuel u0,u0 % 2= 1 → u0≤ u → u< u0+ 2* fuel →
   loopU ((tiledTrees rows).map fun(p,d,tree)=>
    let ia:=inv2Pow p q;(p,(ia* ia) % p,d,tree))
    remTbl A (s2* (2 ^ q) ^ 2) fuel u0= true → False:=by
 intro fuel
 induction fuel with
 | zero=> intro u0 _ h1 h2 _;omega
 | succ f ih=>
  intro u0 hu0_odd hge hlt hrun
  simp only[loopU]at hrun
  set vh0:=A/ u0
  set vh:=if vh0== 0 then 0 else if vh0 % 2== 0 then vh0 - 1 else vh0
  set ok:=if vh== 0 then true else
   checkIntervalV ((tiledTrees rows).map fun(p,d,tree)=>
    let ia:=inv2Pow p q;(p,(ia* ia) % p,d,tree))
    remTbl (s2* (2 ^ q) ^ 2) u0 ((vh+ 1)/ 2)
  have ⟨hok,hnext⟩:ok= true∧
    loopU ((tiledTrees rows).map fun(p,d,tree)=>
     let ia:=inv2Pow p q;(p,(ia* ia) % p,d,tree))
     remTbl A (s2* (2 ^ q) ^ 2) f (u0+ 2)= true:=by
   cases ho:ok<;> simp[ho]at hrun
   exact⟨rfl,hrun⟩
  by_cases heq:u= u0
  ·subst heq
   have hv_le:v≤ A/ u:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rw[mul_comm];exact huv)
   have hvh_ge:v≤ vh:=by
    dsimp[vh]
    by_cases h0:(vh0== 0)= true
    ·have:=beq_iff_eq.mp h0;omega
    ·rw[if_neg h0]
     by_cases he:(vh0 % 2== 0)= true
     ·rw[if_pos he];have:=beq_iff_eq.mp he;omega
     ·rw[if_neg he];omega
   have hvh0:¬(vh== 0)= true:=by
    intro h0;have:=beq_iff_eq.mp h0;omega
   dsimp only[ok]at hok
   rw[if_neg hvh0]at hok
   let k:=(v - 1)/ 2
   have hk:k< (vh+ 1)/ 2:=by dsimp[k];omega
   have hv_eq:1+ 2* k= v:=by dsimp[k];omega
   exact checkIntervalV_sound hrows hm_lo hk (hv_eq.symm▸ hle) (hv_eq.symm▸ hm) ht hrem hok
  ·exact ih (u0+ 2) (by omega) (by omega) (by omega) hnext
theorem param_mod7_of_dyadic{m j t u v:ℕ}
  (hlo:7392< m) (hhi:m≤ 86000000000000)
  (hjlo:6≤ j) (hjhi:j≤ 23) (htj:t≤ j)
  (hu_odd:Odd u) (hv_odd:Odd v)
  (hA2_le:(2 ^ j) ^ 2≤ m) (hm_lt:m< 4* (2 ^ j) ^ 2)
  (huv:u* v≤ 2 ^ j) (hrel:m+ (u* v) ^ 2= 4* 2 ^ j* 2 ^ t* u)
  (ht:IsTerm m):False:=by
 have hu_mod:u % 2= 1:=Nat.odd_iff.mp hu_odd
 have hv_mod:v % 2= 1:=Nat.odd_iff.mp hv_odd
 have hu_pos:0< u:=by omega
 have hv_pos:0< v:=by omega
 have hcov_jt:checkCoverJT j t= true:=by
  have h1:=List.all_eq_true.mp cover_all_ok (j - 6) (List.mem_range.mpr (by omega))
  have heq:6+ (j - 6)= j:=by omega
  rw[heq]at h1
  exact List.all_eq_true.mp h1 t (List.mem_range.mpr (by omega))
 have hA_eq:1<<< j= 2 ^ j:=by rw[Nat.shiftLeft_eq,one_mul]
 have hT_eq:1<<< t= 2 ^ t:=by rw[Nat.shiftLeft_eq,one_mul]
 set A:=2 ^ j
 set lo_m:=max 7393 (A* A)
 set hi_m:=min (4* A* A - 1) 86000000000000
 have hA2_sq:A ^ 2= A* A:=by ring
 rw[hA2_sq]at hA2_le hm_lt
 have h4A_eq:4* (A* A)= 4* A* A:=by ring
 rw[h4A_eq]at hm_lt
 have hlo_le_m:lo_m≤ m:=max_le (by omega) hA2_le
 have hm_le_hi:m≤ hi_m:=le_min (by omega) hhi
 have hnot_hi_lt:¬hi_m< lo_m:=not_lt.mpr (hlo_le_m.trans hm_le_hi)
 set S:=4* A* 2 ^ t
 have hS_pos:0< S:=by dsimp[S,A];positivity
 have hulo_lt:lo_m/ S< u:=by
  rw[Nat.div_lt_iff_lt_mul hS_pos]
  have huv_pos:0< (u* v) ^ 2:=by positivity
  nlinarith
 have huhi_le:u≤ (A* A+ hi_m)/ S:=by
  rw[Nat.le_div_iff_mul_le hS_pos,mul_comm u]
  have hsq_uv:(u* v) ^ 2≤ A* A:=by rw[sq];exact Nat.mul_le_mul huv huv
  nlinarith
 set rlo:=lo_m/ S+ 1
 set u_lo:=if rlo % 2== 0 then rlo+ 1 else rlo
 set rhi:=(A* A+ hi_m)/ S
 set u_hi:=if rhi== 0 then 0 else if rhi % 2== 0 then rhi - 1 else rhi
 have hulo_odd:u_lo % 2= 1:=by
  dsimp[u_lo]
  by_cases h:(rlo % 2== 0)= true
  ·rw[if_pos h];have:=beq_iff_eq.mp h;omega
  ·rw[if_neg h];have:rlo % 2≠ 0:=fun h0=> h (beq_iff_eq.mpr h0);omega
 have hu_ge_lo:u_lo≤ u:=by
  dsimp[u_lo,rlo]
  by_cases h:((lo_m/ S+ 1) % 2== 0)= true
  ·rw[if_pos h];have:=beq_iff_eq.mp h;omega
  ·rw[if_neg h];omega
 have hu_le_hi:u≤ u_hi:=by
  dsimp[u_hi,rhi]
  by_cases h0:((A* A+ hi_m)/ S== 0)= true
  ·have:=beq_iff_eq.mp h0;omega
  ·rw[if_neg h0]
   by_cases he:((A* A+ hi_m)/ S % 2== 0)= true
   ·rw[if_pos he];have:=beq_iff_eq.mp he;omega
   ·rw[if_neg he];omega
 have hnot_uhi:¬u_hi< u_lo:=by omega
 set rv:=A/ u_lo
 set v_max:=if rv== 0 then 0 else if rv % 2== 0 then rv - 1 else rv
 have hv_le_rv:v≤ rv:=by
  dsimp[rv]
  have:u_lo* v≤ A:=(Nat.mul_le_mul_right v hu_ge_lo).trans huv
  exact(Nat.le_div_iff_mul_le (by omega)).mpr (by rw[mul_comm];exact this)
 have hv_le_max:v≤ v_max:=by
  dsimp[v_max]
  by_cases h0:(rv== 0)= true
  ·have:=beq_iff_eq.mp h0;omega
  ·rw[if_neg h0]
   by_cases he:(rv % 2== 0)= true
   ·rw[if_pos he];have:=beq_iff_eq.mp he;omega
   ·rw[if_neg he];omega
 have hvmax_ne:¬(v_max== 0)= true:=by
  intro h0;have:=beq_iff_eq.mp h0;omega
 set q:=(j+ t+ 2)/ 2
 set s:=(j+ t+ 2) % 2
 dsimp only[checkCoverJT]at hcov_jt
 rw[hA_eq,hT_eq]at hcov_jt
 change(if hi_m< lo_m then true else if u_hi< u_lo then true else if (v_max== 0) then true else
  if (v_max+ 1)/ 2≤ (u_hi - u_lo)/ 2+ 1 then
   coversRange j t (if s== 0 then allV0 else allV1) 16 1 ((v_max+ 1)/ 2)
  else
   coversRange j t (if s== 0 then allU0 else allU1) 16 u_lo ((u_hi - u_lo)/ 2+ 1))= true at hcov_jt
 rw[if_neg hnot_hi_lt,if_neg hnot_uhi,if_neg hvmax_ne]at hcov_jt
 have hS_pow:S= (1+ s)* (2 ^ q) ^ 2:=by
  have h1:S= 2 ^ (j+ t+ 2):=by
   dsimp[S,A]
   rw[show(4:ℕ)= 2 ^ 2 by decide,← pow_add,← pow_add]
   congr 1;omega
  have h2:j+ t+ 2= s+ 2* q:=by dsimp[q,s];omega
  have hs2:2 ^ s= 1+ s:=by
   have:s< 2:=Nat.mod_lt _ (by decide)
   interval_cases s<;> decide
  rw[h1,h2,pow_add,hs2,mul_comm 2 q,pow_mul]
 have huv2_le:u* (v* v)≤ (1+ s)* (2 ^ q) ^ 2:=by
  rw[← hS_pow]
  have h1:u* (u* (v* v))= (u* v) ^ 2:=by ring
  have h2:u* (u* (v* v))≤ u* S:=by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hu_pos
 have hm_eq:m= u* ((1+ s)* (2 ^ q) ^ 2 - u* (v* v)):=by
  rw[← hS_pow,Nat.mul_sub_left_distrib]
  have h1:u* (u* (v* v))= (u* v) ^ 2:=by ring
  have h2:u* S= m+ (u* v) ^ 2:=by linarith
  omega
 set remTbl:=if j≤ 7 then ([]:List (ℕ×ℕ)) else remTbl17
 have hrem:∀pm∈ remTbl,pm∈ survTbl33∧pm.1* pm.1≤ m:=by
  intro pm hpm
  dsimp[remTbl]at hpm
  split_ifs at hpm with hj7
  ·simp at hpm
  ·have hj8:8≤ j:=by omega
   have hA8:256≤ A:=Nat.pow_le_pow_right (by decide:0< 2) hj8
   have hmem33:=List.mem_of_mem_drop hpm
   have h139:pm.1≤ 139:=(survTbl33_valid pm hmem33).2.2.1
   have hpm_le:pm.1* pm.1≤ 256* 256:=Nat.mul_le_mul (by omega) (by omega)
   have h256_le:256* 256≤ A* A:=Nat.mul_le_mul hA8 hA8
   exact⟨hmem33,le_trans hpm_le (le_trans h256_le hA2_le)⟩
 obtain⟨hV0_ok,hV1_ok,hU0_ok,hU1_ok⟩:=batches_ok
 obtain⟨hpatU0,hpatU1,hpatV0,hpatV1⟩:=patRows_ok
 by_cases hcmp:(v_max+ 1)/ 2≤ (u_hi - u_lo)/ 2+ 1
 ·rw[if_pos hcmp]at hcov_jt
  by_cases hs0:s= 0
  ·have hs0_eq:(s== 0)= true:=beq_iff_eq.mpr hs0
   rw[if_pos hs0_eq]at hcov_jt
   obtain⟨st,cnt,hmem,hst_odd,hst_le,hst_lt⟩:=
    coversRange_sound j t allV0 16 ((v_max+ 1)/ 2) 1 v rfl hv_mod (by omega) (by omega) hcov_jt
   have hseg:=hV0_ok (j,t,st,cnt) hmem
   have hS_eq1:4* A* 2 ^ t= 1* (2 ^ q) ^ 2:=by change S= _;rw[hS_pow,hs0,add_zero]
   have hseg':loopV ((tiledTrees patRowsU0).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
     remTbl A (1* (2 ^ q) ^ 2) u_lo ((u_lo - 1)/ 2) u_hi cnt st= true:=by
    rw[← hS_eq1]
    dsimp only[checkSegV]at hseg
    rwa[hA_eq,hT_eq]at hseg
   have h1q:1+ s= 1:=by omega
   rw[h1q]at huv2_le hm_eq
   exact loopV_sound hpatU0 hlo hu_mod hv_mod (by omega) hu_ge_lo hu_le_hi huv huv2_le hm_eq ht hrem
    cnt st hst_odd hst_le hst_lt hseg'
  ·have hs1:s= 1:=by have:s< 2:=Nat.mod_lt _ (by decide);omega
   have hs1_ne:¬((s== 0)= true):=by rw[beq_iff_eq];omega
   rw[if_neg hs1_ne]at hcov_jt
   obtain⟨st,cnt,hmem,hst_odd,hst_le,hst_lt⟩:=
    coversRange_sound j t allV1 16 ((v_max+ 1)/ 2) 1 v rfl hv_mod (by omega) (by omega) hcov_jt
   have hseg:=hV1_ok (j,t,st,cnt) hmem
   have hS_eq2:4* A* 2 ^ t= 2* (2 ^ q) ^ 2:=by change S= _;rw[hS_pow,hs1]
   have hseg':loopV ((tiledTrees patRowsU1).map fun(p,d,tree)=> (p,inv2Pow p q,d,tree))
     remTbl A (2* (2 ^ q) ^ 2) u_lo ((u_lo - 1)/ 2) u_hi cnt st= true:=by
    rw[← hS_eq2]
    dsimp only[checkSegV]at hseg
    rwa[hA_eq,hT_eq]at hseg
   have h2q:1+ s= 2:=by omega
   rw[h2q]at huv2_le hm_eq
   exact loopV_sound hpatU1 hlo hu_mod hv_mod (by omega) hu_ge_lo hu_le_hi huv huv2_le hm_eq ht hrem
    cnt st hst_odd hst_le hst_lt hseg'
 ·rw[if_neg hcmp]at hcov_jt
  by_cases hs0:s= 0
  ·have hs0_eq:(s== 0)= true:=beq_iff_eq.mpr hs0
   rw[if_pos hs0_eq]at hcov_jt
   obtain⟨st,cnt,hmem,hst_odd,hst_le,hst_lt⟩:=
    coversRange_sound j t allU0 16 ((u_hi - u_lo)/ 2+ 1) u_lo u hulo_odd hu_mod hu_ge_lo (by omega) hcov_jt
   have hseg:=hU0_ok (j,t,st,cnt) hmem
   have hS_eq1:4* A* 2 ^ t= 1* (2 ^ q) ^ 2:=by change S= _;rw[hS_pow,hs0,add_zero]
   have hseg':loopU ((tiledTrees patRowsV0).map fun(p,d,tree)=>
     let ia:=inv2Pow p q;(p,(ia* ia) % p,d,tree))
     remTbl A (1* (2 ^ q) ^ 2) cnt st= true:=by
    rw[← hS_eq1]
    dsimp only[checkSegU]at hseg
    rwa[hA_eq,hT_eq]at hseg
   have h1q:1+ s= 1:=by omega
   rw[h1q]at huv2_le hm_eq
   exact loopU_sound hpatV0 hlo hu_mod hv_mod huv huv2_le hm_eq ht hrem
    cnt st hst_odd hst_le hst_lt hseg'
  ·have hs1:s= 1:=by have:s< 2:=Nat.mod_lt _ (by decide);omega
   have hs1_ne:¬((s== 0)= true):=by rw[beq_iff_eq];omega
   rw[if_neg hs1_ne]at hcov_jt
   obtain⟨st,cnt,hmem,hst_odd,hst_le,hst_lt⟩:=
    coversRange_sound j t allU1 16 ((u_hi - u_lo)/ 2+ 1) u_lo u hulo_odd hu_mod hu_ge_lo (by omega) hcov_jt
   have hseg:=hU1_ok (j,t,st,cnt) hmem
   have hS_eq2:4* A* 2 ^ t= 2* (2 ^ q) ^ 2:=by change S= _;rw[hS_pow,hs1]
   have hseg':loopU ((tiledTrees patRowsV1).map fun(p,d,tree)=>
     let ia:=inv2Pow p q;(p,(ia* ia) % p,d,tree))
     remTbl A (2* (2 ^ q) ^ 2) cnt st= true:=by
    rw[← hS_eq2]
    dsimp only[checkSegU]at hseg
    rwa[hA_eq,hT_eq]at hseg
   have h2q:1+ s= 2:=by omega
   rw[h2q]at huv2_le hm_eq
   exact loopU_sound hpatV1 hlo hu_mod hv_mod huv huv2_le hm_eq ht hrem
    cnt st hst_odd hst_le hst_lt hseg'
end A309129Mod7Sieve
namespace A309129Cutoff
open Finset Real
private def firstOdd15:List ℕ:=
 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
private theorem firstOdd15_valid:
  ∀i:Fin 15,(firstOdd15[i.val]'(by change _< 15;omega)).Prime∧
   2< firstOdd15[i.val]'(by change _< 15;omega):=by
 decide
private theorem firstOdd15_gap:
  ∀i:Fin 14,∀q:ℕ,q.Prime →
   firstOdd15[i.val]'(by change _< 15;omega)< q → firstOdd15[i.val+ 1]'(by change _< 15;omega)≤ q:=by
 have h:∀i:Fin 14,∀q:Fin 54,
   (q:ℕ).Prime → firstOdd15[i.val]'(by change _< 15;omega)< q → firstOdd15[i.val+ 1]'(by change _< 15;omega)≤ q:=by
  decide
 have hle53:∀i:Fin 14,firstOdd15[i.val+ 1]'(by change _< 15;omega)≤ 53:=by decide
 intro i q hq hgt
 by_cases h54:q< 54
 ·exact h i ⟨q,h54⟩ hq hgt
 ·have:=hle53 i
  omega
private theorem sorted_odd_primes_ge:
  ∀(L:List ℕ),(∀p∈ L,p.Prime∧2< p) → L.Pairwise (·< ·) →
   ∀i:ℕ,(hi:i< L.length) → (hi15:i< 15) →
    firstOdd15[i]'hi15≤ L[i]'hi:=by
 intro L hL hpw i
 induction i with
 | zero=>
  intro hi _
  have hmem:L[0]'hi∈ L:=List.getElem_mem hi
  have:=(hL _ hmem).2
  change 3≤ _
  omega
 | succ k ih=>
  intro hi hi15
  have hk:k< L.length:=by omega
  have hk15:k< 15:=by omega
  have hprev:firstOdd15[k]'hk15≤ L[k]'hk:=ih hk hk15
  have hlt:L[k]'hk< L[k+ 1]'hi:=List.pairwise_iff_getElem.mp hpw k (k+ 1) hk hi (by omega)
  have hpr:(L[k+ 1]'hi).Prime:=(hL _ (List.getElem_mem hi)).1
  exact firstOdd15_gap ⟨k,by omega⟩ (L[k+ 1]'hi) hpr (lt_of_le_of_lt hprev hlt)
private theorem pairwise_lt_of_le_nodup:
  ∀{L:List ℕ},L.Pairwise (·≤ ·) → L.Nodup → L.Pairwise (·< ·)
 | [],_,_=> List.Pairwise.nil
 | _::_,hle,hnd=> by
  rw[List.pairwise_cons]at hle ⊢
  rw[List.nodup_cons]at hnd
  exact⟨fun b hb=> lt_of_le_of_ne (hle.1 b hb) (fun he=> hnd.1 (he▸ hb)),
   pairwise_lt_of_le_nodup hle.2 hnd.2⟩
private theorem prod_first_le{m:ℕ}(hsq:Squarefree m) (hodd:m % 2= 1)
  {k:ℕ}(hk15:k≤ 15) (hkr:k≤ m.primeFactors.card):
  (firstOdd15.take k).prod≤ m:=by
 let L:=m.primeFactors.sort (·≤ ·)
 have hlen:L.length= m.primeFactors.card:=Finset.length_sort (·≤ ·)
 have hnodup:L.Nodup:=m.primeFactors.sort_nodup (·≤ ·)
 have hsorted:L.Pairwise (·≤ ·):=m.primeFactors.pairwise_sort (·≤ ·)
 have hpw:L.Pairwise (·< ·):=pairwise_lt_of_le_nodup hsorted hnodup
 have hL:∀p∈ L,p.Prime∧2< p:=by
  intro p hp
  have hmem:p∈ m.primeFactors:=(Finset.mem_sort (·≤ ·)).mp hp
  have ⟨hpr,hpd,_⟩:=Nat.mem_primeFactors.mp hmem
  refine⟨hpr,?_⟩
  have h2:p≠ 2:=by
   intro h;subst h;have:=Nat.dvd_iff_mod_eq_zero.mp hpd;omega
  have:=hpr.two_le
  omega
 have hprod_L:L.prod= m:=by
  have h1:L.prod=∏p∈ m.primeFactors,p:=((m.primeFactors.sort_perm_toList (·≤ ·)).prod_eq).trans (Finset.prod_toList _)
  rw[h1]
  exact Nat.prod_primeFactors_of_squarefree hsq
 have htake_le:(firstOdd15.take k).prod≤ (L.take k).prod:=by
  have hlen1:(firstOdd15.take k).length= k:=by simp[firstOdd15];omega
  have hlen2:(L.take k).length= k:=by rw[List.length_take,hlen];exact Nat.min_eq_left hkr
  have haux:∀(A B:List ℕ) (hAB:A.length= B.length),
    (∀i (hi:i< A.length),A[i]'hi≤ B[i]'(by omega)) → A.prod≤ B.prod:=by
   intro A
   induction A with
   | nil=> intro B hlenB _;cases B<;> simp at hlenB ⊢
   | cons a as ih=>
    intro B hlenB hle
    cases B with
    | nil=> simp at hlenB
    | cons b bs=>
     simp only[List.prod_cons]
     have h0:a≤ b:=hle 0 (by simp)
     have htl:as.prod≤ bs.prod:=ih bs (by simpa using hlenB) fun i hi=> by
      exact hle (i+ 1) (by simp;omega)
     exact Nat.mul_le_mul h0 htl
  refine haux _ _ (by omega) fun i hi=> ?_
  have hi_k:i< k:=by omega
  simp only[List.getElem_take]
  exact sorted_odd_primes_ge L hL hpw i (by omega) (by omega)
 have hsplit:(L.take k).prod* (L.drop k).prod= L.prod:=by
  rw[← List.prod_append,List.take_append_drop]
 have hdrop_pos:0< (L.drop k).prod:=by
  apply List.prod_pos
  intro p hp
  exact(hL p (List.mem_of_mem_drop hp)).1.pos
 rw[← hprod_L,← hsplit]
 exact htake_le.trans (Nat.le_mul_of_pos_right _ hdrop_pos)
private theorem prod_r15_le{m:ℕ}(hsq:Squarefree m) (hodd:m % 2= 1)
  (hr:15≤ m.primeFactors.card):
  16294579238595022365* 53 ^ (m.primeFactors.card - 15)≤ m:=by
 let L:=m.primeFactors.sort (·≤ ·)
 have hlen:L.length= m.primeFactors.card:=Finset.length_sort (·≤ ·)
 have hnodup:L.Nodup:=m.primeFactors.sort_nodup (·≤ ·)
 have hsorted:L.Pairwise (·≤ ·):=m.primeFactors.pairwise_sort (·≤ ·)
 have hpw:L.Pairwise (·< ·):=pairwise_lt_of_le_nodup hsorted hnodup
 have hL:∀p∈ L,p.Prime∧2< p:=by
  intro p hp
  have hmem:p∈ m.primeFactors:=(Finset.mem_sort (·≤ ·)).mp hp
  have ⟨hpr,hpd,_⟩:=Nat.mem_primeFactors.mp hmem
  refine⟨hpr,?_⟩
  have h2:p≠ 2:=by
   intro h;subst h;have:=Nat.dvd_iff_mod_eq_zero.mp hpd;omega
  have:=hpr.two_le
  omega
 have hprod_L:L.prod= m:=by
  rw[show L.prod=∏p∈ m.primeFactors,p from ((m.primeFactors.sort_perm_toList (·≤ ·)).prod_eq).trans (Finset.prod_toList _)]
  exact Nat.prod_primeFactors_of_squarefree hsq
 have h15_le:16294579238595022365≤ (L.take 15).prod:=by
  have heq:firstOdd15.prod= 16294579238595022365:=by decide
  rw[← heq]
  have haux:∀(A B:List ℕ) (hAB:A.length= B.length),
    (∀i (hi:i< A.length),A[i]'hi≤ B[i]'(by omega)) → A.prod≤ B.prod:=by
   intro A
   induction A with
   | nil=> intro B hlenB _;cases B<;> simp at hlenB ⊢
   | cons a as ih=>
    intro B hlenB hle
    cases B with
    | nil=> simp at hlenB
    | cons b bs=>
     simp only[List.prod_cons]
     exact Nat.mul_le_mul (hle 0 (by simp))
      (ih bs (by simpa using hlenB) fun i hi=> by exact hle (i+ 1) (by simp;omega))
  refine haux firstOdd15 (L.take 15) (by rw[List.length_take,hlen];simp[firstOdd15];omega) ?_
  intro i hi
  have hi15:i< 15:=by simpa[firstOdd15] using hi
  simp only[List.getElem_take]
  exact sorted_odd_primes_ge L hL hpw i (by omega) hi15
 have hdrop_ge:53 ^ (m.primeFactors.card - 15)≤ (L.drop 15).prod:=by
  have hd_len:(L.drop 15).length= m.primeFactors.card - 15:=by rw[List.length_drop,hlen]
  rw[← hd_len]
  have hall:∀p∈ L.drop 15,53≤ p:=by
   intro p hp
   obtain⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hp
   rw[List.getElem_drop]
   have h14:firstOdd15[14]'(by decide)≤ L[14]'(by omega):=
    sorted_odd_primes_ge L hL hpw 14 (by omega) (by decide)
   have hlt:L[14]'(by omega)< L[15+ j]'(by rw[List.length_drop]at hj;omega):=
    List.pairwise_iff_getElem.mp hpw 14 (15+ j) (by omega) (by rw[List.length_drop]at hj;omega) (by omega)
   have h53:firstOdd15[14]'(by decide)= 53:=by decide
   omega
  have hprod_ge:∀(D:List ℕ),(∀p∈ D,53≤ p) → 53 ^ D.length≤ D.prod:=by
   intro D
   induction D with
   | nil=> intro _;simp
   | cons d ds ih=>
    intro hall'
    simp only[List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (hall' d (by simp)) (ih fun p hp=> hall' p (by simp[hp]))
  exact hprod_ge (L.drop 15) hall
 have hsplit:(L.take 15).prod* (L.drop 15).prod= L.prod:=by
  rw[← List.prod_append,List.take_append_drop]
 exact(Nat.mul_le_mul h15_le hdrop_ge).trans_eq (hsplit.trans hprod_L)
private theorem list_sum_sq_le{n:ℕ}(a x:Fin n → ℝ) (xr:ℝ)
  (hax:∀i,a i≤ x i) (hxr:∀i,x i≤ xr):
  (∑i,x i ^ 2)+ xr ^ 2≤ (xr+∑i,(x i - a i)) ^ 2+∑i,a i ^ 2:=by
 set d:=∑i,(x i - a i)
 have hdiff:(xr+ d) ^ 2+ (∑i,a i ^ 2) - ((∑i,x i ^ 2)+ xr ^ 2)=
   (∑i,(x i - a i)* (2* xr - x i - a i))+ d ^ 2:=by
  have h1:∑i,(x i - a i)* (2* xr - x i - a i)=
    2* xr* (∑i,(x i - a i)) - (∑i,x i ^ 2)+ (∑i,a i ^ 2):=by
   rw[Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro i _
   ring
  dsimp only[d]
  linarith[h1]
 have hnonneg:0≤∑i,(x i - a i)* (2* xr - x i - a i):=by
  apply Finset.sum_nonneg
  intro i _
  have h1:=hax i
  have h2:=hxr i
  nlinarith
 have hd2:0≤ d ^ 2:=sq_nonneg d
 linarith
private theorem sum_sq_log2_trivial{m:ℕ}(hsq:Squarefree m):
  (∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2)≤
   (Real.log (m:ℝ)/ Real.log 2) ^ 2:=by
 have hsum:∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2)=
   Real.log (m:ℝ)/ Real.log 2:=by
  rw[← Finset.sum_div,← Real.log_prod (fun q hq=> by
   exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero)]
  have hprod:(∏q∈ m.primeFactors,(q:ℝ))= (m:ℝ):=by
   rw[← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  rw[hprod]
 rw[← hsum]
 have hsq_le:∀(T:Finset ℕ) (f:ℕ → ℝ),(∀x∈ T,0≤ f x) →
   (∑x∈ T,f x ^ 2)≤ (∑x∈ T,f x) ^ 2:=by
  intro T f hf
  induction T using Finset.induction_on with
  | empty=> simp
  | @insert a s ha ih=>
   rw[Finset.sum_insert ha,Finset.sum_insert ha]
   have ha0:0≤ f a:=hf a (Finset.mem_insert_self a s)
   have hs0:0≤∑x∈ s,f x:=Finset.sum_nonneg fun x hx=> hf x (Finset.mem_insert_of_mem hx)
   have ih':=ih fun x hx=> hf x (Finset.mem_insert_of_mem hx)
   nlinarith
 exact hsq_le m.primeFactors (fun q=> Real.log (q:ℝ)/ Real.log 2) fun q _=>
  div_nonneg (Real.log_natCast_nonneg q) (Real.log_pos (by norm_num)).le
private theorem log2_prime_ub{p k:ℕ}(hp:0< p) (hle:p ^ 4≤ 2 ^ k):
  Real.log (p:ℝ)/ Real.log 2≤ (k:ℝ)/ 4:=by
 have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
 have hpR:(0:ℝ)< p:=by exact_mod_cast hp
 have hleR:((p:ℝ) ^ 4)≤ (2:ℝ) ^ k:=by exact_mod_cast hle
 have hlog:=Real.log_le_log (by positivity) hleR
 rw[Real.log_pow,Real.log_pow]at hlog
 push_cast at hlog
 rw[div_le_div_iff₀ hlog2 (by norm_num)]
 linarith
set_option maxHeartbeats 3200000 in
private theorem first14_log2_sq_le(k:ℕ) (hk_lo:8≤ k) (hk:k≤ 13):
  (∑i:Fin k,(Real.log ((firstOdd15[i.val]'(by change _< 15;omega):ℕ):ℝ)/ Real.log 2) ^ 2)≤
   match k with
   | 8=> 103.32
   | 9=> 128.32
   | 10=> 153.32
   | 11=> 180.88
   | 12=> 211.13
   | 13=> 241.38
   | _=> 300:=by
 have h0:Real.log (3:ℝ)/ Real.log 2≤ 7/ 4:=log2_prime_ub (by decide) (by decide:3 ^ 4≤ 2 ^ 7)
 have h1:Real.log (5:ℝ)/ Real.log 2≤ 10/ 4:=log2_prime_ub (by decide) (by decide:5 ^ 4≤ 2 ^ 10)
 have h2:Real.log (7:ℝ)/ Real.log 2≤ 12/ 4:=log2_prime_ub (by decide) (by decide:7 ^ 4≤ 2 ^ 12)
 have h3:Real.log (11:ℝ)/ Real.log 2≤ 14/ 4:=log2_prime_ub (by decide) (by decide:11 ^ 4≤ 2 ^ 14)
 have h4:Real.log (13:ℝ)/ Real.log 2≤ 15/ 4:=log2_prime_ub (by decide) (by decide:13 ^ 4≤ 2 ^ 15)
 have h5:Real.log (17:ℝ)/ Real.log 2≤ 17/ 4:=log2_prime_ub (by decide) (by decide:17 ^ 4≤ 2 ^ 17)
 have h6:Real.log (19:ℝ)/ Real.log 2≤ 17/ 4:=log2_prime_ub (by decide) (by decide:19 ^ 4≤ 2 ^ 17)
 have h7:Real.log (23:ℝ)/ Real.log 2≤ 19/ 4:=log2_prime_ub (by decide) (by decide:23 ^ 4≤ 2 ^ 19)
 have h8:Real.log (29:ℝ)/ Real.log 2≤ 20/ 4:=log2_prime_ub (by decide) (by decide:29 ^ 4≤ 2 ^ 20)
 have h9:Real.log (31:ℝ)/ Real.log 2≤ 20/ 4:=log2_prime_ub (by decide) (by decide:31 ^ 4≤ 2 ^ 20)
 have h10:Real.log (37:ℝ)/ Real.log 2≤ 21/ 4:=log2_prime_ub (by decide) (by decide:37 ^ 4≤ 2 ^ 21)
 have h11:Real.log (41:ℝ)/ Real.log 2≤ 22/ 4:=log2_prime_ub (by decide) (by decide:41 ^ 4≤ 2 ^ 22)
 have h12:Real.log (43:ℝ)/ Real.log 2≤ 22/ 4:=log2_prime_ub (by decide) (by decide:43 ^ 4≤ 2 ^ 22)
 have hnn:∀p:ℕ,0≤ Real.log (p:ℝ)/ Real.log 2:=fun p=>
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos (by norm_num)).le
 have sq_ub:∀{x u:ℝ},0≤ x → x≤ u → x ^ 2≤ u ^ 2:=fun hx hxu=>
  pow_le_pow_left₀ hx hxu 2
 interval_cases k<;> simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,
  firstOdd15,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ,
  Nat.cast_ofNat,add_zero]<;>
  linarith only[sq_ub (hnn 3) h0,sq_ub (hnn 5) h1,sq_ub (hnn 7) h2,sq_ub (hnn 11) h3,
   sq_ub (hnn 13) h4,sq_ub (hnn 17) h5,sq_ub (hnn 19) h6,sq_ub (hnn 23) h7,
   sq_ub (hnn 29) h8,sq_ub (hnn 31) h9,sq_ub (hnn 37) h10,sq_ub (hnn 41) h11,
   sq_ub (hnn 43) h12]
private theorem sum_sq_log2_with_B{m r B:ℕ} {C0:ℝ}
  (hsq:Squarefree m) (hodd:m % 2= 1) (hr:m.primeFactors.card= r)
  (hr_lo:9≤ r) (hr_hi:r≤ 14)
  (hB:2 ^ B≤∏i:Fin (r - 1),firstOdd15[i.val]'(by change _< 15;omega))
  (hC0:(∑i:Fin (r - 1),
    (Real.log ((firstOdd15[i.val]'(by change _< 15;omega):ℕ):ℝ)/ Real.log 2) ^ 2)≤ C0):
  (∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2)≤
   (Real.log (m:ℝ)/ Real.log 2 - (B:ℝ)) ^ 2+ C0:=by
 let L:=m.primeFactors.sort (·≤ ·)
 have hlen:L.length= r:=(Finset.length_sort (·≤ ·)).trans hr
 have hnodup:L.Nodup:=m.primeFactors.sort_nodup (·≤ ·)
 have hsorted:L.Pairwise (·≤ ·):=m.primeFactors.pairwise_sort (·≤ ·)
 have hpw:L.Pairwise (·< ·):=pairwise_lt_of_le_nodup hsorted hnodup
 have hL:∀p∈ L,p.Prime∧2< p:=by
  intro p hp
  have hmem:p∈ m.primeFactors:=(Finset.mem_sort (·≤ ·)).mp hp
  have ⟨hpr,hpd,_⟩:=Nat.mem_primeFactors.mp hmem
  refine⟨hpr,?_⟩
  have h2:p≠ 2:=by intro h;subst h;have:=Nat.dvd_iff_mod_eq_zero.mp hpd;omega
  have:=hpr.two_le;omega
 have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
 let a:Fin (r - 1) → ℝ:=fun i=> Real.log ((firstOdd15[i.val]'(by change _< 15;omega):ℕ):ℝ)/ Real.log 2
 let x:Fin (r - 1) → ℝ:=fun i=> Real.log ((L[i.val]'(by omega):ℕ):ℝ)/ Real.log 2
 let xr:ℝ:=Real.log ((L[r - 1]'(by omega):ℕ):ℝ)/ Real.log 2
 have hax:∀i:Fin (r - 1),a i≤ x i:=by
  intro i
  apply div_le_div_of_nonneg_right _ hlog2.le
  apply Real.log_le_log
  ·exact_mod_cast (firstOdd15_valid ⟨i.val,by omega⟩).1.pos
  ·exact_mod_cast sorted_odd_primes_ge L hL hpw i.val (by omega) (by omega)
 have hxr:∀i:Fin (r - 1),x i≤ xr:=by
  intro i
  apply div_le_div_of_nonneg_right _ hlog2.le
  apply Real.log_le_log
  ·exact_mod_cast (hL _ (List.getElem_mem (by omega:i.val< L.length))).1.pos
  ·exact_mod_cast (List.pairwise_iff_getElem.mp hpw i.val (r - 1) (by omega) (by omega) (by omega)).le
 have hlist_sum:∀(M:List ℕ) (g:ℕ → ℝ),
   (M.map g).sum=∑i:Fin M.length,g (M[i.val]'i.isLt):=by
  intro M g
  induction M with
  | nil=> simp
  | cons hd tl ih=>
   simp only[List.map_cons,List.sum_cons,List.length_cons,Fin.sum_univ_succ,
    Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
   rw[ih]
 have hsum_L_eq:∀g:ℕ → ℝ,(∑q∈ m.primeFactors,g q)=
   (∑i:Fin (r - 1),g (L[i.val]'(by omega)))+ g (L[r - 1]'(by omega)):=by
  intro g
  have h1:(∑q∈ m.primeFactors,g q)= (L.map g).sum:=(((m.primeFactors.sort_perm_toList (·≤ ·)).map g).sum_eq.trans (Finset.sum_map_toList _ _)).symm
  rw[h1,hlist_sum L g]
  have h3:(∑i:Fin L.length,g (L[i.val]'i.isLt))=
    ∑i:Fin r,g (L[i.val]'(by omega)):=
   Finset.sum_equiv (finCongr hlen) (by simp) (by intro i _;simp)
  rw[h3]
  have hr_eq:r= (r - 1)+ 1:=by omega
  have h4:(∑i:Fin r,g (L[i.val]'(by omega)))=
    ∑i:Fin ((r - 1)+ 1),g (L[i.val]'(by omega)):=
   Finset.sum_equiv (finCongr hr_eq) (by simp) (by intro i _;simp)
  rw[h4,Fin.sum_univ_castSucc]
  simp
 have hsum_sq:(∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2)=
   (∑i:Fin (r - 1),x i ^ 2)+ xr ^ 2:=hsum_L_eq _
 have hsum_x:(∑i:Fin (r - 1),x i)+ xr= Real.log (m:ℝ)/ Real.log 2:=by
  rw[← hsum_L_eq (fun q=> Real.log (q:ℝ)/ Real.log 2)]
  rw[← Finset.sum_div,← Real.log_prod (fun q hq=> by
   exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero)]
  have hprod:(∏q∈ m.primeFactors,(q:ℝ))= (m:ℝ):=by
   rw[← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  rw[hprod]
 have hB_le_a:(B:ℝ)≤∑i:Fin (r - 1),a i:=by
  have hBR:(2:ℝ) ^ B≤∏i:Fin (r - 1),((firstOdd15[i.val]'(by change _< 15;omega):ℕ):ℝ):=by
   rw[← Nat.cast_prod];exact_mod_cast hB
  have hlogB:=Real.log_le_log (by positivity) hBR
  rw[Real.log_pow,Real.log_prod (fun i _=> by
   exact_mod_cast (firstOdd15_valid ⟨i.val,by omega⟩).1.ne_zero)]at hlogB
  rw[← Finset.sum_div,le_div_iff₀ hlog2]
  linarith
 have hkey:=list_sum_sq_le a x xr hax hxr
 have hsub_eq:xr+∑i:Fin (r - 1),(x i - a i)=
   Real.log (m:ℝ)/ Real.log 2 -∑i:Fin (r - 1),a i:=by
  rw[Finset.sum_sub_distrib];linarith
 have hnn1:0≤ xr+∑i:Fin (r - 1),(x i - a i):=by
  have hxr0:0≤ xr:=div_nonneg (Real.log_natCast_nonneg _) hlog2.le
  have hds0:0≤∑i:Fin (r - 1),(x i - a i):=
   Finset.sum_nonneg fun i _=> sub_nonneg.mpr (hax i)
  linarith
 have hle_diff:xr+∑i:Fin (r - 1),(x i - a i)≤ Real.log (m:ℝ)/ Real.log 2 - (B:ℝ):=by
  rw[hsub_eq];linarith
 have hsq_le:(xr+∑i:Fin (r - 1),(x i - a i)) ^ 2≤
   (Real.log (m:ℝ)/ Real.log 2 - (B:ℝ)) ^ 2:=
  pow_le_pow_left₀ hnn1 hle_diff 2
 rw[hsum_sq]
 linarith
private theorem exp_half_ge_quad{u:ℝ}(hu:0≤ u):
  1+ u/ 2+ u ^ 2/ 8≤ Real.exp (u/ 2):=by
 have h:=Real.sum_le_exp_of_nonneg (by positivity:0≤ u/ 2) 3
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]at h
 norm_num at h
 linarith
private theorem quad_exp_bound{M0 m:ℕ} {A B C C0 x0_hi sq_lo s0_hi:ℝ}
  (hM0:0< M0) (hm:M0≤ m) (hA:0≤ A) (hC:0≤ C) (hC0:0≤ C0)
  (hx0:Real.log (M0:ℝ)≤ x0_hi)
  (hsq:sq_lo≤ Real.sqrt (M0:ℝ))
  (hB_le:B≤ Real.log (M0:ℝ)/ Real.log 2)
  (hs0_nonneg:0≤ s0_hi)
  (hs0_sq:(x0_hi/ 0.693147 - B) ^ 2+ C0≤ s0_hi ^ 2)
  (ha0_le:x0_hi/ 0.693147 - B≤ s0_hi)
  (hP0:(A* s0_hi+ C)* (x0_hi+ 1.387)≤ sq_lo)
  (hP1:(A* s0_hi+ C)+ (A/ 0.693147)* (x0_hi+ 1.387)≤ sq_lo/ 2)
  (hP2:A/ 0.693147≤ sq_lo/ 8)
  {S:ℝ}(hS:S≤ (Real.log (m:ℝ)/ Real.log 2 - B) ^ 2+ C0)
  {h:ℕ}(hh:(h:ℝ)* C≤ A* Real.sqrt S+ C):
  (h:ℝ)* C* Real.log ((4* m:ℕ):ℝ)≤ Real.sqrt (m:ℝ):=by
 have hM0R:(0:ℝ)< M0:=by exact_mod_cast hM0
 have hmR:(0:ℝ)< m:=by exact_mod_cast (lt_of_lt_of_le hM0 hm)
 have hlog2_lo:(0.693147:ℝ)< Real.log 2:=by linarith[Real.log_two_gt_d9]
 have hlog2_hi:Real.log 2< 0.693148:=by linarith[Real.log_two_lt_d9]
 set u:ℝ:=Real.log (m:ℝ) - Real.log (M0:ℝ)
 have hu:0≤ u:=sub_nonneg.mpr (Real.log_le_log hM0R (by exact_mod_cast hm))
 have hsq_eq:Real.sqrt (m:ℝ)= Real.sqrt (M0:ℝ)* Real.exp (u/ 2):=by
  rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hmR,Real.rpow_def_of_pos hM0R,
   ← Real.exp_add]
  congr 1;dsimp[u];ring
 have hsq_ge:sq_lo* (1+ u/ 2+ u ^ 2/ 8)≤ Real.sqrt (m:ℝ):=by
  rw[hsq_eq]
  have hq0:0≤ 1+ u/ 2+ u ^ 2/ 8:=by positivity
  have he:=exp_half_ge_quad hu
  have hMsq0:0≤ Real.sqrt (M0:ℝ):=Real.sqrt_nonneg _
  nlinarith[mul_le_mul_of_nonneg_right hsq hq0,mul_le_mul_of_nonneg_left he hMsq0]
 have hlogm_div:0≤ Real.log (m:ℝ)/ Real.log 2 - B:=by
  have:Real.log (M0:ℝ)/ Real.log 2≤ Real.log (m:ℝ)/ Real.log 2:=
   div_le_div_of_nonneg_right (sub_nonneg.mp hu) (by linarith)
  linarith
 have hlogm_ub:Real.log (m:ℝ)/ Real.log 2 - B≤ (x0_hi/ 0.693147 - B)+ u/ 0.693147:=by
  have h1:Real.log (m:ℝ)= Real.log (M0:ℝ)+ u:=by dsimp[u];ring
  have h2:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤ m by omega))
  have h3:Real.log (m:ℝ)/ Real.log 2≤ Real.log (m:ℝ)/ 0.693147:=
   div_le_div_of_nonneg_left h2 (by norm_num) hlog2_lo.le
  rw[h1]at h3 ⊢
  have h4:(Real.log (M0:ℝ)+ u)/ 0.693147≤ x0_hi/ 0.693147+ u/ 0.693147:=by
   have:Real.log (M0:ℝ)/ 0.693147≤ x0_hi/ 0.693147:=
    div_le_div_of_nonneg_right hx0 (by norm_num)
   rw[add_div];exact add_le_add this le_rfl
  linarith
 have hsqrtS_ub:Real.sqrt S≤ s0_hi+ u/ 0.693147:=by
  rw[Real.sqrt_le_iff]
  refine⟨by positivity,?_⟩
  have hsq1:(Real.log (m:ℝ)/ Real.log 2 - B) ^ 2≤
    ((x0_hi/ 0.693147 - B)+ u/ 0.693147) ^ 2:=
   pow_le_pow_left₀ hlogm_div hlogm_ub 2
  linarith only[hS,hsq1,hs0_sq,mul_le_mul_of_nonneg_right ha0_le (by positivity:0≤ u/ 0.693147)]
 have hlog4m:Real.log ((4* m:ℕ):ℝ)≤ x0_hi+ 1.387+ u:=by
  have hcast:((4* m:ℕ):ℝ)= 4* (m:ℝ):=by push_cast<;> ring
  rw[hcast,Real.log_mul (by norm_num) hmR.ne',show(4:ℝ)= 2 ^ 2 by norm_num,Real.log_pow]
  push_cast
  dsimp[u];linarith
 have hlog4m_nn:0≤ Real.log ((4* m:ℕ):ℝ):=Real.log_natCast_nonneg _
 have hhc_nn:0≤ (h:ℝ)* C:=by positivity
 have hhc_ub:(h:ℝ)* C≤ (A* s0_hi+ C)+ (A/ 0.693147)* u:=by
  have:=mul_le_mul_of_nonneg_left hsqrtS_ub hA
  apply hh.trans
  apply (add_le_add this (le_refl C)).trans
  exact le_of_eq (by ring)
 have hprod_ub:(h:ℝ)* C* Real.log ((4* m:ℕ):ℝ)≤
   ((A* s0_hi+ C)+ (A/ 0.693147)* u)* (x0_hi+ 1.387+ u):=
  (mul_le_mul_of_nonneg_right hhc_ub hlog4m_nn).trans
   (mul_le_mul_of_nonneg_left hlog4m (show 0≤ (A* s0_hi+ C)+ (A/ 0.693147)* u by positivity))
 have h1u:=mul_le_mul_of_nonneg_right hP1 hu
 have h2u:=mul_le_mul_of_nonneg_right hP2 (sq_nonneg u)
 linarith
private theorem log_ub_of_mul_pow2{M0 k:ℕ} {num den:ℝ}
  (hM0:0< M0) (hden:0< den) (hnum:0< num)
  (hle:(M0:ℝ)* den≤ num* (2:ℝ) ^ k):
  Real.log (M0:ℝ)≤ (k:ℝ)* 0.693148+ (num/ den - 1):=by
 have hM0R:(0:ℝ)< M0:=by exact_mod_cast hM0
 have h1:(M0:ℝ)≤ (num/ den)* (2:ℝ) ^ k:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ hden];exact hle
 have hlog:=Real.log_le_log hM0R h1
 rw[Real.log_mul (div_pos hnum hden).ne' (by positivity),Real.log_pow]at hlog
 have hnd:=Real.log_le_sub_one_of_pos (div_pos hnum hden)
 have h2:=Real.log_two_lt_d9
 nlinarith[show(0:ℝ)≤ (k:ℝ) by positivity]
private theorem seven_halves_pow_ge(k:ℕ):
  1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2≤ (7/ 2:ℝ) ^ k:=by
 induction k with
 | zero=> norm_num
 | succ n ih=>
  push_cast
  rw[pow_succ (7/ 2:ℝ)]
  have hnn:(0:ℝ)≤ n:=Nat.cast_nonneg n
  nlinarith
private theorem r_ge_15_bound{m r h:ℕ}
  (hsq:Squarefree m) (hodd:m % 2= 1)
  (hr_eq:m.primeFactors.card= r) (hr15:15≤ r)
  (hh:(h:ℝ)* 32≤ (2:ℝ) ^ (r - 1)* 32* (Real.log (m:ℝ)/ Real.log 2)+ 32):
  (h:ℝ)* 32* Real.log ((4* m:ℕ):ℝ)≤ Real.sqrt (m:ℝ):=by
 let k:=r - 15
 have hr_k:r= 15+ k:=by omega
 set M0:ℕ:=16294579238595022365
 have hM0:M0* 53 ^ k≤ m:=by
  have:=prod_r15_le hsq hodd (by omega)
  rwa[hr_eq]at this
 have hM0_pos:(0:ℝ)< M0:=by dsimp[M0];norm_num
 have h53_pos:(0:ℝ)< 53:=by norm_num
 have hmR:(M0:ℝ)* (53:ℝ) ^ k≤ (m:ℝ):=by exact_mod_cast hM0
 have hm_pos:(0:ℝ)< m:=lt_of_lt_of_le (by positivity) hmR
 set u:ℝ:=Real.log (m:ℝ) - (Real.log (M0:ℝ)+ (k:ℝ)* Real.log 53)
 have hu:0≤ u:=by
  have hlog:=Real.log_le_log (by positivity:(0:ℝ)< M0* 53 ^ k) hmR
  rw[Real.log_mul hM0_pos.ne' (by positivity),Real.log_pow]at hlog
  dsimp[u];linarith
 have hlogM0:Real.log (M0:ℝ)≤ 44.3:=by
  have h:=log_ub_of_mul_pow2 (M0:=M0) (k:=64) (num:=9) (den:=10)
   (by dsimp[M0];norm_num) (by norm_num) (by norm_num) (by dsimp[M0];norm_num)
  linarith
 have hlog53:Real.log (53:ℝ)≤ 4:=by
  have h1:(53:ℝ)≤ Real.exp 4:=by
   have he:=Real.exp_one_gt_d9
   have h4:Real.exp 4= (Real.exp 1) ^ 4:=by
    rw[show(4:ℝ)= ((4:ℕ):ℝ)* 1 by norm_num,Real.exp_nat_mul]
   rw[h4]
   have:(2.7182818283:ℝ) ^ 4≤ (Real.exp 1) ^ 4:=pow_le_pow_left₀ (by norm_num) he.le 4
   nlinarith[show(53:ℝ)≤ (2.7182818283:ℝ) ^ 4 by norm_num]
  have h2:=Real.log_le_log h53_pos h1
  rwa[Real.log_exp]at h2
 have hsqM0:(4036654461:ℝ)≤ Real.sqrt (M0:ℝ):=by
  rw[Real.le_sqrt (by norm_num) hM0_pos.le]
  dsimp[M0];norm_num
 have hsq53:(7:ℝ)≤ Real.sqrt 53:=by
  rw[Real.le_sqrt (by norm_num) (by norm_num)];norm_num
 have hsq_eq:Real.sqrt (m:ℝ)= Real.sqrt (M0:ℝ)* (Real.sqrt 53) ^ k* Real.exp (u/ 2):=by
  rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
   Real.rpow_def_of_pos hm_pos,Real.rpow_def_of_pos hM0_pos,Real.rpow_def_of_pos h53_pos,
   ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1;dsimp[u];ring
 have hpow2:(2:ℝ) ^ (r - 1)= (16384:ℝ)* (2:ℝ) ^ k:=by
  have:r - 1= 14+ k:=by omega
  rw[this,pow_add];norm_num
 have hpow2_pos:(0:ℝ)< (2:ℝ) ^ k:=by positivity
 have hrhs_div:(4036654461:ℝ)* (1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2)* (1+ u/ 2+ u ^ 2/ 8)≤
   Real.sqrt (m:ℝ)/ (2:ℝ) ^ k:=by
  rw[hsq_eq,mul_div_right_comm,mul_div_assoc,← div_pow]
  have h72:(7/ 2:ℝ) ^ k≤ (Real.sqrt 53/ 2) ^ k:=
   pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hk_ge:=(seven_halves_pow_ge k).trans h72
  have he_ge:=exp_half_ge_quad hu
  have h1:(4036654461:ℝ)* (1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2)≤
    Real.sqrt (M0:ℝ)* (Real.sqrt 53/ 2) ^ k:=
   mul_le_mul hsqM0 hk_ge (by positivity) (Real.sqrt_nonneg _)
  have h2:(4036654461:ℝ)* (1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2)* (1+ u/ 2+ u ^ 2/ 8)≤
    (Real.sqrt (M0:ℝ)* (Real.sqrt 53/ 2) ^ k)* Real.exp (u/ 2):=
   mul_le_mul h1 he_ge (by positivity) (by positivity)
  linarith[mul_assoc (Real.sqrt (M0:ℝ)) ((Real.sqrt 53/ 2) ^ k) (Real.exp (u/ 2))]
 set w:ℝ:=4* (k:ℝ)+ u
 have hw_nn:0≤ w:=by positivity
 have hprod_w:1+ 3*w/ 8+ w ^ 2/ 16≤
   (1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2)* (1+ u/ 2+ u ^ 2/ 8):=by
  have hk_nn:(0:ℝ)≤ k:=Nat.cast_nonneg k
  dsimp[w]
  linarith only[hu,sq_nonneg u,show 0≤ (k:ℝ)*u by positivity,
   show 0≤ (k:ℝ)^2*u by positivity,show 0≤ (k:ℝ)*u^2 by positivity,
   show 0≤ (k:ℝ)^2*u^2 by positivity]
 have hlogm_ub:Real.log (m:ℝ)≤ 44.3+ w:=by
  have hk_nn:(0:ℝ)≤ k:=Nat.cast_nonneg k
  dsimp[u,w]at*;nlinarith
 have hlogm_nn:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤ m by omega))
 have hlog2_lo:(0.693147:ℝ)< Real.log 2:=by linarith[Real.log_two_gt_d9]
 have hlog2_hi:Real.log 2< 0.693148:=by linarith[Real.log_two_lt_d9]
 have hlog4m_ub:Real.log ((4* m:ℕ):ℝ)≤ 45.7+ w:=by
  have hcast:((4* m:ℕ):ℝ)= 4* (m:ℝ):=by push_cast<;> ring
  rw[hcast,Real.log_mul (by norm_num) hm_pos.ne',show(4:ℝ)= 2 ^ 2 by norm_num,Real.log_pow]
  push_cast
  linarith
 have hhc_div:(h:ℝ)* 32/ (2:ℝ) ^ k≤ 16384* 32* ((44.3+ w)/ 0.693147)+ 32:=by
  rw[hpow2]at hh
  have h1:(h:ℝ)* 32/ (2:ℝ) ^ k≤
    16384* 32* (Real.log (m:ℝ)/ Real.log 2)+ 32/ (2:ℝ) ^ k:=by
   rw[div_le_iff₀ hpow2_pos]
   have:(16384* 32* (Real.log (m:ℝ)/ Real.log 2)+ 32/ (2:ℝ) ^ k)* (2:ℝ) ^ k=
     16384* (2:ℝ) ^ k* 32* (Real.log (m:ℝ)/ Real.log 2)+ 32:=by
    field_simp
   linarith
  have h2:Real.log (m:ℝ)/ Real.log 2≤ (44.3+ w)/ 0.693147:=by
   have ha:Real.log (m:ℝ)/ Real.log 2≤ Real.log (m:ℝ)/ 0.693147:=
    div_le_div_of_nonneg_left hlogm_nn (by norm_num) hlog2_lo.le
   have hb:Real.log (m:ℝ)/ 0.693147≤ (44.3+ w)/ 0.693147:=
    div_le_div_of_nonneg_right hlogm_ub (by norm_num)
   linarith
  have h3:(32:ℝ)/ (2:ℝ) ^ k≤ 32:=by
   rw[div_le_iff₀ hpow2_pos]
   have h1le:(1:ℝ)≤ (2:ℝ) ^ k:=one_le_pow₀ (by norm_num)
   linarith
  linarith
 have hlhs_div:((h:ℝ)* 32* Real.log ((4* m:ℕ):ℝ))/ (2:ℝ) ^ k≤
   (16384* 32* ((44.3+ w)/ 0.693147)+ 32)* (45.7+ w):=by
  rw[mul_div_right_comm]
  have h1:=mul_le_mul_of_nonneg_right hhc_div (Real.log_natCast_nonneg (4* m))
  have h2:=mul_le_mul_of_nonneg_left hlog4m_ub (by positivity:0≤ 16384* 32* ((44.3+ w)/ 0.693147)+ 32)
  linarith
 have hfinal_div:((h:ℝ)* 32* Real.log ((4* m:ℕ):ℝ))/ (2:ℝ) ^ k≤
   Real.sqrt (m:ℝ)/ (2:ℝ) ^ k:=by
  have h0:(16384* 32* (44.3/ 0.693147)+ 32)* (45.7:ℝ)≤ 4036654461:=by norm_num
  have h1:(16384* 32* (44.3/ 0.693147)+ 32+ 16384* 32/ 0.693147* 45.7:ℝ)≤ 4036654461* 3/ 8:=by norm_num
  have h2:(16384* 32/ 0.693147:ℝ)≤ 4036654461/ 16:=by norm_num
  have h1w:=mul_le_mul_of_nonneg_right h1 hw_nn
  have h2w:=mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
  have hpoly:(16384* 32* ((44.3+ w)/ 0.693147)+ 32)* (45.7+ w)≤
    (4036654461:ℝ)* (1+ 3*w/ 8+ w ^ 2/ 16):=by
   apply le_trans _ (show(4036654461:ℝ)* (1+ 3*w/ 8+ w ^ 2/ 16)≤ _ from le_rfl)
   norm_num[div_eq_mul_inv]at h0 h1w h2w ⊢
   linarith only[h0,h1w,h2w]
  have h3:(4036654461:ℝ)* (1+ 3*w/ 8+ w ^ 2/ 16)≤
    (4036654461:ℝ)* ((1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2)* (1+ u/ 2+ u ^ 2/ 8)):=
   mul_le_mul_of_nonneg_left hprod_w (by norm_num)
  linarith[mul_assoc (4036654461:ℝ) (1+ 3/ 2* (k:ℝ)+ (k:ℝ) ^ 2) (1+ u/ 2+ u ^ 2/ 8)]
 exact(div_le_div_iff_of_pos_right hpow2_pos).mp hfinal_div
set_option maxHeartbeats 3600000 in
theorem analytic_bound_mod7{m h:ℕ}
  (hm_lo:1652555776≤ m) (hsq:Squarefree m) (hodd:m % 2= 1)
  (hh_ub:(h:ℝ)≤ (2:ℝ) ^ (m.primeFactors.card - 1)*
   Real.sqrt (∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2)+ 1)
  (hout10:¬(m.primeFactors.card≤ 10∧m≤ 86000000000000))
  (hout11:¬(m.primeFactors.card= 11∧m≤ 305000000000000))
  (hout12:¬(m.primeFactors.card= 12∧m≤ 1580000000000000)):
  (((Nat.primeFactors m).filter (·≠ 2)).card≤ 11∧
   (h:ℝ)* 28* Real.log ((4* m:ℕ):ℝ)≤ Real.sqrt (m:ℝ))∨
  (h:ℝ)* 32* Real.log ((4* m:ℕ):ℝ)≤ Real.sqrt (m:ℝ):=by
 have hfilt:(m.primeFactors.filter (·≠ 2))= m.primeFactors:=by
  ext p
  simp only[Finset.mem_filter,and_iff_left_iff_imp]
  intro hp h2
  subst h2
  have hd:=(Nat.mem_primeFactors.mp hp).2.1
  have:=Nat.dvd_iff_mod_eq_zero.mp hd
  omega
 rw[hfilt]
 set r:=m.primeFactors.card
 set S:=∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2
 change¬(r≤ 10∧m≤ 86000000000000) at hout10
 change¬(r= 11∧m≤ 305000000000000) at hout11
 change¬(r= 12∧m≤ 1580000000000000) at hout12
 have hB_of_pow2:∀(B M0:ℕ),2 ^ B≤ M0 → (B:ℝ)≤ Real.log (M0:ℝ)/ Real.log 2:=by
  intro B M0 hle
  have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
  have h1:(2:ℝ) ^ B≤ (M0:ℝ):=by exact_mod_cast hle
  have h2:=Real.log_le_log (by positivity) h1
  rw[Real.log_pow]at h2
  rwa[le_div_iff₀ hlog2]
 by_cases hr8:r≤ 8
 ·left
  refine⟨by omega,?_⟩
  have hm86:86000000000000≤ m:=by omega
  have h2r:(2:ℝ) ^ (r - 1)≤ 128:=by
   have:r - 1≤ 7:=by omega
   exact(pow_le_pow_right₀ (by norm_num) this).trans (by norm_num)
  have hh28:(h:ℝ)* 28≤ (128* 28)* Real.sqrt S+ 28:=by
   have hsq0:0≤ Real.sqrt S:=Real.sqrt_nonneg S
   nlinarith
  have hx0:Real.log ((86000000000000:ℕ):ℝ)≤ 32.14:=by
   have:=log_ub_of_mul_pow2 (M0:=86000000000000) (k:=46) (num:=5) (den:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   linarith
  exact quad_exp_bound (M0:=86000000000000) (A:=128* 28) (B:=0) (C:=28) (C0:=0)
   (x0_hi:=32.14) (sq_lo:=9273618) (s0_hi:=46.4)
   (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
   (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
   (by simpa using hB_of_pow2 0 86000000000000 (by norm_num))
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by simpa using sum_sq_log2_trivial hsq) hh28
 ·by_cases hr9:r= 9
  ·left
   refine⟨by omega,?_⟩
   have hm86:86000000000000≤ m:=by omega
   have hS9:S≤ (Real.log (m:ℝ)/ Real.log 2 - (26:ℝ)) ^ 2+ 103.32:=
    sum_sq_log2_with_B (r:=9) (B:=26) hsq hodd hr9 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
     (by simpa using first14_log2_sq_le 8 (by decide) (by decide))
   have hh28:(h:ℝ)* 28≤ (256* 28)* Real.sqrt S+ 28:=by
    rw[hr9]at hh_ub;norm_num at hh_ub;linarith
   have hx0:Real.log ((86000000000000:ℕ):ℝ)≤ 32.14:=by
    have:=log_ub_of_mul_pow2 (M0:=86000000000000) (k:=46) (num:=5) (den:=4)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
   exact quad_exp_bound (M0:=86000000000000) (A:=256* 28) (B:=26) (C:=28) (C0:=103.32)
    (x0_hi:=32.14) (sq_lo:=9273618) (s0_hi:=22.8)
    (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
    (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
    (by simpa using hB_of_pow2 26 86000000000000 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS9 hh28
  ·by_cases hr10:r= 10
   ·left
    refine⟨by omega,?_⟩
    have hm86:86000000000000≤ m:=by omega
    have hS10:S≤ (Real.log (m:ℝ)/ Real.log 2 - (31:ℝ)) ^ 2+ 128.32:=
     sum_sq_log2_with_B (r:=10) (B:=31) hsq hodd hr10 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
      (by simpa using first14_log2_sq_le 9 (by decide) (by decide))
    have hh28:(h:ℝ)* 28≤ (512* 28)* Real.sqrt S+ 28:=by
     rw[hr10]at hh_ub;norm_num at hh_ub;linarith
    have hx0:Real.log ((86000000000000:ℕ):ℝ)≤ 32.14:=by
     have:=log_ub_of_mul_pow2 (M0:=86000000000000) (k:=46) (num:=5) (den:=4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     linarith
    exact quad_exp_bound (M0:=86000000000000) (A:=512* 28) (B:=31) (C:=28) (C0:=128.32)
     (x0_hi:=32.14) (sq_lo:=9273618) (s0_hi:=19.12)
     (by norm_num) hm86 (by norm_num) (by norm_num) (by norm_num) hx0
     (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
     (by simpa using hB_of_pow2 31 86000000000000 (by norm_num))
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     hS10 hh28
   ·by_cases hr11:r= 11
    ·left
     refine⟨by omega,?_⟩
     have hm305:305000000000000≤ m:=by omega
     have hS11:S≤ (Real.log (m:ℝ)/ Real.log 2 - (36:ℝ)) ^ 2+ 153.32:=
      sum_sq_log2_with_B (r:=11) (B:=36) hsq hodd hr11 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
       (by simpa using first14_log2_sq_le 10 (by decide) (by decide))
     have hh28:(h:ℝ)* 28≤ (1024* 28)* Real.sqrt S+ 28:=by
      rw[hr11]at hh_ub;norm_num at hh_ub;linarith
     have hx0:Real.log ((305000000000000:ℕ):ℝ)≤ 33.38:=by
      have:=log_ub_of_mul_pow2 (M0:=305000000000000) (k:=48) (num:=11) (den:=10)
       (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
     exact quad_exp_bound (M0:=305000000000000) (A:=1024* 28) (B:=36) (C:=28) (C0:=153.32)
      (x0_hi:=33.38) (sq_lo:=17464249) (s0_hi:=17.36)
      (by norm_num) hm305 (by norm_num) (by norm_num) (by norm_num) hx0
      (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
      (by simpa using hB_of_pow2 36 305000000000000 (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hS11 hh28
    ·by_cases hr12:r= 12
     ·right
      have hm1580:1580000000000000≤ m:=by omega
      have hS12:S≤ (Real.log (m:ℝ)/ Real.log 2 - (41:ℝ)) ^ 2+ 180.88:=
       sum_sq_log2_with_B (r:=12) (B:=41) hsq hodd hr12 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
        (by simpa using first14_log2_sq_le 11 (by decide) (by decide))
      have hh32:(h:ℝ)* 32≤ (2048* 32)* Real.sqrt S+ 32:=by
       rw[hr12]at hh_ub;norm_num at hh_ub;linarith
      have hx0:Real.log ((1580000000000000:ℕ):ℝ)≤ 35.07:=by
       have:=log_ub_of_mul_pow2 (M0:=1580000000000000) (k:=51) (num:=71) (den:=100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       linarith
      exact quad_exp_bound (M0:=1580000000000000) (A:=2048* 32) (B:=41) (C:=32) (C0:=180.88)
       (x0_hi:=35.07) (sq_lo:=39749213) (s0_hi:=16.53)
       (by norm_num) hm1580 (by norm_num) (by norm_num) (by norm_num) hx0
       (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
       (by simpa using hB_of_pow2 41 1580000000000000 (by norm_num))
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       hS12 hh32
     ·by_cases hr13:r= 13
      ·right
       have hm13:6541380665835015≤ m:=by
        have:=prod_first_le hsq hodd (k:=13) (by decide) (by omega)
        have heq:(firstOdd15.take 13).prod= 6541380665835015:=by decide
        rwa[heq]at this
       have hS13:S≤ (Real.log (m:ℝ)/ Real.log 2 - (47:ℝ)) ^ 2+ 211.13:=
        sum_sq_log2_with_B (r:=13) (B:=47) hsq hodd hr13 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
         (by simpa using first14_log2_sq_le 12 (by decide) (by decide))
       have hh32:(h:ℝ)* 32≤ (4096* 32)* Real.sqrt S+ 32:=by
        rw[hr13]at hh_ub;norm_num at hh_ub;linarith
       have hx0:Real.log ((6541380665835015:ℕ):ℝ)≤ 36.49:=by
        have:=log_ub_of_mul_pow2 (M0:=6541380665835015) (k:=53) (num:=3) (den:=4)
         (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
       exact quad_exp_bound (M0:=6541380665835015) (A:=4096* 32) (B:=47) (C:=32) (C0:=211.13)
        (x0_hi:=36.49) (sq_lo:=80878802) (s0_hi:=15.60)
        (by norm_num) hm13 (by norm_num) (by norm_num) (by norm_num) hx0
        (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
        (by simpa using hB_of_pow2 47 6541380665835015 (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hS13 hh32
      ·by_cases hr14:r= 14
       ·right
        have hm14:307444891294245705≤ m:=by
         have:=prod_first_le hsq hodd (k:=14) (by decide) (by omega)
         have heq:(firstOdd15.take 14).prod= 307444891294245705:=by decide
         rwa[heq]at this
        have hS14:S≤ (Real.log (m:ℝ)/ Real.log 2 - (52:ℝ)) ^ 2+ 241.38:=
         sum_sq_log2_with_B (r:=14) (B:=52) hsq hodd hr14 (by omega) (by omega) (by norm_num[Fin.prod_univ_succ,firstOdd15])
          (by simpa using first14_log2_sq_le 13 (by decide) (by decide))
        have hh32:(h:ℝ)* 32≤ (8192* 32)* Real.sqrt S+ 32:=by
         rw[hr14]at hh_ub;norm_num at hh_ub;linarith
        have hx0:Real.log ((307444891294245705:ℕ):ℝ)≤ 40.90:=by
         have:=log_ub_of_mul_pow2 (M0:=307444891294245705) (k:=59) (num:=1) (den:=1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
         linarith
        exact quad_exp_bound (M0:=307444891294245705) (A:=8192* 32) (B:=52) (C:=32) (C0:=241.38)
         (x0_hi:=40.90) (sq_lo:=554477133) (s0_hi:=17.05)
         (by norm_num) hm14 (by norm_num) (by norm_num) (by norm_num) hx0
         (by rw[Real.le_sqrt (by norm_num) (by positivity)];norm_num)
         (by simpa using hB_of_pow2 52 307444891294245705 (by norm_num))
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
         hS14 hh32
       ·right
        have hr15:15≤ r:=by omega
        have hStriv:=sum_sq_log2_trivial hsq
        have hsqrt_le:Real.sqrt S≤ Real.log (m:ℝ)/ Real.log 2:=by
         rw[Real.sqrt_le_iff]
         exact⟨div_nonneg (Real.log_natCast_nonneg m) (Real.log_pos (by norm_num)).le,hStriv⟩
        have hh32:(h:ℝ)* 32≤ (2:ℝ) ^ (r - 1)* 32* (Real.log (m:ℝ)/ Real.log 2)+ 32:=by
         have h2pos:(0:ℝ)≤ (2:ℝ) ^ (r - 1):=by positivity
         nlinarith
        exact r_ge_15_bound hsq hodd rfl hr15 hh32
end A309129Cutoff
theorem sub_H2:OMA.R_oeis_a309129_R3_H2_R1.H2:=by
 intro m hm hsq h8 ht
 by_cases hle86:m≤ 86000000000000
 ·obtain⟨j,t,u,v,hjlo,hjhi,htj,hu,hv,hA2,hlt4,huv,hrel⟩:=
   A309129Param.dyadic hm hle86 hsq h8 ht
  exact A309129Mod7Sieve.param_mod7_of_dyadic hm hle86 hjlo hjhi htj hu hv hA2 hlt4 huv hrel ht
 ·have hgt86:86000000000000< m:=by omega
  have hmlo:1652555776≤ m:=by omega
  have hodd:m % 2= 1:=by omega
  have hout10:¬(m.primeFactors.card≤ 10∧m≤ 86000000000000):=by omega
  have hout11:¬(m.primeFactors.card= 11∧m≤ 305000000000000):=
   fun h=> A309129HighR.high_r11_r12_false hgt86 hodd hsq ht (Or.inl h)
  have hout12:¬(m.primeFactors.card= 12∧m≤ 1580000000000000):=
   fun h=> A309129HighR.high_r11_r12_false hgt86 hodd hsq ht (Or.inr h)
  let S:ℝ:=∑q∈ m.primeFactors,(Real.log (q:ℝ)/ Real.log 2) ^ 2
  let target:ℝ:=(2:ℝ) ^ (m.primeFactors.card - 1)* Real.sqrt S
  let h:ℕ:=max 1 ⌈target⌉₊
  have hh_pos:0< h:=Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have htarget_nn:0≤ target:=by dsimp[target];positivity
  have htarget_le_h:target≤ (h:ℝ):=by
   have h1:target≤ (⌈target⌉₊:ℝ):=Nat.le_ceil target
   have h2:(⌈target⌉₊:ℝ)≤ (h:ℝ):=by exact_mod_cast le_max_right 1 ⌈target⌉₊
   exact h1.trans h2
  have hh_ub:(h:ℝ)≤ target+ 1:=by
   dsimp[h]
   rcases le_total 1 ⌈target⌉₊ with hle | hle
   ·rw[max_eq_right hle]
    exact(Nat.ceil_lt_add_one htarget_nn).le
   ·rw[max_eq_left hle]
    push_cast;linarith
  have hbound:=A309129Cutoff.analytic_bound_mod7 hmlo hsq hodd hh_ub hout10 hout11 hout12
  have hno:∀p:ℕ,p.Prime → p≠ 2 → 4* p ^ 2< m →
    ¬(∃t:ℤ,¬(p:ℤ)∣ t∧(p:ℤ)∣ t ^ 2+ (m:ℤ)):=by
   rintro p hp ho h4 ⟨t,ht',he⟩
   have hh:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
   push_cast at hh
   let:Fact p.Prime:=⟨hp⟩
   apply ht.2 p hp ho (by nlinarith)
   ·intro hd
    rw[(ZMod.natCast_eq_zero_iff m p).mpr hd,add_zero]at hh
    exact ht' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hh))
   ·exact⟨t,by push_cast;linear_combination-hh⟩
  have hcard:∀X:ℕ,Real.sqrt (m:ℝ)/ 4≤ (X:ℝ) →∀P:Finset ℕ,
    (∀p∈ P,p.Prime∧2< p∧p≤ X∧
     ∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0) →
    (P.card:ℝ)≤ Real.pi* (h:ℝ)* ((X:ℝ)/ Real.sqrt (m:ℝ)):=by
   intro X hX P hP
   have hXpos:0< X:=by
    have hs:(0:ℝ)< Real.sqrt (m:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0< m by omega))
    have hXR:(0:ℝ)< (X:ℝ):=by linarith
    exact_mod_cast hXR
   have hc:=A309129Mod7.count_split_mod7 hmlo hsq h8 ht hXpos P hP
   have hfac_nn:0≤ Real.pi* ((X:ℝ)/ Real.sqrt (m:ℝ)):=by positivity
   have hmul:Real.pi* target* ((X:ℝ)/ Real.sqrt (m:ℝ))≤
     Real.pi* (h:ℝ)* ((X:ℝ)/ Real.sqrt (m:ℝ)):=by
    have:=mul_le_mul_of_nonneg_right htarget_le_h hfac_nn
    linarith
   exact hc.trans hmul
  exact A003171DetBridge.contra_large_3171 hmlo hh_pos hno hcard hbound
end
section
namespace A309129SmallFgt1
open OMA.S_oeis_a309129
private def tbl56:List (ℕ×ℕ):=
[
 (3,4),
 (5,18),
 (7,104),
 (11,1476),
 (13,5658),
 (17,107286),
 (19,324876),
 (23,8047776),
 (29,332473074),
 (31,1843574856),
 (37,96068509338),
 (41,1870503675702),
 (43,5117392458156),
 (47,136111353015328),
 (53,5310023542746834),
 (59,420134283961986372),
 (61,1662926210933060154),
 (67,85765845717156641196),
 (71,2341131200001827039360),
 (73,9059857384996697084766),
 (79,514530376159922758013128),
 (83,6760295319107447612563812),
 (89,526807005835216593886842678),
 (97,152076272278209298711361952606),
 (101,1550432784880709368503235994226),
 (103,8380836455856367035149074832488),
 (107,112179985842924846443223265477092),
 (109,473022961816146413042658758988474),
 (113,8586949319576899938239170417650582),
 (127,139350668167779336761820312993065358568),
 (131,1985662940215119874157143234197945468228),
 (137,144045494737659012533968429665233398647702),
 (139,431914759906851671601308034168669432894732),
 (149,441852139177177952668163358831104772057793266),
 (151,2429473954415352412444717842260424133705789640),
 (157,126304807362733370595828809000324029340048915994),
 (163,6794957443996417668050837669587491137536135149996),
 (167,181013339435974694075741208770661415061423339512864),
 (173,6959499201072490563778903106400207980707536372360786),
 (179,552607866369935403142157608725246859613752834602044868),
 (181,2211898081514375631961044640985059119846564062529976890),
 (191,3112298630885954003521118275047601051204654059307840063616),
 (193,12141444129520299540464513365627305638510449038044929807326),
 (197,118293807873742757827437296739134280345237452048103702628050),
 (199,689859900829975955051729597038776019041792108751578704025672),
 (211,2014157470533298202126608054738232037295526225931458105041130892),
 (223,11138395139257631897852815586091736290414015717056941602322410126440),
 (227,150758389159511033104196418562246888170620339742540047313791706653028),
 (229,622496887405363581323637999554697472253602734436003095745513373030970),
 (233,11407298157331152343070632129032946256988158338589093115578919345316758),
 (239,876357798311546328251219243675120346018966517018196040004810776234188928),
 (241,3503677951953348316105854456354073289344456812647089274464254465766954878),
 (251,2637660825377031346868885363531621266028704983722635212825565213178590940484),
 (257,189673887108532091883640599555809057228439300247316657175789612993071949523734),
 (263,14226546458069176198032023042718467021541494184028799270590340036974068396246176),
 (269,580539669191279374314387280562189650426427849693336474503682780225423163520019058)
]
private def residues(p:ℕ):ℕ → ℕ
 | 0=> 0
 | k+1=> residues p k ||| 2 ^ (p - ((k+1)*(k+1))%p)
private theorem residues_sound{p:ℕ}(hp:0< p) (r k:ℕ)
  (h:(residues p k).testBit r= true):
  r≠ 0∧∃x:ℕ,(x*x+r)%p=0:=by
 induction k with
 | zero=> simp[residues]at h
 | succ k ih=>
  rw[residues,Nat.testBit_or,Bool.or_eq_true]at h
  rcases h with h|h
  ·exact ih h
  rw[Nat.testBit_two_pow]at h
  have hr:r=p-((k+1)*(k+1))%p:=by simp at h;omega
  have hlt:=Nat.mod_lt ((k+1)*(k+1)) hp
  refine⟨by omega,k+1,?_⟩
  rw[← Nat.mod_add_mod,show((k+1)*(k+1))%p+r=p by omega,Nat.mod_self]
private def checkTbl56:Bool:=
 tbl56.all fun pm=>
  pm.1 != 2 && pm.1≤ 269 && pm.2< 2 ^ pm.1 && pm.2== residues pm.1 (pm.1/2)
set_option maxRecDepth 20000 in
private theorem tbl56_primes:∀pm∈ tbl56,pm.1.Prime:=by decide+kernel
private theorem tbl56_lt:(tbl56.map Prod.fst).Pairwise (·< ·):=by decide
set_option maxRecDepth 20000 in
private theorem tbl56_ok:checkTbl56= true:=by decide+kernel
private theorem tbl56_valid:
  ∀pm∈ tbl56,pm.1.Prime∧pm.1≠ 2∧pm.1≤ 269∧pm.2< 2 ^ pm.1∧
   ∀r< pm.1,pm.2.testBit r= true → r≠ 0∧∃x:ℕ,(x* x+ r) % pm.1= 0:=by
 intro pm hpm
 have hpr:=tbl56_primes pm hpm
 have hall:=List.all_eq_true.mp tbl56_ok pm hpm
 simp only[Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq]at hall
 refine⟨hpr,hall.1.1.1,hall.1.1.2,hall.1.2,fun r _ hr=> ?_⟩
 rw[hall.2]at hr
 exact residues_sound hpr.pos _ _ hr
private def walk12(m:ℕ):List (ℕ×ℕ) → ℕ → ℕ → Bool
 | [],cnt,_=> cnt== 12
 | (p,mask)::rest,cnt,prod=>
  if cnt= 12 then true else if mask.testBit (m % p) then
   let lb:=max 7393 ((max 3 prod) ^ 2* m)
   if p* p≤ lb then walk12 m rest (cnt+ 1) (prod* p) else false
  else
   walk12 m rest cnt prod
private def checkWalkRange:ℕ → ℕ → Bool
 | _,0=> true
 | m,n+ 1=> if walk12 m tbl56 0 1 then checkWalkRange (m+ 1) n else false
private theorem walkJoin{s a b:ℕ}(ha:checkWalkRange s a= true)
  (hb:checkWalkRange (s+a) b= true):checkWalkRange s (a+b)= true:=by
 induction a generalizing s with
 | zero=> simpa using hb
 | succ a ih=>
  rw[checkWalkRange]at ha
  rw[Nat.succ_add,checkWalkRange]
  split<;> rename_i h
  ·apply ih
   ·simpa only[h,↓reduceIte] using ha
   ·rwa[show s+1+a=s+a.succ by omega]
  ·simp[h]at ha
set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem small_walk_cert:checkWalkRange 1 8040= true:=by
 have b3:checkWalkRange 1 251= true:=by decide+kernel
 have b4:checkWalkRange 252 251= true:=by decide+kernel
 have b5:checkWalkRange 503 251= true:=by decide+kernel
 have b6:checkWalkRange 754 252= true:=by decide+kernel
 have b7:checkWalkRange 1006 251= true:=by decide+kernel
 have b8:checkWalkRange 1257 251= true:=by decide+kernel
 have b9:checkWalkRange 1508 251= true:=by decide+kernel
 have b10:checkWalkRange 1759 252= true:=by decide+kernel
 have b11:checkWalkRange 2011 251= true:=by decide+kernel
 have b12:checkWalkRange 2262 251= true:=by decide+kernel
 have b13:checkWalkRange 2513 251= true:=by decide+kernel
 have b14:checkWalkRange 2764 252= true:=by decide+kernel
 have b15:checkWalkRange 3016 251= true:=by decide+kernel
 have b16:checkWalkRange 3267 251= true:=by decide+kernel
 have b17:checkWalkRange 3518 251= true:=by decide+kernel
 have b18:checkWalkRange 3769 252= true:=by decide+kernel
 have b19:checkWalkRange 4021 251= true:=by decide+kernel
 have b20:checkWalkRange 4272 251= true:=by decide+kernel
 have b21:checkWalkRange 4523 251= true:=by decide+kernel
 have b22:checkWalkRange 4774 252= true:=by decide+kernel
 have b23:checkWalkRange 5026 251= true:=by decide+kernel
 have b24:checkWalkRange 5277 251= true:=by decide+kernel
 have b25:checkWalkRange 5528 251= true:=by decide+kernel
 have b26:checkWalkRange 5779 252= true:=by decide+kernel
 have b27:checkWalkRange 6031 251= true:=by decide+kernel
 have b28:checkWalkRange 6282 251= true:=by decide+kernel
 have b29:checkWalkRange 6533 251= true:=by decide+kernel
 have b30:checkWalkRange 6784 252= true:=by decide+kernel
 have b31:checkWalkRange 7036 251= true:=by decide+kernel
 have b32:checkWalkRange 7287 251= true:=by decide+kernel
 have b33:checkWalkRange 7538 251= true:=by decide+kernel
 have b34:checkWalkRange 7789 252= true:=by decide+kernel
 exact(walkJoin (s:=1) (a:=4020) (b:=4020) (walkJoin (s:=1) (a:=2010) (b:=2010) (walkJoin (s:=1) (a:=1005) (b:=1005) (walkJoin (s:=1) (a:=502) (b:=503) (walkJoin (s:=1) (a:=251) (b:=251) b3 b4) (walkJoin (s:=503) (a:=251) (b:=252) b5 b6)) (walkJoin (s:=1006) (a:=502) (b:=503) (walkJoin (s:=1006) (a:=251) (b:=251) b7 b8) (walkJoin (s:=1508) (a:=251) (b:=252) b9 b10))) (walkJoin (s:=2011) (a:=1005) (b:=1005) (walkJoin (s:=2011) (a:=502) (b:=503) (walkJoin (s:=2011) (a:=251) (b:=251) b11 b12) (walkJoin (s:=2513) (a:=251) (b:=252) b13 b14)) (walkJoin (s:=3016) (a:=502) (b:=503) (walkJoin (s:=3016) (a:=251) (b:=251) b15 b16) (walkJoin (s:=3518) (a:=251) (b:=252) b17 b18)))) (walkJoin (s:=4021) (a:=2010) (b:=2010) (walkJoin (s:=4021) (a:=1005) (b:=1005) (walkJoin (s:=4021) (a:=502) (b:=503) (walkJoin (s:=4021) (a:=251) (b:=251) b19 b20) (walkJoin (s:=4523) (a:=251) (b:=252) b21 b22)) (walkJoin (s:=5026) (a:=502) (b:=503) (walkJoin (s:=5026) (a:=251) (b:=251) b23 b24) (walkJoin (s:=5528) (a:=251) (b:=252) b25 b26))) (walkJoin (s:=6031) (a:=1005) (b:=1005) (walkJoin (s:=6031) (a:=502) (b:=503) (walkJoin (s:=6031) (a:=251) (b:=251) b27 b28) (walkJoin (s:=6533) (a:=251) (b:=252) b29 b30)) (walkJoin (s:=7036) (a:=502) (b:=503) (walkJoin (s:=7036) (a:=251) (b:=251) b31 b32) (walkJoin (s:=7538) (a:=251) (b:=252) b33 b34)))))
private theorem checkWalkRange_sound:
  ∀n start m,start≤ m → m< start+ n →
   checkWalkRange start n= true → walk12 m tbl56 0 1= true:=by
 intro n
 induction n with
 | zero=> intro start m h1 h2 _;omega
 | succ k ih=>
  intro start m h1 h2 hrun
  simp only[checkWalkRange]at hrun
  split_ifs at hrun with h0
  by_cases heq:m= start
  ·subst heq;exact h0
  ·exact ih (start+ 1) m (by omega) (by omega) hrun
private def tileMaskGo(width:ℕ):ℕ → ℕ → ℕ → ℕ
 | 0,_,acc=> acc
 | fuel+ 1,cur,acc=>
  if cur≥ width then acc
  else tileMaskGo width fuel (cur* 2) (acc ||| (acc<<< cur))
private def tileMask(p pat width:ℕ):ℕ:=
 (tileMaskGo width 12 p pat) &&& ((1<<< width) - 1)
private def full512:ℕ:=(1<<< 512) - 1
private def step4(s c0 c1 c2 c3:ℕ):ℕ×ℕ×ℕ×ℕ:=
 let add:=s &&& (full512 ^^^ (c3 &&& c2))
 let k0:=c0 &&& add
 let k1:=c1 &&& k0
 let k2:=c2 &&& k1
 (c0 ^^^ add,c1 ^^^ k0,c2 ^^^ k1,c3 ||| k2)
private def checkSliceGo(base:ℕ):List (ℕ×ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
 | L,c0,c1,c2,c3=>
  if (c3 &&& c2)== full512 then true
  else match L with
  | []=> false
  | (p,tm)::rest=>
   let s:=(tm>>> (base % p)) &&& full512
   let (n0,n1,n2,n3):=step4 s c0 c1 c2 c3
   checkSliceGo base rest n0 n1 n2 n3
private def checkSliceLoop(tiled:List (ℕ×ℕ)):ℕ → ℕ → Bool
 | _,0=> true
 | base,n+ 1=>
  if checkSliceGo base tiled 0 0 0 0 then checkSliceLoop tiled (base+ 512) n else false
private def checkSlices12(start count:ℕ):Bool:=
 let tiled:=tbl56.map fun pm=> (pm.1,tileMask pm.1 pm.2 (512+ pm.1))
 checkSliceLoop tiled start count
private theorem loopJoin(tiled:List (ℕ×ℕ)) {s a b:ℕ}(ha:checkSliceLoop tiled s a= true)
  (hb:checkSliceLoop tiled (s+512*a) b= true):checkSliceLoop tiled s (a+b)= true:=by
 induction a generalizing s with
 | zero=> simpa using hb
 | succ a ih=>
  rw[checkSliceLoop]at ha
  rw[Nat.succ_add,checkSliceLoop]
  split<;> rename_i h
  ·apply ih
   ·simpa only[h,↓reduceIte] using ha
   ·rwa[show s+512+512*a=s+512*a.succ by omega]
  ·simp[h]at ha
private theorem sliceJoin{s a b:ℕ}(ha:checkSlices12 s a= true)
  (hb:checkSlices12 (s+512*a) b= true):checkSlices12 s (a+b)= true:=
 loopJoin _ ha hb
set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert0:checkSlices12 8041 485= true:=by
 have b3:checkSlices12 8041 60= true:=by decide+kernel
 have b4:checkSlices12 38761 61= true:=by decide+kernel
 have b5:checkSlices12 69993 60= true:=by decide+kernel
 have b6:checkSlices12 100713 61= true:=by decide+kernel
 have b7:checkSlices12 131945 60= true:=by decide+kernel
 have b8:checkSlices12 162665 61= true:=by decide+kernel
 have b9:checkSlices12 193897 61= true:=by decide+kernel
 have b10:checkSlices12 225129 61= true:=by decide+kernel
 exact(sliceJoin (s:=8041) (a:=242) (b:=243) (sliceJoin (s:=8041) (a:=121) (b:=121) (sliceJoin (s:=8041) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=69993) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=131945) (a:=121) (b:=122) (sliceJoin (s:=131945) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=193897) (a:=61) (b:=61) b9 b10)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert1:checkSlices12 256361 485= true:=by
 have b3:checkSlices12 256361 60= true:=by decide+kernel
 have b4:checkSlices12 287081 61= true:=by decide+kernel
 have b5:checkSlices12 318313 60= true:=by decide+kernel
 have b6:checkSlices12 349033 61= true:=by decide+kernel
 have b7:checkSlices12 380265 60= true:=by decide+kernel
 have b8:checkSlices12 410985 61= true:=by decide+kernel
 have b9:checkSlices12 442217 61= true:=by decide+kernel
 have b10:checkSlices12 473449 61= true:=by decide+kernel
 exact(sliceJoin (s:=256361) (a:=242) (b:=243) (sliceJoin (s:=256361) (a:=121) (b:=121) (sliceJoin (s:=256361) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=318313) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=380265) (a:=121) (b:=122) (sliceJoin (s:=380265) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=442217) (a:=61) (b:=61) b9 b10)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert2:checkSlices12 504681 485= true:=by
 have b3:checkSlices12 504681 60= true:=by decide+kernel
 have b4:checkSlices12 535401 61= true:=by decide+kernel
 have b5:checkSlices12 566633 60= true:=by decide+kernel
 have b6:checkSlices12 597353 61= true:=by decide+kernel
 have b7:checkSlices12 628585 60= true:=by decide+kernel
 have b8:checkSlices12 659305 61= true:=by decide+kernel
 have b9:checkSlices12 690537 61= true:=by decide+kernel
 have b10:checkSlices12 721769 61= true:=by decide+kernel
 exact(sliceJoin (s:=504681) (a:=242) (b:=243) (sliceJoin (s:=504681) (a:=121) (b:=121) (sliceJoin (s:=504681) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=566633) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=628585) (a:=121) (b:=122) (sliceJoin (s:=628585) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=690537) (a:=61) (b:=61) b9 b10)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert3:checkSlices12 753001 483= true:=by
 have b3:checkSlices12 753001 60= true:=by decide+kernel
 have b4:checkSlices12 783721 60= true:=by decide+kernel
 have b5:checkSlices12 814441 60= true:=by decide+kernel
 have b6:checkSlices12 845161 61= true:=by decide+kernel
 have b7:checkSlices12 876393 60= true:=by decide+kernel
 have b8:checkSlices12 907113 61= true:=by decide+kernel
 have b9:checkSlices12 938345 60= true:=by decide+kernel
 have b10:checkSlices12 969065 61= true:=by decide+kernel
 exact(sliceJoin (s:=753001) (a:=241) (b:=242) (sliceJoin (s:=753001) (a:=120) (b:=121) (sliceJoin (s:=753001) (a:=60) (b:=60) b3 b4) (sliceJoin (s:=814441) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=876393) (a:=121) (b:=121) (sliceJoin (s:=876393) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=938345) (a:=60) (b:=61) b9 b10)))
private theorem checkSliceLoop_sound(tiled:List (ℕ×ℕ)):
  ∀n start b,b< n →
   checkSliceLoop tiled start n= true →
   checkSliceGo (start+ 512* b) tiled 0 0 0 0= true:=by
 intro n
 induction n with
 | zero=> intro _ _ hb;omega
 | succ k ih=>
  intro start b hb hrun
  simp only[checkSliceLoop]at hrun
  split_ifs at hrun with h0
  cases b with
  | zero=> simpa using h0
  | succ b'=>
   have h:=ih (start+ 512) b' (by omega) hrun
   have heq:start+ 512+ 512* b'= start+ 512* (b'+ 1):=by ring
   exact heq▸ h
private theorem split_of_bit{m f p mask:ℕ}
  (hmem:(p,mask)∈ tbl56) (hbit:mask.testBit (m % p)= true)
  (hsq:p* p≤ f ^ 2* m) (ht:IsTerm (f ^ 2* m)):
  p.Prime∧p∣ f:=by
 obtain⟨hp,hne2,-,-,hval⟩:=tbl56_valid (p,mask) hmem
 obtain⟨hr0,x,hx⟩:=hval (m % p) (Nat.mod_lt m hp.pos) hbit
 have hnd_m:¬p∣ m:=by rw[Nat.dvd_iff_mod_eq_zero];exact hr0
 have hdvd:p∣ x* x+ m % p:=Nat.dvd_of_mod_eq_zero hx
 have hz:((x* x+ m % p:ℕ):ZMod p)= 0:=(ZMod.natCast_eq_zero_iff _ p).mpr hdvd
 push_cast at hz
 rw[ZMod.natCast_mod]at hz
 have hsqz:IsSquare ((-((f ^ 2* m:ℕ):ℤ):ZMod p)):=by
  refine⟨(f:ZMod p)* (x:ZMod p),?_⟩
  push_cast
  linear_combination-(f:ZMod p) ^ 2* hz
 have hpdvd:p∣ f ^ 2* m:=by
  by_contra hnd
  exact ht.2 p hp hne2 hsq hnd hsqz
 rcases hp.dvd_mul.mp hpdvd with hpf2 | hpm
 ·exact⟨hp,hp.dvd_of_dvd_pow hpf2⟩
 ·exact(hnd_m hpm).elim
private theorem walk12_sound{m f:ℕ}
  (hgt:7392< f ^ 2* m) (hf3:3≤ f) (ht:IsTerm (f ^ 2* m)):
  ∀(L:List (ℕ×ℕ)) (cnt prod:ℕ) (acc:Finset ℕ),
   (∀pm∈ L,pm∈ tbl56) →
   (L.map Prod.fst).Pairwise (·< ·) →
   acc.card= cnt →
   (∀q∈ acc,q∈ f.primeFactors) →
   (∀q∈ acc,∀pm∈ L,q< pm.1) →
   (∀q:ℕ,q.Prime → q∣ prod → q∈ acc) →
   prod∣ f →
   walk12 m L cnt prod= true →
   12≤ f.primeFactors.card:=by
 intro L
 induction L with
 | nil=>
  intro cnt prod acc _ _ hcard hsub _ _ _ hwalk
  have:acc.card≤ f.primeFactors.card:=Finset.card_le_card hsub
  simp only[walk12,beq_iff_eq]at hwalk
  omega
 | cons hd rest ih=>
  intro cnt prod acc hsub_tbl hpw hcard hsub hlt_all hprod_acc hprod_f hwalk
  obtain⟨p,mask⟩:=hd
  by_cases h12:cnt= 12
  ·subst h12
   have:acc.card≤ f.primeFactors.card:=Finset.card_le_card hsub
   omega
  ·have hwalk':(if mask.testBit (m % p) then
     let lb:=max 7393 ((max 3 prod) ^ 2* m)
     if p* p≤ lb then walk12 m rest (cnt+ 1) (prod* p) else false
    else walk12 m rest cnt prod)= true:=by
    simpa only[walk12,if_neg h12] using hwalk
   have hrest_tbl:∀pm∈ rest,pm∈ tbl56:=fun pm hpm=> hsub_tbl pm (by simp[hpm])
   have hpw_cons:=List.pairwise_cons.mp hpw
   have hpw_rest:(rest.map Prod.fst).Pairwise (·< ·):=hpw_cons.2
   by_cases hbit:mask.testBit (m % p)= true
   ·rw[if_pos hbit]at hwalk'
    dsimp only at hwalk'
    split_ifs at hwalk' with hple
    have hf0:f≠ 0:=by omega
    have hmax_le:max 3 prod≤ f:=by
     apply max_le hf3
     exact Nat.le_of_dvd (by omega) hprod_f
    have hlb_le:max 7393 ((max 3 prod) ^ 2* m)≤ f ^ 2* m:=by
     apply max_le (by omega)
     exact Nat.mul_le_mul_right m (Nat.pow_le_pow_left hmax_le 2)
    obtain⟨hp,hpf⟩:=split_of_bit (hsub_tbl (p,mask) (by simp)) hbit (hple.trans hlb_le) ht
    have hp_not_acc:p∉ acc:=fun hmem=> (lt_irrefl p) (hlt_all p hmem (p,mask) (by simp))
    have hcop_pp:Nat.Coprime prod p:=by
     rw[Nat.coprime_comm]
     exact hp.coprime_iff_not_dvd.mpr fun hpd=> hp_not_acc (hprod_acc p hp hpd)
    have hpp_f:prod* p∣ f:=hcop_pp.mul_dvd_of_dvd_of_dvd hprod_f hpf
    refine ih (cnt+ 1) (prod* p) (insert p acc) hrest_tbl hpw_rest ?_ ?_ ?_ ?_ hpp_f hwalk'
    ·rw[Finset.card_insert_of_notMem hp_not_acc,hcard]
    ·intro q hq
     rcases Finset.mem_insert.mp hq with rfl | hqa
     ·exact Nat.mem_primeFactors.mpr ⟨hp,hpf,hf0⟩
     ·exact hsub q hqa
    ·intro q hq pm hpm
     rcases Finset.mem_insert.mp hq with rfl | hqa
     ·exact hpw_cons.1 pm.1 (List.mem_map.mpr ⟨pm,hpm,rfl⟩)
     ·exact hlt_all q hqa pm (by simp[hpm])
    ·intro q hq hqd
     rcases hq.dvd_mul.mp hqd with hq1 | hq2
     ·exact Finset.mem_insert_of_mem (hprod_acc q hq hq1)
     ·have heq:q= p:=(Nat.prime_dvd_prime_iff_eq hq hp).mp hq2
      exact heq▸ Finset.mem_insert_self p acc
   ·have hbf:mask.testBit (m % p)= false:=Bool.eq_false_iff.mpr hbit
    rw[hbf]at hwalk'
    simp only[Bool.false_eq_true,↓reduceIte]at hwalk'
    exact ih cnt prod acc hrest_tbl hpw_rest hcard hsub
     (fun q hq pm hpm=> hlt_all q hq pm (by simp[hpm])) hprod_acc hprod_f hwalk'
private theorem testBit_full512{i:ℕ}(hi:i< 512):full512.testBit i= true:=by
 unfold full512
 rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
 exact decide_eq_true hi
private theorem tileMask_testBit(p pat width:ℕ) (hp:0< p) (hpat:pat< 2 ^ p)
  (hw:width≤ p* 2 ^ 12):
  ∀i< width,(tileMask p pat width).testBit i= pat.testBit (i % p):=by
 intro i hi
 dsimp[tileMask]
 rw[Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
   decide_eq_true hi,Bool.and_true]
 have hgo:∀fuel cur acc:ℕ,0< cur → p∣ cur →
   (∀j< cur,acc.testBit j= pat.testBit (j % p)) →
   (∀j≥ cur,acc.testBit j= false) →
   width≤ cur* 2 ^ fuel →
   ∀j< width,(tileMaskGo width fuel cur acc).testBit j= pat.testBit (j % p):=by
  intro fuel
  induction fuel with
  | zero=>
   intro cur acc _ _ hlt _ hw' j hj
   simp only[tileMaskGo]
   exact hlt j (by omega)
  | succ f ih=>
   intro cur acc hcur hpd hlt hge hw' j hj
   simp only[tileMaskGo]
   split_ifs with hcw
   ·exact hlt j (by omega)
   ·apply ih (cur* 2) (acc ||| (acc<<< cur)) (by omega) (dvd_mul_of_dvd_left hpd 2)
    ·intro k hk
     rw[Nat.testBit_or,Nat.testBit_shiftLeft]
     by_cases hkc:k< cur
     ·have hnot:¬(cur≤ k):=by omega
      simp[hnot,hlt k hkc]
     ·have hge':cur≤ k:=by omega
      have hsub:k - cur< cur:=by omega
      have hmod:(k - cur) % p= k % p:=by
       obtain⟨q,hq⟩:=hpd
       have hk_eq:k= (k - cur)+ p* q:=by omega
       conv_rhs=> rw[hk_eq,Nat.add_mul_mod_self_left]
      simp[hge',hge k hge',hlt (k - cur) hsub,hmod]
    ·intro k hk
     rw[Nat.testBit_or,Nat.testBit_shiftLeft]
     have h1:k≥ cur:=by omega
     have h2:k - cur≥ cur:=by omega
     simp[h1,hge k h1,hge (k - cur) h2]
    ·have:cur* 2 ^ (f+ 1)= (cur* 2)* 2 ^ f:=by ring
     omega
    ·exact hj
 have hlt0:∀j< p,pat.testBit j= pat.testBit (j % p):=fun j hj=> by
  rw[Nat.mod_eq_of_lt hj]
 have hge0:∀j≥ p,pat.testBit j= false:=fun j hj=>
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) hj))
 exact hgo 12 p pat hp (dvd_refl p) hlt0 hge0 hw i hi
private def bitVal(c0 c1 c2 c3 i:ℕ):ℕ:=
 (if c0.testBit i then 1 else 0)+
 2* (if c1.testBit i then 1 else 0)+
 4* (if c2.testBit i then 1 else 0)+
 8* (if c3.testBit i then 1 else 0)
private theorem step4_val(s c0 c1 c2 c3 i:ℕ) (hi:i< 512)
  (hle:bitVal c0 c1 c2 c3 i≤ 12):
  bitVal (step4 s c0 c1 c2 c3).1 (step4 s c0 c1 c2 c3).2.1
   (step4 s c0 c1 c2 c3).2.2.1 (step4 s c0 c1 c2 c3).2.2.2 i=
  min 12 (bitVal c0 c1 c2 c3 i+ if s.testBit i then 1 else 0):=by
 dsimp only[step4,bitVal]at hle ⊢
 simp only[Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,testBit_full512 hi]
 cases h0:c0.testBit i<;> cases h1:c1.testBit i<;> cases h2:c2.testBit i<;>
  cases h3:c3.testBit i<;> cases h4:s.testBit i<;> simp_all
private theorem checkSliceGo_sound(base i:ℕ) (hi:i< 512):
  ∀(L:List (ℕ×ℕ)) (c0 c1 c2 c3:ℕ),
   (∀pm∈ L,pm∈ tbl56) →
   bitVal c0 c1 c2 c3 i≤ 12 →
   checkSliceGo base (L.map fun pm=> (pm.1,tileMask pm.1 pm.2 (512+ pm.1))) c0 c1 c2 c3= true →
   12≤ bitVal c0 c1 c2 c3 i+ (L.filter fun pm=> pm.2.testBit ((base+ i) % pm.1)).length:=by
 intro L
 induction L with
 | nil=>
  intro c0 c1 c2 c3 _ _ hchk
  simp only[List.map_nil,checkSliceGo]at hchk
  split_ifs at hchk with hdone
  have heq:(c3 &&& c2)= full512:=beq_iff_eq.mp hdone
  have hbit:(c3 &&& c2).testBit i= true:=by rw[heq];exact testBit_full512 hi
  rw[Nat.testBit_and,Bool.and_eq_true]at hbit
  dsimp[bitVal]
  simp[hbit.1,hbit.2]
 | cons hd rest ih=>
  intro c0 c1 c2 c3 hsub hle hchk
  obtain⟨p,mask⟩:=hd
  simp only[List.map_cons,checkSliceGo]at hchk
  split_ifs at hchk with hdone
  ·have heq:(c3 &&& c2)= full512:=beq_iff_eq.mp hdone
   have hbit:(c3 &&& c2).testBit i= true:=by rw[heq];exact testBit_full512 hi
   rw[Nat.testBit_and,Bool.and_eq_true]at hbit
   dsimp[bitVal]
   simp only[hbit.1,hbit.2,↓reduceIte]
   omega
  ·set s:=(tileMask p mask (512+ p)>>> (base % p)) &&& full512
   have hsub_hd:=hsub (p,mask) (by simp)
   obtain⟨hp,_,hp269,hpat,_⟩:=tbl56_valid (p,mask) hsub_hd
   have hs_bit:s.testBit i= mask.testBit ((base+ i) % p):=by
    dsimp[s]
    rw[Nat.testBit_and,testBit_full512 hi,Bool.and_true,Nat.testBit_shiftRight]
    have hlt:base % p+ i< 512+ p:=by
     have:base % p< p:=Nat.mod_lt base hp.pos
     omega
    have hw:512+ p≤ p* 2 ^ 12:=by have:=hp.two_le;omega
    rw[tileMask_testBit p mask (512+ p) hp.pos hpat hw _ hlt]
    have hmod:(base % p+ i) % p= (base+ i) % p:=by
     rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
    rw[hmod]
   have hstep:=step4_val s c0 c1 c2 c3 i hi hle
   have hle':bitVal (step4 s c0 c1 c2 c3).1 (step4 s c0 c1 c2 c3).2.1
     (step4 s c0 c1 c2 c3).2.2.1 (step4 s c0 c1 c2 c3).2.2.2 i≤ 12:=by
    rw[hstep];exact Nat.min_le_left _ _
   have hih:=ih _ _ _ _ (fun pm hpm=> hsub pm (by simp[hpm])) hle' hchk
   rw[hstep,hs_bit]at hih
   have hmin_le:min 12 (bitVal c0 c1 c2 c3 i+ if mask.testBit ((base+ i) % p) then 1 else 0)≤
     bitVal c0 c1 c2 c3 i+ if mask.testBit ((base+ i) % p) then 1 else 0:=Nat.min_le_right _ _
   simp only[List.filter_cons]
   cases hmb:mask.testBit ((base+ i) % p)<;> simp_all<;> omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem large_or_twelve{m f:ℕ}
  (hgt:7392< f ^ 2* m) (hf1:1< f) (hf_odd:Odd f) (_hcop:Nat.Coprime f m)
  (ht:IsTerm (f ^ 2* m)):
  1000000≤ m∨12≤ f.primeFactors.card:=by
 by_cases hm:1000000≤ m
 ·exact Or.inl hm
 ·right
  have hm_pos:0< m:=by
   by_contra h0
   have hm0:m= 0:=by omega
   rw[hm0,mul_zero]at hgt
   omega
  have hf3:3≤ f:=by
   obtain⟨k,hk⟩:=hf_odd
   omega
  by_cases hsmall:m≤ 8040
  ·have hwalk:=checkWalkRange_sound 8040 1 m (by omega) (by omega) small_walk_cert
   exact walk12_sound hgt hf3 ht tbl56 0 1 ∅ (fun _ h=> h) tbl56_lt rfl
    (fun _ h=> (Finset.notMem_empty _ h).elim)
    (fun _ h=> (Finset.notMem_empty _ h).elim)
    (fun q hq hq1=> (hq.not_dvd_one hq1).elim) (one_dvd f) hwalk
  ·have hm_ge:8041≤ m:=by omega
   let b:=(m - 8041)/ 512
   let i:=(m - 8041) % 512
   have hi:i< 512:=Nat.mod_lt _ (by decide)
   have hb_lt:b< 1938:=by dsimp[b];omega
   have hbase_eq:8041+ 512* b+ i= m:=by
    dsimp[b,i];have:=Nat.div_add_mod (m - 8041) 512;omega
   let tiled:=tbl56.map fun pm=> (pm.1,tileMask pm.1 pm.2 (512+ pm.1))
   have hchk:checkSliceGo (8041+ 512* b) tiled 0 0 0 0= true:=by
    by_cases h1:b< 485
    ·exact checkSliceLoop_sound tiled 485 8041 b h1 slice12_cert0
    ·by_cases h2:b< 970
     ·have h:=checkSliceLoop_sound tiled 485 (8041+ 512* 485) (b - 485) (by omega) slice12_cert1
      have heq:8041+ 512* 485+ 512* (b - 485)= 8041+ 512* b:=by omega
      exact heq▸ h
     ·by_cases h3:b< 1455
      ·have h:=checkSliceLoop_sound tiled 485 (8041+ 512* 970) (b - 970) (by omega) slice12_cert2
       have heq:8041+ 512* 970+ 512* (b - 970)= 8041+ 512* b:=by omega
       exact heq▸ h
      ·have h:=checkSliceLoop_sound tiled 483 (8041+ 512* 1455) (b - 1455) (by omega) slice12_cert3
       have heq:8041+ 512* 1455+ 512* (b - 1455)= 8041+ 512* b:=by omega
       exact heq▸ h
   have hlen:=checkSliceGo_sound (8041+ 512* b) i hi tbl56 0 0 0 0 (fun _ h=> h)
    (by dsimp[bitVal];simp) hchk
   rw[hbase_eq]at hlen
   have hbv0:bitVal 0 0 0 0 i= 0:=by dsimp[bitVal];simp
   rw[hbv0,zero_add]at hlen
   set F:=tbl56.filter (fun pm=> pm.2.testBit (m % pm.1))
   have hnodup_tbl:(tbl56.map Prod.fst).Nodup:=tbl56_lt.imp fun h=> ne_of_lt h
   have hnodupF:(F.map Prod.fst).Nodup:=
    hnodup_tbl.sublist ((List.filter_sublist).map Prod.fst)
   let S:Finset ℕ:=(F.map Prod.fst).toFinset
   have hScard:12≤ S.card:=by
    rw[List.toFinset_card_of_nodup hnodupF,List.length_map]
    exact hlen
   have hSsub:S⊆ f.primeFactors:=by
    intro p hpS
    have hpL:=List.mem_toFinset.mp hpS
    obtain⟨pm,hpmF,rfl⟩:=List.mem_map.mp hpL
    obtain⟨hpm_tbl,hbit⟩:=List.mem_filter.mp hpmF
    obtain⟨hpr,_,hp269,_,_⟩:=tbl56_valid pm hpm_tbl
    have hsq:pm.1* pm.1≤ f ^ 2* m:=by nlinarith
    obtain⟨hpr',hpf⟩:=split_of_bit hpm_tbl hbit hsq ht
    exact Nat.mem_primeFactors.mpr ⟨hpr',hpf,by omega⟩
   exact hScard.trans (Finset.card_le_card hSsub)
end A309129SmallFgt1
namespace A309129Fgt1
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators
noncomputable section
private def spanI(L R:ℝ):=Icc ⌈L⌉ ⌊R⌋
private theorem mem_spanI{x:ℤ} {L R:ℝ}:
  x∈ spanI L R ↔ L≤ (x:ℝ)∧(x:ℝ)≤ R:=by
 simp[spanI,Int.ceil_le,Int.le_floor]
private theorem span_count(L R:ℝ) (h:L≤ R):
  |((spanI L R).card:ℝ) - (R-L)|≤ 1:=by
 have ha:=Int.ceil_lt_add_one L
 have hb:=Int.lt_floor_add_one R
 have hd:=Int.floor_le R
 have he:=Int.le_ceil L
 have hl:⌈L⌉≤ ⌊R⌋+ 1:=by
  rw[Int.ceil_le]
  push_cast
  linarith
 have hh:=Int.card_Icc_of_le _ _ hl
 have eq:((spanI L R).card:ℝ)= (⌊R⌋:ℝ)+1-⌈L⌉:=by
  dsimp[spanI]
  exact_mod_cast hh
 rw[eq,abs_le]
 constructor<;> linarith
private theorem residue_count(L R:ℝ) (h:L≤ R) (d:ℕ) (hd:0< d) (r:ℤ):
  |(((spanI L R).filter fun x:ℤ=> (x:ZMod d)= r).card:ℝ) - (R-L)/d|≤ 1:=by
 have hd':(0:ℝ)< d:=by exact_mod_cast hd
 have hdi:(d:ℤ)≠ 0:=by omega
 have aux (i:ℤ):
   i∈ spanI ((L-r)/d) ((R-r)/d) ↔ r+d*i∈ spanI L R:=by
  rw[mem_spanI,mem_spanI,div_le_iff₀ hd',le_div_iff₀ hd']
  push_cast
  constructor<;> rintro⟨hl,hr⟩<;> constructor<;> nlinarith
 have he:(spanI ((L-r)/d) ((R-r)/d)).card=
   ((spanI L R).filter fun x:ℤ=> (x:ZMod d)= r).card:=by
  apply Finset.card_bij (fun i _=> r+d*i)
  ·intro i hi
   refine mem_filter.mpr ⟨(aux i).mp hi,?_⟩
   simp
  ·intro i _ j _ hij
   exact mul_left_cancel₀ hdi (add_left_cancel hij)
  ·intro x hx
   obtain⟨hx,hr⟩:=mem_filter.mp hx
   obtain⟨i,hi⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub r x d).mp hr.symm
   have hh:r+d*i=x:=by omega
   exact⟨i,(aux i).mpr (hh.symm▸ hx),hh⟩
 rw[← he,show(R-L)/(d:ℝ)=(R-r)/d-(L-r)/d by ring]
 exact span_count _ _ (div_le_div_of_nonneg_right (by linarith) hd'.le)
private theorem crt_shift{p d:ℕ}(hp:p.Prime) (hd:¬p∣ d)
  (r:ℤ) (z:ZMod p):
  ∃t:ℤ,∀x:ℤ,((x:ZMod d)= r∧(x:ZMod p)= z) ↔
   (x:ZMod (d*p))= t:=by
 let:Fact p.Prime:=⟨hp⟩
 have hn:(d:ZMod p)≠ 0:=mt (ZMod.natCast_eq_zero_iff d p).mp hd
 let w:=(z-r)/(d:ZMod p)
 let t:ℤ:=r+ d*(w.val:ℤ)
 have he:(t:ZMod p)= z:=by
  simp only[t,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  dsimp[w]
  field_simp
  ring
 have he':(t:ZMod d)= r:=by simp[t]
 have hc:(d:ℤ).natAbs.Coprime (p:ℤ).natAbs:=by
  simpa using (hp.coprime_iff_not_dvd.mpr hd).symm
 refine⟨t,fun x=> ?_⟩
 rw[← he',← he,ZMod.intCast_eq_intCast_iff,ZMod.intCast_eq_intCast_iff,
   ZMod.intCast_eq_intCast_iff,Int.modEq_and_modEq_iff_modEq_mul hc,Nat.cast_mul]
private def good(B:∀p:ℕ,Finset (ZMod p)) (S:Finset ℕ) (L R:ℝ)
  (d:ℕ) (r:ℤ):=(spanI L R).filter fun x:ℤ=>
   (x:ZMod d)= r∧∀p∈ S,(x:ZMod p)∉ B p
private theorem sieve(B:∀p:ℕ,Finset (ZMod p)) (L R:ℝ) (hl:L≤ R)
  (S:Finset ℕ) (hS:∀p∈ S,p.Prime)
  (d:ℕ) (hd:0< d) (hc:∀p∈ S,¬p∣ d) (r:ℤ):
  |((good B S L R d r).card:ℝ) - (R-L)/d*∏p∈ S,(1-((B p).card:ℝ)/p)|≤
  ∏p∈ S,(1+((B p).card:ℝ)):=by
 induction S using Finset.induction_on generalizing d r with
 | empty=> simpa[good] using residue_count L R hl d hd r
 | @insert p S hp ih=>
  have hp':=hS p (mem_insert_self _ _)
  have hS':∀q∈ S,q.Prime:=fun q hq=> hS q (mem_insert_of_mem hq)
  have hc':∀q∈ S,¬q∣ d:=fun q hq=> hc q (mem_insert_of_mem hq)
  have hcp:∀q∈ S,¬q∣ d*p:=by
   intro q hq hh
   have h:=(hS' q hq).dvd_mul.mp hh
   have he:=(Nat.prime_dvd_prime_iff_eq (hS' q hq) hp').mp (h.resolve_left (hc' q hq))
   exact hp (he▸ hq)
  let T:=good B S L R d r
  let F (z:ZMod p):=T.filter fun x:ℤ=> (x:ZMod p)=z
  let M:=(R-L)/d*∏q∈ S,(1-((B q).card:ℝ)/q)
  let E:=∏q∈ S,(1+((B q).card:ℝ))
  have hf (z:ZMod p):|((F z).card:ℝ) - M/p|≤ E:=by
   obtain⟨t,ht⟩:=crt_shift hp' (hc p (mem_insert_self _ _)) r z
   have he:F z= good B S L R (d*p) t:=by
    ext x
    simp only[F,T,good,mem_filter,← ht]
    tauto
   rw[he,show M/p=(R-L)/((d*p:ℕ):ℝ)*∏q∈ S,(1-((B q).card:ℝ)/q) by
    unfold M;push_cast;ring]
   exact ih hS' (d*p) (Nat.mul_pos hd hp'.pos) hcp t
  have htot:(good B (insert p S) L R d r).card+∑z∈ B p,(F z).card= T.card:=by
   have he:good B (insert p S) L R d r= T.filter (fun x:ℤ=> (x:ZMod p)∉ B p):=by
    ext x
    simp only[T,good,mem_filter,Finset.forall_mem_insert]
    tauto
   rw[he,show∑z∈ B p,(F z).card= (T.filter fun x:ℤ=> (x:ZMod p)∈ B p).card from
    sum_card_fiberwise_eq_card_filter T (B p) (fun x:ℤ=> (x:ZMod p)),add_comm]
   exact card_filter_add_card_filter_not _
  have ht:((good B (insert p S) L R d r).card:ℝ)+
    ∑z∈ B p,((F z).card:ℝ)= T.card:=by exact_mod_cast htot
  have hs:|∑z∈ B p,(((F z).card:ℝ) - M/p)|≤ (B p).card* E:=by
   refine(abs_sum_le_sum_abs _ _).trans ?_
   simpa using sum_le_sum (s:=B p) (fun z _=> hf z)
  have h0:|(T.card:ℝ)-M|≤ E:=ih hS' d hd hc' r
  rw[prod_insert hp,prod_insert hp]
  have eq:((good B (insert p S) L R d r).card:ℝ) - (R-L)/d*
    ((1-((B p).card:ℝ)/p)*∏q∈ S,(1-((B q).card:ℝ)/q))=
    ((T.card:ℝ)-M) -∑z∈ B p,(((F z).card:ℝ) - M/p):=by
   rw[sum_sub_distrib,sum_const,nsmul_eq_mul,← ht]
   unfold M
   ring
  rw[eq]
  exact(abs_sub _ _).trans ((add_le_add h0 hs).trans_eq (by dsimp[E];ring))
private theorem sieve_bound(B:∀p:ℕ,Finset (ZMod p)) (L R:ℝ) (hl:L≤ R)
  (S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p)
  (hb:∀p∈ S,(B p).card≤ 2):
  (R-L)*(∏p∈ S,(1-2/(p:ℝ)))≤
   ((good B S L R 1 0).card:ℝ)+ 3^S.card:=by
 have hh:=sieve B L R hl S (fun p hp=> (hS p hp).1) 1 (by decide)
  (fun p hp=> (hS p hp).1.not_dvd_one) 0
 rw[Nat.cast_one,div_one,abs_le]at hh
 have h0 (p:ℕ) (hp:p∈ S):(3:ℝ)≤ p:=by exact_mod_cast (hS p hp).2
 have h1:(∏p∈ S,(1-2/(p:ℝ)))≤∏p∈ S,(1-((B p).card:ℝ)/p):=by
  refine prod_le_prod ?_ ?_
  ·intro p hp
   have:=h0 p hp
   rw[sub_nonneg,div_le_iff₀ (by linarith:0< (p:ℝ))]
   linarith
  ·intro p hp
   exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hb p hp)
    (Nat.cast_nonneg _)) _
 have h2:(∏p∈ S,(1+((B p).card:ℝ)))≤ (3:ℝ)^S.card:=by
  rw[← prod_const]
  apply prod_le_prod (by intros;positivity)
  intro p hp
  have h:((B p).card:ℝ)≤ 2:=by exact_mod_cast hb p hp
  linarith
 exact(mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl)).trans (by linarith only[hh.1,h2])
private def weight(p:ℕ):ℝ:=((p:ℝ)-2)^2/(9*p)
private theorem weight_pos(p:ℕ) (hp:3≤ p):0< weight p:=by
 have:(3:ℝ)≤ p:=by exact_mod_cast hp
 unfold weight
 exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)
private theorem weight_prod(S:Finset ℕ) (hS:∀p∈ S,3≤ p):
  (∏p∈ S,weight p)* ((3:ℝ)^S.card)^2=
  (∏p∈ S,(p:ℝ))* (∏p∈ S,(1-2/(p:ℝ)))^2:=by
 rw[← prod_const,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
 apply prod_congr rfl
 intro p hp
 have h:(0:ℝ)< p:=by exact_mod_cast (show 0<p by have:=hS p hp;omega)
 unfold weight
 field_simp
 ring
private theorem weight_min(S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p)
  (T:Finset ℕ) (c:ℝ) (hc:0< c)
  (hT:∀p∈ T,0≤ weight p∧weight p≤ c)
  (hout:∀p∈ S,p∉ T → c≤ weight p):
  (∏p∈ T,weight p)/ c^T.card≤ (∏p∈ S,weight p)/ c^S.card:=by
 let g (p:ℕ):=weight p/ c
 have h:∏p∈ T,g p≤∏p∈ S,g p:=by
  calc
    _≤∏p∈ S∩ T,g p:=by
      apply prod_le_prod_of_subset_of_le_one (inter_subset_right)
      ·exact fun p hp=> div_nonneg (hT p hp).1 hc.le
      ·exact fun p hp _=> (div_le_one hc).mpr (hT p hp).2
    _≤ _:=by
      apply prod_le_prod_of_subset_of_one_le (inter_subset_left)
      ·exact fun p hp=> div_nonneg (weight_pos p (hS p (mem_inter.mp hp).1).2).le hc.le
      · intro p hp hn
        exact(one_le_div hc).mpr (hout p hp (fun ht=> hn (mem_inter.mpr ⟨hp,ht⟩)))
 simpa only[g,prod_div_distrib,prod_const] using h
private theorem weight_all(S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p):
  (1:ℝ)/420≤∏p∈ S,weight p:=by
 let T:Finset ℕ:={3,5,7,11}
 have hw:=weight_min S hS T 1 (by norm_num) (by
  simp[T,weight]
  norm_num) (by
  intro p hp hn
  obtain⟨hp',hp3⟩:=hS p hp
  have hu:13≤ p:=by
   by_contra! h
   have hh:∀n∈ Finset.range 13,Nat.Prime n → 3≤ n → n∈ T:=by
    unfold T
    decide+kernel
   exact hn (hh p (mem_range.mpr h) hp' hp3)
  have h:(13:ℝ)≤ p:=by exact_mod_cast hu
  unfold weight
  rw[le_div_iff₀ (by linarith:0< 9*(p:ℝ))]
  nlinarith)
 rw[one_pow,one_pow,div_one,div_one]at hw
 refine le_trans ?_ hw
 norm_num[T,weight]
set_option maxHeartbeats 1500000 in
private theorem weight_many(S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p)
  (hs:12≤ S.card):(3:ℝ)/2≤∏p∈ S,weight p:=by
 let T:Finset ℕ:={3,5,7,11,13,17,19,23,29,31,37}
 have hw:=weight_min S hS T 4 (by norm_num) (by
  norm_num[T,weight]) (by
  intro p hp hn
  obtain⟨hp',hp3⟩:=hS p hp
  have hu:41≤ p:=by
   by_contra! h
   have hh:∀n∈ Finset.range 41,Nat.Prime n → 3≤ n → n∈ T:=by
    unfold T
    decide+kernel
   exact hn (hh p (mem_range.mpr h) hp' hp3)
  have h:(41:ℝ)≤ p:=by exact_mod_cast hu
  unfold weight
  rw[le_div_iff₀ (by linarith:0< 9*(p:ℝ))]
  nlinarith)
 have he:T.card= 11:=by unfold T;decide
 rw[he,div_le_div_iff₀ (by norm_num) (by positivity)]at hw
 have hh:(4:ℝ)^12≤ 4^S.card:=pow_le_pow_right₀ (by norm_num) hs
 have h0:(3:ℝ)/8≤∏p∈ T,weight p:=by norm_num[T,weight]
 linarith only[hw,mul_le_mul h0 hh (by norm_num) (by linarith)]
private theorem sieve_two(B:∀p:ℕ,Finset (ZMod p)) (L R:ℝ) (hl:L≤ R)
  {f:ℕ}(S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p)
  (hf:∏p∈ S,p= f) (hn:2≤ S.card)
  (hb:∀p∈ S,(B p).card≤ 2)
  (hW:600*(f:ℝ)≤ (R-L)^2∨12≤ S.card∧9*(f:ℝ)≤ 10*(R-L)^2):
  ∃i:ℤ,i≠ 0∧i∈ spanI L R∧∀p∈ S,(i:ZMod p)∉ B p:=by
 let G:=good B S L R 1 0
 have he:∃i∈ G,i≠ 0:=by
  by_contra! h
  have hc:G.card≤ 1:=card_le_one.mpr (fun x hx y hy=> (h x hx).trans (h y hy).symm)
  have hh:=sieve_bound B L R hl S hS hb
  let M:ℝ:=∏p∈ S,(1-2/(p:ℝ))
  let E:ℝ:=3^S.card
  have h0:(0:ℝ)≤ M:=by
   apply prod_nonneg
   intro p hp
   have h:(3:ℝ)≤ p:=by exact_mod_cast (hS p hp).2
   rw[sub_nonneg,div_le_iff₀ (by linarith:0< (p:ℝ))]
   linarith
  have h1:(9:ℝ)≤ E:=by
   exact le_trans (by norm_num:(9:ℝ)≤ 3^2) (pow_le_pow_right₀ (by norm_num) hn)
  have hc':(G.card:ℝ)≤ 1:=by exact_mod_cast hc
  have h2:(R-L)*M≤ 1+E:=hh.trans (add_le_add_left hc' _)
  have h3:(R-L)^2*M^2≤ (1+E)^2:=by
   rw[← mul_pow]
   exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hl) h0) h2 _
  have h4:(∏p∈ S,weight p)*E^2= (f:ℝ)*M^2:=by
   have hw:=weight_prod S (fun p hp=> (hS p hp).2)
   rw[← Nat.cast_prod,hf]at hw
   exact hw
  rcases hW with h|⟨hs,h⟩
  ·have h5:=mul_le_mul_of_nonneg_right (weight_all S hS) (sq_nonneg E)
   rw[h4]at h5
   nlinarith only[h1,h5,h3,mul_le_mul_of_nonneg_right h (sq_nonneg M)]
  ·have h5:=mul_le_mul_of_nonneg_right (weight_many S hS hs) (sq_nonneg E)
   rw[h4]at h5
   nlinarith only[h1,h5,h3,mul_le_mul_of_nonneg_right h (sq_nonneg M)]
 obtain⟨i,hi,hi'⟩:=he
 exact⟨i,hi',(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
private theorem residue_loss{p d:ℕ}(hp:p.Prime) (hd:¬p∣ d) (r:ℤ)
  (B:Finset (ZMod p)) {n k:ℕ}(hk:n< k*p):
  (((spanI 0 n).filter fun i:ℤ=> ((r+ d*i:ℤ):ZMod p)∈ B).card)≤ B.card*k:=by
 let:Fact p.Prime:=⟨hp⟩
 have hn:(d:ZMod p)≠ 0:=mt (ZMod.natCast_eq_zero_iff d p).mp hd
 rw[← sum_card_fiberwise_eq_card_filter (spanI 0 n) B (fun i:ℤ=> ((r+d*i:ℤ):ZMod p))]
 rw[← smul_eq_mul,← sum_const]
 apply sum_le_sum
 intro z _
 let w:=(z-r)/(d:ZMod p)
 have he (i:ℤ):((r+d*i:ℤ):ZMod p)=z ↔ (i:ZMod p)=(w.val:ℤ):=by
  simp only[Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  dsimp[w]
  rw[eq_div_iff hn,mul_comm (i:ZMod p)]
  constructor<;> intro h<;> linear_combination h
 simp_rw[he]
 have h:=(abs_le.mp (residue_count 0 n (by positivity) p hp.pos (w.val:ℤ))).2
 have h1:(n:ℝ)/p< k:=by
  rw[div_lt_iff₀ (by exact_mod_cast hp.pos:0< (p:ℝ))]
  exact_mod_cast hk
 apply Nat.le_of_lt_succ
 apply Nat.cast_lt (α:=ℝ) |>.mp
 push_cast at h ⊢
 rw[sub_zero]at h
 linarith
private theorem avoid_residues(B:∀p:ℕ,Finset (ZMod p)) (S:Finset ℕ)
  (hS:∀p∈ S,p.Prime∧3≤ p) (hb:∀p∈ S,(B p).card≤ 2):
  ∃r:ℤ,∀p∈ S,(r:ZMod p)∉ B p:=by
 induction S using Finset.induction_on with
 | empty=> exact⟨0,by simp⟩
 | @insert p S hp ih=>
  obtain⟨r,hr⟩:=ih (fun q hq=> hS q (mem_insert_of_mem hq))
   (fun q hq=> hb q (mem_insert_of_mem hq))
  obtain⟨hp',hp3⟩:=hS p (mem_insert_self _ _)
  let:Fact p.Prime:=⟨hp'⟩
  obtain⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card
   (show(B p).card< (univ:Finset (ZMod p)).card by
    rw[card_univ,ZMod.card]
    have:=hb p (mem_insert_self _ _)
    omega)
  have hd:¬p∣∏q∈ S,q:=by
   intro hd
   obtain⟨q,hq,h⟩:=(hp'.prime.dvd_finsetProd_iff _).mp hd
   have he:=(Nat.prime_dvd_prime_iff_eq hp' (hS q (mem_insert_of_mem hq)).1).mp h
   exact hp (he▸ hq)
  obtain⟨t,ht⟩:=crt_shift hp' hd r z
  obtain⟨ht',he⟩:=(ht t).mpr rfl
  refine⟨t,fun q hq=> ?_⟩
  rcases mem_insert.mp hq with rfl|hq
  ·rwa[he]
  have hq':=dvd_prod_of_mem (fun x:ℕ=> x) hq
  have hh:(t:ZMod q)= r:=
   (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr
    ((Int.natCast_dvd_natCast.mpr hq').trans
     ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht'))
  rw[hh]
  exact hr _ hq
private theorem start_span{L R:ℝ} {d n:ℕ}(hd:0<d)
  (h:((n:ℝ)+1)*d≤ R-L) (r:ℤ):
  ∃a:ℤ,((d:ℤ)∣ a-r)∧∀i∈ spanI 0 n,a+d*i∈ spanI L R:=by
 have hd':(0:ℝ)< d:=by exact_mod_cast hd
 let j:=⌈(L-r)/d⌉
 have h1:=(div_le_iff₀ hd').mp (Int.le_ceil ((L-r)/d))
 have h2:(j:ℝ)-1< (L-r)/d:=by dsimp[j];linarith[Int.ceil_lt_add_one ((L-r)/d)]
 have h3:=(lt_div_iff₀ hd').mp h2
 refine⟨r+d*j,⟨j,by ring⟩,fun i hi=> ?_⟩
 obtain⟨hi0,hi1⟩:=mem_spanI.mp hi
 rw[mem_spanI]
 push_cast
 change L - r≤ (j:ℝ)*d at h1
 constructor<;> nlinarith
private theorem not_dvd_rest{p:ℕ}(hp:p.Prime) {S:Finset ℕ}
  (hS:∀q∈ S,q.Prime) (hn:p∉ S):¬p∣∏q∈ S,q:=by
 intro hd
 obtain⟨q,hq,h⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
 have he:=(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp h
 exact hn (he▸ hq)
private theorem sieve_short(B:∀p:ℕ,Finset (ZMod p)) (L R:ℝ)
  (S:Finset ℕ) (hS:∀p∈ S,p.Prime∧3≤ p)
  (hb:∀p∈ S,(B p).card≤ 2)
  {p q:ℕ}(hp:p∈ S) (hq:q∈ S) (hq5:5≤ q)
  (hbp:(B p).card≤ 1) (hw:5* (∏v∈ (S.erase p).erase q,(v:ℝ))≤ R-L):
  ∃i∈ spanI L R,∀v∈ S,(i:ZMod v)∉ B v:=by
 let T:=(S.erase p).erase q
 let d:=∏v∈ T,v
 have hsub:T⊆ S:=(erase_subset _ _).trans (erase_subset _ _)
 have ht:=fun v hv=> hS v (hsub hv)
 have hd:0< d:=prod_pos (fun v hv=> (ht v hv).1.pos)
 have hdp:¬p∣ d:=not_dvd_rest (hS p hp).1 (fun v hv=> (ht v hv).1)
  (fun h=> notMem_erase p S (mem_erase.mp h).2)
 have hdq:¬q∣ d:=not_dvd_rest (hS q hq).1 (fun v hv=> (ht v hv).1)
  (notMem_erase _ _)
 obtain⟨r,hr⟩:=avoid_residues B T ht (fun v hv=> hb v (hsub hv))
 obtain⟨a,ha,ha'⟩:=start_span (L:=L) (R:=R) (n:=4) hd
  (by dsimp[d,T];push_cast;norm_num;exact hw) r
 let F (v:ℕ):=(spanI 0 4).filter fun i:ℤ=> ((a+d*i:ℤ):ZMod v)∈ B v
 have h1:(F p).card≤ 2:=by
  refine(residue_loss (hS p hp).1 hdp a (B p) (n:=4) (k:=2)
   (by have:=(hS p hp).2;omega)).trans ?_
  omega
 have h2:(F q).card≤ 2:=by
  refine(residue_loss (hS q hq).1 hdq a (B q) (n:=4) (k:=1) (by omega)).trans ?_
  have:=hb q hq
  omega
 have hsmall:(F p∪ F q).card< (spanI 0 4).card:=by
  have hc:(spanI 0 4).card= 5:=by norm_num[spanI,Int.card_Icc];rfl
  have:=card_union_le (F p) (F q)
  omega
 obtain⟨i,hi,hn⟩:=exists_mem_notMem_of_card_lt_card hsmall
 refine⟨a+d*i,ha' i hi,fun v hv=> ?_⟩
 by_cases hvp:v=p
 ·subst v
  exact fun h=> hn (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
 by_cases hvq:v=q
 ·subst v
  exact fun h=> hn (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
 have hvT:v∈ T:=mem_erase.mpr ⟨hvq,mem_erase.mpr ⟨hvp,hv⟩⟩
 have hdiv:v∣ d:=dvd_prod_of_mem (fun x:ℕ=> x) hvT
 have he:((a+d*i:ℤ):ZMod v)= r:=by
  symm
  rw[ZMod.intCast_eq_intCast_iff_dvd_sub,show a+d*i-r=a-r+d*i by ring]
  exact(Int.natCast_dvd_natCast.mpr hdiv).trans (dvd_add ha (dvd_mul_right _ _))
 rw[he]
 exact hr v hvT
private def roots(a b c:ℤ) (p:ℕ):Finset (ZMod p):=
 if h:p.Prime then
  let:Fact p.Prime:=⟨h⟩
  univ.filter (fun z:ZMod p=> (a:ZMod p)*z^2+b*z+c=0)
 else ∅
private theorem mem_roots{a b c:ℤ} {p:ℕ}(hp:p.Prime) {z:ZMod p}:
  z∈ roots a b c p ↔ (a:ZMod p)*z^2+b*z+c=0:=by
 let:Fact p.Prime:=⟨hp⟩
 simp[roots,hp]
private theorem root_diff{a b c:ℤ} {p:ℕ}(hp:p.Prime) {x y:ZMod p}
  (hx:x∈ roots a b c p) (hy:y∈ roots a b c p):
  x= y∨(a:ZMod p)*(x+y)+b=0:=by
 let:Fact p.Prime:=⟨hp⟩
 rw[← sub_eq_zero,← mul_eq_zero]
 linear_combination (mem_roots hp).mp hx - (mem_roots hp).mp hy
private theorem root_linear{a b c:ℤ} {p:ℕ}(hp:p.Prime)
  (ha:(a:ZMod p)=0) (hb:(b:ZMod p)≠0):(roots a b c p).card≤ 1:=by
 apply card_le_one.mpr
 intro x hx y hy
 exact(root_diff hp hx hy).resolve_right (by simpa[ha] using hb)
private theorem root_bound{a b c:ℤ} {p:ℕ}(hp:p.Prime)
  (h:(a:ZMod p)=0 → (b:ZMod p)≠0):(roots a b c p).card≤ 2:=by
 let:Fact p.Prime:=⟨hp⟩
 by_cases ha:(a:ZMod p)=0
 ·exact(root_linear hp ha (h ha)).trans (by decide)
 by_cases he:(roots a b c p).Nonempty
 ·obtain⟨x,hx⟩:=he
  apply le_trans _ (card_le_two (a:=x) (b:=-(b:ZMod p)/a-x))
  apply card_le_card
  intro y hy
  rw[mem_insert,mem_singleton]
  rcases root_diff hp hy hx with h'|h'
  ·exact Or.inl h'
  right
  rw[eq_sub_iff_add_eq,eq_div_iff ha]
  linear_combination h'
 rw[not_nonempty_iff_eq_empty.mp he]
 simp
private theorem sieve_one{p:ℕ}(hp:p.Prime) (B:Finset (ZMod p))
  (L R:ℝ) (n:ℕ) (hn:n< p) (hb:B.card≤ n)
  (hw:(n:ℝ)+1≤ R-L):∃i∈ spanI L R,(i:ZMod p)∉ B:=by
 obtain⟨a,_,ha⟩:=start_span (d:=1) (n:=n) (L:=L) (R:=R) (by decide) (by simpa) 0
 have hh:=residue_loss hp hp.not_dvd_one a B (k:=1) (n:=n) (by omega)
 have hc:(spanI 0 n).card= n+1:=by
  simp[spanI,Int.card_Icc]
 by_contra! h
 have he:((spanI 0 n).filter fun i:ℤ=> ((a+(1:ℕ)*i:ℤ):ZMod p)∈ B)= spanI 0 n:=
  filter_true_of_mem (fun i hi=> h _ (ha _ hi))
 rw[he,hc]at hh
 omega
private theorem ramified{m f x u y:ℕ}(ht:IsTerm (f^2*m)) (hs:Squarefree m)
  (hu:u∣ m+x^2) (h4:¬4∣ u) (h2:2∣ u → 2∣ y) (hxy:x∣ y)
  (hpr:∀p∈ f.primeFactors,¬p∣ u) (hf:0< f) (hsize:u^2≤ f^2*m):u∣ y:=by
 have aux (p:ℕ) (hp:p.Prime) (hne:p≠ 2) (hd:p∣ u):p∣ x:=by
  have hh:=hd.trans hu
  have hpm:p∣ m:=by
   by_contra hn
   have hpf:¬p∣ f:=fun h=> hpr p (Nat.mem_primeFactors.mpr ⟨hp,h,hf.ne'⟩) hd
   have hpu:=Nat.le_of_dvd (show 0<u from Nat.pos_of_ne_zero (fun e=> h4 (by simp[e]))) hd
   apply ht.2 p hp hne (by nlinarith) (fun h=> hpf (hp.dvd_of_dvd_pow
    ((hp.dvd_mul.mp h).resolve_right hn)))
   have h:=(ZMod.natCast_eq_zero_iff _ p).mpr hh
   push_cast at h ⊢
   exact⟨(f:ZMod p)*x,by linear_combination-(f:ZMod p)^2* h⟩
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
 have su:Squarefree u:=by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases h:p= 2
  ·subst p
   exact h4 hd
  have hpx:=aux p hp h ((dvd_mul_right p p).trans hd)
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  have hh:p*p∣ x^2:=by rw[sq];exact mul_dvd_mul hpx hpx
  exact(Nat.dvd_add_left hh).mp (hd.trans hu)
 have he:u= Nat.gcd u y:=by
  apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
  intro p hp
  refine⟨fun h=> Nat.dvd_gcd h ?_,fun h=> h.trans (Nat.gcd_dvd_left _ _)⟩
  by_cases hne:p= 2
  ·subst p
   exact h2 h
  exact(aux p hp hne h).trans hxy
 exact he▸ Nat.gcd_dvd_right u y
private theorem forbid{m f a:ℕ} {x c:ℤ}(ht:IsTerm (f^2*m)) (hs:Squarefree m)
  (hf:0< f) (ha:0< a) (hx:x≠ 0) (he:(m:ℤ)+x^2=a*c)
  (hpr:∀p∈ f.primeFactors,(c:ZMod p)≠ 0)
  (hc:(c:ℝ)≤ f*Real.sqrt m)
  (hcase:(¬(2:ℤ)∣ c)∧(a:ℝ)< 2*Real.sqrt m∨
   (¬(4:ℤ)∣ c)∧((a:ℝ)< Real.sqrt m∨a=1∧x.natAbs≠ 1)):False:=by
 have hm:=Nat.pos_of_ne_zero hs.ne_zero
 have hc0:0< c:=by
  by_contra! h
  have:=mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h
  nlinarith
 have hcx:m+x.natAbs^2= a*c.natAbs:=by
  apply Int.ofNat_inj.mp
  push_cast
  rwa[sq_abs,abs_of_pos hc0]
 have hcv:c.natAbs∣ m+x.natAbs^2:=⟨a,by rw[hcx,mul_comm]⟩
 have hpv:∀p∈ f.primeFactors,¬p∣ c.natAbs:=by
  intro p hp h
  apply hpr p hp
  rw[ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr h
 have hsize:c.natAbs^2≤ f^2*m:=by
  have hh:=pow_le_pow_left₀ (by exact_mod_cast hc0.le:0≤ (c:ℝ)) hc 2
  rw[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]at hh
  have he':(c.natAbs:ℝ)= c:=by
   rw[← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hc0]
  have h':(c.natAbs:ℝ)^2≤ (f:ℝ)^2*m:=by rwa[he']
  exact_mod_cast h'
 have hx0:0< x.natAbs:=Int.natAbs_pos.mpr hx
 have hsqrt:=Real.sq_sqrt (Nat.cast_nonneg m:(0:ℝ)≤ m)
 rcases hcase with⟨h2,h⟩|⟨h4,h⟩
 ·have h2':¬2∣ c.natAbs:=fun h=> h2 (Int.natCast_dvd.mpr h)
  have hd:=ramified ht hs hcv (fun h=> h2' (dvd_trans (by decide:2∣ 4) h))
   (fun h=> (h2' h).elim) (dvd_refl _) hpv hf hsize
  have hl:=Nat.le_of_dvd hx0 hd
  have hh:a^2< 4*m:=by
   have hh':(a:ℝ)^2< 4*m:=by nlinarith
   exact_mod_cast hh'
  have hle:m+x.natAbs^2≤ a*x.natAbs:=hcx▸ Nat.mul_le_mul_left _ hl
  have hs1:4*a*x.natAbs≤ a^2+4*x.natAbs^2:=by
   rcases le_total a (2*x.natAbs) with h|h<;> nlinarith[Nat.mul_le_mul h h]
  nlinarith only[hh,hle,hs1]
 ·have h4':¬4∣ c.natAbs:=fun h=> h4 (Int.natCast_dvd.mpr h)
  have hd:=ramified ht hs hcv h4' (fun _=> dvd_mul_right _ _)
   (dvd_mul_left x.natAbs 2) hpv hf hsize
  have hl:=Nat.le_of_dvd (show 0< 2*x.natAbs by omega) hd
  have hle:m+x.natAbs^2≤ a*(2*x.natAbs):=hcx▸ Nat.mul_le_mul_left _ hl
  rcases h with h|⟨rfl,hx1⟩
  ·have hh:a^2< m:=by
    have hh':(a:ℝ)^2< m:=by nlinarith
    exact_mod_cast hh'
   nlinarith[two_mul_le_add_sq a x.natAbs]
  ·have:2≤ x.natAbs:=by omega
   nlinarith
private theorem window(b:ℤ) {a k m f:ℕ}(ha:0< a) (hk:0< k)
  (w:ℝ) (hw:((a:ℝ)*k*w)^2≤ 4*((a:ℝ)*f*Real.sqrt m-m)):
  ∃L R:ℝ,R-L=w∧∀i∈ spanI L R,∀c:ℤ,
   (m:ℤ)+(b+a*k*i)^2=a*c → (c:ℝ)≤ f*Real.sqrt m:=by
 let z:ℝ:=-(b:ℝ)/(a*k:ℝ)
 have he:z*((a:ℝ)*k)= -(b:ℝ):=div_mul_cancel₀ _ (by positivity)
 refine⟨z-w/2,z+w/2,by ring,fun i hi c hc=> ?_⟩
 have hc':(m:ℝ)+((b:ℝ)+a*k*i)^2=a*(c:ℝ):=by exact_mod_cast hc
 obtain⟨hl,hr⟩:=mem_spanI.mp hi
 have hl':=mul_le_mul_of_nonneg_right hl (by positivity:0≤ (a:ℝ)*k)
 have hr':=mul_le_mul_of_nonneg_right hr (by positivity:0≤ (a:ℝ)*k)
 have h1:(2*((b:ℝ)+a*k*i))^2≤ ((a:ℝ)*k*w)^2:=by
  apply sq_le_sq'
  ·linarith only[he,hl']
  ·linarith only[he,hr']
 apply le_of_mul_le_mul_left _ (by positivity:0< (a:ℝ))
 linarith only[hw,h1,hc']
private theorem not_root{a b c i:ℤ} {p:ℕ}(hp:p.Prime)
  (h:(i:ZMod p)∉ roots a b c p):((a*i^2+b*i+c:ℤ):ZMod p)≠ 0:=by
 push_cast
 exact mt (mem_roots hp).mpr h
private theorem nonzero_two{p:ℕ}(hp3:3≤ p):
  (2:ZMod p)≠ 0:=by
 have h:¬p∣ 2:=fun hd=> by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
 simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
private theorem hit_lift{m p:ℕ}(hp:p.Prime) (hp3:3≤ p)
  {t:ZMod p}(ht:t≠ 0) (he:t^2+(m:ZMod p)=0) (j:ℕ):
  ∃b:ℤ,(b:ZMod p)=t∧(p:ℤ)^j∣ (m:ℤ)+b^2:=by
 let:Fact p.Prime:=⟨hp⟩
 have hb:((t.val:ℤ):ZMod p)= t:=by simp
 induction j with
 | zero=> exact⟨t.val,hb,by simp⟩
 | succ j ih=>
  by_cases hj:j=0
  ·subst j
   refine⟨t.val,hb,?_⟩
   rw[pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
   push_cast
   simpa[add_comm] using he
  obtain⟨b,he',c,hc⟩:=ih
  let u:ZMod p:=-(c:ZMod p)/(2*t)
  let w:ℤ:=u.val
  have hw:(w:ZMod p)=u:=by simp[w]
  have hd:(p:ℤ)∣ c+2*b*w+p^j*w^2:=by
   rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
   push_cast
   rw[hw,he',ZMod.natCast_self,zero_pow hj,zero_mul,add_zero]
   have h2:=nonzero_two hp3
   unfold u
   rw[mul_div_cancel₀ _ (mul_ne_zero h2 ht)]
   ring
  refine⟨b+p^j*w,?_,?_⟩
  ·push_cast
   rw[ZMod.natCast_self,zero_pow hj,zero_mul,add_zero,he']
  ·obtain⟨v,hv⟩:=hd
   refine⟨v,?_⟩
   rw[pow_succ]
   linear_combination hc+ (p:ℤ)^j* hv
private theorem parity_choice{m:ℕ}(hs:Squarefree m):
  ∃D:ℕ,0<D∧D≤ 8∧2∣ D∧D∣ 8∧∃x:ℤ,
   (m:ℤ)+x^2 ≡ D [ZMOD 2*D]:=by
 have hh:¬4∣ m:=
  Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
 by_cases h:m%4=1
 ·exact⟨2,by decide,by decide,by decide,by decide,1,by
   simp only[Int.ModEq,one_pow];norm_num;omega⟩
 by_cases h':m%4=2
 ·exact⟨2,by decide,by decide,by decide,by decide,0,by
   simp only[Int.ModEq];norm_num;omega⟩
 by_cases h3:m%8=3
 ·exact⟨4,by decide,by decide,by decide,by decide,1,by
   simp only[Int.ModEq];norm_num;omega⟩
 by_cases h7:m%16=7
 ·exact⟨8,by decide,by decide,by decide,by decide,1,by
   simp only[Int.ModEq];norm_num;omega⟩
 exact⟨8,by decide,by decide,by decide,by decide,3,by
  simp only[Int.ModEq];norm_num;omega⟩
private theorem combine_odd{m p D:ℕ}(hp:p.Prime) (hp3:3≤ p) (hD:0< D)
  (h8:D∣ 8) {x b:ℤ}(hx:(m:ℤ)+x^2 ≡ D [ZMOD 2*D])
  (j:ℕ) (hb:(p:ℤ)^j∣ (m:ℤ)+b^2):
  ∃r c:ℤ,(m:ℤ)+r^2=(D:ℤ)*p^j*c∧¬2∣ c:=by
 have h2:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
 have hc:Nat.Coprime (2*D) (p^j):=by
  apply Nat.Coprime.pow_right
  exact h2.mul_left (Nat.Coprime.of_dvd_left h8 (h2.pow_left 3))
 have hi:IsCoprime (2*(D:ℤ)) ((p:ℤ)^j):=by exact_mod_cast hc.isCoprime
 obtain⟨u,v,he⟩:=hi
 let r:=x+u*(2*D)*(b-x)
 have h1:r ≡ x [ZMOD 2*D]:=by
  rw[Int.modEq_iff_dvd]
  exact⟨-u*(b-x),by unfold r;ring⟩
 have h2':r ≡ b [ZMOD (p:ℤ)^j]:=by
  rw[Int.modEq_iff_dvd]
  refine⟨v*(b-x),?_⟩
  unfold r
  linear_combination-(b-x)* he
 have h3:=((Int.ModEq.refl (m:ℤ)).add (h1.pow 2)).trans hx
 have h4:=(Int.ModEq.refl (m:ℤ)).add (h2'.pow 2)
 have hd:(D:ℤ)∣ (m:ℤ)+r^2:=by
  have:=(dvd_mul_left (D:ℤ) 2).trans (Int.modEq_iff_dvd.mp h3)
  exact(dvd_sub_right (dvd_refl _)).mp this
 have hp':(p:ℤ)^j∣ (m:ℤ)+r^2:=
  Int.modEq_zero_iff_dvd.mp (h4.trans (Int.modEq_zero_iff_dvd.mpr hb))
 have hi':IsCoprime (D:ℤ) ((p:ℤ)^j):=by
  exact_mod_cast (Nat.Coprime.of_dvd_left (dvd_mul_left D 2) hc).isCoprime
 obtain⟨c,hc'⟩:=hi'.mul_dvd hd hp'
 refine⟨r,c,hc',?_⟩
 rintro⟨k,hk⟩
 obtain⟨z,hz⟩:=Int.modEq_iff_dvd.mp h3
 have hh:(D:ℤ)*1=D*(2*(z+p^j*k)):=by
  rw[hc',hk]at hz
  linarith
 have:=mul_left_cancel₀ (by omega:(D:ℤ)≠ 0) hh
 omega
private theorem powers_bracket{p:ℕ}(hp:1<p) {x:ℝ}(hx:1< x):
  ∃j:ℕ,(p:ℝ)^j< x∧x≤ (p:ℝ)^(j+1):=by
 have h:=pow_unbounded_of_one_lt x (show(1:ℝ)< p by exact_mod_cast hp)
 obtain⟨k,hk⟩:=h
 have hb:∃k:ℕ,x≤ (p:ℝ)^k:=⟨k,hk.le⟩
 have hz:Nat.find hb≠ 0:=by
  intro he
  have hh:=Nat.find_spec hb
  rw[he,pow_zero]at hh
  exact hx.not_ge hh
 obtain⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hz
 exact⟨j,lt_of_not_ge (Nat.find_min hb (by omega:j< Nat.find hb)),
  by have h:=Nat.find_spec hb;rw[hj]at h;exact h⟩
private theorem root_unit{a m p:ℕ}(hpm:¬p∣ m) (hpa:p∣ a)
  {b c:ℤ}(he:(m:ℤ)+b^2=a*c):(b:ZMod p)≠ 0:=by
 intro hn
 have hh:(m:ZMod p)+(b:ZMod p)^2=(a:ZMod p)*c:=by
  have:=congrArg (fun z:ℤ=> (z:ZMod p)) he
  push_cast at this
  exact this
 rw[hn,(ZMod.natCast_eq_zero_iff a p).mpr hpa,zero_pow (by decide:2≠ 0),
  zero_mul,add_zero]at hh
 exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hh)
private theorem single_window{a m p:ℕ}(hp:p.Prime) (hp3:3≤ p)
  (hpm:¬p∣ m) (hps:(p:ℝ)< Real.sqrt m) (hs:Squarefree m)
  (ht:IsTerm (p^2*m)) (ha:0< a) (ha2:2∣ a)
  (hal:(a:ℝ)< 2* Real.sqrt m) (hau:2*Real.sqrt m≤ a*(p:ℝ))
  (halt:p∣ a∨(5≤ p∧a∣ 8))
  {b c:ℤ}(hc:(m:ℤ)+b^2=a*c) (hc2:¬2∣ c):False:=by
 let:Fact p.Prime:=⟨hp⟩
 let B:=roots a (2*b) c p
 have hlin (h:p∣ a):B.card≤ 1:=by
  apply root_linear hp
  ·simpa using (ZMod.natCast_eq_zero_iff a p).mpr h
  ·push_cast
   exact mul_ne_zero (nonzero_two hp3) (root_unit hpm h hc)
 have hh:B.card≤ 2:=by
  apply root_bound hp
  intro h
  push_cast at h ⊢
  exact mul_ne_zero (nonzero_two hp3)
   (root_unit hpm ((ZMod.natCast_eq_zero_iff a p).mp h) hc)
 have hnn:B.card< p:=by omega
 have hpp:(3:ℝ)≤ p:=by exact_mod_cast hp3
 have hww:((B.card:ℝ)+1)^2≤ 2*(p:ℝ)-1:=by
  rcases halt with h|⟨h,_⟩
  ·have h':(B.card:ℝ)≤ 1:=by exact_mod_cast hlin h
   nlinarith
  ·have h':(B.card:ℝ)≤ 2:=by exact_mod_cast hh
   have h5:(5:ℝ)≤ p:=by exact_mod_cast h
   nlinarith
 let s:=Real.sqrt m
 have hs2:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
 have hn:0≤ (2*s-a)*(2*(a:ℝ)*p-2*s-a):=by
  apply mul_nonneg (by dsimp[s];linarith only[hal]:0≤ 2*s-a)
  have h:=mul_le_mul_of_nonneg_left hpp (Nat.cast_nonneg a)
  change 2*s≤ (a:ℝ)*p at hau
  linarith
 have hw:((a:ℝ)*1*((B.card:ℝ)+1))^2≤ 4*((a:ℝ)*p*s-m):=by
  linarith only[mul_le_mul_of_nonneg_left hww (sq_nonneg (a:ℝ)),hs2,hn]
 obtain⟨L,R,he,hwin⟩:=window b (m:=m) (f:=p) ha (by decide:0<1)
  ((B.card:ℝ)+1) (by simpa using hw)
 obtain⟨i,hi,hi'⟩:=sieve_one hp B L R B.card hnn le_rfl he.ge
 let x:=b+a*(1:ℕ)*i
 let y:=(a:ℤ)*i^2+2*b*i+c
 have heq:(m:ℤ)+x^2=a*y:=by
  unfold x y
  push_cast
  linear_combination hc
 have hbound:(y:ℝ)≤ p*s:=hwin i hi y heq
 have hx:x≠ 0:=by
  intro hx
  rcases halt with h|⟨_,h⟩
  ·exact root_unit hpm h heq (by rw[hx,Int.cast_zero])
  rw[hx,zero_pow (by decide:2≠ 0),add_zero]at heq
  have hdiv:a∣ m:=Int.natCast_dvd_natCast.mp ⟨y,heq⟩
  have hh:=Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have ha8:=Nat.le_of_dvd (by decide:0<8) h
  have he2:a=2:=by
   interval_cases a<;> omega
  rw[he2]at hau
  norm_num at hau
  linarith
 apply forbid ht hs hp.pos ha hx heq _ hbound
 ·left
  refine⟨?_,hal⟩
  intro h
  have hy:(2:ℤ)∣ a*i^2+2*b*i:=
   dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast ha2:(2:ℤ)∣ a) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  exact hc2 ((dvd_add_right hy).mp h)
 ·intro q hq
  have hq:=(Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hq).1 hp).mp (Nat.mem_primeFactors.mp hq).2.1
  subst q
  exact not_root hp hi'
private theorem single{m p:ℕ}(hm:1000000≤ m) (hs:Squarefree m)
  (hp:p.Prime) (hp3:3≤ p) (hpm:¬p∣ m) (hmin:p^4≤ p^2*m)
  (hsplit:∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0)
  (ht:IsTerm (p^2*m)):False:=by
 have hp0:=hp.pos
 have hps:(p:ℝ)< Real.sqrt m:=by
  have hh:p^2≤ m:=by
   apply le_of_mul_le_mul_left _ (pow_pos hp0 2)
   nlinarith only[hmin]
  have hh':p^2< m:=lt_of_le_of_ne hh (fun e=> hpm (e▸ dvd_pow_self p (by decide:2≠ 0)))
  exact(Real.lt_sqrt (Nat.cast_nonneg _)).mpr (by exact_mod_cast hh')
 have hs0:1000≤ Real.sqrt m:=by
  rw[Real.le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hm
 obtain⟨D,hD,hD8,h2,h8,x,hx⟩:=parity_choice hs
 have hd:(0:ℝ)<D:=by exact_mod_cast hD
 have hd8:(D:ℝ)≤ 8:=by exact_mod_cast hD8
 obtain⟨j,hj,hj'⟩:=powers_bracket hp.one_lt
  (show 1< 2*Real.sqrt m/ D by rw[lt_div_iff₀ hd];linarith)
 obtain⟨t,h0,he⟩:=hsplit
 obtain⟨b,_,hb⟩:=hit_lift hp hp3 h0 he j
 obtain⟨r,c,hc,hc2⟩:=combine_odd hp hp3 hD h8 hx j hb
 apply single_window (a:=D*p^j) hp hp3 hpm hps hs ht (by positivity)
  (dvd_mul_of_dvd_left h2 _) _ _ _ (b:=r) (c:=c) (by push_cast;exact hc) hc2
 ·push_cast
  rw[mul_comm]
  exact(lt_div_iff₀ hd).mp hj
 ·push_cast
  rw[div_le_iff₀ hd,pow_succ]at hj'
  linarith
 ·by_cases hz:j=0
  ·subst j
   right
   rw[pow_zero,mul_one]
   refine⟨?_,h8⟩
   rw[div_le_iff₀ hd,pow_one]at hj'
   by_contra! h
   have hh:(p:ℝ)≤ 4:=by exact_mod_cast (show p≤4 by omega)
   nlinarith
  ·exact Or.inl (dvd_mul_of_dvd_right (dvd_pow_self _ hz) _)
private theorem principal{m f:ℕ}(hm:1000000≤ m∨12≤ f.primeFactors.card)
  (hs:Squarefree m) (hf:Squarefree f) (hn:2≤ f.primeFactors.card)
  (hS:∀p∈ f.primeFactors,p.Prime∧3≤ p)
  (ht:IsTerm (f^2*m)) (hlarge:5*Real.sqrt m≤ 2*f):False:=by
 let s:=Real.sqrt m
 have hs2:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
 have hs1:1≤ s:=by
  have h:(1:ℝ)≤ m:=by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hh:0≤ s:=Real.sqrt_nonneg _
  nlinarith
 have hf0:0< f:=Nat.pos_of_ne_zero hf.ne_zero
 have hprod:=Nat.prod_primeFactors_of_squarefree hf
 let w:=Real.sqrt (f*s-m)
 have hw0:0≤ w:=Real.sqrt_nonneg _
 change 5*s≤ 2*f at hlarge
 have hw2:w^2=f*s-m:=Real.sq_sqrt (by nlinarith)
 obtain⟨L,R,he,hwin⟩:=window 0 (m:=m) (f:=f) (by decide:0<1) (by decide:0<2)
  w (by push_cast;change(1*2*w)^2≤ 4*(1*(f:ℝ)*s-m);linarith)
 have hW:600*(f:ℝ)≤ (R-L)^2∨12≤ f.primeFactors.card∧
   9*(f:ℝ)≤ 10*(R-L)^2:=by
  rw[he,hw2]
  rcases hm with hm|hm
  ·left
   have hh:1000≤ s:=by
    have h:(1000000:ℝ)≤ m:=by exact_mod_cast hm
    nlinarith
   nlinarith[mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg f:(0:ℝ)≤f)]
  ·refine Or.inr ⟨hm,?_⟩
   have h100:100≤ f:=by
    rw[← hprod]
    have hh:(3:ℕ)^12≤ 3^f.primeFactors.card:=Nat.pow_le_pow_right (by decide) hm
    exact le_trans (by decide:100≤ (3:ℕ)^12) (hh.trans (by
     rw[← prod_const]
     exact prod_le_prod (by intros;omega) (fun p hp=> (hS p hp).2)))
   have hh:(100:ℝ)≤ f:=by exact_mod_cast h100
   nlinarith[mul_nonneg (sub_nonneg.mpr hs1) (show 0≤ (f:ℝ)-s-1 by linarith)]
 let B:=roots 4 0 m
 have hb (p:ℕ) (hp:p∈ f.primeFactors):(B p).card≤ 2:=by
  have hp':=hS p hp
  let:Fact p.Prime:=⟨hp'.1⟩
  apply root_bound hp'.1
  intro h
  exfalso
  apply pow_ne_zero 2 (nonzero_two hp'.2)
  norm_num at h ⊢
  linear_combination h
 obtain⟨i,hi,hi',hres⟩:=sieve_two B L R (by linarith) f.primeFactors hS
  hprod hn hb hW
 let x:ℤ:=0+(1:ℕ)*(2:ℕ)*i
 let y:ℤ:=4*i^2+0*i+m
 have heq:(m:ℤ)+x^2=(1:ℕ)*y:=by dsimp[x,y];ring
 have hx:x≠ 0:=by simp[x,hi]
 apply forbid ht hs hf0 (by decide:0<1) hx heq _ (hwin i hi' y heq)
 ·right
  refine⟨?_,Or.inr ⟨rfl,?_⟩⟩
  ·intro hd
   have hm4:(4:ℤ)∣ m:=by
    have hy:(4:ℤ)∣ 4*i^2+0*i:=by simp
    exact(dvd_add_right hy).mp hd
   exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    (Int.natCast_dvd_natCast.mp hm4)
  ·simp[x]
   omega
 ·intro p hp
  exact not_root (hS p hp).1 (hres p hp)
private theorem several{m f p q:ℕ}(hs:Squarefree m) (hf:Squarefree f)
  (ht:IsTerm (f^2*m)) (hcop:Nat.Coprime f m)
  (hS:∀v∈ f.primeFactors,v.Prime∧3≤ v)
  (hp:p∈ f.primeFactors) (hq:q∈ f.primeFactors) (hpq:p< q) (hq5:5≤ q)
  (hsplit:∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0)
  (hsmall:2*(f:ℝ)< 5*Real.sqrt m):False:=by
 let T:=(f.primeFactors.erase p).erase q
 let d:=∏v∈ T,v
 have hsub:T⊆ f.primeFactors:=(erase_subset _ _).trans (erase_subset _ _)
 have hd0:0< d:=prod_pos (fun v hv=> (hS v (hsub hv)).1.pos)
 have hfac:p*(q*d)=f:=by
  have hh:=Nat.prod_primeFactors_of_squarefree hf
  have hq':=mem_erase.mpr ⟨hpq.ne',hq⟩
  rw[← mul_prod_erase _ _ hp,← mul_prod_erase _ _ hq']at hh
  exact hh
 have hp':=(hS p hp).1
 have hp3:=(hS p hp).2
 have hf0:=Nat.pos_of_ne_zero hf.ne_zero
 have hfr:(0:ℝ)<f:=by exact_mod_cast hf0
 have hpr:(0:ℝ)<p:=by exact_mod_cast hp'.pos
 have hdr:(1:ℝ)≤ d:=by exact_mod_cast hd0
 have hpm:¬p∣ m:=
  (hp'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1))
 let s:=Real.sqrt m
 have hs2:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
 obtain⟨j,hj,hj'⟩:=powers_bracket hp'.one_lt
  (show 1< 5*s/ (2*f) by rw[lt_div_iff₀ (by positivity)];dsimp[s];linarith)
 let a:=p^(j+1)
 have ha:0< a:=pow_pos hp'.pos _
 have har:(0:ℝ)<a:=by exact_mod_cast ha
 have hpa:p∣ a:=dvd_pow_self _ (by omega)
 have h1:5*s≤ 2*f*(a:ℝ):=by
  rw[div_le_iff₀ (by positivity)]at hj'
  unfold a
  push_cast
  linarith
 have h2:2*(a:ℝ)*d< s:=by
  have hfe:(p:ℝ)*(q*d)= f:=by exact_mod_cast hfac
  have h3:2*(p:ℝ)^j*f< 5*s:=by rw[lt_div_iff₀ (by positivity)]at hj;linarith
  rw[← hfe]at h3
  have hq':(5:ℝ)≤ q:=by exact_mod_cast hq5
  have h4:=mul_le_mul_of_nonneg_left hq' (show 0≤ (a:ℝ)*d by positivity)
  dsimp[a]at h4 ⊢
  push_cast at h4 ⊢
  rw[pow_succ]at h4 ⊢
  linarith only[h3,h4]
 have h3:15*(d:ℝ)≤ f:=by
  have h4:15*d≤ f:=by
   rw[← hfac,← mul_assoc]
   exact Nat.mul_le_mul_right d (by nlinarith)
  exact_mod_cast h4
 have hw:((a:ℝ)*2*(5*d))^2≤ 4*((a:ℝ)*f*s-m):=by
  have h4:=mul_le_mul_of_nonneg_left h3 har.le
  have h5:0≤ (s-2*a*d)*((a:ℝ)*f-s-2*a*d):=by
   apply mul_nonneg (by linarith) (by linarith)
  linarith only[hs2,h5,mul_le_mul_of_nonneg_right h4
   (show 0≤ (a:ℝ)*d by positivity),sq_nonneg ((a:ℝ)*d)]
 obtain⟨t,h0,he⟩:=hsplit
 obtain⟨b,_,hdiv⟩:=hit_lift hp' hp3 h0 he (j+1)
 have hdiv':(a:ℤ)∣ (m:ℤ)+b^2:=by dsimp[a];exact hdiv
 obtain⟨u,hu⟩:=hdiv'
 have haodd:Odd a:=(hp'.odd_of_ne_two (by omega)).pow
 have hex:∃x c:ℤ,(m:ℤ)+x^2=a*c∧2∣ x:=by
  by_cases h:2∣ b
  ·exact⟨b,u,hu,h⟩
  have hodd:Odd (a:ℤ):=by exact_mod_cast haodd
  rw[Int.odd_iff]at hodd
  refine⟨b+a,u+2*b+a,?_,by omega⟩
  linear_combination hu
 obtain⟨x,c,hc,hx⟩:=hex
 let B:=roots (4*(a:ℤ)) (4*x) c
 have hB (v:ℕ) (hv:v∈ f.primeFactors):
   ((4*(a:ℤ):ℤ):ZMod v)= 0 → ((4*x:ℤ):ZMod v)≠ 0:=by
  have hv':=(hS v hv).1
  let:Fact v.Prime:=⟨hv'⟩
  have h4:(4:ZMod v)≠ 0:=by
   rw[show(4:ZMod v)=(2:ZMod v)^2 by ring]
   exact pow_ne_zero _ (nonzero_two (hS v hv).2)
  intro h
  push_cast at h ⊢
  have hva:=(ZMod.natCast_eq_zero_iff a v).mp ((mul_eq_zero.mp h).resolve_left h4)
  have hvm:¬v∣ m:=
   hv'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hv).2.1)
  exact mul_ne_zero h4 (root_unit hvm hva hc)
 have hbp:(B p).card≤ 1:=by
  have hzero:((4*(a:ℤ):ℤ):ZMod p)=0:=by
   push_cast
   rw[(ZMod.natCast_eq_zero_iff _ _).mpr hpa,mul_zero]
  exact root_linear hp' hzero (hB p hp hzero)
 obtain⟨L,R,he',hwin⟩:=window x (m:=m) (f:=f) ha (by decide:0<2)
  (5*d) (by simpa using hw)
 obtain⟨i,hi,hres⟩:=sieve_short B L R f.primeFactors hS
  (fun v hv=> root_bound (hS v hv).1 (hB v hv)) hp hq hq5 hbp
  (by rw[he'];dsimp[d,T];push_cast;exact le_rfl)
 let X:=x+(a:ℤ)*(2:ℕ)*i
 let Y:=4*(a:ℤ)*i^2+4*x*i+c
 have heq:(m:ℤ)+X^2=a*Y:=by
  unfold X Y
  push_cast
  linear_combination hc
 have hx0:X≠ 0:=fun h=> root_unit hpm hpa heq (by rw[h,Int.cast_zero])
 apply forbid ht hs hf0 ha hx0 heq _ (hwin i hi Y heq)
 ·right
  refine⟨?_,Or.inl (by change(a:ℝ)<s;nlinarith)⟩
  intro hy
  have hxx:(2:ℤ)∣ X:=dvd_add hx (dvd_mul_of_dvd_left (dvd_mul_left _ _) i)
  have hxx':(4:ℤ)∣ X^2:=by rw[sq];exact mul_dvd_mul hxx hxx
  have hm4:(4:ℤ)∣ m:=(dvd_add_left hxx').mp (heq▸ dvd_mul_of_dvd_right hy _)
  exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
   (Int.natCast_dvd_natCast.mp hm4)
 ·intro v hv
  exact not_root (hS v hv).1 (hres v hv)
theorem no_square_factor{m f:ℕ}(hm:1000000≤ m∨12≤ f.primeFactors.card)
  (hsq_m:Squarefree m) (hsq_f:Squarefree f) (hf1:1< f) (hf_odd:Odd f)
  (hcop:Nat.Coprime f m) (hmin:∀p:ℕ,p.Prime → p∣ f → p ^ 4≤ f ^ 2* m)
  (hsplit:∀p:ℕ,p.Prime → p∣ f →∃t:ZMod p,t≠ 0∧t ^ 2+ (m:ZMod p)= 0)
  (ht:IsTerm (f ^ 2* m)):False:=by
 have hS (v:ℕ) (hv:v∈ f.primeFactors):v.Prime∧3≤ v:=by
  obtain⟨hp,hd,_⟩:=Nat.mem_primeFactors.mp hv
  refine⟨hp,?_⟩
  have:=hp.two_le
  rw[Nat.odd_iff]at hf_odd
  by_contra! h
  have hv2:v=2:=by omega
  subst v
  omega
 have hprod:=Nat.prod_primeFactors_of_squarefree hsq_f
 by_cases hn:2≤ f.primeFactors.card
 ·by_cases hw:5*Real.sqrt m≤ 2*f
  ·exact principal hm hsq_m hsq_f hn hS ht hw
  obtain⟨p,hp,q,hq,hne⟩:=Finset.one_lt_card.mp hn
  have aux (p q:ℕ) (hp:p∈ f.primeFactors) (hq:q∈ f.primeFactors)
    (hpq:p< q):False:=by
   have hq5:5≤ q:=by
    have h:=(hS p hp).2
    have hh:=(hS q hq).1.odd_of_ne_two (by omega)
    rw[Nat.odd_iff]at hh
    omega
   exact several hsq_m hsq_f ht hcop hS hp hq hpq hq5
    (hsplit p (hS p hp).1 (Nat.mem_primeFactors.mp hp).2.1) (lt_of_not_ge hw)
  rcases lt_or_gt_of_ne hne with h|h
  ·exact aux p q hp hq h
  ·exact aux q p hq hp h
 have hcard:f.primeFactors.card= 1:=by
  have hpos:0< f.primeFactors.card:=by
   by_contra! hh
   have he:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
   rw[he,prod_empty]at hprod
   omega
  omega
 obtain⟨p,hp⟩:=Finset.card_eq_one.mp hcard
 have hpp:=hS p (by rw[hp];simp)
 rw[hp,prod_singleton]at hprod
 subst p
 apply single (hm.resolve_right (by omega)) hsq_m hpp.1 hpp.2
  (hpp.1.coprime_iff_not_dvd.mp hcop) (hmin f hpp.1 (dvd_refl _))
  (hsplit f hpp.1 (dvd_refl _)) ht
end
end A309129Fgt1
theorem sub_H3:OMA.R_oeis_a309129_R3_H2_R1.H3:=by
 intro m f hgt hsq_m hsq_f hf1 hf_odd hcop hmin hsplit ht
 have hm:=A309129SmallFgt1.large_or_twelve hgt hf1 hf_odd hcop ht
 exact A309129Fgt1.no_square_factor hm hsq_m hsq_f hf1 hf_odd hcop hmin hsplit ht
end
theorem OMA.solution:OMA.R_oeis_a309129_R3.H2:=
 OMA.R_oeis_a309129_R3_H2_R1.main sub_H1 sub_H2 sub_H3
