import OMAReductions.R_mo_461219_R2_H2_R3
-- Credit: @jdehorty (Justin Dehorty), with OpenAI Codex. Apache-2.0
-- Number Rosette: https://doi.org/10.5281/zenodo.24490947
-- Earlier MO 461219 work: https://doi.org/10.5281/zenodo.25229233
-- Mixed-composite target from reduction #142011.
-- In the Number Rosette, a prime p branches to the factors of p-1.
-- SquareGap.restore reverses a branch by replacing p-1 with p in the
-- running product. Triangle.restored proves six such steps suffice for D = 1.
-- Triangle.integral rules out D = 1. The last theorem combines both estimates.
open Nat renaming
 prime_of_mem_primeFactors → pfPrime,
 dvd_of_mem_primeFactors → pfDvd,
 le_of_dvd → leDvd,
 odd_iff → oddMod,
 modEq_iff_dvd' → modSub,
 prime_two → pr2,
 prime_three → pr3,
 prime_five → pr5,
 mul_le_mul_left → mulL,
 mul_le_mul_right → mulR,
 sub_add_cancel → subAdd,
 mem_primeFactors → memPF,
 pow_le_pow_right → powR,
 pow_le_pow_left → powL,
 pow_lt_pow_iff_right → powLt,
 modEq_zero_iff_dvd → modZero,
 le_mul_of_pos_right → leMulR,
 le_mul_of_pos_left → leMulL,
 factorization_eq_zero_of_not_dvd → facZero,
 add_sub_cancel → addSub,
 even_or_odd → parityN,
 prod_factorization_pow_eq_self → pfProd,
 eq_of_mul_eq_mul_left → cancelL,
 not_dvd_ordCompl → ordND,
 mul_lt_mul_of_pos_right → ltMulR,
 mul_lt_mul_of_pos_left → ltMulL,
 factorization_mul → facMul,
 zero_le → nonnegN,
 pos_of_mul_pos_left → posL,
 mul_le_mul → mulBoth,
 cast_ofNat → castN,
 cast_mul → castMul,
 cast_pow → castPow,
 cast_one → castOne,
 cast_nonneg → castPos,
 cast_prod → castProd,
 cast_sub → castSub,
 primeFactors_mono → pfMono,
 even_iff → evenMod,
 add_right_cancel → cancelAdd,
 Coprime → copN,
 Prime → prN,
 ModEq → modN
namespace NR
def sigma (m:ℕ):ℕ:=∑ d∈m.divisors,d
lemma totient_identity {n:ℕ} (hn:1<n):
   Nat.totient (2*n^2)=n*Nat.totient (2*n):=by
 have h:=Nat.totient_gcd_mul_totient_mul n (2*n)
 rw[Nat.gcd_eq_left (dvd_mul_left n 2),show n*(2*n)=2*n^2 by ring] at h
 apply cancelL (Nat.totient_pos.mpr (show 0<n by omega))
 exact h.trans (by ring)
lemma neighbors_coprime {n:ℕ} (hn:1<n):
   copN (2*n-1) (2*n+1):=by
 rw[show 2*n+1=2+(2*n-1) by omega,Nat.coprime_add_self_right,
   Nat.coprime_two_right]
 exact ⟨n-1,by omega⟩
lemma sigma_identity {n:ℕ} (hn:1<n):
   sigma (4*n^2-1)=sigma (2*n-1)*sigma (2*n+1):=by
 have hf:4*n^2-1=(2*n-1)*(2*n+1):=by
   calc
     4*n^2-1=(2*n)^2-1^2:=by
       rw[one_pow,show 4*n^2=(2*n)^2 by ring]
     _=(2*n-1)*(2*n+1):=by rw[Nat.sq_sub_sq,Nat.mul_comm]
 rw[hf]
 exact (neighbors_coprime hn).sum_divisors_mul
end NR
namespace NR
open Finset
def Covered (n:ℕ):Prop:=
 n*(2*n).totient∣sigma (2*n-1)*sigma (2*n+1)
def block (q e:ℕ):ℕ:=∑ i∈range (e+1),q^i
def supply (m ℓ:ℕ):ℕ:=
 ∑ q∈m.primeFactors,(block q (m.factorization q)).factorization ℓ
lemma block_pos (q e:ℕ):0<block q e:=
 sum_pos' (fun _ _ => nonnegN _) ⟨0,by simp,by simp⟩
lemma sigma_pos {m:ℕ} (hm:0< m):0< sigma m:=by
 rw[sigma,← ArithmeticFunction.sigma_one_apply]
 exact ArithmeticFunction.sigma_pos_iff.mpr hm
lemma sigma_mul {a b:ℕ} (h:a.Coprime b):
   sigma (a*b)=sigma a*sigma b:=h.sum_divisors_mul
lemma sigma_prime_pow {q:ℕ} (hq:q.Prime) (e:ℕ):sigma (q^e)=block q e:=by
 rw[sigma,← ArithmeticFunction.sigma_one_apply]
 exact ArithmeticFunction.sigma_one_apply_prime_pow hq
lemma sigma_prime {q:ℕ} (hq:q.Prime):sigma q=q+1:=by
 simpa[block,sum_range_succ,add_comm] using sigma_prime_pow hq 1
lemma sigma_blocks {m:ℕ} (hm:0< m):
   sigma m = ∏ q∈m.primeFactors,block q (m.factorization q):=
 Nat.sum_divisors hm.ne'
lemma supply_eq {m:ℕ} (hm:0< m) (ℓ:ℕ):
   (sigma m).factorization ℓ=supply m ℓ:=by
 rw[sigma_blocks hm,Nat.factorization_prod_apply (fun q _ => (block_pos q _).ne')]
 rfl
end NR
namespace NR
open Finset
lemma block_identity {q:ℕ} (hq:1≤q) (e:ℕ):
   (q-1)*block q e+1=q^(e+1):=by
 induction e with
 | zero => simp[block,subAdd hq]
 | succ e ih =>
   rw[show block q (e+1)=block q e+q^(e+1) from sum_range_succ _ _,
     mul_add,add_right_comm,ih]
   conv_lhs => lhs;rw[← one_mul (q^(e+1))]
   rw[← add_mul,Nat.add_sub_of_le hq,← pow_succ']
lemma block_dvd_iff {q:ℕ} (hq:1<q) (e d:ℕ):
   d∣block q e↔q^(e+1) ≡ 1 [MOD (q-1)*d]:=by
 rw[← block_identity hq.le,Nat.ModEq.comm,modSub (by omega),
   addSub,Nat.mul_dvd_mul_iff_left (by omega)]
lemma block_at_one {q d:ℕ} (h:q ≡ 1 [MOD d]) (e:ℕ):
   block q e ≡ e+1 [MOD d]:=by
 induction e with
 | zero => simp[block,Nat.ModEq.refl]
 | succ e ih =>
   rw[show block q (e+1)=block q e+q^(e+1) from sum_range_succ _ _]
   simpa only[one_pow] using ih.add (h.pow (e+1))
end NR
namespace NR.Cut
open Finset
variable {y q f g:ℕ} {s t:Finset ℕ} {u:Finset (ℕ ⊕ ℕ)}
def R (s:Finset ℕ):=∏ q∈s,q
def W (s:Finset ℕ):=∏ q∈s,(q-1)
def mass (y:ℕ) (s:Finset ℕ):=∏ q∈s,q^y.factorization q
def amount (y:ℕ) (s:Finset ℕ):=∏ q∈s,block q (y.factorization q)
lemma mass_eq (hy:0<y):mass y y.primeFactors=y:=pfProd hy.ne'
lemma amount_eq (hy:0<y):amount y y.primeFactors=sigma y:=(sigma_blocks hy).symm
lemma mass_dvd (hy:0<y) (ht:t ⊆ y.primeFactors):mass y t∣y:=
 (prod_dvd_prod_of_subset _ _ _ ht).trans (mass_eq hy).dvd
end NR.Cut
namespace NR
open Finset
def twoPart (x:ℕ):=2^x.factorization 2
lemma twoPart_pos (x:ℕ):0<twoPart x:=Nat.ordProj_pos x 2
lemma twoPart_mul {a b:ℕ} (ha:0<a) (hb:0<b):
   twoPart (a*b)=twoPart a*twoPart b:=
 Nat.ordProj_mul 2 ha.ne' hb.ne'
lemma twoPart_gap {x:ℕ} (hx:0<x) (h:twoPart x≠x):
   3*twoPart x≤x:=by
 let t:=x/twoPart x
 have ht:0<t:=Nat.ordCompl_pos 2 hx.ne'
 have ho:¬2∣t:=ordND pr2 hx.ne'
 have he:twoPart x*t=x:=Nat.ordProj_mul_ordCompl_eq_self x 2
 have ht1:t≠1:=fun hh => h (by simpa[hh] using he)
 calc
   _≤t*twoPart x:=mulR _ (by omega)
   _=x:=by rw[mul_comm,he]
lemma block_bound {q:ℕ} (hq:1<q) (e:ℕ):
   (q-1)*block q e<q*q^e:=by
 rw[← pow_succ',← block_identity hq.le]
 omega
lemma block_geometric_bound {q b:ℕ} (hb:2≤b) (hq:b≤q) (e:ℕ):
   (b-1)*block q e<b*q^e:=by
 have hle:q^e≤block q e:=by
   rw[block,sum_range_succ]
   exact Nat.le_add_left _ _
 have h:=block_bound (show 1<q by omega) e
 have hdiff':=mulR (block q e-q^e) hq
 have h1:q-1+1=q:=by omega
 have h2:b-1+1=b:=by omega
 have h3:block q e-q^e+q^e=block q e:=by omega
 nlinarith only[h,hdiff',congrArg (· * block q e) h1,congrArg (· * block q e) h2,
   congrArg (b * ·) h3,congrArg (q * ·) h3]
lemma block_odd_index (q s:ℕ):
   block q (2*s+1)=(q+1)*block (q^2) s:=by
 induction s with
 | zero => simp[block,sum_range_succ,add_comm]
 | succ s ih =>
   rw[show 2*(s+1)+1=2*s+1+1+1 by omega,
     show block q (2*s+1+1+1) =
       block q (2*s+1+1)+q^(2*s+1+1+1) from sum_range_succ _ _,
     show block q (2*s+1+1) =
       block q (2*s+1)+q^(2*s+1+1) from sum_range_succ _ _,
     show block (q^2) (s+1)=block (q^2) s+(q^2)^(s+1)
       from sum_range_succ _ _,ih,← pow_mul,show 2*(s+1)=2*s+1+1 by omega,
     pow_succ q (2*s+1+1)]
   ring
lemma block_gt_one {q e:ℕ} (hq:0<q) (he:0<e):1<block q e:=by
 obtain ⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero he.ne'
 rw[show block q (e+1)=block q e+q^(e+1) from sum_range_succ _ _]
 have:=block_pos q e
 have:=Nat.pow_pos hq (n:=e+1)
 omega
lemma block_even_length {q e a:ℕ} (hq:Odd q) (he:0<e)
   (h:block q e∣2^a):Odd e:=by
 have h1:q ≡ 1 [MOD 2]:=oddMod.mp hq
 have ht:=block_at_one h1 e
 have hgt:=block_gt_one (show 0<q by have:=oddMod.mp hq;omega) he
 obtain ⟨b,_,hb⟩:=(Nat.dvd_prime_pow pr2).mp h
 have hb0:b≠0:=by intro H;rw[H,pow_zero] at hb;omega
 have h2:2∣block q e:=hb.symm ▸ dvd_pow_self _ hb0
 have he2:=modZero.mp (ht.symm.trans (modZero.mpr h2))
 rw[oddMod]
 omega
lemma pure_block {q e:ℕ} (hq:Odd q) (hq3:3≤q) (he:0<e)
   (h:twoPart (block q e)=block q e):
   e=1∧∃ a:ℕ,2≤a∧q+1=2^a:=by
 have hd:block q e∣2^(block q e).factorization 2:=dvd_of_eq h.symm
 obtain ⟨s,hs⟩:=block_even_length hq he hd
 rw[show e=2*s+1 by omega,block_odd_index] at hd
 have hd1:=dvd_trans (dvd_mul_right _ _) hd
 have hd2:=dvd_trans (dvd_mul_left _ _) hd
 obtain ⟨a,_,ha⟩:=(Nat.dvd_prime_pow pr2).mp hd1
 refine ⟨?_,a,?_,ha⟩
 · by_contra hn
   obtain ⟨r,hr⟩:=block_even_length (show Odd (q^2) from hq.pow) (show 0< s by omega) hd2
   rw[show s=2*r+1 by omega,block_odd_index] at hd2
   have hd3:=dvd_trans (dvd_mul_right _ _) hd2
   obtain ⟨b,_,hb⟩:=(Nat.dvd_prime_pow pr2).mp hd3
   have hb2:2≤b:=by
     apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
     rw[← hb]
     nlinarith
   have h4:4∣q^2+1:=hb.symm ▸ pow_dvd_pow 2 hb2
   obtain ⟨v,hv⟩:=hq
   obtain ⟨z,hz⟩:=h4
   rw[hv,show (2*v+1)^2+1=4*(v^2+v)+2 by ring] at hz
   omega
 · exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp (by rw[← ha];omega)
end NR
namespace NR
open Finset
def weight (q:ℕ):=if twoPart (q+1)=q+1 then q+1 else q
lemma le_weight (q:ℕ):q≤weight q:=by unfold weight;split <;> omega
lemma odd_mersenne_exp {q a:ℕ} (hq:q.Prime) (h:3<q) (ha:q+1=2^a):
   Odd a:=by
 rcases parityN a with he | ho
 · obtain ⟨b,hb⟩:=he
   have hv:2∣a:=⟨b,by omega⟩
   have hd:3∣q:=by
     have:=Nat.pow_sub_one_dvd_pow_sub_one 2 hv
     rw[← ha,addSub] at this
     exact this
   have:=(Nat.dvd_prime hq).mp hd
   omega
 · exact ho
lemma weight_tail (s:Finset ℕ) (hs:∀ q∈s,q.Prime) (b:ℕ) (hb:Odd b)
   (hb3:3≤b) (hmin:∀ q∈s,weight q≠q→2^b≤q+1):
   (3*2^b-4)*(∏ q∈s,weight q)≤3*2^b * ∏ q∈s,q:=by
 induction s using Finset.induction_on_min generalizing b with
 | empty => simp
 | insert q s hfirst ih =>
   have hout:q∉s:=fun h => (lt_irrefl _) (hfirst q h)
   have hp:=hs q (mem_insert_self _ _)
   have H:=ih (fun x hx => hs _ (mem_insert_of_mem hx))
   rw[prod_insert hout,prod_insert hout]
   by_cases hw:weight q=q
   · rw[hw]
     have H':=H b hb hb3 (fun x hx => hmin _ (mem_insert_of_mem hx))
     simpa only[mul_left_comm] using mulL q H'
   have hq:=hmin q (mem_insert_self _ _) hw
   obtain ⟨a,ha,ha'⟩:∃ a,q+1=2^a∧weight q=2^a:=by
     unfold weight at hw ⊢
     split at hw
     · rename_i he
       rw[if_pos he]
       exact ⟨(q+1).factorization 2,he.symm,he.symm⟩
     · contradiction
   have hab:b≤a:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp (by omega)
   have h8:8≤2^a:=powR (by decide:0<2) (show 3≤a by omega)
   have haodd:=odd_mersenne_exp hp (by omega) ha
   have H':(3*2^(a+2)-4)*(∏ x∈s,weight x)≤
       3*2^(a+2) * ∏ x∈s,x:=by
     apply H (a+2) (by rw[oddMod] at haodd ⊢;omega) (by omega)
     intro x hx hwx
     have hxq:=hfirst x hx
     have hxp:=hs x (mem_insert_of_mem hx)
     unfold weight at hwx
     split at hwx
     · rename_i he
       let c:=(x+1).factorization 2
       have hc:x+1=2^c:=he.symm
       have ho:=odd_mersenne_exp hxp (by omega) hc
       have hca:=(powLt (by decide:1<2)).mp
         (show 2^a<2^c by omega)
       rw[hc]
       apply powR (by decide)
       rw[oddMod] at haodd ho
       omega
     · contradiction
   rw[pow_add,show 2^2=4 by decide] at H'
   let F:=∏ x∈s,weight x
   let G:=∏ x∈s,x
   have ht:(3*2^a-1)*F≤3*2^a*G:=by
     rw[show 3*(2^a*4)-4=4*(3*2^a-1) by omega,
         show 3*(2^a*4)=4*(3*2^a) by ring,mul_assoc,mul_assoc] at H'
     exact Nat.le_of_mul_le_mul_left H' (by decide)
   have hbig:(3*2^a-4)*(weight q*F)≤3*2^a*(q*G):=by
     have hnum:(3*2^a-4)*weight q≤q*(3*2^a-1):=by
       rw[ha']
       have h1:3*2^a-4=3*q-1:=by omega
       have h2:3*2^a-1=3*q+2:=by omega
       rw[h1,h2,← ha]
       nlinarith only[congrArg (· * (q+1)) (show 3*q-1+1=3*q by omega)]
     rw[← mul_assoc]
     refine (mulR F hnum).trans ?_
     rw[mul_assoc]
     simpa only[mul_left_comm] using mulL q ht
   have h4:8≤2^b:=powR (by decide:0<2) hb3
   have hGF:q*G≤weight q*F:=
     mulBoth (le_weight q) (prod_le_prod (fun _ _ => nonnegN _) (fun x _ => le_weight x))
   change (3*2^b-4)*(weight q*F)≤3*2^b*(q*G)
   have hswap:=mulR (weight q*F-q*G)
     (powR (by decide:0<2) hab)
   nlinarith only[hbig,hswap,
     congrArg (· * (weight q*F)) (show 3*2^b-4+4=3*2^b by omega),
     congrArg (· * (weight q*F)) (show 3*2^a-4+4=3*2^a by omega),
     congrArg (2^b * ·) (subAdd hGF),
     congrArg (2^a * ·) (subAdd hGF)]
lemma weight_bound (s:Finset ℕ) (hs:∀ q∈s,q.Prime) (ho:∀ q∈s,3≤q):
   5*(∏ q∈s,weight q)≤8 * ∏ q∈s,q:=by
 have h:5*(∏ q∈s.erase 3,weight q)≤6 * ∏ q∈s.erase 3,q:=by
   have hx:∀ q∈s.erase 3,weight q≠q→2^3≤q+1:=by
     intro q hq hw
     have ⟨hne,hm⟩:=mem_erase.mp hq
     have h3:=ho q hm
     unfold weight at hw
     split at hw
     · rename_i hh
       unfold twoPart at hh
       rw[← hh]
       apply powR (by decide)
       exact (powLt (by decide:1<2)).mp
         (show 2^2<2^(q+1).factorization 2 by omega)
     · contradiction
   have ht:=weight_tail (s.erase 3) (fun q hq => hs _ (mem_erase.mp hq).2)
     3 (by decide) (by decide) hx
   norm_num at ht
   omega
 by_cases h3:3∈s
 · rw[← mul_prod_erase _ _ h3,← mul_prod_erase s (fun q => q) h3,
     show weight 3=4 by decide +kernel]
   omega
 · rw[erase_eq_of_notMem h3] at h
   omega
end NR
namespace NR
open Finset
def allowance (q e:ℕ):=weight q*q^(e-1)
lemma le_allowance {q e:ℕ} (he:0<e):q^e≤allowance q e:=by
 calc
   _=q*q^(e-1):=by rw[← pow_succ',subAdd he]
   _≤_:=mulR _ (le_weight q)
lemma pure_allowance {q e:ℕ} (hq:Odd q) (hq3:3≤q) (he:0<e)
   (h:twoPart (block q e)=block q e):twoPart (block q e)=allowance q e:=by
 obtain ⟨rfl,_⟩:=pure_block hq hq3 he h
 rw[show block q 1=q+1 by simp[block,sum_range_succ,add_comm]] at h ⊢
 simp[allowance,weight,h]
lemma nonpure_allowance {q e:ℕ} (hq:q.Prime) (h3:3≤q) (he:0<e)
   (h:twoPart (block q e)≠block q e):
   12*twoPart (block q e)<5*allowance q e∧
   (q≠5→8*twoPart (block q e)<3*allowance q e):=by
 have hg:=twoPart_gap (block_pos q e) h
 have hodd:=oddMod.mp (hq.odd_of_ne_two (by omega))
 have hu:8*twoPart (block q e)<3*allowance q e∨q=5:=by
   by_cases h9:9≤q
   · have ht:=block_geometric_bound (by decide:2≤9) h9 e
     have:=le_allowance (q:=q) he
     left;omega
   have hcase:q=3∨q=5∨q=7:=by omega
   rcases hcase with rfl | rfl | rfl
   · have ht:=block_bound (by decide:1<3) e
     rw[show 3^e=3*3^(e-1) by rw[← pow_succ',subAdd he]] at ht
     rw[allowance,show weight 3=4 by decide +kernel]
     left;omega
   · exact .inr rfl
   · have ht:=block_bound (by decide:1<7) e
     rw[show 7^e=7*7^(e-1) by rw[← pow_succ',subAdd he]] at ht
     rw[allowance,show weight 7=8 by decide +kernel]
     left;omega
 rcases hu with hgood | rfl
 · omega
 · have ht:=block_bound (by decide:1<5) e
   have:=le_allowance (q:=5) he
   omega
lemma block_allowance {q e:ℕ} (hq:q.Prime) (h3:3≤q) (he:0<e):
   twoPart (block q e)≤allowance q e:=by
 by_cases h:twoPart (block q e)=block q e
 · exact (pure_allowance (hq.odd_of_ne_two (by omega)) h3 he h).le
 · have:=(nonpure_allowance hq h3 he h).1
   omega
lemma allowance_bound {x:ℕ} (hx:Odd x):
   5*(∏ q∈x.primeFactors,allowance q (x.factorization q))≤8*x:=by
 have hx0:x≠0:=by have:=oddMod.mp hx;omega
 have hq:∀ q∈x.primeFactors,3≤q:=by
   intro q h
   have:=(pfPrime h).two_le
   have hd:=pfDvd h
   have:q≠2:=by rintro rfl;have:=oddMod.mp hx;omega
   omega
 have hv:=weight_bound x.primeFactors (fun _ h => pfPrime h) hq
 have hx':(∏ q∈x.primeFactors,q)*(∏ q∈x.primeFactors,q^(x.factorization q-1))=x:=by
   rw[← prod_mul_distrib]
   refine Eq.trans (prod_congr rfl (g:=fun q => q^x.factorization q) ?_)
     (pfProd hx0)
   intro q h
   have hp:=pfPrime h
   rw[← pow_succ',subAdd
     (hp.factorization_pos_of_dvd hx0 (pfDvd h))]
 unfold allowance
 rw[prod_mul_distrib,← mul_assoc]
 exact (mulR _ hv).trans_eq (by rw[mul_assoc,hx'])
end NR
namespace NR
def radical (m:ℕ):=∏ p∈m.primeFactors,p
def predecessors (m:ℕ):=∏ p∈m.primeFactors,(p-1)
lemma radical_pos (m:ℕ):0<radical m:=
 Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
lemma covered_scaled (n:ℕ):Covered n↔
   (2*n)*(2*n).totient∣2*(sigma (2*n-1)*sigma (2*n+1)):=by
 rw[mul_assoc,Nat.mul_dvd_mul_iff_left (by decide:0<2)]
 rfl
end NR
namespace NR
open Finset
def budget (x:ℕ):=∏ q∈x.primeFactors,allowance q (x.factorization q)
lemma twoPart_sigma {x:ℕ} (hx:0<x):
   twoPart (sigma x) = ∏ q∈x.primeFactors,twoPart (block q (x.factorization q)):=by
 unfold twoPart
 rw[supply_eq hx,supply,prod_pow_eq_pow_sum]
lemma odd_block_facts {x q:ℕ} (hx:Odd x) (h:q∈x.primeFactors):
   q.Prime∧3≤q∧0<x.factorization q:=by
 have hp:=pfPrime h
 have hd:=pfDvd h
 have hm:=oddMod.mp hx
 have hq:q≠2:=by rintro rfl;omega
 have:=hp.two_le
 exact ⟨hp,by omega,hp.factorization_pos_of_dvd (by omega) hd⟩
lemma twoPart_le_budget {x:ℕ} (hx:Odd x):twoPart (sigma x)≤budget x:=by
 have:=oddMod.mp hx
 rw[twoPart_sigma (by omega:0<x),budget]
 apply prod_le_prod (fun _ _ => nonnegN _)
 intro q h
 obtain ⟨hp,h3,he⟩:=odd_block_facts hx h
 exact block_allowance hp h3 he
lemma twoPart_sigma_bound {x:ℕ} (hx:Odd x):
   5*twoPart (sigma x)≤8*x:=
 (mulL _ (twoPart_le_budget hx)).trans (allowance_bound hx)
lemma budget_mul {x y:ℕ} (hx:0<x) (hy:0<y) (h:x.Coprime y):
   budget (x*y)=budget x*budget y:=by
 unfold budget
 rw[Nat.primeFactors_mul hx.ne' hy.ne',prod_union h.disjoint_primeFactors]
 congr 1
 · refine prod_congr rfl fun p hp => ?_
   have hd:¬p∣y:=(pfPrime hp).coprime_iff_not_dvd.mp
     (h.of_dvd_left (pfDvd hp))
   rw[facMul hx.ne' hy.ne',Finsupp.add_apply,
     facZero hd,add_zero]
 · refine prod_congr rfl fun p hp => ?_
   have hd:¬p∣x:=(pfPrime hp).coprime_iff_not_dvd.mp
     (h.of_dvd_right (pfDvd hp)).symm
   rw[facMul hx.ne' hy.ne',Finsupp.add_apply,
     facZero hd,zero_add]
private theorem product_loss {s:Finset ℕ} {f g:ℕ→ℕ} {q a b:ℕ}
   (hf:∀ p∈s,0<f p) (hle:∀ p∈s,f p≤g p)
   (hq:q∈s) (h:a*f q<b*g q):
   a*(∏ p∈s,f p)<b * ∏ p∈s,g p:=by
 rw[← mul_prod_erase s f hq,← mul_prod_erase s g hq,← mul_assoc,← mul_assoc]
 have hp:0 < ∏ p∈s.erase q,g p:=prod_pos fun p hm =>
   (hf p (mem_erase.mp hm).2).trans_le (hle p (mem_erase.mp hm).2)
 exact Nat.mul_lt_mul_of_lt_of_le h
   (prod_le_prod (fun _ _ => nonnegN _) (fun p hm => hle p (mem_erase.mp hm).2)) hp
lemma odd_factor_loss {x:ℕ} (hx:Odd x) (h:twoPart (sigma x)≠sigma x):
   12*twoPart (sigma x)<5*budget x∧
   (¬ 5∣x→8*twoPart (sigma x)<3*budget x):=by
 have h0:0<x:=by have:=oddMod.mp hx;omega
 rw[twoPart_sigma h0,sigma_blocks h0] at h
 rw[twoPart_sigma h0,budget]
 obtain ⟨q,hq,hn⟩:∃ q∈x.primeFactors,
     twoPart (block q (x.factorization q))≠block q (x.factorization q):=by
   by_contra! he
   exact h (prod_congr rfl he)
 obtain ⟨hp,h3,he⟩:=odd_block_facts hx hq
 have hn':=nonpure_allowance hp h3 he hn
 have hle:∀ p∈x.primeFactors,twoPart (block p (x.factorization p))≤
     allowance p (x.factorization p):=by
   intro p hm
   obtain ⟨hpp,hp3,hpe⟩:=odd_block_facts hx hm
   exact block_allowance hpp hp3 hpe
 refine ⟨product_loss (fun _ _ => twoPart_pos _) hle hq hn'.1,fun h5 =>
   product_loss (fun _ _ => twoPart_pos _) hle hq (hn'.2 ?_)⟩
 exact fun hq5 => h5 (hq5 ▸ pfDvd hq)
private theorem combine_loss {a b c d w:ℕ}
   (ha:12*a<5*c) (hb:8*b<3*d) (hw:5*(c*d)≤8*w):
   4*(a*b)<w:=by
 have hm:=Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega)
 nlinarith only[hm,hw]
lemma two_odd_factors {x y:ℕ} (hx:Odd x) (hy:Odd y) (hc:x.Coprime y)
   (hl:twoPart (sigma x)≠sigma x) (hr:twoPart (sigma y)≠sigma y):
   4*(twoPart (sigma x)*twoPart (sigma y))<x*y:=by
 have h0:0<x:=by have:=oddMod.mp hx;omega
 have h1:0<y:=by have:=oddMod.mp hy;omega
 have hw:5*budget (x*y)≤8*(x*y):=
   allowance_bound (Nat.odd_mul.mpr ⟨hx,hy⟩)
 rw[budget_mul h0 h1 hc] at hw
 have hL:=odd_factor_loss hx hl
 have hR:=odd_factor_loss hy hr
 by_cases h5:5∣y
 · have h5':¬ 5∣x:=pr5.coprime_iff_not_dvd.mp (hc.of_dvd_right h5).symm
   rw[mul_comm (budget x)] at hw
   rw[mul_comm (twoPart (sigma x))]
   exact combine_loss hR.1 (hL.2 h5') hw
 · exact combine_loss hL.1 (hR.2 h5) hw
lemma sigma_lower {x:ℕ} (hx:1<x):x+1≤ sigma x:=by
 have h1:1∈x.properDivisors:=Nat.mem_properDivisors.mpr ⟨one_dvd _,hx⟩
 have hs:=single_le_sum (f:=fun i:ℕ => i) (fun _ _ => nonnegN _) h1
 rw[sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self]
 omega
lemma sigma_strict {x:ℕ} (hx:1<x) (hc:¬x.Prime):x+1< sigma x:=by
 have h:=sigma_lower hx
 rw[sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self] at h ⊢
 rw[← Nat.sum_properDivisors_eq_one_iff_prime] at hc
 omega
lemma nonpure_near_power {x k:ℕ} (hx:Odd x)
   (hlo:2^k< sigma x) (hhi:8*x<5*2^(k+1)):
   twoPart (sigma x)≠sigma x:=by
 intro he
 rw[← he] at hlo
 have hk:=(powLt (by decide:1<2)).mp hlo
 have hle:2^(k+1)≤twoPart (sigma x):=powR (by decide) hk
 have:=twoPart_sigma_bound hx
 omega
lemma power_two {k:ℕ} (hk:1≤k) (h:Covered (2^k)):
   (2*2^k-1).Prime:=by
 by_cases he:k=1
 · subst k;decide
 have hk2:2≤k:=by omega
 have hn:4≤2^k:=powR (by decide:0<2) hk2
 let x:=2*2^k-1
 let y:=2*2^k+1
 have hx:Odd x:=oddMod.mpr (by unfold x;omega)
 have hy:Odd y:=oddMod.mpr (by unfold y;omega)
 have hx1:1<x:=by unfold x;omega
 have hy1:1<y:=by unfold y;omega
 by_contra hc
 have hl:twoPart (sigma x)≠sigma x:=by
   apply nonpure_near_power (k:=k+1) hx
   · have:=sigma_strict hx1 hc
     rw[pow_succ']
     unfold x at *
     omega
   · rw[pow_succ',pow_succ']
     unfold x;omega
 have hr:twoPart (sigma y)≠sigma y:=by
   apply nonpure_near_power (k:=k+1) hy
   · have:=sigma_lower hy1
     rw[pow_succ']
     unfold y at *
     omega
   · rw[pow_succ',pow_succ']
     unfold y;omega
 have hxy:x.Coprime y:=neighbors_coprime (by omega:1<2^k)
 have hlt:=two_odd_factors hx hy hxy hl hr
 have hφ:(2*2^k).totient=2^k:=by
   rw[← pow_succ',Nat.totient_prime_pow_succ pr2,show 2-1=1 by rfl,mul_one]
 change 2^k*(2*2^k).totient∣sigma x*sigma y at h
 rw[hφ,← pow_add] at h
 have hL:=sigma_pos (show 0<x by omega)
 have hU:=sigma_pos (show 0<y by omega)
 have hm:2^(k+k)∣twoPart (sigma x*sigma y):=
   (pr2.pow_dvd_iff_dvd_ordProj (Nat.mul_pos hL hU).ne').mp h
 rw[twoPart_mul hL hU,pow_add] at hm
 have hle:=leDvd (Nat.mul_pos (twoPart_pos _) (twoPart_pos _)) hm
 have eq:x+1=2*2^k:=by unfold x;omega
 unfold y at hlt
 nlinarith only[hlt,hle,congrArg (· * (2*2^k+1)) eq,eq]
lemma power_two_original {k:ℕ} (hn:1<2^k)
   (h:(2*(2^k)^2).totient∣sigma (4*(2^k)^2-1)):
   (2*2^k-1).Prime:=by
 rw[totient_identity hn,sigma_identity hn] at h
 exact power_two (show 1≤k by by_contra! hz;rw[show k=0 by omega,pow_zero] at hn;omega) h
end NR
namespace NR
lemma block_order {q e p:ℕ} (hq:1<q) (hp:p.Prime) (h:p∣block q e):
   orderOf (q:ZMod p)∣e+1∧orderOf (q:ZMod p)∣p-1:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hpow:q^(e+1) ≡ 1 [MOD p]:=
   Nat.ModEq.of_dvd (dvd_mul_left p _) ((block_dvd_iff hq e p).mp h)
 have hm:(q:ZMod p)^(e+1)=1:=by
   simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hpow
 have hne:(q:ZMod p)≠0:=by
   intro h0
   simp[h0] at hm
 exact ⟨orderOf_dvd_of_pow_eq_one hm,ZMod.orderOf_dvd_card_sub_one hne⟩
lemma block_order_one {q e p:ℕ} (hq:1<q) (hp:p.Prime)
   (hc:(e+1).Coprime (p-1)) (h:p∣block q e):p∣q-1:=by
 obtain ⟨hl,hr⟩:=block_order hq hp h
 have he:=(hc.of_dvd_left hl).eq_one_of_dvd hr
 have h1:(q:ZMod p)=1:=orderOf_eq_one_iff.mp he
 rw[← modSub hq.le]
 exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using h1)).symm
lemma block_lte {q p:ℕ} (hq:1<q) (hp:p.Prime) (ho:Odd p)
   (h:p∣q-1) (e:ℕ):
   (block q e).factorization p=(e+1).factorization p:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hnot:¬p∣q:=by
   intro hd
   have hh:=Nat.dvd_sub hd h
   rw[Nat.sub_sub_self hq.le] at hh
   exact hp.not_dvd_one hh
 have ht:=padicValNat.pow_sub_pow ho hq h hnot (Nat.succ_ne_zero e)
 rw[one_pow,← block_identity hq.le,addSub,
   padicValNat.mul (by omega) (block_pos q e).ne'] at ht
 rw[Nat.factorization_def _ hp,Nat.factorization_def _ hp]
 exact Nat.add_left_cancel ht
end NR
namespace NR
open Finset
def part (p x:ℕ):=p^x.factorization p
lemma part_pos (p x:ℕ):0<part p x:=Nat.ordProj_pos x p
lemma pure_order_obstruction {p q e:ℕ} (hp:p.Prime) (ho:Odd p)
   (hq:1<q) (hqo:Odd q) (he:0<e)
   (h:part p (block q e)=block q e):
   Odd (e+1)∧¬ (e+1).Coprime (p-1):=by
 have hodd:Odd (block q e):=by
   rw[← h,part];exact ho.pow
 have hb:=block_at_one (show q ≡ 1 [MOD 2] from oddMod.mp hqo) e
 have hh:Odd (e+1):=oddMod.mpr (Eq.trans (show (e+1) % 2=block q e % 2 from hb.symm) (oddMod.mp hodd))
 refine ⟨hh,fun hc => ?_⟩
 have hpdiv:p∣block q e:=by
   have ht:=block_gt_one (by omega:0<q) he
   have hne:(block q e).factorization p≠0:=by
     intro hz
     rw[part,hz,pow_zero] at h;omega
   exact (hp.dvd_iff_one_le_factorization (block_pos q e).ne').mpr (by omega)
 have hh':=block_lte hq hp ho (block_order_one hq hp hc hpdiv) e
 have hbound:block q e≤e+1:=by
   rw[← h,part,hh']
   exact Nat.ordProj_le p (by omega)
 have hpow:=powL (show 2≤q from hq) e
 have hs:e<2^e:=Nat.lt_two_pow_self
 rw[show block q e=block q (e-1)+q^e by
   cases e with
   | zero => omega
   | succ e => exact sum_range_succ _ _] at hbound
 have:=block_pos q (e-1)
 omega
end NR
namespace NR.OddPower
open Finset
variable {q e p d g:ℕ}
def rest (p S:ℕ):=S/part p S
lemma rest_pos {S:ℕ} (p:ℕ) (hs:0<S):0<rest p S:=
 Nat.ordCompl_pos p hs.ne'
lemma part_rest (p S:ℕ):part p S*rest p S=S:=
 Nat.ordProj_mul_ordCompl_eq_self _ _
lemma rest_dvd (p S:ℕ):rest p S∣S:=Nat.ordCompl_dvd _ _
lemma rest_mul (p x y:ℕ):rest p (x*y)=rest p x*rest p y:=
 Nat.ordCompl_mul _ _ _
lemma split_block (hq:1<q) (hg:0<g) (hd:0<d)
   (he:e+1=g*d):
   block q e=block q (g-1)*block (q^g) (d-1):=by
 have h₁:=block_identity hq.le (g-1)
 rw[subAdd hg] at h₁
 have hqg:1<q^g:=one_lt_pow₀ hq hg.ne'
 have h₂:=block_identity hqg.le (d-1)
 rw[subAdd hd,← pow_mul,← he,← block_identity hq.le] at h₂
 have h₃:q^g-1=(q-1)*block q (g-1):=by omega
 rw[h₃,mul_assoc] at h₂
 exact cancelL (by omega:0<q-1) (cancelAdd h₂.symm)
lemma square_lower (hq:3≤q) (hg:1≤g):
   g^2≤block q (g-1):=by
 induction g,hg using Nat.le_induction with
 | base => simp[block]
 | succ g hg ih =>
   have h:2*g+1≤q^g:=by
     clear ih
     induction g,hg using Nat.le_induction with
     | base => simpa using hq
     | succ g hg ih =>
       rw[pow_succ]
       have:=mulBoth ih hq
       omega
   rw[addSub,show block q g=block q (g-1)+q^g by
     have:=sum_range_succ (fun i => q^i) g
     unfold block
     rwa[subAdd hg]]
   nlinarith only[h,ih]
lemma cube_pow (hg:2≤g):g^3≤3^g:=by
 induction g,hg using Nat.le_induction with
 | base => decide
 | succ g hg ih =>
   by_cases ht:g=2
   · subst g;decide
   rw[pow_succ 3]
   have h₃:3*(g+1)≤4*g:=by omega
   have h₄:=powL h₃ 3
   rw[mul_pow,mul_pow] at h₄
   omega
lemma composite_length (hp:p.Prime) (ho:Odd p) (hq:3≤q) (he:0<e)
   (hcom:¬ (e+1).Prime):e+1≤rest p (block q e):=by
 let d:=(e+1).minFac
 have hd:2≤d:=(Nat.minFac_prime (by omega:e+1≠1)).two_le
 obtain ⟨g,hg'⟩:=Nat.minFac_dvd (e+1)
 have hdg:e+1=d*g:=hg'
 have hdg':d≤g:=Nat.le_of_mul_le_mul_left (by
   rw[← hdg,← sq]
   exact Nat.minFac_sq_le_self (by omega) hcom) (by omega)
 have hg:2≤g:=by omega
 have hqg:1<q^g:=one_lt_pow₀ (by omega:1<q) (by omega)
 rw[split_block (by omega:1<q) (by omega:0<g) (by omega:0<d)
   (hdg.trans (mul_comm _ _)),rest_mul]
 by_cases h:p∣block q (g-1)
 · have hpow:p∣q^g-1:=by
     have hi:=block_identity (by omega:1≤q) (g-1)
     rw[subAdd (by omega:1≤g)] at hi
     rw[← hi,addSub]
     exact dvd_mul_of_dvd_right h _
   have hpart:part p (block (q^g) (d-1))≤d:=by
     unfold part
     rw[block_lte hqg hp ho hpow,subAdd (by omega:1≤d)]
     exact Nat.ordProj_le _ (by omega)
   have hlarge:d*(e+1)≤block (q^g) (d-1):=by
     have hl:q^g≤(q^g)^(d-1):=le_self_pow₀ hqg.le (by omega)
     have hlo:(q^g)^(d-1)≤block (q^g) (d-1):=by
       rw[block,sum_range_succ];exact Nat.le_add_left _ _
     rw[hdg,← mul_assoc]
     exact (mulR g (mulBoth hdg' hdg')).trans
       (by
         rw[← sq,← pow_succ]
         exact (cube_pow hg).trans ((powL hq g).trans (hl.trans hlo)))
   have hrest:e+1≤rest p (block (q^g) (d-1)):=by
     apply Nat.le_of_mul_le_mul_left _ (by omega:0<d)
     exact hlarge.trans ((part_rest _ _).symm.le.trans (mulR _ hpart))
   exact hrest.trans (leMulL _ (rest_pos _ (block_pos _ _)))
 · have hi:rest p (block q (g-1))=block q (g-1):=by
     simp[rest,part,facZero h]
   rw[hi,hdg]
   exact (mulR g hdg').trans (by
     rw[← sq]
     exact (square_lower hq (by omega)).trans
       (leMulR _ (rest_pos _ (block_pos _ _))))
lemma prime_length_divisor {r:ℕ} (hq:1<q) (hl:(e+1).Prime)
   (hr:r.Prime) (hs:r∣block q e):r=e+1∨e+1∣r-1:=by
 by_cases hh:(e+1).Coprime (r-1)
 · left
   have hd:=block_order_one hq hr hh hs
   have hmod:=(modSub hq.le).mpr hd
   have hh':=(block_at_one hmod.symm e).symm.trans hs.modEq_zero_nat
   exact (Nat.prime_dvd_prime_iff_eq hr hl).mp (modZero.mp hh')
 · exact .inr (not_not.mp (mt hl.coprime_iff_not_dvd.mpr hh))
lemma prime_length (hp:p.Prime) (ho:Odd p) (hq:3≤q) (hqo:Odd q)
   (he:0<e) (h:rest p (block q e)=1):
   (e+1).Prime∧3≤e+1∧e+1∣p-1:=by
 have hl:(e+1).Prime:=by
   by_contra hno
   have:=composite_length hp ho hq he hno
   omega
 have hs:=part_rest p (block q e)
 rw[h,mul_one] at hs
 obtain ⟨h₁,h₂⟩:=pure_order_obstruction hp ho (by omega:1<q) hqo he hs
 have:=oddMod.mp h₁
 exact ⟨hl,by omega,not_not.mp (mt hl.coprime_iff_not_dvd.mpr h₂)⟩
end NR.OddPower
namespace NR.OddPower
variable {p q r e j i a b l:ℕ}
lemma lift_lt (hp:p.Prime) (ho:Odd p) (hab:a<b) (hle:0<l)
   (hpl:¬ p∣l) (hpa:¬p∣b) (hm:a ≡ b [MOD p])
   (hh:a^l ≡ b^l [MOD p^j]):a ≡ b [MOD p^j]:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hi:=padicValNat.pow_sub_pow ho hab ((modSub hab.le).mp hm)
   hpa hle.ne'
 rw[← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
     ← Nat.factorization_def _ hp,facZero hpl,add_zero] at hi
 have hlt:=Nat.pow_lt_pow_left hab hle.ne'
 rw[modSub hlt.le,hp.pow_dvd_iff_le_factorization (by omega),hi] at hh
 rw[modSub hab.le,hp.pow_dvd_iff_le_factorization (by omega)]
 exact hh
lemma lift (hp:p.Prime) (ho:Odd p) (hle:0<l)
   (hpl:¬ p∣l) (hm:a ≡ b [MOD p]) (hj:0<j)
   (ha:a^l ≡ 1 [MOD p^j]) (hb:b^l ≡ 1 [MOD p^j]):a ≡ b [MOD p^j]:=by
 have hn (t:ℕ) (h:t^l ≡ 1 [MOD p^j]):¬p∣t:=by
   intro ht
   have htp:t^l ≡ 0 [MOD p]:=(ht.trans (dvd_pow_self t hle.ne')).modEq_zero_nat
   exact hp.not_dvd_one (modZero.mp
     ((h.symm.of_dvd (dvd_pow_self p hj.ne')).trans htp))
 rcases lt_trichotomy a b with he | he | he
 · exact lift_lt hp ho he hle hpl (hn b hb) hm (ha.trans hb.symm)
 · rw[he]
 · exact (lift_lt hp ho he hle hpl (hn a ha) hm.symm (hb.trans ha.symm)).symm
lemma power_residue (hp:p.Prime) (ho:Odd p) (hl:l.Prime)
   (hpl:¬p∣l) (hj:0<j) (hq:¬ q ≡ 1 [MOD p])
   (hq':q^l ≡ 1 [MOD p^j]) (hr':r^l ≡ 1 [MOD p^j]):
   ∃ u<l,q^u ≡ r [MOD p^j]:=by
 letI:Fact p.Prime:=⟨hp⟩
 letI:Fact l.Prime:=⟨hl⟩
 letI:NeZero l:=⟨hl.ne_zero⟩
 have h (v:ℕ) (hv:v^l ≡ 1 [MOD p^j]):(v:ZMod p)^l=1:=by
   simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr
     (hv.of_dvd (dvd_pow_self p hj.ne'))
 have hne:(q:ZMod p)≠1:=by
   intro he
   exact hq ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using he))
 have hpr:IsPrimitiveRoot (q:ZMod p) l:=by
   simpa only[orderOf_eq_prime (h q hq') hne] using IsPrimitiveRoot.orderOf (q:ZMod p)
 obtain ⟨u,hu,hu'⟩:=hpr.eq_pow_of_pow_eq_one (h r hr')
 have hm:q^u ≡ r [MOD p]:=(ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hu')
 refine ⟨u,hu,lift hp ho hl.pos hpl hm hj ?_ hr'⟩
 rw[← pow_mul,mul_comm u l,pow_mul]
 simpa using hq'.pow u
lemma block_strict {q:ℕ} (he:0<e):q^e<block q e:=by
 obtain ⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero he.ne'
 rw[show block q (e+1)=block q e+q^(e+1) from Finset.sum_range_succ _ _]
 change q^(e+1)<block q e+q^(e+1)
 have:=block_pos q e
 omega
end NR.OddPower
namespace NR
open Finset
def AllPrimes (m:ℕ):=(m-1).primeFactors ∪ m.primeFactors ∪ (m+1).primeFactors
def QuotientAt (m J:ℕ):Prop:=
 2*(sigma (m-1)*sigma (m+1))=m*m.totient*J
lemma has_quotient {n:ℕ} (h:Covered n):∃ J,QuotientAt (2*n) J:=
 (covered_scaled n).mp h
lemma sigma_radical_bound {m:ℕ} (hm:0< m):
   sigma m*predecessors m≤ m*radical m:=by
 have hprod:(∏ q∈m.primeFactors,q^m.factorization q)=m:=
   pfProd hm.ne'
 have he:=prod_le_prod (s:=m.primeFactors)
   (f:=fun q => block q (m.factorization q)*(q-1))
   (g:=fun q => q^m.factorization q*q)
   (fun _ _ => nonnegN _) (by
     intro q hq
     rw[mul_comm,mul_comm _ q]
     exact (block_bound (pfPrime hq).one_lt _).le)
 rwa[prod_mul_distrib,prod_mul_distrib,hprod,← sigma_blocks hm] at he
lemma quotient_bound {n J:ℕ} (hn:1<n) (h:QuotientAt (2*n) J):
   J*(∏ q∈AllPrimes (2*n),(q-1))<2 * ∏ q∈AllPrimes (2*n),q:=by
 let m:=2*n
 have hm:2< m:=by unfold m;omega
 have hlo:0< m-1:=by omega
 have hhi:0< m+1:=by omega
 have hpos:0< m:=by omega
 have hc₁:(m-1).Coprime m:=by
   conv_rhs => rw[show m=m-1+1 by omega]
   exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)|>.symm
 have hc₂:m.Coprime (m+1):=Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
 have hc₃:(m-1).Coprime (m+1):=neighbors_coprime hn
 have hdis:Disjoint ((m-1).primeFactors ∪ m.primeFactors) (m+1).primeFactors:=
   disjoint_union_left.mpr ⟨hc₃.disjoint_primeFactors,hc₂.disjoint_primeFactors⟩
 change J*(∏ q∈AllPrimes m,(q-1))<2 * ∏ q∈AllPrimes m,q
 rw[AllPrimes,prod_union hdis,prod_union hc₁.disjoint_primeFactors,
     prod_union hdis,prod_union hc₁.disjoint_primeFactors]
 change J*(predecessors (m-1)*predecessors m*predecessors (m+1)) <
   2*(radical (m-1)*radical m*radical (m+1))
 have ht:m.totient*radical m=m*predecessors m:=Nat.totient_mul_prod_primeFactors _
 have hs:=mulBoth (sigma_radical_bound hlo) (sigma_radical_bound hhi)
 change 2*(sigma (m-1)*sigma (m+1))=m*m.totient*J at h
 have H:=congrArg (fun v => v*radical m) h
 have hi:=congrArg (fun v => v*(m*J)) ht
 have he:2*(sigma (m-1)*sigma (m+1))*radical m=m^2*predecessors m*J:=by
   nlinarith only[H,hi]
 have hlt:(m-1)*(m+1)< m^2:=by
   nlinarith only[congrArg (· * (m+1)) (subAdd hpos)]
 have hlt':=ltMulR hlt
   (mul_pos (mul_pos (radical_pos (m-1)) (radical_pos m)) (radical_pos (m+1)))
 apply Nat.lt_of_mul_lt_mul_left (a:=m^2)
 nlinarith only[congrArg (fun z => z*(predecessors (m-1)*predecessors (m+1))) he,
   mulR (radical m) hs,hlt']
end NR
namespace NR
open Finset
lemma four_dvd_of_square {p y:ℕ} (hp:p.Prime) (h3:3≤p) (hd:p∣y^2+1):
   4∣p-1:=by
 haveI:Fact p.Prime:=⟨hp⟩
 haveI:Fact (2<p):=⟨h3⟩
 let z:ZMod p:=y
 have h2:z^2 = -1:=by
   apply eq_neg_of_add_eq_zero_left
   simpa[z] using (ZMod.natCast_eq_zero_iff _ p).mpr hd
 have hne:z≠0:=by intro h;rw[h] at h2;simp at h2
 have h4:z^4=1:=by rw[show 4=2*2 by decide,pow_mul,h2];simp
 have hno:¬ orderOf z∣2:=fun h =>
   ZMod.neg_one_ne_one (h2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
 have hh:orderOf z=4:=by
   obtain ⟨a,ha,h⟩:=(Nat.dvd_prime_pow pr2 (m:=2)).mp
     (orderOf_dvd_of_pow_eq_one h4)
   rw[h] at hno ⊢
   rcases (by omega:a=0∨a=1∨a=2) with rfl | rfl | rfl <;> first | rfl | contradiction
 exact hh ▸ ZMod.orderOf_dvd_card_sub_one hne
lemma odd_square_mod_eight {y:ℕ} (hy:Odd y):y^2 ≡ 1 [MOD 8]:=by
 have ho:=oddMod.mp hy
 have h:y ≡ y % 8 [MOD 8]:=by simp[modN]
 apply (h.pow 2).trans
 rcases (by omega:y % 8=1∨y % 8=3∨y % 8=5∨y % 8=7) with h | h | h | h <;>
   rw[h] <;> decide
end NR
namespace NR.Balance
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega
variable {n x y p q:ℕ}
structure Bad (n:ℕ):Prop where
 gt:1<n
 cover:Covered n
 comp:¬(2*n-1).Prime
structure Split (n x y:ℕ):Prop extends Bad n where
 order:(x=2*n-1∧y=2*n+1)∨(x=2*n+1∧y=2*n-1)
namespace Split
variable (h:Split n x y)
include h
lemma pos:0<x∧0<y:=by have:=h.gt;have:=h.order;omega
end Split
end NR.Balance
namespace NR
open ArithmeticFunction
open scoped ArithmeticFunction.Omega
namespace Balance
variable {n x y j:ℕ}
lemma Bad.lower (h:Bad n):Split n (2*n-1) (2*n+1):=⟨h,.inl ⟨rfl,rfl⟩⟩
lemma Bad.upper (h:Bad n):Split n (2*n+1) (2*n-1):=⟨h,.inr ⟨rfl,rfl⟩⟩
end Balance
open Balance
end NR
namespace NR.Cut
open Finset Balance
variable {m n x y f g:ℕ} {s:Finset ℕ}
lemma r_dvd (hy:0<y) (hs:s ⊆ y.primeFactors):R s∣y:=by
 apply dvd_trans _ (mass_dvd hy hs)
 apply prod_dvd_prod_of_dvd
 intro q hq
 have h:=hs hq
 exact dvd_pow_self q ((pfPrime h).factorization_pos_of_dvd hy.ne'
   (pfDvd h)).ne'
end NR.Cut
namespace NR.Balance.Split
open Finset Cut
variable {n x y:ℕ} (h:Split n x y)
include h
lemma above:2*n< sigma y:=by
 have ht:=h.gt
 rcases h.order with ⟨_,he⟩|⟨_,he⟩
 · by_cases hp:y.Prime
   · rw[sigma_prime hp];omega
   have:=sigma_strict (show 1<y by omega) hp
   omega
 · have:=sigma_strict (show 1<2*n-1 by omega) h.comp
   rw[he]
   omega
end NR.Balance.Split
namespace NR.Scale
open OddPower Finset
variable {x A k q j e t b u M:ℕ}
lemma two_lift (hq:3≤q) (ho:Odd q) (he:Even (e+1)):
   2*part 2 (block q e)=part 2 (q+1)*part 2 (e+1):=by
 have hh:=padicValNat.pow_two_sub_one (by omega:1<q) ho.not_two_dvd_nat
   (Nat.succ_ne_zero e) he
 rw[← block_identity (by omega:1≤q),addSub,padicValNat.mul
   (by omega) (block_pos _ _).ne'] at hh
 have h:(block q e).factorization 2+1=(q+1).factorization 2+(e+1).factorization 2:=by
   simp only[Nat.factorization_def _ pr2]
   simp only[Nat.succ_eq_add_one] at hh
   omega
 rw[part,part,part,← pow_succ',h,pow_add]
end NR.Scale
namespace NR.Six
open Finset
def regular (x:ℕ):Prop:=∃ i j:ℕ,x=2^(i+1)*3^j
def value (ij:ℕ × ℕ):=2^(ij.1+1)*3^ij.2
lemma halves (n:ℕ):(∑ i∈range n,(1:ℚ)/2^(i+1))+1/2^n=1:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw[sum_range_succ,pow_succ _ n]
   apply Eq.trans _ ih
   ring
lemma thirds (n:ℕ):(∑ j∈range n,(1:ℚ)/3^j)+3/(2*3^n)=3/2:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw[sum_range_succ,pow_succ]
   apply Eq.trans _ ih
   ring
lemma rectangle (a b:ℕ):
   (∑ v∈range a ×ˢ range b,(1:ℚ)/value v)≤3/2:=by
 rw[sum_product]
 simp only[value,castMul,castPow,castN,one_div,mul_inv]
 simp_rw [← mul_sum,← sum_mul,← one_div]
 apply le_trans (mul_le_mul (b:=(1:ℚ)) (d:=3/2) ?_ ?_ ?_ ?_) (by norm_num)
 · have:=halves a
   have h:0≤(1:ℚ)/2^a:=by positivity
   linarith
 · have:=thirds b
   have h:0≤(3:ℚ)/(2*3^b):=by positivity
   linarith
 · exact sum_nonneg fun _ _ => by positivity
 · exact zero_le_one
lemma grid (s:Finset ℕ) (hs:∀ x∈s,regular x):
   (∑ x∈s,(1:ℚ)/x)≤3/2:=by
 have h (x:ℕ):∃ v,x∈s→ value v=x:=by
   by_cases hx:x∈s
   · obtain ⟨i,j,h⟩:=hs x hx
     exact ⟨(i,j),fun _ => h.symm⟩
   exact ⟨(0,0),fun h => (hx h).elim⟩
 choose v hv using h
 obtain ⟨a,ha⟩:=exists_nat_subset_range (s.image (fun x => (v x).1))
 obtain ⟨b,hb⟩:=exists_nat_subset_range (s.image (fun x => (v x).2))
 have hsub:s.image v ⊆ range a ×ˢ range b:=by
   intro ij hij
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hij
   exact mem_product.mpr ⟨ha (mem_image_of_mem _ hx),hb (mem_image_of_mem _ hx)⟩
 have hi:Set.InjOn v (↑s):=
   fun x hx y hy h => (hv x hx).symm.trans ((congrArg value h).trans (hv y hy))
 have ht:=(sum_le_sum_of_subset_of_nonneg (f:=fun v => (1:ℚ)/value v) hsub
   (fun _ _ _ => by positivity)).trans (rectangle a b)
 rw[sum_image hi] at ht
 exact (sum_congr rfl (fun x hx => by rw[hv x hx])).symm.le.trans ht
set_option maxHeartbeats 900000 in
def small:Finset ℕ:={2,4,6,8,12,16,18,24,32,36,48,54,64,72,96,108,128,144,162,192,216,256,288}
set_option maxHeartbeats 900000 in
lemma tail (s:Finset ℕ) (hs:∀ q∈s,regular (q+1)∧288<q+1):
   (∑ q∈s,(1:ℚ)/↑(q+1))≤613/20736:=by
 have hsmall:∀ x∈small,regular x:=by
   have h:∀ x∈small,∃ i∈range 8,∃ j∈range 6,x=2^(i+1)*3^j:=by decide +kernel
   intro x hx
   obtain ⟨i,_,j,_,he⟩:=h x hx
   exact ⟨i,j,he⟩
 have hsum:(∑ x∈small,(1:ℚ)/x)=30491/20736:=by
   norm_num[small,Finset.sum_insert]
 have hdis:Disjoint small (s.image (·+1)):=by
   apply disjoint_left.mpr
   intro x hx h
   obtain ⟨q,hq,rfl⟩:=mem_image.mp h
   exact (hs q hq).2.not_ge ((by decide:∀ a∈small,a≤288) _ hx)
 have h:=grid (small ∪ s.image (·+1)) (by
   intro x hx
   rcases mem_union.mp hx with h|h
   · exact hsmall _ h
   obtain ⟨q,hq,rfl⟩:=mem_image.mp h
   exact (hs q hq).1)
 rw[sum_union hdis,hsum,sum_image (by intro a _ b _ h;exact cancelAdd h)] at h
 linarith
set_option maxHeartbeats 900000 in
lemma loss (s:Finset ℕ):
   ((↑(∏ q∈s,(q+1:ℕ))):ℚ)*(1-∑ q∈s,(1:ℚ)/↑(q+1))≤↑(∏ q∈s,q):=by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert q s hq ih =>
   rw[prod_insert hq,sum_insert hq,prod_insert hq,castMul,castMul]
   let x:ℚ:=↑(∏ q∈s,(q+1:ℕ))
   let y:ℚ:=∑ q∈s,(1:ℚ)/↑(q+1)
   have hz:0≤x*y:=by
     have hy:0≤y:=sum_nonneg (fun _ _ => by positivity)
     have hx:0≤x:=castPos _
     exact mul_nonneg hx hy
   have he:(↑(q+1:ℕ):ℚ)*(1/↑(q+1:ℕ))=1:=by
     rw[one_div,mul_inv_cancel₀ (by positivity)]
   apply le_trans _ (mul_le_mul_of_nonneg_left ih (castPos q))
   change (↑(q+1:ℕ):ℚ)*x*(1-(1/↑(q+1:ℕ)+y))≤↑q*(x*(1-y))
   push_cast at he ⊢
   nlinarith only[congrArg (x * ·) he,hz]
set_option maxHeartbeats 900000 in
lemma tail_ratio (s:Finset ℕ) (hs:∀ q∈s,regular (q+1)∧288<q+1):
   20123*(∏ q∈s,(q+1))≤20736*(∏ q∈s,q):=by
 have h:=mul_le_mul_of_nonneg_left (tail s hs) (castPos (α:=ℚ) (∏ q∈s,(q+1:ℕ)))
 apply (Nat.cast_le (α:=ℚ)).mp
 rw[castMul,castMul,castN,castN]
 linarith only[h,loss s]
set_option maxHeartbeats 900000 in
def first:Finset ℕ:={5,7,11,17,23,31,47,53,71,107,127,191}
set_option maxHeartbeats 900000 in
lemma first_mem {q:ℕ} (hp:q.Prime) (hq:5≤q) (hr:regular (q+1)) (h:q+1≤288):
   q∈first:=by
 obtain ⟨i,j,hij⟩:=hr
 have h₁:=leMulR (2^(i+1)) (by positivity:0<3^j)
 have h₂:=leMulL (3^j) (by positivity:0<2^(i+1))
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^9)
 have hj:=(powLt (by decide:1<3)).mp (by omega:3^j<3^6)
 have he:∀ i:Fin 8,∀ j:Fin 6,let w:=2^(i.val+1)*3^j.val-1;
   w+1≤288→5≤w→ w.Prime→ w∈first:=by decide +kernel
 have hx:=he ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at hx
 rw[← hij,addSub] at hx
 exact hx h hq hp
set_option maxHeartbeats 900000 in
lemma first_ratio (s:Finset ℕ) (hs:s ⊆ first):
   10*20736*(∏ q∈s,(q+1))<19*20123*(∏ q∈s,q):=by
 have h:10*20736*(∏ q∈first,(q+1))<19*20123*(∏ q∈first,q):=by decide +kernel
 have hi:=prod_le_prod (s:=first \ s) (f:=fun i => i) (g:=fun i => i+1)
   (fun _ _ => nonnegN _) (fun _ _ => Nat.le_succ _)
 rw[← prod_sdiff hs,← prod_sdiff hs] at h
 apply Nat.lt_of_mul_lt_mul_right (a:=∏ q∈first \ s,q)
 nlinarith only[h,mulR (∏ q∈s,(q+1)) hi]
set_option maxHeartbeats 900000 in
lemma regular_ratio (s:Finset ℕ) (hs:∀ q∈s,q.Prime∧5≤q∧regular (q+1)):
   10*(∏ q∈s,(q+1))<19*(∏ q∈s,q):=by
 let t:=s.filter (fun q => q+1≤288)
 have hsub:t ⊆ s:=filter_subset _ _
 have hlo:=first_ratio t (by
   intro q hq
   obtain ⟨hm,he⟩:=mem_filter.mp hq
   obtain ⟨hp,h5,hr⟩:=hs q hm
   exact first_mem hp h5 hr he)
 have hhi:=tail_ratio (s \ t) (by
   intro q hq
   obtain ⟨hm,he⟩:=mem_sdiff.mp hq
   exact ⟨(hs q hm).2.2,lt_of_not_ge fun h => he (mem_filter.mpr ⟨hm,h⟩)⟩)
 have hz:0 < ∏ q∈s \ t,q:=prod_pos fun q hq => (hs q (mem_sdiff.mp hq).1).1.pos
 rw[← prod_sdiff hsub,← prod_sdiff hsub]
 nlinarith only[mulR (∏ q∈t,(q+1)) hhi,ltMulR hlo hz]
end NR.Six
namespace NR.Six
open OddPower Finset
variable {x q e i j n m:ℕ}
def outside (x:ℕ):=rest 3 (rest 2 x)
lemma outside_pos (hx:0<x):0<outside x:=rest_pos _ (rest_pos _ hx)
lemma outside_mul (x y:ℕ):outside (x*y)=outside x*outside y:=by
 rw[outside,rest_mul,rest_mul]
 rfl
lemma outside_dvd:outside x∣x:=(rest_dvd 3 _).trans (rest_dvd 2 x)
lemma clean (hx:0<x):¬2∣outside x∧¬3∣outside x:=
 ⟨fun h => ordND pr2 hx.ne' (h.trans (rest_dvd 3 _)),
   ordND pr3 (rest_pos 2 hx).ne'⟩
lemma outside_ge (hx:0<x) (h:outside x≠1):5≤outside x:=by
 obtain ⟨_,_⟩:=clean hx
 have:=outside_pos hx
 omega
lemma unpack (hx:0<x):part 2 x*part 3 x*outside x=x:=by
 have h3:(rest 2 x).factorization 3=x.factorization 3:=by
   have he:=congrArg (fun y => Nat.factorization y 3) (part_rest 2 x)
   rw[facMul (part_pos _ _).ne' (rest_pos _ hx).ne',Finsupp.add_apply,
     facZero (show ¬3∣part 2 x from
       fun h => (by decide:¬3∣2) (pr3.dvd_of_dvd_pow h)),zero_add] at he
   exact he
 rw[outside,mul_assoc,show part 3 x=part 3 (rest 2 x) by rw[part,part,h3]]
 exact (congrArg (part 2 x * ·) (part_rest 3 (rest 2 x))).trans (part_rest 2 x)
lemma clean_dvd (hx:0<x) (hd:x∣n*(2^i*3^j)):outside x∣n:=by
 obtain ⟨h2,h3⟩:=clean hx
 have hc:(outside x).Coprime (2^i*3^j):=
   ((pr2.coprime_iff_not_dvd.mpr h2).symm.pow_right i).mul_right
     ((pr3.coprime_iff_not_dvd.mpr h3).symm.pow_right j)
 exact hc.dvd_of_dvd_mul_right (outside_dvd.trans hd)
lemma three_length (hq:1<q) (he:Odd (e+1)∨3∣q-1):
   part 3 (block q e)∣e+1:=by
 by_cases hh:3∣q-1
 · rw[part,block_lte hq pr3 (by decide) hh]
   exact Nat.ordProj_dvd _ _
 have hc:(e+1).Coprime (3-1):=Nat.coprime_two_right.mpr (he.resolve_right hh)
 have hn:=mt (block_order_one hq pr3 hc (e:=e)) hh
 rw[part,facZero hn,pow_zero]
 exact one_dvd _
lemma two_length (hq:3≤q) (ho:Odd q) (he:Odd (e+1)∨4∣q-1):
   part 2 (block q e)∣e+1:=by
 rcases parityN (e+1) with h|h
 · have hv:=he.resolve_left (by rw[evenMod] at h;rw[oddMod];omega)
   have hp:part 2 (q+1)=2:=by
     have h1:=pr2.factorization_pos_of_dvd (by omega:q+1≠0) (by omega)
     have hn:¬2≤(q+1).factorization 2:=fun ht => by
       have:=(pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd (q+1) 2)
       omega
     rw[part,show (q+1).factorization 2=1 by omega,pow_one]
   have hl:=Scale.two_lift hq ho h
   rw[hp] at hl
   rw[cancelL (by decide:0<2) hl]
   exact Nat.ordProj_dvd _ _
 have hn:¬2∣block q e:=fun h' =>
   h.not_two_dvd_nat (modZero.mp
     ((block_at_one (show q ≡ 1 [MOD 2] from oddMod.mp ho) e).symm.trans h'.modEq_zero_nat))
 rw[part,facZero hn,pow_zero]
 exact one_dvd _
lemma away (hq:3≤q) (ho:Odd q) (he:Odd (e+1)∨(4∣q-1∧3∣q-1)):
   block q e≤(e+1)*outside (block q e):=by
 have h₂:=two_length hq ho (he.imp_right And.left)
 have h₃:=three_length (by omega:1<q) (he.imp_right And.right)
 have hc:(part 2 (block q e)).Coprime (part 3 (block q e)):=
   (Nat.Coprime.pow_left _ (show copN 2 3 by decide)).pow_right _
 have hb:=leDvd (by omega:0<e+1) (hc.mul_dvd_of_dvd_of_dvd h₂ h₃)
 exact (unpack (block_pos q e)).symm.le.trans (mulR _ hb)
lemma high (hq:5≤q) (he:3≤e):13*(e+1)≤block q e:=by
 apply le_trans _ (OddPower.block_strict (by omega:0<e)).le
 induction e,he using Nat.le_induction with
 | base => exact (by decide:13*(3+1)≤5^3).trans (powL hq 3)
 | succ e he ih =>
   rw[pow_succ]
   nlinarith only[mulBoth ih hq,he]
lemma repeat_bound (hq:5≤q) (ho:Odd q) (h3:¬3∣q) (he:2≤e):
   13≤outside (block q e):=by
 rcases parityN (e+1) with h|h
 · obtain ⟨u,hu⟩:=h
   have hu':0<u-1:=by omega
   have hq2:=powL hq 2
   have h4:4∣q^2-1:=by
     have h8:=odd_square_mod_eight ho
     unfold modN at h8
     omega
   have hthree:3∣q^2-1:=by
     rw[← modSub (by omega:1≤q^2)]
     unfold modN
     rw[Nat.pow_mod]
     rcases (show q%3=1∨q%3=2 by omega) with h|h <;> rw[h]
   have ha:=away (by omega:3≤q^2) ho.pow
     (Or.inr ⟨h4,hthree⟩:Odd (u-1+1)∨_)
   have hb:13*(u-1+1)≤block (q^2) (u-1):=by
     by_cases h1:u-1=1
     · rw[h1,show block (q^2) 1=q^2+1 by simp[block,sum_range_succ,add_comm]]
       omega
     apply le_trans _ (OddPower.block_strict (q:=q^2) hu').le
     have hr:∀ k≥2,13*(k+1)≤(q^2)^k:=by
       intro k hk
       induction k,hk using Nat.le_induction with
       | base =>
         exact (by decide:13*(2+1)≤25^2).trans (powL hq2 2)
       | succ k hk ih =>
         rw[pow_succ]
         nlinarith only[mulBoth ih hq2,hk]
     exact hr _ (by omega)
   have hh:13≤outside (block (q^2) (u-1)):=Nat.le_of_mul_le_mul_left
     (by rw[mul_comm _ 13];exact hb.trans ha)
     (by omega:0<u-1+1)
   rw[show e=2*(u-1)+1 by omega,block_odd_index,outside_mul]
   exact hh.trans (leMulL _ (outside_pos (by omega)))
 have ha:=away (e:=e) (by omega:3≤q) ho (.inl h)
 have hb:13*(e+1)≤block q e∨13≤outside (block q e):=by
   by_cases h2:e=2
   · subst e
     by_cases h5:q=5
     · subst q;right;decide +kernel
     left
     have h7:=powL (by have:=oddMod.mp ho;omega:7≤q) 2
     have:=OddPower.block_strict (q:=q) (by decide:0<2)
     omega
   exact .inl (high hq (by omega))
 rcases hb with hb|hb
 · exact Nat.le_of_mul_le_mul_left (by rw[mul_comm _ 13];exact hb.trans ha) (by omega:0<e+1)
 exact hb
end NR.Six
namespace NR.Predecessors
open Finset
variable {q e p g h d U:ℕ}
lemma four_pow (ho:Odd q) (hg:2∣g) (hq:3≤q):4∣q^g-1:=by
 obtain ⟨t,ht⟩:=hg
 have h:q^g ≡ 1 [MOD 4]:=by
   rw[ht,pow_mul]
   simpa using ((odd_square_mod_eight ho).of_dvd (by decide:4∣8)).pow t
 exact (modSub (Nat.one_le_pow g q (by omega))).mp h.symm
lemma strict_length (hq:1<q) (he:0<e):e+1<block q e:=by
 have hs:e≤block q (e-1):=by
   have h:∑ _i∈range e,(1:ℕ)≤∑ i∈range e,q^i:=
     sum_le_sum fun i _ => Nat.one_le_pow i q (by omega)
   simpa[block,subAdd he] using h
 rw[block,sum_range_succ]
 have hp:1<q^e:=one_lt_pow₀ hq he.ne'
 unfold block at hs
 rw[subAdd he] at hs
 omega
lemma trivial (hq:3≤q) (ho:Odd q) (h2:Odd (e+1)∨4∣q-1)
   (hp:∀ p:ℕ,p.Prime→ p∣block q e→ p∣q-1):e=0:=by
 have hd:block q e∣e+1:=by
   rw[Nat.dvd_iff_prime_pow_dvd_dvd]
   intro p k hpr hk
   by_cases h:p=2
   · subst p
     have hle:=(pr2.pow_dvd_iff_le_factorization (block_pos q e).ne').mp hk
     exact (pow_dvd_pow 2 hle).trans (Six.two_length hq ho h2)
   by_cases hk0:k=0
   · simp[hk0]
   have hd:=hp p hpr ((dvd_pow_self p hk0).trans hk)
   rw[hpr.pow_dvd_iff_le_factorization (block_pos _ _).ne',
     block_lte (by omega:1<q) hpr (hpr.odd_of_ne_two h) hd] at hk
   exact (hpr.pow_dvd_iff_le_factorization (by omega:e+1≠0)).mpr hk
 by_contra! he
 exact (strict_length (by omega:1<q) (by omega:0<e)).not_ge
   (leDvd (by omega) hd)
lemma order_cover (hq:3≤q) (ho:Odd q) (h2:2∣e+1→2∣U)
   (hu:∀ p:ℕ,p.Prime→ p∣block q e→ orderOf (q:ZMod p)∣U):
   e+1∣U:=by
 let g:=Nat.gcd (e+1) U
 have hg:0<g:=Nat.gcd_pos_of_pos_left U (by omega)
 obtain ⟨h,hh⟩:=Nat.gcd_dvd_left (e+1) U
 change e+1=g*h at hh
 have ht:0<h:=posL (show 0<g*h by omega)
 have hqg:3≤q^g:=hq.trans (Nat.le_self_pow hg.ne' _)
 have hs:=OddPower.split_block (by omega:1<q) hg ht hh
 have hpar:Odd (h-1+1)∨4∣q^g-1:=by
   rw[subAdd ht]
   rcases parityN h with he|he
   · have h2':2∣e+1:=by rw[hh];exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
     exact .inr (four_pow ho (Nat.dvd_gcd h2' (h2 h2')) hq)
   exact .inl he
 have he:h-1=0:=by
   apply trivial hqg ho.pow hpar
   intro p hp hd
   have hd':p∣block q e:=by rw[hs];exact dvd_mul_of_dvd_right hd _
   have hpg:orderOf (q:ZMod p)∣g:=
     Nat.dvd_gcd (block_order (by omega) hp hd').1 (hu p hp hd')
   have hz:=orderOf_dvd_iff_pow_eq_one.mp hpg
   apply (modSub (by omega:1≤q^g)).mp
   exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hz)).symm
 have hh':e+1=g:=by rw[show h=1 by omega,mul_one] at hh;exact hh
 rw[hh']
 exact Nat.gcd_dvd_right _ _
lemma cover (hq:3≤q) (ho:Odd q) (h2:2∣U)
   (hu:∀ p:ℕ,p.Prime→ p∣block q e→ p-1∣U):e+1∣U:=
 order_cover hq ho (fun _ => h2) fun p hp hd =>
   (block_order (by omega) hp hd).2.trans (hu p hp hd)
end NR.Predecessors
namespace NR.Prefix
open Finset
variable {n m p J:ℕ}
def side (m:ℕ):=m^2-1
def support (m:ℕ):=m.primeFactors ∪ (side m).primeFactors
def cost (m p:ℕ):=if p∣m then 1 else (side m).factorization p
lemma side_eq (m:ℕ):side m=(m-1)*(m+1):=by
 simpa[side,mul_comm] using Nat.sq_sub_sq m 1
lemma side_pos (hm:2< m):0< side m:=by
 rw[side_eq]
 exact mul_pos (by omega) (by omega)
lemma below (hm:2< m):m+1< side m:=by
 rw[side_eq]
 exact lt_mul_of_one_lt_left (by omega) (by omega)
lemma exact_side (hm:2< m):side m+1=m^2:=
 subAdd (Nat.one_le_pow _ _ (by omega))
lemma coprime (hm:0< m):m.Coprime (side m):=by
 rw[side_eq]
 have h:(m-1).Coprime m:=by
   conv_rhs => rw[show m=m-1+1 by omega]
   exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)|>.symm
 exact Nat.coprime_mul_iff_right.mpr
   ⟨h.symm,
     Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)⟩
lemma center_test (hp:p∈(side m).primeFactors):¬ p∣m:=by
 intro h
 have hm:0< m:=by
   by_contra! h0
   have:=Nat.pos_of_mem_primeFactors hp
   simp[side,show m=0 by omega] at hp
 exact (pfPrime hp).ne_one
   (Nat.eq_one_of_dvd_coprimes (coprime hm) h (pfDvd hp))
lemma mem (hm:2< m) (hp:p∈support m):
   p.Prime∧p< side m∧0<cost m p:=by
 rcases mem_union.mp hp with h|h
 · have hd:=pfDvd h
   exact ⟨pfPrime h,
     (leDvd (by omega:0< m) hd).trans_lt (by have:=below hm;omega),
     by simp[cost,hd]⟩
 · have hq:=pfPrime h
   have hd:=pfDvd h
   have he:=hq.factorization_pos_of_dvd (side_pos hm).ne' hd
   rw[cost,if_neg (center_test h)]
   refine ⟨hq,?_,he⟩
   rw[side_eq] at hd
   rcases hq.dvd_mul.mp hd with h'|h'
   · exact (leDvd (by omega:0< m-1) h').trans_lt (by have:=below hm;omega)
   · exact (leDvd (by omega:0< m+1) h').trans_lt (below hm)
end NR.Prefix
namespace NR.Joint
open Finset Cut Prefix
variable {n m J q:ℕ} {s t:Finset ℕ}
lemma combine (hn:1<n) (hj:QuotientAt (2*n) J):
   2*R (2*n).primeFactors*sigma (side (2*n))=J*W (2*n).primeFactors*(2*n)^2:=by
 let m:=2*n
 have h₁:2*sigma (side m)=m*m.totient*J:=by
   rw[side_eq,sigma_mul (neighbors_coprime hn)]
   exact hj
 have h₂:m.totient*R m.primeFactors=m*W m.primeFactors:=Nat.totient_mul_prod_primeFactors m
 calc
   _=2*sigma (side m)*R m.primeFactors:=by unfold m;ring
   _=m*J*(m.totient*R m.primeFactors):=by rw[h₁];ring
   _=_:=by rw[h₂];unfold m;ring
end NR.Joint
namespace NR.Predecessors
open Finset
variable {P q r e x L:ℕ}
def Smooth (P x:ℕ):Prop:=∀ p∈x.primeFactors,p≤P
lemma Smooth.of_dvd (h:Smooth P x) (hx:0<x) (hd:q∣x):Smooth P q:=
 fun p hp => h p (pfMono hd hx.ne' hp)
lemma block_mono (he:0<e) (h:q<r):block q e<block r e:=by
 apply sum_lt_sum (fun i _ => powL h.le i)
 exact ⟨1,mem_range.mpr (by omega),by simpa using h⟩
end NR.Predecessors
namespace NR.Joint
open Finset Cut
variable {m J p q:ℕ} {s:Finset ℕ}
lemma odd_cost (hs:∀ r∈s,prN r) (h₂:2∉s):2^s.card∣W s:=by
 rw[←prod_const]
 apply prod_dvd_prod_of_dvd
 intro r hr
 have:=oddMod.mp ((hs _ hr).odd_of_ne_two (fun he => h₂ (he ▸ hr)))
 omega
end NR.Joint
namespace NR.Joint
open Finset Cut Prefix Balance
variable {m n J p q:ℕ} {s t:Finset ℕ}
lemma side_odd (hn:0<n):Odd (side (2*n)):=by
 rw[side_eq]
 exact (oddMod.mpr (by omega:(2*n-1)%2=1)).mul (oddMod.mpr (by omega))
end NR.Joint
namespace NR.Predecessors
open Finset Prefix
variable {P m n J p q e y:ℕ}
lemma off_center (h:Smooth P m) (hm:0< m) (hp:p.Prime) (hgt:P<p):
   p.Coprime (predecessors m*m^2):=by
 apply Nat.Coprime.mul_right
 · apply Nat.Coprime.prod_right
   intro r hr
   have:=h r hr
   have:=(pfPrime hr).one_lt
   exact hp.coprime_iff_not_dvd.mpr (fun hd => by
     have:=leDvd (by omega:0<r-1) hd;omega)
 · apply Nat.Coprime.pow_right
   exact hp.coprime_iff_not_dvd.mpr (fun hd =>
     hgt.not_ge (h p (memPF.mpr ⟨hp,hd,hm.ne'⟩)))
lemma to_quotient (hn:1<n) (hj:QuotientAt (2*n) J)
   (hd:p∣sigma (side (2*n))) (hc:p.Coprime (predecessors (2*n)*(2*n)^2)):
   p∣J:=by
 apply hc.dvd_of_dvd_mul_right
 change p∣J*(Cut.W (2*n).primeFactors*(2*n)^2)
 rw[←mul_assoc,←Joint.combine hn hj]
 exact dvd_mul_of_dvd_right hd _
lemma quotient_pos (hn:1<n) (hj:QuotientAt (2*n) J):0<J:=by
   have heq:=Joint.combine hn hj
   have hpos:0<J*Cut.W (2*n).primeFactors*(2*n)^2:=by
     rw[←heq]
     exact mul_pos (mul_pos (by decide) (radical_pos _)) (sigma_pos (side_pos (by omega)))
   exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)
lemma factor_three (ho:Odd y) (hq:q∈y.primeFactors):3≤q∧Odd q:=by
 have h:=ho.of_dvd_nat (pfDvd hq)
 have:=oddMod.mp h
 have:=(pfPrime hq).one_lt
 exact ⟨by omega,h⟩
lemma bounded_supply (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth P (2*n))
   (hp:p.Prime) (hd:p∣sigma (side (2*n))):p≤P∨p∣J:=by
 by_cases hh:p≤P
 · exact Or.inl hh
 exact Or.inr (to_quotient hn hj hd (off_center hm (by omega) hp (by omega)))
end NR.Predecessors
namespace NR.Size
open Finset Real
variable {p K:ℕ} {s:Finset ℕ}
lemma base_cost (hp:p.Prime) (K:ℕ):K/p≤K.factorial.factorization p:=by
 rw[Nat.factorization_factorial hp (show Nat.log p K<Nat.log p K+2 by omega)]
 simpa only[pow_one] using single_le_sum
   (f:=fun i => K/p^i) (fun _ _ => nonnegN _) (mem_Ico.mpr
     (show 1≤(1:ℕ)∧1<Nat.log p K+2 by omega))
lemma cost_factorial (hs:∀ p∈s,p.Prime∧p≤K):
   (∏ p∈s,p^(K/p))∣K.factorial:=by
 have hsub:s ⊆ K.factorial.primeFactors:=by
   intro p h
   obtain ⟨hp,hle⟩:=hs p h
   exact memPF.mpr ⟨hp,Nat.dvd_factorial hp.pos hle,(Nat.factorial_pos _).ne'⟩
 have h:(∏ p∈K.factorial.primeFactors,p^K.factorial.factorization p)=K.factorial:=
   pfProd (Nat.factorial_pos _).ne'
 refine dvd_trans ?_ ((prod_dvd_prod_of_subset _ _ _ hsub).trans h.dvd)
 apply prod_dvd_prod_of_dvd
 exact fun p hp => pow_dvd_pow _ (base_cost (hs p hp).1 _)
lemma log_budget (hs:∀ p∈s,p.Prime∧p≤K) (hK:0<K):
   (∑ p∈s,log (p:ℝ)/p)≤2*log (K:ℝ):=by
 have hpos:∀ p∈s,0<(p:ℝ):=by
   intro p hp
   exact_mod_cast (hs p hp).1.pos
 have hprod:=(leDvd (Nat.factorial_pos K) (cost_factorial hs)).trans
   (Nat.factorial_le_pow K)
 have hcast:(∏ p∈s,(p:ℝ)^(K/p))≤(K:ℝ)^K:=by exact_mod_cast hprod
 have hlog:=log_le_log (prod_pos fun p hp => pow_pos (hpos _ hp) _) hcast
 rw[log_prod (fun p hp => (pow_pos (hpos _ hp) _).ne'),log_pow] at hlog
 simp_rw [log_pow] at hlog
 apply le_of_mul_le_mul_left _ (show 0<(K:ℝ) by exact_mod_cast hK)
 rw[mul_sum,mul_left_comm]
 apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by norm_num:(0:ℝ)≤2))
 rw[mul_sum]
 apply sum_le_sum
 intro p hp
 obtain ⟨hpr,hple⟩:=hs p hp
 have hle:K≤2*(K/p)*p:=by
   have h1:=Nat.lt_div_mul_add (a:=K) hpr.pos
   have h2:=leMulL p (Nat.div_pos hple hpr.pos)
   nlinarith
 have hh:(K:ℝ)/p≤2*(↑(K/p:ℕ):ℝ):=
   (div_le_iff₀ (hpos p hp)).mpr (by exact_mod_cast hle)
 apply le_trans (le_of_eq (show (K:ℝ)*(log p/p)=K/p*log p by ring))
 exact (mul_le_mul_of_nonneg_right hh (log_natCast_nonneg _)).trans (le_of_eq (by ring))
lemma harmonic (K:ℕ):
   (∑ i∈Icc 1 K,(i:ℝ)⁻¹)≤1+log (K:ℝ):=by
 induction K with
 | zero => simp
 | succ K ih =>
   by_cases h0:K=0
   · subst K;simp
   have hK:0<(K:ℝ):=by positivity
   rw[sum_Icc_succ_top (by omega),Nat.cast_add,castOne]
   have h:=log_le_sub_one_of_pos (show 0<(K:ℝ)/(K+1) by positivity)
   rw[log_div hK.ne' (by positivity)] at h
   have he:(K:ℝ)/(K+1)-1 = -(K+1:ℝ)⁻¹:=by field_simp;ring
   rw[he] at h
   linarith
end NR.Size
namespace NR.Size
open Finset Real
variable {s:Finset ℕ} {K:ℕ}
def base (s:Finset ℕ):=∏ p∈s,p
noncomputable def part (s:Finset ℕ):ℝ:=(base s:ℝ)⁻¹
noncomputable def weight (s:Finset ℕ):ℝ:=∏ p∈s,(1+(p:ℝ)⁻¹)
noncomputable def moment (s:Finset ℕ):ℝ:=
 ∑ t∈s.powerset,log (base t:ℝ)*part t
lemma base_pos (hs:∀ p∈s,p.Prime):0<base s:=
 prod_pos (fun p hp => (hs p hp).pos)
lemma weight_pos (s:Finset ℕ):0<weight s:=
 prod_pos fun p _ => by positivity
lemma expand (s:Finset ℕ):weight s = ∑ t∈s.powerset,part t:=by
 simp only[weight,prod_one_add,part,base,prod_inv_distrib,castProd]
lemma moment_bound (hs:∀ p∈s,p.Prime):
   moment s≤weight s * ∑ p∈s,log (p:ℝ)/p:=by
 induction s using Finset.induction_on with
 | empty => simp[moment,base]
 | @insert p s hp ih =>
   have hs':∀ r∈s,r.Prime:=fun r hr => hs r (mem_insert_of_mem hr)
   have hpr:=hs p (mem_insert_self _ _)
   have hpp:0<(p:ℝ):=by exact_mod_cast hpr.pos
   have hsplit:moment (insert p s) =
       moment s+(p:ℝ)⁻¹*(log p*weight s+moment s):=by
     rw[expand,moment,sum_powerset_insert hp,moment,mul_sum]
     apply congrArg (_ + ·)
     rw[←sum_add_distrib,mul_sum]
     apply sum_congr rfl
     intro t ht
     have hsub:=mem_powerset.mp ht
     have hpt:p∉t:=fun h => hp (hsub h)
     have hpos:=base_pos (s:=t) (fun r hr => hs' r (hsub hr))
     have hbase:base (insert p t)=p*base t:=prod_insert hpt
     rw[hbase,castMul,log_mul hpp.ne' (by positivity),part,hbase,castMul,
       mul_inv_rev,part]
     ring
   rw[hsplit,show weight (insert p s)=(1+(p:ℝ)⁻¹)*weight s from prod_insert hp,
     sum_insert hp,div_eq_mul_inv]
   have hne:0≤(p:ℝ)⁻¹^2*log p*weight s:=
     mul_nonneg (mul_nonneg (sq_nonneg _) (log_natCast_nonneg _)) (weight_pos _).le
   nlinarith only[ih hs',mul_le_mul_of_nonneg_left (ih hs') (inv_nonneg.mpr hpp.le),hne]
lemma head (hs:∀ p∈s,p.Prime) (X:ℕ):
   (∑ t∈s.powerset.filter (fun t => base t≤X),part t)≤1+log (X:ℝ):=by
 let u:=s.powerset.filter (fun t => base t≤X)
 have hsub:∀ t∈u,∀ p∈t,p.Prime:=fun _ ht p hp =>
   hs p (mem_powerset.mp (mem_filter.mp ht).1 hp)
 have hi:Set.InjOn base (u:Set (Finset ℕ)):=by
   intro t ht v hv he
   exact (Nat.primeFactors_prod (hsub _ ht)).symm.trans
     ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hsub _ hv)))
 have hmem:u.image base ⊆ Icc 1 X:=by
   intro i h
   obtain ⟨t,ht,rfl⟩:=mem_image.mp h
   exact mem_Icc.mpr ⟨base_pos (hsub _ ht),(mem_filter.mp ht).2⟩
 apply le_trans _ (harmonic X)
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ => (i:ℝ)⁻¹)
   hmem (fun i _ _ => inv_nonneg.mpr (castPos i)))
 rw[sum_image hi]
 exact le_rfl
lemma bound (hs:∀ p∈s,p.Prime∧p≤K) (hK:1<K):
   weight s≤2*(1+4*log (K:ℝ)):=by
 have hpr:=fun p hp => (hs p hp).1
 have hlog:0<log (K:ℝ):=log_pos (by exact_mod_cast hK)
 let t:=s.powerset.filter (fun t => base t≤K^4)
 let u:=s.powerset.filter (fun t => ¬base t≤K^4)
 have hm:4*log K*(∑ a∈u,part a)≤ moment s:=by
   rw[mul_sum]
   apply le_trans _ (sum_le_sum_of_subset_of_nonneg
     (f:=fun t => log (base t:ℝ)*part t)
     (show u ⊆ s.powerset from filter_subset _ _) (fun a _ _ =>
       mul_nonneg (log_natCast_nonneg _) (by unfold part;positivity)))
   apply sum_le_sum
   intro a ha
   apply mul_le_mul_of_nonneg_right _ (by unfold part;positivity)
   have hh:(K:ℝ)^4≤base a:=by
     exact_mod_cast (lt_of_not_ge (mem_filter.mp ha).2).le
   have h:=log_le_log (by positivity) hh
   rw[log_pow] at h
   norm_num at h
   exact h
 have hl:=hm.trans ((moment_bound hpr).trans (mul_le_mul_of_nonneg_left
   (log_budget hs (by omega)) (weight_pos s).le))
 have htail:2*(∑ a∈u,part a)≤weight s:=by
   apply le_of_mul_le_mul_left _ hlog
   linarith only[hl]
 have he:(∑ a∈t,part a)+(∑ a∈u,part a)=weight s:=
   (sum_filter_add_sum_filter_not _ _ _).trans (expand s).symm
 have hh:=head hpr (K^4)
 rw[castPow,log_pow] at hh
 norm_num at hh
 change (∑ a∈t,part a)≤_ at hh
 linarith
end NR.Size
namespace NR.Size
open Finset Real
variable {s t:Finset ℕ} {K p b:ℕ}
noncomputable def ratio (s:Finset ℕ):ℝ:=∏ p∈s,((p:ℝ)/(p-1))
lemma ratio_pos (hs:∀ p∈s,1<p):0<ratio s:=by
 apply prod_pos
 intro p hp
 have h:(1:ℝ)<p:=by exact_mod_cast hs p hp
 exact div_pos (by linarith) (by linarith)
lemma ratio_union (h:Disjoint s t):ratio (s ∪ t)=ratio s*ratio t:=prod_union h
lemma telescope (s:Finset ℕ) (hl:∀ p∈s,b≤p) (hb:1<b):
   ratio s≤(b:ℝ)/(b-1)*weight s:=by
 induction s using Finset.strongInductionOn generalizing b with
 | _ s ih =>
   have hb':(1:ℝ)<b:=by exact_mod_cast hb
   rcases s.eq_empty_or_nonempty with he|hne
   · rw[he,ratio,weight,prod_empty,prod_empty,mul_one]
     exact (one_le_div (by linarith)).mpr (by linarith)
   obtain ⟨p,hp,hm⟩:=exists_min_image s (fun i => i) hne
   have hp':=hl p hp
   have hp1:(1:ℝ)<p:=by exact_mod_cast (lt_of_lt_of_le hb hp')
   have hp0:0<(p:ℝ):=by linarith
   have hi:=ih (s.erase p) (erase_ssubset hp) (b:=p+1) (by
     intro r hr
     have hh:=hm r (mem_erase.mp hr).2
     have hne:=(mem_erase.mp hr).1
     omega) (by omega)
   have hle:(p:ℝ)/(p-1)≤(b:ℝ)/(b-1):=by
     rw[div_le_div_iff₀ (by linarith) (by linarith)]
     nlinarith only[show (b:ℝ)≤p by exact_mod_cast hp']
   have hE:ratio s=(p:ℝ)/(p-1)*ratio (s.erase p):=
     (mul_prod_erase _ (fun p:ℕ => (p:ℝ)/(p-1)) hp).symm
   have hW:weight s=(1+(p:ℝ)⁻¹)*weight (s.erase p):=
     (mul_prod_erase _ (fun p:ℕ => 1+(p:ℝ)⁻¹) hp).symm
   rw[hE,hW]
   apply le_trans (mul_le_mul_of_nonneg_left hi (div_nonneg hp0.le (by linarith)))
   apply le_trans _ (mul_le_mul_of_nonneg_right hle (by have:=weight_pos (s.erase p);positivity))
   rw[Nat.cast_add,castOne,add_sub_cancel_right]
   exact le_of_eq (by field_simp)
lemma euler (hs:∀ p∈s,p.Prime∧p≤K) (hK:1<K):
   ratio s≤4+16*log (K:ℝ):=by
 have ht:=telescope s (fun p hp => (hs p hp).1.two_le) (by decide)
 norm_num at ht
 linarith only[ht,bound hs hK]
end NR.Size
namespace NR.Size
open Finset Predecessors
variable {D P ℓ p:ℕ} {s t:Finset ℕ}
def depth (D:ℕ):=∑ p∈D.primeFactors,D.factorization p
noncomputable def mass (ℓ D:ℕ):=
 (ℓ:ℝ)^D.primeFactors.card*((3/2:ℝ)^depth D/D)
noncomputable def localMass (ℓ p a:ℕ):ℝ:=
 if a=0 then 1 else (ℓ:ℝ)*(3/(2*p))^a
noncomputable def ceiling (ℓ p:ℕ):ℝ:=1+3*(ℓ:ℝ)/(2*p-3)
lemma cost_pos (ℓ p a:ℕ):0≤localMass ℓ p a:=by
 unfold localMass
 split <;> positivity
lemma mass_product (hD:0<D) (hs:D.primeFactors ⊆ s):
   mass ℓ D = ∏ p∈s,localMass ℓ p (D.factorization p):=by
 have he:(∏ p∈D.primeFactors,p^D.factorization p)=D:=
   pfProd hD.ne'
 have hp:∀ p∈D.primeFactors,D.factorization p≠0:=fun p h =>
   ((pfPrime h).factorization_pos_of_dvd hD.ne'
     (pfDvd h)).ne'
 have hcast:(∏ p∈D.primeFactors,(p:ℝ)^D.factorization p)=(D:ℝ):=by exact_mod_cast he
 rw[← prod_subset (f:=fun p => localMass ℓ p (D.factorization p)) hs (by
   intro p _ hh
   have h:D.factorization p=0:=by
     by_contra hn
     have ht:p∈D.factorization.support:=Finsupp.mem_support_iff.mpr hn
     exact hh (by rwa[Nat.support_factorization] at ht)
   simp[localMass,h])]
 have h:∀ p∈D.primeFactors,localMass ℓ p (D.factorization p) =
     (ℓ:ℝ)*((3/2:ℝ)^D.factorization p/(p:ℝ)^D.factorization p):=by
   intro p h
   rw[localMass,if_neg (hp p h),div_mul_eq_div_div,div_pow]
 rw[prod_congr rfl h,prod_mul_distrib,prod_const,prod_div_distrib,hcast,prod_pow_eq_pow_sum]
 rfl
lemma recover (hD:0<D) (hs:D.primeFactors ⊆ s):
   (∏ p∈s,p^D.factorization p)=D:=by
 refine Eq.trans ?_ (pfProd hD.ne')
 exact (Finsupp.prod_of_support_subset _ (by rwa[Nat.support_factorization])
   (fun p a => p^a) (fun _ _ => pow_zero _)).symm
lemma mass_sum (ℓ:ℕ) (ht:∀ D∈t,0<D∧D.primeFactors ⊆ s):
   ∃ M:ℕ,(∑ D∈t,mass ℓ D)≤∏ p∈s,∑ a∈range (M+1),localMass ℓ p a:=by
 classical
 let M:=(t ×ˢ s).sup (fun x => x.1.factorization x.2)
 let f:=fun (D:ℕ) (p:ℕ) (_:p∈s) => D.factorization p
 let c:=fun (g:(p:ℕ)→ p∈s→ℕ) => ∏ x∈s.attach,localMass ℓ x.val (g x.val x.property)
 have hm:t.image f ⊆ s.pi (fun _ => range (M+1)):=by
   intro g h
   obtain ⟨D,hD,rfl⟩:=mem_image.mp h
   apply mem_pi.mpr
   intro p hp
   exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun x:ℕ × ℕ => x.1.factorization x.2)
     (show (D,p)∈t ×ˢ s from mem_product.mpr ⟨hD,hp⟩)))
 have hi:Set.InjOn f (t:Set ℕ):=by
   intro D hD E hE he
   rw[←recover (ht D hD).1 (ht D hD).2,←recover (ht E hE).1 (ht E hE).2]
   exact prod_congr rfl (fun p hp => congrArg (p ^ ·) (congrFun (congrFun he p) hp))
 refine ⟨M,?_⟩
 rw[prod_sum]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=c) hm
   (fun g _ _ => prod_nonneg (fun _ _ => cost_pos _ _ _)))
 rw[sum_image hi]
 exact le_of_eq (sum_congr rfl fun D hD =>
   (mass_product (ht D hD).1 (ht D hD).2).trans
     (prod_attach s (fun p => localMass ℓ p (D.factorization p))).symm)
lemma geometric (a:ℝ) (ha:0≤a) (hlt:a<1) (m:ℕ):
   (∑ i∈range m,a^(i+1))≤a/(1-a):=by
 rw[le_div_iff₀ (by linarith:0<1-a)]
 simp_rw [pow_succ']
 rw[←mul_sum,mul_assoc]
 have h:=geom_sum_mul a m
 have h1:(∑ i∈range m,a^i)*(1-a)≤1:=by
   nlinarith only[h,pow_nonneg ha m]
 exact (mul_le_mul_of_nonneg_left h1 ha).trans (mul_one _).le
lemma geometric_cost (hp:2≤p) (M ℓ:ℕ):
   (∑ a∈range (M+1),localMass ℓ p a)≤ceiling ℓ p:=by
 have hp':(2:ℝ)≤p:=by exact_mod_cast hp
 have h3:0<2*(p:ℝ)-3:=by linarith
 have h2:0<2*(p:ℝ):=by linarith
 have hh:(3:ℝ)/(2*p)<1:=(div_lt_one h2).mpr (by linarith)
 rw[sum_range_succ',add_comm,ceiling]
 simp only[localMass,Nat.succ_ne_zero,if_false,if_true,←mul_sum]
 apply add_le_add_right
 apply le_trans (mul_le_mul_of_nonneg_left (geometric _ (by positivity) hh M) (castPos ℓ))
 have:=sub_pos.mpr hh
 exact le_of_eq (by field_simp)
lemma sum_bound (ℓ:ℕ) (hs:∀ p∈s,2≤p)
   (ht:∀ D∈t,0<D∧D.primeFactors ⊆ s):
   (∑ D∈t,mass ℓ D)≤∏ p∈s,ceiling ℓ p:=by
 obtain ⟨M,hM⟩:=mass_sum ℓ ht
 exact hM.trans (prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => cost_pos _ _ _))
   (fun p hp => geometric_cost (hs p hp) M ℓ))
end NR.Size
namespace NR.Cyclotomic
open Finset Polynomial
variable {q d p r g h:ℕ}
noncomputable def value (q d:ℕ):=((cyclotomic d ℤ).eval ↑q).natAbs
lemma lower (hq:3≤q) (hd:1<d):(q-1)^d.totient<value q d:=
 sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd (by omega)
lemma large (hq:3≤q) (hd:1<d):1<value q d:=
 lt_trans (by omega:1<q-1) (sub_one_lt_natAbs_cyclotomic_eval hd (by omega))
lemma nat_abs_prod (s:Finset ℕ) (f:ℕ→ℤ):
   (∏ i∈s,f i).natAbs = ∏ i∈s,(f i).natAbs:=by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw[prod_insert ha,prod_insert ha,Int.natAbs_mul,ih]
lemma decomposition (q e:ℕ):
   (∏ d∈(e+1).divisors.erase 1,value q d)=block q e:=by
 have he:=congrArg (eval (q:ℤ)) (prod_cyclotomic_eq_geom_sum (Nat.succ_pos e) ℤ)
 rw[eval_prod,eval_finsetSum] at he
 simp only[eval_pow,eval_X] at he
 have h:(∑ i∈range (e+1),(q:ℤ)^i)=↑(block q e):=by simp[block]
 rw[h] at he
 unfold value
 rw[←nat_abs_prod,he,Int.natAbs_natCast]
lemma value_dvd (q:ℕ) (hd:1<d) (h:d∣g+1):value q d∣block q g:=by
 rw[←decomposition]
 exact dvd_prod_of_mem _ (mem_erase.mpr ⟨ne_of_gt hd,Nat.mem_divisors.mpr ⟨h,by omega⟩⟩)
lemma root (hp:p.Prime) (h:p∣value q d):
   (cyclotomic d (ZMod p)).IsRoot (q:ZMod p):=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hcast:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr h)
 have he:=eval₂_at_apply (p:=cyclotomic d ℤ) (Int.castRingHom (ZMod p)) (q:ℤ)
 rw[eval₂_eq_eval_map,map_cyclotomic_int] at he
 rw[IsRoot.def]
 simpa using he.trans hcast
lemma order (hd:0<d) (hp:p.Prime) (h:p∣value q d):
   orderOf (q:ZMod p)=d/p^d.factorization p:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have h0:=ordND hp hd.ne'
 letI:NeZero ((d/p^d.factorization p:ℕ):ZMod p):=NeZero.of_not_dvd _ h0
 have hr:=root hp h
 have hr':(cyclotomic (p^d.factorization p*(d/p^d.factorization p)) (ZMod p)).IsRoot
     (q:ZMod p):=by rw[Nat.ordProj_mul_ordCompl_eq_self];exact hr
 exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p)).mp hr').eq_orderOf.symm
lemma proper (hq:3≤q) (hg:0<g) (hh:1<h):
   value q (g*h)∣block (q^g) (h-1):=by
 have hmem:g∈(g*h).properDivisors:=
   Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by nlinarith⟩
 have he:=eval_dvd (x:=(q:ℤ))
   (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
 rw[eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_sub,eval_pow,eval_X,eval_one] at he
 have hqg:1<q^g:=one_lt_pow₀ (by omega:1<q) hg.ne'
 have h1:1≤q^(g*h):=Nat.one_le_pow _ _ (by omega)
 rw[←castPow,←castOne (R:=ℤ),←castSub hqg.le,←castPow,
   ←castSub h1,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,
   Int.natAbs_natCast] at he
 have hb:=block_identity hqg.le (h-1)
 rw[subAdd (by omega:1≤h),←pow_mul] at hb
 rw[←hb,addSub] at he
 exact (Nat.mul_dvd_mul_iff_left (Nat.sub_pos_of_lt hqg)).mp he
end NR.Cyclotomic
namespace NR.Cyclotomic
variable {q d p r:ℕ}
lemma order_pred (hq:3≤q) (hd:1<d) (hp:p.Prime)
   (h:p∣value q d):orderOf (q:ZMod p)∣p-1:=by
 have hb:=value_dvd q hd (show d∣d-1+1 by rw[subAdd (by omega:1≤d)])
 exact (block_order (by omega:1<q) hp (h.trans hb)).2
lemma old_largest (hq:3≤q) (hd:1<d) (hp:p.Prime)
   (h:p∣value q d) (hr:r.Prime) (hrd:r∣d):r≤p:=by
 have hdiv:=order_pred hq hd hp h
 rw[order (by omega) hp h] at hdiv
 rw[← Nat.ordProj_mul_ordCompl_eq_self d p] at hrd
 rcases hr.dvd_mul.mp hrd with hrp|hrc
 · exact leDvd hp.pos (hr.dvd_of_dvd_pow hrp)
 have:=hp.one_lt
 exact (leDvd (by omega) (hrc.trans hdiv)).trans (Nat.sub_le _ _)
lemma old_lift (hq:3≤q) (ho:Odd q) (hd:2<d) (hp:p.Prime)
   (h:p∣value q d) (hold:p∣d) {a:ℕ} (ha:p^a∣value q d):
   p^a∣p:=by
 have hd':1<d:=by omega
 have hl:∀ {r:ℕ},r.Prime→ r∣d→ r≤p:=fun hr => old_largest hq hd' hp h hr
 have hor:=order_pred hq hd' hp h
 have ho':=order (by omega) hp h
 obtain ⟨g,he⟩:=hold
 have hg:0<g:=by
   by_contra! h0
   rw[show g=0 by omega,mul_zero] at he
   omega
 have hgq:3≤q^g:=hq.trans (Nat.le_self_pow hg.ne' _)
 have hval:value q d∣block (q^g) (p-1):=by
   rw[he,mul_comm];exact proper hq hg hp.one_lt
 have ha':=ha.trans hval
 by_cases h2:p=2
 · subst p
   have hg2:2∣g:=by
     obtain ⟨r,hr,hrg⟩:=Nat.exists_prime_and_dvd (show g≠1 by omega)
     have hdg:g∣d:=he ▸ dvd_mul_left _ _
     have:=hl hr (hrg.trans hdg)
     have:=hr.two_le
     rwa[show 2=r by omega]
   have htt:=Six.two_length (e:=2-1) hgq ho.pow
     (Or.inr (Predecessors.four_pow ho hg2 hq))
   exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization
     (block_pos (q^g) (2-1)).ne').mp ha')).trans htt
 have hdiv:orderOf (q:ZMod p)∣g:=by
   have hc:=((hp.coprime_iff_not_dvd.mpr
     (show ¬p∣p-1 from fun h' => by
       have:=hp.one_lt
       have:=leDvd (by omega) h'
       omega)).of_dvd_right hor).symm
   apply hc.dvd_of_dvd_mul_left
   rw[←he,ho']
   exact Nat.ordCompl_dvd _ _
 have hpow:=orderOf_dvd_iff_pow_eq_one.mp hdiv
 have h1:p∣q^g-1:=by
   rw[←modSub (by omega:1≤q^g)]
   exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hpow.symm)
 rw[hp.pow_dvd_iff_le_factorization (block_pos _ _).ne',
   block_lte (by omega) hp (hp.odd_of_ne_two h2) h1,
   subAdd hp.pos] at ha'
 exact (hp.pow_dvd_iff_le_factorization hp.ne_zero).mpr ha'
lemma larger_than_old (hq:3≤q) (hd:1<d) (hp:p.Prime)
   (hold:p∣d):p<value q d:=by
 have hφ:p-1≤d.totient:=by
   rw[← Nat.totient_prime hp]
   exact leDvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hold)
 have:=hp.one_lt
 have h2:p≤2^(p-1):=by have h:=Nat.lt_two_pow_self (n:=p-1);omega
 exact lt_of_le_of_lt (h2.trans ((powR (by decide:0<2) hφ).trans
   (powL (by omega:2≤q-1) _))) (lower hq hd)
lemma primitive (hq:3≤q) (ho:Odd q) (hd:2<d):
   ∃ p:ℕ,p.Prime∧p∣value q d∧orderOf (q:ZMod p)=d:=by
 have hd':1<d:=by omega
 have hall:∃ p:ℕ,p.Prime∧p∣value q d∧¬p∣d:=by
   by_contra! hn
   obtain ⟨p,hp,hpv⟩:=Nat.exists_prime_and_dvd (large hq hd').ne'
   have hpd:=hn p hp hpv
   have hle:=larger_than_old hq hd' hp hpd
   have hdv:value q d∣p:=by
     rw[Nat.dvd_iff_prime_pow_dvd_dvd]
     intro r k hr hk
     by_cases hk0:k=0
     · simp[hk0]
     have hrv:=(dvd_pow_self r hk0).trans hk
     have hrp:=old_largest hq hd' hp hpv hr (hn r hr hrv)
     have hpr:=old_largest hq hd' hr hrv hp hpd
     rw[show r=p by omega] at hk ⊢
     exact old_lift hq ho hd hp hpv hpd hk
   exact hle.not_ge (leDvd hp.pos hdv)
 obtain ⟨p,hp,hpv,hpd⟩:=hall
 refine ⟨p,hp,hpv,?_⟩
 rw[order (by omega) hp hpv,facZero hpd,pow_zero,Nat.div_one]
end NR.Cyclotomic
namespace NR.Cyclotomic
open Finset Prefix Predecessors
variable {q e d m n J x P:ℕ}
lemma value_two (q:ℕ):value q 2=q+1:=by
 rw[value,Polynomial.cyclotomic_two,Polynomial.eval_add,Polynomial.eval_X,
   Polynomial.eval_one,←Nat.cast_add_one,Int.natAbs_natCast]
lemma length_prime (hq:3≤q) (ho:Odd q) (he:2<e+1):
   ∃ p:ℕ,p.Prime∧p∣block q e∧e+1∣p-1∧e+1<p:=by
 obtain ⟨p,hp,hv,heq⟩:=primitive hq ho he
 have h:=order_pred hq (by omega) hp hv
 rw[heq] at h
 have:=hp.one_lt
 have:=leDvd (by omega) h
 exact ⟨p,hp,hv.trans (value_dvd q (by omega) dvd_rfl),h,by omega⟩
end NR.Cyclotomic
namespace NR.Size
open Finset Predecessors
variable {q r p ℓ D a:ℕ}
lemma block_pow (hq:1<q) (hl:0<ℓ) (hd:D∣block q (ℓ-1)):
   q^ℓ ≡ 1 [MOD D]:=by
 have h:=((block_dvd_iff hq _ _).mp hd).of_dvd (dvd_mul_left _ _)
 rwa[subAdd hl] at h
lemma exceptional (hq:1<q) (hl:ℓ.Prime) (ho:Odd ℓ) (ha:0<a)
   (hd:ℓ^a∣block q (ℓ-1)):q ≡ 1 [MOD ℓ^a]:=by
 have hc:(ℓ-1+1).Coprime (ℓ-1):=by
   rw[subAdd hl.pos]
   apply hl.coprime_iff_not_dvd.mpr
   intro h
   have:=hl.one_lt
   have:=leDvd (by omega) h
   omega
 have h1:=block_order_one hq hl hc ((dvd_pow_self ℓ ha.ne').trans hd)
 rw[hl.pow_dvd_iff_le_factorization (block_pos _ _).ne',
   block_lte hq hl ho h1,subAdd hl.pos,hl.factorization_self] at hd
 rw[show a=1 by omega,pow_one]
 exact ((modSub hq.le).mpr h1).symm
lemma residue (hq:1<q) (hr:1<r) (hl:ℓ.Prime) (hp:p.Prime)
   (ha:0<a) (hd:p^a∣block q (ℓ-1)) (hf:p^a∣block r (ℓ-1)):
   ∃ i<ℓ,q^i ≡ r [MOD p^a]:=by
 by_cases h2:ℓ=2
 · subst ℓ
   have he (x:ℕ):block x (2-1)=x+1:=by norm_num[block,sum_range_succ,add_comm]
   rw[he] at hd hf
   refine ⟨1,by decide,?_⟩
   rw[pow_one]
   exact Nat.ModEq.add_right_cancel' 1 (hd.modEq_zero_nat.trans hf.modEq_zero_nat.symm)
 have hprime:(ℓ-1+1).Prime:=by rwa[subAdd hl.pos]
 have hdiv:=(dvd_pow_self p ha.ne').trans hd
 by_cases he:p=ℓ
 · subst p
   exact ⟨0,hl.pos,by rw[pow_zero];exact (exceptional hr hl (hl.odd_of_ne_two h2) ha hf).symm⟩
 have hpl:=mt (Nat.prime_dvd_prime_iff_eq hp hl).mp he
 have hpred:=OddPower.prime_length_divisor hq hprime hp hdiv
 rw[subAdd hl.pos] at hpred
 have hlt:=leDvd (Nat.sub_pos_of_lt hp.one_lt) (hpred.resolve_left he)
 have hne:¬q ≡ 1 [MOD p]:=by
   intro hh
   have h:=(block_at_one hh (ℓ-1)).symm.trans hdiv.modEq_zero_nat
   rw[subAdd hl.pos] at h
   exact hpl (modZero.mp h)
 have:=hl.one_lt
 exact OddPower.power_residue hp (hp.odd_of_ne_two (by omega)) hl hpl ha hne
   (block_pow hq hl.pos hd) (block_pow hr hl.pos hf)
lemma all_powers (hD:0<D) (h:∀ p∈D.primeFactors,q ≡ r [MOD p^D.factorization p]):
   q ≡ r [MOD D]:=by
 rw[Nat.modEq_iff_dvd]
 have h':D∣(↑r-(q:ℤ)).natAbs:=by
   rw[Nat.dvd_iff_prime_pow_dvd_dvd]
   intro p a hp ha
   by_cases h0:a=0
   · simp[h0]
   have hmem:=memPF.mpr ⟨hp,(dvd_pow_self p h0).trans ha,hD.ne'⟩
   have hph:=h p hmem
   rw[←Int.natCast_dvd,←Nat.modEq_iff_dvd]
   exact hph.of_dvd (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hD.ne').mp ha))
 exact Int.natCast_dvd.mpr h'
lemma fiber (hl:ℓ.Prime) (s:Finset ℕ)
   (hs:∀ q∈s,1<q∧q<D∧D∣block q (ℓ-1)):
   s.card≤ℓ^D.primeFactors.card:=by
 rcases s.eq_empty_or_nonempty with he | hne
 · simp[he]
 obtain ⟨q,hq⟩:=hne
 obtain ⟨hq1,hqD,hqv⟩:=hs q hq
 have hD:0<D:=by omega
 have hex (r:s) (p:D.primeFactors):
     ∃ i:Fin ℓ,q^i.val ≡ r.val [MOD p.val^D.factorization p.val]:=by
   obtain ⟨hr1,_,hrv⟩:=hs r.val r.property
   have hp:=pfPrime p.property
   have ha:=hp.factorization_pos_of_dvd hD.ne' (pfDvd p.property)
   have ht:=Nat.ordProj_dvd D p.val
   obtain ⟨i,hi,h⟩:=residue hq1 hr1 hl hp ha (ht.trans hqv) (ht.trans hrv)
   exact ⟨⟨i,hi⟩,h⟩
 choose f hf using hex
 have hinj:Function.Injective f:=by
   intro r t he
   have hmod:r.val ≡ t.val [MOD D]:=by
     apply all_powers hD
     intro p hp
     have h:=hf r ⟨p,hp⟩
     rw[he] at h
     exact h.symm.trans (hf t ⟨p,hp⟩)
   exact Subtype.ext (hmod.eq_of_lt_of_lt (hs r.val r.property).2.1 (hs t.val t.property).2.1)
 simpa using Fintype.card_le_of_injective f hinj
end NR.Size
namespace NR.Size
open Finset Predecessors
variable {ℓ P p i q e:ℕ} {t:Finset ℕ}
def allowed (ℓ P:ℕ):=insert ℓ ((Icc 1 P).image (fun i => ℓ*i+1))
lemma allowed_ge (hl:ℓ.Prime) (hp:p∈allowed ℓ P):2≤p:=by
 rcases mem_insert.mp hp with h|h
 · exact h ▸ hl.two_le
 obtain ⟨i,hi,rfl⟩:=mem_image.mp h
 have:=Nat.mul_pos hl.pos (mem_Icc.mp hi).1
 omega
lemma permitted (hl:ℓ.Prime) (hq:1<q) (hp:p.Prime)
   (hd:p∣block q (ℓ-1)):p=ℓ∨ℓ∣p-1:=by
 have hprime:(ℓ-1+1).Prime:=by rwa[subAdd hl.pos]
 have hh:=OddPower.prime_length_divisor hq hprime hp hd
 rwa[subAdd hl.pos] at hh
lemma in_allowed (hl:ℓ.Prime) (hq:1<q) (hp:p.Prime)
   (hd:p∣block q (ℓ-1)) (hle:p≤P):p∈allowed ℓ P:=by
 apply mem_insert.mpr
 rcases permitted hl hq hp hd with h|h
 · exact Or.inl h
 obtain ⟨i,hi⟩:=h
 have:=hp.one_lt
 have hi':0< i:=posL (show 0<ℓ*i by omega)
 have:=leMulL i hl.pos
 exact Or.inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi',by omega⟩,by omega⟩)
lemma single_ceiling (hl:ℓ.Prime):ceiling ℓ ℓ≤7:=by
 have hh:(2:ℝ)≤ℓ:=by exact_mod_cast hl.two_le
 rw[ceiling,← le_sub_iff_add_le']
 exact (div_le_iff₀ (by linarith:0<2*(ℓ:ℝ)-3)).mpr (by linarith)
lemma progress_ceiling (hl:ℓ.Prime) (hi:1≤ i):
   ceiling ℓ (ℓ*i+1)≤(1+(i:ℝ)⁻¹)^3:=by
 have hl':(2:ℝ)≤ℓ:=by exact_mod_cast hl.two_le
 have hi':(1:ℝ)≤ i:=by exact_mod_cast hi
 have hpos:0<(i:ℝ):=by linarith
 have hm:(2:ℝ)≤ℓ*(i:ℝ):=by nlinarith
 unfold ceiling
 push_cast
 have hle:3*(ℓ:ℝ)/(2*(ℓ*i+1)-3)≤3/(i:ℝ):=by
   rw[div_le_div_iff₀ (by nlinarith) hpos]
   nlinarith
 rw[div_eq_mul_inv (3:ℝ)] at hle
 have h0:=inv_pos.mpr hpos
 nlinarith only[hle,sq_nonneg ((i:ℝ)⁻¹),pow_nonneg h0.le 3]
lemma progression (P:ℕ):(∏ i∈Icc 1 P,(1+(i:ℝ)⁻¹))=P+1:=by
 induction P with
 | zero => simp
 | succ P ih =>
   rw[prod_Icc_succ_top (by omega),ih,Nat.cast_add,castOne]
   have h:(P:ℝ)+1≠0:=by positivity
   field_simp
lemma total_ceiling (hl:ℓ.Prime) (P:ℕ):
   (∏ p∈allowed ℓ P,ceiling ℓ p)≤7*((P:ℝ)+1)^3:=by
 have he:ℓ∉(Icc 1 P).image (fun i => ℓ*i+1):=by
   intro h
   obtain ⟨i,hi,he⟩:=mem_image.mp h
   have:=leMulR ℓ (mem_Icc.mp hi).1
   omega
 have hinj:Set.InjOn (fun i:ℕ => ℓ*i+1) (↑(Icc 1 P)):=
   fun _ _ _ _ h => cancelL hl.pos (cancelAdd h)
 rw[allowed,prod_insert he,prod_image hinj,←progression,←prod_pow]
 have hp (i:ℕ) (hi:i∈Icc 1 P):0≤ceiling ℓ (ℓ*i+1):=by
   have hle:=allowed_ge hl (show ℓ*i+1∈allowed ℓ P from
     mem_insert_of_mem (mem_image_of_mem (fun i => ℓ*i+1) hi))
   have h2:(2:ℝ)≤↑(ℓ*i+1:ℕ):=by exact_mod_cast hle
   have hpos:0<2*(↑(ℓ*i+1:ℕ):ℝ)-3:=by linarith
   unfold ceiling
   positivity
 exact mul_le_mul (single_ceiling hl)
   (prod_le_prod hp (fun i hi => progress_ceiling hl (mem_Icc.mp hi).1))
   (prod_nonneg hp) (by norm_num)
lemma mass_progression (hl:ℓ.Prime) (ht:∀ D∈t,0<D∧D.primeFactors ⊆ allowed ℓ P):
   (∑ D∈t,mass ℓ D)≤7*((P:ℝ)+1)^3:=
 (sum_bound ℓ (fun _ h => allowed_ge hl h) ht).trans (total_ceiling hl _)
end NR.Size
namespace NR.Size
open Finset Predecessors
variable {D ℓ P k q e:ℕ}
def threshold (P k:ℕ):=P^(24*k)
lemma threshold_le (P:ℕ) (hk:1≤k):P≤threshold P k:=
 Nat.le_self_pow (by omega) _
lemma depth_bound (hD:0<D) (hs:Smooth P D):D≤P^depth D:=by
 unfold depth
 rw[←prod_pow_eq_pow_sum]
 have he:(∏ p∈D.primeFactors,p^D.factorization p)=D:=
   pfProd hD.ne'
 exact he.symm.le.trans (prod_le_prod' fun p hp => powL (hs p hp) _)
lemma large_depth (hP:2≤P) (hk:P≤2^k) (hs:Smooth P D)
   (hl:threshold P k<D):(P:ℝ)^12≤(3/2:ℝ)^depth D:=by
 have hD:0<D:=by omega
 have he:24*k<depth D:=by
   by_contra! hn
   exact hl.not_ge ((depth_bound hD hs).trans (powR (by omega) hn))
 have hk':(P:ℝ)≤(2:ℝ)^k:=by exact_mod_cast hk
 calc
   _≤((2:ℝ)^k)^12:=pow_le_pow_left₀ (by positivity) hk' 12
   _=(2:ℝ)^(12*k):=by rw[←pow_mul,mul_comm k]
   _≤((3/2:ℝ)^2)^(12*k):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
   _=(3/2:ℝ)^(24*k):=by rw[←pow_mul,←mul_assoc];norm_num
   _≤_:=pow_le_pow_right₀ (by norm_num) he.le
lemma prime_block (hq:1<q) (hl:ℓ.Prime) (hd:ℓ∣e+1):
   block q (ℓ-1)∣block q e:=by
 obtain ⟨r,hr⟩:=hd
 have h:0<r:=posL (show 0<ℓ*r by omega)
 rw[OddPower.split_block hq hl.pos h hr]
 exact dvd_mul_right _ _
lemma prime_limit (hq:1<q) (hl:ℓ.Prime) (hs:Smooth P (block q (ℓ-1))):
   ℓ≤P:=by
 have:=hl.one_lt
 obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd (block_gt_one (by omega:0<q)
   (by omega:0<ℓ-1)).ne'
 have hle:=hs p (memPF.mpr ⟨hp,hd,(block_pos _ _).ne'⟩)
 rcases permitted hl hq hp hd with hh|hh
 · omega
 have:=hp.one_lt
 have:=leDvd (by omega) hh
 omega
structure Witness (P ℓ q D:ℕ):Prop where
 one:1<q
 above:q<D
 below:D≤P*q
 divides:D∣block q (ℓ-1)
 smooth:Smooth P D
lemma witness (hq:1<q) (hl:ℓ.Prime) (hs:Smooth P (block q (ℓ-1))):
   ∃ D,Witness P ℓ q D:=by
 let b:=block q (ℓ-1)
 have h0:=hl.one_lt
 have hbig:q<b:=(Nat.le_self_pow (by omega:ℓ-1≠0) q).trans_lt
   (OddPower.block_strict (by omega:0<ℓ-1))
 have h:∃ D,q<D∧D∣b:=⟨b,hbig,dvd_rfl⟩
 let D:=Nat.find h
 have hD:q<D∧D∣b:=Nat.find_spec h
 have hd0:0<D:=by omega
 have hsd:=hs.of_dvd (block_pos _ _) hD.2
 obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd (show D≠1 by omega)
 have hpP:=hsd p (memPF.mpr ⟨hp,hd,hd0.ne'⟩)
 obtain ⟨r,hr⟩:=hd
 have hr0:0<r:=posL (show 0<p*r by omega)
 have hrd:r<D:=by rw[hr];exact lt_mul_of_one_lt_left hr0 hp.one_lt
 have hrq:r≤q:=by
   by_contra! ht
   exact (Nat.find_min h hrd) ⟨ht,(show r∣D by rw[hr];exact dvd_mul_left _ _).trans hD.2⟩
 exact ⟨D,hq,hD.1,by rw[hr];exact mulBoth hpP hrq,hD.2,hsd⟩
lemma Witness.allowed_support (h:Witness P ℓ q D) (hl:ℓ.Prime):
   D.primeFactors ⊆ allowed ℓ P:=fun _ hp =>
 in_allowed hl h.one (pfPrime hp)
   ((pfDvd hp).trans h.divides) (h.smooth _ hp)
lemma Witness.charge (h:Witness P ℓ q D) (hP:2≤P) (hk:P≤2^k)
   (hq:threshold P k<q):
   (P:ℝ)^12*(q:ℝ)⁻¹≤P*((3/2:ℝ)^depth D/D):=by
 have hq':0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt h.one)
 have hD:0<(D:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt h.above)
 have hle:(D:ℝ)≤P*(q:ℝ):=by exact_mod_cast h.below
 have hh:=large_depth hP hk h.smooth (hq.trans h.above)
 calc
   _≤(3/2:ℝ)^depth D*(q:ℝ)⁻¹:=mul_le_mul_of_nonneg_right hh (by positivity)
   _≤_:=by
     rw[←div_eq_mul_inv,←mul_div_assoc,div_le_div_iff₀ hq' hD]
     exact (mul_le_mul_of_nonneg_left hle (show 0≤(3/2:ℝ)^depth D by positivity)).trans
       (le_of_eq (by ring))
end NR.Size
namespace NR.Size
open Finset Predecessors
variable {P k D ℓ:ℕ} {s:Finset ℕ}
lemma fiber_sum (hP:2≤P) (hk:P≤2^k) (hl:ℓ.Prime)
   (hs:∀ q∈s,threshold P k<q∧Witness P ℓ q D):
   (∑ q∈s,(P:ℝ)^12*(q:ℝ)⁻¹)≤P*mass ℓ D:=by
 have hf:=fiber hl s (by
   intro q hq
   have h:=(hs q hq).2
   exact ⟨h.one,h.above,h.divides⟩:∀ q∈s,1<q∧q<D∧D∣block q (ℓ-1))
 have hcast:(s.card:ℝ)≤(ℓ:ℝ)^D.primeFactors.card:=by exact_mod_cast hf
 apply le_trans (sum_le_sum (fun q hq => (hs q hq).2.charge hP hk (hs q hq).1))
 rw[sum_const,nsmul_eq_mul,mass]
 exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans (le_of_eq (by ring))
lemma level_sum (hP:2≤P) (hk:P≤2^k)
   (hs:∀ q∈s,threshold P k<q∧1<q∧ℓ.Prime∧Smooth P (block q (ℓ-1))):
   (∑ q∈s,(P:ℝ)^12*(q:ℝ)⁻¹)≤P*(7*((P:ℝ)+1)^3):=by
 rcases s.eq_empty_or_nonempty with he|hne
 · rw[he,sum_empty];positivity
 obtain ⟨r,hr⟩:=hne
 have hl:=(hs r hr).2.2.1
 have hex (q:ℕ):∃ D,q∈s→ Witness P ℓ q D:=by
   by_cases hq:q∈s
   · obtain ⟨D,hD⟩:=witness (hs q hq).2.1 hl (hs q hq).2.2.2
     exact ⟨D,fun _ => hD⟩
   exact ⟨1,fun h => (hq h).elim⟩
 choose f hf using hex
 have ht:∀ D∈s.image f,0<D∧D.primeFactors ⊆ allowed ℓ P:=by
   intro D hD
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hD
   exact ⟨Nat.zero_lt_of_lt (hf q hq).above,(hf q hq).allowed_support hl⟩
 apply le_trans _ (mul_le_mul_of_nonneg_left (mass_progression hl ht) (castPos P))
 have hmap:∀ q∈s,f q∈s.image f:=fun _ h => mem_image_of_mem f h
 rw[←sum_fiberwise_of_maps_to hmap (fun q => (P:ℝ)^12*(q:ℝ)⁻¹),mul_sum]
 apply sum_le_sum
 intro D _
 apply fiber_sum hP hk hl
 intro q hq
 obtain ⟨hmq,rfl⟩:=mem_filter.mp hq
 exact ⟨(hs q hmq).1,hf q hmq⟩
lemma reciprocal (hP:2≤P) (hk:P≤2^k) (e:ℕ→ℕ)
   (hs:∀ q∈s,threshold P k<q∧1<q∧0<e q∧Smooth P (block q (e q))):
   (∑ q∈s,(q:ℝ)⁻¹)≤1/2:=by
 let f:=fun q => (e q+1).minFac
 have hdata:∀ q∈s,1<q∧(f q).Prime∧Smooth P (block q (f q-1)):=by
   intro q hq
   obtain ⟨_,h1,he,hsm⟩:=hs q hq
   have hpr:(f q).Prime:=Nat.minFac_prime (by omega:e q+1≠1)
   exact ⟨h1,hpr,hsm.of_dvd (block_pos _ _) (prime_block h1 hpr (Nat.minFac_dvd _))⟩
 have hm:∀ q∈s,f q∈Icc 1 P:=by
   intro q hq
   obtain ⟨h1,hpr,hsm⟩:=hdata q hq
   exact mem_Icc.mpr ⟨hpr.pos,prime_limit h1 hpr hsm⟩
 have hp:(2:ℝ)≤P:=by exact_mod_cast hP
 have hp0:(0:ℝ)<P:=by linarith
 apply le_of_mul_le_mul_left _ (pow_pos hp0 12)
 rw[mul_sum,←sum_fiberwise_of_maps_to hm (fun q => (P:ℝ)^12*(q:ℝ)⁻¹)]
 have hh (ℓ:ℕ) (_:ℓ∈Icc 1 P):
     (∑ q∈s.filter (fun q => f q=ℓ),(P:ℝ)^12*(q:ℝ)⁻¹)≤P*(7*((P:ℝ)+1)^3):=by
   apply level_sum (ℓ:=ℓ) hP hk
   intro q hq
   obtain ⟨hmq,rfl⟩:=mem_filter.mp hq
   exact ⟨(hs q hmq).1,hdata q hmq⟩
 apply le_trans (sum_le_sum hh)
 rw[sum_const,nsmul_eq_mul,Nat.card_Icc,addSub]
 have h₁:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤(P:ℝ)+1)
   (by linarith:(P:ℝ)+1≤2*P) 3
 have h₂:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hp 7
 have h₃:=mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp0.le 5)
 nlinarith only[mul_le_mul_of_nonneg_left h₁ (sq_nonneg (P:ℝ)),h₃,pow_pos hp0 5]
lemma loss (hs:∀ p∈s,1<p):
   ratio s*(1 - ∑ p∈s,(p:ℝ)⁻¹)≤1:=by
 induction s using Finset.induction_on with
 | empty => simp[ratio]
 | @insert p s hp ih =>
   have hh:=fun r hr => hs r (mem_insert_of_mem hr)
   have h:=ih hh
   have hpos:=ratio_pos hh
   have hp':(1:ℝ)<p:=by exact_mod_cast hs p (mem_insert_self _ _)
   have hp0:(0:ℝ)<p:=by linarith
   have hz:0≤ratio s*(∑ r∈s,(r:ℝ)⁻¹):=
     mul_nonneg hpos.le (sum_nonneg (fun _ _ => by positivity))
   rw[show ratio (insert p s)=(p:ℝ)/(p-1)*ratio s from prod_insert hp,sum_insert hp]
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
   have he:=mul_inv_cancel₀ hp0.ne'
   nlinarith only[mul_le_mul_of_nonneg_left h (sub_pos.mpr hp').le,hz,
     congrArg (ratio s * ·) he]
lemma smooth_tail (hP:2≤P) (hk:P≤2^k) (e:ℕ→ℕ)
   (hs:∀ q∈s,threshold P k<q∧1<q∧0<e q∧Smooth P (block q (e q))):
   ratio s≤2:=by
 have h:=reciprocal hP hk e hs
 have h1:=fun q hq => (hs q hq).2.1
 nlinarith only[loss h1,mul_le_mul_of_nonneg_left h (ratio_pos h1).le]
end NR.Size
namespace NR.Size
open Finset Real Prefix Predecessors
variable {P J k n:ℕ}
lemma ratio_bound (hn:1<n) (hj:QuotientAt (2*n) J):
   (J:ℝ)<2*ratio (support (2*n)):=by
 let s:=support (2*n)
 have hm:2<2*n:=by omega
 have he:AllPrimes (2*n)=s:=by
   unfold s support AllPrimes
   rw[side_eq,(neighbors_coprime hn).primeFactors_mul]
   rw[union_assoc,union_left_comm]
 have h:=NR.quotient_bound hn hj
 rw[he] at h
 have hp (p:ℕ) (h:p∈s):=(Prefix.mem hm h).1.one_lt
 have hc:(∏ p∈s,((p:ℝ)-1)) = ↑(∏ p∈s,(p-1)):=by
   rw[castProd]
   exact prod_congr rfl fun p h => by rw[castSub (hp p h).le,castOne]
 have hpos:0 < ∏ p∈s,(p-1):=prod_pos (fun _ h => Nat.sub_pos_of_lt (hp _ h))
 change (J:ℝ)<2*ratio s
 rw[ratio,prod_div_distrib,hc,←castProd,←mul_div_assoc,lt_div_iff₀ (by positivity)]
 exact_mod_cast h
lemma tail_support (hn:1<n) (hP:2≤P) (hk:P≤2^k)
   (hm:Smooth P (2*n)) (hs:Smooth P (sigma (side (2*n)))):
   ratio ((support (2*n)).filter (fun q => ¬q≤threshold P k))≤2:=by
 have hk0:1≤k:=by
   by_contra! hh
   rw[show k=0 by omega,pow_zero] at hk
   omega
 apply smooth_tail hP hk (side (2*n)).factorization
 intro q hq
 obtain ⟨hmem,hgt⟩:=mem_filter.mp hq
 have hy:q∈(side (2*n)).primeFactors:=
   (mem_union.mp hmem).resolve_left (fun h => hgt ((hm q h).trans (threshold_le P hk0)))
 have hpr:=pfPrime hy
 have hpos:=side_pos (show 2<2*n by omega)
 refine ⟨lt_of_not_ge hgt,hpr.one_lt,hpr.factorization_pos_of_dvd hpos.ne'
   (pfDvd hy),hs.of_dvd (sigma_pos hpos) ?_⟩
 rw[sigma_blocks hpos]
 exact dvd_prod_of_mem _ hy
lemma joint_bound (hn:1<n) (hj:QuotientAt (2*n) J) (hP:2≤P) (hk:P≤2^k)
   (hm:Smooth P (2*n)) (hs:Smooth P (sigma (side (2*n)))):
   J≤16+1536*k^2:=by
 let s:=support (2*n)
 let K:=threshold P k
 let a:=s.filter (fun q => q≤K)
 let b:=s.filter (fun q => ¬q≤K)
 have hk0:1≤k:=by
   by_contra! hh
   rw[show k=0 by omega,pow_zero] at hk
   omega
 have hK:1<K:=hP.trans (threshold_le P hk0)
 have ha:∀ q∈a,q.Prime∧q≤K:=by
   intro q hq
   obtain ⟨hmem,h⟩:=mem_filter.mp hq
   exact ⟨(Prefix.mem (by omega:2<2*n) hmem).1,h⟩
 have hhead:=euler ha hK
 have htail:ratio b≤2:=tail_support hn hP hk hm hs
 have heq:ratio s=ratio a*ratio b:=by
   unfold ratio a b
   exact (prod_filter_mul_prod_filter_not _ _ _).symm
 have hpos:=ratio_pos (s:=a) (fun q hq => (ha q hq).1.one_lt)
 have hfull:(J:ℝ)<2*ratio s:=ratio_bound hn hj
 rw[heq] at hfull
 have hh:log (K:ℝ)≤24*(k:ℝ)^2:=by
   have hp0:(0:ℝ)<P:=by exact_mod_cast (by omega:0<P)
   have hlog:=log_le_log hp0 (show (P:ℝ)≤2^k by exact_mod_cast hk)
   rw[log_pow] at hlog
   have h2:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
   have hle:log (P:ℝ)≤k:=hlog.trans (by
     nlinarith only[mul_le_mul_of_nonneg_left h2 (castPos k)])
   unfold K threshold
   rw[castPow,log_pow,castMul,castN]
   nlinarith only[mul_le_mul_of_nonneg_left hle (castPos k)]
 have hle:(J:ℝ)≤16+1536*(k:ℝ)^2:=by
   linarith only[hfull,hh,hhead,mul_le_mul_of_nonneg_left htail hpos.le]
 exact_mod_cast hle
lemma with_trial (hn:1<n) (hj:QuotientAt (2*n) J)
   (hk:1≤k) (hm:Smooth (2^k) (2*n)) (hJ:J≤2^k):
   J≤16+1536*k^2:=by
 apply joint_bound hn hj (Nat.le_self_pow (show k≠0 by omega) _) le_rfl hm
 intro p hp
 rcases bounded_supply hn hj hm (pfPrime hp)
     (pfDvd hp) with h|h
 · exact h
 exact (leDvd (quotient_pos hn hj) h).trans hJ
lemma bit_gap (hk:20≤k):16+1536*(k+1)^2<2^k:=by
 induction k,hk using Nat.le_induction with
 | base => decide
 | succ k hk ih =>
   rw[pow_succ 2 k]
   nlinarith only[ih,hk,mulBoth hk hk]
lemma descend (hn:1<n) (hj:QuotientAt (2*n) J)
   (hk:20≤k) (hm:Smooth (2^k) (2*n)) (d:ℕ) (h:J≤2^(k+d)):J≤2^k:=by
 induction d with
 | zero => simpa using h
 | succ d ih =>
   have hsm:Smooth (2^(k+d+1)) (2*n):=fun p hp =>
     (hm p hp).trans (powR (by decide) (by omega))
   have hle:=with_trial hn hj (by omega) hsm h
   exact ih (hle.trans (bit_gap (by omega:20≤k+d)).le)
lemma quadratic (hn:1<n) (hj:QuotientAt (2*n) J)
   (hk:20≤k) (hm:Smooth (2^k) (2*n)):J≤16+1536*k^2:=
 with_trial hn hj (by omega) hm (descend hn hj hk hm J (by
   exact (Nat.lt_two_pow_self (n:=J)).le.trans (powR (by decide) (by omega))))
end NR.Size
namespace NR.Size
open Finset Prefix Predecessors
variable {n J P p k c d h x y H:ℕ}
lemma quotient_lt (hn:1<n) (hj:QuotientAt (2*n) J)
   (hm:Smooth P (2*n)) (hbig:2^20≤P):J<P:=by
 have hP:0<P:=by omega
 have hb:=Nat.le_log_of_pow_le (by decide:1<2) hbig
 have hk:Smooth (2^(Nat.log 2 P+1)) (2*n):=fun q hq =>
   (hm q hq).trans (Nat.lt_pow_succ_log_self (by decide:1<2) _).le
 exact (quadratic hn hj (by omega) hk).trans_lt
   ((bit_gap hb).trans_le (Nat.pow_log_le_self _ hP.ne'))
end NR.Size
namespace NR.Nielsen
open Finset Cut
variable {f x k:ℕ} {s:Finset ℕ}
lemma upper (s:Finset ℕ):W s≤R s:=
 prod_le_prod (fun _ _ => nonnegN _) (fun _ _ => Nat.sub_le _ _)
end NR.Nielsen
namespace NR.Tower
open Finset Cut Balance ArithmeticFunction
open scoped ArithmeticFunction.Omega
variable {m n p:ℕ}
def primes (m:ℕ):=m.primeFactors.erase 2
def extra (m:ℕ):=m/radical m
lemma prime (hp:p∈primes m):prN p∧3≤p∧p∣m:=by
 obtain ⟨hne,hm⟩:=mem_erase.mp hp
 have h:=pfPrime hm
 exact ⟨h,by have:=h.two_le;omega,pfDvd hm⟩
lemma expand (hm:0< m) (ht:2∣m):
   m=2*extra m*R (primes m)∧m.totient=extra m*W (primes m):=by
 have h₂:2∈m.primeFactors:=memPF.mpr ⟨pr2,ht,hm.ne'⟩
 have hr:radical m=2*R (primes m):=(mul_prod_erase _ (fun p => p) h₂).symm
 have hw:predecessors m=W (primes m):=by
   have he:1*W (primes m)=predecessors m:=mul_prod_erase _ (fun p => p-1) h₂
   rwa[one_mul,eq_comm] at he
 have hm':extra m*radical m=m:=Nat.div_mul_cancel (r_dvd hm (Subset.refl _))
 constructor
 · exact hm'.symm.trans (by rw[hr];ring)
 apply Nat.eq_of_mul_eq_mul_right (radical_pos m)
 calc
   _=m*predecessors m:=Nat.totient_mul_prod_primeFactors _
   _=extra m*radical m*W (primes m):=by rw[hm',hw]
   _=_:=by ring
end NR.Tower
namespace NR.Cross
open Finset Prefix
variable {n m t q:ℕ} {S T:Finset ℕ}
lemma odd_side (hq:q∈(side (2*n)).primeFactors):Odd q:=by
 have hh:=center_test hq
 exact (pfPrime hq).odd_of_ne_two
   (by rintro rfl;exact hh (dvd_mul_right _ _))
end NR.Cross
namespace NR.Routes
open Finset Cut Tower Balance
variable {S A B:Finset ℕ} {n x y g J f u k:ℕ}
def target (n:ℕ) (S:Finset ℕ):=n/R S*W S
lemma factors (hn:1<n) (hs:S ⊆ primes (2*n)):
   R S∣n∧0<R S∧0<W S:=by
 have he:=(Tower.expand (by omega:0<2*n) (dvd_mul_right _ _)).1
 have hh:n=extra (2*n)*R (primes (2*n)):=cancelL
   (by decide:0<2) (he.trans (mul_assoc ..))
 refine ⟨(prod_dvd_prod_of_subset _ _ (fun p=>p) hs).trans ?_,
   prod_pos (fun p hp => (Tower.prime (hs hp)).1.pos),
   prod_pos (fun p hp => Nat.sub_pos_of_lt (Tower.prime (hs hp)).1.one_lt)⟩
 exact ⟨_,hh.trans (mul_comm ..)⟩
lemma cost (hn:1<n) (hs:S ⊆ primes (2*n)):
   target n S*R S=n*W S∧0<target n S∧
   target n S≤n∧2^S.card∣target n S:=by
 obtain ⟨hd,hr,hw⟩:=factors hn hs
 have he:target n S*R S=n*W S:=by
   rw[target,mul_right_comm,Nat.div_mul_cancel hd]
 have ht:=Nat.pos_of_mul_pos_right (show 0<target n S*R S by rw[he];positivity)
 refine ⟨he,ht,?_,?_⟩
 · exact Nat.le_of_mul_le_mul_right (he.trans_le (mulL n (Nielsen.upper S))) hr
 apply dvd_mul_of_dvd_right
 apply Joint.odd_cost (fun p hp => (Tower.prime (hs hp)).1)
 exact fun h => notMem_erase 2 _ (hs h)
lemma product (hn:1<n) (hs:S ⊆ primes (2*n)):
   target n S*target n (primes (2*n) \ S)=n*(2*n).totient:=by
 have h₁:=(cost hn hs).1
 have h₂:=(cost hn (sdiff_subset (s:=primes (2*n)) (t:=S))).1
 obtain ⟨hm,hφ⟩:=Tower.expand (by omega:0<2*n) (dvd_mul_right _ _)
 have he:n=extra (2*n)*R (primes (2*n)):=cancelL
   (by decide:0<2) (hm.trans (mul_assoc ..))
 have hr:R (primes (2*n) \ S)*R S=R (primes (2*n)):=prod_sdiff hs
 have hw:W (primes (2*n) \ S)*W S=W (primes (2*n)):=prod_sdiff hs
 apply Nat.eq_of_mul_eq_mul_right (factors hn (Subset.refl (primes (2*n)))).2.1
 calc
   _=(target n (primes (2*n) \ S)*R (primes (2*n) \ S))*(target n S*R S):=
       by rw[←hr];ring
   _=n*n*W (primes (2*n)):=by rw[h₁,h₂,←hw];ring
   _=_:=by rw[hφ];nlinarith only[congrArg (n* · * W (primes (2*n))) he]
end NR.Routes
namespace NR.Tower.Orbit
open Finset Cut ArithmeticFunction
open scoped ArithmeticFunction.Omega
variable {n q e d j J p a b m:ℕ} {s:Finset ℕ}
abbrev oddPart (x:ℕ):=OddPower.rest 2 x
lemma oddPart_eq (ho:Odd m):oddPart m=m:=by
 have h:=oddMod.mp ho
 change m/2^m.factorization 2=m
 rw[facZero (show ¬2∣m by omega),pow_zero,Nat.div_one]
end NR.Tower.Orbit
namespace NR.Six
open Finset
variable {x q e:ℕ}
lemma block_one (q:ℕ):block q 1=q+1:=by simp[block,sum_range_succ,add_comm]
lemma express (hx:0<x) (h2:2∣x):
   ∃ i j:ℕ,x=2^(i+1)*3^j*outside x:=by
 have hp:=pr2.factorization_pos_of_dvd hx.ne' h2
 refine ⟨x.factorization 2-1,x.factorization 3,?_⟩
 rw[subAdd hp]
 exact (unpack hx).symm
lemma small_reg (hq:q.Prime) (h5:5≤q) (hl:q<13):regular (q+1):=by
 have hh:∀ p:Fin 13,p.val.Prime→5≤p.val→ p.val=5∨p.val=7∨p.val=11:=
   by decide +kernel
 rcases hh ⟨q,hl⟩ hq h5 with h|h|h
 · change q=5 at h
   exact ⟨0,1,by rw[h];decide⟩
 · change q=7 at h
   exact ⟨2,0,by rw[h];decide⟩
 change q=11 at h
 exact ⟨1,1,by rw[h];decide⟩
noncomputable def allowance (q:ℕ):=by
 classical
 exact if regular (q+1) then q+1 else q
lemma allowance_reg (hr:regular (q+1)):allowance q=q+1:=by simp[allowance,hr]
lemma allowance_sharp (s:Finset ℕ) (hs:∀ q∈s,q.Prime∧5≤q):
   10*(∏ q∈s,allowance q)<19*(∏ q∈s,q):=by
 classical
 let t:=s.filter (fun q => regular (q+1))
 have hsub:t ⊆ s:=filter_subset _ _
 have hr:=regular_ratio t (by
   intro q hq
   obtain ⟨hm,he⟩:=mem_filter.mp hq
   exact ⟨(hs _ hm).1,(hs _ hm).2,he⟩)
 have he:(∏ q∈t,allowance q) = ∏ q∈t,(q+1):=
   prod_congr rfl (fun _ hq => allowance_reg (mem_filter.mp hq).2)
 have hf:(∏ q∈s \ t,allowance q) = ∏ q∈s \ t,q:=by
   apply prod_congr rfl
   intro q hq
   obtain ⟨hm,he⟩:=mem_sdiff.mp hq
   have hn:¬ regular (q+1):=fun h => he (mem_filter.mpr ⟨hm,h⟩)
   simp[allowance,hn]
 rw[← prod_sdiff hsub,← prod_sdiff hsub,hf,he,mul_left_comm 10,mul_left_comm 19]
 exact ltMulL hr (prod_pos fun _ hq =>
   (hs _ (mem_sdiff.mp hq).1).1.pos)
lemma allowance_ratio (s:Finset ℕ) (hs:∀ q∈s,q.Prime∧5≤q):
   (∏ q∈s,allowance q)<2*(∏ q∈s,q):=by
 have:=allowance_sharp s hs
 omega
def extra (x:ℕ):=if outside x=1 then 0 else 1
lemma cost (hq:q.Prime) (h5:5≤q) (he:0<e):
   12^extra (block q e)*(q*block q e)≤
   13^extra (block q e)*(allowance q*q^e):=by
 have ho:=hq.odd_of_ne_two (by omega)
 have h3:=(Nat.prime_dvd_prime_iff_eq pr3 hq).not.mpr (by omega)
 unfold extra
 split
 · rename_i h
   have he1:e=1:=by
     by_contra h'
     have:=repeat_bound h5 ho h3 (show 2≤e by omega)
     omega
   rw[he1,block_one] at h ⊢
   obtain ⟨i,j,hij⟩:=express (by omega:0<q+1) (by have:=oddMod.mp ho;omega)
   rw[h,mul_one] at hij
   rw[allowance_reg ⟨i,j,hij⟩,pow_one,mul_comm q]
   simp
 rw[pow_one,pow_one]
 by_cases h13:13≤q
 · have h:=block_geometric_bound (by decide:2≤13) h13 e
   have ha:q≤allowance q:=by unfold allowance;split <;> omega
   nlinarith only[mulR q h.le,mulR (q^e) ha]
 rw[allowance_reg (small_reg hq h5 (by omega))]
 have hb:=block_bound hq.one_lt e
 have hh:12*q*q≤13*(q+1)*(q-1):=by
   nlinarith only[powL h5 2,
     congrArg (fun x => (q+1)*x) (subAdd hq.one_lt.le)]
 apply Nat.le_of_mul_le_mul_right _ (by omega:0<q-1)
 nlinarith only[mulL (12*q) hb.le,mulR (q^e) hh]
lemma cost_sum (hx:0<x) (hs:∀ q∈x.primeFactors,5≤q):
   let t:=∑ q∈x.primeFactors,extra (block q (x.factorization q))
   12^t*sigma x<2*13^t*x:=by
 intro t
 have h:=prod_le_prod (s:=x.primeFactors) (fun _ _ => nonnegN _) (fun q hq =>
   cost (pfPrime hq) (hs _ hq)
     ((pfPrime hq).factorization_pos_of_dvd hx.ne'
       (pfDvd hq)))
 have hp:(∏ q∈x.primeFactors,q^x.factorization q)=x:=
   pfProd hx.ne'
 simp only[prod_mul_distrib,prod_pow_eq_pow_sum,← sigma_blocks hx,hp] at h
 have hh:=allowance_ratio _ (fun q hq => ⟨pfPrime hq,hs q hq⟩)
 apply Nat.lt_of_mul_lt_mul_right (a:=∏ q∈x.primeFactors,q)
 change 12^t*((∏ q∈x.primeFactors,q)*sigma x)≤
   13^t*((∏ q∈x.primeFactors,allowance q)*x) at h
 nlinarith only[h,ltMulL (ltMulR hh hx)
   (by positivity:0<13^t)]
lemma penalty (hx:0<x):
   5^(∑ q∈x.primeFactors,extra (block q (x.factorization q)))≤outside (sigma x):=by
 have h (s:Finset ℕ):
     5^(∑ q∈s,extra (block q (x.factorization q)))≤
     outside (∏ q∈s,block q (x.factorization q)):=by
   induction s using Finset.induction_on with
   | empty => simp;decide +kernel
   | @insert q s hq ih =>
     rw[sum_insert hq,pow_add,prod_insert hq,outside_mul]
     apply mulBoth _ ih
     unfold extra
     split
     · rw[pow_zero];exact outside_pos (block_pos _ _)
     exact outside_ge (block_pos _ _) (by assumption)
 rw[sigma_blocks hx]
 exact h _
end NR.Six
namespace NR.Six
open Finset Prefix
variable {a b q n m J x:ℕ}
structure Center (m a b J:ℕ):Prop where
 ap:0<a
 bp:0<b
 form:m=2^a*3^b
 sum:6*sigma (side m)=J*m^2
lemma make (hn:1<n) (ha:0<a) (hb:0<b) (he:2*n=2^a*3^b)
   (hj:QuotientAt (2*n) J):Center (2*n) a b J:=by
 refine ⟨ha,hb,he,?_⟩
 have hφ:3*(2*n).totient=2*n:=by
   have h:=Nat.totient_mul_prod_primeFactors (2*n)
   have hs:(2*n).primeFactors={2,3}:=by
     rw[he,Nat.primeFactors_mul (by positivity) (by positivity),
       Nat.primeFactors_prime_pow ha.ne' pr2,Nat.primeFactors_prime_pow hb.ne'
         pr3]
     simp
   rw[hs,prod_pair (by decide:2≠3),prod_pair (by decide:2≠3)] at h
   omega
 rw[side_eq,sigma_mul (neighbors_coprime hn)]
 unfold QuotientAt at hj
 nlinarith only[hj,congrArg (fun u => (2*n)*u*J) hφ]
lemma outside_prod (s:Finset ℕ) (f:ℕ→ℕ):
   outside (∏ q∈s,f q)=∏ q∈s,outside (f q):=by
 induction s using Finset.induction_on with
 | empty => rw[prod_empty,prod_empty];decide +kernel
 | @insert a s ha ih => rw[prod_insert ha,prod_insert ha,outside_mul,ih]
lemma outside_mono (h:x∣m):outside x∣outside m:=by
 obtain ⟨t,rfl⟩:=h
 rw[outside_mul];exact dvd_mul_right _ _
namespace Center
variable (f:Center m a b J)
include f
lemma two:2∣m:=by rw[f.form];exact dvd_mul_of_dvd_left (dvd_pow_self 2 f.ap.ne') _
lemma three:3∣m:=by rw[f.form];exact dvd_mul_of_dvd_right (dvd_pow_self 3 f.bp.ne') _
lemma gt:2< m:=by
 have hp:0< m:=by rw[f.form];positivity
 have:=f.three
 omega
lemma pos:0<J:=by
 have hz:=sigma_pos (side_pos f.gt)
 exact Nat.pos_of_mul_pos_right (show 0<J*m^2 by rw[← f.sum];omega)
lemma factors (hq:q∈(side m).primeFactors):
   q.Prime∧5≤q∧Odd q∧¬3∣q∧0<(side m).factorization q:=by
 have hp:=pfPrime hq
 have he:=hp.factorization_pos_of_dvd (side_pos f.gt).ne' (pfDvd hq)
 have h2:q≠2:=fun h => center_test hq (h ▸ f.two)
 have h3:q≠3:=fun h => center_test hq (h ▸ f.three)
 have ho:=hp.odd_of_ne_two h2
 have h5:5≤q:=by have:=oddMod.mp ho;have:=hp.one_lt;omega
 exact ⟨hp,h5,ho,(Nat.prime_dvd_prime_iff_eq pr3 hp).not.mpr h3.symm,he⟩
lemma coprime_part:outside (sigma (side m))∣J:=by
 apply clean_dvd (i:=a*2) (j:=b*2) (sigma_pos (side_pos f.gt))
 rw[pow_mul,pow_mul,←mul_pow,←f.form,←f.sum]
 exact dvd_mul_left _ _
lemma bound:J≤12:=by
 let y:=side m
 let t:=∑ q∈y.primeFactors,extra (block q (y.factorization q))
 have hy:0<y:=side_pos f.gt
 have h₁:5^t≤J:=(penalty hy).trans (leDvd f.pos f.coprime_part)
 have h₂:12^t*sigma y<2*13^t*y:=
   cost_sum hy (fun _ h => (f.factors h).2.1)
 have he:6*sigma y=J*(y+1):=by rw[show y+1=m^2 from exact_side f.gt];exact f.sum
 have h₃:12^t*J<12*13^t:=by
   apply Nat.lt_of_mul_lt_mul_right (a:=y+1)
   nlinarith only[congrArg (12^t * ·) he,h₂,nonnegN (13^t)]
 have ht:t≤1:=by
   by_contra! h
   have hf:12*13^t≤12^t*5^t:=by
     have h':∀ i≥2,12*13^i≤12^i*5^i:=by
       intro i hi
       induction i,hi using Nat.le_induction with
       | base => decide
       | succ i _ ih =>
         rw[pow_succ,pow_succ,pow_succ]
         nlinarith only[ih,nonnegN (12^i*5^i)]
     exact h' t h
   exact h₃.not_ge (hf.trans (mulL _ h₁))
 rcases (by omega:t=0∨t=1) with h|h <;> rw[h] at h₃ <;> omega
lemma simple (hq:q∈(side m).primeFactors):(side m).factorization q=1:=by
 obtain ⟨_,h5,ho,h3,hpos⟩:=f.factors hq
 by_contra h
 have hb:=repeat_bound h5 ho h3 (show 2≤(side m).factorization q by omega)
 have hd:block q ((side m).factorization q)∣sigma (side m):=by
   rw[sigma_blocks (side_pos f.gt)]
   exact dvd_prod_of_mem _ hq
 have:=leDvd f.pos ((outside_mono hd).trans f.coprime_part)
 have:=f.bound
 omega
lemma squarefree:Squarefree (side m):=by
 rw[Nat.squarefree_iff_factorization_le_one (side_pos f.gt).ne']
 intro q
 by_cases h:q∈(side m).primeFactors
 · exact (f.simple h).le
 have hz:(side m).factorization q=0:=by
   rw[← Finsupp.notMem_support_iff,Nat.support_factorization]
   exact h
 omega
lemma prod:(∏ q∈(side m).primeFactors,q)=side m:=by
 have h:(∏ q∈(side m).primeFactors,q^(side m).factorization q)=side m:=
   pfProd (side_pos f.gt).ne'
 exact (prod_congr rfl (fun q hq => by rw[f.simple hq,pow_one])).trans h
lemma amount:(∏ q∈(side m).primeFactors,(q+1))=sigma (side m):=by
 rw[sigma_blocks (side_pos f.gt)]
 exact prod_congr rfl (fun _ hq => by rw[f.simple hq,block_one])
lemma all_dvd:(∏ q∈(side m).primeFactors,outside (q+1))∣J:=by
 rw[← outside_prod,f.amount]
 exact f.coprime_part
lemma individual (hq:q∈(side m).primeFactors):outside (q+1)∣J:=
 (dvd_prod_of_mem (fun r => outside (r+1)) hq).trans f.all_dvd
end Center
end NR.Six
namespace NR.Six
open Finset Prefix
def level (q:ℕ):=(q+1).factorization 3
variable {m a b J q r x:ℕ}
lemma square_of_even (h:Even a) (x:ℕ):∃ y,x^a=y^2:=by
 obtain ⟨u,hu⟩:=h
 exact ⟨x^u,by rw[hu,pow_add,sq]⟩
namespace Center
variable (f:Center m a b J)
include f
lemma side_subset (h:x∣side m):x.primeFactors ⊆ (side m).primeFactors:=
 pfMono h (side_pos f.gt).ne'
lemma upper_subset:(m+1).primeFactors ⊆ (side m).primeFactors:=
 f.side_subset (by rw[side_eq];exact dvd_mul_left _ _)
lemma lower_subset:(m-1).primeFactors ⊆ (side m).primeFactors:=
 f.side_subset (by rw[side_eq];exact dvd_mul_right _ _)
lemma sub_prod (h:x∣side m):(∏ q∈x.primeFactors,q)=x:=by
 apply Nat.prod_primeFactors_of_squarefree
 rw[Nat.squarefree_iff_prime_squarefree]
 exact fun _ hp hd => Nat.squarefree_iff_prime_squarefree.mp f.squarefree _ hp (hd.trans h)
lemma upper_prod:(∏ q∈(m+1).primeFactors,q)=m+1:=
 f.sub_prod (by rw[side_eq];exact dvd_mul_left _ _)
lemma lower_prod:(∏ q∈(m-1).primeFactors,q)=m-1:=
 f.sub_prod (by rw[side_eq];exact dvd_mul_right _ _)
lemma lower_three:0 < ∑ q∈(m-1).primeFactors,level q:=by
 by_contra! h
 have h0:∀ q∈(m-1).primeFactors,q ≡ 1 [MOD 3]:=by
   intro q hq
   have hz:=(single_le_sum (f:=level) (fun _ _ => nonnegN _) hq).trans h
   have hnt:=(f.factors (f.lower_subset hq)).2.2.2.1
   have hnd:¬3∣q+1:=fun hd => hz.not_gt
     (pr3.factorization_pos_of_dvd (by omega) hd)
   unfold modN
   omega
 have h1 (s:Finset ℕ) (hs:s ⊆ (m-1).primeFactors):(∏ q∈s,q) ≡ 1 [MOD 3]:=by
   induction s using Finset.induction_on with
   | empty => rw[prod_empty]
   | @insert q s hq ih =>
     rw[prod_insert hq]
     simpa using (h0 q (hs (mem_insert_self q s))).mul (ih ((subset_insert _ _).trans hs))
 have h2:=h1 _ (Subset.refl _)
 rw[f.lower_prod] at h2
 unfold modN at h2
 have:=f.three
 have:=f.gt
 omega
lemma levels:
   1+(∑ q∈(m-1).primeFactors,level q)+(∑ q∈(m+1).primeFactors,level q) =
   J.factorization 3+2*b:=by
 have hm:=f.gt
 have he:=congrArg (fun x => Nat.factorization x 3) f.sum
 have hmv:m.factorization 3=b:=by
   rw[f.form,facMul (by positivity) (by positivity),Finsupp.add_apply,
     facZero (show ¬3∣2^a from
       fun h => (by decide:¬3∣2) (pr3.dvd_of_dvd_pow h)),
     Nat.factorization_pow_self pr3,zero_add]
 have hcop:(m-1).Coprime (m+1):=by
   obtain ⟨n,hn⟩:=f.two
   rw[hn]
   exact neighbors_coprime (by omega)
 rw[facMul (by decide) (sigma_pos (side_pos hm)).ne',
   facMul f.pos.ne' (by positivity),Finsupp.add_apply,Finsupp.add_apply,
   Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hmv,← f.amount,
   Nat.factorization_prod_apply (fun _ _ => by omega),side_eq,
   Nat.primeFactors_mul (by omega) (by omega),sum_union hcop.disjoint_primeFactors,
   show (6:ℕ).factorization 3=1 by decide +kernel,← add_assoc] at he
 exact he
lemma budget:(∑ q∈(m+1).primeFactors,level q)≤2*b:=by
 have hb:J.factorization 3≤2:=by
   by_contra! h
   have:=leDvd f.pos ((pow_dvd_pow 3 (show 3≤J.factorization 3 by omega)).trans
     (Nat.ordProj_dvd _ _))
   have:=f.bound
   omega
 have:=f.levels
 have:=f.lower_three
 omega
lemma tight (hq:q∈(side m).primeFactors) (h:outside (q+1)≠1):
   (∑ r∈(m+1).primeFactors,level r)+2≤2*b:=by
 have h5:=outside_ge (by omega:0<q+1) h
 have h3:¬3∣J:=by
   intro hd
   have hco:=pr3.coprime_iff_not_dvd.mpr (clean (by omega:0<q+1)).2
   have:=leDvd f.pos (hco.mul_dvd_of_dvd_of_dvd hd (f.individual hq))
   have:=f.bound
   omega
 have:=facZero h3
 have:=f.levels
 have:=f.lower_three
 omega
lemma unique (hq:q∈(side m).primeFactors) (hr:r∈(side m).primeFactors)
   (h:outside (q+1)≠1) (hne:r≠q):outside (r+1)=1:=by
 by_contra h'
 have hsub:({r,q}:Finset ℕ) ⊆ (side m).primeFactors:=by rw[insert_subset_iff,singleton_subset_iff];exact ⟨hr,hq⟩
 have h₁:=prod_dvd_prod_of_subset _ _ (fun p => outside (p+1)) hsub
 rw[prod_pair hne] at h₁
 have:=leDvd f.pos (h₁.trans f.all_dvd)
 have:=mulBoth (outside_ge (by omega:0<r+1) h')
   (outside_ge (by omega:0<q+1) h)
 have:=f.bound
 omega
lemma square (ha:Even a) (hb:Even b):∃ y,m=y^2:=by
 obtain ⟨u,hu⟩:=square_of_even ha 2
 obtain ⟨v,hv⟩:=square_of_even hb 3
 exact ⟨u*v,by rw[f.form,hu,hv,mul_pow]⟩
lemma five (ha:Even a) (hb:Even b):5∈(side m).primeFactors:=by
 obtain ⟨y,hy⟩:=f.square ha hb
 have h5:¬5∣y:=by
   intro hd
   have hd':5∣2^a*3^b:=f.form ▸ (hy ▸ dvd_pow hd (by decide:2≠0))
   have hp:prN 5:=by decide
   rcases hp.dvd_mul.mp hd' with h|h <;> have:=hp.dvd_of_dvd_pow h <;> omega
 refine memPF.mpr ⟨by decide,?_,(side_pos f.gt).ne'⟩
 have hc:y^4 ≡ 1 [MOD 5]:=
   Nat.ModEq.pow_totient ((show prN 5 by decide).coprime_iff_not_dvd.mpr h5).symm
 rw[side,hy,← pow_mul,← modSub (by
   have:=f.gt
   have h:1≤ m^2:=Nat.one_le_pow _ _ (by omega)
   rw[hy,←pow_mul] at h;exact h)]
 exact hc.symm
lemma eight (ha:Even a) (hb:Even b):8≤J:=by
 have hm:=f.gt
 have hs:=f.five ha hb
 let t:=(side m).primeFactors.erase 5
 have ht:(∏ q∈t,q)+1≤∏ q∈t,(q+1)∨t=∅:=by
   rcases t.eq_empty_or_nonempty with he|he
   · exact .inr he
   left
   obtain ⟨q,hq⟩:=he
   have hpos:0 < ∏ r∈t.erase q,r:=prod_pos fun r hr =>
     (pfPrime (mem_erase.mp (mem_erase.mp hr).2).2).pos
   rw[← mul_prod_erase _ (fun r => r) hq,← mul_prod_erase _ (fun r => r+1) hq]
   have hi:=prod_le_prod (s:=t.erase q) (f:=fun r => r) (g:=fun r => r+1)
     (fun _ _ => nonnegN _) (fun _ _ => Nat.le_succ _)
   nlinarith only[hpos,mulL (q+1) hi]
 have he:=f.sum
 have hu:=f.prod
 have hx:=exact_side hm
 rw[← f.amount,← mul_prod_erase _ (fun q => q+1) hs] at he
 rw[← mul_prod_erase _ (fun q => q) hs] at hu
 change 6*((5+1)*∏ q∈t,(q+1))=J*m^2 at he
 change 5*(∏ q∈t,q)=side m at hu
 rcases ht with h|h
 · by_contra! hl
   have:=mulR (m^2) (show J≤7 by omega)
   omega
 rw[h,prod_empty] at hu
 have:=powL (show 3≤ m by omega) 2
 omega
end Center
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J q:ℕ}
lemma regular_clean (h:outside (q+1)=1) (ho:Odd q):regular (q+1):=by
 obtain ⟨i,j,he⟩:=express (by omega:0<q+1) (by have:=oddMod.mp ho;omega)
 rw[h,mul_one] at he
 exact ⟨i,j,he⟩
lemma reg_five:regular (5+1):=⟨0,1,rfl⟩
namespace Center
variable (f:Center m a b J)
include f
lemma missing (ho:Odd (a+b)):5∉(side m).primeFactors:=by
 have h:m^2 ≡ 4 [MOD 5]:=by
   rw[f.form,mul_pow,pow_right_comm,pow_right_comm 3]
   have h₁:=((show 2^2 ≡ 4 [MOD 5] by decide).pow a).mul
     ((show 3^2 ≡ 4 [MOD 5] by decide).pow b)
   rw[←pow_add] at h₁
   obtain ⟨z,hz⟩:=ho
   rw[hz,pow_succ 4 (2*z),pow_mul 4] at h₁
   exact h₁.trans (by
     have h₂:=((show 4^2 ≡ 1 [MOD 5] by decide).pow z).mul_right 4
     simpa using h₂)
 intro h5
 have:=pfDvd h5
 have:=exact_side f.gt
 unfold modN at h
 omega
lemma large_exception (hj:10≤J) (hq:q∈(side m).primeFactors)
   (hn:¬ regular (q+1)):19≤q:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors hq
 by_contra! h
 have hs:∀ p:Fin 19,p.val.Prime→5≤p.val→
     p.val<13∨p.val=13∨p.val=17:=by decide +kernel
 rcases hs ⟨q,h⟩ hp h5 with h|h|h
 · exact hn (small_reg hp h5 h)
 · change q=13 at h
   have he:=f.individual hq
   rw[h,show outside (13+1)=7 by decide +kernel] at he
   have:=f.bound
   omega
 change q=17 at h
 exact hn ⟨0,2,by rw[h];decide⟩
lemma ratio19 (hj:10≤J):
   19*sigma (side m)≤20*∏ q∈(side m).primeFactors,allowance q:=by
 rw[← f.amount]
 let S:=(side m).primeFactors
 by_cases h:∀ q∈S,regular (q+1)
 · have he:(∏ q∈S,allowance q) = ∏ q∈S,(q+1):=
     prod_congr rfl (fun _ hq => allowance_reg (h _ hq))
   rw[he]
   unfold S
   omega
 push Not at h
 obtain ⟨q,hq,hn⟩:=h
 have h19:=f.large_exception hj hq hn
 have hx:outside (q+1)≠1:=fun h => hn (regular_clean h (f.factors hq).2.2.1)
 have he:(∏ r∈S.erase q,allowance r) = ∏ r∈S.erase q,(r+1):=by
   apply prod_congr rfl
   intro r hr
   obtain ⟨hne,hr⟩:=mem_erase.mp hr
   exact allowance_reg (regular_clean (f.unique hq hr hx hne) (f.factors hr).2.2.1)
 rw[←mul_prod_erase _ (fun r => r+1) hq,←mul_prod_erase _ allowance hq,he,
   show allowance q=q by simp[allowance,hn],←mul_assoc,←mul_assoc]
 exact mulR _ (by omega)
lemma mixed (ho:Odd (a+b)):J<10:=by
 by_contra! hj
 have h:=allowance_sharp (insert 5 (side m).primeFactors) (by
   intro q hq
   rcases mem_insert.mp hq with rfl|hq
   · exact ⟨pr5,by decide⟩
   exact ⟨(f.factors hq).1,(f.factors hq).2.1⟩)
 rw[prod_insert (f.missing ho),prod_insert (f.missing ho),allowance_reg reg_five,f.prod] at h
 have:=exact_side f.gt
 have:=f.ratio19 hj
 have:=mulR (m^2) hj
 have:=f.sum
 omega
lemma mixed_part (ho:Odd (a+b)) (hq:q∈(side m).primeFactors):
   outside (q+1)=1∨(outside (q+1)=7∧J=7):=by
 have hx:0<q+1:=by omega
 obtain ⟨h₂,h₃⟩:=clean hx
 have h:=f.individual hq
 have:=leDvd f.pos h
 have:=f.mixed ho
 have h6:6≤J:=by
   have h₁:=prod_le_prod (s:=(side m).primeFactors) (f:=fun i => i) (g:=fun i => i+1)
     (fun _ _ => nonnegN _) (fun _ _ => Nat.le_succ _)
   rw[f.prod,f.amount] at h₁
   have:=exact_side f.gt
   have hm:=f.gt
   have h9:9≤ m^2:=powL (by omega:3≤ m) 2
   by_contra! h
   have:=mulR (m^2) (show J≤5 by omega)
   have:=f.sum
   omega
 have hcases:∀ x:Fin 10,¬2∣x.val→¬3∣x.val→
     x.val=1∨x.val=5∨x.val=7:=by decide
 have hh:outside (q+1)=1∨outside (q+1)=5∨outside (q+1)=7:=
   hcases ⟨outside (q+1),by omega⟩ h₂ h₃
 by_cases h5:outside (q+1)=5
 · rw[h5] at h
   omega
 by_cases h7:outside (q+1)=7
 · rw[h7] at h
   omega
 omega
end Center
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J q r k:ℕ} {s:Finset ℕ}
def signed (s:Finset ℕ):ℤ:=∏ q∈s,-(q:ℤ)
lemma signed_erase (h:q∈s):signed s = -(q:ℤ)*signed (s.erase q):=
 (mul_prod_erase s (fun r:ℕ => -(r:ℤ)) h).symm
lemma signed_level (h:∀ q∈s,k≤level q):signed s ≡ 1 [ZMOD 3^k]:=by
 induction s using Finset.induction_on with
 | empty => rw[signed,prod_empty]
 | @insert q s hq ih =>
   rw[signed,prod_insert hq]
   have hd:(3:ℤ)^k∣1 - -(q:ℤ):=by
     have hd:=(pow_dvd_pow 3 (h q (mem_insert_self q s))).trans (Nat.ordProj_dvd _ _)
     rw[sub_neg_eq_add,add_comm]
     exact_mod_cast hd
   simpa only[one_mul,signed] using (Int.modEq_iff_dvd.mpr hd).mul
     (ih (fun _ hr => h _ (mem_insert_of_mem hr)))
lemma least_twice (hs:signed s ≡ 1 [ZMOD 3^b]) (hq:q∈s) (hk:level q<b)
   (hmin:∀ r∈s,level q≤level r):
   ∃ r∈s,r≠q∧level r=level q:=by
 by_contra h
 push Not at h
 have ht:=signed_level (s:=s.erase q) (k:=level q+1) (by
   intro r hr
   obtain ⟨hne,hr⟩:=mem_erase.mp hr
   have:=h r hr hne
   have:=hmin r hr
   omega)
 rw[signed_erase hq] at hs
 have hu:=ht.mul_left (-(q:ℤ))
 rw[mul_one] at hu
 have he:=hu.symm.trans (hs.of_dvd (pow_dvd_pow (3:ℤ) hk))
 rw[Int.modEq_iff_dvd,sub_neg_eq_add,add_comm (1:ℤ)] at he
 have hd:3^(level q+1)∣q+1:=by exact_mod_cast he
 exact (Nat.lt_irrefl (level q)) ((pr3.pow_dvd_iff_le_factorization
   (by omega:q+1≠0)).mp hd)
structure Square (m a b J:ℕ):Prop extends Center m a b J where
 ae:Even a
 be:Even b
namespace Square
variable (f:Square m a b J)
include f
lemma low:8≤J:=f.eight f.ae f.be
lemma reg (hq:q∈(m+1).primeFactors):
   q+1=2*3^level q*outside (q+1)∧
   (outside (q+1)=1∨outside (q+1)=5∨outside (q+1)=11)∧1≤level q:=by
 have h:=f.upper_subset hq
 obtain ⟨hp,h5,ho,_,_⟩:=f.factors h
 obtain ⟨y,hy⟩:=f.square f.ae f.be
 have hv:=four_dvd_of_square hp (by omega) (hy ▸ pfDvd hq)
 have hh:(q+1).factorization 2=1:=by
   have h₁:=pr2.factorization_pos_of_dvd (by omega:q+1≠0) (by omega)
   have h₂:¬2≤(q+1).factorization 2:=fun ht => by
     have:=(pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd (q+1) 2)
     omega
   omega
 have he:=(unpack (by omega:0<q+1)).symm
 rw[part,hh,pow_one] at he
 change q+1=2*3^level q*outside (q+1) at he
 obtain ⟨h₂,h₃⟩:=clean (by omega:0<q+1)
 have hj:=f.individual h
 have hl:=leDvd f.pos hj
 have hu:=f.bound
 have ht:=f.low
 have h7:outside (q+1)≠7:=by
   intro h
   rw[h] at hj
   omega
 have hc:outside (q+1)=1∨outside (q+1)=5∨outside (q+1)=11:=by omega
 refine ⟨he,hc,?_⟩
 by_contra! hz
 rw[show level q=0 by omega,pow_zero] at he
 rcases (by omega:q=9∨q=21) with rfl|rfl <;> contradiction
end Square
structure Top (m a b J:ℕ) (c:ℕ→ℕ):Prop extends Center m a b J where
 positive:∀ q∈(m+1).primeFactors,0<level q
 formula:∀ q∈(m+1).primeFactors,outside (q+1)=1→ q+1=c (level q)*3^level q
lemma Square.top (f:Square m a b J):Top m a b J (fun _ => 2):=by
 refine ⟨f.toCenter,fun _ hq => (f.reg hq).2.2,?_⟩
 intro q hq hh
 simpa only[hh,mul_one] using (f.reg hq).1
namespace Top
variable {c:ℕ→ℕ} (f:Top m a b J c)
include f
lemma even:Even (m+1).primeFactors.card:=by
 rcases parityN (m+1).primeFactors.card with h|h
 · exact h
 have he:=signed_level (s:=(m+1).primeFactors) (k:=1)
   (fun q hq => f.positive q hq)
 rw[signed,prod_neg,h.neg_one_pow,←castProd (fun q => q),f.upper_prod,
   Int.modEq_iff_dvd] at he
 have:=f.three
 omega
lemma full:signed (m+1).primeFactors ≡ 1 [ZMOD 3^b]:=by
 rw[signed,prod_neg,f.even.neg_one_pow,one_mul,←castProd (fun q => q),f.upper_prod,
   Int.modEq_iff_dvd,Nat.cast_add,castOne,show 1-((m:ℤ)+1) = -↑m by ring,dvd_neg]
 have h:3^b∣m:=by rw[f.form];exact dvd_mul_left _ _
 exact_mod_cast h
lemma two:2≤(m+1).primeFactors.card:=by
 have:=card_pos.mpr (Nat.nonempty_primeFactors.mpr
   (show 1< m+1 by have:=f.gt;omega))
 have:=evenMod.mp f.even
 omega
lemma least_lt (hq:q∈(m+1).primeFactors)
   (hmin:∀ r∈(m+1).primeFactors,level q≤level r):level q<b:=by
 have hb:=f.budget
 have hn:=f.two
 let s:=(m+1).primeFactors
 have hi:s.card*level q≤∑ r∈s,level r:=by
   simpa[s] using sum_le_sum hmin
 have he:(∑ r∈s,level r)=level q+∑ r∈s.erase q,level r:=
   (add_sum_erase _ level hq).symm
 by_contra! h
 have hlow:=mulBoth hn h
 have hclean:∀ r∈s,outside (r+1)=1:=by
   intro r hr
   by_contra hh
   have ht:=f.tight (f.upper_subset hr) hh
   unfold s at hi
   omega
 obtain ⟨r,hr⟩:=card_pos.mp (show 0<(s.erase q).card by
   have:=card_erase_add_one (show q∈s from hq)
   unfold s at *
   omega)
 have hne:=(mem_erase.mp hr).1
 have hr':=(mem_erase.mp hr).2
 have heq:level q<level r:=by
   apply lt_of_le_of_ne (hmin _ hr')
   intro heq
   have h₁:=f.formula _ hq (hclean _ hq)
   have h₂:=f.formula _ hr' (hclean _ hr')
   rw[heq] at h₁
   omega
 have hl:=single_le_sum (f:=level) (fun _ _ => nonnegN _) hr
 unfold s at he hl
 omega
end Top
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k t:ℕ} {s:Finset ℕ}
variable {c:ℕ→ℕ}
def Pattern (c:ℕ→ℕ) (s:Finset ℕ):=
 ∀ q∈s,q+1=c (level q)*3^level q∧0<level q
abbrev Plain:=Pattern (fun _ => 2)
lemma Pattern.inj (h:Pattern c s) (hp:p∈s) (hq:q∈s) (he:level p=level q):p=q:=by
 have h1:=(h p hp).1
 rw[he] at h1
 have:=(h q hq).1
 omega
structure Clash (m a b J p q k:ℕ) (c:ℕ→ℕ) (s:Finset ℕ):Prop extends Top m a b J c where
 kp:0<k
 pm:p∈(m+1).primeFactors
 qm:q∈(m+1).primeFactors
 qk:level q=k
 exceptional:outside (q+1)≠1
 pe:p+1=c k*3^k
 plain:Pattern c s
 subset:s ⊆ (m+1).primeFactors
 greater:∀ r∈s,k<level r
 parity:Even s.card
 sum_le:2*k+(∑ r∈s,level r)+2≤2*b
 eq:p*q*(∏ r∈s,r)=m+1
namespace Top
variable (f:Top m a b J c)
include f
lemma clash:∃ p q k s,Clash m a b J p q k c s:=by
 let S:=(m+1).primeFactors
 obtain ⟨r,hr,hmin⟩:=exists_min_image S level (card_pos.mp (show 0<S.card by unfold S;have:=f.two;omega))
 obtain ⟨u,hu,hne,hlev⟩:=least_twice f.full hr (f.least_lt hr hmin) hmin
 obtain ⟨p,hp,q,hq,hpq,hp1,hq1,hpk,hqk⟩:
     ∃ p∈S,∃ q∈S,q≠p∧outside (p+1)=1∧outside (q+1)≠1∧
       level p=level r∧level q=level r:=by
   by_cases h:outside (r+1)=1
   · refine ⟨r,hr,u,hu,hne,h,?_,rfl,hlev⟩
     intro h'
     have h₁:=f.formula _ hr h
     have h₂:=f.formula _ hu h'
     rw[hlev] at h₂
     omega
   exact ⟨u,hu,r,hr,hne.symm,f.unique (f.upper_subset hr) (f.upper_subset hu) h hne,h,hlev,rfl⟩
 have hq':=mem_erase.mpr ⟨hpq,hq⟩
 let s:=(S.erase p).erase q
 have hm (z:ℕ) (hz:z∈s):z∈S∧z≠p∧z≠q:=by
   obtain ⟨hzq,hz⟩:=mem_erase.mp hz
   obtain ⟨hzp,hz⟩:=mem_erase.mp hz
   exact ⟨hz,hzp,hzq⟩
 have hpl:Pattern c s:=by
   intro z hz
   obtain ⟨hz',_,hne'⟩:=hm z hz
   exact ⟨f.formula _ hz' (f.unique (f.upper_subset hq) (f.upper_subset hz') hq1 hne'),
     f.positive _ hz'⟩
 have hpe:=f.formula _ hp hp1
 rw[hpk] at hpe
 refine ⟨p,q,level r,s,f,f.positive _ hr,hp,hq,hqk,hq1,hpe,hpl,
   fun z hz => (hm z hz).1,?_,?_,?_,?_⟩
 · intro z hz
   obtain ⟨hz',hne',_⟩:=hm z hz
   have hh:=(hpl z hz).1
   by_contra! h
   rw[le_antisymm h (hmin _ hz')] at hh
   omega
 · have he:=f.even
   rw[evenMod] at he ⊢
   have h1:=card_erase_add_one hp
   have h2:=card_erase_add_one hq'
   change S.card%2=0 at he
   unfold s
   omega
 · have h:=f.tight (f.upper_subset hq) hq1
   change (∑ z∈S,level z)+2≤2*b at h
   rw[←add_sum_erase _ level hp,←add_sum_erase _ level hq',hpk,hqk] at h
   unfold s
   omega
 · have h:=f.upper_prod
   change (∏ z∈S,z)=m+1 at h
   rw[←mul_prod_erase _ (fun z => z) hp,←mul_prod_erase _ (fun z => z) hq',
     ←mul_assoc] at h
   exact h
end Top
namespace Clash
variable (f:Clash m a b J p q k c s)
include f
lemma congr:(p:ℤ)*q*signed s ≡ 1 [ZMOD 3^b]:=by
 rw[signed,prod_neg,f.parity.neg_one_pow,one_mul,←castProd (fun r => r)]
 have he:(p:ℤ)*q*↑(∏ r∈s,r)=(m:ℤ)+1:=by exact_mod_cast f.eq
 rw[he,Int.modEq_iff_dvd,show 1-((m:ℤ)+1) = -↑m by ring,dvd_neg]
 have h:3^b∣m:=by rw[f.form];exact dvd_mul_left _ _
 exact_mod_cast h
lemma room (hs:s.Nonempty):2*k+3≤b:=by
 obtain ⟨u,hu⟩:=hs
 have hc:=evenMod.mp f.parity
 have h₁:=card_erase_add_one hu
 obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(s.erase u).card)
 have hn:=(mem_erase.mp hv).1
 have hv':=(mem_erase.mp hv).2
 have hne:level v≠level u:=fun he => hn (f.plain.inj hv' hu he)
 have h₂:=f.greater _ hu
 have h₃:=f.greater _ hv'
 have h:=f.sum_le
 rw[←add_sum_erase _ level hu,←add_sum_erase _ level hv] at h
 omega
end Clash
structure Tie (m a b J p q k t:ℕ) (s:Finset ℕ):Prop
   extends Clash m a b J p q k (fun _ => 2) s where
 ae:Even a
 tv:t=5∨t=11
 qp:q.Prime
 qe:q+1=2*3^k*t
lemma Square.tie (f:Square m a b J):∃ p q k t s,Tie m a b J p q k t s:=by
 obtain ⟨p,q,k,s,h⟩:=f.top.clash
 obtain ⟨he,ht,_⟩:=f.reg h.qm
 rw[h.qk] at he
 exact ⟨p,q,k,_,s,h,f.ae,ht.resolve_left h.exceptional,pfPrime h.qm,he⟩
end NR.Six
namespace NR.Six
open Finset
variable {s:Finset ℕ} {u b:ℕ} {P C:ℤ}
lemma digit_iff (u:ℕ) (C:ℤ):
   1+C*3^u ≡ 1 [ZMOD 3^(u+1)]↔3∣C:=by
 rw[Int.modEq_iff_dvd,pow_succ,show 1-(1+C*3^u) = -(3^u*C) by ring,dvd_neg]
 exact mul_dvd_mul_iff_left (by positivity)
lemma digit_sum (hu:0<u) (C D:ℤ):
   (1+C*3^u)*(1+D*3^u) ≡ 1+(C+D)*3^u [ZMOD 3^(u+1)]:=by
 rw[Int.modEq_iff_dvd,show 1+(C+D)*3^u-(1+C*3^u)*(1+D*3^u)
   =3^(u+u)*(-C*D) by rw[pow_add];ring]
 exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega:u+1≤u+u)) _
lemma Pattern.tail {c:ℕ→ℕ} (h:Pattern c s)
   (hn:∀ i,¬(3:ℤ)∣-(c i:ℤ)) (hu:0<u) (hb:u<b)
   (hc:¬3∣C) (hp:P ≡ 1+C*3^u [ZMOD 3^(u+1)])
   (he:P*signed s ≡ 1 [ZMOD 3^b]):
   3∣C+ -(c u:ℤ)∧∃ q∈s,level q=u:=by
 have hz:¬P ≡ 1 [ZMOD 3^(u+1)]:=fun h =>
   hc ((digit_iff _ _).mp (hp.symm.trans h))
 have hlt:∃ q∈s,level q≤u:=by
   by_contra! hh
   have ht:=(signed_level (s:=s) (k:=u+1) hh).mul_left P
   rw[mul_one] at ht
   exact hz (ht.symm.trans (he.of_dvd (pow_dvd_pow _ hb)))
 obtain ⟨q,hq,hle⟩:=hlt
 obtain ⟨r,hr,hmin⟩:=exists_min_image s level ⟨q,hq⟩
 have hru:=(hmin q hq).trans hle
 have ht:signed (s.erase r) ≡ 1 [ZMOD 3^(level r+1)]:=signed_level (by
   intro p hh
   obtain ⟨hne,hp⟩:=mem_erase.mp hh
   have:=hmin _ hp
   have hne':level p≠level r:=fun e => hne (h.inj hp hr e)
   omega)
 rw[signed_erase hr] at he
 have hr':-(r:ℤ)=1+(-(c (level r):ℤ))*3^level r:=by
   have hh:(r:ℤ)+1=(c (level r):ℤ)*3^level r:=by exact_mod_cast (h r hr).1
   linarith
 have ha:P*(1+(-(c (level r):ℤ))*3^level r) ≡ 1 [ZMOD 3^(level r+1)]:=by
   rw[←hr']
   have hi:=(ht.mul_left (-(r:ℤ))).mul_left P
   rw[mul_one] at hi
   exact hi.symm.trans (he.of_dvd (pow_dvd_pow _ (by omega:level r+1≤b)))
 have hru':level r=u:=by
   by_contra! hne
   have h₁:P ≡ 1 [ZMOD 3^(level r+1)]:=by
     refine (hp.of_dvd (pow_dvd_pow _ (by omega:level r+1≤u+1))).trans ?_
     rw[Int.modEq_iff_dvd,show 1-(1+C*3^u) = -(C*3^u) by ring,dvd_neg]
     exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:level r+1≤u)) _
   have h₂:=h₁.mul_right (1+(-(c (level r):ℤ))*3^level r)
   rw[one_mul] at h₂
   exact (hn (level r)) ((digit_iff _ _).mp (h₂.symm.trans ha))
 rw[hru'] at ha
 refine ⟨?_,r,hr,hru'⟩
 have heq:=(hp.mul_right (1+(-(c u:ℤ))*3^u)).trans (digit_sum hu C (-(c u:ℤ)))
 exact (digit_iff _ _).mp (heq.symm.trans ha)
lemma Plain.tail (h:Plain s) (hu:0<u) (hb:u<b)
   (hc:¬3∣C) (hp:P ≡ 1+C*3^u [ZMOD 3^(u+1)])
   (he:P*signed s ≡ 1 [ZMOD 3^b]):
   3∣C-2∧∃ q∈s,level q=u:=by
 simpa only[castN,sub_eq_add_neg] using
   (Pattern.tail h (fun _ => by decide) hu hb hc hp he)
lemma Plain.impossible (h:Plain s) (hu:0<u) (hb:u<b)
   (hp:P ≡ 1+1*3^u [ZMOD 3^(u+1)]) (he:P*signed s ≡ 1 [ZMOD 3^b]):False:=
 (by decide:¬(3:ℤ)∣1-2) (h.tail hu hb (by decide) hp he).1
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k x:ℕ} {s:Finset ℕ}
lemma no_square_succ (hp:p.Prime) (h5:5≤p) (he:p+1=x^2):False:=by
 have hx:3≤x:=by
   by_contra! hl
   have:=powL (by omega:x≤2) 2
   omega
 have hd:p=(x-1)*(x+1):=by
   apply cancelAdd (m:=1)
   rw[he,Nat.sub_mul,one_mul]
   have:x+1≤x*(x+1):=leMulL _ (by omega)
   have hv:x*(x+1)=x^2+x:=by ring
   omega
 rcases hp.eq_one_or_self_of_dvd (x+1) (hd ▸ dvd_mul_left _ _:x+1∣p) with h|h
 · omega
 nlinarith
lemma neg_two (hp:q.Prime) (h5:5≤q) (hd:q∣2*x^2+1):
   q%8=1∨q%8=3:=by
 haveI:Fact q.Prime:=⟨hp⟩
 have hz:=(ZMod.natCast_eq_zero_iff _ q).mpr hd
 push_cast at hz
 apply (ZMod.exists_sq_eq_neg_two_iff (by omega:q≠2)).mp
 refine ⟨2*(x:ZMod q),?_⟩
 calc
   (-2:ZMod q)=2*(2*(x:ZMod q)^2+1)-2:=by rw[hz];ring
   _=_:=by ring
def alt (k:ℕ):=if Even k then 2 else 4
lemma alt_even (he:Even k):alt k=2:=by simp[alt,he]
lemma alt_odd (ho:Odd k):alt k=4:=by simp[alt,Nat.not_even_iff_odd.mpr ho]
lemma alt_unit (k:ℕ):¬(3:ℤ)∣-(alt k:ℤ):=by
 unfold alt
 split <;> decide
structure Twice (m a b J:ℕ):Prop extends Center m a b J where
 ao:Odd a
 be:Even b
namespace Twice
variable (f:Twice m a b J)
include f
lemma mixed_parity:Odd (a+b):=f.ao.add_even f.be
lemma twice_square:∃ x,m=2*x^2:=by
 obtain ⟨u,hu⟩:=f.ao
 obtain ⟨v,hv⟩:=square_of_even f.be 3
 refine ⟨2^u*v,?_⟩
 rw[f.form,hu,pow_succ,pow_mul,hv,mul_pow,pow_right_comm 2 2 u]
 ring
lemma residue (hq:q∈(m+1).primeFactors):q%8=1∨q%8=3:=by
 obtain ⟨x,hx⟩:=f.twice_square
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.upper_subset hq)
 have hd:=pfDvd hq
 rw[hx] at hd
 exact neg_two hp h5 hd
lemma options (hq:q∈(m+1).primeFactors):
   (q+1=2*3^level q*outside (q+1)∨q+1=4*3^level q*outside (q+1))∧
   0<level q:=by
 have h:=f.upper_subset hq
 obtain ⟨hp,h5,ho,_,_⟩:=f.factors h
 have h8:=f.residue hq
 have he:=(unpack (by omega:0<q+1)).symm
 have ht:part 2 (q+1)=2∨part 2 (q+1)=4:=by
   have hu:=pr2.factorization_pos_of_dvd (by omega:q+1≠0)
     (by have:=oddMod.mp ho;omega)
   have hv:¬3≤(q+1).factorization 2:=fun hl => by
     have:=(pow_dvd_pow 2 hl).trans (Nat.ordProj_dvd (q+1) 2)
     omega
   unfold part
   rcases (by omega:(q+1).factorization 2=1∨(q+1).factorization 2=2) with h|h <;>
     rw[h] <;> decide
 change q+1=part 2 (q+1)*3^level q*outside (q+1) at he
 have hu:q+1=2*3^level q*outside (q+1)∨q+1=4*3^level q*outside (q+1):=by
   rcases ht with ht|ht
   · exact Or.inl (by rwa[ht] at he)
   exact Or.inr (by rwa[ht] at he)
 refine ⟨hu,?_⟩
 by_contra! hz
 rw[show level q=0 by omega,pow_zero] at hu
 have:=f.mixed_part f.mixed_parity h
 have:q=27:=by omega
 rw[this] at hp
 contradiction
lemma ordinary (hq:q∈(m+1).primeFactors) (h:outside (q+1)=1):
   q+1=alt (level q)*3^level q:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.upper_subset hq)
 have h8:=f.residue hq
 have he:=(f.options hq).1
 rw[h,mul_one,mul_one] at he
 rcases parityN (level q) with hk|hk
 · rw[alt_even hk]
   refine he.resolve_right fun hq' => ?_
   obtain ⟨z,hz⟩:=square_of_even hk 3
   rw[hz,show 4*z^2=(2*z)^2 by ring] at hq'
   exact no_square_succ hp h5 hq'
 rw[alt_odd hk]
 refine he.resolve_left fun hq' => ?_
 obtain ⟨z,hz⟩:=hk
 have h₃:3^level q ≡ 3 [MOD 4]:=by
   rw[hz,pow_succ,pow_mul]
   simpa using ((show 3^2 ≡ 1 [MOD 4] by decide).pow z).mul_right 3
 unfold modN at h₃
 omega
lemma top:Top m a b J alt:=
 ⟨f.toCenter,fun _ hq => (f.options hq).2,fun _ hq h => f.ordinary hq h⟩
end Twice
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k:ℕ} {s:Finset ℕ}
def evenPair (k:ℕ):ℤ:=1-30*3^k+56*3^(k+k)
def oddPair (k:ℕ):ℤ:=1-18*3^k+56*3^(k+k)
lemma even_digit (hk:2≤k):
   evenPair k ≡ 1+2*3^(k+1) [ZMOD 3^(k+1+1)]:=by
 rw[Int.modEq_iff_dvd,show 1+2*3^(k+1)-evenPair k=3^(k+1+1)*4-3^(k+k)*56 by
   unfold evenPair;rw[pow_succ _ (k+1),pow_succ _ k];ring]
 exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
   (pow_dvd_pow _ (by omega:k+1+1≤k+k)) _)
lemma odd_digit (hk:3≤k):
   oddPair k ≡ 1+1*3^(k+2) [ZMOD 3^(k+2+1)]:=by
 rw[Int.modEq_iff_dvd,show 1+1*3^(k+2)-oddPair k=3^(k+2+1)-3^(k+k)*56 by
   unfold oddPair;rw[pow_succ _ (k+2),pow_add _ k 2];ring]
 exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left
   (pow_dvd_pow _ (by omega:k+2+1≤k+k)) _)
lemma odd_next (hk:4≤k):
   oddPair k*(1-4*3^(k+2)) ≡ 1+1*3^(k+3) [ZMOD 3^(k+3+1)]:=by
 rw[Int.modEq_iff_dvd,show 1+1*3^(k+3)-oddPair k*(1-4*3^(k+2)) =
      3^(k+3+1)+3^(k+k)*(2016*3^k-704) by
   unfold oddPair;rw[pow_add _ k k,pow_succ _ (k+3),pow_add _ k 3,pow_add _ k 2];ring]
 exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left
   (pow_dvd_pow _ (by omega:k+3+1≤k+k)) _)
structure Seven (m a b J p q k:ℕ) (s:Finset ℕ):Prop
   extends Clash m a b J p q k alt s where
 ao:Odd a
 be:Even b
 quotient:J=7
 qe:q+1=14*3^k∨q+1=28*3^k
lemma Twice.seven (f:Twice m a b J):∃ p q k s,Seven m a b J p q k s:=by
 obtain ⟨p,q,k,s,h⟩:=f.top.clash
 obtain ⟨hx,hj⟩:=(f.mixed_part f.mixed_parity (f.upper_subset h.qm)).resolve_left h.exceptional
 have he:=(f.options h.qm).1
 rw[h.qk,hx] at he
 exact ⟨p,q,k,s,h,f.ao,f.be,hj,by omega⟩
namespace Seven
variable (f:Seven m a b J p q k s)
include f
lemma min_lt:k<b:=by have:=f.sum_le;omega
lemma cancel {u v:ℕ} (hu:p+1=u*3^k) (hv:q+1=v*3^k):(3:ℤ)∣-↑u+ -↑v:=by
 have ht:signed s ≡ 1 [ZMOD 3^(k+1)]:=signed_level f.greater
 have h₁:=ht.mul_left ((p:ℤ)*q)
 rw[mul_one] at h₁
 have h₂:=h₁.symm.trans (f.congr.of_dvd (pow_dvd_pow _ f.min_lt))
 have hp:(p:ℤ)+1=(u:ℤ)*3^k:=by exact_mod_cast hu
 have hq:(q:ℤ)+1=(v:ℤ)*3^k:=by exact_mod_cast hv
 have he:(p:ℤ)*q=(1+(-↑u)*3^k)*(1+(-↑v)*3^k):=by
   rw[neg_mul,neg_mul,←hp,←hq]
   ring
 rw[he] at h₂
 exact (digit_iff _ _).mp ((digit_sum f.kp _ _).symm.trans h₂)
lemma odd_shape (hk:Odd k):p+1=4*3^k∧q+1=14*3^k:=by
 have hp:=f.pe
 rw[alt_odd hk] at hp
 refine ⟨hp,f.qe.resolve_right fun h => ?_⟩
 exact (by decide:¬(3:ℤ)∣-↑(4:ℕ)+ -↑(28:ℕ)) (f.cancel hp h)
lemma even_shape (hk:Even k):p+1=2*3^k∧q+1=28*3^k:=by
 have hp:=f.pe
 rw[alt_even hk] at hp
 refine ⟨hp,f.qe.resolve_left fun h => ?_⟩
 exact (by decide:¬(3:ℤ)∣-↑(2:ℕ)+ -↑(14:ℕ)) (f.cancel hp h)
lemma even_false (hk:Even k):False:=by
 obtain ⟨hp,hq⟩:=f.even_shape hk
 have hp':(p:ℤ)+1=2*3^k:=by exact_mod_cast hp
 have hq':(q:ℤ)+1=28*3^k:=by exact_mod_cast hq
 have he:=f.congr
 rw[show (p:ℤ)*q=evenPair k by
   unfold evenPair;rw[pow_add];nlinarith only[hp',hq',congrArg (fun x => x*((q:ℤ)+1)) hp',
     congrArg (fun x => (3:ℤ)^k*x) hq']] at he
 have hb:=evenMod.mp f.be
 have hke:=evenMod.mp hk
 have:=f.kp
 have:=f.min_lt
 have h:=(f.plain.tail alt_unit (by omega) (by omega) (by decide:¬(3:ℤ)∣2)
   (even_digit (by omega:2≤k)) he).1
 rw[alt_odd (hk.add_odd (by decide:Odd 1))] at h
 contradiction
lemma odd_congr (hk:Odd k):oddPair k*signed s ≡ 1 [ZMOD 3^b]:=by
 obtain ⟨hp,hq⟩:=f.odd_shape hk
 have hp':(p:ℤ)+1=4*3^k:=by exact_mod_cast hp
 have hq':(q:ℤ)+1=14*3^k:=by exact_mod_cast hq
 rw[show oddPair k=(p:ℤ)*q by
   unfold oddPair;rw[pow_add];nlinarith only[hp',hq',congrArg (fun x => x*((q:ℤ)+1)) hp',
     congrArg (fun x => (3:ℤ)^k*x) hq']]
 exact f.congr
end Seven
end NR.Six
namespace NR.Six
open Finset
variable {m a b J p q k t:ℕ} {s:Finset ℕ}
def pair (k t:ℕ):ℤ:=(2*3^k-1)*(2*3^k*t-1)
lemma pair_eleven (hk:2≤k):
   pair k 11 ≡ 1+1*3^(k+1) [ZMOD 3^(k+1+1)]:=by
 rw[Int.modEq_iff_dvd,
   show 1+1*3^(k+1)-pair k 11=3^(k+1+1)*3-3^(k+k)*44 by
     unfold pair;push_cast;rw[pow_add 3 k k,pow_succ,pow_succ];ring]
 exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
   (pow_dvd_pow _ (by omega:k+1+1≤k+k)) _)
lemma pair_five (hk:2≤k):
   pair k 5 ≡ 1+2*3^(k+1) [ZMOD 3^(k+1+1)]:=by
 rw[Int.modEq_iff_dvd,
   show 1+2*3^(k+1)-pair k 5=3^(k+1+1)*2-3^(k+k)*20 by
     unfold pair;push_cast;rw[pow_add 3 k k,pow_succ,pow_succ];ring]
 exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
   (pow_dvd_pow _ (by omega:k+1+1≤k+k)) _)
lemma third_five (hk:3≤k):
   pair k 5*(1-2*3^(k+1)) ≡ 1+1*3^(k+2) [ZMOD 3^(k+2+1)]:=by
 rw[Int.modEq_iff_dvd,
   show 1+1*3^(k+2)-pair k 5*(1-2*3^(k+1)) =
     3^(k+2+1)+3^(k+k)*(120*3^k-92) by
     unfold pair;push_cast;rw[pow_add 3 k k,pow_succ _ (k+2),pow_add _ k 2,pow_succ];ring]
 exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega:k+2+1≤k+k)) _)
namespace Tie
variable (f:Tie m a b J p q k t s)
include f
lemma eq_pair:(p:ℤ)*q=pair k t:=by
 have h₁:(p:ℤ)+1=2*3^k:=by exact_mod_cast f.pe
 have h₂:(q:ℤ)+1=2*3^k*t:=by exact_mod_cast f.qe
 unfold pair
 rw[←h₂,←h₁]
 ring
lemma only_pair:s = ∅:=by
 by_contra hs'
 have hs:=nonempty_iff_ne_empty.mpr hs'
 have hb:=f.room hs
 have he:=f.congr
 rw[f.eq_pair] at he
 have hk:=f.kp
 have hl:2≤k:=by
   by_contra! h
   have h1:k=1:=by omega
   rw[h1] at he
   rcases f.tv with h5|h11
   · rw[h5] at he
     exact Plain.impossible f.plain (u:=2) (by decide) (by omega) (by decide) he
   have hq:=f.qe
   rw[h1,h11] at hq
   have:q=65:=by omega
   have hp:=f.qp
   rw[this] at hp
   contradiction
 rcases f.tv with h5|h11
 · rw[h5] at he
   obtain ⟨_,r,hr,hrk⟩:=Plain.tail f.plain (by omega) (by omega)
     (by decide:¬(3:ℤ)∣2) (pair_five hl) he
   have hr':-(r:ℤ)=1-2*3^(k+1):=by
     have hh:=(f.plain r hr).1
     rw[hrk] at hh
     have hh':(r:ℤ)+1=2*3^(k+1):=by exact_mod_cast hh
     omega
   rw[signed_erase hr,hr',←mul_assoc] at he
   have hh:Plain (s.erase r):=fun _ hz => f.plain _ (mem_erase.mp hz).2
   by_cases h2:k=2
   · rw[h2] at he
     exact hh.impossible (u:=6) (by decide) (by omega) (by decide +kernel) he
   exact hh.impossible (by omega) (by omega) (third_five (by omega:3≤k)) he
 rw[h11] at he
 exact Plain.impossible f.plain (by omega) (by omega) (pair_eleven hl) he
end Tie
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k t:ℕ} {s:Finset ℕ}
lemma even_mod (ha:Even a):2^a ≡ 1 [MOD 3]:=by
 obtain ⟨u,hu⟩:=ha
 rw[hu,←two_mul,pow_mul]
 simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow u
lemma boundary (h:6*sigma (side 144)=J*144^2):False:=by
 rw[side_eq,sigma_mul (by decide),show 144-1=11*13 by decide,
   show 144+1=5*29 by decide,sigma_mul (by decide),sigma_mul (by decide),
   sigma_prime (by decide:prN 11),sigma_prime (by decide:prN 13),
   sigma_prime pr5,sigma_prime (by decide:prN 29)] at h
 omega
namespace Tie
variable (f:Tie m a b J p q k t s)
include f
lemma impossible:False:=by
 have he:=f.eq
 rw[f.only_pair,prod_empty,mul_one] at he
 have hp:=f.pe
 have hq:=f.qe
 have hk:=f.kp
 by_cases h1:k=1
 · rw[h1] at hp hq
   rcases f.tv with h5|h11
   · rw[h5] at hq
     have hm:m=144:=by
       rw[show p=5 by omega,show q=29 by omega] at he
       omega
     exact boundary (hm ▸ f.sum)
   rw[h11] at hq
   have hqp:=f.qp
   rw[show q=65 by omega] at hqp
   contradiction
 have hb:k+1≤b:=by have:=f.sum_le;omega
 obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hb
 let c:=(t+1)/6
 have hc:t+1=6*c:=by unfold c;rcases f.tv with h|h <;> omega
 have hx:2^a*3^z+4*c=4*t*3^(k-1):=by
   apply cancelL (by positivity:0<3^(k+1))
   have h3:3^(k+1)*3^(k-1)=3^k*3^k:=by
     rw[←pow_add,←pow_add,show k+1+(k-1)=k+k by omega]
   have hm:=f.form
   rw[hz,pow_add] at hm
   have h4:3^(k+1)=3^k*3:=pow_succ 3 k
   nlinarith only[he,hm,congrArg (fun x => x*(q+1)) hp,
     congrArg (fun x => 2*3^k*x) hq,hp,hq,congrArg (fun x => 2*3^k*x) hc,
     congrArg (fun x => x*(4*t)) h3,congrArg (fun x => x*(4*c)) h4]
 have h3:=dvd_pow_self 3 (by omega:k-1≠0)
 have hz0:z=0:=by
   by_contra! hn
   have hl:=dvd_mul_of_dvd_right (dvd_pow_self 3 hn) (2^a)
   have hr:=dvd_mul_of_dvd_right h3 (4*t)
   rcases f.tv with h|h <;> omega
 rw[hz0,pow_zero,mul_one] at hx
 rcases f.tv with h|h
 · rw[h] at hx
   have hr:=even_mod f.ae
   unfold modN at hr
   omega
 rw[h] at hx
 have hodd:=oddMod.mp (show Odd (3^(k-1)) from (by decide:Odd 3).pow)
 have hbig:=Nat.one_le_pow (k-1) 3 (by decide)
 have ha:3≤a:=by
   by_contra! hle
   have:=powR (by decide:0<2) (show a≤2 by omega)
   omega
 have:=(pow_dvd_pow 2 ha)
 omega
end Tie
lemma no_square (f:Center m a b J) (ha:Even a) (hb:Even b):False:=by
 have hs:Square m a b J:=⟨f,ha,hb⟩
 obtain ⟨p,q,k,t,s,h⟩:=hs.tie
 exact h.impossible
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k:ℕ} {s:Finset ℕ}
lemma Center.selected (f:Center m a b J) (hs:s ⊆ (side m).primeFactors):
   6*(∏ q∈s,(q+1))≤J*((∏ q∈s,q)+1):=by
 let t:=(side m).primeFactors \ s
 have hp:1≤∏ q∈t,q:=
   prod_pos (fun _ hq => (pfPrime (mem_sdiff.mp hq).1).pos)
 have hi:=prod_le_prod (s:=t) (f:=fun q => q) (g:=fun q => q+1)
   (fun _ _ => nonnegN _) (fun _ _ => Nat.le_succ _)
 have he:=f.sum
 have hv:m^2=(∏ q∈(side m).primeFactors,q)+1:=by rw[f.prod,exact_side f.gt]
 rw[hv] at he
 rw[← f.amount,←prod_sdiff hs,←prod_sdiff hs] at he
 change 6*((∏ q∈t,(q+1))*∏ q∈s,(q+1))=J*((∏ q∈t,q)*(∏ q∈s,q)+1) at he
 apply Nat.le_of_mul_le_mul_left _ hp
 nlinarith only[he,mulR (∏ q∈s,(q+1)) hi,mulL J hp]
lemma Center.le_three (f:Center m a b J) (h:3^k∣m):k≤b:=by
 have hm:=f.gt
 have hv:=(pr3.pow_dvd_iff_le_factorization (by omega:m≠0)).mp h
 rw[f.form,facMul (by positivity) (by positivity),Finsupp.add_apply,
   facZero (show ¬3∣2^a from
     fun h => (by decide:¬3∣2) (pr3.dvd_of_dvd_pow h)),
   Nat.factorization_pow_self pr3,zero_add] at hv
 exact hv
namespace Seven
variable (f:Seven m a b J p q k s)
include f
lemma one (hk:k=1):False:=by
 have ho:Odd k:=by rw[hk];decide
 obtain ⟨hp,hq⟩:=f.odd_shape ho
 rw[hk] at hp hq
 have h11:p=11:=by omega
 have h41:q=41:=by omega
 rcases s.eq_empty_or_nonempty with hs|hs
 · have he:=f.eq
   rw[hs,prod_empty,h11,h41] at he
   have h5:5∣2^a*3^b:=by rw[←f.form];omega
   rcases pr5.dvd_mul.mp h5 with h|h <;>
     have:=pr5.dvd_of_dvd_pow h <;> omega
 have hb:=f.room hs
 have he:=f.odd_congr ho
 rw[hk] at he
 obtain ⟨_,r,hr,hrk⟩:=f.plain.tail alt_unit (u:=2) (by decide) (by omega)
   (by decide:¬(3:ℤ)∣2) (by decide +kernel) he
 have hr':=(f.plain r hr).1
 rw[hrk,show alt 2=2 by decide] at hr'
 have h17:r=17:=by omega
 have hsub:({11,41,17}:Finset ℕ) ⊆ (m+1).primeFactors:=by
   rw[insert_subset_iff,insert_subset_iff,singleton_subset_iff,←h11,←h41,←h17]
   exact ⟨f.pm,f.qm,f.subset hr⟩
 have hl:=f.selected (hsub.trans f.upper_subset)
 rw[f.quotient] at hl
 contradiction
lemma deep (hk:Odd k) (hl:3≤k):k+2<b:=by
 rcases s.eq_empty_or_nonempty with hs|hs
 · have he:=f.eq
   rw[hs,prod_empty,mul_one] at he
   obtain ⟨hp,hq⟩:=f.odd_shape hk
   have h1:m+18*3^k=56*(3^k*3^k):=by
     nlinarith only[he,hp,hq,congrArg (fun x => x*(q+1)) hp,
       congrArg (fun x => 3^k*x) hq]
   have hd:3^(k+2)∣m:=by
     have h₂:3^(k+2)∣18*3^k:=by
       rw[pow_add,mul_comm 18]
       exact Nat.mul_dvd_mul_left _ (by decide)
     have h₃:3^(k+2)∣m+18*3^k:=by
       rw[h1,←pow_add]
       exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:k+2≤k+k)) _
     exact (Nat.dvd_add_iff_left h₂).mpr h₃
   have:=f.le_three hd
   have:=oddMod.mp hk
   have:=evenMod.mp f.be
   omega
 have:=f.room hs
 omega
lemma impossible:False:=by
 rcases parityN k with hk|hk
 · exact f.even_false hk
 have h1:k≠1:=fun h => f.one h
 have h3:k≠3:=by
   intro h
   have he:=(f.odd_shape hk).2
   rw[h] at he
   have hp:=pfPrime f.qm
   rw[show q=377 by omega] at hp
   exact (by decide +kernel:¬prN 377) hp
 have:=oddMod.mp hk
 have hl:5≤k:=by omega
 have he:=f.odd_congr hk
 obtain ⟨_,r,hr,hrk⟩:=f.plain.tail alt_unit (by omega) (f.deep hk (by omega))
   (by decide:¬(3:ℤ)∣1) (odd_digit (by omega)) he
 have hb:=f.room ⟨r,hr⟩
 have hr':-(r:ℤ)=1-4*3^(k+2):=by
   have hh:=(f.plain r hr).1
   rw[hrk,alt_odd (hk.add_even (by decide:Even 2))] at hh
   have hh':(r:ℤ)+1=4*3^(k+2):=by exact_mod_cast hh
   omega
 rw[signed_erase hr,hr',←mul_assoc] at he
 have hh:Pattern alt (s.erase r):=fun _ hz => f.plain _ (mem_erase.mp hz).2
 have hd:=(hh.tail alt_unit (by omega) (by omega) (by decide:¬(3:ℤ)∣1)
   (odd_next (by omega:4≤k)) he).1
 rw[alt_even (hk.add_odd (by decide:Odd 3))] at hd
 contradiction
end Seven
lemma no_even_three (f:Center m a b J) (hb:Even b):False:=by
 rcases parityN a with ha|ha
 · exact no_square f ha hb
 have ht:Twice m a b J:=⟨f,ha,hb⟩
 obtain ⟨p,q,k,s,h⟩:=ht.seven
 exact h.impossible
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k x:ℕ} {s:Finset ℕ}
def index (q:ℕ):=(q+1).factorization 2
lemma three_residue (hp:q.Prime) (h5:5≤q) (hd:q∣3*x^2+1):
   3∣q-1:=by
 haveI:Fact q.Prime:=⟨hp⟩
 let z:ZMod q:=(3*x-1)/2
 have hz:=(ZMod.natCast_eq_zero_iff _ q).mpr hd
 push_cast at hz
 have h2:(2:ZMod q)≠0:=by
   have h:=(ZMod.natCast_eq_zero_iff 2 q).not.mpr
     (show ¬q∣2 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
   simpa using h
 have h3:(3:ZMod q)≠0:=by
   have h:=(ZMod.natCast_eq_zero_iff 3 q).not.mpr
     (show ¬q∣3 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
   simpa using h
 have he:z^2+z+1=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 h2)
   calc
     _=3*(3*(x:ZMod q)^2+1):=by
       dsimp [z]
       field_simp
       ring
     _=_:=by rw[hz];ring
 have hzero:z≠0:=by intro h;rw[h] at he;simp at he
 have hone:z≠1:=by
   intro h
   rw[h] at he
   exact h3 ((show (3:ZMod q)=1^2+1+1 by ring).trans he)
 have hpow:z^3=1:=by
   calc
     _=(z-1)*(z^2+z+1)+1:=by ring
     _=1:=by rw[he];ring
 have h₃:=ZMod.orderOf_dvd_card_sub_one hzero
 rwa[orderOf_eq_prime hpow hone] at h₃
lemma Center.twos (f:Center m a b J):m.factorization 2=a:=by
 rw[f.form,facMul (by positivity) (by positivity),Finsupp.add_apply,
   facZero (show ¬2∣3^b from
     fun h => (by decide:¬2∣3) (pr2.dvd_of_dvd_pow h)),
   Nat.factorization_pow_self pr2,add_zero]
lemma Center.twopow (f:Center m a b J):2^k∣m↔k≤a:=by
 rw[pr2.pow_dvd_iff_le_factorization (by have:=f.gt;omega:m≠0),f.twos]
lemma Center.indices (f:Center m a b J):
   1+(∑ q∈(m-1).primeFactors,index q)+(∑ q∈(m+1).primeFactors,index q) =
   J.factorization 2+2*a:=by
 have hm:=f.gt
 have he:=congrArg (fun x => Nat.factorization x 2) f.sum
 have hcop:(m-1).Coprime (m+1):=by
   obtain ⟨n,hn⟩:=f.two
   rw[hn]
   exact neighbors_coprime (by omega)
 rw[facMul (by decide) (sigma_pos (side_pos hm)).ne',
   facMul f.pos.ne' (by positivity),Finsupp.add_apply,Finsupp.add_apply,
   Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,f.twos,← f.amount,
   Nat.factorization_prod_apply (fun _ _ => by omega),side_eq,
   Nat.primeFactors_mul (by omega) (by omega),sum_union hcop.disjoint_primeFactors,
   show (6:ℕ).factorization 2=1 by decide +kernel,← add_assoc] at he
 exact he
lemma Center.seven_bound (f:Center m a b J) (hj:J=7):
   (∑ q∈(m+1).primeFactors,index q)<2*a:=by
 have h:=f.indices
 rw[hj,facZero (by decide:¬2∣7)] at h
 omega
structure Triple (m a b J:ℕ):Prop extends Center m a b J where
 ae:Even a
 bo:Odd b
namespace Triple
variable (f:Triple m a b J)
include f
lemma three_square:∃ x,m=3*x^2:=by
 obtain ⟨u,hu⟩:=f.bo
 obtain ⟨v,hv⟩:=square_of_even f.ae 2
 refine ⟨3^u*v,?_⟩
 rw[f.form,hu,pow_succ,pow_mul,hv,mul_pow,pow_right_comm 3 2 u]
 ring
lemma formula (hq:q∈(m+1).primeFactors):
   q+1=2^index q*outside (q+1)∧Odd (index q)∧
   (outside (q+1)=1∨outside (q+1)=7∧J=7):=by
 have h:=f.upper_subset hq
 obtain ⟨hp,h5,_,_,_⟩:=f.factors h
 obtain ⟨x,hx⟩:=f.three_square
 have hd:=pfDvd hq
 rw[hx] at hd
 have h3:=three_residue hp h5 hd
 have he:=(unpack (by omega:0<q+1)).symm
 rw[part,part,facZero (by omega:¬3∣q+1),pow_zero,mul_one] at he
 change q+1=2^index q*outside (q+1) at he
 have ht:=f.mixed_part (f.ae.add_odd f.bo) h
 refine ⟨he,?_,ht⟩
 by_contra! hn
 have hh:=even_mod (Nat.not_odd_iff_even.mp hn)
 unfold modN at hh
 rcases ht with h|⟨h,_⟩ <;> rw[h] at he <;> omega
lemma high (hq:q∈(m+1).primeFactors) (h:q≠13):3≤ index q:=by
 have h5:=(f.factors (f.upper_subset hq)).2.1
 obtain ⟨he,ho,ht⟩:=f.formula hq
 have:=oddMod.mp ho
 by_contra! hl
 rw[show index q=1 by omega,pow_one] at he
 omega
end Triple
end NR.Six
namespace NR.Six
open Prefix
variable {m a b J p q r z d:ℕ}
lemma Center.hit (f:Center m a b J) (hq:q∈(side m).primeFactors):
   (4:ZMod q)^a*9^b=1:=by
 have hm:m^2 ≡ 1 [MOD q]:=by
   rw[←exact_side f.gt]
   exact Nat.add_modEq_right_iff.mpr (pfDvd hq)
 rw[f.form,mul_pow,pow_right_comm,pow_right_comm 3] at hm
 change 4^a*9^b ≡ 1 [MOD q] at hm
 simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr hm
lemma Center.no_shared (f:Center m a b J) (hr:r∈(side m).primeFactors)
   (ha:r∣a) (hb:r∣b):False:=by
 have hp:=pfPrime hr
 haveI:Fact r.Prime:=⟨hp⟩
 obtain ⟨i,hi⟩:=ha
 obtain ⟨j,hj⟩:=hb
 let x:=(2^i*3^j)^2
 have he:m^2=x^r:=by
   rw[f.form,hi,hj,mul_comm r i,mul_comm r j,pow_mul,pow_mul,←mul_pow,pow_right_comm]
 have hx:1<x:=by
   by_contra! h
   have hu:=powL h r
   have:=f.gt
   rw[one_pow,←he] at hu
   nlinarith
 have h1:x ≡ 1 [MOD r]:=by
   have h:x^r ≡ 1 [MOD r]:=by
     rw[← he,←exact_side f.gt]
     exact Nat.add_modEq_right_iff.mpr (pfDvd hr)
   apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
   simpa only[castPow,ZMod.pow_card] using (ZMod.natCast_eq_natCast_iff _ _ r).mpr h
 have h₂:r∣block x (r-1):=by
   have h:=block_at_one h1 (r-1)
   rw[subAdd hp.pos] at h
   exact modZero.mp (h.trans (dvd_refl r).modEq_zero_nat)
 have h₁:r∣x-1:=(modSub hx.le).mp h1.symm
 apply Nat.squarefree_iff_prime_squarefree.mp f.squarefree r hp
 rw[side,he]
 simpa only[subAdd hp.pos] using
   (show r*r∣x^(r-1+1)-1 by
     rw[←block_identity hx.le,addSub]
     exact Nat.mul_dvd_mul h₁ h₂)
namespace Projection
lemma relation (hp:p.Prime) (hr:r.Prime)
   (hm:(4:ZMod p)^a*9^b=1)
   (h₀:((4:ZMod p)^d)^r=1) (h₁:(4:ZMod p)^d≠1)
   (h₂:((4:ZMod p)^z*9)^d=1):a ≡ z*b [MOD r]:=by
 haveI:Fact p.Prime:=⟨hp⟩
 haveI:Fact r.Prime:=⟨hr⟩
 let x:=(4:ZMod p)^d
 have hi:IsOfFinOrder x:=isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr.pos,h₀⟩
 have ht:orderOf x=r:=orderOf_eq_prime h₀ h₁
 have ha:=congrArg (fun y:ZMod p => y^d) hm
 have hb:=congrArg (fun y:ZMod p => y^b) h₂
 rw[mul_pow,pow_right_comm,pow_right_comm (9:ZMod p) b,one_pow] at ha
 rw[mul_pow,pow_right_comm (4:ZMod p) z,mul_pow,←pow_mul,one_pow] at hb
 have hn:((9:ZMod p)^d)^b≠0:=by intro he;rw[he,mul_zero] at ha;exact zero_ne_one ha
 rw[←ht,← hi.pow_eq_pow_iff_modEq]
 exact mul_right_cancel₀ hn (ha.trans hb.symm)
lemma test (hr:r.Prime) (ha:a ≡ z*b [MOD r]) (hb:¬ r∣b)
   (hm:(4:ZMod q)^a*9^b=1)
   (h₀:((4:ZMod q)^d)^r=1) (h₁:((9:ZMod q)^d)^r=1):
   ((4:ZMod q)^z*9)^d=1:=by
 let x:=(4:ZMod q)^d
 have hi:IsOfFinOrder x:=isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr.pos,h₀⟩
 have hh:x^a=x^(z*b):=hi.pow_eq_pow_iff_modEq.mpr (ha.of_dvd (orderOf_dvd_of_pow_eq_one h₀))
 have he:=congrArg (fun y:ZMod q => y^d) hm
 rw[mul_pow,pow_right_comm,pow_right_comm (9:ZMod q) b,one_pow] at he
 rw[mul_pow,pow_right_comm (4:ZMod q) z]
 change x^z*(9:ZMod q)^d=1
 apply orderOf_eq_one_iff.mp
 apply ((hr.coprime_iff_not_dvd.mpr hb).of_dvd_left _).eq_one_of_dvd
 · apply orderOf_dvd_of_pow_eq_one
   rw[mul_pow,←pow_mul,←hh]
   exact he
 apply orderOf_dvd_of_pow_eq_one
 rw[mul_pow,pow_right_comm,h₁,show x^r=1 from h₀,one_pow,one_mul]
end Projection
end NR.Six
namespace NR.Six
open Prefix Finset
variable {m a b J q:ℕ}
structure BothOdd (m a b J:ℕ):Prop extends Center m a b J where
 ao:Odd a
 bo:Odd b
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma six_square:∃ x,m=6*x^2:=by
 obtain ⟨u,hu⟩:=f.ao
 obtain ⟨v,hv⟩:=f.bo
 refine ⟨2^u*3^v,?_⟩
 rw[f.form,hu,hv,pow_succ,pow_succ 3,pow_mul,pow_mul,mul_pow,
   pow_right_comm 2 2 u,pow_right_comm 3 2 v]
 ring
lemma lower_mersenne (hq:q∈(m-1).primeFactors)
   (h3:3∣q-1) (ho:outside (q+1)=1):False:=by
 obtain ⟨hp,h5,hod,_,_⟩:=f.factors (f.lower_subset hq)
 haveI:Fact q.Prime:=⟨hp⟩
 obtain ⟨i,j,he⟩:=regular_clean ho hod
 have hj:j=0:=by
   by_contra h
   have h₀:3∣q+1:=he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 h) _
   omega
 rw[hj,pow_zero,mul_one] at he
 have h8:q%8=7:=by
   have hi:3≤ i+1:=by
     by_contra! h
     have:=powR (by decide:0<2) (show i+1≤2 by omega)
     omega
   have h₀:8∣q+1:=he ▸ pow_dvd_pow 2 hi
   omega
 have h₂:=(ZMod.exists_sq_eq_two_iff (by omega:q≠2)).mpr (Or.inr h8)
 have hd:(m:ZMod q)=1:=by
   have h:m ≡ 1 [MOD q]:=
     ((modSub (by have:=f.gt;omega:1≤ m)).mpr
       (pfDvd hq)).symm
   simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr h
 obtain ⟨x,hx⟩:=f.six_square
 rw[hx] at hd
 push_cast at hd
 have hs:IsSquare (3:ZMod q):=by
   have h:(3:ZMod q)=2*(3*(x:ZMod q))^2:=by
     calc
       _=3*(6*(x:ZMod q)^2):=by rw[hd,mul_one]
       _=_:=by ring
   rw[h]
   exact h₂.mul (IsSquare.sq _)
 have hn:=(ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega:q%4=3)
   (by decide:3%4=3) (by omega)).mp (by simpa using hs)
 apply hn
 have hq3:q ≡ 1 [MOD 3]:=((modSub (by omega:1≤q)).mpr h3).symm
 rw[(ZMod.natCast_eq_natCast_iff _ _ 3).mpr hq3,castOne]
 exact ⟨1,by simp⟩
lemma cube_obstruction (ha:3∣a) (hb:3∣b):
   ∃ q∈(side m).primeFactors,outside (q+1)≠1∧
     ∃ T:ℕ,q=T^2+T+1:=by
 obtain ⟨u,hu⟩:=ha
 obtain ⟨v,hv⟩:=hb
 let T:=2^u*3^v
 have ht:1<T:=by
   have h:1<2^u:=Nat.one_lt_pow (by have:=f.ap;omega) (by decide)
   exact h.trans_le (leMulR _ (by positivity))
 have hm:m=T^3:=by
   rw[f.form,hu,hv,mul_comm 3 u,mul_comm 3 v,pow_mul,pow_mul,←mul_pow]
 let D:=block T 2
 have he:D=T^2+T+1:=by simp[D,block,sum_range_succ];ring
 have hd:D∣m-1:=by rw[hm,←block_identity ht.le 2,addSub];exact dvd_mul_left _ _
 have hs:D.primeFactors ⊆ (m-1).primeFactors:=
   pfMono hd (by have:=f.gt;omega)
 have hq (q) (hq:q∈D.primeFactors):outside (q+1)≠1:=by
   apply f.lower_mersenne (hs hq)
   have hp:=pfPrime hq
   by_contra hn
   have h1:=block_order_one ht hp (pr3.coprime_iff_not_dvd.mpr hn)
     (e:=2) (pfDvd hq)
   have h₂:=block_at_one ((modSub ht.le).mpr h1).symm 2
   have h₃:=modZero.mp (h₂.symm.trans (pfDvd hq).modEq_zero_nat)
   have:=leDvd (by decide:0<2+1) h₃
   have:=(f.factors (f.lower_subset (hs hq))).2.1
   omega
 obtain ⟨q,hp,hdiv⟩:=Nat.exists_prime_and_dvd (show D≠1 by omega)
 have hmem:=memPF.mpr ⟨hp,hdiv,show D≠0 by omega⟩
 have hset:D.primeFactors={q}:=by
   ext r
   rw[mem_singleton]
   refine ⟨fun hr => ?_,fun h => h.symm ▸ hmem⟩
   by_contra hn
   exact hq r hr (f.unique (f.lower_subset (hs hmem)) (f.lower_subset (hs hr)) (hq q hmem) hn)
 have hprod:=f.sub_prod (hd.trans (show m-1∣side m by rw[side_eq];exact dvd_mul_right _ _))
 rw[hset,prod_singleton] at hprod
 exact ⟨q,f.lower_subset (hs hmem),hq q hmem,T,hprod.trans he⟩
lemma no_cube (hj:J=10) (ha:3∣a) (hb:3∣b):False:=by
 obtain ⟨q,hmem,hne,T,he⟩:=f.cube_obstruction ha hb
 have hd':=f.individual hmem
 rw[hj] at hd'
 have h5:=outside_ge (by omega:0<q+1) hne
 have h₅:5∣q+1:=by
   have h:5∣outside (q+1):=by
     have:=leDvd (by decide:0<10) hd'
     interval_cases outside (q+1) <;> first | decide | contradiction
   exact h.trans outside_dvd
 rw[he] at h₅
 have hmod:T^2+T+1+1 ≡ (T%5)^2+T%5+1+1 [MOD 5]:=
   ((((Nat.mod_modEq T 5).symm.pow 2).add (Nat.mod_modEq T 5).symm).add_right 1).add_right 1
 have h₆:=modZero.mp (hmod.symm.trans h₅.modEq_zero_nat)
 exact (by decide:∀ i:Fin 5,¬5∣i.val^2+i.val+1+1) ⟨T%5,Nat.mod_lt _ (by decide)⟩ h₆
end BothOdd
end NR.Six
namespace NR.Six
open Prefix
variable {m a b J r p q z d:ℕ}
namespace Projection
def power (q x:ℕ):ℕ→ℕ→ℕ
 | 0,n => x^n%q
 | h+1,n =>
   let t:=power q x h (n/2)
   (t^2*x^(n%2))%q
lemma power_eq (q x h n:ℕ):(power q x h n:ZMod q)=(x:ZMod q)^n:=by
 induction h generalizing n with
 | zero => simp[power]
 | succ h ih =>
   rw[power,ZMod.natCast_mod,castMul,castPow,ih,castPow,←pow_mul,←pow_add,
     Nat.div_add_mod']
def rejects (r z q:ℕ):Bool:=
 let d:=(q-1)/(2*r)
 power q (4^z*9) 29 d != 1
lemma pass (hq:q.Prime) (h5:5≤q) (hr:r.Prime)
   (ha:a ≡ z*b [MOD r]) (hb:¬ r∣b) (hm:(4:ZMod q)^a*9^b=1)
   (hd:2*r∣q-1):rejects r z q=false:=by
 haveI:Fact q.Prime:=⟨hq⟩
 let d:=(q-1)/(2*r)
 have he:2*(d*r)=q-1:=by
   rw[mul_left_comm]
   exact Nat.div_mul_cancel hd
 have hp (x:ℕ) (hl:0<x) (hu:x<q):(((x:ZMod q)^2)^d)^r=1:=by
   rw[←pow_mul,←pow_mul,he]
   exact ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff _ _).not.mpr
     (Nat.not_dvd_of_pos_of_lt hl hu))
 have h₀:((4:ZMod q)^d)^r=1:=by simpa[show (2:ZMod q)^2=4 by norm_num] using hp 2 (by decide) (by omega)
 have h₁:((9:ZMod q)^d)^r=1:=by simpa[show (3:ZMod q)^2=9 by norm_num] using hp 3 (by decide) (by omega)
 have hz:(power q (4^z*9) 29 d:ZMod q)=1:=by
   rw[power_eq,castMul,castPow,castN,castN]
   exact test hr ha hb hm h₀ h₁
 have hn:power q (4^z*9) 29 d<q:=by rw[power];exact Nat.mod_lt _ hq.pos
 have hs:=(ZMod.natCast_eq_natCast_iff _ 1 q).mp (by simpa using hz)
 rw[modN,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hq.one_lt] at hs
 simp[rejects,d] at hs ⊢
 exact hs
end Projection
structure Row (a b r z:ℕ):Prop where
 prime:r.Prime
 rel:a ≡ z*b [MOD r]
 unit:¬ r∣b
lemma Row.allows (h:Row a b r z) (f:Center m a b J)
   (hq:q∈(side m).primeFactors) (hd:2*r∣q-1):
   Projection.rejects r z q=false:=
 Projection.pass (f.factors hq).1 (f.factors hq).2.1 h.prime h.rel h.unit (f.hit hq) hd
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma row3 (hj:J=10) (hp:7∈(side m).primeFactors):Row a b 3 1:=by
 have h:=Projection.relation (z:=1) (d:=1) (by decide:prN 7)
   pr3 (f.hit hp) (by decide) (by decide) (by decide)
 refine ⟨pr3,h,fun hb => f.no_cube hj ?_ hb⟩
 exact modZero.mp (h.trans (dvd_mul_of_dvd_right hb 1).modEq_zero_nat)
lemma row5 (hr:5∈(side m).primeFactors) (hp:11∈(side m).primeFactors):
   Row a b 5 2:=by
 have h:=Projection.relation (z:=2) (d:=1) (by decide:prN 11)
   pr5 (f.hit hp) (by decide) (by decide) (by decide)
 refine ⟨pr5,h,fun hb => f.no_shared hr ?_ hb⟩
 exact modZero.mp (h.trans (dvd_mul_of_dvd_right hb 2).modEq_zero_nat)
lemma row7 (hr:7∈(side m).primeFactors) (hp:29∈(side m).primeFactors):
   Row a b 7 2:=by
 have h:=Projection.relation (z:=2) (d:=2) (by decide:prN 29)
   (by decide:prN 7) (f.hit hp) (by decide) (by decide) (by decide)
 refine ⟨by decide,h,fun hb => f.no_shared hr ?_ hb⟩
 exact modZero.mp (h.trans (dvd_mul_of_dvd_right hb 2).modEq_zero_nat)
lemma row11 (hr:11∈(side m).primeFactors) (hp:23∈(side m).primeFactors):
   Row a b 11 3:=by
 have h:=Projection.relation (z:=3) (d:=1) (by decide:prN 23)
   (by decide:prN 11) (f.hit hp) (by decide) (by decide) (by decide)
 refine ⟨by decide,h,fun hb => f.no_shared hr ?_ hb⟩
 exact modZero.mp (h.trans (dvd_mul_of_dvd_right hb 3).modEq_zero_nat)
end BothOdd
end NR.Six
namespace NR.Six.OddGrid
open Finset
variable {s:Finset ℕ} {L:ℕ}
lemma spaced (hL:0<L) (hs:∀ x∈s,L≤x)
   (hg:∀ x∈s,∀ y∈s,x<y→3*x≤y):
   2*(L:ℚ)*(∑ x∈s,(1:ℚ)/x)≤3:=by
 induction s using Finset.strongInductionOn generalizing L with
 | _ s ih =>
   rcases s.eq_empty_or_nonempty with h|h
   · simp[h]
   let a:=s.min' h
   have ha:a∈s:=min'_mem _ _
   have hal:=hs _ ha
   have hp:0<a:=hL.trans_le hal
   have hg' (y) (hy:y∈s.erase a):3*a≤y:=by
     obtain ⟨hn,hy⟩:=mem_erase.mp hy
     exact hg _ ha _ hy (lt_of_le_of_ne (min'_le _ _ hy) (Ne.symm hn))
   have hr:=ih _ (erase_ssubset ha) (by positivity:0<3*a) hg'
     (fun x hx y hy => hg x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
   have hi:2*(a:ℚ)*(1/(a:ℚ))=2:=by field_simp
   have hn:0≤∑ x∈s,(1:ℚ)/x:=sum_nonneg fun _ _ => by positivity
   refine le_trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hal) (by norm_num:(0:ℚ)≤2)) hn) ?_
   rw[← add_sum_erase _ _ ha,mul_add,hi]
   push_cast at hr
   linarith
lemma powers (hL:0<L) (hs:∀ x∈s,L≤x∧∃ j:ℕ,x=2*3^j):
   2*(L:ℚ)*(∑ x∈s,(1:ℚ)/x)≤3:=by
 apply spaced hL (fun x hx => (hs x hx).1)
 intro x hx y hy h
 obtain ⟨i,rfl⟩:=(hs x hx).2
 obtain ⟨j,rfl⟩:=(hs y hy).2
 have hi:i+1≤j:=(powLt (by decide:1<3)).mp (by omega)
 have:=powR (by decide:0<3) hi
 rw[pow_succ] at this
 omega
lemma scaled (h:ℕ) (hs:∀ x∈s,regular x∧2^h≤x):
   2*(2:ℚ)^h*(∑ x∈s,(1:ℚ)/x)≤3*((h:ℚ)+1):=by
 induction h generalizing s with
 | zero =>
   have:=grid s (fun _ hx => (hs _ hx).1)
   norm_num at this ⊢
   linarith
 | succ h ih =>
   classical
   let P (x:ℕ):=∃ j:ℕ,x=2*3^j
   let u:=s.filter P
   let v:=s.filter (fun x => ¬P x)
   have hu:=powers (s:=u) (L:=2^(h+1)) (by positivity) (by
     intro x hx
     obtain ⟨hx,hp⟩:=mem_filter.mp hx
     exact ⟨(hs x hx).2,hp⟩)
   have hv (x) (hx:x∈v):regular (x/2)∧2^h≤x/2∧2*(x/2)=x:=by
     obtain ⟨hx,hn⟩:=mem_filter.mp hx
     obtain ⟨⟨i,j,he⟩,hl⟩:=hs x hx
     cases i with
     | zero => exact (hn ⟨j,he⟩).elim
     | succ i =>
       rw[pow_succ' 2 (i+1),mul_assoc] at he
       rw[pow_succ] at hl
       exact ⟨⟨i,j,by omega⟩,by omega,by omega⟩
   have hh:=ih (s:=v.image (fun x:ℕ => x/2:ℕ→ℕ)) (by
     intro x hx
     obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
     exact ⟨(hv y hy).1,(hv y hy).2.1⟩)
   have hi:Set.InjOn (fun x:ℕ => x/2) ↑v:=by
     intro x hx y hy he
     exact (hv x hx).2.2.symm.trans ((congrArg (2 * ·) he).trans (hv y hy).2.2)
   have hs':(∑ x∈v.image (fun x:ℕ => x/2:ℕ→ℕ),(1:ℚ)/x)=2*∑ x∈v,(1:ℚ)/x:=by
     rw[sum_image hi,mul_sum]
     apply sum_congr rfl
     intro x hx
     have he:2*((x/2:ℕ):ℚ)=x:=by exact_mod_cast (hv x hx).2.2
     rw[←he]
     simp[one_div]
     ring
   have ht:(∑ x∈u,(1:ℚ)/x)+(∑ x∈v,(1:ℚ)/x)=∑ x∈s,(1:ℚ)/x:=
     sum_filter_add_sum_filter_not _ _ _
   rw[hs'] at hh
   rw[←ht]
   push_cast at hu ⊢
   rw[pow_succ] at hu ⊢
   linarith
def limit:ℕ:=2^28
lemma bound (hs:∀ q∈s,regular (q+1)∧limit<q+1):
   5999999*(∏ q∈s,(q+1))≤6000000*(∏ q∈s,q):=by
 have h:=scaled 28 (s:=s.image (·+1)) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   exact ⟨(hs q hq).1,(hs q hq).2.le⟩)
 rw[sum_image (by intro a _ b _ he;exact cancelAdd he)] at h
 have ht:(∑ q∈s,(1:ℚ)/↑(q+1:ℕ))≤1/6000000:=by norm_num at h ⊢;linarith
 have hu:=mul_le_mul_of_nonneg_left ht (castPos (α:=ℚ) (∏ q∈s,(q+1:ℕ)))
 apply (Nat.cast_le (α:=ℚ)).mp
 rw[castMul,castMul,castN,castN]
 linarith only[hu,loss s]
end NR.Six.OddGrid
namespace NR.Six.OddGrid
def catalog:List ℕ:=
 [5,7,11,17,23,31,47,53,71,
 107,127,191,383,431,647,863,971,1151,
 2591,4373,6143,6911,8191,8747,13121,15551,23327,
 27647,62207,73727,131071,139967,165887,294911,314927,442367,
 472391,497663,524287,786431,995327,1062881,2519423,10616831,17915903,
 18874367,25509167,30233087,57395627,63700991,95551487,169869311,204073343,214990847]
def trial:List ℕ:=
 [3,5,7,11,13,17,19,23,29,
 31,37,43,47,53,59,61,71,73,
 79,101,103,107,113,131,137,163,167,
 191,197,313,379,421,431,439,523,839,
 1063,1151,1187,1223,1367,1823,1933,2591,5009,
 6563,9239]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
lemma complete {q:ℕ} (hp:q.Prime) (h5:5≤q)
   (hr:regular (q+1)) (hl:q+1≤limit):q∈catalog:=by
 obtain ⟨i,j,he⟩:=hr
 have h₁:=leMulR (2^(i+1)) (by positivity:0<3^j)
 have h₂:=leMulL (3^j) (by positivity:0<2^(i+1))
 unfold limit at hl
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^29)
 have hj:=(powLt (by decide:1<3)).mp (by omega:3^j<3^18)
 have checked:∀ u:Fin 28,∀ v:Fin 18,let p:=2^(u.val+1)*3^v.val-1;
     5≤p→ p+1≤limit→ p∈catalog∨∃ d∈trial,1<d∧d<p∧d∣p:=by decide +kernel
 have h:=checked ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 rcases h h5 hl with hh|⟨d,_,hd,hle,hdiv⟩
 · exact hh
 rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h <;> omega
end NR.Six.OddGrid
namespace NR.Six.OddGrid
open Finset
variable {J u v x y c d q:ℕ} {s t:Finset ℕ} {l:List ℕ}
def mass (l:List ℕ):=(l.map (·+1)).prod
def R (s:Finset ℕ):=∏ q∈s,q
def A (s:Finset ℕ):=∏ q∈s,(q+1)
lemma le_amount (s:Finset ℕ):R s≤A s:=
 prod_le_prod (fun _ _ => nonnegN _) (fun _ _ => Nat.le_succ _)
lemma positive (hs:∀ q∈s,0<q):0<R s:=prod_pos hs
lemma A_erase (h:q∈s):(q+1)*A (s.erase q)=A s:=
 mul_prod_erase _ (fun i => i+1) h
lemma R_erase (h:q∈s):q*R (s.erase q)=R s:=
 mul_prod_erase _ (fun i => i) h
lemma envelope (hs:∀ q∈s,q∈l):A s*l.prod≤ mass l*R s:=by
 induction l generalizing s with
 | nil =>
   have he:s=∅:=eq_empty_iff_forall_notMem.mpr (fun _ h => by simpa using hs _ h)
   simp[he,A,R,mass]
 | cons p l ih =>
   rw[List.prod_cons,show mass (p::l)=(p+1)*mass l by simp[mass]]
   by_cases hp:p∈s
   · have h:=ih (s:=s.erase p) (fun q hq =>
       (List.mem_cons.mp (hs _ (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1)
     rw[←A_erase hp,←R_erase hp]
     nlinarith only[mulL ((p+1)*p) h]
   have h:=ih (s:=s) (fun q hq =>
     (List.mem_cons.mp (hs _ hq)).resolve_left (by rintro rfl;exact hp hq))
   nlinarith only[mulL p h,nonnegN (mass l*R s)]
structure Fits (J u v:ℕ) (s:Finset ℕ):Prop where
 pos:∀ q∈s,0<q
 low:5999999*J*v*R s<6000000*u*A s
 high:u*A s≤J*(v*R s+1)
lemma fits (hs:∀ q∈s,0<q) (ht:∀ q∈t,regular (q+1)∧limit<q+1)
   (hj:0<J) (he:u*A s*A t=J*(v*R s*R t+1)):Fits J u v s:=by
 have hp:0<R t:=positive (fun _ hq => lt_of_lt_of_le (by decide:0<limit)
   (Nat.le_of_lt_succ (ht _ hq).2))
 have hh:5999999*A t≤6000000*R t:=bound ht
 refine ⟨hs,?_,?_⟩
 · apply Nat.lt_of_mul_lt_mul_right (a:=R t)
   nlinarith only[mulL (u*A s) hh,he,hj]
 apply Nat.le_of_mul_le_mul_right _ hp
 nlinarith only[mulL (u*A s) (le_amount t),he,
   leMulR J hp]
namespace Fits
variable (f:Fits J u v s)
include f
lemma cap (hs:∀ q∈s,q∈l) (hl:0<l.prod):
   5999999*J*v*l.prod<6000000*u*mass l:=by
 apply Nat.lt_of_mul_lt_mul_right (a:=R s)
 nlinarith only[ltMulR f.low hl,mulL (6000000*u) (envelope hs)]
lemma scaled_cap (hs:∀ q∈s,q∈l) (hl:0<l.prod)
   (hub:u*d≤c*v) (hd:0<d) (hJ:x≤J):
   5999999*x*d*l.prod<6000000*c*mass l:=by
 apply Nat.lt_of_mul_lt_mul_right (a:=v)
 nlinarith only[ltMulR (f.cap hs hl) hd,
   mulR (6000000*mass l) hub,
   mulR (5999999*v*d*l.prod) hJ]
lemma prefix_bound:u≤J*(v+1):=by
 apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
 nlinarith only[f.high,mulL u (le_amount s),leMulR J (positive f.pos)]
lemma take (h:q∈s):Fits J (u*(q+1)) (v*q) (s.erase q):=by
 refine ⟨fun _ hp => f.pos _ (mem_of_mem_erase hp),?_,?_⟩
 · rw[←mul_assoc,mul_assoc _ q,R_erase h,←mul_assoc,mul_assoc _ (q+1),A_erase h]
   exact f.low
 rw[mul_assoc,mul_assoc v,A_erase h,R_erase h]
 exact f.high
end Fits
def possible (J u v:ℕ):List ℕ→ Bool
 | [] => decide (5999999*J*v<6000000*u∧u≤J*(v+1))
 | q::l =>
   if 6000000*u*mass (q::l)≤5999999*J*v*(q::l).prod∨J*(v+1)<u
   then false
   else possible J (u*(q+1)) (v*q) l || possible J u v l
lemma Fits.possible_true (f:Fits J u v s) (hs:∀ q∈s,q∈l)
   (hl:0<l.prod):possible J u v l=true:=by
 induction l generalizing s u v with
 | nil =>
   have h:=f.cap hs hl
   simpa[possible,mass] using And.intro h f.prefix_bound
 | cons p l ih =>
   rw[possible,if_neg (not_or.mpr ⟨(f.cap hs hl).not_ge,f.prefix_bound.not_gt⟩),
     Bool.or_eq_true]
   have hp:0<l.prod:=posL (by rwa[List.prod_cons] at hl:0<p*l.prod)
   by_cases hx:p∈s
   · exact Or.inl (ih (f.take hx) (fun q hq =>
       (List.mem_cons.mp (hs _ (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1) hp)
   exact Or.inr (ih f (fun q hq =>
     (List.mem_cons.mp (hs _ hq)).resolve_left (by rintro rfl;exact hx hq)) hp)
end NR.Six.OddGrid
namespace NR.Six.OddGrid
open Prefix
variable {m a b J q r z:ℕ}
def ok (r z q:ℕ):Bool:=
 if 2*r∣q-1 then !(Projection.rejects r z q) else true
lemma eligible (f:Center m a b J) (h:Row a b r z) (hq:q∈(side m).primeFactors):
   ok r z q=true:=by
 unfold ok
 split
 · rename_i hd
   rw[h.allows f hq hd];rfl
 rfl
def keep (q:ℕ):=q != 17
def first (q:ℕ):=keep q && ok 3 1 q && ok 5 2 q
def next (q:ℕ):=first q && ok 11 3 q
def list59:List ℕ:=
 [5,7,11,23,47,53,107,383,431,647,863,4373,6143,8747,13121,23327,
  27647,62207,73727,139967,165887,314927,442367,995327,2519423,17915903,
  18874367,25509167,30233087,57395627,95551487,214990847]
def list29:List ℕ:=
 [5,7,11,23,47,53,107,383,431,647,863,4373,6143,8747,13121,23327,
  27647,62207,73727,139967,314927,442367,995327,2519423,17915903,
  25509167,30233087,57395627,95551487]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma keep59:∀ q∈catalog,next q=true→ q∈list59:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma keep29:∀ q∈list59,ok 7 2 q=true→ q∈list29:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma stop59:possible 10 (6*(59+1)) 59 list59=false:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma stop29:possible 10 (6*(29+1)) 29 list29=false:=by decide +kernel
end NR.Six.OddGrid
namespace NR.Six
open Finset Prefix OddGrid
variable {m a b J q r u v:ℕ} {s:Finset ℕ}
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma has_five:5∈(side m).primeFactors:=by
 have h₁:4^a*9^b ≡ 1 [MOD 5]:=by
   obtain ⟨i,hi⟩:=f.ao
   obtain ⟨j,hj⟩:=f.bo
   rw[hi,hj,pow_succ,pow_succ 9,pow_mul,pow_mul]
   have h:=(((show 4^2 ≡ 1 [MOD 5] by decide).pow i).mul_right 4).mul
     (((show 9^2 ≡ 1 [MOD 5] by decide).pow j).mul_right 9)
   rw[one_pow,one_pow,one_mul,one_mul] at h
   exact h.trans (by decide)
 refine memPF.mpr ⟨pr5,?_,(side_pos f.gt).ne'⟩
 rw[side,←modSub (by have:=f.gt;nlinarith:1≤ m^2),f.form,
   mul_pow,pow_right_comm,pow_right_comm 3]
 exact h₁.symm
lemma no_sign {d:ℕ} (hq:q∈(side m).primeFactors) (h4:(4:ZMod q)^d=1)
   (h9:(9:ZMod q)^d= -1) (hne:(-1:ZMod q)≠1):False:=by
 have h:=congrArg (fun y:ZMod q => y^d) (f.hit hq)
 rw[mul_pow,pow_right_comm,pow_right_comm (9:ZMod q) b,h4,h9,one_pow,one_mul,one_pow,
   f.bo.neg_one_pow] at h
 exact hne h
lemma misses (hq:q∈(side m).primeFactors):keep q=true:=by
 simp only[keep,bne_iff_ne]
 rintro rfl
 exact f.no_sign (d:=4) hq (by decide) (by decide) (by decide)
lemma misses89:89∉(side m).primeFactors:=by
 intro hq
 exact f.no_sign (d:=22) hq (by decide) (by decide) (by decide)
lemma eight:8≤J:=by
 have ht:=f.has_five
 have hv:=f.prod
 have he:=f.sum
 rw[←f.amount,←mul_prod_erase _ (fun q => q+1) ht] at he
 rw[←mul_prod_erase _ (fun q => q) ht] at hv
 have h:=le_amount ((side m).primeFactors.erase 5)
 unfold R A at h
 have:6≤ m:=by have:=f.two;have:=f.three;have:=f.gt;omega
 have:=powL this 2
 have:=exact_side f.gt
 by_contra! hn
 have:=mulR (m^2) (show J≤7 by omega)
 by_cases hl:36< m^2
 · omega
 have hm:m=6:=by nlinarith
 have hs:=f.selected (s:={5,7}) (by rw[hm];decide +kernel)
 rw[prod_pair (by decide:5≠(7:ℕ)),prod_pair (by decide:5≠(7:ℕ))] at hs
 omega
end BothOdd
namespace OddGrid
structure Part (m J u v:ℕ) (s:Finset ℕ):Prop where
 sub:s ⊆ (side m).primeFactors
 known:∀ q∈s,q∈catalog
 ratio:Fits J u v s
lemma split (f:Center m a b J) (hs:s ⊆ (side m).primeFactors)
   (hr:∀ q∈s,regular (q+1)) (he:u*A s=J*(v*R s+1)):
   ∃ t,Part m J u v t:=by
 let t:=s.filter (fun q => q+1≤limit)
 let w:=s.filter (fun q => ¬q+1≤limit)
 have ht:t ⊆ s:=filter_subset _ _
 have hv:R t*R w=R s:=prod_filter_mul_prod_filter_not _ _ _
 have hu:A t*A w=A s:=prod_filter_mul_prod_filter_not _ _ _
 refine ⟨t,ht.trans hs,fun q hq => complete (f.factors (hs (ht hq))).1
   (f.factors (hs (ht hq))).2.1 (hr _ (ht hq)) (mem_filter.mp hq).2,?_⟩
 apply fits (t:=w) (fun _ hq => (pfPrime (hs (ht hq))).pos)
   (fun _ hq => ⟨hr _ (mem_filter.mp hq).1,lt_of_not_ge (mem_filter.mp hq).2⟩) f.pos
 rwa[mul_assoc,mul_assoc v,hu,hv]
lemma decompose (f:Center m a b J):
   (∃ t,Part m J 6 1 t)∨
   (∃ q∈(side m).primeFactors,¬ regular (q+1)∧∃ t,Part m J (6*(q+1)) q t):=by
 have h:6*A (side m).primeFactors=J*(R (side m).primeFactors+1):=by
   rw[A,R,f.amount,f.prod,exact_side f.gt,f.sum]
 by_cases hr:∀ q∈(side m).primeFactors,regular (q+1)
 · exact Or.inl (split f (Subset.refl _) hr (by rw[one_mul];exact h))
 push Not at hr
 obtain ⟨q,hq,hno⟩:=hr
 have hn:outside (q+1)≠1:=fun ho => hno (regular_clean ho (f.factors hq).2.2.1)
 refine Or.inr ⟨q,hq,hno,split f (erase_subset q _) ?_ ?_⟩
 · intro r hr
   obtain ⟨hne,hr⟩:=mem_erase.mp hr
   exact regular_clean (f.unique hq hr hn hne) (f.factors hr).2.2.1
 rw[mul_assoc,A_erase hq,R_erase hq,h]
end OddGrid
end NR.Six
namespace NR.Six
open Prefix Finset
namespace OddGrid
variable {u v m a b J p q r k:ℕ} {s:Finset ℕ}
def tooSmall (l:List ℕ) (c d k:ℕ):Prop:=
 0<l.prod∧0<d∧6000000*c*mass l≤5999999*k*d*l.prod
instance (l:List ℕ) (c d k:ℕ):Decidable (tooSmall l c d k):=by
 unfold tooSmall
 infer_instance
lemma Part.excludes (h:Part m J u v s) (F:ℕ→ Bool)
   (hs:∀ q∈s,F q=true) (c d k:ℕ)
   (hc:u*d≤c*v) (hk:k≤J) (hb:tooSmall (catalog.filter F) c d k):False:=
 hb.2.2.not_gt (h.ratio.scaled_cap
   (fun _ hq => List.mem_filter.mpr ⟨h.known _ hq,hs _ hq⟩) hb.1 hc hb.2.1 hk)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma plain (f:BothOdd m a b J) (h:Part m J 6 1 s) (hj:10≤J):False:=by
 have h₇:7∈(side m).primeFactors:=by
   by_contra hn
   exact h.excludes (fun q => keep q && q != 7) (fun q hq =>
     by simp[f.misses (h.sub hq),show q≠7 by rintro rfl;exact hn (h.sub hq)])
     6 1 10 (by decide) hj (by decide +kernel)
 have he:J=10:=by
   by_contra hn
   exact h.excludes keep (fun q hq => f.misses (h.sub hq)) 6 1 11
     (by decide) (by omega) (by decide +kernel)
 have h₃:=f.row3 he h₇
 have h₁₁:11∈(side m).primeFactors:=by
   by_contra hn
   exact h.excludes (fun q => keep q && ok 3 1 q && q != 11) (fun q hq => by
     simp[f.misses (h.sub hq),eligible f.toCenter h₃ (h.sub hq),
       show q≠11 by rintro rfl;exact hn (h.sub hq)])
     6 1 10 (by decide) hj (by decide +kernel)
 have h₅:=f.row5 f.has_five h₁₁
 exact h.excludes first (fun q hq => by
   simp[first,f.misses (h.sub hq),eligible f.toCenter h₃ (h.sub hq),
     eligible f.toCenter h₅ (h.sub hq)]) 6 1 10 (by decide) hj (by decide +kernel)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma exceptional_size (f:BothOdd m a b J) (hp:p∈(side m).primeFactors)
   (hn:¬regular (p+1)) (hj:11≤J):43≤p:=by
 have h₀:=f.individual hp
 have h₁:=outside_ge (by omega:0<p+1) (show outside (p+1)≠1 from
   fun h => hn (regular_clean h (f.factors hp).2.2.1))
 have h₂:=f.bound
 have h₃:=(f.factors hp).1
 by_contra! he
 have hc:∀ j:Fin 13,∀ t:Fin 43,11≤j.val→ t.val.Prime→
     5≤outside (t.val+1)→ outside (t.val+1)∣j.val→ False:=by decide +kernel
 exact hc ⟨J,by omega⟩ ⟨p,he⟩ hj h₃ h₁ h₀
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma force (f:BothOdd m a b J) (hp:p∈(side m).primeFactors)
   (hn:¬regular (p+1)) (hj:10≤J) (h:Part m J (6*(p+1)) p s):
   J=10∧7∈(side m).primeFactors∧11∈(side m).primeFactors∧
   23∈(side m).primeFactors∧(p=29∨p=59):=by
 have he:J=10:=by
   by_contra hh
   have h43:=exceptional_size f hp hn (by omega)
   exact h.excludes keep (fun q hq => f.misses (h.sub hq)) (6*44) 43 11
     (by omega) (by omega) (by decide +kernel)
 have h19:=f.large_exception hj hp hn
 have h₇:7∈(side m).primeFactors:=by
   by_contra hh
   exact h.excludes (fun q => keep q && q != 7) (fun q hq =>
     by simp[f.misses (h.sub hq),show q≠7 by rintro rfl;exact hh (h.sub hq)])
     (6*20) 19 10 (by omega) hj (by decide +kernel)
 have h₃:=f.row3 he h₇
 have h₁₁:11∈(side m).primeFactors:=by
   by_contra hh
   exact h.excludes (fun q => keep q && ok 3 1 q && q != 11) (fun q hq => by
     simp[f.misses (h.sub hq),eligible f.toCenter h₃ (h.sub hq),
       show q≠11 by rintro rfl;exact hh (h.sub hq)])
     (6*20) 19 10 (by omega) hj (by decide +kernel)
 have h₅:=f.row5 f.has_five h₁₁
 have hf (q) (hq:q∈(side m).primeFactors):first q=true:=by
   simp[first,f.misses hq,eligible f.toCenter h₃ hq,eligible f.toCenter h₅ hq]
 have h125:p<125:=by
   by_contra! hh
   exact h.excludes first (fun q hq => hf _ (h.sub hq)) (6*126) 125 10
     (by omega) hj (by decide +kernel)
 have h₀:=f.individual hp
 rw[he] at h₀
 have h₁:=outside_ge (by omega:0<p+1) (show outside (p+1)≠1 from
   fun h => hn (regular_clean h (f.factors hp).2.2.1))
 have hc:∀ t:Fin 125,t.val.Prime→ t.val≠89→5≤outside (t.val+1)→ outside (t.val+1)∣10→
     first t.val=true→ t.val=29∨t.val=59:=by decide +kernel
 have hpair:p=29∨p=59:=hc ⟨p,h125⟩ (f.factors hp).1
   (by rintro rfl;exact f.misses89 hp) h₁ h₀ (hf p hp)
 refine ⟨he,h₇,h₁₁,?_,hpair⟩
 by_contra hh
 exact h.excludes (fun q => first q && q != 23) (fun q hq => by
   simp[hf _ (h.sub hq),show q≠23 by rintro rfl;exact hh (h.sub hq)])
   (6*30) 29 10 (by omega) hj (by decide +kernel)
end OddGrid
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k:ℕ} {s:Finset ℕ}
lemma signed_index (h:∀ q∈s,k≤ index q):signed s ≡ 1 [ZMOD 2^k]:=by
 induction s using Finset.induction_on with
 | empty => rw[signed,prod_empty]
 | @insert q s hq ih =>
   rw[signed,prod_insert hq]
   have hd:(2:ℤ)^k∣1 - -(q:ℤ):=by
     have hd:=(pow_dvd_pow 2 (h q (mem_insert_self q s))).trans (Nat.ordProj_dvd _ _)
     rw[sub_neg_eq_add,add_comm]
     exact_mod_cast hd
   simpa only[one_mul,signed] using (Int.modEq_iff_dvd.mpr hd).mul
     (ih (fun _ hr => h _ (mem_insert_of_mem hr)))
lemma index_twice (hs:signed s ≡ 1 [ZMOD 2^(k+1)]) (hq:q∈s) (he:index q=k)
   (hmin:∀ r∈s,k≤ index r):
   ∃ r∈s,r≠q∧index r=k:=by
 subst k
 by_contra h
 push Not at h
 have ht:=signed_index (s:=s.erase q) (k:=index q+1) (by
   intro r hr
   obtain ⟨hne,hr⟩:=mem_erase.mp hr
   have:=h r hr hne
   have:=hmin r hr
   omega)
 rw[signed_erase hq] at hs
 have hu:=ht.mul_left (-(q:ℤ))
 rw[mul_one] at hu
 have he:=hu.symm.trans hs
 rw[Int.modEq_iff_dvd,sub_neg_eq_add,add_comm (1:ℤ)] at he
 have hd:2^(index q+1)∣q+1:=by exact_mod_cast he
 exact (Nat.lt_irrefl (index q)) ((pr2.pow_dvd_iff_le_factorization
   (by omega:q+1≠0)).mp hd)
lemma Center.signed_iff (f:Center m a b J) (he:Even (m+1).primeFactors.card):
   signed (m+1).primeFactors ≡ 1 [ZMOD 2^k]↔k≤a:=by
 rw[signed,prod_neg,he.neg_one_pow,one_mul,←castProd (fun r => r),f.upper_prod,
   Int.modEq_iff_dvd,Nat.cast_add,castOne,show 1-((m:ℤ)+1) = -↑m by ring,dvd_neg,←f.twopow]
 norm_cast
namespace Triple
variable (f:Triple m a b J)
include f
lemma four:4∣m:=f.twopow.mpr (by
 have:=evenMod.mp f.ae
 have:=f.ap
 omega:2≤a)
lemma small (h13:13∈(m+1).primeFactors):m=12:=by
 let s:=(m+1).primeFactors.erase 13
 have hq (q:ℕ) (hq:q∈s):3≤ index q:=
   f.high (mem_erase.mp hq).2 (mem_erase.mp hq).1
 have hh:=signed_index hq
 have he:=f.upper_prod
 rw[← mul_prod_erase _ (fun r => r) h13] at he
 change 13*(∏ r∈s,r)=m+1 at he
 have he':13*↑(∏ r∈s,r)=(m:ℤ)+1:=by exact_mod_cast he
 have h8:¬8∣m:=by
   rw[signed,prod_neg,←castProd (fun r => r)] at hh
   rcases parityN s.card with ho|ho
   · rw[ho.neg_one_pow,one_mul,Int.modEq_iff_dvd] at hh
     omega
   rw[ho.neg_one_pow,Int.modEq_iff_dvd] at hh
   omega
 have hj:=(f.mixed_part (f.ae.add_odd f.bo) (f.upper_subset h13)).resolve_left
   (by decide +kernel:outside (13+1)≠1)
 have ha:a<3:=lt_of_not_ge fun h => h8 (f.twopow.mpr h)
 have hb:=f.seven_bound hj.2
 rw[←add_sum_erase _ index h13,show index 13=1 by decide +kernel] at hb
 rcases s.eq_empty_or_nonempty with h|⟨q,h⟩
 · rw[h,prod_empty] at he
   omega
 have hi:=single_le_sum (f:=index) (fun _ _ => nonnegN _) h
 have:=hq _ h
 unfold s at hi
 omega
lemma parity (h13:13∉(m+1).primeFactors):Even (m+1).primeFactors.card:=by
 rcases parityN (m+1).primeFactors.card with h|h
 · exact h
 have ht:=signed_index (s:=(m+1).primeFactors) (k:=3)
   (fun q hq => f.high hq (fun e => h13 (e ▸ hq)))
 rw[signed,prod_neg,h.neg_one_pow,←castProd (fun r => r),f.upper_prod,
   Int.modEq_iff_dvd] at ht
 have:=f.four
 omega
lemma repeat_index (h13:13∉(m+1).primeFactors):
   ∃ p∈(m+1).primeFactors,∃ q∈(m+1).primeFactors,
     q≠p∧index p=index q∧outside (p+1)=1∧outside (q+1)=7∧J=7∧
     ∀ r∈(m+1).primeFactors,index p≤ index r:=by
 let S:=(m+1).primeFactors
 obtain ⟨r,hr,hmin⟩:=exists_min_image S index (Nat.nonempty_primeFactors.mpr
   (show 1< m+1 by have:=f.gt;omega))
 have hx:=(f.signed_iff (k:=index r) (f.parity h13)).mp (signed_index hmin)
 have hy:=oddMod.mp (f.formula hr).2.1
 have ha:=evenMod.mp f.ae
 obtain ⟨u,hu,hne,hindex⟩:=index_twice
   ((f.signed_iff (f.parity h13)).mpr (by omega:index r+1≤a)) hr rfl hmin
 obtain ⟨her,_,htr⟩:=f.formula hr
 obtain ⟨heu,_,htu⟩:=f.formula hu
 rcases htr with h|⟨h,hj⟩
 · refine ⟨r,hr,u,hu,hne,hindex.symm,h,?_,?_,hmin⟩ <;>
     rcases htu with h'|⟨h',hj⟩
   · rw[h',hindex] at heu;rw[h] at her;omega
   · exact h'
   · rw[h',hindex] at heu;rw[h] at her;omega
   exact hj
 have h1:=f.unique (f.upper_subset hr) (f.upper_subset hu) (by omega) hne
 exact ⟨u,hu,r,hr,hne.symm,hindex,h1,h,hj,by rw[hindex];exact hmin⟩
end Triple
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k r:ℕ} {s:Finset ℕ}
structure Binary (m a b J p q k:ℕ) (s:Finset ℕ):Prop extends Triple m a b J where
 hj:J=7
 ko:Odd k
 k5:5≤k
 pe:p+1=2^k
 qe:q+1=2^k*7
 positive:∀ r∈s,k< index r∧Odd (index r)∧r+1=2^index r
 total:2*k+(∑ r∈s,index r)<2*a
 even:Even s.card
 eq:p*q*(∏ r∈s,r)=m+1
lemma Triple.binary (f:Triple m a b J) (hn:13∉(m+1).primeFactors):
   ∃ p q k s,Binary m a b J p q k s:=by
 let S:=(m+1).primeFactors
 obtain ⟨p,hp,q,hq,hne,hk,h₁,h₇,hj,hmin⟩:=f.repeat_index hn
 obtain ⟨hpe,ho,_⟩:=f.formula hp
 obtain ⟨hqe,_,_⟩:=f.formula hq
 rw[h₁,mul_one] at hpe
 rw[h₇,←hk] at hqe
 have hq':=mem_erase.mpr ⟨hne,hq⟩
 let s:=(S.erase p).erase q
 have h3:=f.high hp (fun e => hn (e ▸ hp))
 refine ⟨p,q,index p,s,f,hj,ho,?_,hpe,hqe,?_,?_,?_,?_⟩
 · have hodd:=oddMod.mp ho
   by_contra! h
   rw[show index p=3 by omega] at hqe
   have hqp:=pfPrime hq
   rw[show q=55 by omega] at hqp
   exact (by decide +kernel:¬prN 55) hqp
 · intro r hr
   obtain ⟨hrq,hr⟩:=mem_erase.mp hr
   obtain ⟨hrp,hr⟩:=mem_erase.mp hr
   have hr1:=f.unique (f.upper_subset hq) (f.upper_subset hr) (by omega) hrq
   obtain ⟨he,hro,_⟩:=f.formula hr
   rw[hr1,mul_one] at he
   refine ⟨lt_of_le_of_ne (hmin r hr) (fun h => ?_),hro,he⟩
   rw[← h] at he
   omega
 · have h:=f.seven_bound hj
   rw[←add_sum_erase _ index hp,←add_sum_erase _ index hq',←hk] at h
   unfold s S
   omega
 · have he:=f.parity hn
   rw[evenMod] at he ⊢
   have:=card_erase_add_one hp
   have:=card_erase_add_one hq'
   unfold s S
   omega
 · have h:=f.upper_prod
   rw[←mul_prod_erase _ (fun z => z) hp,←mul_prod_erase _ (fun z => z) hq',
     ←mul_assoc] at h
   exact h
namespace Binary
variable (f:Binary m a b J p q k s)
include f
lemma product:(p:ℤ)*q=1-2^(k+3)+7*2^(k+k):=by
 have hp:(p:ℤ)+1=2^k:=by exact_mod_cast f.pe
 have hq:(q:ℤ)+1=2^k*7:=by exact_mod_cast f.qe
 rw[pow_add,pow_add]
 nlinarith only[hp,hq,congrArg (fun x => x*((q:ℤ)+1)) hp,
   congrArg (fun x => (2:ℤ)^k*x) hq]
lemma digit:(p:ℤ)*q ≡ 1 [ZMOD 2^(k+3)]∧¬ (p:ℤ)*q ≡ 1 [ZMOD 2^(k+4)]:=by
 have h5:=f.k5
 have hd:=dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (by omega:k+4≤k+k)) 7
 have he:(p:ℤ)*q ≡ 1-2^(k+3) [ZMOD 2^(k+4)]:=by
   rw[f.product,Int.modEq_iff_dvd,sub_add_cancel_left,dvd_neg]
   exact hd
 constructor
 · apply (he.of_dvd (pow_dvd_pow _ (by omega:k+3≤k+4))).trans
   rw[Int.modEq_iff_dvd,sub_sub_cancel]
 intro h
 have h':=he.symm.trans h
 rw[Int.modEq_iff_dvd,sub_sub_cancel,show k+4=k+3+1 by omega,pow_succ] at h'
 have hn:¬(2:ℤ)∣1:=by decide
 exact hn ((mul_dvd_mul_iff_left (by positivity:(2:ℤ)^(k+3)≠0)).mp (by simpa using h'))
lemma full:(p:ℤ)*q*signed s=(m:ℤ)+1:=by
 rw[signed,prod_neg,f.even.neg_one_pow,one_mul,←castProd (fun r => r)]
 exact_mod_cast f.eq
lemma none:s=∅:=by
 by_contra hn
 obtain ⟨r,hr,hmin⟩:=exists_min_image s index (nonempty_iff_ne_empty.mpr hn)
 obtain ⟨hrk,hro,hre⟩:=f.positive r hr
 have h5:=f.k5
 have hs:=f.total
 have hi:=single_le_sum (f:=index) (fun _ _ => nonnegN _) hr
 have hro':=oddMod.mp hro
 have hko:=oddMod.mp f.ko
 have ha:k+4≤a:=by omega
 have hh:(p:ℤ)*q*signed s ≡ 1 [ZMOD 2^(k+4)]:=by
   rw[f.full,Int.modEq_iff_dvd,show 1-((m:ℤ)+1) = -↑m by ring,dvd_neg]
   exact_mod_cast f.twopow.mpr ha
 by_cases h:k+4≤ index r
 · have ht:=(signed_index (s:=s) (k:=k+4) (fun u hu => h.trans (hmin u hu))).mul_left
     ((p:ℤ)*q)
   rw[mul_one] at ht
   exact f.digit.2 (ht.symm.trans hh)
 have ht:=f.digit.1.mul_right (signed s)
 rw[one_mul] at ht
 have he:=ht.symm.trans (hh.of_dvd (pow_dvd_pow _ (by omega:k+3≤k+4)))
 obtain ⟨u,hu,hne,heq⟩:=index_twice
   (he.of_dvd (pow_dvd_pow _ (by omega:index r+1≤k+3))) hr rfl hmin
 have he':=(f.positive u hu).2.2
 rw[heq] at he'
 omega
end Binary
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J p q k:ℕ} {s:Finset ℕ}
namespace Binary
variable (f:Binary m a b J p q k s)
include f
lemma exact_two:a=k+3:=by
 have h:∀ i:ℕ,(p:ℤ)*q ≡ 1 [ZMOD 2^i]↔i≤a:=by
   intro i
   have he:=f.full
   rw[f.none,signed,prod_empty,mul_one] at he
   rw[he,Int.modEq_iff_dvd,show 1-((m:ℤ)+1) = -↑m by ring,dvd_neg,←f.twopow]
   norm_cast
 have:=(h _).mp f.digit.1
 have:=mt (h _).mpr f.digit.2
 omega
lemma last:m=6912:=by
 have he:=f.eq
 rw[f.none,prod_empty,mul_one] at he
 have hp:=f.pe
 have hq:=f.qe
 have hm:=f.form
 rw[f.exact_two,pow_add] at hm
 have h₁:8*(3^b+1)=7*2^k:=by
   apply cancelL (by positivity:0<2^k)
   nlinarith only[hp,hq,hm,he,congrArg (fun x => x*(q+1)) hp,
     congrArg (fun x => 2^k*x) hq]
 have h₂:3^b ≡ 3 [MOD 8]:=by
   obtain ⟨u,hu⟩:=f.bo
   rw[hu,pow_succ,pow_mul]
   simpa using ((show 3^2 ≡ 1 [MOD 8] by decide).pow u).mul_right 3
 unfold modN at h₂
 have h₃:k<6:=by
   by_contra! h
   have hd:=pow_dvd_pow 2 h
   omega
 have h5:=f.k5
 rw[show k=5 by omega] at hp hq
 rw[show p=31 by omega,show q=223 by omega] at he
 omega
lemma impossible:False:=by
 have h:=f.sum
 rw[f.last,f.hj,side_eq,sigma_mul (by decide +kernel),
   show 6912-1=6911 by decide,show 6912+1=31*223 by decide,
   sigma_mul (by decide),sigma_prime (by norm_num:prN 6911),
   sigma_prime (by decide +kernel:prN 31),sigma_prime (by decide +kernel:prN 223)] at h
 omega
end Binary
lemma even_two (f:Center m a b J) (he:Even a):m=12:=by
 have ho:Odd b:=Nat.not_even_iff_odd.mp (no_even_three f)
 have ht:Triple m a b J:=⟨f,he,ho⟩
 by_cases h:13∈(m+1).primeFactors
 · exact ht.small h
 obtain ⟨p,q,k,s,hb⟩:=ht.binary h
 exact hb.impossible.elim
end NR.Six
namespace NR.Six
open Prefix OddGrid
variable {m a b J q:ℕ}
lemma BothOdd.range (f:BothOdd m a b J):J=8∨J=9:=by
 suffices J<10 by have:=f.eight;omega
 by_contra! hj
 rcases decompose f.toCenter with ⟨s,h⟩|⟨p,hp,hn,s,h⟩
 · exact plain f h hj
 obtain ⟨rfl,h₇,h₁₁,h₂₃,he⟩:=force f hp hn hj h
 have h₃:=f.row3 rfl h₇
 have h₅:=f.row5 f.has_five h₁₁
 have h11:=f.row11 h₁₁ h₂₃
 have hs (q) (hq:q∈s):q∈list59:=by
   apply keep59 q (h.known q hq)
   have ht:=h.sub hq
   simp[OddGrid.next,OddGrid.first,f.misses ht,eligible f.toCenter h₃ ht,
     eligible f.toCenter h₅ ht,eligible f.toCenter h11 ht]
 rcases he with rfl|rfl
 · have h7:=f.row7 h₇ hp
   have hs' (q) (hq:q∈s):q∈list29:=
     keep29 q (hs q hq) (eligible f.toCenter h7 (h.sub hq))
   exact Bool.false_ne_true (stop29.symm.trans (h.ratio.possible_true hs' (by decide +kernel)))
 exact Bool.false_ne_true (stop59.symm.trans (h.ratio.possible_true hs (by decide +kernel)))
lemma BothOdd.all_regular (f:BothOdd m a b J) (hq:q∈(side m).primeFactors):
   regular (q+1):=by
 apply regular_clean _ (f.factors hq).2.2.1
 have h:=f.individual hq
 have h₂:=clean (by omega:0<q+1)
 have hb:=leDvd f.pos h
 have:=f.range
 have hh:outside (q+1)<10:=by omega
 exact (by decide:∀ x:Fin 10,¬2∣x.val→¬3∣x.val→
   (x.val∣8∨x.val∣9)→ x.val=1)
   ⟨_,hh⟩ h₂.1 h₂.2 (by rcases f.range with rfl|rfl;exact .inl h;exact .inr h)
end NR.Six
namespace NR.Six
open Finset Prefix
variable {a b J m q i j:ℕ}
lemma lower_one (hm:1< m) (hq:q∈(m-1).primeFactors):(m:ZMod q)=1:=by
 have h:m ≡ 1 [MOD q]:=
   ((modSub hm.le).mpr (pfDvd hq)).symm
 simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr h
lemma upper_neg (hq:q∈(m+1).primeFactors):(m:ZMod q)= -1:=by
 rw[eq_neg_iff_add_eq_zero]
 simpa using (ZMod.natCast_eq_zero_iff _ q).mpr (pfDvd hq)
lemma three_character (hp:q.Prime) (h5:5≤q) (h3:3∣q+1):
   IsSquare (3:ZMod q)↔q%4=3:=by
 haveI:Fact q.Prime:=⟨hp⟩
 have hq3:(q:ZMod 3)=2:=by
   have h:q ≡ 2 [MOD 3]:=by unfold modN;omega
   simpa using (ZMod.natCast_eq_natCast_iff _ _ 3).mpr h
 have hn:¬IsSquare (q:ZMod 3):=by
   rw[hq3,ZMod.exists_sq_eq_two_iff (by decide:3≠2)]
   decide
 have ho:=oddMod.mp (hp.odd_of_ne_two (by omega))
 by_cases h:q%4=3
 · have ht:=(ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h
     (by decide:3%4=3) (by omega)).mpr hn
   simpa[h] using ht
 have ht:=(ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega:q%4=1)
   (by decide:3≠2)).not.mpr hn
 simpa[h] using ht
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma sign_equation (q:ℕ):∃ x:ZMod q,(m:ZMod q)=6*x^2:=by
 obtain ⟨x,hx⟩:=f.six_square
 exact ⟨x,by rw[hx];push_cast;rfl⟩
lemma no_one (hq:q∈(side m).primeFactors) (h3:3∣q+1) (ho:q%8=1):False:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors hq
 haveI:Fact q.Prime:=⟨hp⟩
 have h₂:=(ZMod.exists_sq_eq_two_iff (by omega:q≠2)).mpr (Or.inl ho)
 have hs:IsSquare (m:ZMod q):=by
   have hz:=(ZMod.natCast_eq_zero_iff _ q).mpr (pfDvd hq)
   rw[side,castSub (by have:=f.gt;nlinarith:1≤ m^2),castOne,castPow,
     sub_eq_zero,sq_eq_one_iff] at hz
   rcases hz with he|he
   · rw[he];exact ⟨1,by simp⟩
   rw[he]
   exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
 obtain ⟨x,hx⟩:=f.sign_equation q
 have he:(3:ZMod q)=(m:ZMod q)*2*(3*x)^2:=by
   have hz:=(ZMod.natCast_eq_zero_iff _ q).mpr (pfDvd hq)
   rw[side,castSub (by have:=f.gt;nlinarith:1≤ m^2),castOne,castPow,
     sub_eq_zero] at hz
   calc
     _=3*(m:ZMod q)^2:=by rw[hz,mul_one]
     _=_:=by rw[hx];ring
 have h:=(three_character hp h5 h3).mp (he.symm ▸ (hs.mul h₂).mul (IsSquare.sq _))
 omega
lemma lower_class (hq:q∈(m-1).primeFactors) (h3:3∣q+1) (h4:q%4=3):
   q%8=7:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.lower_subset hq)
 haveI:Fact q.Prime:=⟨hp⟩
 have hs:=(three_character hp h5 h3).mpr h4
 obtain ⟨x,hx⟩:=f.sign_equation q
 rw[lower_one (by have:=f.gt;omega) hq] at hx
 have h₂:(2:ZMod q)=3*(2*x)^2:=by
   calc
     _=2*(6*x^2):=by rw[←hx,mul_one]
     _=_:=by ring
 have h:=(ZMod.exists_sq_eq_two_iff (by omega:q≠2)).mp
   (show IsSquare (2:ZMod q) by rw[h₂];exact hs.mul (IsSquare.sq _))
 omega
lemma upper_class (hq:q∈(m+1).primeFactors) (h3:3∣q+1) (h4:q%4=3):
   q%8=3:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.upper_subset hq)
 haveI:Fact q.Prime:=⟨hp⟩
 have hs:=(three_character hp h5 h3).mpr h4
 obtain ⟨x,hx⟩:=f.sign_equation q
 rw[upper_neg hq] at hx
 have h₂:(-2:ZMod q)=3*(2*x)^2:=by
   calc
     _=2*(6*x^2):=by rw[←hx];ring
     _=_:=by ring
 have h:=(ZMod.exists_sq_eq_neg_two_iff (by omega:q≠2)).mp
   (show IsSquare (-2:ZMod q) by rw[h₂];exact hs.mul (IsSquare.sq _))
 omega
end BothOdd
end NR.Six
namespace NR.Lengths
open Finset Prefix Predecessors
variable {n J p q d ℓ e P:ℕ}
def Reach (m d:ℕ):Prop:=
 ∃ r∈m.primeFactors,d∣r-1∨∃ p:ℕ,p.Prime∧p∣r-1∧d∣p-1
lemma off (h:¬ Reach (2*n) d) (hp:p.Prime) (hd:d∣p-1) (hn:1<n):
   p.Coprime (predecessors (2*n)*(2*n)^2):=by
 apply Nat.Coprime.mul_right
 · apply Nat.Coprime.prod_right
   intro r hr
   exact hp.coprime_iff_not_dvd.mpr fun hv => h ⟨r,hr,.inr ⟨p,hp,hv,hd⟩⟩
 · apply Nat.Coprime.pow_right
   exact hp.coprime_iff_not_dvd.mpr fun hv =>
     h ⟨p,memPF.mpr ⟨hp,hv,by omega⟩,.inl hd⟩
lemma diagonal (hl:ℓ.Prime) (ho:Odd ℓ) (hq:1<q) {a:ℕ}
   (ha:ℓ^a∣block q (ℓ-1)):ℓ^a∣ℓ:=by
 by_cases hz:a=0
 · simp[hz]
 have hd:=(dvd_pow_self ℓ hz).trans ha
 have hc:(ℓ-1+1).Coprime (ℓ-1):=by
   rw[subAdd hl.pos]
   exact hl.coprime_iff_not_dvd.mpr fun h => by
     have:=hl.one_lt
     have:=leDvd (by omega) h
     omega
 rw[hl.pow_dvd_iff_le_factorization (block_pos _ _).ne',
   block_lte hq hl ho (block_order_one hq hl hc hd),subAdd hl.pos] at ha
 exact (hl.pow_dvd_iff_le_factorization hl.ne_zero).mpr ha
lemma prime_transfer (hn:1<n) (hj:QuotientAt (2*n) J)
   (hl:ℓ.Prime) (ho:Odd ℓ) (hq:1<q) (h:¬ Reach (2*n) ℓ)
   (hs:block q (ℓ-1)∣sigma (side (2*n))):block q (ℓ-1)∣ℓ*J:=by
 rw[Nat.dvd_iff_prime_pow_dvd_dvd]
 intro p a hp ha
 by_cases hz:a=0
 · simp[hz]
 rcases Size.permitted hl hq hp ((dvd_pow_self p hz).trans ha) with he|he
 · subst p
   exact dvd_mul_of_dvd_left (diagonal hl ho hq ha) _
 exact dvd_mul_of_dvd_right (to_quotient hn hj (ha.trans hs) ((off h hp he hn).pow_left a)) _
lemma prime_bound (hn:1<n) (hj:QuotientAt (2*n) J) (hl:ℓ.Prime)
   (ho:Odd ℓ) (hq:1<q) (h:¬ Reach (2*n) ℓ)
   (hs:block q (ℓ-1)∣sigma (side (2*n))):q^(ℓ-1)<ℓ*J:=
 (OddPower.block_strict (by have:=hl.one_lt;omega:0<ℓ-1)).trans_le
   (leDvd (mul_pos hl.pos (quotient_pos hn hj)) (prime_transfer hn hj hl ho hq h hs))
lemma twice (hp:p.Prime) (ho:Odd d) (hd:1<d) (h:d∣p-1):
   2*d<p:=by
 have h1:=hp.one_lt
 have h2:=leDvd (by omega) h
 have he:2∣p-1:=by have:=oddMod.mp (hp.odd_of_ne_two (by omega));omega
 exact lt_of_le_of_lt (leDvd (by omega)
   ((Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd he h)) (by omega:p-1<p)
lemma unreachable (hm:Smooth P (2*n)) (ho:Odd d) (hd:1<d) (hh:P≤2*d):
   ¬Reach (2*n) d:=by
 rintro ⟨r,hr,h|⟨p,hp,hp',h⟩⟩
 · exact (twice (pfPrime hr) ho hd h).not_ge ((hm r hr).trans hh)
 have:=(pfPrime hr).one_lt
 have:=leDvd (by omega) hp'
 have:=hm r hr
 have:=twice hp ho hd h
 omega
end NR.Lengths
namespace NR.Lengths
open Finset Prefix Predecessors Size
variable {n J p q e P:ℕ} {s t:Finset ℕ}
lemma ratio_mono (hs:s ⊆ t) (ht:∀ p∈t,1<p):ratio s≤ratio t:=by
 apply prod_le_prod_of_subset_of_one_le hs
 · intro p hp
   have h:(1:ℝ)<p:=by exact_mod_cast ht p (hs hp)
   exact div_nonneg (castPos p) (sub_nonneg.mpr h.le)
 intro p hp _
 have h:(1:ℝ)<p:=by exact_mod_cast ht p hp
 exact (one_le_div (by linarith)).mpr (by linarith)
lemma recip_divisors (hn:0<n):
   (∑ d∈n.divisors,(d:ℝ)⁻¹)≤ratio n.primeFactors:=by
 have hp (p:ℕ) (h:p∈n.primeFactors):=(pfPrime h).one_lt
 have hpos:0<predecessors n:=prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h))
 have hpre:(∏ p∈n.primeFactors,((p:ℝ)-1))=↑(predecessors n):=by
   rw[predecessors,castProd]
   exact prod_congr rfl fun p h => by rw[castSub (hp p h).le,castOne]
 have he:(n:ℝ)*(∑ d∈n.divisors,(d:ℝ)⁻¹)=↑(sigma n):=by
   rw[sigma,Nat.cast_sum,←Nat.sum_div_divisors n (fun i => (i:ℝ)),mul_sum]
   apply sum_congr rfl
   intro d hd
   have hd0:=Nat.pos_of_mem_divisors hd
   rw[Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity),div_eq_mul_inv]
 rw[ratio,prod_div_distrib,hpre,←castProd,le_div_iff₀ (by positivity)]
 apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
 rw[←mul_assoc,he]
 exact_mod_cast sigma_radical_bound hn
lemma recip_smooth (hs:∀ d∈s,0<d∧d.primeFactors ⊆ t)
   (ht:∀ p∈t,1<p):(∑ d∈s,(d:ℝ)⁻¹)≤ratio t:=by
 let N:=∏ d∈s,d
 have hN:0<N:=prod_pos fun d h => (hs d h).1
 have hsub:N.primeFactors ⊆ t:=by
   intro p hp
   have hpr:=pfPrime hp
   obtain ⟨d,hd,h⟩:=(hpr.prime.dvd_finsetProd_iff (S:=s) id).mp
     (pfDvd hp)
   exact (hs d hd).2 (memPF.mpr ⟨hpr,h,(hs d hd).1.ne'⟩)
 apply le_trans _ ((recip_divisors hN).trans (ratio_mono hsub ht))
 exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
   Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ hd,hN.ne'⟩) (fun _ _ _ => by positivity)
def first:Finset ℕ:={1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,25,27,30}
def small:Finset ℕ:={2,3,5}
lemma five_sum (hs:∀ x∈s,30<x∧Smooth 5 x):
   (∑ x∈s,(x:ℝ)⁻¹)≤1/2:=by
 have ht:∀ p∈small,1<p:=by unfold small;decide
 have hr:ratio small=15/4:=by norm_num[ratio,small,Finset.prod_insert]
 have hf:∀ x∈first,0<x∧x.primeFactors ⊆ small:=by decide +kernel
 have he:∀ x∈first,x≤30:=by decide
 have hi:Disjoint first s:=disjoint_left.mpr (fun x hx h => (hs x h).1.not_ge (he x hx))
 have h:=recip_smooth (s:=first ∪ s) (by
   intro x hx
   rcases mem_union.mp hx with h|h
   · exact hf x h
   refine ⟨by have:=(hs x h).1;omega,?_⟩
   intro p hp
   have:=(hs x h).2 p hp
   have hpr:=pfPrime hp
   have:=hpr.two_le
   have h4:p≠4:=fun h => (by decide:¬prN 4) (h ▸ hpr)
   simp[small]
   omega) ht
 rw[sum_union hi,hr] at h
 have hle:(13:ℝ)/4≤∑ x∈first,(x:ℝ)⁻¹:=by
   norm_num[first,Finset.sum_insert]
 linarith
lemma half_sum (hs:∀ q∈s,60<q∧Odd q∧Smooth 5 (q+1)):
   (∑ q∈s,(q:ℝ)⁻¹)≤13/50:=by
 let f:=fun q:ℕ => (q+1)/2
 have hf (q:ℕ) (h:q∈s):2*f q=q+1:=by
   have:=oddMod.mp (hs q h).2.1
   unfold f
   omega
 have hi:Set.InjOn f (s:Set ℕ):=by
   intro q hq r hr he
   have:=hf q hq
   have:=hf r hr
   omega
 have h:=five_sum (s:=s.image f) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   have:=(hs q hq).1
   have:=hf q hq
   exact ⟨by omega,(hs q hq).2.2.of_dvd (by omega) ⟨2,by rw[mul_comm];omega⟩⟩)
 rw[sum_image hi] at h
 have hle:(∑ q∈s,(q:ℝ)⁻¹)≤13/25*(∑ q∈s,(f q:ℝ)⁻¹):=by
   rw[mul_sum]
   apply sum_le_sum
   intro q hq
   have h1:=(hs q hq).1
   have h2:=hf q hq
   have h3:0<f q:=by omega
   have h4:(25:ℝ)*f q≤13*q:=by exact_mod_cast (by omega:25*f q≤13*q)
   have hq0:0<q:=by omega
   field_simp
   linarith
 linarith
end NR.Lengths
namespace NR.Lengths
open Finset Prefix Predecessors Size
variable {n J P A B q e:ℕ} {s:Finset ℕ}
lemma smooth_plus_one (h3:3≤q) (ho:Odd q) (he:0<e)
   (hs:Smooth 5 (block q e)):Smooth 5 (q+1):=by
 have h:2∣e+1:=by
   by_contra heven
   have hodd:Odd (e+1):=oddMod.mpr (by omega)
   have hlen:2<e+1:=by omega
   obtain ⟨p,hp,hv,heq⟩:=Cyclotomic.primitive h3 ho hlen
   have hdiv:=Cyclotomic.order_pred h3 (by omega) hp hv
   rw[heq] at hdiv
   have hd:=hv.trans (Cyclotomic.value_dvd q (by omega:1<e+1) dvd_rfl)
   have:=hs p (memPF.mpr ⟨hp,hd,(block_pos q e).ne'⟩)
   have:=twice hp hodd (by omega) hdiv
   omega
 apply hs.of_dvd (block_pos _ _)
 rw[← Cyclotomic.value_two]
 exact Cyclotomic.value_dvd q (by decide) h
lemma rough_count (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth P (2*n))
   (hA:∀ p:ℕ,p.Prime→ P<p→ A≤p)
   (hs:s ⊆ (side (2*n)).primeFactors)
   (hr:∀ q∈s,¬ Smooth P (block q ((side (2*n)).factorization q))):
   A^s.card≤J:=by
 let y:=side (2*n)
 let f:=fun q => block q (y.factorization q)
 have hex (q:ℕ):∃ p:ℕ,q∈s→ p.Prime∧p∣f q∧P<p:=by
   by_cases hh:q∈s
   · have h:=hr q hh
     unfold Smooth at h
     push Not at h
     obtain ⟨p,hp,hle⟩:=h
     exact ⟨p,fun _ => ⟨pfPrime hp,pfDvd hp,hle⟩⟩
   exact ⟨1,fun h => (hh h).elim⟩
 choose g hg using hex
 have hdiv:(∏ q∈s,g q)∣J:=by
   apply to_quotient hn hj
   · rw[sigma_blocks (side_pos (by omega))]
     exact (prod_dvd_prod_of_dvd g f (fun q hq => (hg q hq).2.1)).trans
       (prod_dvd_prod_of_subset _ _ _ hs)
   exact Nat.Coprime.prod_left (fun q hq =>
     off_center hm (by omega) (hg q hq).1 (hg q hq).2.2)
 refine le_trans ?_ (leDvd (quotient_pos hn hj) hdiv)
 rw[← prod_const]
 exact prod_le_prod' fun q hq => hA _ (hg q hq).1 (hg q hq).2.2
lemma rough_sum (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth 5 (2*n))
   (hJ:J<7^(B+1)) (hs:s ⊆ (side (2*n)).primeFactors)
   (hr:∀ q∈s,60<q∧¬ Smooth 5 (q+1)):
   (∑ q∈s,(q:ℝ)⁻¹)≤B/60:=by
 have h7:∀ p:ℕ,p.Prime→5<p→7≤p:=by
   intro p hp h
   have h6:p≠6:=fun he => (by decide:¬prN 6) (he ▸ hp)
   omega
 have hh:=rough_count hn hj hm h7 hs (by
   intro q hq h
   obtain ⟨h3,ho⟩:=factor_three (Joint.side_odd (by omega)) (hs hq)
   have he:=(pfPrime (hs hq)).factorization_pos_of_dvd
     (side_pos (by omega:2<2*n)).ne' (pfDvd (hs hq))
   exact (hr q hq).2 (smooth_plus_one h3 ho he h))
 have hc:s.card≤B:=by
   by_contra! h
   exact hJ.not_ge ((powR (by decide) h).trans hh)
 have hle:(∑ q∈s,(q:ℝ)⁻¹)≤∑ _q∈s,(60:ℝ)⁻¹:=by
   apply sum_le_sum
   intro q hq
   exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hr q hq).1.le)
     |>.trans_eq (one_div _)
     |>.trans' (one_div _).symm.le
 rw[sum_const,nsmul_eq_mul,←div_eq_mul_inv] at hle
 exact hle.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
def headPrimes:Finset ℕ:={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59}
lemma head_bound (hs:∀ q∈s,q.Prime∧q≤60):ratio s≤15/2:=by
 have hmem:∀ q∈range 61,prN q→ q∈headPrimes:=by decide +kernel
 have hsub:s ⊆ headPrimes:=fun q h =>
   hmem q (mem_range.mpr (Nat.lt_succ_of_le (hs q h).2)) (hs q h).1
 apply le_trans (ratio_mono hsub (by decide:∀ p∈headPrimes,1<p))
 norm_num[ratio,headPrimes,Finset.prod_insert]
lemma five_step (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth 5 (2*n))
   (hJ:J<7^(B+1)) (hB:B≤6):(J:ℝ)*(1-13/50-B/60)<15:=by
 classical
 let s:=support (2*n)
 let a:=s.filter (fun q => q≤60)
 let b:=s.filter (fun q => ¬q≤60)
 let c:=b.filter (fun q => Smooth 5 (q+1))
 let d:=b.filter (fun q => ¬ Smooth 5 (q+1))
 have hb (q:ℕ) (h:q∈b):60<q∧q∈(side (2*n)).primeFactors:=by
   obtain ⟨h1,h2⟩:=mem_filter.mp h
   exact ⟨lt_of_not_ge h2,(mem_union.mp h1).resolve_left
     (fun hv => h2 ((hm q hv).trans (by decide)))⟩
 have hhead:ratio a≤15/2:=head_bound (fun _ h =>
   ⟨(Prefix.mem (by omega:2<2*n) (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
 have hhalf:(∑ q∈c,(q:ℝ)⁻¹)≤13/50:=half_sum (by
   intro q h
   obtain ⟨h1,h2⟩:=mem_filter.mp h
   exact ⟨(hb q h1).1,(factor_three (Joint.side_odd (by omega)) (hb q h1).2).2,h2⟩)
 have hr:(∑ q∈d,(q:ℝ)⁻¹)≤B/60:=rough_sum hn hj hm hJ
   (fun q h => (hb q (mem_filter.mp h).1).2)
   (fun q h => ⟨(hb q (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
 have hadd:(∑ q∈c,(q:ℝ)⁻¹)+(∑ q∈d,(q:ℝ)⁻¹) =
     ∑ q∈b,(q:ℝ)⁻¹:=sum_filter_add_sum_filter_not _ _ _
 have hpos (q:ℕ) (h:q∈b):1<q:=by have:=(hb q h).1;omega
 have htail:ratio b*(1-13/50-B/60)≤1:=by
   apply le_trans _ (loss hpos)
   apply mul_le_mul_of_nonneg_left _ (ratio_pos hpos).le
   linarith
 have heq:ratio s=ratio a*ratio b:=(prod_filter_mul_prod_filter_not _ _ _).symm
 have hbound:(J:ℝ)<2*ratio s:=ratio_bound hn hj
 rw[heq] at hbound
 have hp:0<(1:ℝ)-13/50-B/60:=by linarith[show (B:ℝ)≤6 by exact_mod_cast hB]
 have hu:(J:ℝ)<15*ratio b:=by
   linarith only[hbound,mul_le_mul_of_nonneg_right hhead (ratio_pos hpos).le]
 linarith only[mul_lt_mul_of_pos_right hu hp,htail]
lemma five (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth 5 (2*n)):
   J≤20:=by
 have h0:=quadratic hn hj (by decide:20≤20) (fun q h =>
   (hm q h).trans (by decide:5≤2^20))
 have h6:=five_step hn hj hm (by omega:J<7^(6+1)) (by decide)
 have h1:(J:ℝ)<24:=by norm_num at h6;linarith
 have h1':J<24:=by exact_mod_cast h1
 have h:=five_step hn hj hm (by omega:J<7^(1+1)) (by decide)
 have h2:(J:ℝ)<21:=by norm_num at h;linarith
 exact Nat.le_of_lt_succ (by exact_mod_cast h2:J<21)
end NR.Lengths
namespace NR.Lengths
open Finset Prefix Predecessors Size
variable {n J P q ℓ e a r:ℕ}
lemma subblock (hn:1<n) (hq:q∈(side (2*n)).primeFactors)
   (hl:ℓ.Prime) (hd:ℓ∣(side (2*n)).factorization q+1):
   block q (ℓ-1)∣sigma (side (2*n)):=by
 rw[sigma_blocks (side_pos (by omega))]
 exact (prime_block (pfPrime hq).one_lt hl hd).trans (dvd_prod_of_mem _ hq)
lemma trial (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth P (2*n)):
   J≤614416∨J<P:=by
 by_cases hh:2^20≤P
 · exact .inr (quotient_lt hn hj hm hh)
 exact .inl (quadratic hn hj (by decide:20≤20) (fun p h => (hm p h).trans (by omega)))
lemma wide (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth (2*ℓ) (2*n))
   (hl:ℓ.Prime) (h7:7≤ℓ) (hq:2*ℓ<q)
   (hs:block q (ℓ-1)∣sigma (side (2*n))):False:=by
 have ho:=hl.odd_of_ne_two (by omega)
 have h1:=prime_bound hn hj hl ho (by omega) (unreachable hm ho hl.one_lt le_rfl) hs
 have hle:ℓ*J≤q^6:=by
   rcases trial hn hj hm with h|h
   · rw[show 6=1+5 by decide,pow_add,pow_one]
     exact mulBoth (by omega) (le_trans (by omega:J≤15^5)
       (powL (by omega:15≤q) _))
   exact (mulBoth (by omega:ℓ≤q) (by omega:J≤q)).trans
     (by rw[←sq];exact powR (by omega) (by decide))
 exact h1.not_ge (hle.trans (powR (by omega) (by omega)))
lemma five_length (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth 5 (2*n))
   (hq:q∈(side (2*n)).primeFactors):
   ¬ 5∣(side (2*n)).factorization q+1:=by
 intro hd
 have h3:=(factor_three (Joint.side_odd (by omega)) hq).1
 have hp:prN 5:=by decide
 have ho:Odd 5:=by decide
 have hdiv:=prime_transfer hn hj hp ho (by omega:1<q)
   (unreachable hm ho hp.one_lt (by decide)) (subblock hn hq hp hd)
 have hh:=leDvd (mul_pos hp.pos (quotient_pos hn hj)) hdiv
 have hl:121≤block q (5-1):=by
   have h:block 3 (5-1)=121:=by decide +kernel
   rcases h3.eq_or_lt with hq'|hq'
   · rw[←hq',h]
   rw[← h]
   exact (block_mono (by decide) hq').le
 have:=five hn hj hm
 omega
lemma three_length (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth 3 (2*n))
   (h3:3∣2*n) (hq:q∈(side (2*n)).primeFactors):
   (side (2*n)).factorization q=1:=by
 have hn0:2*n≠0:=by omega
 have h2:2∣2*n:=dvd_mul_right _ _
 have ha:=pr2.factorization_pos_of_dvd hn0 h2
 have hb:=pr3.factorization_pos_of_dvd hn0 h3
 have he:(2*n).primeFactors={2,3}:=by
   ext p
   simp only[mem_insert,mem_singleton]
   constructor
   · intro h
     have:=hm p h
     have:=(pfPrime h).two_le
     omega
   rintro (rfl|rfl)
   · exact memPF.mpr ⟨pr2,h2,hn0⟩
   exact memPF.mpr ⟨pr3,h3,hn0⟩
 have hx:(∏ p∈(2*n).primeFactors,p^(2*n).factorization p)=2*n:=
   pfProd hn0
 rw[he,prod_pair (by decide:2≠3)] at hx
 exact (Six.make hn ha hb hx.symm hj).simple hq
end NR.Lengths
namespace NR.Routes
open Finset Cut Tower Balance
variable {n x y J p:ℕ} {S T U:Finset ℕ}
lemma all_outputs (w:Split n x y) (hj:QuotientAt (2*n) J):
   sigma x*sigma y=n*target n (primes (2*n))*J:=by
 have he:=product w.gt (empty_subset (primes (2*n)))
 simp only[target,R,W,prod_empty,Nat.div_one,mul_one,sdiff_empty] at he
 have h:n*target n (primes (2*n))=n*(2*n).totient:=he
 rw[h]
 apply cancelL (by decide:0<2)
 rcases w.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · simpa only[mul_assoc] using (show 2*(sigma (2*n-1)*sigma (2*n+1))=2*n*(2*n).totient*J from hj)
 rw[mul_comm (sigma _)]
 simpa only[mul_assoc] using (show 2*(sigma (2*n-1)*sigma (2*n+1))=2*n*(2*n).totient*J from hj)
end NR.Routes
namespace NR.Ten
open Finset Prefix OddPower Predecessors
variable {q n a b J x y e:ℕ}
structure Frame (n a b J:ℕ):Prop where
 hn:1<n
 ha:0<a
 hb:0<b
 form:2*n=2^a*5^b
 quot:QuotientAt (2*n) J
def out (x:ℕ):=rest 5 (rest 2 x)
lemma out_pos (hx:0<x):0<out x:=rest_pos _ (rest_pos _ hx)
lemma out_dvd:out x∣x:=(rest_dvd 5 _).trans (rest_dvd 2 x)
lemma out_mul (x y:ℕ):out (x*y)=out x*out y:=by
 rw[out,rest_mul,rest_mul];rfl
lemma out_prod (s:Finset ℕ) (f:ℕ→ℕ):
   out (∏ q∈s,f q)=∏ q∈s,out (f q):=by
 induction s using Finset.induction_on with
 | empty => rw[prod_empty,prod_empty];decide +kernel
 | @insert a s ha ih => rw[prod_insert ha,prod_insert ha,out_mul,ih]
lemma out_mono (hd:x∣y):out x∣out y:=by
 obtain ⟨k,rfl⟩:=hd
 rw[out_mul];exact dvd_mul_right _ _
lemma out_clean (hx:0<x):¬2∣out x∧¬5∣out x:=
 ⟨fun h => ordND pr2 hx.ne' (h.trans (rest_dvd 5 _)),
   ordND pr5 (rest_pos 2 hx).ne'⟩
lemma out_form (hx:0<x):part 2 x*part 5 x*out x=x:=by
 have h5:(rest 2 x).factorization 5=x.factorization 5:=by
   have he:=congrArg (fun y => Nat.factorization y 5) (part_rest 2 x)
   rw[facMul (part_pos _ _).ne' (rest_pos _ hx).ne',Finsupp.add_apply,
     facZero (show ¬5∣part 2 x from
       fun h => (by decide:¬5∣2) (pr5.dvd_of_dvd_pow h)),zero_add] at he
   exact he
 rw[out,mul_assoc,show part 5 x=part 5 (rest 2 x) by rw[part,part,h5]]
 exact (congrArg (part 2 x * ·) (part_rest 5 (rest 2 x))).trans (part_rest 2 x)
lemma express (ho:Odd q):
   ∃ i j:ℕ,q+1=2^(i+1)*5^j*out (q+1):=by
 have hp:=pr2.factorization_pos_of_dvd (by omega:q+1≠0)
   (by have:=oddMod.mp ho;omega)
 exact ⟨(q+1).factorization 2-1,(q+1).factorization 5,by
   rw[subAdd hp];exact (out_form (by omega)).symm⟩
namespace Frame
variable (f:Frame n a b J)
include f
lemma gt:2<2*n:=by have:=f.hn;omega
lemma pos:0<J:=quotient_pos f.hn f.quot
lemma primes:(2*n).primeFactors={2,5}:=by
 have:=f.ha
 have:=f.hb
 rw[f.form,Nat.primeFactors_mul (by positivity) (by positivity),
   Nat.primeFactors_prime_pow f.ha.ne' pr2,
   Nat.primeFactors_prime_pow f.hb.ne' pr5]
 simp
lemma smooth:Smooth 5 (2*n):=by
 simp[Smooth,f.primes]
lemma five:5∣2*n:=by rw[f.form];exact dvd_mul_of_dvd_right (dvd_pow_self 5 f.hb.ne') _
lemma bound:J≤20:=Lengths.five f.hn f.quot f.smooth
lemma equation:5*sigma (side (2*n))=J*(2*n)^2:=by
 have ht:=Nat.totient_mul_prod_primeFactors (2*n)
 rw[f.primes,prod_pair (by decide:2≠5),prod_pair (by decide:2≠5)] at ht
 have hq:=f.quot
 unfold QuotientAt at hq
 rw[side_eq,sigma_mul (neighbors_coprime f.hn)]
 nlinarith only[hq,congrArg (fun x => x*J*(2*n)) ht]
lemma cancel (h2:¬2∣x) (h5:¬5∣x) (hd:x∣sigma (side (2*n))):x∣J:=by
 have hc:x.Coprime (2*n):=by
   rw[f.form]
   exact ((pr2.coprime_iff_not_dvd.mpr h2).symm.pow_right a).mul_right
     ((pr5.coprime_iff_not_dvd.mpr h5).symm.pow_right b)
 apply (hc.pow_right 2).dvd_of_dvd_mul_right
 rw[←f.equation]
 exact dvd_mul_of_dvd_right hd _
lemma all:out (sigma (side (2*n)))∣J:=by
 obtain ⟨h2,h5⟩:=out_clean (sigma_pos (side_pos f.gt))
 exact f.cancel h2 h5 out_dvd
lemma factors (hq:q∈(side (2*n)).primeFactors):
   q.Prime∧3≤q∧Odd q∧q≠5∧0<(side (2*n)).factorization q:=by
 have hp:=pfPrime hq
 obtain ⟨h3,ho⟩:=factor_three (Joint.side_odd (by have:=f.hn;omega)) hq
 exact ⟨hp,h3,ho,fun h => center_test hq (h ▸ f.five),
   hp.factorization_pos_of_dvd (side_pos f.gt).ne' (pfDvd hq)⟩
lemma block_dvd (hq:q∈(side (2*n)).primeFactors):
   block q ((side (2*n)).factorization q)∣sigma (side (2*n)):=by
 rw[sigma_blocks (side_pos f.gt)]
 exact dvd_prod_of_mem _ hq
lemma odd_length (hq:q∈(side (2*n)).primeFactors)
   (he:2≤e) (ho:Odd (e+1)) (hl:e+1∣(side (2*n)).factorization q+1)
   (hd:block q e∣sigma (side (2*n))):
   q=3∧13≤J:=by
 obtain ⟨hp,h3,hodd,_,_⟩:=f.factors hq
 have h₂:¬ 2∣block q e:=by
   intro h
   have hd:=block_at_one (show q ≡ 1 [MOD 2] from oddMod.mp hodd) e
   exact ho.not_two_dvd_nat (modZero.mp (hd.symm.trans h.modEq_zero_nat))
 have h₅:¬ 5∣block q e:=by
   intro h
   have hc:(e+1).Coprime (5-1):=(Nat.coprime_two_right.mpr ho).pow_right 2
   have h1:=block_order_one hp.one_lt pr5 hc h
   have hq':=((modSub hp.one_lt.le).mpr h1).symm
   have hh:=block_at_one hq' e
   exact Lengths.five_length f.hn f.quot f.smooth hq
     ((modZero.mp (hh.symm.trans h.modEq_zero_nat)).trans hl)
 have hb:=leDvd f.pos (f.cancel h₂ h₅ hd)
 have hl':q^2+q+1≤block q e:=by
   have h:block q 2≤block q e:=sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
     (fun _ _ _ => nonnegN _)
   simpa[block,sum_range_succ,add_comm,add_assoc,add_left_comm] using h
 have:=f.bound
 have:=oddMod.mp hodd
 constructor <;> nlinarith
lemma successors (hq:q∈(side (2*n)).primeFactors):
   out (q+1)∣out (block q ((side (2*n)).factorization q)):=by
 rcases parityN ((side (2*n)).factorization q+1) with h|h
 · apply out_mono
   rw[←Cyclotomic.value_two]
   exact Cyclotomic.value_dvd q (by decide) (even_iff_two_dvd.mp h)
 have hh:=f.odd_length hq (by
   have:=(f.factors hq).2.2.2.2
   have:=oddMod.mp h
   omega) h dvd_rfl (f.block_dvd hq)
 rw[hh.1,show out (3+1)=1 by decide +kernel]
 exact one_dvd _
lemma costs:(∏ q∈(side (2*n)).primeFactors,out (q+1))∣J:=by
 apply dvd_trans _ f.all
 rw[sigma_blocks (side_pos f.gt),out_prod]
 exact prod_dvd_prod_of_dvd _ _ (fun _ => f.successors)
lemma individual (hq:q∈(side (2*n)).primeFactors):out (q+1)∣J:=
 (dvd_prod_of_mem _ hq).trans f.costs
end Frame
end NR.Ten
namespace NR.Ten
open Finset
variable {c p L x:ℕ} {s:Finset ℕ}
def grid (c p x:ℕ):Prop:=∃ i j:ℕ,x=c*2^(i+1)*p^j
private theorem row (hp:3≤p) (hL:0<L)
   (hs:∀ x∈s,L≤x∧∃ j:ℕ,x=c*2*p^j):
   2*(L:ℚ)*(∑ x∈s,(1:ℚ)/x)≤3:=by
 apply Six.OddGrid.spaced hL (fun x hx => (hs x hx).1)
 intro x hx y hy h
 obtain ⟨i,rfl⟩:=(hs x hx).2
 obtain ⟨j,rfl⟩:=(hs y hy).2
 have hi:i+1≤j:=(powLt (by omega:1<p)).mp
   (lt_of_mul_lt_mul_left' h)
 have:=mulL (c*2) (powR (by omega:0<p) hi)
 rw[pow_succ] at this
 nlinarith only[this,mulL (c*2*p^i) hp]
private theorem split_grid (hp:3≤p) (hL:0<L)
   (hs:∀ x∈s,grid c p x∧L≤x):
   ∃ u v:Finset ℕ,
     (∑ x∈s,(1:ℚ)/x)=(∑ x∈u,(1:ℚ)/x)+(∑ x∈v,(1:ℚ)/x)∧
     2*(L:ℚ)*(∑ x∈u,(1:ℚ)/x)≤3∧
     (∀ x∈v,grid (2*c) p x∧L≤x)∧v ⊆ s:=by
 classical
 let P (x:ℕ):=∃ j:ℕ,x=c*2*p^j
 refine ⟨s.filter P,s.filter (fun x => ¬P x),(sum_filter_add_sum_filter_not _ _ _).symm,
   row hp hL (fun x hx => ⟨(hs x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩),
   ?_,filter_subset _ _⟩
 intro x hx
 obtain ⟨hx,hn⟩:=mem_filter.mp hx
 obtain ⟨⟨i,j,he⟩,hl⟩:=hs x hx
 cases i with
 | zero => exact (hn ⟨j,he⟩).elim
 | succ i => exact ⟨⟨i,j,by rw[he,pow_succ' 2 (i+1)];ring⟩,hl⟩
lemma whole {c:ℕ} {s:Finset ℕ} (hp:3≤p) (hc:0<c) (hs:∀ x∈s,grid c p x):
   2*(c:ℚ)*(∑ x∈s,(1:ℚ)/x)≤3:=by
 by_cases h:s=∅
 · simp[h]
 have h0 (x) (hx:x∈s):2*c≤x:=by
   obtain ⟨i,j,rfl⟩:=hs x hx
   rw[mul_comm 2]
   exact (mulL c (Nat.le_self_pow (by omega:i+1≠0) 2)).trans
     (leMulR _ (by positivity))
 obtain ⟨u,v,he,hu,hv,hsub⟩:=split_grid hp (by omega:0<2*c)
   (fun x hx => ⟨hs x hx,h0 x hx⟩)
 have hn:s.sup id-2*c< s.sup id-c:=by
   obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr h
   have:2*c≤ s.sup id:=(h0 x hx).trans (le_sup (f:=id) hx)
   omega
 have hh:=whole hp (by omega:0<2*c) (s:=v) (fun x hx => (hv x hx).1)
 rw[he]
 push_cast at hu hh
 linarith
termination_by s.sup id-c
decreasing_by
 have ht:v.sup id≤ s.sup id:=sup_mono hsub
 omega
lemma scaled (hp:3≤p) (hc:0<c) (h:ℕ)
   (hs:∀ x∈s,grid c p x∧2^h≤x):
   2*(2:ℚ)^h*(∑ x∈s,(1:ℚ)/x)≤3*((h:ℚ)+1):=by
 induction h generalizing s c with
 | zero =>
   have hh:=whole hp hc (s:=s) (fun x hx => (hs x hx).1)
   have ht:(1:ℚ)≤c:=by exact_mod_cast hc
   have h₀:=mul_le_mul_of_nonneg_right ht (by positivity:0≤∑ x∈s,(1:ℚ)/x)
   norm_num only[Nat.cast_zero,zero_add,pow_zero,mul_one]
   linarith
 | succ h ih =>
   obtain ⟨u,v,he,hu,hv,_⟩:=split_grid hp (by positivity:0<2^(h+1)) hs
   let w:=v.image (fun x:ℕ => x/2)
   have ht (x) (hx:x∈v):grid c p (x/2)∧2^h≤x/2∧2*(x/2)=x:=by
     obtain ⟨⟨i,j,hx⟩,hl⟩:=hv x hx
     rw[mul_assoc 2 c,mul_assoc 2] at hx
     rw[pow_succ] at hl
     exact ⟨⟨i,j,by omega⟩,by omega,by omega⟩
   have hh:=ih hc (s:=w) (by
     intro x hx
     obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
     exact ⟨(ht y hy).1,(ht y hy).2.1⟩)
   have hi:Set.InjOn (fun x:ℕ => x/2) ↑v:=by
     intro x hx y hy h
     exact (ht x hx).2.2.symm.trans ((congrArg (2 * ·) h).trans (ht y hy).2.2)
   have hs':(∑ x∈w,(1:ℚ)/x)=2*∑ x∈v,(1:ℚ)/x:=by
     rw[show w=v.image (fun x:ℕ => x/2) from rfl,sum_image hi,mul_sum]
     apply sum_congr rfl
     intro x hx
     have he:2*((x/2:ℕ):ℚ)=x:=by exact_mod_cast (ht x hx).2.2
     rw[←he]
     simp[one_div]
     ring
   rw[hs'] at hh
   rw[he]
   push_cast at hu ⊢
   rw[pow_succ] at hu ⊢
   linarith
end NR.Ten
namespace NR.Ten
open Finset Prefix Size
variable {n a b J q x t:ℕ} {s:Finset ℕ}
lemma on_grid (ho:Odd q):grid (out (q+1)) 5 (q+1):=by
 obtain ⟨i,j,he⟩:=express ho
 exact ⟨i,j,he.trans (by ring)⟩
def small:Finset ℕ:={3,7,19,31,79,127,199,499,1249,1279,1999}
set_option maxRecDepth 8192 in
lemma small_mem (hp:q.Prime) (h3:3≤q) (hg:grid 1 5 (q+1)) (hl:q+1≤2^12):
   q∈small:=by
 obtain ⟨i,j,he⟩:=hg
 rw[one_mul] at he
 have h₁:=leMulR (2^(i+1)) (by positivity:0<5^j)
 have h₂:=leMulL (5^j) (by positivity:0<2^(i+1))
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^13)
 have hj:=(powLt (by decide:1<5)).mp (by omega:5^j<5^6)
 have check:∀ u:Fin 12,∀ v:Fin 6,let p:=2^(u.val+1)*5^v.val-1;
     3≤p→ p+1≤2^12→ p∈small∨¬ p.Prime:=by decide +kernel
 have h:=check ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 exact (h h3 hl).resolve_right (not_not.mpr hp)
lemma reciprocal (hs:∀ q∈s,grid 1 5 (q+1)∧2^12<q+1):
   (∑ q∈s,(q:ℝ)⁻¹)≤1/100:=by
 have hh:=scaled (by decide:3≤5) (by decide:0<1) 12 (s:=s.image (·+1)) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   exact ⟨(hs q hq).1,(hs q hq).2.le⟩)
 rw[sum_image (by intro x _ y _ h;exact cancelAdd h)] at hh
 have hl:(∑ q∈s,(1:ℚ)/q)≤1/100:=by
   apply le_trans (b:=2*∑ q∈s,(1:ℚ)/↑(q+1:ℕ))
   · rw[mul_sum]
     apply sum_le_sum
     intro q hq
     have h:(1:ℚ)≤q:=by exact_mod_cast (by have:=(hs q hq).2;omega:1≤q)
     push_cast
     rw[←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
     linarith
   norm_num only[castN] at hh
   linarith
 simp only[one_div] at hl ⊢
 have hh':=(Rat.cast_le (K:=ℝ)).mpr hl
 push_cast at hh'
 exact hh'
lemma grid_ratio (hs:∀ q∈s,q.Prime∧3≤q∧grid 1 5 (q+1)):
   ratio s≤2:=by
 let u:=s.filter (fun q => q+1≤2^12)
 let v:=s.filter (fun q => ¬q+1≤2^12)
 have hu:ratio u≤198/100:=by
   apply le_trans (Lengths.ratio_mono (show u ⊆ small by
     intro q hq
     obtain ⟨h,h'⟩:=mem_filter.mp hq
     exact small_mem (hs _ h).1 (hs _ h).2.1 (hs _ h).2.2 h') (by decide))
   norm_num[ratio,small,Finset.prod_insert]
 have hv (q) (hq:q∈v):=(hs _ (mem_filter.mp hq).1).1.one_lt
 have hl:=reciprocal (s:=v) (by
   intro q hq
   obtain ⟨h,h'⟩:=mem_filter.mp hq
   exact ⟨(hs _ h).2.2,lt_of_not_ge h'⟩)
 have he:ratio s=ratio u*ratio v:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[he]
 have hh:=ratio_pos hv
 linarith only[mul_le_mul_of_nonneg_right hu hh.le,Size.loss hv,
   mul_le_mul_of_nonneg_left hl hh.le]
namespace Frame
variable (f:Frame n a b J)
include f
lemma upper (hs:s=((side (2*n)).primeFactors.filter (fun q => out (q+1)≠1))):
   (J:ℝ)<10*(11/10)^s.card∧3^s.card≤J∧(∏ q∈s,out (q+1))∣J:=by
 subst s
 let s:=(side (2*n)).primeFactors
 let u:=s.filter (fun q => out (q+1)=1)
 let v:=s.filter (fun q => out (q+1)≠1)
 have hcost:(∏ q∈v,out (q+1))∣J:=
   (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans f.costs
 have h3 (q) (h:q∈v):3≤out (q+1):=by
   have:=(mem_filter.mp h).2
   have:=(out_clean (by omega:0<q+1)).1
   omega
 have hu:ratio u≤2:=by
   apply grid_ratio
   intro q hq
   obtain ⟨hq,he⟩:=mem_filter.mp hq
   obtain ⟨hp,h3,ho,_⟩:=f.factors hq
   exact ⟨hp,h3,by simpa only[he] using on_grid ho⟩
 have hv:ratio v≤(11/10)^v.card:=by
   rw[←prod_const]
   refine prod_le_prod (fun q h => ?_) (fun q h => ?_)
   · have hx:(1:ℝ)<q:=by exact_mod_cast (f.factors (mem_filter.mp h).1).1.one_lt
     exact div_nonneg (by positivity) (by linarith)
   have hq:=(mem_filter.mp h).1
   obtain ⟨hp,h₀,_,h5,_⟩:=f.factors hq
   have h11:11≤q:=by
     have:=h3 q h
     by_contra! hh
     exact (by decide +kernel:∀ i:Fin 11,i.val.Prime→3≤ i.val→ i.val≠5→
       ¬ 3≤out (i.val+1)) ⟨q,hh⟩ hp h₀ h5 this
   have hx:(11:ℝ)≤q:=by exact_mod_cast h11
   rw[div_le_iff₀ (by linarith:0<(q:ℝ)-1)]
   linarith
 refine ⟨?_,?_,hcost⟩
 · have hb:=ratio_bound f.hn f.quot
   have hr:ratio (2*n).primeFactors=5/2:=by
     rw[f.primes];norm_num[ratio]
   have he:ratio (side (2*n)).primeFactors=ratio u*ratio v:=
     (prod_filter_mul_prod_filter_not _ _ _).symm
   rw[support,ratio_union (coprime (by have:=f.gt;omega:0<2*n)).disjoint_primeFactors,
     hr,he] at hb
   have hh:0<ratio v:=ratio_pos fun _ h => (f.factors (mem_filter.mp h).1).1.one_lt
   change (J:ℝ)<10*(11/10)^v.card
   linarith only[hb,hv,mul_le_mul_of_nonneg_right hu hh.le]
 apply le_trans _ (leDvd f.pos hcost)
 rw[←prod_const]
 exact prod_le_prod' h3
lemma nine:J≤9:=by
 let v:=(side (2*n)).primeFactors.filter (fun q => out (q+1)≠1)
 obtain ⟨h,h3,hc⟩:=f.upper (s:=v) rfl
 have h2:v.card≤2:=by
   by_contra! he
   have:=powR (by decide:0<3) (show 3≤v.card by omega)
   have:=f.bound
   omega
 have h12:J≤12:=by
   have hj:(J:ℝ)<13:=h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀
     (by norm_num:(1:ℝ)≤11/10) h2) (by norm_num:(0:ℝ)≤10)).trans_lt (by norm_num))
   exact Nat.le_of_lt_succ (by exact_mod_cast hj:J<13)
 by_contra! hj
 let d:=∏ q∈v,out (q+1)
 have hd:¬ 2∣d∧¬ 5∣d:=by
   rw[show d=out (∏ q∈v,(q+1)) from (out_prod v (fun q => q+1)).symm]
   exact out_clean (prod_pos fun _ _ => by omega)
 have hl:=leDvd f.pos hc
 have ht:3^v.card≤d:=by
   rw[←prod_const]
   apply prod_le_prod'
   intro q hq
   have:=(mem_filter.mp hq).2
   have:=(out_clean (by omega:0<q+1)).1
   omega
 have hfin:(J=10∧d=1)∨(J=11∧(d=1∨d=11))∨(J=12∧(d=1∨d=3)):=by
   exact (by decide:∀ i k:Fin 13,10≤ i.val→¬ 2∣k.val→¬ 5∣k.val→ k.val∣i.val→
     (i.val=10∧k.val=1)∨(i.val=11∧(k.val=1∨k.val=11))∨
     (i.val=12∧(k.val=1∨k.val=3))) ⟨J,by omega⟩ ⟨d,by change d≤J at hl;omega⟩ hj hd.1 hd.2 hc
 have hne:v.card≠2:=by
   intro he
   have hv:=card_eq_two.mp he
   obtain ⟨q,r,hn,he⟩:=hv
   have heq:d=out (q+1)*out (r+1):=by unfold d;rw[he,prod_pair hn]
   have hq:out (q+1)≠1:=(mem_filter.mp (show q∈v by rw[he];simp)).2
   have hr:out (r+1)≠1:=(mem_filter.mp (show r∈v by rw[he];simp)).2
   rw[heq] at hfin
   have ht':=out_pos (by omega:0<q+1)
   have ht'':=out_pos (by omega:0<r+1)
   have hv₁:=leMulR (out (q+1)) ht''
   have hv₂:=leMulL (out (r+1)) ht'
   have h₃:=(out_clean (by omega:0<q+1)).1
   have h₄:=(out_clean (by omega:0<r+1)).1
   have hle:3*3≤out (q+1)*out (r+1):=mulBoth (by omega) (by omega)
   have h11:out (q+1)*out (r+1)=11:=by omega
   have hp:=(by decide:prN 11).eq_one_or_self_of_dvd (out (q+1))
     (by rw[←h11];exact dvd_mul_right _ _)
   rw[hp.resolve_left hq] at h11
   exact hr (cancelL (by decide:0<11) (by simpa using h11))
 rcases (show v.card=0∨v.card=1 by omega) with he|he
 · rw[he] at h
   exact (by exact_mod_cast hj:(10:ℝ)≤J).not_gt (by simpa using h)
 rw[he] at ht h
 have h11:11≤J:=by omega
 exact (by exact_mod_cast h11:(11:ℝ)≤J).not_gt (by linarith)
end Frame
end NR.Ten
namespace NR.Ten
open Finset Prefix
variable {n a b J q p k:ℕ}
namespace Frame
variable (f:Frame n a b J)
include f
lemma small (hp:p.Prime) (hd:p∣sigma (side (2*n))):p≤9:=by
 by_contra! h
 have:=f.cancel (x:=p)
   (by rw[Nat.dvd_prime hp];omega) (by rw[Nat.dvd_prime hp];omega) hd
 exact h.not_ge ((leDvd f.pos this).trans f.nine)
lemma short (hq:q∈(side (2*n)).primeFactors):
   (side (2*n)).factorization q=1∨(side (2*n)).factorization q=3:=by
 obtain ⟨_,h3,ho,_,he⟩:=f.factors hq
 have hl:(side (2*n)).factorization q+1∣12:=by
   apply Predecessors.cover h3 ho (by decide)
   intro p hp hd
   exact (by decide:∀ i:Fin 10,i.val.Prime→ i.val-1∣12)
     ⟨p,by have:=f.small hp (hd.trans (f.block_dvd hq));omega⟩ hp
 have hn:¬ 3∣(side (2*n)).factorization q+1:=by
   intro hd
   have hh:=f.odd_length hq (e:=2) (by decide) (by decide)
     hd (Lengths.subblock f.hn hq pr3 hd)
   have:=f.nine
   omega
 have hu:=leDvd (by decide:0<12) hl
 exact (by decide:∀ i:Fin 12,0< i.val→ i.val+1∣12→¬3∣i.val+1→
   i.val=1∨i.val=3) ⟨(side (2*n)).factorization q,by omega⟩ he hl hn
lemma square (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q=3):
   ∃ k:ℕ,0<k∧q^2+1=2*5^k:=by
 obtain ⟨_,h3,ho,_,_⟩:=f.factors hq
 have hd:q^2+1∣sigma (side (2*n)):=by
   have h:=f.block_dvd hq
   rw[he,show 3=2*1+1 by decide,block_odd_index,
     show block (q^2) 1=q^2+1 by simp[block,sum_range_succ,add_comm]] at h
   exact (dvd_mul_left _ _).trans h
 have hc:=out_clean (by omega:0<q^2+1)
 have hout:out (q^2+1)=1:=by
   by_contra h
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd h
   have hh:=hpd.trans out_dvd
   have hle:=f.small hp (hh.trans hd)
   have ht:3≤p:=by
     have:=hp.two_le
     have:p≠2:=fun h => hc.1 (h ▸ hpd)
     omega
   have h4:=four_dvd_of_square hp ht hh
   have:p≠5:=fun h => hc.2 (h ▸ hpd)
   exact (by decide:∀ i:Fin 10,i.val.Prime→3≤ i.val→4∣i.val-1→ i.val≠5→ False)
     ⟨p,by omega⟩ hp ht h4 this
 have h8:=odd_square_mod_eight ho
 unfold modN at h8
 have h2:part 2 (q^2+1)=2:=by
   have h1:=pr2.factorization_pos_of_dvd (by omega:q^2+1≠0) (by omega)
   have hn:¬2≤Nat.factorization (q^2+1) 2:=fun ht => by
     have:=(pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd (q^2+1) 2)
     omega
   rw[part,show Nat.factorization (q^2+1) 2=1 by omega,pow_one]
 have hu:=out_form (by omega:0<q^2+1)
 rw[h2] at hu
 rw[hout,mul_one,part] at hu
 refine ⟨_,?_,hu.symm⟩
 by_contra! hk
 rw[Nat.eq_zero_of_le_zero hk,pow_zero] at hu
 nlinarith
end Frame
lemma square_bound (hq:3≤q) (hk:0<k) (he:q^2+1=2*5^k)
   (ho:out (q+1)≤9):q+1≤72*k:=by
 have h5:¬ 5∣q+1:=by
   intro h
   have h0:5∣q^2+1:=he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self 5 hk.ne') _
   rw[Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod] at h0
   rw[show q%5=4 by omega] at h0
   contradiction
 have hb:=block_identity (by decide:1≤5) (k-1)
 rw[subAdd hk] at hb
 have hd:q+1∣8*block 5 (k-1):=by
   refine ⟨q-1,?_⟩
   rw[Nat.mul_sub,Nat.mul_one]
   change 4*block 5 (k-1)+1=5^k at hb
   nlinarith[subAdd (show q+1≤(q+1)*q by nlinarith)]
 have ht:=Six.two_length (e:=k-1) (by decide:3≤5) (by decide) (.inr (by decide))
 rw[subAdd hk] at ht
 have hpart:part 2 (q+1)∣8*k:=by
   have hn:=(block_pos 5 (k-1)).ne'
   have he':=(Nat.factorization_le_iff_dvd (by omega:q+1≠0)
     (mul_ne_zero (by decide) hn)).mpr hd
   apply dvd_trans (pow_dvd_pow 2 (he' 2))
   rw[Nat.ordProj_mul _ (by decide) hn,show 2^Nat.factorization 8 2=8 by decide +kernel]
   exact Nat.mul_dvd_mul_left 8 ht
 have hq':=out_form (by omega:0<q+1)
 rw[show part 5 (q+1)=1 by rw[part,facZero h5,pow_zero],
   mul_one] at hq'
 nlinarith only[hq',mulBoth (leDvd (by omega:0<8*k) hpart) ho]
lemma square_cases (hq:3≤q) (hk:0<k) (he:q^2+1=2*5^k)
   (ho:out (q+1)≤9):q=3∨q=7:=by
 have h:=square_bound hq hk he ho
 have hle:k<8:=by
   have H:∀ t:ℕ,8≤t→(72*t)^2<5^t:=by
     intro t ht
     induction t,ht using Nat.le_induction with
     | base => decide
     | succ t ht ih => rw[pow_succ 5];nlinarith
   by_contra! h'
   nlinarith[H _ h']
 have hq':Nat.sqrt (2*5^k-1)=q:=by rw[←he,addSub,Nat.sqrt_eq']
 have hcheck:∀ t:Fin 8,0<t.val→(Nat.sqrt (2*5^t.val-1))^2+1=2*5^t.val→
     Nat.sqrt (2*5^t.val-1)=3∨Nat.sqrt (2*5^t.val-1)=7:=by decide +kernel
 rw[←hq'] at he ⊢
 exact hcheck ⟨k,hle⟩ hk he
lemma Frame.shape (f:Frame n a b J) (hq:q∈(side (2*n)).primeFactors):
   (side (2*n)).factorization q=1∨
     ((side (2*n)).factorization q=3∧(q=3∨q=7)):=by
 rcases f.short hq with h|h
 · exact .inl h
 obtain ⟨k,hk,he⟩:=f.square hq h
 exact .inr ⟨h,square_cases (f.factors hq).2.1 hk he
   ((leDvd f.pos (f.individual hq)).trans f.nine)⟩
end NR.Ten
namespace NR.Six
open Prefix
variable {m a b J q i j:ℕ}
lemma four_order (hp:q.Prime) (h5:5≤q) (h₃:3∣q+1) (h₈:q%8=5):
   4∣orderOf (3:ZMod q)∧(3:ZMod q)^(q/2)= -1∧IsOfFinOrder (3:ZMod q):=by
 haveI:Fact q.Prime:=⟨hp⟩
 have hn:(3:ZMod q)≠0:=by
   have:=(ZMod.natCast_eq_zero_iff 3 q).not.mpr (Nat.not_dvd_of_pos_of_lt
     (by decide) (by omega:3<q))
   simpa using this
 have hc:=(three_character hp h5 h₃).not.mpr (by omega)
 have hf:=(ZMod.euler_criterion q hn).not.mp hc
 have ht:=ZMod.pow_card_sub_one_eq_one hn
 have ho:=orderOf_dvd_of_pow_eq_one ht
 refine ⟨?_,(ZMod.pow_div_two_eq_neg_one_or_one q hn).resolve_left hf,
   isOfFinOrder_iff_pow_eq_one.mpr ⟨q-1,by omega,ht⟩⟩
 obtain ⟨t,he⟩:=ho
 rcases parityN t with ⟨v,hv⟩|⟨v,hv⟩
 · rw[hv,mul_add] at he
   exact (hf (orderOf_dvd_iff_pow_eq_one.mp ⟨v,by omega⟩)).elim
 rw[hv,mul_add,mul_one,mul_left_comm] at he
 have h:2∣orderOf (3:ZMod q):=by omega
 obtain ⟨u,hu⟩:=h
 rw[hu] at he ⊢
 rw[mul_assoc 2 u v] at he
 omega
lemma first_level (hp:q.Prime) (h₈:q%8=5) (he:q+1=2*3^j):
   q=5∨j%4=3:=by
 have h4:3^j ≡ 3 [MOD 4]:=by unfold modN;omega
 have hj:Odd j:=by
   rcases parityN j with h|h
   · obtain ⟨t,ht⟩:=h
     rw[ht,←two_mul,pow_mul] at h4
     have h':=((show 3^2 ≡ 1 [MOD 4] by decide).pow t).symm.trans h4
     rw[one_pow] at h'
     contradiction
   exact h
 have hj':=oddMod.mp hj
 by_cases h:j%4=3
 · exact .inr h
 have h1:j=4*(j/4)+1:=by omega
 have h3:3^j ≡ 3 [MOD 5]:=by
   rw[h1,pow_succ,pow_mul]
   simpa using (((show 3^4 ≡ 1 [MOD 5] by decide).pow (j/4)).mul_right 3)
 have hd:5∣q:=by unfold modN at h3;omega
 exact .inl ((Nat.prime_dvd_prime_iff_eq pr5 hp).mp hd).symm
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma one_index (he:q+1=2*3^j):(m:ZMod q)*3^(j*a)=3^b:=by
 have h:(2:ZMod q)*3^j=1:=by
   have h₁:2*3^j ≡ 1 [MOD q]:=by rw[←he];exact Nat.add_modEq_right_iff.mpr (dvd_refl q)
   simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr h₁
 rw[f.form,castMul,castPow,castPow,castN,castN,
   mul_right_comm,pow_mul,←mul_pow,h,one_pow,one_mul]
lemma lower_index (hq:q∈(m-1).primeFactors) (he:q+1=2*3^j) (h₈:q%8=5):
   j*a ≡ b [MOD 4]:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.lower_subset hq)
 have h₃:3∣q+1:=he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3
   (show j≠0 by intro h;rw[h,pow_zero] at he;omega)) _
 have ht:=f.one_index he
 rw[lower_one (by have:=f.gt;omega) hq,one_mul] at ht
 obtain ⟨h4,_,hi⟩:=four_order hp h5 h₃ h₈
 exact (hi.pow_eq_pow_iff_modEq.mp ht).of_dvd h4
lemma upper_index (hq:q∈(m+1).primeFactors) (he:q+1=2*3^j) (h₈:q%8=5):
   j*a+2 ≡ b [MOD 4]:=by
 obtain ⟨hp,h5,_,_,_⟩:=f.factors (f.upper_subset hq)
 have h₃:3∣q+1:=he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3
   (show j≠0 by intro h;rw[h,pow_zero] at he;omega)) _
 obtain ⟨h4,hn,hi⟩:=four_order hp h5 h₃ h₈
 have ht:=f.one_index he
 rw[upper_neg hq,←hn,mul_comm,←pow_add] at ht
 exact (Nat.ModEq.add_left _ (show 2 ≡ q/2 [MOD 4] by unfold modN;omega)).trans
   ((hi.pow_eq_pow_iff_modEq.mp ht).of_dvd h4)
lemma opposite (h₈:q%8=5) (he:q+1=2*3^j) (hne:q≠5):
   ¬ (q∈(m-1).primeFactors∧5∈(m-1).primeFactors)∧
   ¬ (q∈(m+1).primeFactors∧5∈(m+1).primeFactors):=by
 have h (hq:q∈(side m).primeFactors) (hh:j*a ≡ 1*a [MOD 4]):False:=by
   obtain ⟨hp,h5,_,_,_⟩:=f.factors hq
   have ht:j ≡ 3 [MOD 4]:=(first_level hp h₈ he).resolve_left hne
   have ha:=(ht.mul_right a).symm.trans hh
   unfold modN at ha
   have:=oddMod.mp f.ao
   omega
 constructor
 · rintro ⟨hq,h5⟩
   exact h (f.lower_subset hq)
     ((f.lower_index hq he h₈).trans (f.lower_index (j:=1) h5 rfl rfl).symm)
 rintro ⟨hq,h5⟩
 exact h (f.upper_subset hq) (Nat.ModEq.add_right_cancel'
   2 ((f.upper_index hq he h₈).trans (f.upper_index (j:=1) h5 rfl rfl).symm))
end BothOdd
end NR.Six
namespace NR.Six
open Finset Prefix
variable {m a b J q i j:ℕ}
lemma binary_index (he:q+1=2^i):index q=i:=by
 rw[index,he,Nat.factorization_pow_self pr2]
lemma binary_odd (hp:q.Prime) (h5:5≤q) (he:q+1=2^i):Odd i:=by
 apply Nat.not_even_iff_odd.mp
 intro hh
 obtain ⟨x,hx⟩:=square_of_even hh 2
 exact no_square_succ hp h5 (he.trans hx)
lemma binary_three (h5:5≤q) (he:q+1=2^i):3≤ i:=by
 by_contra! h
 have:=powR (by decide:0<2) (show i≤2 by omega)
 omega
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma options (hq:q∈(side m).primeFactors):
   (∃ i,q+1=2^i)∨(∃ j,q+1=2*3^j∧q%8=5)∨
   (∃ i j,q+1=2^(i+2)*3^j∧3∣q+1):=by
 obtain ⟨i,j,he⟩:=f.all_regular hq
 by_cases hj:j=0
 · exact .inl ⟨i+1,by simpa[hj] using he⟩
 have hd:3∣q+1:=he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hj) _
 right
 cases i with
 | zero =>
   have ho:Odd (3^j):=Odd.pow (by decide:Odd 3)
   have ht:=oddMod.mp ho
   have hn:q%8≠1:=f.no_one hq hd
   rw[pow_one] at he
   have h₀:q%4=1:=by omega
   exact .inl ⟨j,he,by omega⟩
 | succ i => exact .inr ⟨i,j,he,hd⟩
lemma lower_tail (h5:5∈(m-1).primeFactors) (hq:q∈(m-1).primeFactors)
   (hne:q≠5):3≤ index q:=by
 have hs:=f.lower_subset hq
 rcases f.options hs with ⟨i,he⟩|⟨j,he,h₈⟩|⟨i,j,he,h₃⟩
 · rw[binary_index he]
   exact binary_three (f.factors hs).2.1 he
 · exact ((f.opposite h₈ he hne).1 ⟨hq,h5⟩).elim
 have h4:4∣q+1:=he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2
   (show 2≤ i+2 by omega)) _
 have h8:=f.lower_class hq h₃ (by omega)
 exact (pr2.pow_dvd_iff_le_factorization (by omega:q+1≠0)).mp (by omega)
lemma five_upper (ha:3≤a):5∈(m+1).primeFactors:=by
 have h₅:=f.has_five
 have hm:=f.gt
 rw[side_eq,Nat.primeFactors_mul (by omega) (by omega),mem_union] at h₅
 refine h₅.resolve_left ?_
 intro h5
 let s:=(m-1).primeFactors.erase 5
 have hh:=signed_index (s:=s) (k:=3) (fun q hq =>
   f.lower_tail h5 (mem_erase.mp hq).2 (mem_erase.mp hq).1)
 have he:=f.lower_prod
 rw[←mul_prod_erase _ (fun r => r) h5] at he
 change 5*(∏ q∈s,q)=m-1 at he
 have h8:8∣m:=f.twopow.mpr ha
 rw[signed,prod_neg,←castProd (fun r => r)] at hh
 rcases parityN s.card with h|h
 · rw[h.neg_one_pow,one_mul,Int.modEq_iff_dvd] at hh
   omega
 rw[h.neg_one_pow,Int.modEq_iff_dvd] at hh
 omega
lemma upper_shape (ha:3≤a) (hq:q∈(m+1).primeFactors) (hne:q≠5):
   (Odd (index q)∧q+1=2^index q)∨∃ j,q+1=4*3^j:=by
 have hs:=f.upper_subset hq
 rcases f.options hs with ⟨i,he⟩|⟨j,he,h₈⟩|⟨i,j,he,h₃⟩
 · rw[binary_index he]
   exact .inl ⟨binary_odd (f.factors hs).1 (f.factors hs).2.1 he,he⟩
 · exact ((f.opposite h₈ he hne).2 ⟨hq,f.five_upper ha⟩).elim
 have h4:4∣q+1:=he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2
   (show 2≤ i+2 by omega)) _
 have h8:=f.upper_class hq h₃ (by omega)
 have hi:i=0:=by
   by_contra! h
   have h₀:8∣q+1:=he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2
     (show 3≤ i+2 by omega)) _
   omega
 exact .inr ⟨j,by rwa[hi] at he⟩
end BothOdd
end NR.Six
namespace NR.Six
open Finset
variable {T u v r:ℕ} {s:Finset ℕ}
private theorem bad_digit (h:signed s ≡ 1-2^u*3 [ZMOD 2^(u+2)])
   (hm:∀ q∈s,Odd (index q)∧q+1=2^index q):False:=by
 have hl:¬∀ q∈s,u+1≤ index q:=by
   intro hh
   have he:=(signed_index hh).symm.trans
     (h.of_dvd (pow_dvd_pow 2 (show u+1≤u+2 by omega)))
   rw[Int.modEq_iff_dvd,show (1:ℤ)-2^u*3-1=-(2^u*3) by ring,dvd_neg,pow_succ] at he
   exact (by decide:¬(2:ℤ)∣3) (Int.dvd_of_mul_dvd_mul_left (by positivity) he)
 push Not at hl
 obtain ⟨q,hq,hmin⟩:=exists_min_image s index (by obtain ⟨x,hx,_⟩:=hl;exact ⟨x,hx⟩)
 have le:index q≤u:=by
   obtain ⟨x,hx,lt⟩:=hl
   have:=hmin x hx
   omega
 have hinj (x:ℕ) (hx:x∈s) (hi:index x=index q):x=q:=by
   have h₁:=(hm x hx).2
   rw[hi,←(hm q hq).2] at h₁
   omega
 have eq:index q=u:=by
   by_contra hh
   have h0:signed s ≡ 1 [ZMOD 2^(index q+1)]:=by
     refine (h.of_dvd (pow_dvd_pow 2 (show index q+1≤u+2 by omega))).trans ?_
     rw[Int.modEq_iff_dvd,show (1:ℤ)-(1-2^u*3)=2^u*3 by ring]
     exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
   obtain ⟨x,hx,ne,e⟩:=index_twice h0 hq rfl hmin
   exact ne (hinj x hx e)
 have ht:=signed_index (s:=s.erase q) (k:=u+2) (by
   intro x hx
   obtain ⟨hne,hx⟩:=mem_erase.mp hx
   have:=hmin x hx
   have:=oddMod.mp (hm x hx).1
   have:=oddMod.mp (hm q hq).1
   have:=mt (hinj x hx) hne
   omega)
 rw[signed_erase hq] at h
 have hh:=(ht.mul_left (-(q:ℤ))).symm.trans h
 have hq':(q:ℤ)+1=2^u:=by rw[←eq];exact_mod_cast (hm q hq).2
 rw[Int.modEq_iff_dvd,show (1:ℤ)-2^u*3 - -↑q*1=-(2^u*2) by linarith,dvd_neg,pow_add] at hh
 exact (by decide:¬(2:ℤ)^2∣2) (Int.dvd_of_mul_dvd_mul_left (by positivity) hh)
private theorem three_odd (hv:Odd v):(3:ℤ)^v ≡ 3 [ZMOD 8]:=by
 obtain ⟨z,hz⟩:=hv
 rw[hz,pow_succ,pow_mul]
 simpa using ((show (3:ℤ)^2 ≡ 1 [ZMOD 8] by decide).pow z).mul_right 3
lemma no_binary_quotient (hu:Odd u) (hv:Odd v) (hr:4≤r)
   (ht:T=2^u*3^v) (he:(T+1)*(∏ q∈s,q)=T^r+1)
   (hm:∀ q∈s,5≤ index q∧Odd (index q)∧q+1=2^index q):False:=by
 have hp:=hu.pos
 have hT:(T:ℤ)=2^u*3^v:=by exact_mod_cast ht
 have hD:((T:ℤ)+1)*↑(∏ q∈s,q)=(T:ℤ)^r+1:=by exact_mod_cast he
 have hd:(2:ℤ)^u∣T:=hT ▸ dvd_mul_right _ _
 have h16:(16:ℤ)∣(T:ℤ)^r:=
   (pow_dvd_pow 2 (show 4≤r from hr)).trans
     (pow_dvd_pow_of_dvd ((pow_dvd_pow 2 (show 1≤u by omega)).trans hd) r)
 have hh:=(signed_index (s:=s) (k:=4) (by
   intro q hq
   exact le_trans (by decide) (hm q hq).1)).mul_left ((T:ℤ)+1)
 rw[signed,prod_neg,←castProd (fun q => q),mul_one] at hh
 have hu1 (h:u=1):(T:ℤ) ≡ 6 [ZMOD 16]:=by
   rw[hT,h,pow_one]
   exact (three_odd hv).mul_left' (c:=2)
 have par:Even s.card∧2≤u:=by
   rcases parityN s.card with ho|ho
   · rw[ho.neg_one_pow,one_mul,hD,Int.modEq_iff_dvd] at hh
     refine ⟨ho,?_⟩
     by_contra! h
     have:=hu1 (by omega)
     rw[Int.modEq_iff_dvd] at this
     omega
   rw[ho.neg_one_pow,←mul_assoc,mul_neg_one,neg_mul,hD,Int.modEq_iff_dvd] at hh
   by_cases h:u=1
   · have:=hu1 h
     rw[Int.modEq_iff_dvd] at this
     omega
   have h4:(4:ℤ)∣T:=(pow_dvd_pow 2 (show 2≤u by omega)).trans hd
   omega
 have h2:(T:ℤ)^2 ≡ 0 [ZMOD 2^(u+2)]:=by
   rw[Int.modEq_zero_iff_dvd]
   refine dvd_trans ?_ (pow_dvd_pow_of_dvd hd 2)
   rw[←pow_mul]
   exact pow_dvd_pow _ (by omega)
 have hh':((T:ℤ)+1)*signed s ≡ 1 [ZMOD 2^(u+2)]:=by
   rw[signed,prod_neg,par.1.neg_one_pow,one_mul,←castProd (fun q => q),hD]
   simpa using (Int.modEq_zero_iff_dvd.mpr ((Int.modEq_zero_iff_dvd.mp h2).trans
     (pow_dvd_pow (T:ℤ) (show 2≤r by omega)))).add_right 1
 have hi:=hh'.mul_left (1-(T:ℤ))
 rw[←mul_assoc,show (1-(T:ℤ))*(↑T+1)=1-↑T^2 by ring,mul_one] at hi
 have hh₀:=(h2.sub_left 1).mul_right (signed s)
 rw[sub_zero,one_mul] at hh₀
 have ht':(T:ℤ) ≡ 2^u*3 [ZMOD 2^(u+2)]:=by
   rw[hT,pow_add]
   exact ((three_odd hv).of_dvd (by decide:(2:ℤ)^2∣8)).mul_left'
 exact bad_digit ((hh₀.symm.trans hi).trans (ht'.sub_left 1)) (fun q hq => (hm q hq).2)
end NR.Six
namespace NR.Six
open Prefix Finset
variable {a b m J T D r q j x p h:ℕ}
lemma reduce_power (e:x^h ≡ 1 [MOD p]) (j:ℕ):
   x^j ≡ x^(j%h) [MOD p]:=by
 calc
   _=x^(h*(j/h)+j%h):=by rw[Nat.div_add_mod]
   _ ≡ _ [MOD p]:=by rw[pow_add,pow_mul];simpa using (e.pow (j/h)).mul_right (x^(j%h))
lemma no_four (hr:r=11∨r=13∨r=19) (hp:q.Prime)
   (hq:r∣q-1) (he:q+1=4*3^j):False:=by
 have hq':=((modSub hp.one_lt.le).mpr hq).symm.add_right 1
 rw[he] at hq'
 have h (d) (h₀:3^d ≡ 1 [MOD r]):
     4*3^(j%d) ≡ 2 [MOD r]:=((reduce_power h₀ j).mul_left 4).symm.trans hq'
 rcases hr with rfl|rfl|rfl
 · exact (by decide:∀ i:Fin 5,¬ 4*3^i.val ≡ 2 [MOD 11])
     ⟨_,Nat.mod_lt j (by decide)⟩ (h 5 (by decide))
 · exact (by decide:∀ i:Fin 3,¬ 4*3^i.val ≡ 2 [MOD 13])
     ⟨_,Nat.mod_lt j (by decide)⟩ (h 3 (by decide))
 have hj:j%18=11:=(by decide:∀ i:Fin 18,4*3^i.val ≡ 2 [MOD 19]→ i.val=11)
   ⟨_,Nat.mod_lt j (by decide)⟩ (h 18 (by decide))
 have h37:=(reduce_power (by decide:3^18 ≡ 1 [MOD 37]) j).mul_left 4
 rw[hj,←he] at h37
 have hh:q+1 ≡ 1 [MOD 37]:=h37.trans (by decide)
 have:=(Nat.prime_dvd_prime_iff_eq (by decide:prN 37) hp).mp
   (Nat.add_modEq_right_iff.mp hh)
 omega
namespace BothOdd
variable (f:BothOdd m a b J)
include f
lemma primitive_upper (hr:r.Prime) (ho:Odd r) (hm:m=T^r)
   (hd:m+1=(T+1)*D) (hq:q∈D.primeFactors):r∣q-1:=by
 have hp:=pfPrime hq
 haveI:Fact q.Prime:=⟨hp⟩
 haveI:Fact r.Prime:=⟨hr⟩
 have hqm:=pfMono (show D∣m+1 by rw[hd];exact dvd_mul_left _ _)
   (by omega) hq
 have hx:(-(T:ZMod q))^r=1:=by
   have hh:=upper_neg hqm
   rw[hm,castPow] at hh
   rw[ho.neg_pow,hh,neg_neg]
 have h0:-(T:ZMod q)≠0:=by
   intro h
   rw[h,zero_pow hr.ne_zero] at hx
   exact zero_ne_one hx
 have h1:-(T:ZMod q)≠1:=by
   intro h
   have h1:q∣T+1:=by
     apply (ZMod.natCast_eq_zero_iff _ _).mp
     rw[Nat.cast_add,castOne,←h,add_neg_cancel]
   apply Nat.squarefree_iff_prime_squarefree.mp f.squarefree q hp
   rw[side_eq,hd]
   exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h1 (pfDvd hq)) _
 rw[←orderOf_eq_prime hx h1]
 exact ZMod.orderOf_dvd_card_sub_one h0
lemma no_power_of_no_four (hr:r.Prime) (h₁:11≤r)
   (hf:∀ q,q.Prime→ r∣q-1→∀ j:ℕ,q+1=4*3^j→ False)
   (ha:r∣a) (hb:r∣b):False:=by
 have haa:=leDvd f.ap ha
 have ho:=hr.odd_of_ne_two (by omega)
 obtain ⟨u,hu⟩:=ha
 obtain ⟨v,hv⟩:=hb
 have hou:Odd u:=Nat.Odd.of_mul_right (hu ▸ f.ao:Odd (r*u))
 have hov:Odd v:=Nat.Odd.of_mul_right (hv ▸ f.bo:Odd (r*v))
 let T:=2^u*3^v
 have hm:m=T^r:=by
   rw[f.form,hu,hv,mul_comm r u,mul_comm r v,pow_mul,pow_mul,←mul_pow]
 have hT:T+1∣m+1:=by
   have:=Odd.add_dvd_pow_add_pow (T:ℤ) (1:ℤ) ho
   rw[one_pow] at this
   rw[hm]
   exact_mod_cast this
 obtain ⟨D,hd⟩:=hT
 have hd':D∣m+1:=by rw[hd];exact dvd_mul_left _ _
 have he:=f.sub_prod (hd'.trans (show m+1∣side m by rw[side_eq];exact dvd_mul_left _ _))
 apply no_binary_quotient (s:=D.primeFactors) (T:=T) hou hov (show 4≤r by omega) rfl
   (by rw[he,←hd,←hm])
 intro q hq
 have hp:=pfPrime hq
 have hqr:=f.primitive_upper hr ho hm hd hq
 have hi:=leDvd (Nat.sub_pos_of_lt hp.one_lt) hqr
 rcases f.upper_shape (by omega) (pfMono hd' (by omega) hq) (by omega)
   with hh|⟨j,he⟩
 · refine ⟨?_,hh⟩
   have:=oddMod.mp hh.1
   by_contra! h
   have hle:=powR (by decide:0<2) (show index q≤3 by omega)
   rw[←hh.2] at hle
   omega
 exact (hf q hp hqr j he).elim
lemma no_power (hr:r=11∨r=13∨r=19) (ha:r∣a) (hb:r∣b):False:=
 f.no_power_of_no_four (by rcases hr with rfl|rfl|rfl <;> decide) (by omega)
   (fun _ hp hd _ he => no_four hr hp hd he) ha hb
end BothOdd
end NR.Six
namespace NR.Ten
open Prefix Finset
variable {n a b J q u v x y:ℕ}
lemma sigma_ratio (hd:x∣y) (hy:0<y):y*sigma x≤x*sigma y:=by
 obtain ⟨z,rfl⟩:=hd
 have hz:=posL hy
 have hs:x.divisors.image (fun t => z*t) ⊆ (x*z).divisors:=by
   intro d hd
   obtain ⟨t,ht,rfl⟩:=mem_image.mp hd
   refine Nat.mem_divisors.mpr ⟨?_,hy.ne'⟩
   rw[mul_comm z]
   exact Nat.mul_dvd_mul_right (Nat.mem_divisors.mp ht).1 z
 have hi:Set.InjOn (fun t => z*t) (x.divisors:Set ℕ):=
   fun _ _ _ _ h => cancelL hz h
 rw[mul_assoc]
 apply mulL
 rw[sigma,Finset.mul_sum]
 exact (show (∑ d∈x.divisors,z*d) = ∑ d∈x.divisors.image (fun t => z*t),d from
   (sum_image (f:=fun d => d) hi).symm).le.trans (sum_le_sum_of_subset hs)
namespace Frame
variable (f:Frame n a b J)
include f
lemma ten:10≤2*n:=by
 have:=f.gt
 have:=f.five
 omega
lemma square_form:(2*n)^2=4^a*25^b:=by
 rw[f.form,mul_pow,←pow_mul,←pow_mul,mul_comm a,mul_comm b,pow_mul,pow_mul]
 rfl
lemma divides:q∣side (2*n)↔4^a*25^b ≡ 1 [MOD q]:=by
 rw[side,←modSub (by have:=f.ten;nlinarith:1≤(2*n)^2),f.square_form]
 exact Nat.ModEq.comm
lemma member (hp:q.Prime):q∈(side (2*n)).primeFactors↔
   4^a*25^b ≡ 1 [MOD q]:=by
 rw[memPF,←f.divides]
 exact ⟨fun h => h.2.1,fun hd => ⟨hp,hd,(side_pos f.gt).ne'⟩⟩
lemma three:3∈(side (2*n)).primeFactors:=by
 apply (f.member pr3).mpr
 simpa using ((by decide:4 ≡ 1 [MOD 3]).pow a).mul ((by decide:25 ≡ 1 [MOD 3]).pow b)
lemma lower (hd:x∣side (2*n)):
   5*sigma x*((2*n)^2-1)≤x*J*(2*n)^2:=by
 have h:=mulL 5 (sigma_ratio hd (side_pos f.gt))
 rw[←mul_assoc 5 x,mul_comm 5 x,mul_assoc,f.equation] at h
 unfold side at h
 nlinarith only[h]
lemma seven:7≤J:=by
 have h:=f.lower (pfDvd f.three)
 rw[sigma_prime pr3] at h
 have ht:=powL f.ten 2
 by_contra! h'
 have:=mulR ((2*n)^2) (show 3*J≤18 by omega)
 omega
lemma ninth:9∣side (2*n)↔a%3=b%3:=by
 have hr:=(Six.reduce_power (by decide:4^3 ≡ 1 [MOD 9]) a).mul
   (Six.reduce_power (by decide:25^3 ≡ 1 [MOD 9]) b)
 have hc:=(by decide:∀ i j:Fin 3,4^i.val*25^j.val ≡ 1 [MOD 9]↔i.val=j.val)
   ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
 rw[f.divides]
 exact ⟨fun h => hc.mp (hr.symm.trans h),fun h => hr.trans (hc.mpr h)⟩
lemma thirds:(side (2*n)).factorization 3=if a%3=b%3 then 3 else 1:=by
 have h:=(pr3.pow_dvd_iff_le_factorization (side_pos f.gt).ne' (k:=2)).symm
 have hh:2≤(side (2*n)).factorization 3↔a%3=b%3:=h.trans f.ninth
 have:=f.short f.three
 split <;> omega
lemma cube_data (ha:a=3*u) (hb:b=3*v):
   J=9∧(side (2*n)).factorization 3=3∧Odd (u+v):=by
 have h9:=f.ninth.mpr (by rw[ha,hb];simp)
 have h7:7∣side (2*n):=by
   rw[f.divides,ha,hb,pow_mul,pow_mul]
   simpa using ((by decide:4^3 ≡ 1 [MOD 7]).pow u).mul ((by decide:25^3 ≡ 1 [MOD 7]).pow v)
 have he:=f.thirds
 rw[if_pos (f.ninth.mp h9)] at he
 have h27:=(pr3.pow_dvd_iff_le_factorization (side_pos f.gt).ne').mpr he.ge
 have h:=f.lower ((by decide:copN (3^3) 7).mul_dvd_of_dvd_of_dvd h27 h7)
 rw[sigma_mul (by decide:copN (3^3) 7),sigma_prime_pow pr3,
   show block 3 3=40 by decide +kernel,sigma_prime (by decide:prN 7)] at h
 have hj:J=9:=by
   have ht:=powL f.ten 2
   have:=f.nine
   by_contra h'
   have:=mulR ((2*n)^2) (show (3^3*7)*J≤1512 by omega)
   omega
 refine ⟨hj,he,?_⟩
 by_contra hc
 obtain ⟨d,hd⟩:=Nat.not_odd_iff_even.mp hc
 have h13:13∈(side (2*n)).primeFactors:=by
   rw[f.member (by decide),ha,hb,pow_mul,pow_mul]
   have hh:=((by decide:4^3 ≡ 12 [MOD 13]).pow u).mul
     ((by decide:25^3 ≡ 12 [MOD 13]).pow v)
   rw[←pow_add,hd,←two_mul,pow_mul] at hh
   exact hh.trans (by simpa using (by decide:12^2 ≡ 1 [MOD 13]).pow d)
 have ht:=f.individual h13
 rw[hj] at ht
 exact (by decide +kernel:¬out (13+1)∣9) ht
end Frame
end NR.Ten
namespace NR.Lengths
open Finset Prefix Predecessors
variable {n J P q ℓ e d:ℕ}
lemma lift_block (hq:1<q) (hd:0<d) (hl:ℓ.Prime)
   (h:d*ℓ∣e+1):block (q^d) (ℓ-1)∣block q e:=by
 obtain ⟨k,hk⟩:=h
 have hk0:=posL (show 0<d*ℓ*k by omega)
 rw[mul_assoc] at hk
 rw[OddPower.split_block hq hd (mul_pos hl.pos hk0) hk]
 apply dvd_mul_of_dvd_right
 exact Size.prime_block (one_lt_pow₀ hq hd.ne') hl
   (by rw[subAdd (mul_pos hl.pos hk0)];exact dvd_mul_right _ _)
lemma lift_width (ho:Odd q) (hq:1<q) (hp2:Odd P)
   (hd:0<d) (h:(q:ZMod P)^d=1):2*P<q^d:=by
 have hqd:=one_lt_pow₀ hq hd.ne'
 have hmod:P∣q^d-1:=by
   rw[←modSub hqd.le]
   exact (ZMod.natCast_eq_natCast_iff _ _ P).mp (by simpa using h.symm)
 have h2:2∣q^d-1:=by have:=oddMod.mp (ho.pow (n:=d));omega
 exact lt_of_le_of_lt (leDvd (by omega)
   ((Nat.coprime_two_left.mpr hp2).mul_dvd_of_dvd_of_dvd h2 hmod)) (by omega:q^d-1<q^d)
lemma no_lift_wide (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth (2*P) (2*n))
   (hp:P.Prime) (h7:7≤P) (hq:q∈(side (2*n)).primeFactors)
   (hs:P∣block q ((side (2*n)).factorization q)):
   ¬ P∣(side (2*n)).factorization q+1:=by
 intro hP
 obtain ⟨h3,ho⟩:=factor_three (Joint.side_odd (by omega)) hq
 have hq':1<q:=by omega
 obtain ⟨h1,h2⟩:=block_order hq' hp hs
 let d:=orderOf (q:ZMod P)
 have hd:0<d:=Nat.pos_of_dvd_of_pos h1 (Nat.succ_pos _)
 have hc:P.Coprime (P-1):=hp.coprime_iff_not_dvd.mpr fun h =>
   (by have:=leDvd (by omega) h;omega)
 have hlarge:=lift_width ho hq' (hp.odd_of_ne_two (by omega)) hd (pow_orderOf_eq_one _)
 apply wide hn hj hm hp h7 hlarge
 rw[sigma_blocks (side_pos (by omega))]
 exact (lift_block hq' hd hp ((hc.of_dvd_right h2).symm.mul_dvd_of_dvd_of_dvd h1 hP)).trans
   (dvd_prod_of_mem _ hq)
lemma no_lift (hn:1<n) (hj:QuotientAt (2*n) J) (hm:Smooth P (2*n))
   (hp:P.Prime) (ho:Odd P) (hd:P∣2*n)
   (hq:q∈(side (2*n)).primeFactors)
   (hs:P∣block q ((side (2*n)).factorization q)):
   ¬ P∣(side (2*n)).factorization q+1:=by
 by_cases h3:P=3
 · subst P
   rw[three_length hn hj hm hd hq]
   decide
 by_cases h5:P=5
 · subst P
   exact five_length hn hj hm hq
 have h7:7≤P:=by have:=hp.two_le;have:=oddMod.mp ho;omega
 exact no_lift_wide hn hj (fun p h => (hm p h).trans (by omega)) hp h7 hq hs
end NR.Lengths
namespace NR.Joint
open Finset Cut Prefix
variable {m J n:ℕ} {s t:Finset ℕ}
lemma all_eq (hm:2< m):AllPrimes m=support m:=by
 rw[AllPrimes,support,side_eq,Nat.primeFactors_mul (by omega) (by omega)]
 exact union_right_comm _ _ _ |>.trans (by rw[union_comm])
lemma contains_three (hm:2< m):3∈support m:=by
 rw[←all_eq hm,AllPrimes,mem_union,mem_union,memPF,memPF,
   memPF]
 by_cases h:m%3=0
 · exact .inl (.inr ⟨pr3,by omega,by omega⟩)
 by_cases h₁:m%3=1
 · exact .inl (.inl ⟨pr3,by omega,by omega⟩)
 exact .inr ⟨pr3,by omega,by omega⟩
end NR.Joint
namespace NR.Fermat
open Finset Prefix OddPower Predecessors
variable {q p n a b J x e:ℕ}
structure Frame (n p a b J:ℕ):Prop where
 hn:1<n
 ha:0<a
 hb:0<b
 form:2*n=2^a*p^b
 pp:p.Prime
 big:17≤p
 pred:∃ t:ℕ,p-1=2^t
 quot:QuotientAt (2*n) J
def regular (p q:ℕ):Prop:=∃ i j:ℕ,q+1=2^(i+1)*p^j
noncomputable def exceptions (p:ℕ) (s:Finset ℕ):Finset ℕ:=by
 classical
 exact s.filter fun q => ¬ regular p q
@[simp] theorem mem_exceptions {s:Finset ℕ}:
   q∈exceptions p s↔q∈s∧¬ regular p q:=by
 classical
 simp[exceptions]
lemma regular_of_smooth (hp:p.Prime) (ho:Odd q)
   (h:∀ r:ℕ,r.Prime→ r∣q+1→ r=2∨r=p):regular p q:=by
 let z:=rest p (rest 2 (q+1))
 have hz:z=1:=by
   by_contra hn
   obtain ⟨r,hr,hd⟩:=Nat.exists_prime_and_dvd hn
   have h₂:=hd.trans (rest_dvd p (rest 2 (q+1)))
   rcases h r hr (h₂.trans (rest_dvd 2 _)) with rfl|rfl
   · exact ordND pr2 (by omega:q+1≠0) h₂
   exact ordND hp (rest_pos _ (by omega:0<q+1)).ne' hd
 have he:=part_rest p (rest 2 (q+1))
 rw[show rest p (rest 2 (q+1))=1 from hz,mul_one] at he
 have h₂:=pr2.factorization_pos_of_dvd (by omega:q+1≠0)
   (by have:=oddMod.mp ho;omega)
 refine ⟨(q+1).factorization 2-1,(rest 2 (q+1)).factorization p,?_⟩
 rw[subAdd h₂]
 exact ((congrArg (part 2 (q+1)*·) he).trans (part_rest 2 (q+1))).symm
namespace Frame
variable (f:Frame n p a b J)
include f
lemma gt:2<2*n:=by have:=f.hn;omega
lemma pos:0<J:=quotient_pos f.hn f.quot
lemma primes:(2*n).primeFactors={2,p}:=by
 rw[f.form,Nat.primeFactors_mul (by positivity) (pow_ne_zero _ f.pp.ne_zero),
   Nat.primeFactors_prime_pow f.ha.ne' pr2,
   Nat.primeFactors_prime_pow f.hb.ne' f.pp]
 simp
lemma smooth:Smooth p (2*n):=by
 simp[Smooth,f.primes,f.pp.two_le]
lemma pd:p∣2*n:=by rw[f.form];exact dvd_mul_of_dvd_right (dvd_pow_self p f.hb.ne') _
lemma three:3∈(side (2*n)).primeFactors:=by
 have hh:=Joint.contains_three f.gt
 rw[support,f.primes] at hh
 exact (mem_union.mp hh).resolve_left (by simp;have:=f.big;omega)
lemma equation:4*p*sigma (side (2*n))=J*(p-1)*(2*n)^2:=by
 have h2:2≠p:=by have:=f.big;omega
 have ht:=Nat.totient_mul_prod_primeFactors (2*n)
 rw[f.primes,prod_pair h2,prod_pair h2,show 2-1=1 by rfl,one_mul] at ht
 have hq:=f.quot
 unfold QuotientAt at hq
 rw[side_eq,sigma_mul (neighbors_coprime f.hn)]
 nlinarith only[congrArg (fun x => x*J*(2*n)) ht,congrArg (fun x => x*(2*p)) hq]
lemma cancel (h2:¬2∣x) (hp:¬p∣x) (hd:x∣sigma (side (2*n))):x∣J:=by
 obtain ⟨t,ht⟩:=f.pred
 have hc:=(pr2.coprime_iff_not_dvd.mpr h2).symm
 have hm:x.Coprime (2*n):=by
   rw[f.form]
   exact (hc.pow_right a).mul_right ((f.pp.coprime_iff_not_dvd.mpr hp).symm.pow_right b)
 have ht':x.Coprime (p-1):=ht.symm ▸ hc.pow_right t
 apply ht'.dvd_of_dvd_mul_right
 apply (hm.pow_right 2).dvd_of_dvd_mul_right
 rw[←f.equation]
 exact dvd_mul_of_dvd_right hd _
lemma factors (hq:q∈(side (2*n)).primeFactors):
   q.Prime∧3≤q∧Odd q∧0<(side (2*n)).factorization q:=by
 have hp:=pfPrime hq
 obtain ⟨h3,ho⟩:=factor_three (Joint.side_odd (by have:=f.hn;omega)) hq
 exact ⟨hp,h3,ho,hp.factorization_pos_of_dvd (side_pos f.gt).ne' (pfDvd hq)⟩
lemma block_dvd (hq:q∈(side (2*n)).primeFactors):
   block q ((side (2*n)).factorization q)∣sigma (side (2*n)):=by
 rw[sigma_blocks (side_pos f.gt)]
 exact dvd_prod_of_mem _ hq
lemma odd_length (hq:q∈(side (2*n)).primeFactors) (he:2≤e) (ho:Odd (e+1))
   (hl:e+1∣(side (2*n)).factorization q+1):
   block q e∣J∧¬2∣block q e∧¬p∣block q e∧13≤block q e:=by
 obtain ⟨hp,h3,hodd,_⟩:=f.factors hq
 have h₂:¬2∣block q e:=by
   intro h
   have hd:=block_at_one (show q ≡ 1 [MOD 2] from oddMod.mp hodd) e
   exact ho.not_two_dvd_nat (modZero.mp (hd.symm.trans h.modEq_zero_nat))
 have hd:block q e∣block q ((side (2*n)).factorization q):=by
   obtain ⟨d,h⟩:=hl
   rw[split_block hp.one_lt (Nat.succ_pos e)
     (show 0<d from posL (by omega:0<(e+1)*d)) h]
   exact dvd_mul_right _ _
 have hₚ:¬p∣block q e:=by
   intro h
   obtain ⟨t,ht⟩:=f.pred
   have hc:(e+1).Coprime (p-1):=ht.symm ▸ (Nat.coprime_two_right.mpr ho).pow_right t
   have h1:=block_order_one hp.one_lt f.pp hc h
   have hq':=((modSub hp.one_lt.le).mpr h1).symm
   have hh:=block_at_one hq' e
   exact Lengths.no_lift f.hn f.quot f.smooth f.pp (f.pp.odd_of_ne_two (by have:=f.big;omega))
     f.pd hq (h.trans hd) ((modZero.mp (hh.symm.trans h.modEq_zero_nat)).trans hl)
 refine ⟨f.cancel h₂ hₚ (hd.trans (f.block_dvd hq)),h₂,hₚ,?_⟩
 have hh:block q 2≤block q e:=sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
   (fun _ _ _ => nonnegN _)
 apply le_trans _ hh
 simp only[block,sum_range_succ,sum_range_zero,pow_zero,pow_one]
 nlinarith
end Frame
end NR.Fermat
namespace NR.Fermat
open Finset Size
variable {s t:Finset ℕ} {p q L:ℕ}
lemma shifted (hL:2<L) (ht:∀ x∈t,1<x)
   (hs:∀ q∈s,∃ z:ℕ,0<z∧z.primeFactors ⊆ t∧q+1=L*z):
   ratio s*((L:ℝ)-1-ratio t)≤(L:ℝ)-1:=by
 let F:=fun q:ℕ => (q+1)/L
 have he (q) (hq:q∈s):0<F q∧(F q).primeFactors ⊆ t∧q+1=L*F q:=by
   obtain ⟨z,hz,hsub,he⟩:=hs q hq
   have hf:F q=z:=by unfold F;rw[he,Nat.mul_div_cancel_left _ (by omega)]
   rw[hf]
   exact ⟨hz,hsub,he⟩
 have hv (q) (hq:q∈s):1<q∧(L-1)*F q≤q:=by
   obtain ⟨hz,_,heq⟩:=he q hq
   have:=leMulR L hz
   rw[Nat.sub_mul,one_mul]
   omega
 have hi:Set.InjOn F (s:Set ℕ):=by
   intro a ha b hb hab
   have:=(he a ha).2.2
   rw[hab] at this
   have:=(he b hb).2.2
   omega
 have hr:=Lengths.recip_smooth (s:=s.image F) (by
   intro d hd
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hd
   exact ⟨(he q hq).1,(he q hq).2.1⟩) ht
 rw[sum_image hi] at hr
 have hb:((L:ℝ)-1)*(∑ q∈s,(q:ℝ)⁻¹)≤ratio t:=by
   apply le_trans _ hr
   rw[mul_sum]
   apply sum_le_sum
   intro q h
   have hp:=(hv q h).1
   have hf:=(he q h).1
   rw[←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
     ←castOne (R:=ℝ),←castSub (by omega:1≤L)]
   exact_mod_cast (hv q h).2
 have hh:=fun q h => (hv q h).1
 have hL':(2:ℝ)<L:=by exact_mod_cast hL
 nlinarith only[mul_le_mul_of_nonneg_right (loss hh) (by linarith:(0:ℝ)≤L-1),
   mul_le_mul_of_nonneg_left hb (ratio_pos hh).le]
lemma powers (hp:p.Prime) (i:ℕ):(p^i).primeFactors ⊆ {p}:=by
 cases i with
 | zero => simp
 | succ i => rw[Nat.primeFactors_prime_pow (by omega) hp]
lemma mersenne (hs:∀ q∈s,q.Prime∧3≤q∧q≠3∧q≠7∧q≠31∧∃ i:ℕ,q+1=2^i):
   ratio s≤127/125:=by
 have hh:=shifted (s:=s) (t:={2}) (by decide:2<128) (by simp) (by
   intro q hq
   obtain ⟨hp,hq,h3,h7,h31,a,he⟩:=hs q hq
   have ha7:7≤a:=by
     by_contra! ha
     have h15:q≠15:=fun e => (by decide:¬prN 15) (e ▸ hp)
     have h63:q≠63:=fun e => (by decide:¬prN 63) (e ▸ hp)
     interval_cases a <;> norm_num at he <;> omega
   obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le ha7
   exact ⟨2^b,by positivity,powers pr2 _,by rw[he,hb,pow_add];rfl⟩)
 rw[show ratio {2}=2 by norm_num[ratio]] at hh
 norm_num only[castN] at hh
 linarith
lemma ratio_two (hp:257≤p):ratio {2,p}≤257/128:=by
 rw[ratio,prod_pair (by omega:2≠p)]
 have h:(257:ℝ)≤p:=by exact_mod_cast hp
 norm_num
 rw[←mul_div_assoc,div_le_iff₀ (by linarith)]
 linarith
lemma high (hp:p.Prime) (hb:257≤p)
   (hs:∀ q∈s,∃ i j:ℕ,q+1=2^(i+1)*p^(j+1)):
   ratio s≤201/200:=by
 have hh:=shifted (s:=s) (t:={2,p}) (by omega:2<2*p) (by simp[hp.one_lt]) (by
   intro q hq
   obtain ⟨i,j,he⟩:=hs q hq
   have:=hp.pos
   refine ⟨2^i*p^j,by positivity,?_,by rw[he,pow_succ,pow_succ];ring⟩
   rw[Nat.primeFactors_mul (by positivity) (by positivity)]
   exact union_subset (Subset.trans (powers pr2 _) (by simp))
     (Subset.trans (powers hp _) (by simp)))
 have hr:0<ratio s:=by
   apply ratio_pos
   intro q hq
   obtain ⟨i,j,he⟩:=hs q hq
   have hh:=(Nat.le_self_pow (by omega:j+1≠0) p).trans
     (leMulL _ (by positivity:0<2^(i+1)))
   omega
 push_cast at hh
 by_contra! h
 have hb':(257:ℝ)≤p:=by exact_mod_cast hb
 nlinarith only[hh,hb',mul_le_mul_of_nonneg_left (ratio_two hb) hr.le,
   mul_pos (sub_pos.mpr h) (by linarith:0<2*(p:ℝ)-1-257/128)]
lemma regular_tail (hp:p.Prime) (hb:257≤p)
   (hs:∀ q∈s,q.Prime∧3≤q∧q≠3∧q≠7∧q≠31∧regular p q):
   ratio s≤127/125*(201/200):=by
 classical
 let P:=fun q:ℕ => ∃ i:ℕ,q+1=2^i
 let u:=s.filter P
 let v:=s.filter (fun q => ¬P q)
 have hu:ratio u≤127/125:=by
   apply mersenne
   intro q hq
   obtain ⟨h,hh⟩:=mem_filter.mp hq
   obtain ⟨hp,h3,hx,hy,hz,_⟩:=hs q h
   exact ⟨hp,h3,hx,hy,hz,hh⟩
 have hv:ratio v≤201/200:=by
   apply high hp hb
   intro q hq
   obtain ⟨h,hh⟩:=mem_filter.mp hq
   obtain ⟨i,j,he⟩:=(hs _ h).2.2.2.2.2
   cases j with
   | zero => exact (hh ⟨i+1,by simpa using he⟩).elim
   | succ j => exact ⟨i,j,he⟩
 have he:ratio s=ratio u*ratio v:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[he]
 exact mul_le_mul hu hv (ratio_pos (fun q h => (hs _ (mem_filter.mp h).1).1.one_lt)).le
   (by norm_num)
end NR.Fermat
namespace NR.SmoothCenter
open Finset Real Size Routes Cut Tower
variable {s P E:Finset ℕ} {b x n K J:ℕ}
def regular (P:Finset ℕ) (q:ℕ):Prop:=(q+1).primeFactors ⊆ insert 2 P
instance (P:Finset ℕ) (q:ℕ):Decidable (regular P q):=by unfold regular;infer_instance
def off (s P:Finset ℕ):=s.filter (fun q => ¬ regular P q)
lemma outside {q:ℕ} (h:¬regular P q):
   ∃ p,p.Prime∧3≤p∧p∉P∧p∣q+1:=by
 unfold regular at h
 obtain ⟨p,hp,h₀⟩:=not_subset.mp h
 have h₁:=pfPrime hp
 rw[mem_insert,not_or] at h₀
 exact ⟨p,h₁,by have:=h₁.two_le;omega,h₀.2,pfDvd hp⟩
lemma off_charge (s P:Finset ℕ):
   ∃ d,3^(off s P).card≤d∧d∣∏ q∈s,(q+1)∧
     ∀ p∈d.primeFactors,p∉insert 2 P:=by
 let T:=off s P
 have ht:∀ q∈T,∃ p,p.Prime∧3≤p∧p∉P∧p∣q+1:=
   fun _ h => outside (mem_filter.mp h).2
 choose! f hf using ht
 refine ⟨∏ q∈T,f q,?_,?_,?_⟩
 · rw[←prod_const]
   exact prod_le_prod' (fun q hq => (hf q hq).2.1)
 · exact (prod_dvd_prod_of_dvd _ _ (fun q hq => (hf q hq).2.2.2)).trans
     (prod_dvd_prod_of_subset _ _ (fun q => q+1) (show T ⊆ s from filter_subset _ _))
 · intro p hp
   have hh:=pfPrime hp
   obtain ⟨q,hq,hd⟩:=hh.prime.exists_mem_finset_dvd (pfDvd hp)
   obtain ⟨h₁,h₂,h₃,_⟩:=hf q hq
   rw[(Nat.prime_dvd_prime_iff_eq hh h₁).mp hd,mem_insert]
   exact not_or.mpr ⟨by omega,h₃⟩
end NR.SmoothCenter
namespace NR.SmoothCenter
open Finset Real Size Routes Cut Tower Balance
variable {s P E:Finset ℕ} {n K J q:ℕ}
lemma coprime (hn:1<n) {d:ℕ} (hd:0<d)
   (h:∀ p∈d.primeFactors,p∉insert 2 (Tower.primes (2*n))):d.Coprime (2*n):=by
 refine Nat.coprime_of_dvd ?_
 intro p hp hp₁ hp₂
 apply h p (memPF.mpr ⟨hp,hp₁,hd.ne'⟩)
 by_cases he:p=2
 · simp[he]
 exact mem_insert_of_mem (mem_erase.mpr ⟨he,memPF.mpr ⟨hp,hp₂,by omega⟩⟩)
end NR.SmoothCenter
namespace NR.SmoothCenter
open Finset Real Size Routes Cut Tower Balance
variable {s P E:Finset ℕ} {n K J p q b:ℕ}
def Feasible (P:Finset ℕ) (K:ℕ):Prop:=
 (∀ p∈P,p.Prime∧3≤p)∧W P∣K*R P
lemma Feasible.step (w:Feasible P K) (h:P.Nonempty):
   ∃ p S k,p.Prime∧3≤p∧P=insert p S∧P.card=S.card+1∧
     (∀ q∈S,p<q)∧K=(p-1)*k∧2^S.card∣k∧Feasible S (k*p):=by
 let p:=P.min' h
 let S:=P.erase p
 have hp:p∈P:=min'_mem P h
 have hm:=w.1 p hp
 have hs:S ⊆ P:=erase_subset p P
 have hl (q) (hq:q∈S):p<q:=
   lt_of_le_of_ne (min'_le P q (hs hq)) (Ne.symm (mem_erase.mp hq).1)
 have hf:P=insert p S:=(insert_erase hp).symm
 have hc:P.card=S.card+1:=(card_erase_add_one hp).symm
 have hr:R P=p*R S:=by
   calc
     _=R (insert p S):=congrArg R hf
     _=_:=prod_insert (notMem_erase p P)
 have hw:W P=(p-1)*W S:=by
   calc
     _=W (insert p S):=congrArg W hf
     _=_:=prod_insert (notMem_erase p P)
 have ho:copN (p-1) (R P):=by
   refine Nat.Coprime.prod_right ?_
   intro q hq
   apply Nat.Coprime.symm
   apply (w.1 q hq).1.coprime_iff_not_dvd.mpr
   intro hd
   have ht:p≤q:=min'_le P q hq
   have:=leDvd (show 0<p-1 by omega) hd
   omega
 have h₂:2^S.card∣W S:=Joint.odd_cost
   (fun q hq => (w.1 q (hs hq)).1) (fun h => by have:=(w.1 2 (hs h)).2;omega)
 have hd:=w.2
 rw[hw] at hd
 have hk:p-1∣K:=ho.dvd_of_dvd_mul_right ((dvd_mul_right ..).trans hd)
 obtain ⟨k,hk⟩:=hk
 rw[hk,mul_assoc] at hd
 have h₁:=Nat.dvd_of_mul_dvd_mul_left (show 0<p-1 by omega) hd
 have ht:copN 2 (R P):=by
   apply Nat.Coprime.prod_right
   intro q hq
   have hh:=w.1 q hq
   exact Nat.coprime_two_left.mpr (hh.1.odd_of_ne_two (by omega))
 refine ⟨p,S,k,hm.1,hm.2,hf,hc,hl,hk,(ht.pow_left _).dvd_of_dvd_mul_right
   (h₂.trans h₁),fun q hq => w.1 q (hs hq),?_⟩
 rwa[mul_assoc,←hr]
end NR.SmoothCenter
namespace NR.SmoothCenter
open Finset Real Size Routes Cut Tower Balance
variable {s P E:Finset ℕ} {n K J p q b r:ℕ} {l:List ℕ}
def credit (l:List ℕ):ℕ:=(l.map (fun z => 1000000/z)).sum
lemma mass (hl:l.Nodup) (h:∀ z∈l,0<z):
   (credit l:ℝ)≤1000000*∑ z∈l.toFinset,(z:ℝ)⁻¹:=by
 induction l with
 | nil => simp[credit]
 | cons z l ih =>
   obtain ⟨hn,hd⟩:=List.nodup_cons.mp hl
   have ht:=ih hd (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
   have hz:=h z (by simp)
   have he:((1000000/z:ℕ):ℝ)≤1000000*(z:ℝ)⁻¹:=by
     rw[←div_eq_mul_inv,le_div_iff₀ (by positivity)]
     exact_mod_cast Nat.div_mul_le_self 1000000 z
   rw[List.toFinset_cons,sum_insert (by simpa using hn),mul_add]
   simpa[credit] using add_le_add he ht
end NR.SmoothCenter
namespace NR.Six.BothOdd
open Prefix
variable {m a b J p r c:ℕ} (f:BothOdd m a b J)
include f
lemma clean_factor (hp:p∈(side m).primeFactors):outside (p+1)=1:=by
 obtain ⟨i,j,he⟩:=f.all_regular hp
 exact Nat.eq_one_of_dvd_one (clean_dvd (by omega) (by rw[one_mul];exact he.dvd))
lemma forced (hp:p.Prime) (hm:4^a*9^b ≡ 1 [MOD p]):p∈(side m).primeFactors:=by
 have he:m^2 ≡ 1 [MOD p]:=by
   rw[f.form,mul_pow,pow_right_comm,pow_right_comm 3]
   exact hm
 have hg:=f.gt
 have ht:1< m^2:=by nlinarith
 exact memPF.mpr ⟨hp,(modSub ht.le).mp he.symm,by unfold side;omega⟩
lemma no_seven (ha:7∣a) (hb:7∣b):False:=by
 have h:=oddMod.mp f.ao
 have h':=oddMod.mp f.bo
 have hx:=reduce_power (by decide:4^14 ≡ 1 [MOD 29]) a
 have hy:=reduce_power (by decide:9^14 ≡ 1 [MOD 29]) b
 rw[show a%14=7 by omega] at hx
 rw[show b%14=7 by omega] at hy
 exact (by decide +kernel:outside (29+1)≠1)
   (f.clean_factor (f.forced (by decide:prN 29) ((hx.mul hy).trans (by decide))))
lemma no_twenty_three (h7:7∈(side m).primeFactors)
   (ha:23∣a) (hb:23∣b):False:=by
 have h:=Projection.relation (z:=1) (d:=1) (by decide:prN 7)
   pr3 (f.hit h7) (by decide) (by decide) (by decide)
 rw[modN,one_mul] at h
 have hx:=reduce_power (by decide:4^69 ≡ 1 [MOD 139]) a
 have hy:=reduce_power (by decide:9^69 ≡ 1 [MOD 139]) b
 have hh:=hx.mul hy
 rw[show b%69=a%69 by omega,←mul_pow] at hh
 have hr:23∣a%69:=by omega
 obtain ⟨x,hx⟩:=hr
 rw[hx,pow_mul] at hh
 have he:4^a*9^b ≡ 1 [MOD 139]:=by
   apply hh.trans
   simpa using (show (4*9)^23 ≡ 1 [MOD 139] by decide).pow x
 exact (by decide +kernel:outside (139+1)≠1)
   (f.clean_factor (f.forced (by decide:prN 139) he))
lemma independent (h:r=3∨r=5∨r=7∨r=11∨r=13∨r=19∨
   r∈(side m).primeFactors∨r=23∧7∈(side m).primeFactors)
   (ha:r∣a) (hb:r∣b):False:=by
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|h|⟨rfl,h⟩
 · obtain ⟨q,hq,hne,_⟩:=f.cube_obstruction ha hb
   exact hne (f.clean_factor hq)
 · exact f.no_shared f.has_five ha hb
 · exact f.no_seven ha hb
 · exact f.no_power (by decide) ha hb
 · exact f.no_power (by decide) ha hb
 · exact f.no_power (by decide) ha hb
 · exact f.no_shared h ha hb
 · exact f.no_twenty_three h ha hb
end NR.Six.BothOdd
namespace NR.Six.Split
open Prefix Projection
structure Test where
 r:ℕ
 z:ℕ
 d:ℕ
structure Entry where
 p:ℕ
 rows:List Test
variable {q a b m J:ℕ} {l:List Entry} {s:List ℕ} {u v:List Test}
def Test.valid (q:ℕ) (t:Test):Bool:=
 let x:=power q 4 48 t.d
 let y:=power q 9 48 t.d
 decide t.r.Prime &&
   (if t.z=t.r then decide (x=1∧y≠1∧y^t.r%q=1)
    else decide (t.z<t.r∧x≠1∧x^t.r%q=1∧x^t.z*y%q=1))
def Test.holds (a b:ℕ) (t:Test):Prop:=
 (t.z<t.r∧a ≡ t.z*b [MOD t.r])∨(t.z=t.r∧t.r∣b)
lemma Test.sound {t:Test} (hp:q.Prime) (hh:(4:ZMod q)^a*9^b=1)
   (h:t.valid q=true):t.holds a b:=by
 haveI:Fact q.Prime:=⟨hp⟩
 let x:=power q 4 48 t.d
 let y:=power q 9 48 t.d
 have ex:(x:ZMod q)=(4:ZMod q)^t.d:=by simpa[x] using power_eq q 4 48 t.d
 have ey:(y:ZMod q)=(9:ZMod q)^t.d:=by simpa[y] using power_eq q 9 48 t.d
 have not_one (n:ℕ) (hl:n<q) (hn:n≠1):(n:ZMod q)≠1:=by
   intro he
   exact hn (((ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using he)).eq_of_lt_of_lt
     hl hp.one_lt)
 have is_one (n:ℕ) (hn:n%q=1):(n:ZMod q)=1:=by
   rw[←ZMod.natCast_mod n q,hn,castOne]
 simp only[Test.valid,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨hr,h⟩:=h
 haveI:Fact t.r.Prime:=⟨hr⟩
 by_cases ht:t.z=t.r
 · rw[if_pos ht,decide_eq_true_eq] at h
   refine .inr ⟨ht,?_⟩
   have h0:(y:ZMod q)^t.r=1:=by rw[←castPow];exact is_one _ h.2.2
   have h1:(y:ZMod q)≠1:=not_one _ (by unfold y;rw[power];exact Nat.mod_lt _ hp.pos) h.2.1
   have hi:=congrArg (fun z:ZMod q => z^t.d) hh
   rw[mul_pow,pow_right_comm,pow_right_comm (9:ZMod q) b,←ex,←ey,show x=1 from h.1,
     castOne,one_pow,one_mul,one_pow] at hi
   rw[←orderOf_eq_prime h0 h1]
   exact orderOf_dvd_of_pow_eq_one hi
 rw[if_neg ht,decide_eq_true_eq] at h
 refine .inl ⟨h.1,relation (d:=t.d) hp hr hh ?_ ?_ ?_⟩
 · rw[←ex,←castPow]
   exact is_one _ h.2.2.1
 · rw[←ex]
   exact not_one _ (by unfold x;rw[power];exact Nat.mod_lt _ hp.pos) h.2.1
 rw[mul_pow,pow_right_comm,←ex,←ey,←castPow,←castMul]
 exact is_one _ h.2.2.2
def active (s:List ℕ) (r:ℕ):Bool:=
 r==3 || r==5 || r==7 || r==11 || r==13 || r==19 || s.contains r ||
   (r==23 && s.contains 7)
lemma agree {t w:Test} (f:BothOdd m a b J)
   (hs:∀ q∈s,q∈(side m).primeFactors)
   (ha:active s t.r=true) (hr:t.r.Prime) (he:t.r=w.r)
   (ht:t.holds a b) (hw:w.holds a b):t.z=w.z:=by
 have hn:t.r∣a→ t.r∣b→ False:=by
   apply f.independent
   simp only[active,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,Bool.and_eq_true] at ha
   have:=hs t.r
   have:=hs 7
   tauto
 have hb (z) (hz:a ≡ z*b [MOD t.r]):¬ t.r∣b:=by
   intro h
   exact hn (modZero.mp
     (hz.trans (dvd_mul_of_dvd_right h z).modEq_zero_nat)) h
 unfold Test.holds at hw
 rw[←he] at hw
 rcases ht with ⟨hl,ht⟩|⟨hl,ht⟩ <;> rcases hw with ⟨hk,hw⟩|⟨hk,hw⟩
 · exact (Nat.ModEq.cancel_right_of_coprime
     (hr.coprime_iff_not_dvd.mpr (hb _ ht)) (ht.symm.trans hw)).eq_of_lt_of_lt hl hk
 · exact (hb _ ht hw).elim
 · exact (hb _ hw ht).elim
 · exact hl.trans hk.symm
def Entry.valid (e:Entry):Bool:=e.rows.all (Test.valid e.p)
def compatible (s:List ℕ) (u v:List Test):Bool:=
 u.all fun t => !active s t.r || v.all fun w => t.r != w.r || t.z == w.z
def Known (a b:ℕ) (v:List Test):Prop:=∀ w∈v,Test.holds a b w
lemma compatible_true {e:Entry} (f:BothOdd m a b J)
   (hs:∀ q∈s,q∈(side m).primeFactors) (hv:Known a b v)
   (hp:e.p∈(side m).primeFactors) (he:e.valid=true):
   compatible s e.rows v=true∧Known a b (e.rows++v):=by
 have ht (t) (h:t∈e.rows):=List.all_eq_true.mp he t h
 have hu (t) (h:t∈e.rows):=Test.sound (f.factors hp).1 (f.hit hp) (ht t h)
 refine ⟨List.all_eq_true.mpr ?_,fun t h => (List.mem_append.mp h).elim (hu t) (hv t)⟩
 intro t h
 have hr:=ht t h
 simp only[Test.valid,Bool.and_eq_true,decide_eq_true_eq] at hr
 rw[Bool.or_eq_true]
 by_cases ha:active s t.r=true
 · refine .inr (List.all_eq_true.mpr fun w hw => ?_)
   by_cases e:t.r=w.r
   · simp[agree f hs ha hr.1 e (hu t h) (hv w hw)]
   simp[e]
 exact .inl (by simp[ha])
end NR.Six.Split
namespace NR.Six.Split
open Prefix
def limit:ℕ:=2^47
def trial:List ℕ:=
 [3,5,7,11,13,17,19,23,29,31,
  37,41,43,47,53,59,61,67,71,73,
  79,83,89,101,103,107,113,131,137,151,
  157,163,167,179,181,191,193,197,223,233,
  239,241,251,257,277,281,293,307,311,313,
  317,349,353,373,379,383,421,431,433,439,
  457,463,523,547,577,599,601,617,673,701,
  839,859,863,887,1019,1031,1049,1151,1187,1223,
  1367,1399,1523,1699,1823,1933,1993,2113,2351,2591,
  2957,3607,3733,4373,4549,5009,5011,5569,5737,6563,
  7247,7369,8747,9239,9439,9733,10559,11807,12101,13367,
  15551,15683,21313,21841,38351,39509,40993,41389,43753,44519,
  93319,139967,144899,206911,447907,472391,684751,786431,995327,1186657]
def entries:List Entry:=
 [⟨7,[⟨3,1,1⟩]⟩,
  ⟨11,[⟨5,2,1⟩]⟩,
  ⟨23,[⟨11,3,1⟩]⟩,
  ⟨31,[⟨3,3,5⟩,⟨5,1,3⟩]⟩,
  ⟨47,[⟨23,4,1⟩]⟩,
  ⟨53,[⟨13,9,2⟩]⟩,
  ⟨71,[⟨5,4,7⟩,⟨7,5,5⟩]⟩,
  ⟨107,[⟨53,36,1⟩]⟩,
  ⟨127,[⟨3,3,21⟩,⟨7,3,9⟩]⟩,
  ⟨191,[⟨5,1,19⟩,⟨19,6,5⟩]⟩,
  ⟨383,[]⟩,
  ⟨431,[]⟩,
  ⟨647,[⟨19,15,17⟩]⟩,
  ⟨863,[]⟩,
  ⟨971,[⟨5,5,97⟩]⟩,
  ⟨1151,[⟨5,1,115⟩,⟨23,15,25⟩]⟩,
  ⟨2591,[⟨5,0,259⟩,⟨7,3,185⟩]⟩,
  ⟨4373,[]⟩,
  ⟨6143,[]⟩,
  ⟨6911,[⟨5,1,691⟩]⟩,
  ⟨8191,[⟨5,5,819⟩,⟨7,7,585⟩,⟨13,11,315⟩]⟩,
  ⟨8747,[]⟩,
  ⟨15551,[⟨5,5,1555⟩]⟩,
  ⟨23327,[]⟩,
  ⟨27647,[⟨23,11,601⟩]⟩,
  ⟨62207,[⟨19,13,1637⟩]⟩,
  ⟨73727,[]⟩,
  ⟨131071,[⟨3,3,21845⟩,⟨5,5,13107⟩]⟩,
  ⟨139967,[]⟩,
  ⟨165887,[⟨7,1,11849⟩]⟩,
  ⟨294911,[⟨5,0,29491⟩,⟨7,4,21065⟩,⟨11,2,13405⟩]⟩,
  ⟨314927,[⟨53,24,2971⟩]⟩,
  ⟨442367,[]⟩,
  ⟨472391,[⟨5,5,47239⟩]⟩,
  ⟨497663,[⟨11,0,22621⟩]⟩,
  ⟨524287,[⟨3,3,87381⟩,⟨7,7,37449⟩,⟨19,5,13797⟩]⟩,
  ⟨786431,[⟨5,3,78643⟩]⟩,
  ⟨995327,[]⟩,
  ⟨2519423,[]⟩,
  ⟨10616831,[⟨5,3,1061683⟩,⟨7,6,758345⟩]⟩,
  ⟨17915903,[]⟩,
  ⟨18874367,[⟨7,0,1348169⟩]⟩,
  ⟨25509167,[]⟩,
  ⟨30233087,[⟨13,10,1162811⟩,⟨23,17,657241⟩]⟩,
  ⟨57395627,[⟨23,17,1247731⟩]⟩,
  ⟨63700991,[⟨5,5,6370099⟩]⟩,
  ⟨95551487,[]⟩,
  ⟨169869311,[⟨5,4,16986931⟩,⟨13,2,6533435⟩,⟨19,10,4470245⟩]⟩,
  ⟨204073343,[⟨11,9,9276061⟩,⟨23,20,4436377⟩]⟩,
  ⟨214990847,[⟨7,1,15356489⟩]⟩,
  ⟨1033121303,[]⟩,
  ⟨2147483647,[⟨3,3,119304647⟩,⟨7,7,153391689⟩,⟨11,11,97612893⟩]⟩,
  ⟨3673320191,[⟨5,5,367332019⟩]⟩,
  ⟨4076863487,[]⟩,
  ⟨4353564671,[⟨5,4,435356467⟩,⟨7,4,310968905⟩,⟨13,0,167444795⟩]⟩,
  ⟨6115295231,[⟨5,3,611529523⟩,⟨11,2,277967965⟩]⟩,
  ⟨6530347007,[]⟩,
  ⟨7247757311,[⟨5,1,724775731⟩]⟩,
  ⟨9172942847,[⟨23,13,199411801⟩]⟩,
  ⟨10319560703,[⟨11,7,469070941⟩]⟩,
  ⟨10871635967,[]⟩,
  ⟨32614907903,[⟨23,10,709019737⟩]⟩,
  ⟨39182082047,[]⟩,
  ⟨51539607551,[⟨5,4,5153960755⟩]⟩,
  ⟨82556485631,[⟨5,3,8255648563⟩]⟩,
  ⟨88159684607,[]⟩,
  ⟨117546246143,[⟨13,0,4521009467⟩,⟨23,7,2555353177⟩]⟩,
  ⟨132239526911,[⟨5,0,13223952691⟩]⟩,
  ⟨185752092671,[⟨5,0,18575209267⟩,⟨19,7,4888212965⟩]⟩,
  ⟨188286357653,[]⟩,
  ⟨417942208511,[⟨5,1,41794220851⟩,⟨23,12,9085700185⟩]⟩,
  ⟨495338913791,[⟨5,5,49533891379⟩,⟨7,3,35381350985⟩]⟩,
  ⟨824633720831,[⟨5,3,82463372083⟩]⟩,
  ⟨1174136684543,[]⟩,
  ⟨2348273369087,[]⟩,
  ⟨3710851743743,[⟨13,8,142725067067⟩]⟩,
  ⟨4760622968831,[⟨5,3,476062296883⟩]⟩,
  ⟨5642219814911,[⟨5,2,564221981491⟩,⟨7,5,403015701065⟩]⟩,
  ⟨7421703487487,[]⟩,
  ⟨10711401679871,[⟨5,0,1071140167987⟩]⟩,
  ⟨15251194969973,[⟨13,1,586584421922⟩]⟩,
  ⟨16067102519807,[⟨13,1,617965481531⟩]⟩,
  ⟨16698832846847,[]⟩,
  ⟨18786186952703,[⟨13,1,722545652027⟩,⟨23,8,408395368537⟩]⟩,
  ⟨19042491875327,[⟨23,8,413967214681⟩]⟩,
  ⟨21422803359743,[]⟩,
  ⟨26388279066623,[⟨11,10,1199467230301⟩]⟩,
  ⟨56358560858111,[⟨5,1,5635856085811⟩,⟨7,5,575087355695⟩]⟩,
  ⟨60183678025727,[]⟩,
  ⟨66795331387391,[⟨5,5,6679533138739⟩]⟩,
  ⟨79164837199871,[⟨5,4,7916483719987⟩]⟩,
  ⟨84537841287167,[]⟩,
  ⟨108452942008703,[]⟩]
def bases (l:List Entry):List ℕ:=l.map Entry.p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma checked:entries.all Entry.valid=true:=by decide +kernel
set_option maxRecDepth 12000 in
lemma positive:0<(bases entries).prod:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma complete {q a b m J:ℕ} (f:BothOdd m a b J)
   (hq:q∈(side m).primeFactors) (hne:q≠5) (hl:q+1≤limit):
   q∈bases entries:=by
 obtain ⟨hp,h5,_⟩:=f.factors hq
 obtain ⟨i,j,he⟩:=f.all_regular hq
 have h8:q%8≠1:=by
   by_cases hj:j=0
   · rw[hj,pow_zero,mul_one] at he
     have hd:8∣q+1:=he ▸ pow_dvd_pow 2 (binary_three h5 he)
     omega
   exact f.no_one hq (he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hj) _)
 have h₁:=leMulR (2^(i+1)) (by positivity:0<3^j)
 have h₂:=leMulL (3^j) (by positivity:0<2^(i+1))
 unfold limit at hl
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^48)
 have hj:=(powLt (by decide:1<3)).mp (by omega:3^j<3^30)
 have certified:∀ u:Fin 47,∀ v:Fin 30,let p:=2^(u.val+1)*3^v.val-1;
     5<p→ p+1≤limit→ p%8≠1→ p∈bases entries∨
       ∃ d∈trial,1<d∧d<p∧d∣p:=by decide +kernel
 have h:=certified ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 rcases h (by omega) hl h8 with hh|⟨d,_,hd,hle,hdiv⟩
 · exact hh
 rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h <;> omega
end NR.Six.Split
namespace NR.Six.Split
open Finset Prefix
open OddGrid (R A R_erase A_erase le_amount envelope mass)
variable {m a b J q u v:ℕ} {s t:Finset ℕ} {l:List Entry}
 {history:List ℕ} {rows:List Test}
def scale:ℕ:=1450000000000
lemma tail (hs:∀ q∈s,regular (q+1)∧limit<q+1):
   (scale-1)*A s≤ scale*R s:=by
 have h:=OddGrid.scaled 47 (s:=s.image (·+1)) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   exact ⟨(hs q hq).1,(hs q hq).2.le⟩)
 rw[sum_image (by intro a _ b _ he;exact cancelAdd he)] at h
 have ht:(∑ q∈s,(1:ℚ)/↑(q+1:ℕ))≤1/1450000000000:=by norm_num at h ⊢;linarith
 have hu:=mul_le_mul_of_nonneg_left ht (castPos (α:=ℚ) (∏ q∈s,(q+1:ℕ)))
 unfold scale A R
 apply (Nat.cast_le (α:=ℚ)).mp
 norm_num only[Nat.reduceSub,castMul,castN]
 linarith only[hu,loss s]
lemma strict_amount (s:Finset ℕ) (hs:∀ q∈s,0<q):
   s=∅∨R s<A s:=by
 rcases s.eq_empty_or_nonempty with h|⟨q,hq⟩
 · exact .inl h
 right
 have hp:=OddGrid.positive (s:=s.erase q) (fun _ h => hs _ (mem_of_mem_erase h))
 rw[←R_erase hq,←A_erase hq]
 nlinarith only[mulL (q+1) (le_amount (s.erase q)),hp]
structure State (m J u v:ℕ) (s t:Finset ℕ):Prop where
 sub:s ⊆ (side m).primeFactors
 large:∀ q∈t,regular (q+1)∧limit<q+1
 five:5≤v
 bases_eq:v*R s*R t=side m
 sum_eq:u*A s*A t=J*(v*R s*R t+1)
namespace State
variable (g:State m J u v s t)
include g
lemma cap (hj:0<J) (hs:∀ q∈s,q∈bases l) (hl:0<(bases l).prod):
   (scale-1)*J*v*(bases l).prod< scale*u*mass (bases l):=by
 have ht:=tail g.large
 have h₀:0< scale-1:=by decide
 have h:(scale-1)*J*v*R s< scale*u*A s:=by
   apply Nat.lt_of_mul_lt_mul_right (a:=R t)
   nlinarith only[mulL (u*A s) ht,
     congrArg ((scale-1)*·) g.sum_eq,Nat.mul_pos h₀ hj]
 apply Nat.lt_of_mul_lt_mul_right (a:=R s)
 nlinarith only[ltMulR h hl,mulL (scale*u) (envelope hs)]
lemma final (hj:0<J) (hv:J*v≤u):u=J*(v+1)∧v=side m:=by
 have h₀:=g.five
 have hs (q) (h:q∈s):=(pfPrime (g.sub h)).pos
 have ht (q) (h:q∈t):0<q:=
   lt_of_lt_of_le (by decide:0<limit) (Nat.le_of_lt_succ (g.large _ h).2)
 have hu:J<u:=by nlinarith
 have hle:A s*A t≤R s*R t:=by
   by_contra! h
   nlinarith only[g.sum_eq,mulL u h,
     mulR (R s*R t) hv,hu]
 have hem:s=∅:=by
   rcases strict_amount s hs with h|h
   · exact h
   nlinarith only[hle,ltMulR h (OddGrid.positive ht),
     mulL (A s) (le_amount t)]
 rw[hem,show A ∅=1 from prod_empty,show R ∅=1 from prod_empty,one_mul,one_mul] at hle
 have hem':=(strict_amount t ht).resolve_right hle.not_gt
 exact ⟨by simpa[hem,hem',A,R] using g.sum_eq,by simpa[hem,hem',R] using g.bases_eq⟩
lemma take (hp:q∈s):State m J (u*(q+1)) (v*q) (s.erase q) t:=by
 refine ⟨(erase_subset _ _).trans g.sub,g.large,
   g.five.trans (leMulR _ (pfPrime (g.sub hp)).pos),?_,?_⟩
 · rw[mul_assoc v,R_erase hp,g.bases_eq]
 rw[mul_assoc u,mul_assoc v,A_erase hp,R_erase hp,g.sum_eq]
end State
def result (v:ℕ):Bool:=v==35 || v==2915 || v==147455
def verify (J:ℕ):List Entry→ List ℕ→ List Test→ℕ→ℕ→ Bool
 | l,history,rows,u,v =>
   if J*v≤u then u != J*(v+1) || result v
   else if scale*u*mass (bases l)≤(scale-1)*J*v*(bases l).prod then true
   else match l with
   | [] => false
   | e::ls =>
     (!compatible history e.rows rows ||
       verify J ls (e.p::history) (e.rows++rows) (u*(e.p+1)) (v*e.p)) &&
       verify J ls history rows u v
lemma sound (f:BothOdd m a b J) (g:State m J u v s t)
   (hs:∀ q∈s,q∈bases l) (hl:0<(bases l).prod) (he:l.all Entry.valid=true)
   (hh:∀ q∈history,q∈(side m).primeFactors) (hr:Known a b rows)
   (h:verify J l history rows u v=true):result (side m)=true:=by
 induction l generalizing s u v history rows with
 | nil =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final f.pos hv;simpa[e,e'] using h
   rw[if_neg (g.cap f.pos hs hl).not_ge] at h
   contradiction
 | cons e l ih =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final f.pos hv;simpa[e,e'] using h
   rw[if_neg (g.cap f.pos hs hl).not_ge,Bool.and_eq_true] at h
   rw[List.all_cons,Bool.and_eq_true] at he
   have hp:0<(bases l).prod:=posL (by
     simpa[bases] using hl:0<e.p*(bases l).prod)
   by_cases hx:e.p∈s
   · have hh':=compatible_true f hh hr (g.sub hx) he.1
     have h₁:=h.1
     rw[hh'.1,Bool.not_true,Bool.false_or] at h₁
     exact ih (g.take hx) (fun q hq => (List.mem_cons.mp
       (hs _ (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1) hp he.2
         (fun q hq => (List.mem_cons.mp hq).elim (fun he => he.symm ▸ g.sub hx) (hh q)) hh'.2 h₁
   exact ih g (fun q hq => (List.mem_cons.mp (hs _ hq)).resolve_left
     (by rintro rfl;exact hx hq)) hp he.2 hh hr h.2
end NR.Six.Split
namespace NR.ProductTree
open Finset
open Six.OddGrid (R A R_erase A_erase positive le_amount envelope mass)
variable {y J d q u v scale U V:ℕ} {cost:ℕ→ℕ} {result:ℕ→ Bool} {s:Finset ℕ} {l:List ℕ}
structure State (y J scale:ℕ) (cost:ℕ→ℕ) (d u v:ℕ) (s:Finset ℕ) (U V:ℕ):Prop where
 sub:s ⊆ y.primeFactors
 pos:0<V
 extra:(U=1∧V=1)∨V<U
 large:(scale-1)*U≤ scale*V
 budget:(∏ q∈s,cost q)∣d
 three:3≤v
 bases_eq:v*R s*V=y
 sum_eq:u*A s*U=J*(v*R s*V+1)
namespace State
variable (g:State y J scale cost d u v s U V)
include g
lemma cap (hj:0<J) (hk:1< scale) (hs:∀ q∈s,q∈l) (hl:0<l.prod):
   (scale-1)*J*v*l.prod< scale*u*mass l:=by
 have ht:=g.large
 have h₀:0< scale-1:=by omega
 have h:(scale-1)*J*v*R s< scale*u*A s:=by
   apply Nat.lt_of_mul_lt_mul_right (a:=V)
   nlinarith only[mulL (u*A s) ht,
     congrArg ((scale-1)*·) g.sum_eq,Nat.mul_pos h₀ hj]
 apply Nat.lt_of_mul_lt_mul_right (a:=R s)
 nlinarith only[ltMulR h hl,mulL (scale*u) (envelope hs)]
lemma final (hj:0<J) (hv:J*v≤u):u=J*(v+1)∧v=y:=by
 have h₀:=g.three
 have hs (q) (h:q∈s):=(pfPrime (g.sub h)).pos
 have ht:V≤U:=by rcases g.extra with ⟨rfl,rfl⟩|h <;> omega
 have hu:J<u:=by nlinarith
 have hle:A s*U≤R s*V:=by
   by_contra! h
   nlinarith only[g.sum_eq,mulL u h,
     mulR (R s*V) hv,hu]
 have hem:s=∅:=by
   rcases Six.Split.strict_amount s hs with h|h
   · exact h
   nlinarith only[hle,ltMulR h g.pos,
     mulL (A s) ht]
 rw[hem,show A ∅=1 from prod_empty,show R ∅=1 from prod_empty,one_mul,one_mul] at hle
 obtain ⟨hu',hv'⟩:=g.extra.resolve_right hle.not_gt
 exact ⟨by simpa[hem,hu',hv',A,R] using g.sum_eq,by simpa[hem,hv',R] using g.bases_eq⟩
lemma take (hp:q∈s):
   cost q∣d∧State y J scale cost (d/cost q) (u*(q+1)) (v*q) (s.erase q) U V:=by
 have hb:=g.budget
 rw[←mul_prod_erase s cost hp] at hb
 refine ⟨(dvd_mul_right _ _).trans hb,(erase_subset _ _).trans g.sub,g.pos,g.extra,g.large,
   Nat.dvd_div_of_mul_dvd hb,
   g.three.trans (leMulR _ (pfPrime (g.sub hp)).pos),?_,?_⟩
 · rw[mul_assoc v,R_erase hp,g.bases_eq]
 rw[mul_assoc u,mul_assoc v,A_erase hp,R_erase hp,g.sum_eq]
end State
def verify (scale:ℕ) (cost:ℕ→ℕ) (result:ℕ→ Bool) (J:ℕ):List ℕ→ℕ→ℕ→ℕ→ Bool
 | l,d,u,v =>
   if J*v≤u then u != J*(v+1) || result v
   else if scale*u*mass l≤(scale-1)*J*v*l.prod then true
   else match l with
   | [] => false
   | q::ls =>
     (!(decide (cost q∣d)) ||
       verify scale cost result J ls (d/cost q) (u*(q+1)) (v*q)) && verify scale cost result J ls d u v
lemma sound (hj:0<J) (hk:1< scale) (g:State y J scale cost d u v s U V)
   (hs:∀ q∈s,q∈l) (hl:0<l.prod)
   (h:verify scale cost result J l d u v=true):result (y)=true:=by
 induction l generalizing s d u v with
 | nil =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final hj hv;simpa[e,e'] using h
   rw[if_neg (g.cap hj hk hs hl).not_ge] at h
   contradiction
 | cons q l ih =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final hj hv;simpa[e,e'] using h
   rw[if_neg (g.cap hj hk hs hl).not_ge,Bool.and_eq_true] at h
   have hp:0<l.prod:=posL (by simpa using hl:0<q*l.prod)
   by_cases hx:q∈s
   · obtain ⟨hd,g'⟩:=g.take hx
     have h₁:=h.1
     rw[decide_eq_true hd,Bool.not_true,Bool.false_or] at h₁
     exact ih g' (fun r hr => (List.mem_cons.mp (hs _ (mem_erase.mp hr).2)).resolve_left
       (mem_erase.mp hr).1) hp h₁
   exact ih g (fun r hr => (List.mem_cons.mp (hs _ hr)).resolve_left
     (by rintro rfl;exact hx hr)) hp h.2
end NR.ProductTree
namespace NR.Fermat
open Finset Prefix
variable {n p a b q J r:ℕ} {s:Finset ℕ}
lemma first (p q:ℕ) (h:q=3∨q=7∨q=31):regular p q:=by
 rcases h with rfl|rfl|rfl
 · exact ⟨1,0,by simp⟩
 · exact ⟨2,0,by simp⟩
 · exact ⟨4,0,by simp⟩
namespace Frame
variable (f:Frame n p a b J)
include f
lemma even (hq:q∈(side (2*n)).primeFactors) (hj:J<13):
   2∣(side (2*n)).factorization q+1:=by
 have hh:=(f.factors hq).2.2.2
 rcases parityN ((side (2*n)).factorization q+1) with h|h
 · exact even_iff_two_dvd.mp h
 have he:=oddMod.mp h
 obtain ⟨hd,_,_,hb⟩:=f.odd_length hq (by omega) h dvd_rfl
 have:=leDvd f.pos hd
 omega
lemma witness (hq:q∈exceptions p (side (2*n)).primeFactors):
   ∃ r:ℕ,r.Prime∧3≤r∧r≠p∧r∣block q ((side (2*n)).factorization q)∧
     (J<13→ r∣q+1):=by
 obtain ⟨hq,hr⟩:=mem_exceptions.mp hq
 obtain ⟨_,_,ho,he⟩:=f.factors hq
 rcases parityN ((side (2*n)).factorization q+1) with h|h
 · have hn:=mt (regular_of_smooth f.pp ho) hr
   push Not at hn
   obtain ⟨r,hp,hd,h2,hp'⟩:=hn
   have hs:q+1∣block q ((side (2*n)).factorization q):=by
     rw[←Cyclotomic.value_two]
     exact Cyclotomic.value_dvd _ (by decide) (even_iff_two_dvd.mp h)
   exact ⟨r,hp,by have:=hp.two_le;omega,hp',hd.trans hs,fun _ => hd⟩
 have he':=oddMod.mp h
 obtain ⟨hd,h2,hp,h13⟩:=f.odd_length hq (by omega) h dvd_rfl
 obtain ⟨r,hr,hrd⟩:=Nat.exists_prime_and_dvd (by omega:
   block q ((side (2*n)).factorization q)≠1)
 have hr2:r≠2:=fun he => h2 (he ▸ hrd)
 exact ⟨r,hr,by have:=hr.two_le;omega,fun he => hp (he ▸ hrd),hrd,
   by have:=leDvd f.pos hd;omega⟩
lemma charge (hs:s ⊆ exceptions p (side (2*n)).primeFactors):
   ∃ d:ℕ,d∣J∧¬2∣d∧3^s.card≤d:=by
 classical
 choose! w hw using (fun q (h:q∈s) => f.witness (q:=q) (hs h))
 let d:=∏ q∈s,w q
 have hd:d∣sigma (side (2*n)):=by
   have hsub:s ⊆ (side (2*n)).primeFactors:=fun q h => (mem_exceptions.mp (hs h)).1
   rw[sigma_blocks (side_pos f.gt)]
   exact (prod_dvd_prod_of_dvd _ _ (fun q h => (hw q h).2.2.2.1)).trans
     (prod_dvd_prod_of_subset _ _ _ hsub)
 have hh (r:ℕ) (hr:r.Prime) (h:r∣d):3≤r∧r≠p:=by
   obtain ⟨q,hq,he⟩:=(hr.prime.dvd_finsetProd_iff (S:=s) w).mp h
   have ht:=(Nat.dvd_prime (hw q hq).1).mp he
   rw[ht.resolve_left hr.ne_one]
   exact ⟨(hw q hq).2.1,(hw q hq).2.2.1⟩
 have h2:¬2∣d:=fun h => (by decide:¬3≤2) (hh 2 pr2 h).1
 refine ⟨d,f.cancel h2 (fun h => (hh p f.pp h).2 rfl) hd,h2,?_⟩
 rw[←prod_const]
 exact prod_le_prod' (fun q h => (hw q h).2.1)
lemma least (hq:q∈exceptions p (side (2*n)).primeFactors):5≤q:=by
 obtain ⟨h,hr⟩:=mem_exceptions.mp hq
 obtain ⟨_,h3,ho,_⟩:=f.factors h
 have hne:q≠3:=fun he => hr (first _ _ (.inl he))
 have:=oddMod.mp ho
 omega
lemma paid (hq:q∈exceptions p (side (2*n)).primeFactors) (hj:J<13):
   ∃ r:ℕ,r.Prime∧3≤r∧r∣J∧r∣q+1:=by
 obtain ⟨r,hr,h3,hp,hd,hs⟩:=f.witness hq
 have hc:=f.cancel (x:=r) (by rw[Nat.dvd_prime hr];omega)
   (by rw[Nat.dvd_prime hr];have:=f.big;omega)
   (hd.trans (f.block_dvd (mem_exceptions.mp hq).1))
 exact ⟨r,hr,h3,hc,hs hj⟩
end Frame
end NR.Fermat
namespace NR.Fermat
open Finset Prefix Size
variable {n p a b q J x y:ℕ} {s t:Finset ℕ}
noncomputable def gain (y q:ℕ):ℝ:=
 (block q (y.factorization q):ℝ)/(q:ℝ)^y.factorization q
noncomputable def bulk (y:ℕ) (s:Finset ℕ):ℝ:=∏ q∈s,gain y q
lemma gain_one (hq:1<q):1≤gain y q:=by
 have he:q^y.factorization q≤block q (y.factorization q):=by
   rw[block,sum_range_succ]
   exact Nat.le_add_left _ _
 rw[gain,le_div_iff₀ (by positivity),one_mul]
 exact_mod_cast he
lemma gain_le (hq:1<q):gain y q≤(q:ℝ)/(q-1):=by
 have h:(1:ℝ)<q:=by exact_mod_cast hq
 rw[gain,div_le_div_iff₀ (by positivity) (by linarith),mul_comm _ ((q:ℝ)-1),
   ←castOne (R:=ℝ),←castSub hq.le]
 exact_mod_cast (block_bound hq (y.factorization q)).le
lemma bulk_pos (hs:∀ q∈s,1<q):0<bulk y s:=
 prod_pos fun _ h => lt_of_lt_of_le zero_lt_one (gain_one (hs _ h))
lemma bulk_le (hs:∀ q∈s,1<q):bulk y s≤ratio s:=
 prod_le_prod (fun _ h => zero_le_one.trans (gain_one (hs _ h)))
   (fun _ h => gain_le (hs _ h))
lemma bulk_eq (hy:0<y):bulk y y.primeFactors=(sigma y:ℝ)/y:=by
 have he:(∏ q∈y.primeFactors,q^y.factorization q)=y:=
   pfProd hy.ne'
 rw[bulk,show (∏ q∈y.primeFactors,gain y q)=
   (∏ q∈y.primeFactors,(block q (y.factorization q):ℝ)) /
   ∏ q∈y.primeFactors,(q:ℝ)^y.factorization q from prod_div_distrib _ _,
   sigma_blocks hy,castProd]
 congr 1
 exact_mod_cast he
lemma ratio_max {l:ℕ} (hl:1<l) (hs:∀ q∈s,l≤q):
   ratio s≤((l:ℝ)/(l-1))^s.card:=by
 rw[←prod_const]
 have h:(1:ℝ)<l:=by exact_mod_cast hl
 apply prod_le_prod
 · intro q hq
   have h':(l:ℝ)≤q:=by exact_mod_cast hs _ hq
   exact div_nonneg (by positivity) (by linarith)
 intro q hq
 have h':(l:ℝ)≤q:=by exact_mod_cast hs _ hq
 rw[div_le_div_iff₀ (by linarith) (by linarith)]
 nlinarith
def early:Finset ℕ:={3,7,31}
namespace Frame
variable (f:Frame n p a b J)
include f
lemma lower (hd:x∣side (2*n)):4*sigma x<x*J:=by
 have ht:=f.gt
 have hv:=side_pos ht
 have hx:=Nat.pos_of_dvd_of_pos hd hv
 have hm:=leDvd (show 0<2*n by omega) f.pd
 have hp:=f.big
 have hs:=sigma_pos hx
 have he:=mulL (4*p) (Ten.sigma_ratio hd hv)
 rw[←mul_assoc (4*p) x,mul_comm (4*p) x,mul_assoc x,f.equation] at he
 have hh:(p-1)*(2*n)^2<p*side (2*n):=by
   unfold side
   rw[Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
   have:=leMulL ((2*n)^2) (by omega:0<p)
   have:p<(2*n)^2:=by nlinarith
   omega
 apply lt_of_mul_lt_mul_right (a:=(p-1)*(2*n)^2)
 calc
   _<4*sigma x*(p*side (2*n)):=ltMulL hh (by positivity)
   _≤_:=by nlinarith only[he]
 · exact nonnegN _
lemma six:6≤J:=by
 have h:=f.lower (pfDvd f.three)
 rw[sigma_prime pr3] at h
 omega
lemma upper (hb:257≤p):
   (J:ℝ)<257/64*bulk (side (2*n)) (side (2*n)).primeFactors:=by
 have hy:=side_pos f.gt
 have hs:=sigma_pos hy
 have hm':0<2*n:=by have:=f.gt;omega
 have hh:64*4*p*side (2*n)<257*((p-1)*(2*n)^2):=by
   have hl:64*4*p≤257*(p-1):=by omega
   have hm:side (2*n)<(2*n)^2:=by unfold side;have:=pow_pos hm' 2;omega
   exact (ltMulL hm (by positivity:0<64*4*p)).trans_le
     (by rw[←mul_assoc];exact mulR _ hl)
 have he:64*J*side (2*n)<257*sigma (side (2*n)):=by
   apply lt_of_mul_lt_mul_right (a:=(p-1)*(2*n)^2)
   nlinarith only[ltMulR hh hs,
     congrArg (fun z => 64*z*side (2*n)) f.equation]
   exact nonnegN _
 rw[bulk_eq hy,←mul_div_assoc,lt_div_iff₀ (by positivity),div_mul_eq_mul_div,
   lt_div_iff₀ (by norm_num),mul_comm _ 64,←mul_assoc]
 exact_mod_cast he
lemma precise (hb:257≤p) (hs:s=exceptions p (side (2*n)).primeFactors)
   (ht:t=(side (2*n)).primeFactors ∩ early):
   (J:ℝ)< (4101/1000)*bulk (side (2*n)) t*bulk (side (2*n)) s:=by
 classical
 let y:=side (2*n)
 let u:=y.primeFactors \ early
 let v:=u.filter (regular p)
 have hv:ratio v≤127/125*(201/200):=by
   apply regular_tail f.pp hb
   intro q hq
   obtain ⟨h,hr⟩:=mem_filter.mp hq
   obtain ⟨h,he⟩:=mem_sdiff.mp h
   simp[early] at he
   obtain ⟨hp,h3,_⟩:=f.factors h
   exact ⟨hp,h3,he.1,he.2.1,he.2.2,hr⟩
 have hs':s=u.filter (fun q => ¬regular p q):=by
   ext q
   rw[hs,mem_exceptions,mem_filter,mem_sdiff]
   refine ⟨fun h => ⟨⟨h.1,fun he => h.2 (first p q ?_)⟩,h.2⟩,
     fun h => ⟨h.1.1,h.2⟩⟩
   simpa[early] using he
 have ht':t ∪ u=y.primeFactors:=by
   rw[ht]
   ext q
   simp only[u,y,mem_union,mem_inter,mem_sdiff]
   tauto
 have hd:Disjoint t u:=disjoint_left.mpr fun q h h' =>
   (mem_sdiff.mp h').2 (mem_inter.mp (ht ▸ h:q∈(side (2*n)).primeFactors ∩ early)).2
 have hpq (q) (hq:q∈y.primeFactors):=(pfPrime hq).one_lt
 have hu:bulk y u≤ratio v*bulk y s:=by
   have he:bulk y u=bulk y v*bulk y s:=by
     rw[hs']
     exact (prod_filter_mul_prod_filter_not _ _ _).symm
   rw[he]
   exact mul_le_mul_of_nonneg_right
     (bulk_le (fun _ h => hpq _ (mem_sdiff.mp (mem_filter.mp h).1).1))
     (bulk_pos (fun _ h => hpq _ (mem_exceptions.mp (hs ▸ h:_∈exceptions p y.primeFactors)).1)).le
 have ht₀:0<bulk y t:=
   bulk_pos fun q h => hpq q (mem_inter.mp (ht ▸ h:q∈(side (2*n)).primeFactors ∩ early)).1
 have hs₀:0<bulk y s:=
   bulk_pos fun q h => hpq q (mem_exceptions.mp (hs ▸ h:q∈exceptions p y.primeFactors)).1
 have he:bulk y y.primeFactors=bulk y t*bulk y u:=by rw[←ht'];exact prod_union hd
 have h:(J:ℝ)<257/64*bulk y y.primeFactors:=f.upper hb
 rw[he] at h
 have hh:=hu.trans (mul_le_mul_of_nonneg_right hv hs₀.le)
 change (J:ℝ)< (4101/1000)*bulk y t*bulk y s
 nlinarith only[h,mul_le_mul_of_nonneg_left hh ht₀.le,mul_pos ht₀ hs₀]
end Frame
end NR.Fermat
namespace NR.Fermat
open Finset Prefix Size
variable {n J q:ℕ} {s t:Finset ℕ}
structure Gap (n J:ℕ) (s:Finset ℕ):Prop where
 pos:0<J
 three:3∈(side (2*n)).primeFactors
 six:6≤J
 lower:∀ {x:ℕ},x∣side (2*n)→4*sigma x<x*J
 charge:∃ d:ℕ,d∣J∧¬2∣d∧3^s.card≤d
 least:∀ {q:ℕ},q∈s→5≤q
 sub:s ⊆ (side (2*n)).primeFactors
 odd:∀ {q:ℕ},q∈(side (2*n)).primeFactors→ Odd q
 seven:7∉s
 eleven:11∈(side (2*n)).primeFactors→11∈s
 paid:∀ {q:ℕ},q∈s→ J<13→∃ r:ℕ,r.Prime∧3≤r∧r∣J∧r∣q+1
 one:J≤9→∀ {q:ℕ},q∈(side (2*n)).primeFactors→ q∈early∨q=11→
   (side (2*n)).factorization q=1
 precise:∀ {t:Finset ℕ},t=(side (2*n)).primeFactors ∩ early→
   (J:ℝ)< (4101/1000)*bulk (side (2*n)) t*bulk (side (2*n)) s
lemma gap_charges {k:ℕ} (hk:3≤k):
   (15:ℝ)/2*(5/4)^k≤3^k:=by
 induction k,hk using Nat.le_induction with
 | base => norm_num
 | succ k hk ih =>
   rw[pow_succ,pow_succ (3:ℝ)]
   linarith only[ih,show (0:ℝ)≤3^k by positivity]
lemma second_ratio (hsub:s ⊆ (side (2*n)).primeFactors)
   (hleast:∀ q∈s,5≤q) (hodd:∀ q∈(side (2*n)).primeFactors,Odd q)
   (hseven:7∉s) (hc:s.card≤2):
   ratio s≤5/4*(11/10):=by
 have h11 (q) (hq:q∈s) (hn:q≠5):11≤q:=by
   have hp:=pfPrime (hsub hq)
   have ho:=hodd q (hsub hq)
   have h7:q≠7:=fun he => hseven (he ▸ hq)
   have h9:q≠9:=fun he => (by decide:¬prN 9) (he ▸ hp)
   have:=hleast q hq
   have:=oddMod.mp ho
   omega
 have hl:(1:ℝ)≤(11:ℕ)/((11:ℕ)-1:ℝ):=by norm_num
 by_cases h5:5∈s
 · have h:=ratio_max (s:=s.erase 5) (by decide:1<11)
     (fun _ h => h11 _ (mem_erase.mp h).2 (mem_erase.mp h).1)
   have ht:=h.trans (pow_le_pow_right₀ hl (show (s.erase 5).card≤1 by
     rw[card_erase_of_mem h5];omega))
   have he:ratio s=((5:ℕ):ℝ)/(5-1)*ratio (s.erase 5):=
     (mul_prod_erase _ (fun p:ℕ => (p:ℝ)/(p-1)) h5).symm
   rw[he]
   norm_num at ht ⊢
   linarith
 have h:=(ratio_max (s:=s) (by decide:1<11)
   (fun _ h => h11 _ h (fun he => h5 (he ▸ h)))).trans (pow_le_pow_right₀ hl hc)
 exact h.trans (by norm_num)
namespace Gap
variable (f:Gap n J s)
include f
lemma second (hc:s.card≤2):ratio s≤5/4*(11/10):=
 second_ratio f.sub (fun _ => f.least) (fun _ => f.odd) f.seven hc
lemma split
   (ht:t=(side (2*n)).primeFactors ∩ early):
   (J:ℝ)< (4101/1000)*bulk (side (2*n)) t*ratio s:=by
 apply lt_of_lt_of_le (f.precise ht)
 have hh:0<bulk (side (2*n)) t:=by
   apply bulk_pos
   intro q h
   rw[ht] at h
   exact (pfPrime (mem_inter.mp h).1).one_lt
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply bulk_le
 intro q h
 exact (pfPrime (f.sub h)).one_lt
lemma rough:
   (J:ℝ)<15/2*ratio s:=by
 let t:=(side (2*n)).primeFactors ∩ early
 have ht:t ⊆ early:=inter_subset_right
 have he:∀ q∈early,1<q:=by decide
 have hh:=(bulk_le (y:=side (2*n)) (s:=t) (fun _ h => he _ (ht h))).trans
   (Lengths.ratio_mono ht he)
 have heq:ratio early=3/2*(7/6)*(31/30):=by norm_num[ratio,early]
 rw[heq] at hh
 have hp:0<ratio s:=ratio_pos fun q h => by
   have:=f.least (q:=q) h
   omega
 linarith only[f.split (t:=t) rfl,mul_le_mul_of_nonneg_right hh hp.le,hp]
lemma nine:
   J≤9∧s.card≤2∧(s.card=2→ J=9):=by
 have hu:=f.rough
 obtain ⟨d,hd,ho,hc⟩:=f.charge
 have hm:=leDvd f.pos hd
 have hmax:=ratio_max (s:=s) (by decide:1<5) (fun _ h => f.least h)
 norm_num at hmax
 have h:(J:ℝ)<15/2*(5/4)^s.card:=by linarith
 have h2:s.card≤2:=by
   by_contra! hl
   have:=h.trans_le (gap_charges hl)
   exact this.not_ge (by exact_mod_cast hc.trans hm)
 by_cases he:s.card=2
 · have ht:(J:ℝ)<11:=by linarith only[hu,f.second h2]
   have ht':J<11:=by exact_mod_cast ht
   rw[he] at hc
   have hh:d=9:=by omega
   rw[hh] at hd
   exact ⟨by omega,h2,by omega⟩
 have ht:(J:ℝ)<10:=h.trans_le (by
   have:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤5/4) (show s.card≤1 by omega)
   linarith)
 have:J<10:=by exact_mod_cast ht
 exact ⟨by omega,h2,by omega⟩
lemma bound:J≤9:=f.nine.1
lemma single (hq:q∈(side (2*n)).primeFactors)
   (hx:q∈early∨q=11):
   gain (side (2*n)) q=1+(q:ℝ)⁻¹:=by
 have hp:=(pfPrime hq).pos
 rw[gain,f.one f.bound hq hx,show block q 1=q+1 by simp[block,sum_range_succ,add_comm]]
 push_cast
 rw[pow_one,add_div,div_self (by positivity),one_div]
lemma small {w:Finset ℕ} (ht:t=(side (2*n)).primeFactors ∩ early)
   (hs:t ⊆ w):bulk (side (2*n)) t≤Size.weight w:=by
 have he:bulk (side (2*n)) t=Size.weight t:=by
   apply prod_congr rfl
   intro q h
   rw[ht] at h
   exact f.single (mem_inter.mp h).1 (.inl (mem_inter.mp h).2)
 rw[he]
 exact prod_le_prod_of_subset_of_one_le hs (fun _ _ => by positivity)
   (fun _ _ _ => le_add_of_nonneg_right (by positivity))
lemma tight:
   (J:ℝ)<646/100*ratio s:=by
 let t:=(side (2*n)).primeFactors ∩ early
 have hu:=f.small (t:=t) rfl inter_subset_right
 have he:Size.weight early=4/3*(8/7)*(32/31):=by norm_num[Size.weight,early]
 rw[he] at hu
 have hp:0<ratio s:=ratio_pos fun q h => by
   have:=f.least (q:=q) h
   omega
 linarith only[f.split (t:=t) rfl,mul_le_mul_of_nonneg_right hu hp.le,hp]
lemma only:J=6:=by
 obtain ⟨h9,h2,hc⟩:=f.nine
 have h6:=f.six
 have h:=f.tight
 have h8:J≤8:=by
   have ht:(J:ℝ)<9:=by linarith only[h,f.second h2]
   exact Nat.le_of_lt_succ (by exact_mod_cast ht:J<9)
 have h1:s.card≤1:=by
   by_contra! hh
   have:=hc (by omega)
   omega
 by_contra hn
 have hm:∀ q∈s,13≤q:=by
   intro q hq
   obtain ⟨r,hpr,hr,hd,hs⟩:=f.paid hq (by omega)
   have hro:Odd r:=hpr.odd_of_ne_two (by omega)
   have hl:=leDvd f.pos hd
   have hrl:r=7:=by
     have:=oddMod.mp hro
     interval_cases J <;> interval_cases r <;> omega
   rw[hrl] at hs
   have:=oddMod.mp (f.odd (f.sub hq))
   omega
 have ht:=(ratio_max (by decide:1<13) hm).trans
   (pow_le_pow_right₀ (by norm_num) h1)
 norm_num at ht
 have hh:(J:ℝ)<7:=by linarith
 have:J<7:=by exact_mod_cast hh
 omega
lemma no_small:
   5∉(side (2*n)).primeFactors∧7∉(side (2*n)).primeFactors∧
     (11∈(side (2*n)).primeFactors→31∉(side (2*n)).primeFactors):=by
 have hj:=f.only
 have h3:=pfDvd f.three
 constructor
 · intro h
   have h:=f.lower ((by decide:copN 3 5).mul_dvd_of_dvd_of_dvd h3
     (pfDvd h))
   rw[hj,sigma_mul (by decide),sigma_prime pr3,sigma_prime pr5] at h
   omega
 constructor
 · intro h
   have h:=f.lower ((by decide:copN 3 7).mul_dvd_of_dvd_of_dvd h3
     (pfDvd h))
   rw[hj,sigma_mul (by decide),sigma_prime pr3,
     sigma_prime (by decide:prN 7)] at h
   omega
 intro h k
 have hh:=(by decide:copN 3 11).mul_dvd_of_dvd_of_dvd h3
   (pfDvd h)
 have hh:=f.lower ((by decide:copN (3*11) 31).mul_dvd_of_dvd_of_dvd hh
   (pfDvd k))
 rw[hj,sigma_mul (by decide),sigma_mul (by decide),sigma_prime pr3,
   sigma_prime (by decide:prN 11),sigma_prime (by decide:prN 31)] at hh
 omega
lemma forces_eleven:11∈(side (2*n)).primeFactors:=by
 by_contra h11
 let t:=(side (2*n)).primeFactors ∩ early
 obtain ⟨_,h2,hc⟩:=f.nine
 have hj:=f.only
 have h1:s.card≤1:=by
   by_contra! hh
   have:=hc (by omega)
   omega
 obtain ⟨h5,h7,_⟩:=f.no_small
 have hm:∀ q∈s,17≤q:=by
   intro q hq
   obtain ⟨r,hpr,hr,hd,hs⟩:=f.paid hq (by omega)
   have hl:=leDvd f.pos hd
   have hrl:r=3:=by
     rw[hj] at hd
     have:=oddMod.mp (hpr.odd_of_ne_two (by omega))
     have:r≤6:=by omega
     interval_cases r <;> omega
   rw[hrl] at hs
   have h:=f.sub hq
   have:=oddMod.mp (f.odd h)
   have hn:q≠5:=fun he => h5 (he ▸ h)
   have hn':q≠11:=fun he => h11 (he ▸ h)
   omega
 have ht:=(ratio_max (by decide:1<17) hm).trans
   (pow_le_pow_right₀ (by norm_num) h1)
 norm_num at ht
 have hu:=f.small (t:=t) rfl (w:={3,31}) (by
   intro q hq
   obtain ⟨h,he⟩:=mem_inter.mp hq
   have hh:q≠7:=fun eq => h7 (eq ▸ h)
   simpa[early,hh] using he)
 rw[show Size.weight {3,31}=4/3*(32/31) by norm_num[Size.weight]] at hu
 have h:=f.split (t:=t) rfl
 have hp:0<ratio s:=ratio_pos fun q h => by have:=f.least h;omega
 rw[hj] at h
 norm_num only[castN] at h
 linarith only[h,mul_le_mul_of_nonneg_right hu hp.le,ht]
lemma impossible:False:=by
 let t:=(side (2*n)).primeFactors ∩ early
 have hj:=f.only
 have h11:=f.forces_eleven
 have h7:=f.no_small.2.1
 have h31:=f.no_small.2.2 h11
 have he:11∈s:=f.eleven h11
 obtain ⟨_,h2,hc⟩:=f.nine
 have h1:s.card≤1:=by
   by_contra! h
   have:=hc (by omega)
   omega
 have hs:s={11}:=eq_of_subset_of_card_le (singleton_subset_iff.mpr he)
   (by simpa using h1) |>.symm
 have ht:t={3}:=by
   ext q
   simp only[t,mem_inter,early,mem_insert,mem_singleton]
   have h3:=f.three
   grind
 have h:=f.precise (t:=t) rfl
 rw[hs,ht,bulk,bulk,prod_singleton,prod_singleton,
   f.single f.three (by decide),f.single h11 (.inr rfl),hj] at h
 norm_num at h
end Gap
end NR.Fermat
namespace NR.Fermat.Frame
open Finset Prefix Size
variable {n p a b J:ℕ} {s:Finset ℕ}
lemma second (f:Frame n p a b J) (hs:s=exceptions p (side (2*n)).primeFactors)
   (hc:s.card≤2):ratio s≤5/4*(11/10):=by
 subst s
 exact second_ratio (n:=n) (fun _ h => (mem_exceptions.mp h).1) (fun _ => f.least)
   (fun _ h => (f.factors h).2.2.1)
   (fun h => (mem_exceptions.mp h).2 (first _ _ (.inr (.inl rfl)))) hc
end NR.Fermat.Frame
namespace NR.Fermat
open Finset Prefix Size
open Ten (scaled)
variable {n a b J q:ℕ} {s:Finset ℕ}
def small17:Finset ℕ:={3,7,31,67,127,271,577,1087,2311}
set_option maxRecDepth 8192 in
lemma small_mem17 (hp:q.Prime) (h3:3≤q) (hg:regular 17 q) (hl:q+1≤2^12):
   q∈small17:=by
 obtain ⟨i,j,he⟩:=hg
 have h₁:=leMulR (2^(i+1)) (by positivity:0<17^j)
 have h₂:=leMulL (17^j) (by positivity:0<2^(i+1))
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^13)
 have hj:=(powLt (by decide:1<17)).mp (by omega:17^j<17^3)
 have check:∀ u:Fin 12,∀ v:Fin 3,let p:=2^(u.val+1)*17^v.val-1;
     3≤p→ p+1≤2^12→ p∈small17∨¬ p.Prime:=by decide +kernel
 have h:=check ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 exact (h h3 hl).resolve_right (not_not.mpr hp)
lemma reciprocal (hs:∀ q∈s,regular 17 q∧2^12<q+1):
   (∑ q∈s,(q:ℝ)⁻¹)≤1/100:=by
 have hh:=scaled (by decide:3≤17) (by decide:0<1) 12 (s:=s.image (·+1)) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   obtain ⟨⟨i,j,h⟩,hl⟩:=hs q hq
   exact ⟨⟨i,j,by rw[one_mul];exact h⟩,hl.le⟩)
 rw[sum_image (by intro x _ y _ h;exact cancelAdd h)] at hh
 have hl:(∑ q∈s,(1:ℚ)/q)≤1/100:=by
   apply le_trans (b:=2*∑ q∈s,(1:ℚ)/↑(q+1:ℕ))
   · rw[mul_sum]
     apply sum_le_sum
     intro q hq
     have h:(1:ℚ)≤q:=by exact_mod_cast (by have:=(hs q hq).2;omega:1≤q)
     push_cast
     rw[←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
     linarith
   norm_num only[castN] at hh
   linarith
 simp only[one_div] at hl ⊢
 have hh':=(Rat.cast_le (K:=ℝ)).mpr hl
 push_cast at hh'
 exact hh'
lemma seventeen_grid (hs:∀ q∈s,q.Prime∧3≤q∧regular 17 q):
   ratio s≤32/17:=by
 let u:=s.filter (fun q => q+1≤2^12)
 let v:=s.filter (fun q => ¬q+1≤2^12)
 have hu:ratio u≤792/425:=by
   apply le_trans (Lengths.ratio_mono (show u ⊆ small17 by
     intro q hq
     obtain ⟨h,h'⟩:=mem_filter.mp hq
     exact small_mem17 (hs _ h).1 (hs _ h).2.1 (hs _ h).2.2 h') (by decide))
   norm_num[ratio,small17,Finset.prod_insert]
 have hv (q) (hq:q∈v):=(hs _ (mem_filter.mp hq).1).1.one_lt
 have hl:=reciprocal (s:=v) (by
   intro q hq
   obtain ⟨h,h'⟩:=mem_filter.mp hq
   exact ⟨(hs _ h).2.2,lt_of_not_ge h'⟩)
 have he:ratio s=ratio u*ratio v:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[he]
 have hh:=ratio_pos hv
 linarith only[mul_le_mul_of_nonneg_right hu hh.le,Size.loss hv,
   mul_le_mul_of_nonneg_left hl hh.le]
lemma charge_limit {k:ℕ} (hk:3≤k):
   (8:ℝ)*(5/4)^k≤3^k:=by
 induction k,hk using Nat.le_induction with
 | base => norm_num
 | succ k hk ih =>
   rw[pow_succ,pow_succ (3:ℝ)]
   linarith only[ih,show (0:ℝ)≤3^k by positivity]
namespace Frame
variable (f:Frame n 17 a b J)
include f
lemma rough17 (hs:s=exceptions 17 (side (2*n)).primeFactors):
   (J:ℝ)<8*ratio s:=by
 classical
 let u:=(side (2*n)).primeFactors.filter (regular 17)
 have hu:ratio u≤32/17:=by
   apply seventeen_grid
   intro q hq
   obtain ⟨h,he⟩:=mem_filter.mp hq
   obtain ⟨hp,h3,_⟩:=f.factors h
   exact ⟨hp,h3,he⟩
 have hh:=ratio_bound f.hn f.quot
 have hr:ratio (2*n).primeFactors=17/8:=by
   rw[f.primes];norm_num[ratio]
 have he:ratio (side (2*n)).primeFactors=ratio u*ratio s:=by
   rw[hs]
   exact (prod_filter_mul_prod_filter_not _ _ _).symm
 rw[support,ratio_union (coprime (by have:=f.gt;omega:0<2*n)).disjoint_primeFactors,
   hr,he] at hh
 have hp:0<ratio s:=ratio_pos fun q h => by
   have:=f.least (q:=q) (hs ▸ h)
   omega
 linarith only[hh,mul_le_mul_of_nonneg_right hu hp.le]
lemma nine17 (hs:s=exceptions 17 (side (2*n)).primeFactors):
   J≤9∧s.card≤2∧(s.card=2→ J=9):=by
 have hu:=f.rough17 hs
 obtain ⟨d,hd,ho,hc⟩:=f.charge hs.subset
 have hm:=leDvd f.pos hd
 have hmax:=ratio_max (s:=s) (by decide:1<5) (fun _ h => f.least (hs ▸ h))
 norm_num at hmax
 have h:(J:ℝ)<8*(5/4)^s.card:=by linarith
 have h2:s.card≤2:=by
   by_contra! hl
   have:=h.trans_le (charge_limit hl)
   exact this.not_ge (by exact_mod_cast hc.trans hm)
 by_cases he:s.card=2
 · have ht:(J:ℝ)<11:=by linarith only[hu,f.second hs h2]
   have ht':J<11:=by exact_mod_cast ht
   rw[he] at hc
   have hh:d=9:=by omega
   rw[hh] at hd
   exact ⟨by omega,h2,by omega⟩
 have ht:(J:ℝ)<10:=h.trans_le (by
   have:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤5/4) (show s.card≤1 by omega)
   linarith)
 have:J<10:=by exact_mod_cast ht
 exact ⟨by omega,h2,by omega⟩
lemma bound17:J≤9:=(f.nine17 rfl).1
end Frame
end NR.Fermat
namespace NR.Fermat
open Finset Prefix OddPower
variable {n a b J q x y:ℕ}
def out (x:ℕ):=rest 17 (rest 2 x)
lemma out_pos (hx:0<x):0<out x:=rest_pos _ (rest_pos _ hx)
lemma out_dvd:out x∣x:=(rest_dvd 17 _).trans (rest_dvd 2 x)
lemma out_mul (x y:ℕ):out (x*y)=out x*out y:=by
 rw[out,rest_mul,rest_mul];rfl
lemma out_prod (s:Finset ℕ) (f:ℕ→ℕ):
   out (∏ q∈s,f q)=∏ q∈s,out (f q):=by
 induction s using Finset.induction_on with
 | empty => rw[prod_empty,prod_empty];decide +kernel
 | @insert a s ha ih => rw[prod_insert ha,prod_insert ha,out_mul,ih]
lemma out_mono (hd:x∣y):out x∣out y:=by
 obtain ⟨k,rfl⟩:=hd
 rw[out_mul];exact dvd_mul_right _ _
lemma out_clean (hx:0<x):¬2∣out x∧¬17∣out x:=
 ⟨fun h => ordND pr2 hx.ne' (h.trans (rest_dvd 17 _)),
   ordND (by decide:prN 17) (rest_pos 2 hx).ne'⟩
lemma out_form (hx:0<x):part 2 x*part 17 x*out x=x:=by
 have h17:(rest 2 x).factorization 17=x.factorization 17:=by
   have he:=congrArg (fun y => Nat.factorization y 17) (part_rest 2 x)
   rw[facMul (part_pos _ _).ne' (rest_pos _ hx).ne',Finsupp.add_apply,
     facZero (show ¬17∣part 2 x from
       fun h => (by decide:¬17∣2) ((by decide:prN 17).dvd_of_dvd_pow h)),zero_add] at he
   exact he
 rw[out,mul_assoc,show part 17 x=part 17 (rest 2 x) by rw[part,part,h17]]
 exact (congrArg (part 2 x * ·) (part_rest 17 (rest 2 x))).trans (part_rest 2 x)
lemma express (ho:Odd q):
   ∃ i j:ℕ,q+1=2^(i+1)*17^j*out (q+1):=by
 have hp:=pr2.factorization_pos_of_dvd (by omega:q+1≠0)
   (by have:=oddMod.mp ho;omega)
 exact ⟨(q+1).factorization 2-1,(q+1).factorization 17,by
   rw[subAdd hp];exact (out_form (by omega)).symm⟩
namespace Frame
variable (f:Frame n 17 a b J)
include f
lemma all:out (sigma (side (2*n)))∣J:=by
 obtain ⟨h2,h17⟩:=out_clean (sigma_pos (side_pos f.gt))
 exact f.cancel h2 h17 out_dvd
lemma successors (hq:q∈(side (2*n)).primeFactors):
   out (q+1)∣out (block q ((side (2*n)).factorization q)):=by
 apply out_mono
 rw[←Cyclotomic.value_two]
 exact Cyclotomic.value_dvd _ (by decide) (f.even hq (by have:=f.bound17;omega))
lemma costs:(∏ q∈(side (2*n)).primeFactors,out (q+1))∣J:=by
 apply dvd_trans _ (all f)
 rw[sigma_blocks (side_pos f.gt),out_prod]
 exact prod_dvd_prod_of_dvd _ _ (fun _ => successors f)
lemma individual (hq:q∈(side (2*n)).primeFactors):out (q+1)∣J:=
 (dvd_prod_of_mem _ hq).trans (costs f)
end Frame
end NR.Fermat
namespace NR.Fermat
open Finset Prefix
variable {n a b J q p k:ℕ}
namespace Frame
variable (f:Frame n 17 a b J)
include f
lemma fourth17 (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q≠1):q^2+1∣sigma (side (2*n)):=by
 let e:=(side (2*n)).factorization q
 have hp:=(f.factors hq).1
 have hh:=f.bound17
 have h4:4∣e+1:=by
   have h2:2∣e+1:=f.even hq (by omega)
   have h0:0<e:=(f.factors hq).2.2.2
   change e≠1 at he
   by_contra h
   have ho:Odd ((e+1)/2-1+1):=oddMod.mpr (by omega)
   obtain ⟨hd,_,_,hl⟩:=f.odd_length hq (by omega) ho
     (show (e+1)/2-1+1∣e+1 from ⟨2,by omega⟩)
   have:=leDvd f.pos hd
   omega
 obtain ⟨d,hd⟩:=h4
 have hd0:0<d:=by omega
 apply dvd_trans _ (f.block_dvd hq)
 change q^2+1∣block q e
 rw[OddPower.split_block hp.one_lt (by decide:0<4) hd0 hd]
 apply dvd_mul_of_dvd_left
 rw[show 4-1=2*1+1 by decide,block_odd_index]
 rw[show block (q^2) 1=q^2+1 by simp[block,sum_range_succ,add_comm]]
 exact dvd_mul_left _ _
lemma square17 (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q≠1):
   ∃ k:ℕ,0<k∧q^2+1=2*17^k:=by
 obtain ⟨_,h3,ho,_⟩:=f.factors hq
 have hd:=f.fourth17 hq he
 have hc:=out_clean (by omega:0<q^2+1)
 have hout:out (q^2+1)=1:=by
   by_contra h
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd h
   have hh:=hpd.trans out_dvd
   have hne:p≠17:=fun h => hc.2 (h ▸ hpd)
   have hne':p≠2:=fun h => hc.1 (h ▸ hpd)
   have hc':=f.cancel (x:=p) (by rw[Nat.dvd_prime hp];omega)
     (by rw[Nat.dvd_prime hp];omega) (hh.trans hd)
   have hle:=(leDvd f.pos hc').trans f.bound17
   have ht:3≤p:=by
     have:=hp.two_le
     have:p≠2:=fun h => hc.1 (h ▸ hpd)
     omega
   have h4:=four_dvd_of_square hp ht hh
   have:p≠5:=by
     intro h
     rw[h] at hc'
     have:=f.six
     have:=f.bound17
     omega
   exact (by decide:∀ i:Fin 10,i.val.Prime→3≤ i.val→4∣i.val-1→ i.val≠5→ False)
     ⟨p,by omega⟩ hp ht h4 this
 have h8:=odd_square_mod_eight ho
 unfold modN at h8
 have h2:part 2 (q^2+1)=2:=by
   have h1:=pr2.factorization_pos_of_dvd (by omega:q^2+1≠0) (by omega)
   have hn:¬2≤Nat.factorization (q^2+1) 2:=fun ht => by
     have:=(pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd (q^2+1) 2)
     omega
   rw[part,show Nat.factorization (q^2+1) 2=1 by omega,pow_one]
 have hu:=out_form (by omega:0<q^2+1)
 rw[h2] at hu
 rw[hout,mul_one,part] at hu
 refine ⟨_,?_,hu.symm⟩
 by_contra! hk
 rw[Nat.eq_zero_of_le_zero hk,pow_zero] at hu
 nlinarith
end Frame
lemma square_bound (hq:3≤q) (hk:0<k) (he:q^2+1=2*17^k)
   (ho:out (q+1)≤9):q+1≤288*k:=by
 have h17:¬ 17∣q+1:=by
   intro h
   have h0:17∣q^2+1:=he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self 17 hk.ne') _
   rw[Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod] at h0
   rw[show q%17=16 by omega] at h0
   contradiction
 have hb:=block_identity (by decide:1≤17) (k-1)
 rw[subAdd hk] at hb
 have hd:q+1∣32*block 17 (k-1):=by
   refine ⟨q-1,?_⟩
   rw[Nat.mul_sub,Nat.mul_one]
   change 16*block 17 (k-1)+1=17^k at hb
   nlinarith[subAdd (show q+1≤(q+1)*q by nlinarith)]
 have ht:=Six.two_length (e:=k-1) (by decide:3≤17) (by decide) (.inr (by decide))
 rw[subAdd hk] at ht
 have hpart:part 2 (q+1)∣32*k:=by
   have hn:=(block_pos 17 (k-1)).ne'
   have he':=(Nat.factorization_le_iff_dvd (by omega:q+1≠0)
     (mul_ne_zero (by decide) hn)).mpr hd
   apply dvd_trans (pow_dvd_pow 2 (he' 2))
   rw[Nat.ordProj_mul _ (by decide) hn,show 2^Nat.factorization 32 2=32 by decide +kernel]
   exact Nat.mul_dvd_mul_left 32 ht
 have hq':=out_form (by omega:0<q+1)
 rw[show part 17 (q+1)=1 by rw[part,facZero h17,pow_zero],
   mul_one] at hq'
 nlinarith only[hq',mulBoth (leDvd (by omega:0<32*k) hpart) ho]
lemma square_cases (hq:3≤q) (hk:0<k) (he:q^2+1=2*17^k)
   (ho:out (q+1)≤9):False:=by
 have h:=square_bound hq hk he ho
 have hle:k<8:=by
   have H:∀ t:ℕ,8≤t→(288*t)^2<17^t:=by
     intro t ht
     induction t,ht using Nat.le_induction with
     | base => decide
     | succ t ht ih => rw[pow_succ 17];nlinarith
   by_contra! h'
   nlinarith[H _ h']
 have hq':Nat.sqrt (2*17^k-1)=q:=by rw[←he,addSub,Nat.sqrt_eq']
 have hcheck:∀ t:Fin 8,0<t.val→(Nat.sqrt (2*17^t.val-1))^2+1=2*17^t.val→
     False:=by decide +kernel
 rw[←hq'] at he
 exact hcheck ⟨k,hle⟩ hk he
lemma Frame.simple (f:Frame n 17 a b J) (hq:q∈(side (2*n)).primeFactors):
   (side (2*n)).factorization q=1:=by
 by_contra h
 obtain ⟨k,hk,he⟩:=f.square17 hq h
 exact square_cases (f.factors hq).2.1 hk he ((leDvd f.pos (f.individual hq)).trans f.bound17)
end NR.Fermat
namespace NR.Ten
open Prefix Finset
variable {n a b J q u v T x d:ℕ}
def sign (d x:ℕ):Prop:=x ≡ 1 [MOD d]∨x ≡ d-1 [MOD d]
lemma sign_of_primes (hd:(d-1)^2 ≡ 1 [MOD d]) (hx:0<x)
   (h:∀ q∈x.primeFactors,sign d q):sign d x:=by
 induction x using Nat.recOnMul with
 | zero => omega
 | one => exact .inl (Nat.ModEq.refl _)
 | prime p hp => exact h _ (by simp[hp])
 | mul a b ia ib =>
   have ha:=ia (Nat.pos_of_mul_pos_right hx) (fun _ hq =>
     h _ (pfMono (dvd_mul_right a b) hx.ne' hq))
   have hb:=ib (posL hx) (fun _ hq =>
     h _ (pfMono (dvd_mul_left b a) hx.ne' hq))
   rcases ha with ha|ha <;> rcases hb with hb|hb
   · exact .inl (by simpa using ha.mul hb)
   · exact .inr (by simpa using ha.mul hb)
   · exact .inr (by simpa using ha.mul hb)
   · exact .inl ((ha.mul hb).trans (by rwa[←sq]))
structure Cube (n u v T x:ℕ):Prop extends Frame n (3*u) (3*v) 9 where
 ht:T=2^u*5^v
 parity:Odd (u+v)
 minus:T%9=8
 eqn:3*x+T=T^2+1
 xp:0<x
 clean:¬ 3∣x
lemma make_cube (f:Frame n (3*u) (3*v) J):
   ∃ T x,Cube n u v T x:=by
 obtain ⟨hj,he,ho⟩:=f.cube_data rfl rfl
 subst J
 let T:=2^u*5^v
 have hm:2*n=T^3:=by
   rw[f.form,mul_comm 3 u,mul_comm 3 v,pow_mul,pow_mul,←mul_pow]
 have h3:T ≡ 2 [MOD 3]:=by
   obtain ⟨k,hk⟩:=ho
   have h:=((by decide:5 ≡ 2 [MOD 3]).pow v).mul_left (2^u)
   rw[←pow_add,hk,pow_succ,pow_mul] at h
   exact h.trans (by simpa using ((by decide:2^2 ≡ 1 [MOD 3]).pow k).mul_right 2)
 have h27:=(pr3.pow_dvd_iff_le_factorization (side_pos f.gt).ne').mpr he.ge
 have ht:1≤T^(3*2):=by rw[pow_mul,←hm];have:=f.ten;nlinarith
 rw[side,hm,←pow_mul,←modSub ht] at h27
 have hm9:T%9=8:=by
   have h:=((Nat.mod_modEq T 27).pow 6).trans h27.symm
   have r:=((Nat.mod_modEq T 27).of_dvd (by decide:3∣27)).trans h3
   have:=(by decide:∀ j:Fin 27,j.val ≡ 2 [MOD 3]→ j.val^6 ≡ 1 [MOD 27]→
     j.val%9=8) ⟨_,Nat.mod_lt T (by decide)⟩ r h
   change T%27%9=8 at this
   omega
 have hs:T≤T^2+1:=by nlinarith
 have hd:3∣T^2+1-T:=by
   rw[←modSub hs]
   exact h3.trans ((by decide:2 ≡ 2^2+1 [MOD 3]).trans ((h3.pow 2).add_right 1).symm)
 obtain ⟨x,hx⟩:=hd
 have heq:3*x+T=T^2+1:=by omega
 refine ⟨T,x,f,rfl,ho,hm9,heq,by nlinarith,?_⟩
 have hh:=(Nat.mod_modEq T 9).symm
 rw[hm9] at hh
 have hsq:=hh.pow 2
 unfold modN at hsq
 omega
namespace Cube
variable (f:Cube n u v T x)
include f
lemma up:0<u:=by have:=f.ha;omega
lemma vp:0<v:=by have:=f.hb;omega
lemma center:2*n=T^3:=by
 rw[f.form,f.ht,mul_comm 3 u,mul_comm 3 v,pow_mul,pow_mul,mul_pow]
lemma upper:2*n+1=(T+1)*(3*x):=by
 rw[f.center]
 nlinarith only[congrArg (fun z => (T+1)*z) f.eqn]
lemma upper_mem (hq:q∈x.primeFactors):q∈(2*n+1).primeFactors:=by
 apply pfMono _ (by omega:2*n+1≠0) hq
 rw[f.upper]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
lemma side_mem (hq:q∈x.primeFactors):q∈(side (2*n)).primeFactors:=by
 apply pfMono _ (side_pos f.gt).ne' (f.upper_mem hq)
 rw[side_eq]
 exact dvd_mul_left _ _
lemma order (hq:q∈x.primeFactors):3∣q-1:=by
 have hp:=pfPrime hq
 haveI:Fact q.Prime:=⟨hp⟩
 have hx:(-(T:ZMod q))^3=1:=by
   have hh:=Six.upper_neg (f.upper_mem hq)
   rw[f.center,castPow] at hh
   rw[(by decide:Odd 3).neg_pow,hh,neg_neg]
 have h0:-(T:ZMod q)≠0:=by
   intro h
   rw[h] at hx
   simp at hx
 have h1:-(T:ZMod q)≠1:=by
   intro h
   have hT:(T:ZMod q)= -1:=neg_eq_iff_eq_neg.mp h
   have hz:=(ZMod.natCast_eq_zero_iff _ q).mpr (pfDvd hq)
   have eq:(3:ZMod q)*x+T=(T:ZMod q)^2+1:=by
     simpa using congrArg (Nat.cast:ℕ→ ZMod q) f.eqn
   rw[hz,hT] at eq
   have h3:q∣3:=(ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;linear_combination -eq)
   have he:=(Nat.prime_dvd_prime_iff_eq hp pr3).mp h3
   exact f.clean (he ▸ pfDvd hq)
 rw[←orderOf_eq_prime hx h1]
 exact ZMod.orderOf_dvd_card_sub_one h0
lemma regular (hq:q∈x.primeFactors):
   7≤q∧∃ i j:ℕ,q+1=2^(i+1)*5^j:=by
 have ho:=(f.factors (f.side_mem hq)).2.2.1
 have h3:=f.order hq
 have ht:=(pfPrime hq).two_le
 obtain ⟨i,j,he⟩:=express ho
 have hd:=f.individual (f.side_mem hq)
 have hn:¬3∣out (q+1):=fun h => by have:=h.trans out_dvd;omega
 have hl:=leDvd (by decide:0<9) hd
 have h1:out (q+1)=1:=(by decide:∀ t:Fin 10,t.val∣9→¬3∣t.val→ t.val=1)
   ⟨out (q+1),Nat.lt_succ_of_le hl⟩ hd hn
 rw[h1,mul_one] at he
 have:=oddMod.mp ho
 exact ⟨by omega,i,j,he⟩
end Cube
end NR.Ten
namespace NR.Ten
open Prefix Finset
variable {n q u v T x i j:ℕ}
lemma five_square (hp:q.Prime) (hq:7≤q) (h5:5∣q+1):
   IsSquare (5:ZMod q):=by
 haveI:Fact q.Prime:=⟨hp⟩
 haveI:Fact (prN 5):=⟨pr5⟩
 have hz:=(ZMod.natCast_eq_zero_iff _ 5).mpr h5
 rw[Nat.cast_add,castOne,←eq_neg_iff_add_eq_zero] at hz
 have hs:IsSquare (q:ZMod 5):=by
   rw[hz]
   exact ZMod.exists_sq_eq_neg_one_iff.mpr (by decide)
 simpa using (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
   (by decide:5%4=1) (by omega:q≠2)).mp hs
namespace Cube
variable (f:Cube n u v T x)
include f
lemma even_excludes (hv:Even v) (hq:q∈x.primeFactors):5∣q+1:=by
 have hu:Odd u:=by have:=oddMod.mp f.parity;rw[evenMod] at hv;rw[oddMod];omega
 obtain ⟨w,hw⟩:=(by decide:Odd 3).mul hu
 obtain ⟨z,hz⟩:=Six.square_of_even (hv.mul_left 3) 5
 have hm:2*n=2*(2^w*z)^2:=by
   rw[f.form,hw,pow_succ,pow_mul,hz,mul_pow,pow_right_comm 2 2 w]
   ring
 obtain ⟨h7,i,j,he⟩:=f.regular hq
 by_cases h:j=0
 · rw[h,pow_zero,mul_one] at he
   have hi:3≤ i+1:=by
     by_contra! hc
     have:=powR (by decide:0<2) (show i+1≤2 by omega)
     omega
   have h8:8∣q+1:=by rw[he];exact pow_dvd_pow 2 hi
   have hd:=pfDvd (f.upper_mem hq)
   rw[hm] at hd
   have:=Six.neg_two (pfPrime hq) (by omega) hd
   omega
 rw[he]
 exact dvd_mul_of_dvd_right (dvd_pow_self 5 h) _
lemma v_odd:Odd v:=by
 by_contra h
 have hv:=Nat.not_odd_iff_even.mp h
 have hs:sign 5 x:=sign_of_primes (by decide) f.xp fun q hq => by
   have:=f.even_excludes hv hq
   right
   unfold modN
   omega
 have ht:5∣T:=by rw[f.ht];exact dvd_mul_of_dvd_right (dvd_pow_self 5 f.vp.ne') _
 have hh:5∣T^2:=dvd_pow ht (by decide)
 have:=f.eqn
 unfold sign modN at hs
 omega
lemma u_even:Even u:=by
 have:=oddMod.mp f.parity
 have:=oddMod.mp f.v_odd
 rw[evenMod]
 omega
lemma square_five:∃ z,2*n=5*z^2:=by
 obtain ⟨w,hw⟩:=(by decide:Odd 3).mul f.v_odd
 obtain ⟨z,hz⟩:=Six.square_of_even (f.u_even.mul_left 3) 2
 refine ⟨5^w*z,?_⟩
 rw[f.form,hw,pow_succ,pow_mul 5,hz,mul_pow,pow_right_comm 5 2 w]
 ring
lemma mixed (hq:q∈x.primeFactors) (hj:0<j) (he:q+1=2^(i+1)*5^j):
   q ≡ 1 [MOD 16]:=by
 have hp:=pfPrime hq
 haveI:Fact q.Prime:=⟨hp⟩
 have h7:=(f.regular hq).1
 have hs:=five_square hp h7 (by rw[he];exact dvd_mul_of_dvd_right (dvd_pow_self 5 hj.ne') _)
 obtain ⟨z,hz⟩:=f.square_five
 have hh:=Six.upper_neg (f.upper_mem hq)
 rw[hz] at hh
 push_cast at hh
 have h4:=ZMod.exists_sq_eq_neg_one_iff.mp
   (hh ▸ hs.mul (IsSquare.sq (z:ZMod q)):IsSquare (-1:ZMod q))
 have hi:i=0:=by
   by_contra h
   have:4∣q+1:=by rw[he];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega:2≤ i+1)) _
   omega
 rw[hi,show 2^(0+1)=2 by decide] at he
 have h3:=f.order hq
 have hj':j%2=0:=by
   have h:=(Six.reduce_power (by decide:5^2 ≡ 1 [MOD 3]) j).mul_left 2
   rw[←he] at h
   by_contra hc
   rw[show j%2=1 by omega] at h
   unfold modN at h
   omega
 have h:=(Six.reduce_power (by decide:5^2 ≡ 1 [MOD 8]) j)
 rw[hj',pow_zero] at h
 unfold modN at h ⊢
 omega
lemma split (hq:q∈x.primeFactors):
   q ≡ 1 [MOD 16]∨q ≡ 15 [MOD 16]∨q=7:=by
 obtain ⟨h7,i,j,he⟩:=f.regular hq
 by_cases hj:j=0
 · rw[hj,pow_zero,mul_one] at he
   by_cases hi:i+1≤3
   · have:=powR (by decide:0<2) hi
     right;right;omega
   have h16:16∣q+1:=by rw[he];exact pow_dvd_pow 2 (by omega:4≤ i+1)
   right;left
   unfold modN
   omega
 exact .inl (f.mixed hq (by omega:0<j) he)
lemma u_eq:u=2:=by
 have hs:sign 8 x:=sign_of_primes (by decide) f.xp fun q hq => by
   rcases f.split hq with h|h|rfl
   · exact .inl (h.of_dvd (by decide:8∣16))
   · exact .inr ((h.of_dvd (by decide:8∣16)).trans (by decide))
   exact .inr (by decide)
 have hu:=evenMod.mp f.u_even
 have hu':=f.up
 by_contra h
 have ht:8∣T:=by
   rw[f.ht]
   exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega:3≤u)) _
 have hh:8∣T^2:=dvd_pow ht (by decide)
 have:=f.eqn
 unfold sign modN at hs
 omega
end Cube
end NR.Ten
namespace NR.Ten
open Prefix Finset OddPower
variable {n a b J u v T x:ℕ}
namespace Cube
variable (f:Cube n u v T x)
include f
lemma mod_seven:T ≡ 5 [MOD 7]:=by
 have ht:T=4*5^v:=by rw[f.ht,f.u_eq];rfl
 have hh:=(Six.reduce_power (by decide:5^6 ≡ 1 [MOD 9]) v).mul_left 4
 rw[←ht] at hh
 have hv:=(by decide:∀ j:Fin 6,4*5^j.val ≡ 8 [MOD 9]→ j.val=5)
   ⟨_,Nat.mod_lt v (by decide)⟩ (hh.symm.trans (show T ≡ 8 [MOD 9] from f.minus))
 have h:=(Six.reduce_power (by decide:5^6 ≡ 1 [MOD 7]) v).mul_left 4
 change v%6=5 at hv
 rw[←ht,hv] at h
 exact h.trans (by decide)
lemma seven_part:part 7 x ≡ 7 [MOD 16]:=by
 have h7:=f.mod_seven
 have hm:=h7.pow 3
 rw[←f.center] at hm
 have h2:=h7.pow 2
 unfold modN at h7 hm h2
 have ht:=f.eqn
 have hp:prN 7:=by decide
 have hq:7∈x.primeFactors:=
   memPF.mpr ⟨hp,by omega,f.xp.ne'⟩
 have hn:¬7∣2*n-1:=by omega
 have hu:¬7∣T+1:=by omega
 have hs:(side (2*n)).factorization 7=x.factorization 7:=by
   rw[side_eq,facMul (by have:=f.gt;omega) (by omega),
     Finsupp.add_apply,facZero hn,zero_add,f.upper,
     facMul (by omega) (mul_ne_zero (by decide) f.xp.ne'),Finsupp.add_apply,
     facZero hu,zero_add,
     facMul (by decide) f.xp.ne',Finsupp.add_apply,
     facZero (by decide:¬7∣3),zero_add]
 have he:=f.short (f.side_mem hq)
 rw[hs] at he
 rcases he with e|e <;> rw[part,e] <;> decide
lemma impossible:False:=by
 have ht:T ≡ 4 [MOD 16]:=by
   have h:=(Six.reduce_power (by decide:5^1 ≡ 1 [MOD 4]) v)
   rw[Nat.mod_one,pow_zero] at h
   rw[f.ht,f.u_eq]
   change 4*5^v ≡ 4 [MOD 16]
   unfold modN at h ⊢
   omega
 have hs:sign 16 (rest 7 x):=by
   refine sign_of_primes (by decide) (rest_pos 7 f.xp) ?_
   intro q hq
   have h:=f.split (pfMono (rest_dvd 7 x) f.xp.ne' hq)
   rcases h with h|h|rfl
   · exact .inl h
   · exact .inr h
   exact (ordND (by decide:prN 7) f.xp.ne'
     (pfDvd hq)).elim
 have ht2:=ht.pow 2
 have he:=f.eqn
 rcases hs with h|h <;> have hh:=f.seven_part.mul h <;> rw[part_rest] at hh <;>
   unfold modN at hh ht ht2 <;> omega
end Cube
lemma Frame.no_cube (f:Frame n a b J) (ha:3∣a) (hb:3∣b):False:=by
 obtain ⟨u,rfl⟩:=ha
 obtain ⟨v,rfl⟩:=hb
 obtain ⟨T,x,c⟩:=make_cube f
 exact c.impossible
end NR.Ten
namespace NR.Ten
open Prefix Six.Projection
variable {n a b J q c:ℕ}
def limit:ℕ:=2^20
def scale:ℕ:=8000
def step (q:ℕ):ℕ:=if q=127 then 7 else (q-1)/6
def projected (i j q:ℕ):Bool:=
 let x:=power q 4 20 (step q)
 let y:=power q 25 20 (step q)
 if x^3%q=1∧y^3%q=1 then decide (x^i*y^j%q=1) else true
lemma power_mod (q x d:ℕ):power q x 20 d ≡ x^d [MOD q]:=by
 rw[←ZMod.natCast_eq_natCast_iff,castPow]
 exact power_eq _ _ _ _
lemma projection (hq:1<q) (h:4^a*25^b ≡ 1 [MOD q]):
   projected (a%3) (b%3) q=true:=by
 let x:=power q 4 20 (step q)
 let y:=power q 25 20 (step q)
 change (if x^3%q=1∧y^3%q=1 then decide (x^(a%3)*y^(b%3)%q=1) else true)=true
 split
 · next ht =>
   have hx:x^3 ≡ 1 [MOD q]:=ht.1.trans (Nat.mod_eq_of_lt hq).symm
   have hy:y^3 ≡ 1 [MOD q]:=ht.2.trans (Nat.mod_eq_of_lt hq).symm
   have hi:=((Six.reduce_power hx a).mul (Six.reduce_power hy b)).symm
   have hh:=((power_mod q 4 (step q)).pow a).mul ((power_mod q 25 (step q)).pow b)
   rw[pow_right_comm 4,pow_right_comm 25,←mul_pow] at hh
   have hd:=(hi.trans hh).trans (h.pow (step q))
   rw[one_pow] at hd
   exact decide_eq_true (Eq.trans hd (Nat.mod_eq_of_lt hq))
 rfl
def prices:Finset ℕ:={1,3,7,9}
def cost (q:ℕ):=if 9∣q+1 then 9 else if 7∣q+1 then 7 else if 3∣q+1 then 3 else 1
namespace Frame
variable (f:Frame n a b J)
include f
lemma price (hq:q∈(side (2*n)).primeFactors):out (q+1)∈prices:=by
 have hd:=f.individual hq
 have hl:=(leDvd f.pos hd).trans f.nine
 have h:=f.seven
 have:=f.nine
 have hc:=out_clean (by omega:0<q+1)
 exact (by decide:∀ i j:Fin 10,7≤ i.val→ j.val∣i.val→¬ 2∣j.val→
   ¬ 5∣j.val→ j.val∈prices)
     ⟨J,by omega⟩ ⟨out (q+1),Nat.lt_succ_of_le hl⟩ h hd hc.1 hc.2
lemma cost_eq (hq:q∈(side (2*n)).primeFactors):cost q=out (q+1):=by
 have hd (c:ℕ) (h2:c.Coprime 2) (h5:c.Coprime 5):
     c∣q+1↔c∣out (q+1):=by
   refine ⟨fun h => ?_,fun h => h.trans out_dvd⟩
   have hh:=(out_form (by omega:0<q+1))
   exact ((h2.pow_right _).mul_right (h5.pow_right _)).dvd_of_dvd_mul_left
     (by rw[←hh] at h;exact h)
 have h:=f.price hq
 simp only[cost,hd 9 (by decide) (by decide),hd 7 (by decide) (by decide),
   hd 3 (by decide) (by decide)]
 simp only[prices,Finset.mem_insert,Finset.mem_singleton] at h
 rcases h with h|h|h|h <;> rw[h] <;> decide
lemma passes (hq:q∈(side (2*n)).primeFactors):projected (a%3) (b%3) q=true:=
 projection (f.factors hq).1.one_lt (f.divides.mp (pfDvd hq))
end Frame
end NR.Ten
namespace NR.Fermat
open Prefix Six.Projection
variable {n a b J q c:ℕ}
def limit:ℕ:=2^16
def scale:ℕ:=600
def step (q:ℕ):ℕ:=(q-1)/6
def projected (i j q:ℕ):Bool:=
 let x:=power q 4 20 (step q)
 let y:=power q 289 20 (step q)
 if x^3%q=1∧y^3%q=1 then decide (x^i*y^j%q=1) else true
open Ten (power_mod)
lemma projection (hq:1<q) (h:4^a*289^b ≡ 1 [MOD q]):
   projected (a%3) (b%3) q=true:=by
 let x:=power q 4 20 (step q)
 let y:=power q 289 20 (step q)
 change (if x^3%q=1∧y^3%q=1 then decide (x^(a%3)*y^(b%3)%q=1) else true)=true
 split
 · next ht =>
   have hx:x^3 ≡ 1 [MOD q]:=ht.1.trans (Nat.mod_eq_of_lt hq).symm
   have hy:y^3 ≡ 1 [MOD q]:=ht.2.trans (Nat.mod_eq_of_lt hq).symm
   have hi:=((Six.reduce_power hx a).mul (Six.reduce_power hy b)).symm
   have hh:=((power_mod q 4 (step q)).pow a).mul ((power_mod q 289 (step q)).pow b)
   rw[pow_right_comm 4,pow_right_comm 289,←mul_pow] at hh
   have hd:=(hi.trans hh).trans (h.pow (step q))
   rw[one_pow] at hd
   exact decide_eq_true (Eq.trans hd (Nat.mod_eq_of_lt hq))
 rfl
def prices:Finset ℕ:={1,3,7,9}
def cost (q:ℕ):=if 9∣q+1 then 9 else if 7∣q+1 then 7 else if 3∣q+1 then 3 else 1
namespace Frame
variable (f:Frame n 17 a b J)
include f
lemma price (hq:q∈(side (2*n)).primeFactors):out (q+1)∈prices:=by
 have hd:=f.individual hq
 have hl:=(leDvd f.pos hd).trans f.bound17
 have h:=f.six
 have:=f.bound17
 have hc:=out_clean (by omega:0<q+1)
 exact (by decide:∀ i j:Fin 10,6≤ i.val→ j.val∣i.val→¬ 2∣j.val→
   ¬ 17∣j.val→ j.val∈prices)
     ⟨J,by omega⟩ ⟨out (q+1),Nat.lt_succ_of_le hl⟩ h hd hc.1 hc.2
lemma cost_eq (hq:q∈(side (2*n)).primeFactors):cost q=out (q+1):=by
 have hd (c:ℕ) (h2:c.Coprime 2) (h17:c.Coprime 17):
     c∣q+1↔c∣out (q+1):=by
   refine ⟨fun h => ?_,fun h => h.trans out_dvd⟩
   have hh:=(out_form (by omega:0<q+1))
   exact ((h2.pow_right _).mul_right (h17.pow_right _)).dvd_of_dvd_mul_left
     (by rw[←hh] at h;exact h)
 have h:=f.price hq
 simp only[cost,hd 9 (by decide) (by decide),hd 7 (by decide) (by decide),
   hd 3 (by decide) (by decide)]
 simp only[prices,Finset.mem_insert,Finset.mem_singleton] at h
 rcases h with h|h|h|h <;> rw[h] <;> decide
lemma divides:q∣side (2*n)↔4^a*289^b ≡ 1 [MOD q]:=by
 have hh:(2*n)^2=4^a*289^b:=by
   rw[f.form,mul_pow,←pow_mul,←pow_mul,mul_comm a,mul_comm b,pow_mul,pow_mul]
   rfl
 rw[side,←modSub (by have:=f.gt;nlinarith:1≤(2*n)^2),hh]
 exact Nat.ModEq.comm
lemma residue:a%3≠0:=by
 intro h
 have hd:9∣side (2*n):=by
   rw[f.divides]
   have h4:=Six.reduce_power (by decide:4^3 ≡ 1 [MOD 9]) a
   rw[h,pow_zero] at h4
   simpa using h4.mul ((by decide:289 ≡ 1 [MOD 9]).pow b)
 have he:=(pr3.pow_dvd_iff_le_factorization (side_pos f.gt).ne' (k:=2)).mp hd
 rw[f.simple f.three] at he
 omega
lemma passes (hq:q∈(side (2*n)).primeFactors):projected (a%3) (b%3) q=true:=
 projection (f.factors hq).1.one_lt (f.divides.mp (pfDvd hq))
end Frame
end NR.Fermat
namespace NR.Fermat
open Prefix
variable {q n a b J:ℕ}
def trial:List ℕ:=
 [3,5,7,11,13,17,19,23,37,41,
  43,53,61,71,101,191]
def catalog:List ℕ:=
 [5,7,11,13,17,23,31,47,67,71,
  101,127,191,223,271,383,577,1087,1151,1223,
  1733,2311,2447,3467,3583,6143,8191,9791,16183,19583,
  20807,26111,27743,52223,55487]
def candidates (J i j:ℕ):=catalog.filter fun p =>
 decide (cost p∣J) && projected i j p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma grid_check:∀ c∈prices,∀ u:Fin 16,∀ v:Fin 4,
   let p:=2^(u.val+1)*17^v.val*c-1;
   3<p→ p+1≤limit→ p∈catalog∨∃ d∈trial,1<d∧d<p∧d∣p:=by decide +kernel
lemma Frame.listed (f:Frame n 17 a b J) (hq:q∈(side (2*n)).primeFactors)
   (h3:3<q) (hl:q+1≤limit):q∈candidates J (a%3) (b%3):=by
 obtain ⟨hp,_,ho,_⟩:=f.factors hq
 obtain ⟨i,j,he⟩:=express ho
 have h₁:=leMulR (2^(i+1)) (by positivity:0<17^j)
 have h₂:=leMulL (17^j) (by positivity:0<2^(i+1))
 have h₃:=leMulR (2^(i+1)*17^j) (out_pos (by omega:0<q+1))
 unfold limit at hl
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^17)
 have hj:=(powLt (by decide:1<17)).mp (by omega:17^j<17^4)
 have h:=grid_check _ (f.price hq) ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 rw[candidates,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,f.cost_eq hq]
 refine ⟨?_,f.individual hq,f.passes hq⟩
 rcases h h3 hl with hh|⟨d,_,hd,hle,hdiv⟩
 · exact hh
 rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h <;> omega
lemma candidates_pos (J i j:ℕ):0<(candidates J i j).prod:=by
 have h:∀ p∈catalog,0<p:=by decide +kernel
 exact List.prod_pos (fun p hp => h p (List.mem_filter.mp hp).1)
end NR.Fermat
namespace NR.Fermat
open Finset
open Prefix (side)
open Six.OddGrid (A R)
variable {s:Finset ℕ} {n a b J:ℕ}
lemma Frame.tail (f:Frame n 17 a b J) (hs:s ⊆ (side (2*n)).primeFactors)
   (hl:∀ q∈s,limit<q+1):(scale-1)*A s≤ scale*R s:=by
 let g:=fun q => out (q+1)
 have hmap:∀ q∈s,g q∈prices:=fun _ hq => f.price (hs hq)
 have ht:(∑ q∈s,(1:ℚ)/↑(q+1:ℕ))≤1/600:=by
   rw[←sum_fiberwise_of_maps_to hmap]
   apply le_trans (b:=∑ _c∈prices,(1:ℚ)/2400)
   · refine sum_le_sum fun c hc => ?_
     have hpos:0<c:=(by decide:∀ d∈prices,0<d) c hc
     have h:=Ten.scaled (by decide:3≤17) hpos 16
       (s:=(s.filter (fun q => g q=c)).image (·+1)) (by
         intro x hx
         obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
         obtain ⟨h,h'⟩:=mem_filter.mp hq
         rw[←h']
         obtain ⟨i,j,he⟩:=express (f.factors (hs h)).2.2.1
         exact ⟨⟨i,j,he.trans (by unfold g;ring)⟩,(hl q h).le⟩)
     rw[sum_image (by intro a _ b _ he;exact cancelAdd he)] at h
     norm_num at h ⊢
     linarith
   rw[sum_const,show prices.card=4 by decide]
   norm_num
 have hu:=mul_le_mul_of_nonneg_left ht (castPos (α:=ℚ) (∏ q∈s,(q+1:ℕ)))
 unfold scale A R
 apply (Nat.cast_le (α:=ℚ)).mp
 norm_num only[Nat.reduceSub,castMul,castN]
 linarith only[hu,Six.loss s]
end NR.Fermat
namespace NR.Fermat
def result (v:ℕ):Bool:=v==33 || v==4623 || v==73983
def check (J i j:ℕ):Bool:=
 ProductTree.verify scale cost result (4*J) (candidates J i j) J 68 3
def rows (J:ℕ):Prop:=∀ i j:Fin 3,i.val≠0→ check J i.val j.val=true
instance (J:ℕ):Decidable (rows J):=by unfold rows;infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma checked6:rows 6:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma checked7:rows 7:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma checked8:rows 8:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma checked9:rows 9:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma Frame.checked {n a b J:ℕ} (f:Frame n 17 a b J):
   check J (a%3) (b%3)=true:=by
 have hj:=f.six
 have ht:=f.bound17
 have h:rows J:=by
   interval_cases J
   · exact checked6
   · exact checked7
   · exact checked8
   exact checked9
 exact h ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ f.residue
end NR.Fermat
namespace NR.Fermat
open Finset Prefix Size
variable {n p a b J q:ℕ} {s t:Finset ℕ}
namespace Frame
variable (f:Frame n p a b J)
include f
lemma fourth (hu:J≤9) (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q≠1):q^2+1∣sigma (side (2*n)):=by
 let e:=(side (2*n)).factorization q
 have hp:=(f.factors hq).1
 have h4:4∣e+1:=by
   have h2:2∣e+1:=f.even hq (by omega)
   have h0:0<e:=(f.factors hq).2.2.2
   change e≠1 at he
   by_contra h
   have ho:Odd ((e+1)/2-1+1):=oddMod.mpr (by omega)
   obtain ⟨hd,_,_,hl⟩:=f.odd_length hq (by omega) ho
     (show (e+1)/2-1+1∣e+1 from ⟨2,by omega⟩)
   have:=leDvd f.pos hd
   omega
 obtain ⟨d,hd⟩:=h4
 have hd0:0<d:=by omega
 apply dvd_trans _ (f.block_dvd hq)
 change q^2+1∣block q e
 rw[OddPower.split_block hp.one_lt (by decide:0<4) hd0 hd]
 apply dvd_mul_of_dvd_left
 rw[show 4-1=2*1+1 by decide,block_odd_index]
 rw[show block (q^2) 1=q^2+1 by simp[block,sum_range_succ,add_comm]]
 exact dvd_mul_left _ _
lemma one (hb:257≤p) (hu:J≤9) (hq:q∈(side (2*n)).primeFactors)
   (hx:q∈early∨q=11):(side (2*n)).factorization q=1:=by
 by_contra he
 have h:=f.fourth hu hq he
 have hl:6≤J:=f.six
 have fail (r:ℕ) (hr:¬2∣r) (hr0:0<r) (hr1:r≤256) (hd:r∣q^2+1)
     (hf:∀ j:Fin 10,6≤j.val→¬r∣j.val):False:=by
   have hn:¬p∣r:=fun he => (by have:=leDvd hr0 he;omega)
   exact hf ⟨J,by omega⟩ hl (f.cancel hr hn (hd.trans h))
 simp only[early,mem_insert,mem_singleton] at hx
 rcases hx with (rfl|rfl|rfl)|rfl
 · exact fail 5 (by decide) (by decide) (by decide) (by decide) (by decide)
 · exact fail 5 (by decide) (by decide) (by decide) (by decide) (by decide)
 · exact fail 13 (by decide) (by decide) (by decide) (by decide) (by decide)
 exact fail 61 (by decide) (by decide) (by decide) (by decide) (by decide)
end Frame
end NR.Fermat
namespace NR
namespace Fermat.Frame
open Finset Prefix
variable {n p a b J:ℕ}
lemma impossible (f:Frame n p a b J) (hb:257≤p):False:=by
 let s:=exceptions p (side (2*n)).primeFactors
 have h11' (h11:11∈(side (2*n)).primeFactors):11∈s:=by
   apply mem_exceptions.mpr
   refine ⟨h11,?_⟩
   rintro ⟨i,j,he⟩
   by_cases hz:j=0
   · rw[hz,pow_zero,mul_one] at he
     have hl:i+1<4:=(powLt (by decide:1<2)).mp (by omega)
     have:i≤2:=by omega
     interval_cases i <;> norm_num at he
   have:=(Nat.le_self_pow hz p).trans
     (leMulL _ (by positivity:0<2^(i+1)))
   omega
 apply Gap.impossible (n:=n) (J:=J) (s:=s)
 exact ⟨f.pos,f.three,f.six,fun {_} => f.lower,f.charge (Subset.refl _),fun {_} => f.least,
   fun _ h => (mem_exceptions.mp h).1,fun {_} h => (f.factors h).2.2.1,
   fun h => (mem_exceptions.mp h).2 (first _ _ (.inr (.inl rfl))),h11',
   fun {_} => f.paid,fun hu {_} => f.one hb hu,fun {_} => f.precise hb rfl⟩
end Fermat.Frame
lemma fermat_large {n p a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*p^b) (hp:p.Prime) (hl:257≤p) (ht:∃ t:ℕ,p-1=2^t):
   ¬(2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d:=by
 change ¬(2*n^2).totient∣sigma (4*n^2-1)
 rw[totient_identity hn,sigma_identity hn]
 intro h
 obtain ⟨J,hj⟩:=has_quotient h
 exact (Fermat.Frame.mk hn ha hb he hp (by omega) ht hj).impossible hl
end NR
namespace NR.Ten
open Prefix
variable {q n a b J:ℕ}
def trial:List ℕ:=
 [3,5,7,11,13,17,19,23,29,31,
  37,41,43,47,53,59,61,67,71,73,
  79,97,103,131,149,157,191,197,199,239,
  241,269,397,421,443,599,643]
def catalog:List ℕ:=
 [11,13,17,19,23,29,31,47,59,71,
  79,89,127,139,149,179,191,199,223,239,
  349,359,383,449,479,499,599,719,1151,1249,
  1279,1399,1439,1499,1999,2239,2399,2879,2999,3499,
  3583,4799,4999,5119,6143,7499,8191,8999,11519,12799,
  13999,15359,18749,20479,23039,31249,35839,35999,49999,51199,
  56249,59999,71999,73727,79999,81919,89599,131071,139999,143999,
  179999,191999,199999,218749,223999,239999,245759,281249,294911,524287,
  599999,737279,786431,799999,917503]
def candidates (J i j:ℕ):=catalog.filter fun p =>
 decide (cost p∣J) && projected i j p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma grid_check:∀ c∈prices,∀ u:Fin 20,∀ v:Fin 9,
   let p:=2^(u.val+1)*5^v.val*c-1;
   7<p→ p+1≤limit→ p∈catalog∨∃ d∈trial,1<d∧d<p∧d∣p:=by decide +kernel
lemma Frame.listed (f:Frame n a b J) (hq:q∈(side (2*n)).primeFactors)
   (h7:7<q) (hl:q+1≤limit):q∈candidates J (a%3) (b%3):=by
 obtain ⟨hp,_,ho,_⟩:=f.factors hq
 obtain ⟨i,j,he⟩:=express ho
 have h₁:=leMulR (2^(i+1)) (by positivity:0<5^j)
 have h₂:=leMulL (5^j) (by positivity:0<2^(i+1))
 have h₃:=leMulR (2^(i+1)*5^j) (out_pos (by omega:0<q+1))
 unfold limit at hl
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^21)
 have hj:=(powLt (by decide:1<5)).mp (by omega:5^j<5^9)
 have h:=grid_check _ (f.price hq) ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 rw[candidates,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,f.cost_eq hq]
 refine ⟨?_,f.individual hq,f.passes hq⟩
 rcases h h7 hl with hh|⟨d,_,hd,hle,hdiv⟩
 · exact hh
 rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h <;> omega
lemma candidates_pos (J i j:ℕ):0<(candidates J i j).prod:=by
 have h:∀ p∈catalog,0<p:=by decide +kernel
 exact List.prod_pos (fun p hp => h p (List.mem_filter.mp hp).1)
end NR.Ten
namespace NR.Ten
open Finset
open Prefix (side)
open Six.OddGrid (A R)
variable {s:Finset ℕ} {n a b J:ℕ}
lemma Frame.tail (f:Frame n a b J) (hs:s ⊆ (side (2*n)).primeFactors)
   (hl:∀ q∈s,limit<q+1):(scale-1)*A s≤ scale*R s:=by
 let g:=fun q => out (q+1)
 have hmap:∀ q∈s,g q∈prices:=fun _ hq => f.price (hs hq)
 have ht:(∑ q∈s,(1:ℚ)/↑(q+1:ℕ))≤1/8000:=by
   rw[←sum_fiberwise_of_maps_to hmap]
   apply le_trans (b:=∑ _c∈prices,(1:ℚ)/32000)
   · refine sum_le_sum fun c hc => ?_
     have hpos:0<c:=(by decide:∀ d∈prices,0<d) c hc
     have h:=scaled (by decide:3≤5) hpos 20
       (s:=(s.filter (fun q => g q=c)).image (·+1)) (by
         intro x hx
         obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
         obtain ⟨h,h'⟩:=mem_filter.mp hq
         rw[←h']
         exact ⟨on_grid (f.factors (hs h)).2.2.1,(hl q h).le⟩)
     rw[sum_image (by intro a _ b _ he;exact cancelAdd he)] at h
     norm_num at h ⊢
     linarith
   rw[sum_const,show prices.card=4 by decide]
   norm_num
 have hu:=mul_le_mul_of_nonneg_left ht (castPos (α:=ℚ) (∏ q∈s,(q+1:ℕ)))
 unfold scale A R
 apply (Nat.cast_le (α:=ℚ)).mp
 norm_num only[Nat.reduceSub,castMul,castN]
 linarith only[hu,Six.loss s]
end NR.Ten
namespace NR.Ten
open Finset
open Prefix (side)
open Six.OddGrid (R A R_erase A_erase positive le_amount envelope mass)
variable {n a b J d q u v:ℕ} {s t:Finset ℕ} {l:List ℕ}
structure State (n J d u v:ℕ) (s t:Finset ℕ):Prop where
 sub:s ⊆ (side (2*n)).primeFactors
 sub':t ⊆ (side (2*n)).primeFactors
 large:∀ q∈t,limit<q+1
 budget:(∏ q∈s,cost q)∣d
 three:3≤v
 bases_eq:v*R s*R t=side (2*n)
 sum_eq:u*A s*A t=J*(v*R s*R t+1)
namespace State
variable (g:State n J d u v s t)
include g
lemma cap (f:Frame n a b J) (hs:∀ q∈s,q∈l) (hl:0<l.prod):
   (scale-1)*J*v*l.prod< scale*u*mass l:=by
 have ht:=f.tail g.sub' g.large
 have h₀:0< scale-1:=by decide
 have h:(scale-1)*J*v*R s< scale*u*A s:=by
   apply Nat.lt_of_mul_lt_mul_right (a:=R t)
   nlinarith only[mulL (u*A s) ht,
     congrArg ((scale-1)*·) g.sum_eq,Nat.mul_pos h₀ f.pos]
 apply Nat.lt_of_mul_lt_mul_right (a:=R s)
 nlinarith only[ltMulR h hl,mulL (scale*u) (envelope hs)]
lemma final (hj:0<J) (hv:J*v≤u):u=J*(v+1)∧v=side (2*n):=by
 have h₀:=g.three
 have hs (q) (h:q∈s):=(pfPrime (g.sub h)).pos
 have ht (q) (h:q∈t):=(pfPrime (g.sub' h)).pos
 have hu:J<u:=by nlinarith
 have hle:A s*A t≤R s*R t:=by
   by_contra! h
   nlinarith only[g.sum_eq,mulL u h,
     mulR (R s*R t) hv,hu]
 have hem:s=∅:=by
   rcases Six.Split.strict_amount s hs with h|h
   · exact h
   nlinarith only[hle,ltMulR h (positive ht),
     mulL (A s) (le_amount t)]
 rw[hem,show A ∅=1 from prod_empty,show R ∅=1 from prod_empty,one_mul,one_mul] at hle
 have hem':=(Six.Split.strict_amount t ht).resolve_right hle.not_gt
 exact ⟨by simpa[hem,hem',A,R] using g.sum_eq,by simpa[hem,hem',R] using g.bases_eq⟩
lemma take (hp:q∈s):
   cost q∣d∧State n J (d/cost q) (u*(q+1)) (v*q) (s.erase q) t:=by
 have hb:=g.budget
 rw[←mul_prod_erase s cost hp] at hb
 refine ⟨(dvd_mul_right _ _).trans hb,(erase_subset _ _).trans g.sub,g.sub',g.large,
   Nat.dvd_div_of_mul_dvd hb,
   g.three.trans (leMulR _ (pfPrime (g.sub hp)).pos),?_,?_⟩
 · rw[mul_assoc v,R_erase hp,g.bases_eq]
 rw[mul_assoc u,mul_assoc v,A_erase hp,R_erase hp,g.sum_eq]
end State
def result (v:ℕ):Bool:=v==39 || v==399
def verify (J:ℕ):List ℕ→ℕ→ℕ→ℕ→ Bool
 | l,d,u,v =>
   if J*v≤u then u != J*(v+1) || result v
   else if scale*u*mass l≤(scale-1)*J*v*l.prod then true
   else match l with
   | [] => false
   | q::ls =>
     (!(decide (cost q∣d)) ||
       verify J ls (d/cost q) (u*(q+1)) (v*q)) && verify J ls d u v
lemma sound (f:Frame n a b J) (g:State n J d u v s t)
   (hs:∀ q∈s,q∈l) (hl:0<l.prod)
   (h:verify J l d u v=true):result (side (2*n))=true:=by
 induction l generalizing s d u v with
 | nil =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final f.pos hv;simpa[e,e'] using h
   rw[if_neg (g.cap f hs hl).not_ge] at h
   contradiction
 | cons q l ih =>
   rw[verify] at h
   split at h
   · next hv => obtain ⟨e,e'⟩:=g.final f.pos hv;simpa[e,e'] using h
   rw[if_neg (g.cap f hs hl).not_ge,Bool.and_eq_true] at h
   have hp:0<l.prod:=posL (by simpa using hl:0<q*l.prod)
   by_cases hx:q∈s
   · obtain ⟨hd,g'⟩:=g.take hx
     have h₁:=h.1
     rw[decide_eq_true hd,Bool.not_true,Bool.false_or] at h₁
     exact ih g' (fun r hr => (List.mem_cons.mp (hs _ (mem_erase.mp hr).2)).resolve_left
       (mem_erase.mp hr).1) hp h₁
   exact ih g (fun r hr => (List.mem_cons.mp (hs _ hr)).resolve_left
     (by rintro rfl;exact hx hr)) hp h.2
end NR.Ten
namespace NR.Ten
def check (J i j:ℕ):Bool:=
 let e:=if i=j then 3 else 1
 let l:=candidates J i j
 let start:=fun f => verify J l J (5*block 3 e*block 7 f) (3^e*7^f)
 start 0 && (!projected i j 7 || (start 1 && start 3))
def rows (J:ℕ):Prop:=∀ i j:Fin 3,i.val≠0∨j.val≠0→ check J i.val j.val=true
instance (J:ℕ):Decidable (rows J):=by unfold rows;infer_instance
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma checked7:rows 7:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma checked8:rows 8:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma checked9:rows 9:=by decide +kernel
end NR.Ten
namespace NR
namespace Ten
open Finset
open Prefix (side side_pos exact_side)
open Six.OddGrid (A R)
variable {n a b J q:ℕ}
def remaining (n:ℕ):=((side (2*n)).primeFactors.erase 3).erase 7
namespace Frame
variable (f:Frame n a b J)
include f
lemma rem_mem (hq:q∈remaining n):
   q∈(side (2*n)).primeFactors∧7<q∧(side (2*n)).factorization q=1:=by
 obtain ⟨h7,h⟩:=mem_erase.mp hq
 obtain ⟨h3,hq⟩:=mem_erase.mp h
 obtain ⟨_,hl,ho,h5,_⟩:=f.factors hq
 have:=oddMod.mp ho
 have:=f.shape hq
 exact ⟨hq,by omega,by omega⟩
lemma seven_absent (h:7∉(side (2*n)).primeFactors):
   (side (2*n)).factorization 7=0:=
 facZero fun hd =>
   h (memPF.mpr ⟨by decide,hd,(side_pos f.gt).ne'⟩)
lemma split (w:ℕ→ℕ→ℕ) (hw:w 7 0=1):
   w 3 ((side (2*n)).factorization 3)*w 7 ((side (2*n)).factorization 7)*
     (∏ p∈remaining n,w p 1) =
   ∏ p∈(side (2*n)).primeFactors,w p ((side (2*n)).factorization p):=by
 let g:=fun p => w p ((side (2*n)).factorization p)
 have he:(∏ p∈remaining n,w p 1)=∏ p∈remaining n,g p:=
   prod_congr rfl fun p hp => by unfold g;rw[(f.rem_mem hp).2.2]
 rw[he,mul_assoc]
 apply Eq.trans _ (mul_prod_erase _ g f.three)
 apply congrArg (g 3 * ·)
 by_cases h:7∈(side (2*n)).primeFactors
 · exact mul_prod_erase _ g (mem_erase.mpr ⟨by decide,h⟩)
 have hn:7∉(side (2*n)).primeFactors.erase 3:=fun h' => h (mem_of_mem_erase h')
 rw[remaining,erase_eq_of_notMem hn,f.seven_absent h,hw,one_mul]
lemma checked:
   verify J (candidates J (a%3) (b%3)) J
     (5*block 3 ((side (2*n)).factorization 3)*block 7 ((side (2*n)).factorization 7))
     (3^((side (2*n)).factorization 3)*7^((side (2*n)).factorization 7))=true:=by
 have hr:rows J:=by
   have:=f.seven
   have:=f.nine
   rcases (show J=7∨J=8∨J=9 by omega) with rfl|rfl|rfl
   · exact checked7
   · exact checked8
   exact checked9
 have hh:a%3≠0∨b%3≠0:=by
   by_contra! h
   exact f.no_cube (Nat.dvd_iff_mod_eq_zero.mpr h.1) (Nat.dvd_iff_mod_eq_zero.mpr h.2)
 have h:=hr ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ hh
 simp only[check,Bool.and_eq_true] at h
 rw[f.thirds]
 by_cases h7:7∈(side (2*n)).primeFactors
 · have hp:=h.2
   rw[f.passes h7,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hp
   rcases f.short h7 with he|he
   · rw[he];exact hp.1
   rw[he];exact hp.2
 rw[f.seven_absent h7]
 exact h.1
lemma classify:n=10:=by
 let e:=(side (2*n)).factorization
 let s:=(remaining n).filter (fun q => q+1≤limit)
 let t:=(remaining n).filter (fun q => ¬ q+1≤limit)
 have hs:s ⊆ remaining n:=filter_subset _ _
 have ht:t ⊆ remaining n:=filter_subset _ _
 have hw:remaining n ⊆ (side (2*n)).primeFactors:=fun _ h => (f.rem_mem h).1
 have hv:R s*R t=R (remaining n):=prod_filter_mul_prod_filter_not _ _ _
 have hu:A s*A t=A (remaining n):=prod_filter_mul_prod_filter_not _ _ _
 have hb:3^e 3*7^e 7*R s*R t=side (2*n):=by
   rw[mul_assoc,hv]
   have h:=f.split (fun p k => p^k) (by decide)
   simp only[pow_one] at h
   exact h.trans (pfProd (side_pos f.gt).ne')
 have g:State n J J (5*block 3 (e 3)*block 7 (e 7)) (3^e 3*7^e 7) s t:=by
   refine ⟨hs.trans hw,ht.trans hw,fun _ h => lt_of_not_ge (mem_filter.mp h).2,?_,?_,hb,?_⟩
   · have hh:(∏ q∈s,cost q)=∏ q∈s,out (q+1):=
       prod_congr rfl fun _ hq => f.cost_eq (hw (hs hq))
     rw[hh]
     exact (prod_dvd_prod_of_subset _ _ _ (hs.trans hw)).trans f.costs
   · exact le_trans (show 3≤3^e 3 from Nat.le_self_pow
       (f.factors f.three).2.2.2.2.ne' 3) (leMulR _ (by positivity))
   rw[hb,exact_side f.gt,←f.equation,mul_assoc,hu]
   have hh:=f.split block (by decide +kernel)
   simp only[show ∀ p,block p 1=p+1 from fun p => by simp[block,sum_range_succ,add_comm]] at hh
   rw[sigma_blocks (side_pos f.gt),←hh]
   unfold A e
   ring
 have hh:=sound f g (fun _ h => f.listed (hw (hs h)) (f.rem_mem (hs h)).2.1
   (mem_filter.mp h).2) (candidates_pos _ _ _) f.checked
 simp only[result,Bool.or_eq_true,beq_iff_eq] at hh
 have he:=exact_side f.gt
 have:=f.ten
 rcases hh with h|h <;> nlinarith
end Frame
end Ten
lemma ten_classification {n a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*5^b):
   (2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d↔n=10:=by
 change (2*n^2).totient∣sigma (4*n^2-1)↔_
 rw[totient_identity hn,sigma_identity hn]
 constructor
 · intro h
   obtain ⟨J,hj⟩:=has_quotient h
   exact (Ten.Frame.mk hn ha hb he hj).classify
 rintro rfl
 rw[sigma_prime (by decide:prN (2*10-1)),show 2*10+1=3*7 by decide,
   sigma_mul (by decide),sigma_prime pr3,sigma_prime (by decide:prN 7)]
 decide +kernel
end NR
namespace NR.Six.Split
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma eight:verify 8 entries [] [] 36 5=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma nine:verify 9 entries [] [] 36 5=true:=by decide +kernel
end NR.Six.Split
namespace NR
namespace Six
open Finset Prefix OddGrid
variable {m a b J:ℕ}
lemma BothOdd.classify (f:BothOdd m a b J):m=6∨m=54∨m=384:=by
 let w:=(side m).primeFactors.erase 5
 let s:=w.filter (fun q => q+1≤Split.limit)
 let t:=w.filter (fun q => ¬q+1≤Split.limit)
 have hw:w ⊆ (side m).primeFactors:=erase_subset _ _
 have hs:s ⊆ w:=filter_subset _ _
 have hv:R s*R t=R w:=prod_filter_mul_prod_filter_not _ _ _
 have hu:A s*A t=A w:=prod_filter_mul_prod_filter_not _ _ _
 have h₅:=f.has_five
 have he:5*R s*R t=side m:=by rw[mul_assoc,hv];exact (R_erase h₅).trans f.prod
 have g:Split.State m J 36 5 s t:=by
   refine ⟨hs.trans hw,fun q hq => ⟨f.all_regular (hw (mem_filter.mp hq).1),
     lt_of_not_ge (mem_filter.mp hq).2⟩,le_rfl,he,?_⟩
   rw[he,exact_side f.gt,←f.sum,←f.amount,mul_assoc,hu]
   change 36*A w=6*A (side m).primeFactors
   rw[←A_erase h₅]
   exact (mul_assoc 6 (5+1) (A w))
 have hl (q) (hq:q∈s):q∈Split.bases Split.entries:=
   Split.complete f (hw (hs hq)) (mem_erase.mp (hs hq)).1 (mem_filter.mp hq).2
 have h:Split.verify J Split.entries [] [] 36 5=true:=by
   rcases f.range with rfl|rfl
   · exact Split.eight
   · exact Split.nine
 have hh:=Split.sound f g hl Split.positive Split.checked (by simp)
   (by simp[Split.Known]) h
 simp only[Split.result,Bool.or_eq_true,beq_iff_eq] at hh
 have he':=exact_side f.gt
 rcases hh with (h|h)|h
 · left;nlinarith
 · right;left;nlinarith
 right;right;nlinarith
lemma Center.classify (f:Center m a b J):m=6∨m=12∨m=54∨m=384:=by
 rcases parityN a with he|ho
 · exact .inr (.inl (even_two f he))
 have hb:=Nat.not_even_iff_odd.mp (no_even_three f)
 have:=BothOdd.classify ⟨f,ho,hb⟩
 tauto
end Six
lemma six_classification {n a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*3^b):
   (2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d↔n=3∨n=6∨n=27∨n=192:=by
 change (2*n^2).totient∣sigma (4*n^2-1)↔_
 rw[totient_identity hn,sigma_identity hn]
 constructor
 · intro h
   obtain ⟨J,hj⟩:=has_quotient h
   have:=(Six.make hn ha hb he hj).classify
   omega
 rintro (rfl|rfl|rfl|rfl)
 · rw[sigma_prime (by decide:prN (2*3-1)),sigma_prime (by decide:prN (2*3+1))]
   decide +kernel
 · rw[sigma_prime (by decide:prN (2*6-1)),sigma_prime (by decide:prN (2*6+1))]
   decide +kernel
 · rw[sigma_prime (by decide +kernel:prN (2*27-1)),show 2*27+1=5*11 by decide,
     sigma_mul (by decide),sigma_prime pr5,sigma_prime (by decide:prN 11)]
   decide +kernel
 rw[sigma_prime (by decide +kernel:prN (2*192-1)),show 2*192+1=5*(7*11) by decide,
   sigma_mul (by decide),sigma_mul (by decide),sigma_prime pr5,
   sigma_prime (by decide:prN 7),sigma_prime (by decide:prN 11),
   show 2*192=2^7*3 by decide,Nat.totient_mul (by decide),
   Nat.totient_prime_pow pr2 (by decide),Nat.totient_prime pr3]
 decide +kernel
end NR
namespace NR
namespace Fermat.Frame
open Finset
open Prefix (side exact_side side_pos)
open Six.OddGrid (A R A_erase R_erase)
variable {n a b J:ℕ}
lemma classify (f:Frame n 17 a b J):n=34∨n=136:=by
 let y:=side (2*n)
 let u:=y.primeFactors.erase 3
 let s:=u.filter (fun q => q+1≤limit)
 let t:=u.filter (fun q => ¬q+1≤limit)
 have hs:s ⊆ u:=filter_subset _ _
 have ht:t ⊆ u:=filter_subset _ _
 have hw:u ⊆ y.primeFactors:=erase_subset _ _
 have hv:R s*R t=R u:=prod_filter_mul_prod_filter_not _ _ _
 have hu:A s*A t=A u:=prod_filter_mul_prod_filter_not _ _ _
 have hb:3*R s*R t=y:=by
   rw[mul_assoc,hv,show 3*R u=R y.primeFactors from R_erase f.three]
   have he:(∏ q∈y.primeFactors,q^y.factorization q)=y:=
     pfProd (side_pos f.gt).ne'
   exact Eq.trans (prod_congr rfl (fun q h => by rw[f.simple h,pow_one])) he
 have ha:4*A s*A t=sigma y:=by
   rw[mul_assoc,hu,show 4*A u=A y.primeFactors from A_erase f.three,
     sigma_blocks (side_pos f.gt)]
   apply prod_congr rfl
   intro q h
   rw[f.simple h]
   simp[block,sum_range_succ,add_comm]
 have ht' (q) (h:q∈t):=(pfPrime (hw (ht h))).pos
 have hg:(A t=1∧R t=1)∨R t<A t:=by
   rcases Six.Split.strict_amount t ht' with h|h
   · simp[h,A,R]
   exact .inr h
 have g:ProductTree.State y (4*J) scale cost J 68 3 s (A t) (R t):=by
   refine ⟨hs.trans hw,Six.OddGrid.positive ht',hg,f.tail (ht.trans hw)
     (fun _ h => lt_of_not_ge (mem_filter.mp h).2),?_,le_rfl,hb,?_⟩
   · have hh:(∏ q∈s,cost q)=∏ q∈s,out (q+1):=
       prod_congr rfl fun _ hq => f.cost_eq (hw (hs hq))
     rw[hh]
     exact (prod_dvd_prod_of_subset _ _ _ (hs.trans hw)).trans f.costs
   rw[hb,show y+1=(2*n)^2 from exact_side f.gt,
     show 68*A s*A t=17*(4*A s*A t) by ring,ha]
   change 17*sigma (side (2*n))=_
   nlinarith only[f.equation]
 have h:=ProductTree.sound (result:=result) (by have:=f.pos;omega) (by decide) g
   (fun q h => f.listed (hw (hs h)) (by
     have:=(mem_erase.mp (hs h)).1
     have:=(f.factors (hw (hs h))).2.1
     omega) (mem_filter.mp h).2) (candidates_pos _ _ _) f.checked
 simp only[result,Bool.or_eq_true,beq_iff_eq,y] at h
 have he:=exact_side f.gt
 have hl:=leDvd (show 0<2*n by have:=f.gt;omega) f.pd
 rcases h with (h|h)|h
 · nlinarith
 · left;nlinarith
 right;nlinarith
end Fermat.Frame
lemma seventeen_classification {n a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*17^b):
   (2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d↔n=34∨n=136:=by
 change (2*n^2).totient∣sigma (4*n^2-1)↔_
 rw[totient_identity hn,sigma_identity hn]
 constructor
 · intro h
   obtain ⟨J,hj⟩:=has_quotient h
   exact (Fermat.Frame.mk hn ha hb he (by decide) le_rfl ⟨4,rfl⟩ hj).classify
 rintro (rfl|rfl)
 · rw[sigma_prime (by decide +kernel:prN (2*34-1)),show 2*34+1=3*23 by decide,
     sigma_mul (by decide),sigma_prime pr3,sigma_prime (by decide:prN 23)]
   decide +kernel
 rw[sigma_prime (by decide +kernel:prN (2*136-1)),show 2*136+1=3*(7*13) by decide,
   sigma_mul (by decide),sigma_mul (by decide),sigma_prime pr3,
   sigma_prime (by decide:prN 7),sigma_prime (by decide:prN 13),
   show 2*136=2^4*17 by decide,Nat.totient_mul (by decide),
   Nat.totient_prime_pow pr2 (by decide),Nat.totient_prime (by decide:prN 17)]
 decide +kernel
lemma fermat_classification {n a b p:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*p^b) (hp:p.Prime) (ho:Odd p) (ht:∃ t:ℕ,p-1=2^t):
   (2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d↔
     (p=3∧(n=3∨n=6∨n=27∨n=192))∨(p=5∧n=10)∨
       (p=17∧(n=34∨n=136)):=by
 by_cases hl:257≤p
 · rw[iff_false_intro (fermat_large hn ha hb he hp hl ht)]
   simp[show p≠3 by omega,show p≠5 by omega,show p≠17 by omega]
 obtain ⟨t,ht⟩:=ht
 have h:p=3∨p=5∨p=17:=by
   have h2:=hp.two_le
   have hh:t<8:=(powLt (by decide:1<2)).mp (by omega)
   have hh':p=2^t+1:=by omega
   rw[hh'] at hp ho ⊢
   exact (by decide +kernel:∀ i:Fin 8,prN (2^i.val+1)→ Odd (2^i.val+1)→
     2^i.val+1=3∨2^i.val+1=5∨2^i.val+1=17) ⟨t,hh⟩ hp ho
 rcases h with rfl|rfl|rfl
 · simp[six_classification hn ha hb he]
 · simp[ten_classification hn ha hb he]
 simp[seventeen_classification hn ha hb he]
lemma fermat_original {n a b p:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*p^b) (hp:p.Prime) (ho:Odd p) (ht:∃ t:ℕ,p-1=2^t)
   (h:(2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d):(2*n-1).Prime:=by
 rcases (fermat_classification hn ha hb he hp ho ht).mp h with
   ⟨_,rfl|rfl|rfl|rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide +kernel
end NR
namespace NR.Seven
open Finset Prefix Predecessors OddPower
variable {n a b J p q x y:ℕ} {s:Finset ℕ}
structure Frame (n a b J:ℕ):Prop where
 hn:1<n
 ha:0<a
 hb:0<b
 form:2*n=2^a*7^b
 quot:QuotientAt (2*n) J
def out (x:ℕ):=rest 7 (rest 2 x)
lemma out_pos (hx:0<x):0<out x:=rest_pos _ (rest_pos _ hx)
lemma out_dvd:out x∣x:=(rest_dvd 7 _).trans (rest_dvd 2 x)
lemma out_mul (x y:ℕ):out (x*y)=out x*out y:=by
 rw[out,rest_mul,rest_mul];rfl
lemma out_prod (s:Finset ℕ) (f:ℕ→ℕ):
   out (∏ q∈s,f q)=∏ q∈s,out (f q):=by
 induction s using Finset.induction_on with
 | empty => rw[prod_empty,prod_empty];decide +kernel
 | @insert a s ha ih => rw[prod_insert ha,prod_insert ha,out_mul,ih]
lemma out_mono (hd:x∣y):out x∣out y:=by
 obtain ⟨k,rfl⟩:=hd
 rw[out_mul];exact dvd_mul_right _ _
lemma out_clean (hx:0<x):¬2∣out x∧¬7∣out x:=
 ⟨fun h => ordND pr2 hx.ne' (h.trans (rest_dvd 7 _)),
   ordND (by decide:prN 7) (rest_pos 2 hx).ne'⟩
lemma express (ho:Odd q):∃ i j:ℕ,q+1=2^(i+1)*7^j*out (q+1):=by
 have hp:=pr2.factorization_pos_of_dvd (by omega:q+1≠0)
   (by have:=oddMod.mp ho;omega)
 refine ⟨(q+1).factorization 2-1,(rest 2 (q+1)).factorization 7,?_⟩
 rw[subAdd hp,mul_assoc]
 exact ((congrArg (part 2 (q+1)*·) (part_rest 7 _)).trans (part_rest 2 _)).symm
abbrev full (y q:ℕ):=block q (y.factorization q)
namespace Frame
variable (f:Frame n a b J)
include f
lemma gt:2<2*n:=by have:=f.hn;omega
lemma pos:0<J:=quotient_pos f.hn f.quot
lemma primes:(2*n).primeFactors={2,7}:=by
 rw[f.form,Nat.primeFactors_mul (by positivity) (by positivity),
   Nat.primeFactors_prime_pow f.ha.ne' pr2,
   Nat.primeFactors_prime_pow f.hb.ne' (by decide:prN 7)]
 decide
lemma three:3∈(side (2*n)).primeFactors:=by
 have hh:=Joint.contains_three f.gt
 rw[support,f.primes] at hh
 exact (mem_union.mp hh).resolve_left (by decide)
lemma not_seven (hq:q∈(side (2*n)).primeFactors):q≠7:=by
 intro h
 subst q
 exact disjoint_left.mp (coprime (by have:=f.gt;omega:0<2*n)).disjoint_primeFactors
   (by rw[f.primes];decide) hq
lemma equation:14*sigma (side (2*n))=3*J*(2*n)^2:=by
 have he:=Joint.combine f.hn f.quot
 change 2*radical (2*n)*sigma (side (2*n))=J*predecessors (2*n)*(2*n)^2 at he
 rw[radical,predecessors,f.primes,prod_pair (by decide),prod_pair (by decide)] at he
 norm_num at he
 nlinarith only[he]
lemma cancel (h2:¬2∣x) (h7:¬7∣x) (hd:x∣sigma (side (2*n))):x∣3*J:=by
 have hm:x.Coprime (2*n):=by
   rw[f.form]
   exact ((pr2.coprime_iff_not_dvd.mpr h2).symm.pow_right a).mul_right
     (((by decide:prN 7).coprime_iff_not_dvd.mpr h7).symm.pow_right b)
 apply (hm.pow_right 2).dvd_of_dvd_mul_right
 rw[←f.equation]
 exact dvd_mul_of_dvd_right hd _
lemma factors (hq:q∈(side (2*n)).primeFactors):
   q.Prime∧3≤q∧Odd q∧0<(side (2*n)).factorization q:=by
 have hp:=pfPrime hq
 obtain ⟨h3,ho⟩:=factor_three (Joint.side_odd (by have:=f.hn;omega)) hq
 exact ⟨hp,h3,ho,hp.factorization_pos_of_dvd (side_pos f.gt).ne' (pfDvd hq)⟩
lemma block_dvd (hq:q∈(side (2*n)).primeFactors):
   full (side (2*n)) q∣sigma (side (2*n)):=by
 rw[sigma_blocks (side_pos f.gt)]
 exact dvd_prod_of_mem _ hq
lemma all:out (sigma (side (2*n)))∣3*J:=by
 obtain ⟨h2,h7⟩:=out_clean (sigma_pos (side_pos f.gt))
 exact f.cancel h2 h7 out_dvd
lemma costs (hs:s ⊆ (side (2*n)).primeFactors):
   (∏ q∈s,out (full (side (2*n)) q))∣3*J:=by
 have h:=f.all
 rw[sigma_blocks (side_pos f.gt),out_prod] at h
 exact (prod_dvd_prod_of_subset _ _ _ hs).trans h
lemma individual (hq:q∈(side (2*n)).primeFactors):
   out (full (side (2*n)) q)∣3*J:=(out_mono (f.block_dvd hq)).trans f.all
lemma seven:7≤J:=by
 have h:=mulL 14
   (Ten.sigma_ratio (pfDvd f.three) (side_pos f.gt))
 rw[sigma_prime pr3,←mul_assoc 14 3,mul_comm 14 3,mul_assoc,f.equation] at h
 have ht:7∣2*n:=pfDvd (by rw[f.primes];decide)
 have hl:=powL (leDvd (by have:=f.gt;omega:0<2*n) ht) 2
 unfold side at h
 by_contra! hh
 have:=mulR ((2*n)^2) (by omega:3*J≤18)
 omega
end Frame
end NR.Seven
namespace NR.Seven
open Finset Prefix OddPower
variable {n a b J q x y c i j:ℕ} {s:Finset ℕ}
def cubic (c q:ℕ):=∃ i:ℕ,q^2+q+1=c*7^i
lemma cubic_min (hc:c=1∨c=3) (h3:3≤q) (ho:Odd q) (h:cubic c q):
   2^24<q:=by
 obtain ⟨i,hi⟩:=h
 have hsq:(c*7^i).sqrt=q:=by
   rw[←hi]
   apply le_antisymm
   · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith))
   exact Nat.le_sqrt'.mpr (by omega)
 by_contra! he
 have h1:=powL he 2
 have hu:7^i<7^18:=by
   have:=leMulL (7^i) (by omega:0<c)
   omega
 have hb:=(powLt (by decide:1<7)).mp hu
 have hcheck:∀ c∈({1,3}:Finset ℕ),∀ i:Fin 18,
     let x:=c*7^i.val
     let r:=x.sqrt
     3≤r→ r%2=1→ r^2+r+1≠x:=by decide +kernel
 have hh:=hcheck c (by simpa using hc) ⟨i,hb⟩
 dsimp only at hh
 rw[hsq] at hh
 exact hh h3 (oddMod.mp ho) hi
lemma cubic_space (hx:cubic c x) (hy:cubic c y) (h:x<y):2*x≤y:=by
 obtain ⟨i,hi⟩:=hx
 obtain ⟨j,hj⟩:=hy
 have hl:i<j:=(powLt (by decide:1<7)).mp
   (lt_of_mul_lt_mul_left' (show c*7^i<c*7^j by rw[←hi,←hj];nlinarith))
 have hh:=mulL c (powR (by decide:0<7) hl)
 rw[pow_succ,←mul_assoc,←hi,←hj] at hh
 by_contra! hh'
 nlinarith only[hh,powL hh'.le 2,hh',nonnegN x]
lemma cubic_sum {L:ℕ} (hL:0<L) (hs:∀ q∈s,L≤q∧cubic c q):
   (L:ℚ)*(∑ q∈s,(1:ℚ)/q)≤2:=by
 induction s using Finset.strongInductionOn generalizing L with
 | _ s ih =>
   rcases s.eq_empty_or_nonempty with h|h
   · simp[h]
   let x:=s.min' h
   have hx:x∈s:=min'_mem _ _
   have hp:=hL.trans_le (hs x hx).1
   have hr:=ih _ (erase_ssubset hx) (by positivity:0<2*x) (by
     intro y hy
     obtain ⟨hne,hy⟩:=mem_erase.mp hy
     have hy':=hs _ hy
     exact ⟨cubic_space (hs x hx).2 hy'.2 (lt_of_le_of_ne (min'_le _ _ hy) hne.symm),hy'.2⟩)
   have hi:(x:ℚ)*(1/(x:ℚ))=1:=by field_simp
   have hn:0≤∑ q∈s,(1:ℚ)/q:=sum_nonneg fun _ _ => by positivity
   refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (hs x hx).1) hn) ?_
   rw[←add_sum_erase _ _ hx,mul_add,hi]
   push_cast at hr
   linarith
lemma quadratic (q:ℕ):block q 2=q^2+q+1:=by
 simp[block,sum_range_succ]
 ring
lemma odd_form {x:ℕ} (ho:Odd x):∃ i:ℕ,x=out x*7^i:=by
 have h:rest 2 x=x:=Tower.Orbit.oddPart_eq ho
 rw[out,h]
 exact ⟨x.factorization 7,by rw[mul_comm];exact (part_rest 7 _).symm⟩
lemma regular_or_cubic {e:ℕ} (h3:3≤q)
   (ho:Odd q) (he:0<e) (h:out (block q e)=1):
   Fermat.regular 7 q∨cubic 1 q:=by
 rcases parityN (e+1) with h1|h1
 · left
   have hd:q+1∣block q e:=by
     rw[←Cyclotomic.value_two]
     exact Cyclotomic.value_dvd _ (by decide) (even_iff_two_dvd.mp h1)
   have hl:=out_mono hd
   rw[h] at hl
   obtain ⟨i,j,hh⟩:=express ho
   rw[Nat.eq_one_of_dvd_one hl,mul_one] at hh
   exact ⟨i,j,hh⟩
 right
 have hb:Odd (block q e):=oddMod.mpr (by
   have:=oddMod.mp h1
   have hm:=block_at_one (show q ≡ 1 [MOD 2] from oddMod.mp ho) e
   exact (show block q e%2=(e+1)%2 from hm).trans this)
 have hrest:rest 7 (block q e)=1:=by
   rw[out,show rest 2 (block q e)=block q e from Tower.Orbit.oddPart_eq hb] at h
   exact h
 obtain ⟨hl,hg,hd⟩:=prime_length (by decide:prN 7) (by decide) h3 ho he hrest
 have he2:e=2:=by
   have:=leDvd (by decide:0<7-1) hd
   have he':e≤5:=by omega
   have hh:=oddMod.mp h1
   have hf:e≠4:=by intro h4;subst e;exact (by decide:¬(4+1)∣7-1) hd
   omega
 subst e
 obtain ⟨i,hi⟩:=odd_form hb
 rw[h,quadratic] at hi
 exact ⟨i,hi⟩
end NR.Seven
namespace NR.Seven
open Finset Prefix Size Fermat
open Ten (scaled)
variable {q:ℕ} {s t:Finset ℕ}
def headPrimes:Finset ℕ:={3,13,31,97,127,223,1567,3583}
set_option maxRecDepth 8192 in
lemma small_mem (hp:q.Prime) (h3:3≤q) (h7:q≠7) (hg:regular 7 q) (hl:q+1≤2^12):
   q∈headPrimes:=by
 obtain ⟨i,j,he⟩:=hg
 have h₁:=leMulR (2^(i+1)) (by positivity:0<7^j)
 have h₂:=leMulL (7^j) (by positivity:0<2^(i+1))
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^13)
 have hj:=(powLt (by decide:1<7)).mp (by omega:7^j<7^5)
 have check:∀ u:Fin 12,∀ v:Fin 5,let p:=2^(u.val+1)*7^v.val-1;
     3≤p→ p≠7→ p+1≤2^12→ p∈headPrimes∨¬ p.Prime:=by decide +kernel
 have h:=check ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 exact (h h3 h7 hl).resolve_right (not_not.mpr hp)
lemma reciprocal (hs:∀ q∈s,regular 7 q∧2^12<q+1):
   (∑ q∈s,(q:ℝ)⁻¹)≤1/100:=by
 have hh:=scaled (by decide:3≤7) (by decide:0<1) 12 (s:=s.image (·+1)) (by
   intro x hx
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
   obtain ⟨⟨i,j,h⟩,hl⟩:=hs q hq
   exact ⟨⟨i,j,by rw[one_mul];exact h⟩,hl.le⟩)
 rw[sum_image (by intro x _ y _ h;exact cancelAdd h)] at hh
 have hl:(∑ q∈s,(1:ℚ)/q)≤1/100:=by
   apply le_trans (b:=2*∑ q∈s,(1:ℚ)/↑(q+1:ℕ))
   · rw[mul_sum]
     apply sum_le_sum
     intro q hq
     have h:(1:ℚ)≤q:=by exact_mod_cast (by have:=(hs q hq).2;omega:1≤q)
     push_cast
     rw[←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
     linarith
   norm_num only[castN] at hh
   linarith
 simp only[one_div] at hl ⊢
 have hh':=(Rat.cast_le (K:=ℝ)).mpr hl
 push_cast at hh'
 exact hh'
lemma regular_ratio (hs:∀ q∈s,q.Prime∧3≤q∧q≠7∧regular 7 q):
   ratio s≤7/4:=by
 let u:=s.filter (fun q => q+1≤2^12)
 let v:=s.filter (fun q => ¬q+1≤2^12)
 have hu:ratio u≤173/100:=by
   apply le_trans (Lengths.ratio_mono (show u ⊆ headPrimes by
     intro q hq
     obtain ⟨h,h'⟩:=mem_filter.mp hq
     exact small_mem (hs _ h).1 (hs _ h).2.1 (hs _ h).2.2.1 (hs _ h).2.2.2 h') (by decide))
   norm_num[ratio,headPrimes,Finset.prod_insert]
 have hv (q) (hq:q∈v):=(hs _ (mem_filter.mp hq).1).1.one_lt
 have hl:=reciprocal (s:=v) (by
   intro q hq
   obtain ⟨h,h'⟩:=mem_filter.mp hq
   exact ⟨(hs _ h).2.2.2,lt_of_not_ge h'⟩)
 have he:ratio s=ratio u*ratio v:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[he]
 have hh:=ratio_pos hv
 linarith only[mul_le_mul_of_nonneg_right hu hh.le,Size.loss hv,
   mul_le_mul_of_nonneg_left hl hh.le]
lemma cubic_ratio (hs:∀ q∈s,3≤q∧Odd q∧cubic 1 q):
   ratio s≤1001/1000:=by
 have hu:=cubic_sum (L:=2^24) (c:=1) (by decide) (s:=s)
   (fun _ h => ⟨(cubic_min (.inl rfl) (hs _ h).1 (hs _ h).2.1 (hs _ h).2.2).le,(hs _ h).2.2⟩)
 have hu':=(Rat.cast_le (K:=ℝ)).mpr hu
 push_cast at hu'
 simp only[one_div] at hu'
 have hq (q) (h:q∈s):1<q:=by have:=(hs _ h).1;omega
 nlinarith only[loss hq,mul_le_mul_of_nonneg_left hu' (ratio_pos hq).le]
lemma cheap_ratio (hs:∀ q∈s,q.Prime∧3≤q∧q≠7∧Odd q∧
   (regular 7 q∨cubic 1 q)):ratio s≤99/56:=by
 classical
 let u:=s.filter (regular 7)
 let v:=s.filter fun q => ¬regular 7 q
 have hu:ratio u≤7/4:=regular_ratio fun _ h => by
   obtain ⟨h,hg⟩:=mem_filter.mp h
   exact ⟨(hs _ h).1,(hs _ h).2.1,(hs _ h).2.2.1,hg⟩
 have hv:ratio v≤1001/1000:=cubic_ratio fun _ h => by
   obtain ⟨h,hg⟩:=mem_filter.mp h
   exact ⟨(hs _ h).2.1,(hs _ h).2.2.2.1,(hs _ h).2.2.2.2.resolve_left hg⟩
 have he:ratio s=ratio u*ratio v:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[he]
 exact (mul_le_mul hu hv (ratio_pos fun _ h => (hs _ (mem_filter.mp h).1).1.one_lt).le
   (by norm_num)).trans (by norm_num)
end NR.Seven
namespace NR.Seven
open Finset Prefix Size
open Fermat (regular ratio_max)
variable {n a b J q k:ℕ} {s:Finset ℕ}
def cheap (q:ℕ):=regular 7 q∨cubic 1 q
lemma many (hk:4≤k):(3:ℝ)*(33/4)*(5/4)^k≤3^k:=by
 induction k,hk using Nat.le_induction with
 | base => norm_num
 | succ k hk ih =>
   rw[pow_succ,pow_succ (3:ℝ)]
   linarith only[ih,show (0:ℝ)≤(5/4)^k by positivity]
lemma three_ratio (hs:∀ q∈s,q.Prime∧Odd q∧5≤q∧q≠7) (hk:s.card≤3):
   ratio s≤5/4*(11/10)^2:=by
 have h11 (q) (h:q∈s) (h5:q≠5):11≤q:=by
   obtain ⟨hp,ho,hl,h7⟩:=hs _ h
   have h9:q≠9:=by rintro rfl;exact (by decide:¬prN 9) hp
   have:=oddMod.mp ho
   omega
 have hl:(1:ℝ)≤(11:ℕ)/((11:ℕ)-1:ℝ):=by norm_num
 by_cases h5:5∈s
 · have h:=ratio_max (s:=s.erase 5) (by decide:1<11)
     (fun _ h => h11 _ (mem_erase.mp h).2 (mem_erase.mp h).1)
   have ht:=h.trans (pow_le_pow_right₀ hl (show (s.erase 5).card≤2 by
     rw[card_erase_of_mem h5];omega))
   have he:ratio s=((5:ℕ):ℝ)/(5-1)*ratio (s.erase 5):=
     (mul_prod_erase _ (fun p:ℕ => (p:ℝ)/(p-1)) h5).symm
   rw[he]
   norm_num at ht ⊢
   linarith
 have h:=ratio_max (s:=s) (by decide:1<11) fun _ h => h11 _ h (by rintro rfl;contradiction)
 exact (h.trans (pow_le_pow_right₀ hl hk)).trans (by norm_num)
namespace Frame
variable (f:Frame n a b J)
include f
lemma lower_cost (hs:s ⊆ (side (2*n)).primeFactors) (hn:∀ q∈s,¬cheap q):
   3^s.card≤3*J:=by
 apply le_trans _ (leDvd (mul_pos (by decide) f.pos) (f.costs hs))
 rw[←prod_const]
 apply prod_le_prod'
 intro q h
 obtain ⟨hp,h3,ho,he⟩:=f.factors (hs h)
 have hx:out (full (side (2*n)) q)≠1:=fun hx =>
   hn q h (regular_or_cubic h3 ho he hx)
 have:=(out_clean (block_pos q ((side (2*n)).factorization q))).1
 unfold full at *
 omega
lemma twelve:J≤12:=by
 classical
 let y:=side (2*n)
 let u:=y.primeFactors.filter cheap
 let s:=y.primeFactors.filter fun q => ¬cheap q
 have hs:s ⊆ y.primeFactors:=filter_subset _ _
 have hu:ratio u≤99/56:=by
   apply cheap_ratio
   intro q h
   obtain ⟨h,he⟩:=mem_filter.mp h
   obtain ⟨hp,h3,ho,_⟩:=f.factors h
   exact ⟨hp,h3,f.not_seven h,ho,he⟩
 have hf (q) (h:q∈s):q.Prime∧Odd q∧5≤q∧q≠7:=by
   obtain ⟨hp,h3,ho,_⟩:=f.factors (hs h)
   have hn:q≠3:=by
     rintro rfl
     exact (mem_filter.mp h).2 (.inl ⟨1,0,rfl⟩)
   have:=oddMod.mp ho
   exact ⟨hp,ho,by omega,f.not_seven (hs h)⟩
 have hh:=ratio_bound f.hn f.quot
 have hr:ratio (2*n).primeFactors=7/3:=by rw[f.primes];norm_num[ratio]
 have he:ratio y.primeFactors=ratio u*ratio s:=(prod_filter_mul_prod_filter_not _ _ _).symm
 rw[support,ratio_union (coprime (by have:=f.gt;omega:0<2*n)).disjoint_primeFactors,
   hr,he] at hh
 have hp:0<ratio s:=ratio_pos fun _ h => (hf _ h).1.one_lt
 have hj:(J:ℝ)<33/4*ratio s:=by linarith only[hh,mul_le_mul_of_nonneg_right hu hp.le]
 have hk:s.card≤3:=by
   by_contra! hl
   have h:=ratio_max (s:=s) (by decide:1<5) (fun _ h => (hf _ h).2.2.1)
   norm_num at h
   have hv:(3:ℝ)^s.card≤3*J:=by exact_mod_cast f.lower_cost hs fun _ h => (mem_filter.mp h).2
   linarith only[hv,many hl,h,hj]
 exact Nat.le_of_lt_succ (by exact_mod_cast
   (show (J:ℝ)<13 by linarith only[hj,three_ratio hf hk]))
end Frame
end NR.Seven
namespace NR.Seven
open Finset Prefix Predecessors OddPower
variable {q n a b J:ℕ}
private theorem no_nine (q:ℕ):¬ 9∣q^2+q+1:=by
 have h:∀ i:Fin 9,(i.val^2+i.val+1)%9≠0:=by decide
 have hm:=h ⟨q%9,Nat.mod_lt q (by decide)⟩
 dsimp at hm
 simpa only[Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using hm
private theorem no_seven (q:ℕ):¬7∣q^2+1:=by
 have h:∀ i:Fin 7,(i.val^2+1)%7≠0:=by decide
 have hm:=h ⟨q%7,Nat.mod_lt q (by decide)⟩
 dsimp at hm
 simpa only[Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using hm
namespace Frame
variable (f:Frame n a b J)
include f
lemma no_five (hq:q∈(side (2*n)).primeFactors)
   (hd:5∣(side (2*n)).factorization q+1):False:=by
 obtain ⟨hp,h3,ho,_⟩:=f.factors hq
 have h:block q 4∣sigma (side (2*n)):=Lengths.subblock f.hn hq (by decide:prN 5) hd
 have h2:¬2∣block q 4:=fun h2 => (by decide:¬(2=4+1∨4+1∣2-1))
   (prime_length_divisor hp.one_lt (by decide) pr2 h2)
 have h7:¬7∣block q 4:=fun h7 => (by decide:¬(7=4+1∨4+1∣7-1))
   (prime_length_divisor hp.one_lt (by decide) (by decide) h7)
 have hl:=leDvd (mul_pos (by decide) f.pos) (f.cancel h2 h7 h)
 have hu:=powL h3 4
 have:=f.twelve
 simp[block,sum_range_succ] at hl
 omega
lemma four (hq:q∈(side (2*n)).primeFactors)
   (hd:(side (2*n)).factorization q=3):q=3∧J=10:=by
 obtain ⟨hp,h3,ho,_⟩:=f.factors hq
 have h:q^2+1∣sigma (side (2*n)):=by
   have hh:=f.block_dvd hq
   rw[full,hd] at hh
   rw[show q^2+1=block (q^2) (2-1) by simp[block,sum_range_succ,add_comm]]
   exact (Lengths.lift_block hp.one_lt (by decide) pr2 (by decide:2*2∣3+1)).trans hh
 have he:q^2%8=1:=odd_square_mod_eight ho
 have h2:¬2∣(q^2+1)/2:=by omega
 have h7:¬7∣(q^2+1)/2:=fun hh =>
   no_seven q (hh.trans (Nat.div_dvd_of_dvd (by omega)))
 have hl:=f.cancel h2 h7 ((Nat.div_dvd_of_dvd (by omega)).trans h)
 have hh:=leDvd (mul_pos (by decide) f.pos) hl
 have:=f.seven
 have:=f.twelve
 have hu:q≤8:=by nlinarith[show q^2≤72 by omega]
 have:=f.not_seven hq
 have:=oddMod.mp ho
 rcases show q=3∨q=5 by omega with rfl|rfl <;> norm_num at hl <;> omega
lemma three_length (hq:q∈(side (2*n)).primeFactors)
   (hd:3∣(side (2*n)).factorization q+1):cubic 1 q∨cubic 3 q:=by
 obtain ⟨hp,h3,ho,_⟩:=f.factors hq
 have hh:block q 2∣sigma (side (2*n)):=Lengths.subblock f.hn hq pr3 hd
 let c:=out (block q 2)
 have hc:c∣3*J:=(out_mono hh).trans f.all
 have hl:=leDvd (mul_pos (by decide) f.pos) hc
 obtain ⟨h2,h7⟩:=out_clean (block_pos q 2)
 have h5:¬5∣c:=fun h => (by decide:¬(5=2+1∨2+1∣5-1))
   (prime_length_divisor hp.one_lt pr3 (by decide) (h.trans out_dvd))
 have h11:¬11∣c:=fun h => (by decide:¬(11=2+1∨2+1∣11-1))
   (prime_length_divisor hp.one_lt pr3 (by decide) (h.trans out_dvd))
 have h9:¬9∣c:=by
   intro h
   apply no_nine q
   rw[←quadratic]
   exact h.trans out_dvd
 have check:∀ j:Fin 13,7≤j.val→∀ i:Fin 37,i.val∣3*j.val→
     ¬2∣i.val→¬7∣i.val→¬5∣i.val→¬9∣i.val→¬11∣i.val→
     i.val=1∨i.val=3:=by decide +kernel
 have:=f.twelve
 have he:c=1∨c=3:=check ⟨J,by omega⟩ f.seven ⟨c,by change c≤3*J at hl;omega⟩
   hc h2 h7 h5 h9 h11
 have hb:Odd (block q 2):=by
   rw[quadratic]
   exact (Odd.add_odd (show Odd (q^2) from ho.pow) ho).add_odd odd_one
 obtain ⟨i,hi⟩:=odd_form hb
 change block q 2=c*7^i at hi
 rw[quadratic] at hi
 rcases he with he|he
 · exact .inl ⟨i,by rw[hi,he]⟩
 exact .inr ⟨i,by rw[hi,he]⟩
lemma length (hq:q∈(side (2*n)).primeFactors):
   (side (2*n)).factorization q=1∨
   ((side (2*n)).factorization q=3∧q=3∧J=10)∨cubic 1 q∨cubic 3 q:=by
 obtain ⟨hp,h3,ho,he⟩:=f.factors hq
 by_cases h:(side (2*n)).factorization q=1
 · exact .inl h
 right
 obtain ⟨p,hr,hd,hm,hl⟩:=Cyclotomic.length_prime h3 ho
   (show 2<(side (2*n)).factorization q+1 by omega)
 have hb:p≤12:=by
   have hs:Smooth 7 (2*n):=by simp[Smooth,f.primes]
   rcases bounded_supply f.hn f.quot hs hr (hd.trans (f.block_dvd hq)) with hx|hx
   · omega
   exact (leDvd f.pos hx).trans f.twelve
 have check:∀ p d:Fin 13,p.val.Prime→2<d.val→ d.val∣p.val-1→
     d.val=4∨3∣d.val∨5∣d.val:=by decide +kernel
 rcases check ⟨p,by omega⟩ ⟨(side (2*n)).factorization q+1,by omega⟩ hr (by dsimp;omega) hm with
   h4|h3|h5
 · have h4':(side (2*n)).factorization q=3:=by dsimp at h4;omega
   exact .inl ⟨h4',f.four hq h4'⟩
 · exact .inr (f.three_length hq h3)
 exact (f.no_five hq h5).elim
lemma short (hq:q∈(side (2*n)).primeFactors) (hl:q≤2^24):
   (side (2*n)).factorization q=1∨((side (2*n)).factorization q=3∧q=3∧J=10):=by
 obtain ⟨_,h3,ho,_⟩:=f.factors hq
 rcases f.length hq with h|h|h|h
 · exact .inl h
 · exact .inr h
 · exact (hl.not_gt (cubic_min (.inl rfl) h3 ho h)).elim
 exact (hl.not_gt (cubic_min (.inr rfl) h3 ho h)).elim
end Frame
end NR.Seven
namespace NR.Seven
open Prefix Six.Projection
variable {n a b J q c:ℕ}
def limit:ℕ:=2^24
def scale:ℕ:=24000
def step (q:ℕ):ℕ:=(q-1)/6
def projected (i j q:ℕ):Bool:=
 let x:=power q 4 20 (step q)
 let y:=power q 49 20 (step q)
 if x^3%q=1∧y^3%q=1 then decide (x^i*y^j%q=1) else true
open Ten (power_mod)
lemma projection (hq:1<q) (h:4^a*49^b ≡ 1 [MOD q]):
   projected (a%3) (b%3) q=true:=by
 let x:=power q 4 20 (step q)
 let y:=power q 49 20 (step q)
 change (if x^3%q=1∧y^3%q=1 then decide (x^(a%3)*y^(b%3)%q=1) else true)=true
 split
 · next ht =>
   have hx:x^3 ≡ 1 [MOD q]:=ht.1.trans (Nat.mod_eq_of_lt hq).symm
   have hy:y^3 ≡ 1 [MOD q]:=ht.2.trans (Nat.mod_eq_of_lt hq).symm
   have hi:=((Six.reduce_power hx a).mul (Six.reduce_power hy b)).symm
   have hh:=((power_mod q 4 (step q)).pow a).mul ((power_mod q 49 (step q)).pow b)
   rw[pow_right_comm 4,pow_right_comm 49,←mul_pow] at hh
   have hd:=(hi.trans hh).trans (h.pow (step q))
   rw[one_pow] at hd
   exact decide_eq_true (Eq.trans hd (Nat.mod_eq_of_lt hq))
 rfl
def prices:Finset ℕ:={1,3,5,9,11,15,27,33}
def cost (q:ℕ):=
 if 33∣q+1 then 33 else if 27∣q+1 then 27 else if 15∣q+1 then 15 else
 if 11∣q+1 then 11 else if 9∣q+1 then 9 else if 5∣q+1 then 5 else
 if 3∣q+1 then 3 else 1
namespace Frame
variable (f:Frame n a b J)
include f
lemma price (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q=1):
   out (q+1)∈prices∧out (q+1)∣3*J:=by
 have hd:=f.individual hq
 rw[full,he,show block q 1=q+1 by simp[block,Finset.sum_range_succ,add_comm]] at hd
 have hl:=leDvd (mul_pos (by decide) f.pos) hd
 have:=f.twelve
 obtain ⟨h2,h7⟩:=out_clean (by omega:0<q+1)
 refine ⟨?_,hd⟩
 exact (by decide +kernel:∀ i:Fin 13,∀ j:Fin 37,7≤ i.val→
     j.val∣3*i.val→¬2∣j.val→¬7∣j.val→ j.val∈prices)
   ⟨J,by omega⟩ ⟨out (q+1),by omega⟩ f.seven hd h2 h7
lemma cost_eq (hq:q∈(side (2*n)).primeFactors)
   (he:(side (2*n)).factorization q=1):cost q=out (q+1):=by
 have hd (c:ℕ) (h2:c.Coprime 2) (h7:c.Coprime 7):
     c∣q+1↔c∣out (q+1):=by
   refine ⟨fun h => ?_,fun h => h.trans out_dvd⟩
   obtain ⟨i,j,hh⟩:=express (f.factors hq).2.2.1
   rw[hh] at h
   exact ((h2.pow_right _).mul_right (h7.pow_right _)).dvd_of_dvd_mul_left h
 have h:=(f.price hq he).1
 simp only[cost,hd 33 (by decide) (by decide),hd 27 (by decide) (by decide),
   hd 15 (by decide) (by decide),hd 11 (by decide) (by decide),hd 9 (by decide) (by decide),
   hd 5 (by decide) (by decide),hd 3 (by decide) (by decide)]
 simp only[prices,Finset.mem_insert,Finset.mem_singleton] at h
 rcases h with h|h|h|h|h|h|h|h <;> rw[h] <;> decide
lemma ordinary (hq:q∈(side (2*n)).primeFactors) (h3:q≠3) (hl:q+1≤limit):
   (side (2*n)).factorization q=1:=
 (f.short hq (by unfold limit at hl;omega)).resolve_right fun h => h3 h.2.1
lemma divides:q∣side (2*n)↔4^a*49^b ≡ 1 [MOD q]:=by
 have hh:(2*n)^2=4^a*49^b:=by
   rw[f.form,mul_pow,←pow_mul,←pow_mul,mul_comm a,mul_comm b,pow_mul,pow_mul]
   rfl
 rw[side,←modSub (by have:=f.gt;nlinarith:1≤(2*n)^2),hh]
 exact Nat.ModEq.comm
lemma residue (he:(side (2*n)).factorization 3=1):(a%3+b%3)%3≠0:=by
 intro h
 have hd:9∣side (2*n):=by
   rw[f.divides]
   have h4:=Six.reduce_power (by decide:4^3 ≡ 1 [MOD 9]) (a+b)
   have hr:(a+b)%3=0:=by rw[Nat.add_mod];exact h
   rw[hr,pow_zero,pow_add] at h4
   exact ((Nat.ModEq.refl (4^a)).mul ((by decide:49 ≡ 4 [MOD 9]).pow b)).trans h4
 have hh:=(pr3.pow_dvd_iff_le_factorization (side_pos f.gt).ne' (k:=2)).mp hd
 omega
lemma passes (hq:q∈(side (2*n)).primeFactors):projected (a%3) (b%3) q=true:=
 projection (f.factors hq).1.one_lt (f.divides.mp (pfDvd hq))
end Frame
end NR.Seven
namespace NR.Seven
open Prefix
variable {q n a b J:ℕ}
def trial:List ℕ:=
 [3,5,7,11,13,17,19,23,29,31,
  37,41,43,47,53,59,61,67,71,73,
  79,83,89,97,101,103,107,109,127,137,
  139,167,173,191,193,197,223,227,229,233,
  239,241,263,281,283,307,311,317,349,359,
  367,379,401,421,463,487,503,593,601,613,
  659,709,719,743,751,821,907,911,941,947,
  967,1021,1109,1511,2521,2687,3373]
def catalog:List ℕ:=
 [5,11,13,17,19,23,29,31,41,43,
  47,53,59,71,79,83,97,107,127,131,
  139,167,191,223,239,251,263,293,307,383,
  419,431,461,479,503,587,839,863,881,1151,
  1231,1279,1511,1567,1847,2111,2239,2351,2687,2939,
  3023,3359,3527,3583,3919,4703,4801,5119,5879,6047,
  6143,6173,6271,6719,6911,8191,8231,8447,8623,10289,
  12347,14783,15091,15359,15679,16127,18521,19207,20479,21503,
  22637,25087,26879,27647,29567,33613,33791,35839,48383,49391,
  53759,73727,76831,81919,94079,129023,131071,131711,137983,169343,
  172031,172871,188159,197567,201683,245759,263423,294911,338687,387071,
  401407,413951,442367,460991,504209,524287,602111,605051,739507,752639,
  768319,774143,786431,790271,827903,917503,1008419,1032191,1210103,1229311,
  1261567,1267727,1310719,1317119,1344559,1505279,1605631,1613471,1655807,1690303,
  1843967,1966079,2074463,2218523,2958031,3612671,3764767,4128767,4148927,4941257,
  5505023,6588343,6623231,7058939,7375871,10141823,11832127,13246463,14117879,14680063,
  14751743,14823773,16470859]
def candidates (J i j:ℕ):=catalog.filter fun p =>
 decide (cost p∣3*J) && projected i j p
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
lemma grid_check:∀ c∈prices,∀ u:Fin 24,∀ v:Fin 9,
   let p:=2^(u.val+1)*7^v.val*c-1;
   3<p→ p≠7→ p+1≤limit→ p∈catalog∨∃ d∈trial,1<d∧d<p∧d∣p:=by decide +kernel
lemma Frame.listed (f:Frame n a b J) (hq:q∈(side (2*n)).primeFactors)
   (h3:3<q) (hl:q+1≤limit):q∈candidates J (a%3) (b%3):=by
 obtain ⟨hp,_,ho,_⟩:=f.factors hq
 obtain ⟨i,j,he⟩:=express ho
 have h₁:=leMulR (2^(i+1)) (by positivity:0<7^j)
 have h₂:=leMulL (7^j) (by positivity:0<2^(i+1))
 have h₃:=leMulR (2^(i+1)*7^j) (out_pos (by omega:0<q+1))
 unfold limit at hl
 have hi:=(powLt (by decide:1<2)).mp (by omega:2^(i+1)<2^25)
 have hj:=(powLt (by decide:1<7)).mp (by omega:7^j<7^9)
 have he':=f.ordinary hq (by omega) hl
 have h:=grid_check _ (f.price hq he').1 ⟨i,by omega⟩ ⟨j,hj⟩
 dsimp only at h
 rw[←he,addSub] at h
 rw[candidates,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,f.cost_eq hq he']
 refine ⟨?_,(f.price hq he').2,f.passes hq⟩
 rcases h h3 (f.not_seven hq) hl with hh|⟨d,_,hd,hle,hdiv⟩
 · exact hh
 rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h <;> omega
lemma candidates_pos (J i j:ℕ):0<(candidates J i j).prod:=by
 have h:∀ p∈catalog,0<p:=by decide +kernel
 exact List.prod_pos (fun p hp => h p (List.mem_filter.mp hp).1)
end NR.Seven
namespace NR.Seven
open Prefix
def result (v:ℕ):Bool:=v==15 || v==1023 || v==195
def check (J i j e:ℕ):Bool:=
 ProductTree.verify scale cost result (3*J) (candidates J i j) (3*J)
   (14*block 3 e) (3^e)
def rows (J:ℕ):Prop:=∀ i j:Fin 3,(i.val+j.val)%3≠0→ check J i.val j.val 1=true
instance (J:ℕ):Decidable (rows J):=by unfold rows;infer_instance
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked7:rows 7:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked8:rows 8:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked9:rows 9:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked10:rows 10:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked11:rows 11:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked12:rows 12:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma checked3:∀ i j:Fin 3,check 10 i.val j.val 3=true:=by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
lemma Frame.checked {n a b J:ℕ} (f:Frame n a b J):
   check J (a%3) (b%3) ((side (2*n)).factorization 3)=true:=by
 rcases f.short f.three (by decide) with he|⟨he,_,rfl⟩
 · have hj:=f.seven
   have ht:=f.twelve
   have h:rows J:=by
     interval_cases J
     · exact checked7
     · exact checked8
     · exact checked9
     · exact checked10
     · exact checked11
     exact checked12
   rw[he]
   exact h ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ (f.residue he)
 rw[he]
 exact checked3 ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
end NR.Seven
namespace NR.Seven
open Finset Prefix Size
variable {n a b J y:ℕ} {s:Finset ℕ}
lemma mass_pos (hs:s ⊆ y.primeFactors):0<Cut.mass y s:=
 prod_pos fun _ h => pow_pos (pfPrime (hs h)).pos _
lemma strict (hy:0<y) (hs:s ⊆ y.primeFactors):
   (Cut.amount y s=1∧Cut.mass y s=1)∨Cut.mass y s<Cut.amount y s:=by
 rcases s.eq_empty_or_nonempty with rfl|hne
 · simp[Cut.amount,Cut.mass]
 right
 apply prod_lt_prod_of_nonempty (fun _ h => pow_pos (pfPrime (hs h)).pos _) _ hne
 intro q hq
 have he:=(pfPrime (hs hq)).factorization_pos_of_dvd hy.ne'
   (pfDvd (hs hq))
 rw[block,sum_range_succ]
 have h:0<∑ i∈range (y.factorization q),q^i:=by
   exact sum_pos' (fun _ _ => nonnegN _) ⟨0,mem_range.mpr he,by simp⟩
 exact Nat.lt_add_of_pos_left h
namespace Frame
variable (f:Frame n a b J)
include f
lemma grids (hs:s ⊆ (side (2*n)).primeFactors)
   (hl:∀ q∈s,limit<q+1) (he:∀ q∈s,(side (2*n)).factorization q=1):
   (2:ℚ)^24*(∑ q∈s,(1:ℚ)/q)≤600:=by
 let g:=fun q => out (q+1)
 have hmap:∀ q∈s,g q∈prices:=fun _ hq => (f.price (hs hq) (he _ hq)).1
 have hh:2*(2:ℚ)^24*(∑ q∈s,(1:ℚ)/↑(q+1:ℕ))≤600:=by
   rw[←sum_fiberwise_of_maps_to hmap,mul_sum]
   apply le_trans (b:=∑ _c∈prices,(75:ℚ))
   · refine sum_le_sum fun c hc => ?_
     have hpos:0<c:=(by decide:∀ d∈prices,0<d) c hc
     have h:=Ten.scaled (by decide:3≤7) hpos 24
       (s:=(s.filter (fun q => g q=c)).image (·+1)) (by
         intro x hx
         obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
         obtain ⟨h,h'⟩:=mem_filter.mp hq
         rw[←h']
         obtain ⟨i,j,heq⟩:=express (f.factors (hs h)).2.2.1
         exact ⟨⟨i,j,heq.trans (by unfold g;ring)⟩,(hl q h).le⟩)
     rw[sum_image (by intro a _ b _ he;exact cancelAdd he)] at h
     norm_num at h ⊢
     exact h
   rw[sum_const,show prices.card=8 by decide]
   norm_num
 have hu:(∑ q∈s,(1:ℚ)/q)≤2*∑ q∈s,(1:ℚ)/↑(q+1:ℕ):=by
   rw[mul_sum]
   apply sum_le_sum
   intro q hq
   have h:(1:ℚ)≤q:=by exact_mod_cast (f.factors (hs hq)).1.pos
   push_cast
   rw[←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
   linarith
 linarith only[hu,hh]
lemma harmonic (hs:s ⊆ (side (2*n)).primeFactors) (hl:∀ q∈s,limit<q+1):
   (∑ q∈s,(q:ℝ)⁻¹)≤1/24000:=by
 classical
 let u:=s.filter (fun q => (side (2*n)).factorization q=1)
 let v:=s.filter (fun q => ¬ (side (2*n)).factorization q=1)
 let w:=v.filter (cubic 1)
 let z:=v.filter (fun q => ¬cubic 1 q)
 have hu:=f.grids ((show u ⊆ s from filter_subset _ _).trans hs)
   (fun q h => hl q (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
 have hl' (q) (h:q∈v):2^24≤q:=by
   have:=hl q (mem_filter.mp h).1
   unfold limit at this
   omega
 have hw:=cubic_sum (c:=1) (by decide:0<2^24) (s:=w)
   (fun _ h => ⟨hl' _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
 have hz:=cubic_sum (c:=3) (by decide:0<2^24) (s:=z) (by
   intro q h
   obtain ⟨hv,hn⟩:=mem_filter.mp h
   have hh:=hl' _ hv
   refine ⟨hh,?_⟩
   obtain ⟨hq,he⟩:=mem_filter.mp hv
   rcases f.length (hs hq) with h|⟨_,h,_⟩|h|h
   · contradiction
   · omega
   · contradiction
   exact h)
 have he:(∑ q∈u,(1:ℚ)/q)+(∑ q∈v,(1:ℚ)/q)=∑ q∈s,(1:ℚ)/q:=
   sum_filter_add_sum_filter_not _ _ _
 have he':(∑ q∈w,(1:ℚ)/q)+(∑ q∈z,(1:ℚ)/q)=∑ q∈v,(1:ℚ)/q:=
   sum_filter_add_sum_filter_not _ _ _
 norm_num only[castPow,castN] at hw hz
 have hh:(∑ q∈s,(1:ℚ)/q)≤1/24000:=by linarith only[he,he',hu,hw,hz]
 simp only[one_div] at hh ⊢
 have hh':=(Rat.cast_le (K:=ℝ)).mpr hh
 push_cast at hh'
 exact hh'
lemma tail (hs:s ⊆ (side (2*n)).primeFactors) (hl:∀ q∈s,limit<q+1):
   (scale-1)*Cut.amount (side (2*n)) s≤ scale*Cut.mass (side (2*n)) s:=by
 let y:=side (2*n)
 have hp (q) (h:q∈s):=(pfPrime (hs h)).one_lt
 have hh:=mul_le_mul_of_nonneg_left (f.harmonic hs hl) (ratio_pos hp).le
 have hu:(23999:ℝ)*Fermat.bulk y s≤24000:=by
   linarith only[loss hp,hh,Fermat.bulk_le (y:=y) hp]
 have he:Fermat.bulk y s=(Cut.amount y s:ℝ)/Cut.mass y s:=by
   unfold Fermat.bulk Fermat.gain Cut.amount Cut.mass
   rw[prod_div_distrib]
   push_cast
   rfl
 rw[he,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast mass_pos hs)] at hu
 change 23999*Cut.amount y s≤24000*Cut.mass y s
 exact_mod_cast hu
end Frame
end NR.Seven
namespace NR
namespace Seven.Frame
open Finset
open Prefix (side exact_side side_pos)
open Six.OddGrid (A R)
variable {n a b J:ℕ}
lemma classify (f:Frame n a b J):n=7:=by
 let y:=side (2*n)
 let e:=y.factorization 3
 let u:=y.primeFactors.erase 3
 let s:=u.filter (fun q => q+1≤limit)
 let t:=u.filter (fun q => ¬q+1≤limit)
 have hs:s ⊆ u:=filter_subset _ _
 have ht:t ⊆ u:=filter_subset _ _
 have hw:u ⊆ y.primeFactors:=erase_subset _ _
 have hy:0<y:=side_pos f.gt
 have he (q) (h:q∈s):y.factorization q=1:=
   f.ordinary (hw (hs h)) (mem_erase.mp (hs h)).1 (mem_filter.mp h).2
 have hb:3^e*R s*Cut.mass y t=y:=by
   have hv:Cut.mass y s*Cut.mass y t=Cut.mass y u:=prod_filter_mul_prod_filter_not _ _ _
   have hr:R s=Cut.mass y s:=prod_congr rfl fun q h => by rw[he q h,pow_one]
   rw[hr,mul_assoc,hv,show 3^e*Cut.mass y u=Cut.mass y y.primeFactors from
     mul_prod_erase _ (fun q => q^y.factorization q) f.three,Cut.mass_eq hy]
 have ha:block 3 e*A s*Cut.amount y t=sigma y:=by
   have hu:Cut.amount y s*Cut.amount y t=Cut.amount y u:=prod_filter_mul_prod_filter_not _ _ _
   have hr:A s=Cut.amount y s:=by
     apply prod_congr rfl
     intro q h
     rw[he q h]
     simp[block,sum_range_succ,add_comm]
   rw[hr,mul_assoc,hu,show block 3 e*Cut.amount y u=Cut.amount y y.primeFactors from
     mul_prod_erase _ (fun q => block q (y.factorization q)) f.three,Cut.amount_eq hy]
 have g:ProductTree.State y (3*J) scale cost (3*J) (14*block 3 e) (3^e) s
     (Cut.amount y t) (Cut.mass y t):=by
   refine ⟨hs.trans hw,mass_pos (ht.trans hw),strict hy (ht.trans hw),f.tail (ht.trans hw)
     (fun _ h => lt_of_not_ge (mem_filter.mp h).2),?_,?_,hb,?_⟩
   · have hh:(∏ q∈s,cost q)=∏ q∈s,out (full y q):=by
       apply prod_congr rfl
       intro q h
       rw[f.cost_eq (hw (hs h)) (he q h),full,he q h]
       simp[block,sum_range_succ,add_comm]
     rw[hh]
     exact f.costs (hs.trans hw)
   · exact Nat.le_self_pow (show e≠0 from (f.factors f.three).2.2.2.ne') _
   rw[hb,show y+1=(2*n)^2 from exact_side f.gt,
     show 14*block 3 e*A s*Cut.amount y t=14*(block 3 e*A s*Cut.amount y t) by ring,ha]
   exact f.equation
 have h:=ProductTree.sound (result:=result) (by have:=f.pos;omega) (by decide) g
   (fun q h => f.listed (hw (hs h)) (by
     have:=(mem_erase.mp (hs h)).1
     have:=(f.factors (hw (hs h))).2.1
     omega) (mem_filter.mp h).2) (candidates_pos _ _ _) f.checked
 simp only[result,Bool.or_eq_true,beq_iff_eq,y] at h
 have ht:=exact_side f.gt
 have hd:7∣(2*n)^2:=dvd_pow (pfDvd
   (by rw[f.primes];decide:7∈(2*n).primeFactors)) (by decide)
 rcases h with (h|h)|h
 · omega
 · omega
 nlinarith
end Seven.Frame
lemma seven_classification {n a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*7^b):
   (2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d↔n=7:=by
 change (2*n^2).totient∣sigma (4*n^2-1)↔_
 rw[totient_identity hn,sigma_identity hn]
 constructor
 · intro h
   obtain ⟨J,hj⟩:=has_quotient h
   exact (Seven.Frame.mk hn ha hb he hj).classify
 rintro rfl
 rw[sigma_prime (by decide:prN (2*7-1)),show 2*7+1=3*5 by decide,
   sigma_mul (by decide),sigma_prime pr3,sigma_prime (by decide:prN 5)]
 decide +kernel
lemma seven_original {n a b:ℕ} (hn:1<n) (ha:0<a) (hb:0<b)
   (he:2*n=2^a*7^b) (h:(2*n^2).totient∣∑ d∈(4*n^2-1).divisors,d):
   (2*n-1).Prime:=by
 rw[(seven_classification hn ha hb he).mp h]
 decide
end NR
namespace NR
open Finset SmoothCenter Tower Balance
lemma split_center {n:ℕ} (hn:1<n):
   ∃ a,0<a∧2*n=2^a*∏ p∈primes (2*n),p^(2*n).factorization p:=by
 have h:2∈(2*n).primeFactors:=memPF.mpr
   ⟨pr2,dvd_mul_right ..,by omega⟩
 refine ⟨_,pr2.factorization_pos_of_dvd (by omega:2*n≠0) (dvd_mul_right ..),?_⟩
 have he:(∏ p∈(2*n).primeFactors,p^(2*n).factorization p)=2*n:=by
   simpa only[Finsupp.prod,Nat.support_factorization] using
     pfProd (by omega:2*n≠0)
 exact he.symm.trans (mul_prod_erase _ _ h).symm
end NR
namespace NR.Deficit
open Finset Real Size Routes Cut Tower Balance SmoothCenter
variable {s P E:Finset ℕ} {n C D J q b:ℕ}
structure BlockData (P s:Finset ℕ) (C D:ℕ):Prop where
 primes:∀ p∈P,p.Prime∧3≤p
 side:∀ q∈s,q.Prime∧q∉P∧Odd q
 lower:4*D<C
 den:0<D
 square:D∣R P
 back:D*W P∣C*R P
 simple:∃ d,3^(off s P).card≤d∧d∣C∧∀ p∈d.primeFactors,p∉insert 2 P
namespace BlockData
variable (w:BlockData P s C D)
include w
lemma twos:2^P.card∣C:=by
 have hd:2^P.card∣W P:=Joint.odd_cost (fun p h => (w.primes p h).1)
   (fun h => by have:=(w.primes 2 h).2;omega)
 have hc:copN 2 (R P):=by
   apply Nat.Coprime.prod_right
   intro p hp
   have h:=w.primes p hp
   exact Nat.coprime_two_left.mpr (h.1.odd_of_ne_two (by omega))
 exact (hc.pow_left _).dvd_of_dvd_mul_right (hd.trans ((dvd_mul_left ..).trans w.back))
end BlockData
end NR.Deficit
namespace NR.Deficit
open Finset Real Size Routes Cut Tower Balance SmoothCenter
variable {s P E:Finset ℕ} {n C D J q:ℕ}
lemma price (w:Bad n) (hj:QuotientAt (2*n) J)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C) (h:D.Coprime C):
   D∣R (primes (2*n))∧D*W (primes (2*n))∣C*R (primes (2*n)):=by
 let P:=primes (2*n)
 have hn:=w.gt
 have ht:=all_outputs w.lower hj
 have hc:=(cost hn (Subset.refl P)).1
 have hd:C*R P=D*W P*J:=by
   apply cancelL (Nat.mul_pos (show 0<n by omega) (show 0<n by omega))
   calc
     _=D*(sigma (2*n-1)*sigma (2*n+1))*R P:=by rw[he];ring
     _=D*n*(target n P*R P)*J:=by rw[ht];ring
     _=_:=by rw[hc];ring
 exact ⟨h.dvd_of_dvd_mul_left (show D∣C*R P by rw[hd,mul_assoc];exact dvd_mul_right ..),_,hd⟩
end NR.Deficit
namespace NR.SquareGap
open Finset Real Size Routes Cut Tower Balance SmoothCenter Deficit
variable {s P T:Finset ℕ} {K J c d lo fuel:ℕ} {l:List ℕ}
def branches (lo K:ℕ):List ℕ:=
 if 2∣K then
   (List.range K).filter (fun p => decide (lo<p+2∧p+1∣K∧prN (p+2)))
 else []
def restore:ℕ→ℕ→ℕ→ List ℕ→ List (ℕ × List ℕ)
 | 0,K,_,l => [(K,l)]
 | f+1,K,lo,l =>
   (K,l)::(branches lo K).flatMap fun u =>
     restore f (K/(u+1)*(u+2)) (u+2) ((u+2)::l)
lemma complete (w:Feasible T K) (hk:0<K)
   (hs:∀ p∈T,lo<p) (hh:T.card≤fuel) (he:K*R T=W T*J):
   ∃ L,L.toFinset=T∪l.toFinset∧(J,L)∈restore fuel K lo l:=by
 induction fuel generalizing K T lo l with
 | zero =>
   have h:T=∅:=card_eq_zero.mp (by omega)
   subst T
   simp[R,W] at he
   exact ⟨l,by simp,by simp[restore,he]⟩
 | succ f ih =>
   rcases T.eq_empty_or_nonempty with ht|ht
   · subst T
     simp[R,W] at he
     exact ⟨l,by simp,by simp[restore,he]⟩
   obtain ⟨p,S,k,hp,hm,hT,hc,hl,hk',_,hw⟩:=w.step ht
   have hn:p∉S:=fun h => (lt_irrefl _ (hl p h))
   have hq:lo<p:=hs p (hT.symm ▸ mem_insert_self ..)
   have hk₁:0<k:=by
     by_contra! h
     have : k=0 := by omega
     rw[this,mul_zero] at hk';omega
   have hp₁:p-1∣K:=⟨k,hk'⟩
   have hd:2∣K:=by
     obtain ⟨a,ha⟩:=hp.odd_of_ne_two (by omega)
     exact dvd_trans (show 2∣p-1 from ⟨a,by omega⟩) hp₁
   have hi:p-1≤K:=leDvd hk hp₁
   have he₁:p-2+2=p:=by omega
   have he₂:p-2+1=p-1:=by omega
   have hb:p-2∈branches lo K:=by
     simp[branches,hd,he₁,he₂,hq,hp,hp₁,show p-2<K by omega]
   have hr:R T=p*R S:=by rw[hT,R,R,prod_insert hn]
   have hv:W T=(p-1)*W S:=by rw[hT,W,W,prod_insert hn]
   have he':k*p*R S=W S*J:=by
     apply cancelL (show 0<p-1 by omega)
     rw[hr,hv,hk'] at he
     simpa only[mul_assoc] using he
   obtain ⟨L,hL,hv⟩:=ih (l:=p::l) hw (by positivity) hl (by omega) he'
   refine ⟨L,?_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p-2,hb,?_⟩)⟩
   · rw[hL,hT,List.toFinset_cons]
     ext;simp only[mem_union,mem_insert];tauto
   · rw[he₁,he₂,hk',Nat.mul_div_cancel_left _ (show 0<p-1 by omega)]
     exact hv
end NR.SquareGap
namespace NR.OddCover
open Finset
variable {m q k b a c:ℕ}
def divides (m q:ℕ):=m^2 ≡ 1 [MOD q]
lemma projection (h:divides m q) (k:ℕ):
   m^(2*k) % q=1 % q:=by
 rw[pow_mul]
 simpa only[modN,one_pow] using (show (m^2)^k ≡ 1^k [MOD q] from (Nat.ModEq.pow k h))
def test (q d r:ℕ):=(r^d)%q
def check (q d a b c:ℕ):Prop:=
 (test q d 2^a*test q d 5^b*test q d 11^c) % q=1%q
instance (q d a b c:ℕ):Decidable (check q d a b c):=by
 unfold check;infer_instance
lemma reduce {p d e:ℕ} (h:p^d ≡ 1 [MOD q]):
   p^e ≡ (p%q)^(e%d) [MOD q]:=by
 calc
   _ ≡ p^(e%d)*(p^d)^(e/d) [MOD q]:=by rw[←pow_mul,←pow_add,Nat.mod_add_div]
   _ ≡ (p%q)^(e%d)*1^(e/d) [MOD q]:=
     (Nat.ModEq.pow _ (Nat.mod_modEq _ _).symm).mul (h.pow _)
   _=_:=by simp
lemma local_check {d t:ℕ} (he:m=2^a*5^b*11^c) (h:divides m q)
   (hd:(2^(2*d))^t ≡ 1 [MOD q]) (hf:(5^(2*d))^t ≡ 1 [MOD q])
   (hl:(11^(2*d))^t ≡ 1 [MOD q]):check q (2*d) (a%t) (b%t) (c%t):=by
 have h₁:=projection h d
 rw[he,mul_pow,mul_pow,pow_right_comm,pow_right_comm 5,pow_right_comm 11] at h₁
 have hh:=((reduce (e:=a) hd).mul (reduce (e:=b) hf)).mul (reduce (e:=c) hl)
 exact hh.symm.trans (show _ ≡ 1 [MOD q] from h₁)
def fits (a b c:ℕ):Prop:=
 check 49 6 a b c∧check 43 6 a b c∧(check 127 18 a b c∨check 967 138 a b c)
instance (a b c:ℕ):Decidable (fits a b c):=by unfold fits;infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma grid:∀ a∈List.range 7,∀ b∈List.range 7,∀ c∈List.range 7,
   fits a b c→ a=0∧b=0∧c=0:=by decide +kernel
lemma seventh (he:m=2^a*5^b*11^c)
   (h₁:divides m 49) (h₂:divides m 43)
   (h₃:divides m 127∨divides m 967):7∣a∧7∣b∧7∣c:=by
 have hf:fits (a%7) (b%7) (c%7):=by
   refine ⟨local_check (d:=3) he h₁ (by decide) (by decide) (by decide),
     local_check (d:=3) he h₂ (by decide) (by decide) (by decide),?_⟩
   rcases h₃ with h|h
   · exact .inl (local_check (d:=9) he h (by decide) (by decide) (by decide))
   · exact .inr (local_check (d:=69) he h (by decide) (by decide) (by decide))
 obtain ⟨ha,hb,hc⟩:=grid _ (List.mem_range.mpr (by omega)) _
   (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) hf
 exact ⟨Nat.dvd_of_mod_eq_zero ha,Nat.dvd_of_mod_eq_zero hb,Nat.dvd_of_mod_eq_zero hc⟩
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {m q a b c:ℕ}
lemma divides_iff (h:0< m):divides m q↔q∣side m:=by
 unfold divides side
 rw[Nat.ModEq.comm,modSub (Nat.one_le_pow _ _ h)]
lemma collision (he:m=2^a*5^b*11^c)
   (h₁:divides m 49) (h₂:divides m 43) (h₃:divides m 109)
   (h₄:divides m 127∨divides m 967):divides m 29:=by
 obtain ⟨⟨i,ha⟩,⟨j,hb⟩,⟨k,hc⟩⟩:=seventh he h₁ h₂ h₄
 have hh:=local_check (d:=27) (t:=2) he h₃ (by decide) (by decide) (by decide)
 have ha':a%2=i%2:=by omega
 have hb':b%2=j%2:=by omega
 have hc':c%2=k%2:=by omega
 rw[ha',hb',hc'] at hh
 have h₅:check 29 14 (i%2) (j%2) (k%2):=by
   generalize hx₀:i%2=x at hh ⊢
   generalize hy₀:j%2=y at hh ⊢
   generalize hz₀:k%2=z at hh ⊢
   have hx:x≤1:=by omega
   have hy:y≤1:=by omega
   have hz:z≤1:=by omega
   interval_cases x <;> interval_cases y <;> interval_cases z <;> revert hh <;> decide
 have hr:=((reduce (e:=i) (show ((2:ℕ)^14)^2 ≡ 1 [MOD 29] by decide)).mul
   (reduce (e:=j) (show ((5:ℕ)^14)^2 ≡ 1 [MOD 29] by decide))).mul
   (reduce (e:=k) (show ((11:ℕ)^14)^2 ≡ 1 [MOD 29] by decide))
 unfold divides
 rw[he,ha,hb,hc,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,
   show 7*i*2=14*i by ring,show 7*j*2=14*j by ring,show 7*k*2=14*k by ring,
   pow_mul,pow_mul,pow_mul]
 exact hr.trans h₅
end NR.OddCover
namespace NR.OddCover
open Finset Real Size SmoothCenter Prefix
variable {V s E:Finset ℕ} {F:ℕ→ℕ}
def half (q:ℕ):=(q+1)/2
lemma twice {q:ℕ} (h:Odd q):2*half q=q+1:=by
 have:=oddMod.mp h
 unfold half
 omega
lemma inject (ho:∀ q∈s,Odd q):Set.InjOn half (s:Set ℕ):=by
 intro p hp q hq he
 have h:=twice (ho p hp)
 rw[he] at h
 have:=twice (ho q hq)
 omega
lemma remaining (hV:∀ p∈V,1<p)
   (hs:∀ q∈s,3≤q∧Odd q∧(q+1).primeFactors ⊆ V∧half q∉E)
   (he:∀ z∈E,0<z∧z.primeFactors ⊆ V):
   (∑ q∈s,(q:ℝ)⁻¹)≤2/3*(ratio V - ∑ z∈E,(z:ℝ)⁻¹):=by
 have hh (q) (hq:q∈s):0<half q∧2*half q=q+1:=by
   have:=twice (hs q hq).2.1
   exact ⟨by omega,this⟩
 have hd:Disjoint (s.image half) E:=by
   apply disjoint_left.mpr
   intro z hz
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hz
   exact (hs q hq).2.2.2
 have ha:∀ z∈s.image half∪E,0<z∧z.primeFactors ⊆ V:=by
   intro z hz
   rcases mem_union.mp hz with h|h
   · obtain ⟨q,hq,rfl⟩:=mem_image.mp h
     have hv:half q∣q+1:=⟨2,by rw[mul_comm];exact (hh q hq).2.symm⟩
     exact ⟨(hh q hq).1,(pfMono hv (Nat.succ_ne_zero _)).trans
       (hs q hq).2.2.1⟩
   exact he _ h
 have hx:=Lengths.recip_smooth ha hV
 rw[sum_union hd,sum_image (inject fun q hq => (hs q hq).2.1)] at hx
 have hf (q) (hq:q∈s):(q:ℝ)⁻¹≤2/3*(half q:ℝ)⁻¹:=by
   have hq':(3:ℝ)≤q:=by exact_mod_cast (hs q hq).1
   obtain ⟨hp,ht⟩:=hh q hq
   have he:2*(half q:ℝ)=q+1:=by exact_mod_cast ht
   have hu:(0:ℝ)<q:=by linarith
   field_simp
   linarith
 apply (sum_le_sum hf).trans
 rw[←mul_sum]
 exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hx) (by norm_num)
end NR.OddCover
namespace NR.OddCover
open Finset Real Size Prefix
variable {q e K:ℕ} {s V E:Finset ℕ} {F:ℕ→ℕ} {B:ℕ→ℝ}
noncomputable def rate (q e:ℕ):=(block q e:ℝ)/(q:ℝ)^e
lemma rate_pos (hq:1<q) (e):0<rate q e:=by
 have:=block_pos q e
 unfold rate
 positivity
lemma max_rate (hq:1<q) (e):rate q e≤(q:ℝ)/(q-1):=by
 have h:(1:ℝ)<q:=by exact_mod_cast hq
 have hd:(0:ℝ)<q-1:=by linarith
 unfold rate
 rw[div_le_div_iff₀ (by positivity) hd,mul_comm]
 have hv:((q-1:ℕ):ℝ)*(block q e:ℝ)<q*(q:ℝ)^e:=by exact_mod_cast block_bound hq e
 rw[castSub hq.le,castOne] at hv
 exact hv.le
lemma cost_for {A ε:ℝ} (hV:∀ p∈V,1<p)
   (hs:∀ q∈s,3≤q∧Odd q)
   (htail:(∑ q∈s.filter (fun q => ¬(q+1).primeFactors ⊆ V),(q:ℝ)⁻¹)≤ε)
   (he:∀ z∈E,0<z∧z.primeFactors ⊆ V)
   (hb:∀ z∈E,1≤B z)
   (hh:∀ q∈s,half q∈E→ rate q (F q)≤B (half q))
   (hk:A < ∏ q∈s,rate q (F q)) (hK:0<A):
   A*(1-ε-2/3*(ratio V - ∑ z∈E,(z:ℝ)⁻¹)) < ∏ z∈E,B z:=by
 let u:=s.filter fun q => half q∈E
 let v:=s.filter fun q => half q∉E
 have hu:u ⊆ s:=filter_subset _ _
 have hv:v ⊆ s:=filter_subset _ _
 have h₁:∏ q∈u,rate q (F q)≤∏ z∈E,B z:=by
   have he:u.image half ⊆ E:=by
     intro z h
     obtain ⟨q,hq,rfl⟩:=mem_image.mp h
     exact (mem_filter.mp hq).2
   calc
     _≤∏ q∈u,B (half q):=prod_le_prod
       (fun q h => (rate_pos (by have:=(hs q (hu h)).1;omega) _).le)
       (fun q h => hh q (hu h) (mem_filter.mp h).2)
     _ = ∏ z∈u.image half,B z:=(prod_image (inject fun q h => (hs q (hu h)).2)).symm
     _≤_:=prod_le_prod_of_subset_of_one_le he (fun z hz => le_trans zero_le_one (hb z (he hz))) (fun z hz _ => hb z hz)
 have h₂:∀ q∈v,1<q:=fun q h => by have:=(hs q (hv h)).1;omega
 have h₃:∏ q∈v,rate q (F q)≤ratio v:=
   prod_le_prod (fun q h => (rate_pos (h₂ q h) _).le) (fun q h => max_rate (h₂ q h) _)
 let a:=fun q:ℕ => (q+1).primeFactors ⊆ V
 have hr:(∑ q∈v,(q:ℝ)⁻¹)≤ε+2/3*(ratio V - ∑ z∈E,(z:ℝ)⁻¹):=by
   have hu:=remaining (s:=v.filter a) hV (fun q h =>
     ⟨(hs q (hv (mem_filter.mp h).1)).1,(hs q (hv (mem_filter.mp h).1)).2,
      (mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩) he
   have hx:(∑ q∈v.filter (fun q => ¬a q),(q:ℝ)⁻¹)≤ε:=by
     apply le_trans _ htail
     exact sum_le_sum_of_subset_of_nonneg
       (fun _ h => mem_filter.mpr ⟨hv (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
       (fun _ _ _ => by positivity)
   rw[←sum_filter_add_sum_filter_not v a,add_comm]
   exact add_le_add hx hu
 have h₄:A<(∏ z∈E,B z)*ratio v:=by
   rw[←prod_filter_mul_prod_filter_not s (fun q => half q∈E)] at hk
   exact hk.trans_le (mul_le_mul h₁ h₃
     (prod_nonneg (fun q h => (rate_pos (h₂ q h) _).le))
     (prod_nonneg (fun z hz => le_trans zero_le_one (hb z hz))))
 have h₆:=ratio_pos h₂
 apply lt_of_mul_lt_mul_right _ h₆.le
 have h₇:=mul_le_mul_of_nonneg_left (Size.loss h₂) (by positivity:0≤A)
 nlinarith only[h₄,h₇,mul_le_mul_of_nonneg_left hr
   (show 0≤A*ratio v by positivity)]
lemma cost {ε:ℝ} (hV:∀ p∈V,1<p)
   (hs:∀ q∈s,3≤q∧Odd q)
   (htail:(∑ q∈s.filter (fun q => ¬(q+1).primeFactors ⊆ V),(q:ℝ)⁻¹)≤ε)
   (he:∀ z∈E,0<z∧z.primeFactors ⊆ V)
   (hb:∀ z∈E,1≤B z)
   (hh:∀ q∈s,half q∈E→ rate q (F q)≤B (half q))
   (hk:(K:ℝ)/4 < ∏ q∈s,rate q (F q)) (hK:0<K):
   (K:ℝ)/4*(1-ε-2/3*(ratio V - ∑ z∈E,(z:ℝ)⁻¹)) < ∏ z∈E,B z:=
 cost_for hV hs htail he hb hh hk (by positivity)
end NR.OddCover
namespace NR.Multiplicity
open Finset Real Size SmoothCenter Prefix
variable {Y:ℕ}
def active (Y:ℕ):=Y.primeFactors.filter (fun q => Odd (Y.factorization q))
lemma active_cost (h:0<Y):∏ q∈active Y,(q+1)∣sigma Y:=by
 rw[sigma_blocks h]
 refine (prod_dvd_prod_of_dvd _ (fun q => block q (Y.factorization q)) ?_).trans
   (prod_dvd_prod_of_subset _ _ _ (show active Y ⊆ Y.primeFactors from filter_subset _ _))
 intro q hq
 have hu:=(mem_filter.mp hq).2
 rw[←Cyclotomic.value_two]
 apply Cyclotomic.value_dvd _ (by decide)
 obtain ⟨a,ha⟩:=hu
 exact ⟨a+1,by omega⟩
end NR.Multiplicity
namespace NR.Multiplicity
open Finset Real Size Routes Cut Tower Balance SmoothCenter Deficit
variable {C D n:ℕ}
lemma setup (w:Bad n)
   (hD:0<D) (hcop:D.Coprime C)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   BlockData (Tower.primes (2*n)) (active (Prefix.side (2*n))) C D∧
   Real.log ((C:ℝ)/(4*D))<Real.log (sigma (Prefix.side (2*n))/(Prefix.side (2*n):ℝ)):=by
 have hn:=w.gt
 have hh:0<n:=by omega
 have hk:4*D<C:=by
   have hx₀:=w.upper.above
   have hy₀:=w.lower.above
   have hv:=ltMulL
     ((ltMulR hx₀ (by omega:0<2*n)).trans
       (ltMulL hy₀ (sigma_pos w.lower.pos.1))) hD
   apply Nat.lt_of_mul_lt_mul_left (a:=n*n)
   nlinarith only[hv,he]
 obtain ⟨J,hJ⟩:=has_quotient w.cover
 obtain ⟨h₁,h₂⟩:=price w hJ he hcop
 have hp:=Prefix.side_pos (show 2<2*n by omega)
 have hc:D*sigma (Prefix.side (2*n))=n*n*C:=by
   rw[Prefix.side,show (2*n)^2=4*n^2 by ring,sigma_identity hn,he]
 have hz:∀ q∈(Prefix.side (2*n)).primeFactors,
     q.Prime∧q∉Tower.primes (2*n)∧Odd q:=by
   intro q hq
   refine ⟨pfPrime hq,?_,Cross.odd_side hq⟩
   intro hd
   obtain ⟨h,h₃,h₄⟩:=Tower.prime hd
   have h₅:=pfDvd hq
   unfold Prefix.side at h₅
   have hdv:=dvd_pow h₄ (by decide:2≠0)
   have hu:q∣(2*n)^2-1+1:=by
     rw[subAdd (by nlinarith:1≤(2*n)^2)];exact hdv
   have hv:q∣1:=(Nat.dvd_add_iff_right h₅).mpr hu
   exact h.not_dvd_one hv
 refine ⟨⟨fun p h => ⟨(Tower.prime h).1,(Tower.prime h).2.1⟩,fun q h => hz q (mem_filter.mp h).1,hk,hD,h₁,h₂,?_⟩,?_⟩
 · obtain ⟨d,hd,hv,hs⟩:=off_charge (active (Prefix.side (2*n))) (Tower.primes (2*n))
   have hv:=hv.trans (active_cost hp)
   have hv:=hv.trans (dvd_mul_left _ D)
   rw[hc] at hv
   have hd':0<d:=(pow_pos (by decide:0<3) _).trans_le hd
   have hc':=(SmoothCenter.coprime hn hd' hs).of_dvd_right (dvd_mul_left n 2)
   exact ⟨d,hd,(hc'.mul_right hc').dvd_of_dvd_mul_left hv,hs⟩
 · have ht:(D:ℝ)*sigma (Prefix.side (2*n))=(n:ℝ)*n*C:=by exact_mod_cast hc
   have h₂':(Prefix.side (2*n):ℝ)<4*(n:ℝ)*n:=by
     exact_mod_cast (show Prefix.side (2*n)<4*n*n by
       unfold Prefix.side
       rw[show (2*n)^2=4*n*n by ring]
       exact Nat.sub_lt (by positivity) (by decide))
   have hC:0<C:=by omega
   apply Real.log_lt_log (by positivity)
   rw[div_lt_div_iff₀ (by positivity) (by positivity)]
   nlinarith only[mul_lt_mul_of_pos_left h₂' (show (0:ℝ)<C by positivity),ht]
end NR.Multiplicity
namespace NR.OddCover
open Finset Size Prefix Multiplicity Deficit SmoothCenter Tower Balance
variable {n K q e:ℕ} {P V:List ℕ}
structure Data (n K:ℕ) (P:List ℕ):Prop where
 bad:Bad n
 pos:0<K
 center:primes (2*n)=P.toFinset
 value:sigma (side (2*n))=n*n*K
structure Support (K:ℕ) (P V:List ℕ):Prop where
 prime:∀ p∈V,prN p
 two:2∈V
 center:∀ p∈P,p∈V
 fits:K∣V.prod^6
 uniq:V.Nodup
instance (K:ℕ) (P V:List ℕ):Decidable (Support K P V):=
 decidable_of_iff ((∀ p∈V,prN p)∧2∈V∧(∀ p∈P,p∈V)∧K∣V.prod^6∧V.Nodup)
   ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.prime,h.two,h.center,h.fits,h.uniq⟩⟩
lemma supported (v:Support K P V) (hq:q.Prime) (hd:q∣V.prod):q∈V:=by
 obtain ⟨p,hp,hv⟩:=(Prime.dvd_prod_iff hq.prime).mp hd
 rwa[(Nat.prime_dvd_prime_iff_eq hq (v.prime p hp)).mp hv]
def leaks (n:ℕ) (V:List ℕ):=
 (side (2*n)).primeFactors.filter (fun q => ¬(q+1).primeFactors ⊆ V.toFinset)
structure Case (n K:ℕ) (P:List ℕ):Prop extends Data n K P where
 tail:∀ V,Support K P V→(∑ q∈leaks n V,(q:ℝ)⁻¹)≤1/100000
namespace Data
variable (w:Data n K P)
include w
lemma above:0< side (2*n):=side_pos (by have:=w.bad.gt;omega)
lemma paid (v:Support K P V) (hq:q.Prime) (h:q∣sigma (side (2*n))):q∈V:=by
 rw[w.value] at h
 rcases hq.dvd_mul.mp h with hd|hd
 · by_cases he:q=2
   · exact he ▸ v.two
   have hv:=hq.dvd_mul.mp hd
   apply v.center
   rw[←List.mem_toFinset,←w.center]
   exact mem_erase.mpr ⟨he,memPF.mpr
     ⟨hq,dvd_mul_of_dvd_right (hv.elim id id) _,by have:=w.bad.gt;omega⟩⟩
 exact supported v hq (hq.dvd_of_dvd_pow (hd.trans v.fits))
lemma block_mem (hq:q∈(side (2*n)).primeFactors):
   block q ((side (2*n)).factorization q)∣sigma (side (2*n)):=by
 rw[sigma_blocks w.above]
 exact dvd_prod_of_mem _ hq
lemma outside (hq:q∈(side (2*n)).primeFactors):q∉P:=by
 intro hp
 rw[←List.mem_toFinset,←w.center] at hp
 have hx:=(Tower.prime hp).2.2
 have hd:=pfDvd hq
 have hh:=(divides_iff (by have:=w.bad.gt;omega:0<2*n)).mpr hd
 have hv:(2*n)^2 ≡ 0 [MOD q]:=modZero.mpr (dvd_pow hx (by decide))
 exact (pfPrime hq).not_dvd_one (modZero.mp (hh.symm.trans hv))
omit w in
lemma base (hq:q∈(side (2*n)).primeFactors):
   3≤q∧Odd q:=by
 have ho:=Cross.odd_side hq
 exact ⟨by have:=(pfPrime hq).two_le
           have:=oddMod.mp ho
           omega,ho⟩
lemma supported_succ (v:Support K P V) (hq:q∈(side (2*n)).primeFactors)
   (h:Odd ((side (2*n)).factorization q)∨regular (primes (2*n)) q):
   (q+1).primeFactors ⊆ V.toFinset:=by
 intro p hp
 apply List.mem_toFinset.mpr
 rcases h with ho|hr
 · have hh:q∈active (side (2*n)):=mem_filter.mpr ⟨hq,ho⟩
   have hd:=(dvd_prod_of_mem (fun p => p+1) hh).trans (active_cost w.above)
   exact w.paid v (pfPrime hp) ((pfDvd hp).trans hd)
 rcases mem_insert.mp (hr hp) with rfl|h
 · exact v.two
 rw[w.center] at h
 exact v.center p (List.mem_toFinset.mp h)
lemma gain:
   (K:ℝ)/4 < ∏ q∈(side (2*n)).primeFactors,rate q ((side (2*n)).factorization q):=by
 have hpos:=w.above
 have he:=pfProd hpos.ne'
 have ht:(∏ q∈(side (2*n)).primeFactors,(q:ℝ)^((side (2*n)).factorization q)) =
     (side (2*n):ℝ):=by exact_mod_cast he
 have hn:=w.bad.gt
 have hk:=w.pos
 simp only[rate]
 rw[prod_div_distrib,ht,←castProd,←sigma_blocks hpos,w.value,
   div_lt_div_iff₀ (by norm_num) (by positivity)]
 exact_mod_cast (show K*side (2*n)<n*n*K*4 from
   calc
     _<K*(2*n)^2:=ltMulL
       (Nat.sub_lt (by positivity) (by decide)) hk
     _=_:=by ring)
end Data
end NR.OddCover
namespace NR.OddCover
open Finset Real Size Prefix SmoothCenter
variable {n K q e z:ℕ} {P V R E:List ℕ} {B:ℕ→ℕ × ℕ}
noncomputable def value (x:ℕ × ℕ):=(x.1:ℝ)/x.2
def divisors:List ℕ:=[3,5,7,11,13,17,19,23,29,31,37,41,53,67,71,101,107]
def composite (q:ℕ):=q≤1∨∃ d∈divisors,d<q∧1<d∧d∣q
instance (q:ℕ):Decidable (composite q):=by unfold composite;infer_instance
lemma avoids (h:q.Prime):¬ composite q:=by
 rintro (h₁|⟨d,_,hd,hh,he⟩)
 · exact h.one_lt.not_ge h₁
 rcases (Nat.dvd_prime h).mp he with h|h <;> omega
def upper (P R:List ℕ) (q:ℕ):ℕ × ℕ:=
 if q∈P∨q∈R∨composite q then (1,1) else (q,q-1)
def Absences (n:ℕ) (R:List ℕ):=∀ q∈R,q∉(side (2*n)).primeFactors
def Limit (n:ℕ) (B:ℕ→ℕ × ℕ) (q:ℕ):Prop:=
 rate q ((side (2*n)).factorization q)≤value (B q)
lemma basic (w:Data n K P) (hR:Absences n R)
   (hq:q∈(side (2*n)).primeFactors):Limit n (upper P R) q:=by
 have hp:=pfPrime hq
 have hn:q∉R:=fun h => hR q h hq
 have hs:¬(q∈P∨q∈R∨composite q):=by simp[w.outside hq,hn,avoids hp]
 simp only[Limit,value,upper,if_neg hs,castSub hp.one_lt.le,castOne]
 exact max_rate hp.one_lt _
def ordered (B:ℕ→ℕ × ℕ) (z:ℕ):=0<(B (2*z-1)).2∧(B (2*z-1)).2≤(B (2*z-1)).1
instance (B:ℕ→ℕ × ℕ) (z:ℕ):Decidable (ordered B z):=by
 unfold ordered;infer_instance
lemma valid_price (h:ordered B z):1≤value (B (2*z-1)):=by
 have hp:=h.1
 apply (one_le_div (by positivity)).mpr
 exact_mod_cast h.2
def numProd (E:List ℕ) (B:ℕ→ℕ × ℕ):=(E.map fun z => (B (2*z-1)).1).prod
def denProd (E:List ℕ) (B:ℕ→ℕ × ℕ):=(E.map fun z => (B (2*z-1)).2).prod
lemma price_prod (h:E.Nodup):
   (∏ z∈E.toFinset,value (B (2*z-1)))=(numProd E B:ℝ)/denProd E B:=by
 induction E with
 | nil => simp[numProd,denProd]
 | cons z E ih =>
   obtain ⟨hh,he⟩:=List.nodup_cons.mp h
   rw[List.toFinset_cons,prod_insert (by simpa using hh),ih he]
   simp only[value,numProd,denProd,List.map_cons,List.prod_cons,castMul,div_mul_div_comm]
lemma ratio_prod (v:Support K P V):
   ratio V.toFinset=(V.prod:ℝ)/((V.map fun p => p-1).prod:ℕ):=by
 have hv:=v.uniq
 have hs:∀ p∈V,1<p:=fun p h => (v.prime p h).one_lt
 clear v
 induction V with
 | nil => simp[ratio]
 | cons z V ih =>
   obtain ⟨hh,he⟩:=List.nodup_cons.mp hv
   have hz:=hs z (by simp)
   have ht:=ih he (fun p h => hs p (List.mem_cons_of_mem _ h))
   rw[List.toFinset_cons,ratio,prod_insert (by simpa using hh)]
   unfold ratio at ht
   rw[ht]
   simp only[List.map_cons,List.prod_cons,castMul,castSub hz.le,castOne,
     div_mul_div_comm]
end NR.OddCover
namespace NR.OddCover
open Finset Real Size Prefix SmoothCenter
variable {n K q:ℕ} {P V R E:List ℕ} {B:ℕ→ℕ × ℕ}
def predProd (V:List ℕ):=(V.map fun p => p-1).prod
def CheckedAt (Z K:ℕ) (V E:List ℕ) (B:ℕ→ℕ × ℕ):Prop:=
 E.Nodup∧(∀ z∈E,0<z∧z∣V.prod^17∧ordered B z)∧
   0<predProd V∧0<denProd E B∧
   12000000*predProd V*numProd E B+2000000*K*V.prod*denProd E B≤
     K*(Z+2*credit E)*predProd V*denProd E B
instance (Z K:ℕ) (V E:List ℕ) (B:ℕ→ℕ × ℕ):Decidable (CheckedAt Z K V E B):=by
 unfold CheckedAt;infer_instance
lemma certAt_subset {Z:ℕ} {s:Finset ℕ} (hsub:s ⊆ (side (2*n)).primeFactors)
   (hg:(K:ℝ)/4 < ∏ q∈s,rate q ((side (2*n)).factorization q)) (hk:0<K)
   (v:Support K P V) (h:CheckedAt Z K V E B)
   (htail:(∑ q∈leaks n V,(q:ℝ)⁻¹)≤(3000000-Z:ℝ)/3000000)
   (hh:∀ q∈s,half q∈E→ Limit n B q):False:=by
 obtain ⟨hn,hz,ht,hd,hb⟩:=h
 have hv:∀ p∈V.toFinset,1<p:=fun _ h => (v.prime _ (List.mem_toFinset.mp h)).one_lt
 have he:∀ z∈E.toFinset,0<z∧z.primeFactors ⊆ V.toFinset:=by
   intro z h
   obtain ⟨h₁,h₂,_⟩:=hz z (List.mem_toFinset.mp h)
   refine ⟨h₁,?_⟩
   intro p hp
   have hv:=pfPrime hp
   exact List.mem_toFinset.mpr (supported v hv
     (hv.dvd_of_dvd_pow ((pfDvd hp).trans h₂)))
 have htail':(∑ q∈s.filter (fun q => ¬(q+1).primeFactors ⊆ V.toFinset),(q:ℝ)⁻¹)≤
     (3000000-Z:ℝ)/3000000:=by
   apply le_trans _ htail
   exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
     (fun q _ _ => by positivity)
 have hg:=cost (B:=fun z => value (B (2*z-1))) hv (fun _ hq => Data.base (hsub hq)) htail'
   he (fun z h => valid_price (hz _ (List.mem_toFinset.mp h)).2.2)
   (fun q hq h => by
     rw[twice (Data.base (hsub hq)).2,addSub]
     exact hh q hq (List.mem_toFinset.mp h)) hg hk
 have hr:=ratio_prod v
 change ratio _=(V.prod:ℝ)/predProd V at hr
 rw[price_prod hn,hr] at hg
 have hm:=mass hn (fun z h => (hz z h).1)
 have ht':0<(predProd V:ℝ):=by positivity
 have hd':0<(denProd E B:ℝ):=by positivity
 have hx:(K:ℝ)/4*(1-(3000000-Z:ℝ)/3000000-2/3*((V.prod:ℝ)/predProd V-credit E/1000000)) <
     (numProd E B:ℝ)/denProd E B:=by
   apply lt_of_le_of_lt _ hg
   exact mul_le_mul_of_nonneg_left (by linarith only[hm]) (by positivity)
 have hb':(12000000:ℝ)*predProd V*numProd E B+2000000*K*V.prod*denProd E B≤
     K*(Z+2*(credit E:ℝ))*predProd V*denProd E B:=by exact_mod_cast hb
 field_simp at hx
 linarith only[hb',hx]
lemma certAt {Z:ℕ} (w:Data n K P) (v:Support K P V) (h:CheckedAt Z K V E B)
   (htail:(∑ q∈leaks n V,(q:ℝ)⁻¹)≤(3000000-Z:ℝ)/3000000)
   (hh:∀ q∈(side (2*n)).primeFactors,half q∈E→ Limit n B q):False:=
 certAt_subset (Finset.Subset.refl _) w.gain w.pos v h htail hh
abbrev Checked:=CheckedAt 2999970
lemma cert (w:Case n K P) (v:Support K P V) (h:Checked K V E B)
   (hh:∀ q∈(side (2*n)).primeFactors,half q∈E→ Limit n B q):False:=by
 refine certAt w.toData v h ?_ hh
 norm_num
 exact w.tail _ v
def Discard (K:ℕ) (P V E:List ℕ):Prop:=
 Support K P V∧Checked K V E (upper P [])
instance (K:ℕ) (P V E:List ℕ):Decidable (Discard K P V E):=by
 unfold Discard;infer_instance
lemma discard (w:Case n K P) (h:Discard K P V E):False:=
 cert w h.1 h.2 fun _ hq _ => basic w.toData (by simp[Absences]) hq
end NR.OddCover
namespace NR.OddCover
open Finset Size Prefix
variable {n K q e H:ℕ} {P V R E:List ℕ} {B:ℕ→ℕ × ℕ}
def series (q e:ℕ):=(q^(e+1)-1)/(q-1)
lemma series_eq (h:1<q) (e:ℕ):series q e=block q e:=by
 rw[series,←block_identity h.le,addSub,Nat.mul_div_cancel_left _ (by omega)]
lemma fits_power (V:List ℕ) {X:ℕ} (hx:0<X)
   (hp:∀ p:ℕ,p.Prime→ p∣X→ p∈V) (he:X≤2^100):
   X∣V.prod^100:=by
 rw[Nat.dvd_iff_prime_pow_dvd_dvd]
 intro p a h hd
 by_cases ha:a=0
 · simp[ha]
 have hv:=hp p h (dvd_trans (dvd_pow_self _ ha) hd)
 have h₁:=(powL h.two_le a).trans ((leDvd hx hd).trans he)
 have h₂:a≤100:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp h₁
 exact (pow_dvd_pow_of_dvd (List.dvd_prod hv) _).trans (pow_dvd_pow _ h₂)
lemma exact_length (w:Data n K P) (v:Support K P V)
   (hq:q∈(side (2*n)).primeFactors) (he:(side (2*n)).factorization q=e):
   0<e∧(e=1∨∃ p∈V,e+1∣p-1∧e+1<p):=by
 have ho:=(pfPrime hq).factorization_pos_of_dvd w.above.ne'
   (pfDvd hq)
 rw[he] at ho
 refine ⟨ho,?_⟩
 by_cases h:e=1
 · exact .inl h
 have hz:=Data.base hq
 obtain ⟨p,hp,hd,hu,hg⟩:=Cyclotomic.length_prime hz.1 hz.2
   (by omega:2<e+1)
 rw[←he] at hd
 exact .inr ⟨p,w.paid v hp (hd.trans (w.block_mem hq)),hu,hg⟩
def Admits (V:List ℕ) (q e:ℕ):=0<e∧(e=1∨∃ p∈V,e+1∣p-1∧e+1<p)∧
 series q e∣V.prod^100
instance (V:List ℕ) (q e:ℕ):Decidable (Admits V q e):=by
 unfold Admits;infer_instance
lemma admissible (w:Data n K P) (v:Support K P V)
   (hq:q∈(side (2*n)).primeFactors) (he:(side (2*n)).factorization q=e)
   (hp:∀ p∈V,p≤H) (hH:2≤H) (hb:q^H≤2^100):e<H∧Admits V q e:=by
 obtain ⟨hu,hd⟩:=exact_length w v hq he
 have h₁:e<H:=by
   rcases hd with hh|⟨p,hm,_,hl⟩
   · omega
   exact (show e<p by omega).trans_le (hp p hm)
 refine ⟨h₁,hu,hd,?_⟩
 have h:=(pfPrime hq).one_lt
 rw[series_eq h]
 have hs:block q e≤2^100:=by
   have hh:=block_bound h e
   have hq1:=powR (by omega:0<q) (by omega:e+1≤H)
   rw[pow_succ'] at hq1
   nlinarith[leMulL (block q e) (by omega:0<q-1)]
 apply fits_power V (block_pos _ _) _ hs
 intro p h d
 rw[←he] at d
 exact w.paid v h (d.trans (w.block_mem hq))
def Allowed (V:List ℕ) (A:ℕ→ℕ × ℕ) (q H:ℕ):Prop:=
 (∀ p∈V,p≤H)∧2≤H∧∀ e∈List.range H,
   0<e→(e=1∨∃ p∈V,e+1∣p-1∧e+1<p)→
   series q e≤2^100∧(series q e∣V.prod^100→
     series q e*(A q).2≤q^e*(A q).1)
instance (V:List ℕ) (A:ℕ→ℕ × ℕ) (q H:ℕ):Decidable (Allowed V A q H):=by
 unfold Allowed;infer_instance
lemma exact_price (w:Case n K P) (v:Support K P V)
   (hq:q∈(side (2*n)).primeFactors) (h:Allowed V B q H)
   (hB:0<(B q).2):Limit n B q:=by
 let e:=(side (2*n)).factorization q
 obtain ⟨he,hd⟩:=exact_length (e:=e) w.toData v hq rfl
 obtain ⟨hp,hH,hu⟩:=h
 have h₁:e<H:=by
   rcases hd with hh|⟨p,hm,_,hl⟩
   · omega
   exact (show e<p by omega).trans_le (hp p hm)
 obtain ⟨hs,hg⟩:=hu e (List.mem_range.mpr h₁) he hd
 have hq':=(pfPrime hq).one_lt
 rw[series_eq hq'] at hs hg
 have hv:=hg (fits_power V (block_pos _ _) (fun p h d => w.paid v h
   (d.trans (w.block_mem hq))) hs)
 unfold Limit rate value
 rw[div_le_div_iff₀ (by positivity) (by positivity),mul_comm (↑(B q).1:ℝ)]
 exact_mod_cast hv
end NR.OddCover
namespace NR.OddCover
open Finset Size Prefix
variable {n K q H:ℕ} {P V R E C L:List ℕ}
def limited (P R C L:List ℕ) (q:ℕ):ℕ × ℕ:=
 if q∈R then (1,1) else if q∈C then (series q 3,q^3)
 else if q∈L then (q+1,q) else upper P [] q
def Rules (P V R C L:List ℕ) (H:ℕ):=
 ∀ q∈C++L,q∉R→0<(limited P R C L q).2∧Allowed V (limited P R C L) q H
instance (P V R C L:List ℕ) (H:ℕ):Decidable (Rules P V R C L H):=by
 unfold Rules;infer_instance
lemma rules (w:Case n K P) (v:Support K P V) (hr:Absences n R)
   (h:Rules P V R C L H) (hq:q∈(side (2*n)).primeFactors):
   Limit n (limited P R C L) q:=by
 have hn:q∉R:=fun hh => hr q hh hq
 by_cases he:q∈C++L
 · have hh:=h q he hn
   exact exact_price w v hq hh.2 hh.1
 rw[List.mem_append,not_or] at he
 simpa only[Limit,limited,if_neg hn,if_neg he.1,if_neg he.2] using
   (basic (R:=[]) w.toData (by simp[Absences]) hq)
lemma exact_cert (w:Case n K P) (v:Support K P V) (hr:Absences n R)
   (h:Rules P V R C L H) (he:Checked K V E (limited P R C L)):False:=
 cert w v he (fun _ hq _ => rules w v hr h hq)
lemma cap_seven (w:Case n K [11,5]) (h:¬49∣side (2*n))
   (hq:q∈(side (2*n)).primeFactors)
   (ht:Limit n (limited [11,5] [] [3,7] L) q):
   Limit n (limited [11,5] [] [3] (7::L)) q:=by
 by_cases he:q=7
 · subst q
   have hp:prN 7:=by decide
   have h₁:=hp.factorization_pos_of_dvd w.above.ne' (pfDvd hq)
   have h₂:¬2≤(side (2*n)).factorization 7:=fun hh => h
     ((hp.pow_dvd_iff_le_factorization w.above.ne').mpr hh)
   rw[Limit,show (side (2*n)).factorization 7=1 by omega]
   norm_num[rate,block,sum_range_succ,limited,value]
 simpa[Limit,limited,he] using ht
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {n:ℕ}
def lastTerms:List ℕ:=
 [1,2,4,5,8,10,11,16,20,22,25,32,
   40,44,50,55,64,80,88,100,110,121,125,128,
   160,176,200,220,242,250,256,275,320,352,400,440,
   484,500,512,550,605,625,640,704,800,880,968,1000,
   1024,1100,1210,1250,1280,1331,1375,1408,1600,1760,1936,2000,
   2048,2200,2420,2500,2560,2662,2750,2816,3025,3125,3200,3520,
   3872,4000,4096,4400,4840,5000,5120,5324,5500,5632,6050,6250,
   6400,6655,6875,7040,7744,8000,8192,8800,9680,10000,10240,10648,
   11000,11264,12100,12500,12800,13310,13750,14080,14641,15125,15488,15625,
   16000,16384,17600,19360,20000,20480,21296,22000,22528,24200,25000,25600,
   26620,27500,28160,29282,30250,30976,31250,32000,32768,33275,34375,35200,
   38720,40000,40960,42592,44000]
def lastCaps:List ℕ:=[19,31,43,79,109]
lemma lastSupport:Support 8 [11,5] [2,5,11]:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma price3 (w:Case n 8 [11,5]) (h:(side (2*n)).factorization 3≠4)
   (hq:3∈(side (2*n)).primeFactors):
   rate 3 ((side (2*n)).factorization 3)≤value (series 3 3,3^3):=by
 obtain ⟨he,ha⟩:=admissible (e:=(side (2*n)).factorization 3) (H:=11)
   w.toData lastSupport hq rfl (by decide) (by decide) (by decide)
 have hv:∀ e∈List.range 11,Admits [2,5,11] 3 e→ e≠4→ e=1∨e=3:=by decide +kernel
 rcases hv _ (List.mem_range.mpr he) ha h with hh|hh <;>
   rw[hh] <;> norm_num[rate,value,block,sum_range_succ,series]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma old_price {q:ℕ} {R:List ℕ} (w:Case n 8 [11,5])
   (h:(side (2*n)).factorization 3≠4)
   (hr:Absences n R) (hq:q∈(side (2*n)).primeFactors)
   (hh:Rules [11,5] [2,5,11] R [7] lastCaps 11):
   Limit n (limited [11,5] R [3,7] lastCaps) q:=by
 by_cases he:q=3
 · subst q
   have h₀:3∉R:=fun hx => hr _ hx hq
   simpa[Limit,limited,h₀] using price3 w h hq
 simpa[Limit,limited,he] using rules w lastSupport hr hh hq
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma need43 (w:Case n 8 [11,5]) (h:(side (2*n)).factorization 3≠4)
   (hr:Absences n [43]):False:=by
 apply cert (E:=lastTerms) (B:=limited [11,5] [43] [3,7] lastCaps) w lastSupport
   (by decide +kernel)
 exact fun _ hq _ => old_price w h hr hq (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma need109 (w:Case n 8 [11,5]) (h:(side (2*n)).factorization 3≠4)
   (hr:Absences n [109]):False:=by
 apply cert (E:=lastTerms) (B:=limited [11,5] [109] [3,7] lastCaps) w lastSupport
   (by decide +kernel)
 exact fun _ hq _ => old_price w h hr hq (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma need127 (w:Case n 8 [11,5]) (h:(side (2*n)).factorization 3≠4)
   (hr:Absences n [127,967]):False:=by
 apply cert (E:=lastTerms) (B:=limited [11,5] [127,967] [3,7] lastCaps) w lastSupport
   (by decide +kernel)
 exact fun _ hq _ => old_price w h hr hq (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma need49 (w:Case n 8 [11,5]) (hx:(side (2*n)).factorization 3≠4):
   49∣side (2*n):=by
 by_contra h
 apply cert (E:=lastTerms) (B:=limited [11,5] [] [3] (7::lastCaps)) w lastSupport
   (by decide +kernel)
 intro q hq _
 apply cap_seven w h hq
 exact old_price w hx (by simp[Absences]) hq (by decide +kernel)
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {n:ℕ}
lemma last (w:Case n 8 [11,5]):(side (2*n)).factorization 3=4:=by
 by_contra hx
 have hn:=w.bad.gt
 obtain ⟨a,_,he⟩:=split_center hn
 rw[w.center] at he
 have he':2*n=2^a*5^((2*n).factorization 5)*11^((2*n).factorization 11):=by
   simp[prod_insert] at he
   rw[mul_assoc,mul_comm (5^_)]
   exact he
 have hp:0<2*n:=by omega
 have h₁:=(divides_iff hp).mpr (need49 w hx)
 have h₂:divides (2*n) 43:=by
   by_contra h
   exact need43 w hx (by simpa[Absences] using
     (show 43∉(side (2*n)).primeFactors from
       fun hh => h ((divides_iff hp).mpr (pfDvd hh))))
 have h₃:divides (2*n) 109:=by
   by_contra h
   exact need109 w hx (by simpa[Absences] using
     (show 109∉(side (2*n)).primeFactors from
       fun hh => h ((divides_iff hp).mpr (pfDvd hh))))
 have h₄:divides (2*n) 127∨divides (2*n) 967:=by
   by_contra! h
   refine need127 w hx ?_
   intro q hq hd
   have hv:=(divides_iff hp).mpr (pfDvd hd)
   simp at hq
   rcases hq with rfl|rfl
   · exact h.1 hv
   · exact h.2 hv
 have hv:=(divides_iff hp).mp (collision he' h₁ h₂ h₃ h₄)
 have hm:29∈(side (2*n)).primeFactors:=memPF.mpr
   ⟨by decide,hv,w.above.ne'⟩
 obtain ⟨he,ha⟩:=admissible (e:=(side (2*n)).factorization 29) (H:=11)
   w.toData lastSupport hm rfl (by decide) (by decide) (by decide)
 have hv:∀ e∈List.range 11,¬Admits [2,5,11] 29 e:=by decide +kernel
 exact hv _ (List.mem_range.mpr he) ha
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {n:ℕ}
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
def cap3_7Terms:List ℕ:=
 [1,2,3,4,6,7,8,9,12,14,16,18,
   21,24,27,28,32,36,42,48,49,54,56,63,
   64,72,81,84,96,98,108,112,126,128,144,147,
   162,168,189,192,196,216,224,243,252,256,288,294,
   324,336,343,378,384,392,432,441,448,486,504,512,
   567,576,588,648,672,686]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
lemma cap3_7 (w:Case n 8 [7,3]):False:=by
 exact exact_cert (E:=cap3_7Terms) (V:=[2,3,7]) (R:=[]) (C:=[]) (L:=[5])
   (H:=7) w (by decide +kernel) (by simp[Absences]) (by decide +kernel)
   (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
def cap3_13Terms:List ℕ:=
 [1,2,3,4,6,8,9,12,13,16,18,24,
   26,27,32,36,39,48,52,54,64,72,78,81,
   96,104,108,117,128,144,156,162,169,192,208,216,
   234,243,256,288,312,324,338,351,384,416,432,468,
   486,507,512,576,624,648,676,702,729,768,832,864,
   936,972,1014,1024,1053,1152,1248,1296,1352,1404,1458,1521,
   1536,1664,1728,1872,1944,2028,2048,2106,2187,2197,2304,2496,
   2592,2704,2808,2916,3042,3072,3159,3328,3456,3744,3888,4056,
   4096,4212,4374,4394,4563,4608,4992,5184,5408,5616,5832,6084,
   6144,6318,6561,6591,6656,6912,7488,7776,8112,8192,8424,8748,
   8788,9126,9216,9477,9984]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
lemma cap3_13 (w:Case n 8 [13,3]):False:=by
 exact exact_cert (E:=cap3_13Terms) (V:=[2,3,13]) (R:=[]) (C:=[5]) (L:=[7,11,17,23,31])
   (H:=13) w (by decide +kernel) (by simp[Absences]) (by decide +kernel)
   (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
lemma cap13 (w:Case n 12 [13]):False:=by
 exact exact_cert (E:=cap3_13Terms) (V:=[2,3,13]) (R:=[]) (C:=[3]) (L:=[7,11,17,23,31])
   (H:=13) w (by decide +kernel) (by simp[Absences]) (by decide +kernel)
   (by decide +kernel)
end NR.OddCover
namespace NR.OddCover
open Finset Prefix SquareGap
def cover (K:ℕ) (P:List ℕ):List ℕ:=
 P ++ ([2,3,5,7,11,13,17,19].filter fun p => decide (p∣K∧p∉P))
def initial (L:List ℕ):List ℕ:=
 (List.range 31).filter fun z => decide (0<z∧z∣L.prod^8)
end NR.OddCover
namespace NR.OddCover
open Finset Real Size Prefix SmoothCenter Tower Balance
variable {n K p:ℕ} {P:List ℕ}
def firstTerms:List ℕ:=
 [1,2,3,4,5,6,8,9,10,12,15,
   16,18,20,24,25,27,30,32,36,40,45,
   48,50,54,60,64,72,75,80,81,90,96,
   100,108,120,125,128,135,144,150,160,162,180,
   192,200,216,225,240,243,250,256,270,288,300,
   320,324,360,375,384,400,405,432,450,480,486,
   500,512,540,576,600,625,640,648,675]
set_option maxRecDepth 6000 in
lemma first (w:Case n 8 [5,3]):False:=
 discard (V:=[2,3,5]) (E:=firstTerms) w (by decide +kernel)
lemma small (w:Bad n) (hs:primes (2*n)=∅∨primes (2*n)={3}∨
   primes (2*n)={5}∨primes (2*n)={7}):False:=by
 have hn:=w.gt
 have hc:(2*n^2).totient∣∑ r∈(4*n^2-1).divisors,r:=by
   change (2*n^2).totient∣sigma (4*n^2-1)
   rw[totient_identity hn,sigma_identity hn]
   exact w.cover
 obtain ⟨a,ha,he⟩:=split_center hn
 rcases hs with h|h
 · rw[h,prod_empty,mul_one] at he
   obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
   rw[pow_succ',Nat.mul_right_inj (by decide:(2:ℕ)≠0)] at he
   subst n
   exact w.comp (power_two_original hn hc)
 obtain ⟨p,hp,h₄⟩:∃ p:ℕ,primes (2*n)={p}∧(p=3∨p=5∨p=7):=by
   rcases h with h|h|h
   · exact ⟨_,h,.inl rfl⟩
   · exact ⟨_,h,.inr (.inl rfl)⟩
   · exact ⟨_,h,.inr (.inr rfl)⟩
 obtain ⟨h₁,h₂,h₃⟩:=Tower.prime (show p∈primes (2*n) by simp[hp])
 have hb:=h₁.factorization_pos_of_dvd (by omega:2*n≠0) h₃
 rw[hp,prod_singleton] at he
 rcases h₄ with rfl|rfl|rfl
 · exact w.comp (fermat_original hn ha hb he h₁ (by decide) ⟨1,rfl⟩ hc)
 · exact w.comp (fermat_original hn ha hb he h₁ (by decide) ⟨2,rfl⟩ hc)
 exact w.comp (seven_original hn ha hb he hc)
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {n q:ℕ} {R:List ℕ}
def fourthPrice (R:List ℕ) (q:ℕ):ℕ × ℕ:=
 if q=3 then (121,81) else limited [11,5] R [7] lastCaps q
lemma fourth_rate (w:Case n 8 [11,5]) (hr:Absences n R)
   (h:Rules [11,5] [2,5,11] R [7] lastCaps 11)
   (hq:q∈(side (2*n)).primeFactors):Limit n (fourthPrice R) q:=by
 by_cases he:q=3
 · subst q
   rw[Limit,last w]
   norm_num[rate,value,fourthPrice,block,sum_range_succ]
 simpa only[Limit,fourthPrice,if_neg he] using rules w lastSupport hr h hq
lemma force (w:Case n 8 [11,5]) (hr:Absences n R)
   (h:Rules [11,5] [2,5,11] R [7] lastCaps 11)
   (he:Checked 8 [2,5,11] lastTerms (fourthPrice R)):False:=
 cert w lastSupport he fun _ hq _ => fourth_rate w hr h hq
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma hit (w:Case n 8 [11,5]) (h:Rules [11,5] [2,5,11] [q] [7] lastCaps 11)
   (he:Checked 8 [2,5,11] lastTerms (fourthPrice [q])):divides (2*n) q:=by
 by_contra hh
 apply force w _ h he
 intro r hr hm
 have hv:=List.mem_singleton.mp hr
 subst r
 exact hh ((divides_iff (by have:=w.bad.gt;omega:0<2*n)).mpr
   (pfDvd hm))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma hits (w:Case n 8 [11,5]):
   divides (2*n) 7∧divides (2*n) 19∧divides (2*n) 31∧divides (2*n) 43∧
   (divides (2*n) 109∨divides (2*n) 127):=by
 refine ⟨hit w (by decide +kernel) (by decide +kernel),
   hit w (by decide +kernel) (by decide +kernel),
   hit w (by decide +kernel) (by decide +kernel),
   hit w (by decide +kernel) (by decide +kernel),?_⟩
 by_contra! h
 refine force (R:=[109,127]) w ?_ (by decide +kernel) (by decide +kernel)
 intro q hq hv
 have hd:=(divides_iff (by have:=w.bad.gt;omega:0<2*n)).mpr
   (pfDvd hv)
 simp at hq
 rcases hq with rfl|rfl
 · exact h.1 hd
 · exact h.2 hd
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {a b c m n q:ℕ}
def ninthTests (a b c:ℕ):Prop:=
 check 27 2 a b c∧check 19 2 a b c∧
 (check 109 12 a b c∨check 127 14 a b c)
instance (a b c:ℕ):Decidable (ninthTests a b c):=by unfold ninthTests;infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma ninthGrid:∀ a∈List.range 9,∀ b∈List.range 9,∀ c∈List.range 9,
   ninthTests a b c→ a=0∧b=0∧c=0:=by decide +kernel
lemma ninth (w:Case n 8 [11,5]) (he:2*n=2^a*5^b*11^c):
   9∣a∧9∣b∧9∣c:=by
 obtain ⟨_,h₁,_,_,h₄⟩:=hits w
 have ho:divides (2*n) 27:=by
   rw[divides_iff (by have:=w.bad.gt;omega:0<2*n)]
   exact ((by decide:(3:ℕ).Prime).pow_dvd_iff_le_factorization w.above.ne').mpr
     (show 3≤_ by rw[last w];decide)
 have hf:ninthTests (a%9) (b%9) (c%9):=by
   refine ⟨local_check (d:=1) he ho (by decide) (by decide) (by decide),
     local_check (d:=1) he h₁ (by decide) (by decide) (by decide),
     ?_⟩
   rcases h₄ with h|h
   · exact .inl (local_check (d:=6) he h (by decide) (by decide) (by decide))
   exact .inr (local_check (d:=7) he h (by decide) (by decide) (by decide))
 obtain ⟨ha,hb,hc⟩:=ninthGrid _ (List.mem_range.mpr (by omega)) _
   (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) hf
 exact ⟨Nat.dvd_of_mod_eq_zero ha,Nat.dvd_of_mod_eq_zero hb,Nat.dvd_of_mod_eq_zero hc⟩
lemma check_back {t d:ℕ} (he:m=2^(d*a)*5^(d*b)*11^(d*c))
   (hd:(2^(2*d))^t ≡ 1 [MOD q]) (hf:(5^(2*d))^t ≡ 1 [MOD q])
   (hl:(11^(2*d))^t ≡ 1 [MOD q]) (hh:check q (2*d) (a%t) (b%t) (c%t)):
   divides m q:=by
 have h:=((reduce (e:=a) hd).mul (reduce (e:=b) hf)).mul (reduce (e:=c) hl)
 unfold divides
 rw[he,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,
   show d*a*2=2*d*a by ring,show d*b*2=2*d*b by ring,show d*c*2=2*d*c by ring,
   pow_mul 2 (2*d) a,pow_mul 5 (2*d) b,pow_mul 11 (2*d) c]
 exact h.trans hh
end NR.OddCover
namespace NR.OddCover
open Finset Prefix
variable {n m a b c:ℕ}
lemma projected {q t:ℕ} (he:m=2^(9*a)*5^(9*b)*11^(9*c))
   (h:divides m q) (hd:(2^18)^t ≡ 1 [MOD q]) (hf:(5^18)^t ≡ 1 [MOD q])
   (hl:(11^18)^t ≡ 1 [MOD q]):check q 18 (a%t) (b%t) (c%t):=by
 have hh:=((reduce (e:=a) hd).mul (reduce (e:=b) hf)).mul (reduce (e:=c) hl)
 unfold divides at h
 rw[he,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,
   show 9*a*2=18*a by ring,show 9*b*2=18*b by ring,show 9*c*2=18*c by ring,
   pow_mul 2 18 a,pow_mul 5 18 b,pow_mul 11 18 c] at h
 exact hh.symm.trans h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma joint_grid:∀ a∈List.range 15,∀ b∈List.range 15,∀ c∈List.range 15,
   check 81 18 a b c→ check 31 18 a b c→ check 271 18 a b c:=by decide +kernel
lemma joint (he:m=2^(9*a)*5^(9*b)*11^(9*c))
   (h₁:divides m 81) (h₂:divides m 31):divides m 271:=by
 have hi:=projected (t:=15) he h₁ (by decide) (by decide) (by decide)
 have hj:=projected (t:=15) he h₂ (by decide) (by decide) (by decide)
 exact check_back (t:=15) he (by decide) (by decide) (by decide)
   (joint_grid _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))
     _ (List.mem_range.mpr (by omega)) hi hj)
set_option maxRecDepth 4096 in
lemma close_joint (w:Case n 8 [11,5]):False:=by
 have hn:=w.bad.gt
 obtain ⟨u,_,he⟩:=split_center hn
 rw[w.center] at he
 have he':2*n=2^u*5^((2*n).factorization 5)*11^((2*n).factorization 11):=by
   simp[prod_insert] at he
   rw[mul_assoc,mul_comm (5^_)]
   exact he
 obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩:=ninth w he'
 rw[ha,hb,hc] at he'
 have h₁:divides (2*n) 81:=by
   rw[divides_iff (by omega:0<2*n)]
   exact ((by decide:(3:ℕ).Prime).pow_dvd_iff_le_factorization w.above.ne').mpr
     (last w).ge
 have hd:=joint he' h₁ (hits w).2.2.1
 have hp:(271:ℕ).Prime:=by norm_num
 have hq:271∈(side (2*n)).primeFactors:=memPF.mpr
   ⟨hp,(divides_iff (by omega:0<2*n)).mp hd,w.above.ne'⟩
 obtain ⟨he,ha⟩:=admissible (e:=(side (2*n)).factorization 271) (H:=11)
   w.toData lastSupport hq rfl (by decide) (by decide) (by decide)
 have hv:∀ e∈List.range 11,¬Admits [2,5,11] 271 e:=by decide +kernel
 exact hv _ (List.mem_range.mpr he) ha
end NR.OddCover
namespace NR.OrderSum
open Finset Prefix Predecessors
variable {s t:Finset ℕ} {w:ℕ→ℝ} {x p d:ℕ}
noncomputable def wt (s:Finset ℕ) (w:ℕ→ℝ) (x:ℕ):=
 ∏ p∈s,(w p)^x.factorization p
lemma nonneg (hw:∀ p∈s,0≤w p) (x:ℕ):0≤wt s w x:=
 prod_nonneg fun p h => pow_nonneg (hw p h) _
lemma value (hs:∀ p∈s,0≤w p∧1≤(w p)^d*p)
   (hx:0<x) (ht:x.primeFactors ⊆ s):1≤(wt s w x)^d*x:=by
 have hh:(x:ℝ)=∏ p∈s,(p:ℝ)^x.factorization p:=by
   exact_mod_cast (Size.recover hx ht).symm
 rw[wt,hh,←prod_pow,←prod_mul_distrib]
 apply one_le_prod
 intro p hp
 rw[pow_right_comm,←mul_pow]
 exact one_le_pow₀ (hs p hp).2
end NR.OrderSum
namespace NR.OrderSum
open Finset Prefix Predecessors OddPower
variable {s t:Finset ℕ} {w:ℕ→ℝ} {q d x ℓ p:ℕ}
lemma compare (hd:0<d) (hq:2≤q) (hx:x≤block q d)
   {z:ℝ} (hz:0≤z) (hv:1≤z^d*x):(q:ℝ)⁻¹≤2*z:=by
 have h:(x:ℝ)≤(2*(q:ℝ))^d:=by
   exact_mod_cast (show x≤(2*q)^d by
     rw[mul_pow]
     have hh:=block_geometric_bound (by decide:2≤2) hq d
     exact le_trans (by omega:x≤2*q^d)
       (mulR _ (Nat.le_self_pow hd.ne' 2)))
 have hl:1≤2*z*(q:ℝ):=by
   by_contra! hlt
   have hu:=pow_lt_one₀ (by positivity) hlt hd.ne'
   rw[show 2*z*(q:ℝ)=z*(2*q) by ring,mul_pow] at hu
   exact hu.not_ge (hv.trans (mul_le_mul_of_nonneg_left h (pow_nonneg hz _)))
 rwa[inv_le_iff_one_le_mul₀ (by positivity)]
lemma parts (hl:ℓ.Prime) (ho:Odd ℓ) (hq:3≤q):
   part ℓ (block q (ℓ-1))∈({1,ℓ}:Finset ℕ)∧
   1<rest ℓ (block q (ℓ-1)):=by
 have hd:part ℓ (block q (ℓ-1))∣ℓ:=
   Lengths.diagonal hl ho (by omega:1<q) (Nat.ordProj_dvd _ _)
 have hh:=leDvd hl.pos hd
 refine ⟨?_,?_⟩
 · simpa using (Nat.dvd_prime hl).mp hd
 have hg:=square_lower hq hl.pos
 rw[←part_rest ℓ (block q (ℓ-1))] at hg
 by_contra! h
 have:=mulBoth hh h
 nlinarith[hl.one_lt]
def recipients (s:Finset ℕ) (ℓ:ℕ):=s.filter fun p => ℓ∣p-1
lemma supported (hl:ℓ.Prime) (hq:1<q)
   (hs:(block q (ℓ-1)).primeFactors ⊆ s):
   (rest ℓ (block q (ℓ-1))).primeFactors ⊆ recipients s ℓ:=by
 intro p hp
 have hpr:=pfPrime hp
 have hd:=pfDvd hp
 have hm:=hd.trans (rest_dvd _ _)
 refine mem_filter.mpr ⟨hs (memPF.mpr ⟨hpr,hm,(block_pos _ _).ne'⟩),?_⟩
 rcases Size.permitted hl hq hpr hm with h|h
 · subst p
   exact (ordND hl (block_pos _ _).ne' hd).elim
 exact h
end NR.OrderSum
namespace NR.OddCover
open Finset Prefix OddPower Predecessors
variable {n q p ℓ i d b k a:ℕ} {s:Finset ℕ}
lemma finite_geo {r:ℝ} (hr:0≤r) (ht:r<1)
   (s:Finset ℕ) (a:ℕ) (ha:∀ i∈s,a≤ i):
   (1-r) * ∑ i∈s,r^i≤r^a:=by
 induction s using Finset.strongInductionOn generalizing a with
 | _ s ih =>
   rcases s.eq_empty_or_nonempty with h|h
   · simp[h,pow_nonneg hr]
   let j:=s.min' h
   have hj:j∈s:=min'_mem _ _
   have hu:=ih (s.erase j) (erase_ssubset hj) (j+1) (fun i hi => by
     obtain ⟨h₁,h₂⟩:=mem_erase.mp hi
     have hh:j≤ i:=min'_le s i h₂
     omega)
   rw[←add_sum_erase _ _ hj]
   rw[pow_succ] at hu
   have hh:=pow_le_pow_of_le_one hr ht.le (ha _ hj)
   linarith
lemma high_rate {N B R:ℕ} (hd:0<d) (hR:1<R)
   (h₁:2*B^d≤p^N) (h₂:R^d≤(R-1)^d*p)
   (hq:2≤q) (hi:N≤ i) (h:p^i≤block q d):
   (B:ℝ)*(q:ℝ)⁻¹≤(((R:ℝ)-1)/R)^(i-N):=by
 let j:=i-N
 have hv:p^i≤2*q^d:=
   h.trans (by simpa using (block_geometric_bound (by decide:2≤2) hq d).le)
 rw[show i=N+j by unfold j;omega,pow_add] at hv
 have ha:=powL h₂ j
 rw[mul_pow] at ha
 have hu:(B*R^j)^d≤(q*(R-1)^j)^d:=by
   rw[mul_pow,mul_pow,pow_right_comm R,pow_right_comm (R-1)]
   apply Nat.le_of_mul_le_mul_left _ (by decide:0<2)
   calc
     _=2*B^d*(R^d)^j:=by ring
     _≤p^N*((((R-1)^d)^j)*p^j):=mulBoth h₁ ha
     _=p^N*p^j*((R-1)^d)^j:=by ring
     _≤2*q^d*((R-1)^d)^j:=mulR _ hv
     _=_:=by ring
 have h₃:(B:ℝ)*R^j≤q*((R:ℝ)-1)^j:=by
   rw[←castOne (R:=ℝ),←castSub hR.le]
   exact_mod_cast (Nat.pow_le_pow_iff_left hd.ne').mp hu
 rw[div_pow,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (q:ℝ)]
 exact h₃
lemma one_column {N B R:ℕ} (hd:0<d) (hR:1<R)
   (h₁:2*B^d≤p^N) (h₂:R^d≤(R-1)^d*p) (ha:0<a)
   (hs:∀ q∈s,2≤q∧∃ i:ℕ,N≤ i∧block q d=a*p^i):
   (B:ℝ)*(∑ q∈s,(q:ℝ)⁻¹)≤R:=by
 classical
 let r:=((R:ℝ)-1)/R
 choose! f hf using (fun q h => (hs q h).2)
 let g:=fun q => f q-N
 have hi:Set.InjOn g (s:Set ℕ):=by
   intro q hq u hu he
   obtain ⟨hq',heq⟩:=hf q hq
   obtain ⟨hu',heu⟩:=hf u hu
   unfold g at he
   have h:block q d=block u d:=by rw[heq,heu,show f q=f u by omega]
   exact le_antisymm (le_of_not_gt fun hn => (block_mono hd hn).ne h.symm)
     (le_of_not_gt fun hn => (block_mono hd hn).ne h)
 have hR':1<(R:ℝ):=by exact_mod_cast hR
 have hr:0≤r:=div_nonneg (by linarith) (by positivity)
 have ht:r<1:=(div_lt_one (by positivity:(0:ℝ)<R)).mpr (by linarith)
 have hge:=finite_geo hr ht (s.image g) 0 (fun _ _ => nonnegN _)
 rw[sum_image hi,pow_zero] at hge
 have hx:R*(1-r)=1:=by unfold r;field_simp;ring
 rw[mul_sum]
 refine (sum_le_sum (g:=fun q => r^(g q)) ?_).trans ?_
 · intro q hq
   apply high_rate hd hR h₁ h₂ (hs q hq).1 (hf q hq).1
   rw[(hf q hq).2]
   exact leMulL _ ha
 have hl:=mul_le_mul_of_nonneg_left hge (castPos (α:=ℝ) R)
 rwa[←mul_assoc,hx,one_mul,mul_one] at hl
end NR.OddCover
namespace NR.OddCover
open Finset Prefix Predecessors OddPower
variable {n K q p ℓ i d a N B R C:ℕ} {V P:List ℕ} {s:Finset ℕ}
lemma order (w:Data n K P) (v:Support K P V) (h:q∈leaks n V):
   ∃ l:ℕ,l.Prime∧Odd l∧
     (block q (l-1)).primeFactors ⊆ V.toFinset∧
     (rest l (block q (l-1))).primeFactors ⊆ OrderSum.recipients V.toFinset l∧
     1<rest l (block q (l-1))∧part l (block q (l-1))∈({1,l}:Finset ℕ):=by
 obtain ⟨hq,ht⟩:=mem_filter.mp h
 let e:=(side (2*n)).factorization q
 have he:¬Odd e:=fun ho => ht (w.supported_succ v hq (.inl ho))
 have hf:=(pfPrime hq).factorization_pos_of_dvd w.above.ne'
   (pfDvd hq)
 change 0<e at hf
 obtain ⟨l,hl,hd⟩:=Nat.exists_prime_and_dvd (by omega:e+1≠1)
 have ho:Odd l:=by
   apply hl.odd_of_ne_two
   intro h
   rw[h] at hd
   rw[oddMod] at he
   omega
 have hu:=Data.base hq
 have hs:(block q (l-1)).primeFactors ⊆ V.toFinset:=by
   intro u h
   have hv:=(Size.prime_block (by omega:1<q) hl hd).trans (w.block_mem hq)
   exact List.mem_toFinset.mpr (w.paid v (pfPrime h)
     ((pfDvd h).trans hv))
 obtain ⟨ht,hh⟩:=OrderSum.parts hl ho hu.1
 exact ⟨l,hl,ho,hs,OrderSum.supported hl (by omega) hs,hh,ht⟩
def sends (V:List ℕ) (l p:ℕ):Prop:=
 ∀ u∈V,l∣u-1→ u=p
instance (V:List ℕ) (l p:ℕ):Decidable (sends V l p):=by unfold sends;infer_instance
lemma column (hs:sends V ℓ p)
   (hr:(rest ℓ (block q (ℓ-1))).primeFactors ⊆ OrderSum.recipients V.toFinset ℓ)
   (hh:1<rest ℓ (block q (ℓ-1))) (ha:part ℓ (block q (ℓ-1))=a):
   ∃ i:ℕ,0< i∧block q (ℓ-1)=a*p^i:=by
 let X:=rest ℓ (block q (ℓ-1))
 have hv:X.primeFactors ⊆ ({p}:Finset ℕ):=by
   intro u h
   obtain ⟨hu,hd⟩:=mem_filter.mp (hr h)
   exact mem_singleton.mpr (hs u (List.mem_toFinset.mp hu) hd)
 have h₁:X=p^X.factorization p:=by
   simpa using (Size.recover (by unfold X;omega:0<X) hv).symm
 have h₂:0<X.factorization p:=by
   by_contra! h
   rw[show X.factorization p=0 by omega,pow_zero] at h₁
   exact hh.ne h₁.symm
 refine ⟨_,h₂,?_⟩
 exact (part_rest ℓ _).symm.trans (congrArg₂ (· * ·) ha h₁)
def bracket (V:List ℕ) (d U q:ℕ):Prop:=
 1<q∧series q d≤U∧U< series (q+1) d∧
   (series q d=U→ q%2=0∨q+1∣V.prod^16)
instance (V:List ℕ) (d U q:ℕ):Decidable (bracket V d U q):=by
 unfold bracket;infer_instance
lemma from_bracket (h:q∈leaks n V) (v:Support K P V)
   (hd:0<d) {U r:ℕ} (hb:bracket V d U r) (he:block q d=U):False:=by
 obtain ⟨hq,hv⟩:=mem_filter.mp h
 obtain ⟨hr,h₁,h₂,h₃⟩:=hb
 rw[series_eq hr] at h₁ h₃
 rw[series_eq (by omega:1<r+1)] at h₂
 have hl:q=r:=by
   rcases lt_trichotomy q r with hu|hu|hu
   · have:=block_mono hd hu;omega
   · exact hu
   rcases (show r+1≤q from hu).eq_or_lt with hh|hh
   · rw[hh] at h₂;omega
   have:=block_mono hd hh;omega
 subst r
 rcases h₃ he with hh|hh
 · have:=oddMod.mp (Cross.odd_side hq);omega
 apply hv
 intro u h
 have hu:=pfPrime h
 exact List.mem_toFinset.mpr (supported v hu
   (hu.dvd_of_dvd_pow ((pfDvd h).trans hh)))
end NR.OddCover
namespace NR.OddCover
open Finset Prefix Predecessors OddPower
variable {n K q p ℓ i d a N B R C:ℕ} {V P:List ℕ} {s:Finset ℕ}
def closeAt (V:List ℕ) (d U q:ℕ):=U< series 3 d∨bracket V d U q
instance (V:List ℕ) (d U q:ℕ):Decidable (closeAt V d U q):=by
 unfold closeAt;infer_instance
def initialExponents (V:List ℕ) (l p a N:ℕ) (bounds:List ℕ):=
 ∀ i∈List.range N,0< i→ closeAt V (l-1) (a*p^i) (bounds[i-1]?.getD 0)
instance (V:List ℕ) (l p a N:ℕ) (bounds:List ℕ):
   Decidable (initialExponents V l p a N bounds):=by unfold initialExponents;infer_instance
lemma step (v:Support K P V) (h:q∈leaks n V) (hl:1<ℓ)
   {L:List ℕ} (hc:initialExponents V ℓ p a N L)
   (hi:0< i) (he:block q (ℓ-1)=a*p^i):N≤ i:=by
 by_contra! hN
 rcases hc i (List.mem_range.mpr hN) hi with hh|hh
 · rw[series_eq (by decide:1<3)] at hh
   have hv:=(Data.base (mem_filter.mp h).1).1
   rcases hv.eq_or_lt with ht|ht
   · subst q;omega
   have:=block_mono (by omega:0<ℓ-1) ht
   omega
 exact from_bracket h v (by omega) hh he
def Checks (V:List ℕ) (l p N B R:ℕ) (A C:List ℕ):=
 1<l∧1<R∧2*B^(l-1)≤p^N∧R^(l-1)≤(R-1)^(l-1)*p∧
   sends V l p∧initialExponents V l p 1 N A∧initialExponents V l p l N C
instance (V:List ℕ) (l p N B R:ℕ) (A C:List ℕ):
   Decidable (Checks V l p N B R A C):=by unfold Checks;infer_instance
def singles (V:List ℕ) (l q:ℕ):=
 (rest l (block q (l-1))).primeFactors ⊆ OrderSum.recipients V.toFinset l∧
 1<rest l (block q (l-1))∧part l (block q (l-1))∈({1,l}:Finset ℕ)
lemma tail_order {A C:List ℕ} (v:Support K P V)
   (hc:Checks V ℓ p N B R A C)
   (hs:∀ q∈s,q∈leaks n V∧singles V ℓ q):
   (B:ℝ)*(∑ q∈s,(q:ℝ)⁻¹)≤2*R:=by
 obtain ⟨hl,hR,h₁,h₂,hp,ha,hc⟩:=hc
 let f:=fun q => part ℓ (block q (ℓ-1))
 have hm:∀ q∈s,f q∈({1,ℓ}:Finset ℕ):=fun q h => (hs q h).2.2.2
 rw[←sum_fiberwise_of_maps_to hm (fun q => (q:ℝ)⁻¹),mul_sum]
 have hh (a:ℕ) (hv:a∈({1,ℓ}:Finset ℕ)):
     (B:ℝ)*(∑ q∈s.filter (fun q => f q=a),(q:ℝ)⁻¹)≤R:=by
   simp only[mem_insert,mem_singleton] at hv
   apply one_column (by omega:0<ℓ-1) hR h₁ h₂ (by omega:0<a)
   intro q hq
   obtain ⟨h,he⟩:=mem_filter.mp hq
   obtain ⟨ht,hs,hh,_⟩:=hs q h
   obtain ⟨i,hi,hx⟩:=column hp hs hh he
   refine ⟨(pfPrime (mem_filter.mp ht).1).two_le,i,?_,hx⟩
   rcases hv with rfl|rfl
   · exact step v ht hl ha hi hx
   exact step v ht hl hc hi hx
 refine (sum_le_sum hh).trans ?_
 rw[sum_pair hl.ne,two_mul]
end NR.OddCover
namespace NR.OddCover
open Finset Prefix OddPower
variable {n K p q ℓ N B R:ℕ} {V P A C L:List ℕ}
def Covers (V L:List ℕ):=
 ∀ u∈V,∀ l∈List.range u,prN l→ l%2=1→ l∣u-1→ l∈L
instance (V L:List ℕ):Decidable (Covers V L):=by unfold Covers;infer_instance
lemma cover_order (w:Data n K P) (v:Support K P V) (h:q∈leaks n V)
   (hu:Covers V L):∃ l∈L,singles V l q:=by
 obtain ⟨l,hl,ho,_,hr,hh,ht⟩:=order w v h
 obtain ⟨u,hm⟩:=Nat.nonempty_primeFactors.mpr hh
 obtain ⟨hv,hd⟩:=mem_filter.mp (hr hm)
 have hl':=(pfPrime hm).one_lt
 have:=leDvd (by omega) hd
 exact ⟨l,hu u (List.mem_toFinset.mp hv) l (List.mem_range.mpr (by omega))
   hl (oddMod.mp ho) hd,hr,hh,ht⟩
lemma with_tail (w:Data n K P)
   (hv:∀ p∈V,p=2∨p∈P∨p∣K)
   (ht:(∑ q∈leaks n V,(q:ℝ)⁻¹)≤1/100000):Case n K P:=by
 refine ⟨w,?_⟩
 intro U u
 have hh:leaks n U ⊆ leaks n V:=by
   intro q h
   obtain ⟨hq,hn⟩:=mem_filter.mp h
   refine mem_filter.mpr ⟨hq,?_⟩
   intro hs
   apply hn
   intro p hp
   have hx:=hs hp
   apply List.mem_toFinset.mpr
   rcases hv p (List.mem_toFinset.mp hx) with rfl|hm|hd
   · exact u.two
   · exact u.center p hm
   have hu:=pfPrime hp
   exact supported u hu (hu.dvd_of_dvd_pow (hd.trans u.fits))
 exact (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)).trans ht
lemma no_order (w:Data n K P) (v:Support K P V) (hc:Covers V [])
   (hv:∀ p∈V,p=2∨p∈P∨p∣K):Case n K P:=by
 apply with_tail w hv
 have hh:leaks n V=∅:=by
   apply eq_empty_iff_forall_notMem.mpr
   intro q hq
   obtain ⟨l,h,_⟩:=cover_order w v hq hc
   simp at h
 rw[hh,sum_empty];norm_num
lemma one_order (w:Data n K P) (v:Support K P V) (hc:Covers V [ℓ])
   (hv:∀ p∈V,p=2∨p∈P∨p∣K) (ht:Checks V ℓ p N B R A C)
   (hb:200000*R=B):Case n K P:=by
 apply with_tail w hv
 have hh:=tail_order (s:=leaks n V) v ht (n:=n) fun q hq => by
   obtain ⟨l,h,hh⟩:=cover_order w v hq hc
   rw[List.mem_singleton.mp h] at hh
   exact ⟨hq,hh⟩
 have hr:0<(R:ℝ):=by exact_mod_cast (by have:=ht.2.1;omega:0<R)
 rw[←hb,castMul,castN] at hh
 apply le_of_mul_le_mul_left _ hr
 linarith only[hh]
end NR.OddCover
namespace NR.OddCover
open Finset Prefix Tower Balance Deficit Routes Cut SquareGap
variable {n K:ℕ}
set_option maxRecDepth 5000 in
lemma eight35 (w:Data n 8 [5,3]):False:=
 first (no_order (V:=[2,3,5]) w (by decide) (by decide +kernel) (by decide))
set_option maxRecDepth 5000 in
lemma geo7:Checks [2,3,7] 3 7 14 400000 2
   [0,6,18,48,129,342,906,2400,6351,16806,
   44466,117648,311269]
   [4,11,31,84,224,593,1571,4158,11002,29110,
   77018,203773,539134]:=by decide +kernel
set_option maxRecDepth 5000 in
lemma eight3_7 (w:Data n 8 [7,3]):False:=
 cap3_7 (one_order w (by decide) (by decide +kernel) (by decide) geo7 (by decide))
set_option maxRecDepth 5000 in
lemma geo13:Checks [2,3,13] 3 13 11 400000 2
   [3,12,46,168,608,2196,7920,28560,102977,371292]
   [5,22,80,292,1054,3804,13719,49468,178362,643097]:=by decide +kernel
set_option maxRecDepth 5000 in
lemma eight3_13 (w:Data n 8 [13,3]):False:=
 cap3_13 (one_order w (by decide) (by decide +kernel) (by decide) geo13 (by decide))
set_option maxRecDepth 5000 in
lemma geo11:Checks [2,5,11] 5 11 23 600000 3
   [0,3,5,10,19,36,66,120,220,401,
   730,1330,2423,4414,8039,14640,26663,48558,88432,161050,
   293299,534145]
   [0,4,8,16,29,54,99,180,329,599,
   1092,1990,3624,6600,12021,21893,39871,72611,132238,240827,
   438585,798733]:=by decide +kernel
set_option maxRecDepth 5000 in
lemma eight5_11 (w:Data n 8 [11,5]):False:=
 close_joint (one_order w (by decide) (by decide +kernel) (by decide) geo11 (by decide))
end NR.OddCover
namespace NR.OddCover
open Finset Prefix SmoothCenter Tower Balance Deficit Routes Cut SquareGap
variable {n K:ℕ} {P:List ℕ}
lemma lift_row {t:ℕ} (w:Bad n) (hK:sigma (2*n-1)*sigma (2*n+1)=n*n*K)
   (hb:K<2^(t+1)):
   4<K∧2∣K∧∃ J L,(J,L)∈SquareGap.restore t K 2 []∧Data n K L:=by
 let P:=primes (2*n)
 have hn:=w.gt
 have hc:0<P.card:=by
   by_contra! h
   exact small w (.inl (card_eq_zero.mp (by change P.card=0;omega)))
 obtain ⟨v,_⟩:=Multiplicity.setup w (by decide:0<1) (Nat.coprime_one_left K)
   (show 1*(sigma (2*n-1)*sigma (2*n+1))=n*n*K by simpa using hK)
 have hl:4<K:=v.lower
 have hv:2^P.card∣K:=v.twos
 have ht:P.card≤t:=by
   by_contra! h
   exact hb.not_ge ((powR (by decide:0<2) h).trans
     (leDvd (by omega:0<K) hv))
 have hf:Feasible P K:=⟨v.primes,by simpa[P] using v.back⟩
 obtain ⟨J,hj⟩:=hf.2
 obtain ⟨L,hL,hm⟩:=SquareGap.complete (l:=[]) hf (by omega)
   (lo:=2) (fun p h => (hf.1 p h).2) ht hj
 have h₁:primes (2*n)=L.toFinset:=by simpa[P] using hL.symm
 have h₂:sigma (side (2*n))=n*n*K:=by
   rw[side,show (2*n)^2=4*n^2 by ring,sigma_identity hn,hK]
 exact ⟨hl,dvd_trans (dvd_pow_self 2 hc.ne') hv,J,L,hm,⟨w,by omega,h₁,h₂⟩⟩
lemma geo19:Checks [2,3,19] 3 19 9 400000 2
   [3,18,82,360,1573,6858,29897,130320]
   [7,32,142,624,2724,11879,51783,225722]:=by decide +kernel
lemma low (w:Bad n) (hK:sigma (2*n-1)*sigma (2*n+1)=n*n*K) (hk:K≤15):
   False:=by
 obtain ⟨hl,he,J,L,hL,h⟩:=lift_row (t:=3) w hK (by omega)
 have hs:∀ k∈List.range 16,4<k→2∣k→∀ u∈SquareGap.restore 3 k 2 [],
     u.2=[]∨u.2=[3]∨u.2=[5]∨u.2=[7]∨
     (k=8∧(u.2=[5,3]∨u.2=[7,3]∨u.2=[13,3]∨u.2=[11,5]))∨
     (k=10∧u.2=[11])∨(k=12∧(u.2=[7,3]∨u.2=[19,3]∨u.2=[13])):=by decide +kernel
 have hb:=hs K (List.mem_range.mpr (by omega)) hl he _ hL
 change L=[]∨L=[3]∨L=[5]∨L=[7]∨(K=8∧
   (L=[5,3]∨L=[7,3]∨L=[13,3]∨L=[11,5]))∨(K=10∧L=[11])∨
     (K=12∧(L=[7,3]∨L=[19,3]∨L=[13])) at hb
 have hv:=h.center
 rcases hb with h'|h'|h'|h'|⟨rfl,h'⟩|⟨rfl,rfl⟩|⟨rfl,h'⟩
 · exact small w (.inl (by simpa[h'] using hv))
 · exact small w (.inr (.inl (by simpa[h'] using hv)))
 · exact small w (.inr (.inr (.inl (by simpa[h'] using hv))))
 · exact small w (.inr (.inr (.inr (by simpa[h'] using hv))))
 · rcases h' with rfl|rfl|rfl|rfl
   · exact eight35 h
   · exact eight3_7 h
   · exact eight3_13 h
   exact eight5_11 h
 · exact discard (V:=[2,5,11]) (E:=initial [2,5,11])
     (one_order h (by decide) (by decide +kernel) (by decide) geo11 (by decide))
     (by decide +kernel)
 rcases h' with rfl|rfl|rfl
 · exact discard (V:=[2,3,7]) (E:=initial [2,3,7])
     (one_order h (by decide) (by decide +kernel) (by decide) geo7 (by decide))
     (by decide +kernel)
 · exact discard (V:=[2,3,19]) (E:=initial [2,3,19])
     (one_order h (by decide) (by decide +kernel) (by decide) geo19 (by decide))
     (by decide +kernel)
 exact cap13 (one_order h (by decide) (by decide +kernel) (by decide) geo13 (by decide))
end NR.OddCover
namespace NR.OddCover
open Finset
variable {x y:ℝ} {a b:ℕ}
noncomputable def term (x y:ℝ) (e:ℕ × ℕ):=x^e.1*y^e.2
lemma rectangle (x y:ℝ):
   (∑ e∈range a ×ˢ range b,term x y e) =
   (∑ i∈range a,x^i)*(∑ j∈range b,y^j):=by
 rw[sum_product,sum_mul]
 simp only[term,mul_sum]
lemma outside_box (hx:0≤x) (hx':x<1) (hy:0≤y) (hy':y<1)
   (s:Finset (ℕ × ℕ)) (hs:∀ e∈s,a≤e.1∨b≤e.2):
   (∑ e∈s,term x y e)≤1/(1-x)/(1-y) -
     (∑ i∈range a,x^i)*(∑ j∈range b,y^j):=by
 let T:=range a ×ˢ range b
 let U:=s∪T
 let A:=U.image Prod.fst
 let B:=U.image Prod.snd
 have hu:U ⊆ A ×ˢ B:=fun e h => mem_product.mpr
   ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
 have hd:Disjoint s T:=by
   apply disjoint_left.mpr
   intro e h ht
   obtain ⟨h₁,h₂⟩:=mem_product.mp ht
   exact (hs _ h).elim (mem_range.mp h₁).not_ge (mem_range.mp h₂).not_ge
 rw[le_sub_iff_add_le,←rectangle,←sum_union hd]
 apply (sum_le_sum_of_subset_of_nonneg (f:=term x y) hu fun _ _ _ =>
   mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)).trans
 have hg {r:ℝ} (hr:0≤r) (hr':r<1) (E:Finset ℕ):
     ∑ i∈E,r^i≤1/(1-r):=by
   rw[le_div_iff₀ (by linarith),mul_comm]
   simpa using finite_geo hr hr' E 0 (fun _ _ => nonnegN _)
 rw[sum_product]
 simp only[term,←mul_sum,←sum_mul]
 rw[div_eq_mul_one_div (1/(1-x)) (1-y)]
 exact mul_le_mul (hg hx hx' A) (hg hy hy' B)
   (sum_nonneg fun _ _ => pow_nonneg hy _) (by have:=sub_pos.mpr hx';positivity)
lemma box73 (s:Finset (ℕ × ℕ)) (hs:∀ e∈s,7≤e.1∨3≤e.2):
   ∑ e∈s,term (1/2) (1/6) e≤3/100:=by
 refine (outside_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) s hs).trans ?_
 norm_num[sum_range_succ]
end NR.OddCover
namespace NR.OddCover
open Finset Predecessors OddPower
variable {n p a q i j r:ℕ} {s:Finset ℕ} {V:List ℕ}
def pairTest (p r:ℕ):Prop:=
 4≤p∧p≠43∧13≤r∧∀ a∈[1,3],∀ i∈List.range 7,∀ j∈List.range 3,
   let u:=a*(p^i*43^j)
   let x:=Nat.sqrt u
   3≤x→ x%2=1→ x^2+(x+1)=u→ x=r
instance (p r:ℕ):Decidable (pairTest p r):=by unfold pairTest;infer_instance
lemma test7:pairTest 7 79:=by decide +kernel
lemma test61:pairTest 61 13:=by decide +kernel
lemma escape (ht:pairTest p r) (ha:a∈({1,3}:Finset ℕ)) (hq:3≤q) (ho:Odd q)
   (hne:q≠r) (he:block q 2=a*(p^i*43^j)):7≤ i∨3≤j:=by
 by_contra! h
 have hu:=ht.2.2.2 a (by simpa using ha) i (List.mem_range.mpr h.1)
   j (List.mem_range.mpr h.2)
 have hv:q^2+(q+1)=a*(p^i*43^j):=by
   rw[←he]
   norm_num[block,sum_range_succ]
   ring
 have hx:Nat.sqrt (a*(p^i*43^j))=q:=by
   rw[←hv,Nat.sqrt_add_eq' q (by omega:q+1≤q+q)]
 dsimp only at hu
 rw[hx] at hu
 exact hne (hu hq (oddMod.mp ho) hv)
lemma two_prices (hp:4≤p) (ha:0<a) (hq:3≤q)
   (he:block q 2=a*(p^i*43^j)):(q:ℝ)⁻¹≤2*term (1/2) (1/6) (i,j):=by
 apply OrderSum.compare (by decide:0<2) (by omega:2≤q)
   (show p^i*43^j≤block q 2 by rw[he];exact leMulL _ ha)
   (by unfold term;positivity)
 simp only[term,mul_pow,castMul,castPow,castN]
 rw[mul_mul_mul_comm,pow_right_comm,pow_right_comm (1/6:ℝ),←mul_pow,←mul_pow]
 have hh:(4:ℝ)≤p:=by exact_mod_cast hp
 exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num))
lemma pair_cost (ht:pairTest p r) (ha:a∈({1,3}:Finset ℕ))
   (hs:∀ q∈s,3≤q∧Odd q∧q≠r∧∃ i j:ℕ,block q 2=a*(p^i*43^j)):
   ∑ q∈s,(q:ℝ)⁻¹≤6/100:=by
 choose! f g h using fun q h => (hs q h).2.2.2
 let u:=fun q => (f q,g q)
 have hi:Set.InjOn u (s:Set ℕ):=by
   intro q hq x hx he
   have hh:block q 2=block x 2:=by
     rw[h q hq,h x hx,show f q=f x from congrArg Prod.fst he,
       show g q=g x from congrArg Prod.snd he]
   exact le_antisymm (le_of_not_gt fun hn => (block_mono (by decide:0<2) hn).ne hh.symm)
     (le_of_not_gt fun hn => (block_mono (by decide:0<2) hn).ne hh)
 have hv:=box73 (s.image u) (by
   intro e he
   obtain ⟨q,hq,rfl⟩:=mem_image.mp he
   obtain ⟨h₁,h₂,h₃,_⟩:=hs q hq
   exact escape ht ha h₁ h₂ h₃ (h q hq))
 rw[sum_image hi] at hv
 have ha':0<a:=by simp at ha;omega
 have hb:=sum_le_sum (s:=s) (fun q hq => two_prices ht.1 ha' (hs q hq).1 (h q hq))
 rw[←mul_sum] at hb
 exact hb.trans (by change 2*(∑ q∈s,term (1/2) (1/6) (u q))≤6/100;linarith)
end NR.OddCover
namespace NR.OddCover
open Finset Predecessors OddPower
variable {n p a q i j r K l L:ℕ} {s:Finset ℕ} {V P:List ℕ}
def sendsPair (V:List ℕ) (p:ℕ):=∀ u∈V,3∣u-1→ u=p∨u=43
instance (V:List ℕ) (p:ℕ):Decidable (sendsPair V p):=by unfold sendsPair;infer_instance
lemma two_outputs (hp:p≠43) (h:sendsPair V p) (hs:singles V 3 q)
   (ha:part 3 (block q 2)=a):∃ i j:ℕ,block q 2=a*(p^i*43^j):=by
 let X:=rest 3 (block q 2)
 have hv:X.primeFactors ⊆ ({p,43}:Finset ℕ):=by
   intro u hu
   obtain ⟨hh,hd⟩:=mem_filter.mp (hs.1 hu)
   simpa using h _ (List.mem_toFinset.mp hh) hd
 have hl:1<X:=hs.2.1
 have hx:X=p^X.factorization p*43^X.factorization 43:=by
   simpa[prod_insert,hp] using (Size.recover (by omega:0<X) hv).symm
 exact ⟨_,_,(part_rest 3 _).symm.trans (congrArg₂ (· * ·) ha hx)⟩
def Cost {n:ℕ} (V:List ℕ) (l L:ℕ):Prop:=
 ∀ (s:Finset ℕ),(∀ q∈s,q∈leaks n V∧singles V l q)→
   100*(∑ q∈s,(q:ℝ)⁻¹)≤L
lemma shared (ht:pairTest p r) (h:sendsPair V p):Cost (n:=n) V 3 20:=by
 intro s hs
 let f:=fun q => part 3 (block q 2)
 have hm:∀ q∈s.erase r,f q∈({1,3}:Finset ℕ):=
   fun q h => (hs q (mem_erase.mp h).2).2.2.2
 have hv:∑ q∈s.erase r,(q:ℝ)⁻¹≤12/100:=by
   rw[←sum_fiberwise_of_maps_to hm (fun q => (q:ℝ)⁻¹)]
   refine (sum_le_sum (g:=fun _ => (6:ℝ)/100) ?_).trans (by norm_num[sum_pair])
   intro a ha
   apply pair_cost ht ha
   intro q hq
   obtain ⟨h₁,h₂⟩:=mem_filter.mp hq
   obtain ⟨hne,hq⟩:=mem_erase.mp h₁
   obtain ⟨hl,hu⟩:=hs q hq
   obtain ⟨hg,ho⟩:=Data.base (mem_filter.mp hl).1
   exact ⟨hg,ho,hne,two_outputs ht.2.1 h hu h₂⟩
 by_cases hr:r∈s
 · have hx:(13:ℝ)≤r:=by exact_mod_cast ht.2.2.1
   have hh:(r:ℝ)⁻¹≤1/13:=by rw[←one_div];gcongr
   rw[←add_sum_erase _ _ hr]
   norm_num
   linarith
 rw[erase_eq_of_notMem hr] at hv
 norm_num
 linarith
lemma ordinary {N B R:ℕ} {A C:List ℕ} (v:Support K P V)
   (h:Checks V l p N B R A C) (hb:200*R=B):Cost (n:=n) V l 1:=by
 intro s hs
 have hr:0<(R:ℝ):=by exact_mod_cast (by have:=h.2.1;omega:0<R)
 have hh:=tail_order v h hs
 rw[←hb,castMul,castN] at hh
 apply le_of_mul_le_mul_left _ hr
 norm_num
 linarith only[hh]
end NR.OddCover
namespace NR.OddCover
open Finset
variable {n K:ℕ} {P V:List ℕ} {s:Finset ℕ}
structure Entry where
 l:ℕ
 p:ℕ
 N:ℕ
 R:ℕ
 A:List ℕ
 C:List ℕ
namespace Entry
def paired (e:Entry) (V:List ℕ):=
 e.l=3∧(e.p=61∨(e.p=7∧43∈V))
instance (e:Entry) (V:List ℕ):Decidable (e.paired V):=by
 unfold paired;infer_instance
def fee (V:List ℕ) (e:Entry):=if e.paired V then 20 else 1
def ok (V:List ℕ) (e:Entry):=
 if e.paired V then sendsPair V e.p
 else Checks V e.l e.p e.N (200*e.R) e.R e.A e.C
instance (V:List ℕ) (e:Entry):Decidable (e.ok V):=by
 unfold ok;split <;> infer_instance
lemma cost_of (e:Entry) (v:Support K P V) (h:e.ok V):
   Cost (n:=n) V e.l (e.fee V):=by
 unfold fee ok at *
 split at h
 · rename_i hu
   rw[if_pos hu,hu.1]
   rcases hu.2 with h₁|⟨h₁,_⟩
   · rw[h₁] at h;exact shared test61 h
   rw[h₁] at h;exact shared test7 h
 rename_i hu
 rw[if_neg hu]
 exact ordinary v h rfl
end Entry
def bill (V:List ℕ) (L:List Entry):=(L.map (Entry.fee V)).sum
lemma collect (v:Support K P V) (L:List Entry) (ho:∀ e∈L,Entry.ok V e)
   (hs:∀ q∈s,q∈leaks n V∧∃ l∈L.map Entry.l,singles V l q):
   100*(∑ q∈s,(q:ℝ)⁻¹)≤bill V L:=by
 classical
 induction L generalizing s with
 | nil =>
   have he:s=∅:=eq_empty_iff_forall_notMem.mpr fun q h => by
     have:=(hs q h).2
     simp at this
   simp[he,bill]
 | cons e L ih =>
   have hu:=e.cost_of (n:=n) v (ho e (by simp)) (s.filter (singles V e.l))
     fun q h => ⟨(hs q (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
   have ht:=ih (fun a ha => ho a (List.mem_cons_of_mem _ ha))
     (s:=s.filter (fun q => ¬ singles V e.l q)) (by
       intro q h
       obtain ⟨hh,he⟩:=mem_filter.mp h
       obtain ⟨hl,l,hm,h₁⟩:=hs q hh
       simp only[List.map_cons,List.mem_cons] at hm
       exact ⟨hl,l,hm.resolve_left (fun h => he (h ▸ h₁)),h₁⟩)
   rw[←sum_filter_add_sum_filter_not s (singles V e.l),mul_add]
   simpa only[bill,List.map_cons,List.sum_cons,Nat.cast_add] using add_le_add hu ht
def Budgeted (K:ℕ) (P V:List ℕ) (L:List Entry):=
 Support K P V∧Covers V (L.map Entry.l)∧(∀ e∈L,Entry.ok V e)∧
   bill V L≤100∧CheckedAt (30000*(100-bill V L)) K V (initial V) (upper P [])
instance (K:ℕ) (P V:List ℕ) (L:List Entry):Decidable (Budgeted K P V L):=by
 unfold Budgeted;infer_instance
lemma within {L:List Entry} (w:Data n K P) (h:Budgeted K P V L):False:=by
 obtain ⟨v,hc,ho,hb,hk⟩:=h
 have hh:=collect (n:=n) v L ho (s:=leaks n V) fun q hq =>
   ⟨hq,cover_order w v hq hc⟩
 refine certAt w v hk ?_ (fun _ h _ => basic w (by simp[Absences]) h)
 rw[castMul,castSub hb]
 norm_num
 linarith only[hh]
end NR.OddCover
namespace NR.OddCover
open SquareGap
def schedule:List Entry:=[
 ⟨3,7,7,2,
   [0,6,18,48,129,342],
   [4,11,31,84,224,593]⟩,
 ⟨3,13,5,2,
   [3,12,46,168],
   [5,22,80,292]⟩,
 ⟨3,19,5,2,
   [3,18,82,360],
   [7,32,142,624]⟩,
 ⟨3,31,4,2,
   [5,30,172],
   [9,53,298]⟩,
 ⟨3,37,4,2,
   [5,36,224],
   [10,63,389]⟩,
 ⟨3,61,0,0,[],[]⟩,
 ⟨3,67,4,2,
   [7,66,547],
   [13,115,949]⟩,
 ⟨5,11,11,3,
   [0,3,5,10,19,36,66,120,220,401],
   [0,4,8,16,29,54,99,180,329,599]⟩,
 ⟨5,31,8,2,
   [0,5,12,30,72,172,407],
   [3,8,19,46,109,257,608]⟩,
 ⟨5,41,7,2,
   [0,6,15,40,103,262],
   [3,9,23,61,154,392]⟩,
 ⟨5,61,6,2,
   [0,7,21,60,170],
   [3,11,32,90,254]⟩,
 ⟨5,71,6,2,
   [0,8,24,70,205],
   [4,12,36,105,307]⟩,
 ⟨7,29,12,3,
   [0,0,5,9,16,28,50,88,156,273,479],
   [0,4,7,12,22,39,70,123,215,378,663]⟩,
 ⟨7,43,11,3,
   [0,3,6,12,22,42,80,150,281,527],
   [0,4,8,16,31,59,111,208,389,729]⟩,
 ⟨7,71,9,2,
   [0,3,8,16,34,70,144,293],
   [0,5,11,23,48,98,199,406]⟩,
 ⟨11,23,22,4,
   [0,0,0,3,4,6,8,12,16,22,31,42,58,80,110,150,
    206,282,386,528,723],
   [0,0,3,4,5,8,11,15,21,29,39,54,74,102,140,191,
    262,359,491,672,919]⟩,
 ⟨11,67,16,3,
   [0,0,3,5,8,12,18,28,43,66,101,155,236,360,548],
   [0,0,4,6,10,15,24,36,55,85,129,197,300,457,696]⟩,
 ⟨13,53,21,4,
   [0,0,0,3,5,7,10,14,19,27,37,52,73,102,142,198,
    277,385,537,747],
   [0,0,3,4,6,8,12,17,24,33,47,65,91,127,176,246,
    343,477,665,925]⟩,
 ⟨23,47,42,7,
   [0,0,0,0,0,0,3,4,4,5,6,8,9,11,13,16,
    19,23,27,33,39,46,55,66,79,94,112,134,159,190,227,270,
    322,383,457,544,648,772,920,1096,1306],
   [0,0,0,0,0,3,3,4,5,6,7,9,11,13,15,18,
    22,26,32,38,45,54,64,76,91,109,129,154,184,219,261,311,
    371,442,527,628,748,891,1061,1264,1506]⟩,
 ⟨29,59,51,8,
   [0,0,0,0,0,0,0,3,3,4,4,5,6,7,8,10,
    11,13,15,18,21,24,28,32,38,44,50,58,68,78,91,105,
    122,141,163,189,218,253,292,338,391,453,524,606,701,811,938,1085,
    1255,1452],
   [0,0,0,0,0,0,3,3,4,4,5,6,7,8,9,11,
    13,15,17,20,23,27,32,37,42,49,57,66,76,89,102,119,
    137,159,184,213,246,285,330,381,441,511,591,683,791,915,1058,1224,
    1416,1638]⟩]
def ordersFor (V:List ℕ):=schedule.filter (fun e => e.p∈V)
def Priced (K:ℕ) (P:List ℕ):Prop:=
 P=[]∨P=[3]∨P=[5]∨P=[7]∨
 Budgeted K P (cover K P) (ordersFor (cover K P))
instance (K:ℕ) (P:List ℕ):Decidable (Priced K P):=by unfold Priced;infer_instance
def Band (t:ℕ):Prop:=8≤t→∀ u∈restore 5 (2*t) 2 [],Priced (2*t) u.2
instance (t:ℕ):Decidable (Band t):=by unfold Band;infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma bands:∀ t∈List.range 21,Band t:=by decide +kernel
end NR.OddCover
namespace NR.OddCover
open Finset Prefix Tower Balance SquareGap
variable {n K:ℕ}
lemma forty (w:Bad n) (hK:sigma (2*n-1)*sigma (2*n+1)=n*n*K)
   (hk:K≤40):False:=by
 by_cases hb:K≤15
 · exact low w hK hb
 obtain ⟨_,he,J,L,hL,h⟩:=lift_row (t:=5) w hK (by omega)
 obtain ⟨t,rfl⟩:=he
 have hr:=bands t (List.mem_range.mpr (by omega)) (by omega) _ hL
 change Priced (2*t) L at hr
 have hv:=h.center
 rcases hr with h'|h'|h'|h'|h'
 · exact small w (.inl (by simpa[h'] using hv))
 · exact small w (.inr (.inl (by simpa[h'] using hv)))
 · exact small w (.inr (.inr (.inl (by simpa[h'] using hv))))
 · exact small w (.inr (.inr (.inr (by simpa[h'] using hv))))
 exact within h h'
end NR.OddCover
namespace NR.OrderCost
open Finset Cut OrderSum
variable {p q l H a b n J:ℕ} {P V T:Finset ℕ}
def higher (V:Finset ℕ) (p:ℕ):=V.filter fun x => p<x
def up (V:Finset ℕ) (p:ℕ):=V.filter fun x => p≤x
structure Chain (V:Finset ℕ) (H:ℕ):Prop where
 pos:0<H
 primes:∀ p∈V,p.Prime∧3≤p
 dvd:R V∣H*W V
lemma rdiv (h:T ⊆ V):R T∣R V:=prod_dvd_prod_of_subset _ _ _ h
lemma wdiv (h:T ⊆ V):W T∣W V:=prod_dvd_prod_of_subset _ _ _ h
lemma coprime_small (h:Chain V H) (hb:0<b) (he:b<p):
   (R (up V p)).Coprime b:=by
 apply Nat.Coprime.prod_left
 intro q hq
 obtain ⟨hq,hp⟩:=mem_filter.mp hq
 exact (h.primes q hq).1.coprime_iff_not_dvd.mpr fun hd => he.not_ge
   (hp.trans (leDvd hb hd))
lemma cutoff (h:Chain V H) (p:ℕ):R (up V p)∣H*W (higher V p):=by
 let T:=V.filter fun q => ¬p<q
 have ht:W V=W (higher V p)*W T:=
   (prod_filter_mul_prod_filter_not V (fun q => p<q) (fun q => q-1)).symm
 have hu:(R (up V p)).Coprime (W T):=by
   apply Nat.Coprime.prod_right
   intro q hq
   obtain ⟨hq,hp⟩:=mem_filter.mp hq
   have:=(h.primes q hq).2
   exact coprime_small h (by omega) (by omega)
 have hd:=(rdiv (filter_subset (fun q => p≤q) V)).trans h.dvd
 rw[ht,←mul_assoc] at hd
 exact hu.dvd_of_dvd_mul_right hd
lemma remove (h:Chain V H) (hp:p∈V) (hd:a∣W (higher V p))
   (hc:(R (up V p)).Coprime a):p*a≤H:=by
 obtain ⟨x,hx⟩:=hd
 have hh:=cutoff h p
 rw[hx,mul_left_comm] at hh
 have he:up V p=insert p (higher V p):=by
   ext q
   simp only[up,higher,mem_filter,mem_insert]
   constructor
   · rintro ⟨h₁,h₂⟩
     rcases h₂.eq_or_lt with h'|h'
     · exact .inl h'.symm
     exact .inr ⟨h₁,h'⟩
   rintro (rfl|⟨h₁,h₂⟩)
   · exact ⟨hp,le_rfl⟩
   exact ⟨h₁,h₂.le⟩
 have h₁:0<W (higher V p):=prod_pos fun q hq =>
   Nat.sub_pos_of_lt (h.primes _ (mem_filter.mp hq).1).1.one_lt
 have h₂:W (higher V p)≤R (higher V p):=
   prod_le_prod' (fun q _ => Nat.sub_le q 1)
 have hx':0<x:=posL (hx ▸ h₁)
 have hu:=leDvd (Nat.mul_pos h.pos hx') (hc.dvd_of_dvd_mul_left hh)
 rw[he,show R (insert p (higher V p))=p*R (higher V p) from
   prod_insert (by simp[higher])] at hu
 exact Nat.le_of_mul_le_mul_right (by
   rw[mul_assoc,←hx]
   exact (mulL p h₂).trans hu) hx'
end NR.OrderCost
namespace NR.OrderCost
open Finset Cut OrderSum
variable {p q l H a b n J:ℕ} {P V T:Finset ℕ}
lemma base_payment (h:Chain V H) (hp:p∈V):
   p*2^(higher V p).card≤H:=by
 apply remove h hp
 · exact Joint.odd_cost (fun q hq => (h.primes q (mem_filter.mp hq).1).1)
     (by have:=(h.primes p hp).2;simp[higher];omega)
 exact (coprime_small h (by decide:0<2) (h.primes p hp).2).pow_right _
lemma in_order (h:Chain V H) (hp:p∈recipients V l):
   l<p:=by
 obtain ⟨hp,hd⟩:=mem_filter.mp hp
 have:=(h.primes p hp).2
 have:l≤p-1:=leDvd (Nat.sub_pos_of_lt (h.primes p hp).1.one_lt) hd
 omega
lemma pay (h:Chain V H) (ho:Odd l) (hl:l.Prime) (hp:p∈recipients V l)
   (hm:∀ u∈recipients V l,p≤u):
   p*2^(higher V p).card*l^((recipients V l).card-1)≤H:=by
 let U:=(recipients V l).erase p
 have hp':=(mem_filter.mp hp).1
 have hs:U ⊆ higher V p:=by
   intro u hu
   obtain ⟨hne,hh⟩:=mem_erase.mp hu
   exact mem_filter.mpr ⟨(mem_filter.mp hh).1,lt_of_le_of_ne (hm u hh) (Ne.symm hne)⟩
 have hd:l^U.card∣W (higher V p):=by
   rw[←prod_const]
   refine dvd_trans (b:=W U) ?_ (wdiv hs)
   exact prod_dvd_prod_of_dvd _ _ fun u hu => (mem_filter.mp (mem_erase.mp hu).2).2
 have ht:2^(higher V p).card∣W (higher V p):=
   Joint.odd_cost (fun q hq => (h.primes q (mem_filter.mp hq).1).1)
     (by have:=(h.primes p hp').2;simp[higher];omega)
 have hx:U.card=(recipients V l).card-1:=card_erase_of_mem hp
 rw[←hx,mul_assoc]
 apply remove h hp'
 · exact ((Nat.coprime_two_left.mpr ho).pow _ _).mul_dvd_of_dvd_of_dvd ht hd
 exact ((coprime_small h (by decide:0<2) (h.primes p hp').2).pow_right _).mul_right
   ((coprime_small h hl.pos (in_order h hp)).pow_right _)
lemma head_count (h:Chain V H) (hv:V.Nonempty):
   3*2^(V.card-1)≤H:=by
 let p:=V.min' hv
 have hp:p∈V:=min'_mem _ _
 have he:higher V p=V.erase p:=by
   ext q
   simp only[higher,mem_filter,mem_erase]
   exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.ne',h₁⟩,fun ⟨h₁,h₂⟩ =>
     ⟨h₂,lt_of_le_of_ne (min'_le _ _ h₂) (Ne.symm h₁)⟩⟩
 have ht:=base_payment h hp
 rw[he,card_erase_of_mem hp] at ht
 exact (mulR _ (h.primes p hp).2).trans ht
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum Cut
variable {p q l H:ℕ} {V L:Finset ℕ}
lemma sum_le_R (hs:∀ l∈L,2≤l):(∑ l∈L,l)≤R L:=by
 induction L using Finset.induction_on with
 | empty => simp[R]
 | @insert l L h ih =>
   have hv:=hs l (mem_insert_self ..)
   have hu:=ih fun u hu => hs u (mem_insert_of_mem hu)
   rw[sum_insert h,show R (insert l L)=l*R L from prod_insert h]
   rcases L.eq_empty_or_nonempty with rfl|⟨r,hr⟩
   · simp[R]
   have hx:=(hs r (mem_insert_of_mem hr)).trans (single_le_sum (f:=id)
     (fun _ _ => nonnegN _) hr)
   change 2≤∑ x∈L,x at hx
   nlinarith
lemma half_sum (hp:p.Prime) (hp':3≤p)
   (hs:∀ l∈L,l.Prime∧Odd l∧l∣p-1):
   2*(∑ l∈L,l)≤p:=by
 have hsub:insert 2 L ⊆ (p-1).primeFactors:=by
   intro l hl
   apply memPF.mpr
   rcases mem_insert.mp hl with h|h
   · subst l
     have:=oddMod.mp (hp.odd_of_ne_two (by omega))
     exact ⟨pr2,by omega,by omega⟩
   exact ⟨(hs l h).1,(hs l h).2.2,by omega⟩
 have h₂:2∉L:=fun h => by have:=oddMod.mp (hs 2 h).2.1;omega
 have hd:=(rdiv hsub).trans (Nat.prod_primeFactors_dvd (p-1))
 rw[show R (insert 2 L)=2*R L from prod_insert h₂] at hd
 exact (mulL 2 (sum_le_R fun l h => (hs l h).1.two_le)).trans
   ((leDvd (by omega:0<p-1) hd).trans (Nat.sub_le _ _))
def charge (V:Finset ℕ) (l:ℕ):=l^(recipients V l).card
def AtFirst (V:Finset ℕ) (p l:ℕ):Prop:=
 l.Prime∧Odd l∧p∈recipients V l∧∀ u∈recipients V l,p≤u
lemma at_first (h:Chain V H) (hp:p∈V)
   (hs:∀ l∈L,AtFirst V p l):
   2*2^(higher V p).card*(∑ l∈L,charge V l)≤H:=by
 apply Nat.le_of_mul_le_mul_left _ (h.primes p hp).1.pos
 have hx:2*(∑ l∈L,l)≤p:=
   half_sum (h.primes p hp).1 (h.primes p hp).2 (fun l hl =>
     ⟨(hs l hl).1,(hs l hl).2.1,(mem_filter.mp (hs l hl).2.2.1).2⟩)
 calc
   _=2*∑ l∈L,p*2^(higher V p).card*charge V l:=by rw[←mul_sum];ring
   _≤2*∑ l∈L,H*l:=by
     apply mulL
     apply sum_le_sum
     intro l hl
     obtain ⟨hl,ho,hp,hm⟩:=hs l hl
     have hu:=pay h ho hl hp hm
     have hv:0<(recipients V l).card:=card_pos.mpr ⟨p,hp⟩
     unfold charge
     conv_lhs => rhs;rw[←subAdd hv,pow_succ]
     rw[←mul_assoc]
     exact mulR _ hu
   _=(2*∑ l∈L,l)*H:=by rw[←mul_sum];ring
   _≤p*H:=mulR H hx
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum
variable {p q l H:ℕ} {V L:Finset ℕ}
lemma discounts (f:ℕ→ℕ) (hH:0<H)
   (hf:∀ p∈V,2*2^(higher V p).card*f p≤H):
   (∑ p∈V,f p)<H:=by
 induction V using Finset.strongInductionOn generalizing f with
 | _ V ih =>
   rcases V.eq_empty_or_nonempty with h|h
   · rwa[h,sum_empty]
   let q:=V.max' h
   have hq:q∈V:=max'_mem _ _
   have ht:=ih (V.erase q) (erase_ssubset hq) (fun p => 2*f p) (by
     intro p hp
     obtain ⟨hne,hp⟩:=mem_erase.mp hp
     have hu:p<q:=lt_of_le_of_ne (le_max' _ _ hp) hne
     have hh:(higher V p).card=(higher (V.erase q) p).card+1:=by
       have he:higher V p=insert q (higher (V.erase q) p):=by
         ext r
         simp only[higher,mem_insert,mem_filter,mem_erase]
         by_cases he:r=q
         · simp[he,hq,hu]
         simp[he]
       rw[he,card_insert_of_notMem (by simp[higher])]
     have hh':=hf p hp
     rw[hh,pow_succ] at hh'
     nlinarith only[hh'])
   have hu:=hf q hq
   have he:higher V q=∅:=eq_empty_iff_forall_notMem.mpr fun r hr =>
     (le_max' _ _ (mem_filter.mp hr).1).not_gt (mem_filter.mp hr).2
   rw[he,card_empty,pow_zero,mul_one] at hu
   rw[←mul_sum] at ht
   rw[←add_sum_erase _ _ hq]
   omega
lemma all_orders (h:Chain V H)
   (hs:∀ l∈L,l.Prime∧Odd l∧(recipients V l).Nonempty):
   (∑ l∈L,l^(recipients V l).card)<H:=by
 have he:∀ l∈L,∃ p∈V,AtFirst V p l:=by
   intro l hl
   obtain ⟨hu,ho,hne⟩:=hs l hl
   let p:=(recipients V l).min' hne
   have hp:p∈recipients V l:=min'_mem _ _
   exact ⟨p,(mem_filter.mp hp).1,hu,ho,hp,fun _ h => min'_le _ _ h⟩
 choose! f hf using he
 change (∑ l∈L,charge V l)<H
 rw[←sum_fiberwise_of_maps_to (fun l hl => (hf l hl).1) (charge V)]
 apply discounts _ h.pos
 intro p hp
 apply at_first h hp
 intro l hl
 obtain ⟨h₁,h₂⟩:=mem_filter.mp hl
 rw[←h₂]
 exact (hf l h₁).2
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum
variable {s t:Finset ℕ} {w:ℕ→ℝ} {q l a:ℕ}
lemma finite_weight (hw:∀ p∈s,0≤w p∧w p<1)
   (ht:∀ x∈t,0<x∧x.primeFactors ⊆ s):
   (∑ x∈t,wt s w x)≤∏ p∈s,1/(1-w p):=by
 classical
 let M:=(t ×ˢ s).sup (fun x => x.1.factorization x.2)
 let f:=fun (x:ℕ) (p:ℕ) (_:p∈s) => x.factorization p
 let c:=fun (g:(p:ℕ)→ p∈s→ℕ) => ∏ x∈s.attach,w x.val^(g x.val x.property)
 have hm:t.image f ⊆ s.pi (fun _ => range (M+1)):=by
   intro g h
   obtain ⟨x,hx,rfl⟩:=mem_image.mp h
   apply mem_pi.mpr
   intro p hp
   exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun x:ℕ × ℕ => x.1.factorization x.2)
     (show (x,p)∈t ×ˢ s from mem_product.mpr ⟨hx,hp⟩)))
 have hi:Set.InjOn f (t:Set ℕ):=by
   intro x hx y hy he
   rw[←Size.recover (ht x hx).1 (ht x hx).2,←Size.recover (ht y hy).1 (ht y hy).2]
   exact prod_congr rfl (fun p hp => congrArg (p ^ ·) (congrFun (congrFun he p) hp))
 have hx:∀ p∈s,∑ i∈range (M+1),(w p)^i≤1/(1-w p):=by
   intro p hp
   obtain ⟨hz,hu⟩:=hw p hp
   rw[le_div_iff₀ (by linarith),mul_comm]
   simpa using OddCover.finite_geo hz hu (range (M+1)) 0 (fun _ _ => nonnegN _)
 apply le_trans _ (prod_le_prod
   (fun p hp => sum_nonneg fun _ _ => pow_nonneg (hw p hp).1 _) hx)
 rw[prod_sum]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=c) hm
   (fun g _ _ => prod_nonneg (fun p _ => pow_nonneg (hw p.val p.property).1 _)))
 rw[sum_image hi]
 exact le_of_eq (sum_congr rfl fun x _ =>
   (prod_attach s (fun p => (w p)^(x.factorization p))).symm)
lemma reciprocal_price {d x:ℕ} {b:ℝ} (hd:0<d) (hq:2≤q)
   (hx:x≤block q d) (hm:a^2≤q)
   (hb:0≤b) (hv:1≤b^(2*d)*x):(a:ℝ)*(q:ℝ)⁻¹≤2*b:=by
 have hh:(x:ℝ)≤(2*(q:ℝ))^d:=by
   exact_mod_cast (show x≤(2*q)^d by
     rw[mul_pow]
     have hu:=block_geometric_bound (by decide:2≤2) hq d
     exact le_trans (by omega:x≤2*q^d)
       (mulR _ (Nat.le_self_pow hd.ne' 2)))
 have hi:1≤b^2*(2*(q:ℝ)):=by
   by_contra! hlt
   have hu:=pow_lt_one₀ (by positivity) hlt hd.ne'
   rw[mul_pow,←pow_mul] at hu
   exact hu.not_ge (hv.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
 have ht:(a:ℝ)^2≤q:=by exact_mod_cast hm
 rw[←div_eq_mul_inv,div_le_iff₀ (by positivity)]
 apply le_of_sq_le_sq _ (by positivity)
 nlinarith only[ht,mul_le_mul_of_nonneg_right hi (castPos (α:=ℝ) q),
   mul_nonneg (sq_nonneg b) (sq_nonneg (q:ℝ))]
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum Real
variable {p l H:ℕ} {V:Finset ℕ}
lemma inverse_bound (hl:2≤l):
   ((l:ℝ)/(l-1))^(2*(l-1))<8:=by
 let d:ℝ:=l-1
 have h:(2:ℝ)≤l:=by exact_mod_cast hl
 have hd:0<d:=by unfold d;linarith
 have he:(l:ℝ)/(l-1)≤exp (1/d):=by
   rw[show (l:ℝ)/(l-1)=1/d+1 by
     change (l:ℝ)/d=1/d+1
     field_simp
     unfold d
     ring]
   exact add_one_le_exp _
 have hu:(0:ℝ)≤(l:ℝ)/(l-1):=div_nonneg (by positivity) hd.le
 have hx:=pow_le_pow_left₀ hu he (l-1)
 rw[←exp_nat_mul,castSub (by omega:1≤l),castOne,
   show ((l:ℝ)-1)*(1/d)=1 by change d*(1/d)=1;field_simp] at hx
 rw[mul_comm 2,pow_mul]
 exact (pow_le_pow_left₀ (pow_nonneg hu _) (hx.trans exp_one_lt_d9.le) 2).trans_lt
   (by norm_num)
noncomputable def slope (l:ℕ):=((l:ℝ)-1)/l
lemma slope_facts (hl:l.Prime):0≤ slope l∧slope l<1∧1/(1-slope l)=l:=by
 have hu:(1:ℝ)<l:=by exact_mod_cast hl.one_lt
 have hp:(0:ℝ)<l:=by linarith
 unfold slope
 refine ⟨div_nonneg (by linarith) hp.le,(div_lt_one hp).mpr (by linarith),?_⟩
 rw[show 1-((l:ℝ)-1)/l=1/l by field_simp;ring]
 field_simp
lemma slope_ok (h:Chain V H) (hl:l.Prime) (ho:Odd l)
   (hp:p∈recipients V l):
   0≤ slope l∧1≤(slope l)^(2*(l-1))*p:=by
 refine ⟨(slope_facts hl).1,?_⟩
 have he:1<(l:ℝ):=by exact_mod_cast hl.one_lt
 have hh:0<(l:ℝ)-1:=by linarith
 have h₁:=(h.primes _ (mem_filter.mp hp).1).1
 have h₂:=oddMod.mp (h₁.odd_of_ne_two (by have:=(h.primes _ (mem_filter.mp hp).1).2;omega))
 have h₃:=(mem_filter.mp hp).2
 have h₄:=in_order h hp
 have hlt:((l:ℝ)/(l-1))^(2*(l-1))≤p:=by
   by_cases h₀:8≤p
   · exact (inverse_bound hl.two_le).le.trans (by exact_mod_cast h₀)
   have:=hl.two_le
   have:=oddMod.mp ho
   have hu:3≤l:=by have:=hl.two_le;omega
   have:l≤6:=by omega
   have hg:3≤p:=(h.primes _ (mem_filter.mp hp).1).2
   have hu:p≤7:=by omega
   interval_cases l <;> interval_cases p <;> first | omega | norm_num
 have hz:0<(l:ℝ):=by linarith
 have hv:slope l*((l:ℝ)/(l-1))=1:=by unfold slope;field_simp
 apply le_trans _ (mul_le_mul_of_nonneg_left hlt (pow_nonneg (slope_facts hl).1 _))
 rw[←mul_pow,hv,one_pow]
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum Predecessors OddPower
variable {p l H a:ℕ} {V s:Finset ℕ}
lemma fiber (h:Chain V H) (hl:l.Prime) (ho:Odd l)
   (hs:∀ q∈s,3≤q∧a^2≤q∧(block q (l-1)).primeFactors ⊆ V) (b:ℕ):
   (∑ q∈s.filter (fun q => part l (block q (l-1))=b),(a:ℝ)*(q:ℝ)⁻¹)≤
     2*(charge V l:ℝ):=by
 let u:=s.filter fun q => part l (block q (l-1))=b
 let F:=fun q => rest l (block q (l-1))
 let R:=recipients V l
 let w:=fun _:ℕ => slope l
 have hd:0<l-1:=by have:=hl.one_lt;omega
 have hi:Set.InjOn F (u:Set ℕ):=by
   intro q hq r hr he
   have hh:block q (l-1)=block r (l-1):=by
     rw[←part_rest l (block q (l-1)),←part_rest l (block r (l-1)),
       (mem_filter.mp hq).2,(mem_filter.mp hr).2,show rest l _=rest l _ from he]
   exact le_antisymm (le_of_not_gt fun h => (block_mono hd h).ne hh.symm)
     (le_of_not_gt fun h => (block_mono hd h).ne hh)
 have hv (q) (hq:q∈u):0<F q∧(F q).primeFactors ⊆ R:=by
   obtain ⟨hx,_,hm⟩:=hs q (mem_filter.mp hq).1
   exact ⟨rest_pos l (block_pos _ _),supported hl (by omega) hm⟩
 have hw:∀ p∈R,0≤w p∧1≤(w p)^(2*(l-1))*p:=fun _ hp => slope_ok h hl ho hp
 have ht:∑ x∈u.image F,wt R w x≤(charge V l:ℝ):=by
   obtain ⟨h₁,h₂,h₃⟩:=slope_facts hl
   refine (finite_weight (w:=w) (s:=R) (fun _ _ => ⟨h₁,h₂⟩) ?_).trans ?_
   · intro x hx
     obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
     exact hv q hq
   simp only[w,h₃,prod_const,charge,R,castPow,le_refl]
 rw[sum_image hi] at ht
 apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num:(0:ℝ)≤2))
 rw[mul_sum]
 apply sum_le_sum
 intro q hq
 obtain ⟨hx,hm,_⟩:=hs q (mem_filter.mp hq).1
 exact reciprocal_price hd (by omega) (leDvd (block_pos _ _) (rest_dvd _ _)) hm
   (OrderSum.nonneg (fun p h => (hw p h).1) _) (OrderSum.value hw (hv _ hq).1 (hv _ hq).2)
lemma per_length (h:Chain V H) (hl:l.Prime) (ho:Odd l)
   (hs:∀ q∈s,3≤q∧a^2≤q∧(block q (l-1)).primeFactors ⊆ V):
   ∑ q∈s,(a:ℝ)*(q:ℝ)⁻¹≤4*(charge V l:ℝ):=by
 have hm:∀ x∈s,part l (block x (l-1))∈({1,l}:Finset ℕ):=
   fun x h => (parts hl ho (hs x h).1).1
 rw[←sum_fiberwise_of_maps_to hm (fun q => (a:ℝ)*(q:ℝ)⁻¹)]
 apply le_trans (sum_le_sum fun b _ => fiber h hl ho hs b)
 rw[sum_pair hl.one_lt.ne]
 linarith
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum Predecessors OddPower
variable {p l H a:ℕ} {V s:Finset ℕ}
def OddLength (V:Finset ℕ) (q:ℕ):=
 ∃ l:ℕ,l.Prime∧Odd l∧(block q (l-1)).primeFactors ⊆ V
lemma odd_tail (h:Chain V H)
   (hs:∀ q∈s,3≤q∧a^2≤q∧OddLength V q):
   (∑ q∈s,(a:ℝ)*(q:ℝ)⁻¹)<4*H:=by
 choose! f hf using (fun q h => (hs q h).2.2)
 have hu:∀ l∈s.image f,l.Prime∧Odd l∧(recipients V l).Nonempty:=by
   intro l hl
   obtain ⟨q,hq,rfl⟩:=mem_image.mp hl
   obtain ⟨hl,ho,hv⟩:=hf q hq
   have hx:=(hs q hq).1
   have ht:=(parts hl ho hx).2
   exact ⟨hl,ho,(Nat.nonempty_primeFactors.mpr ht).mono (supported hl (by omega) hv)⟩
 have ha:=all_orders h hu
 change (∑ l∈s.image f,charge V l)<H at ha
 have hb:(∑ l∈s.image f,(charge V l:ℝ))<H:=by exact_mod_cast ha
 rw[←sum_fiberwise_of_maps_to (fun q h => mem_image_of_mem f h) (fun q => (a:ℝ)*(q:ℝ)⁻¹)]
 apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hb (by norm_num:(0:ℝ)<4))
 rw[mul_sum]
 apply sum_le_sum
 intro l hl
 apply per_length h (hu _ hl).1 (hu _ hl).2.1
 intro q hq
 obtain ⟨hh,he⟩:=mem_filter.mp hq
 rw[←he]
 exact ⟨(hs q hh).1,(hs q hh).2.1,(hf q hh).2.2⟩
lemma odd_length (hq:3≤q) (ho:Odd q) {e:ℕ} (he:0<e) (he':¬Odd e)
   (hs:(block q e).primeFactors ⊆ insert 2 V):OddLength V q:=by
 obtain ⟨l,hl,hd⟩:=Nat.exists_prime_and_dvd (by omega:e+1≠1)
 have hl':Odd l:=by
   apply hl.odd_of_ne_two
   intro h
   rw[h] at hd
   rw[oddMod] at he'
   omega
 have hh:=Size.prime_block (by omega:1<q) hl hd
 have ht:¬2∣block q (l-1):=by
   have hu:q ≡ 1 [MOD 2]:=oddMod.mp ho
   have hv:=block_at_one hu (l-1)
   rw[subAdd hl.pos] at hv
   intro h
   have:=modZero.mp (hv.symm.trans h.modEq_zero_nat)
   have:=oddMod.mp hl'
   omega
 refine ⟨l,hl,hl',?_⟩
 intro u hu
 exact (mem_insert.mp (hs (pfMono hh (block_pos _ _).ne' hu))).resolve_left
   (fun h => ht (h ▸ pfDvd hu))
end NR.OrderCost
namespace NR.OrderCost
open Finset OrderSum
variable {p a H:ℕ} {V s:Finset ℕ}
noncomputable def simpleRate (p:ℕ):ℝ:=
 if p=2 then 3/4 else if p=3 then 2/3 else 1/2
lemma simple_facts (hp:p.Prime):
   0≤ simpleRate p∧simpleRate p<1∧1≤(simpleRate p)^(2*1)*p:=by
 unfold simpleRate
 split
 · subst p;norm_num
 split
 · subst p;norm_num
 have h:(4:ℝ)≤p:=by exact_mod_cast (by have:=hp.two_le;omega:4≤p)
 refine ⟨by norm_num,by norm_num,?_⟩
 linarith
lemma simple_price (h:Chain V H):
   ∏ p∈insert 2 V,1/(1-simpleRate p)≤4*(H:ℝ):=by
 have h₂:2∉V:=fun h₂ => by have:=(h.primes _ h₂).2;omega
 have hh (p) (hp:p∈V) (hne:p≠3):1/(1-simpleRate p)=2:=by
   have hp₂:p≠2:=by have:=(h.primes _ hp).2;omega
   norm_num[simpleRate,hne,hp₂]
 rw[prod_insert h₂,show 1/(1-simpleRate 2)=4 by norm_num[simpleRate]]
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 rcases V.eq_empty_or_nonempty with he|hv
 · rw[he,prod_empty];exact_mod_cast h.pos
 have hx:=head_count h hv
 by_cases h₃:3∈V
 · rw[←mul_prod_erase _ _ h₃,show 1/(1-simpleRate 3)=3 by norm_num[simpleRate],
     prod_congr rfl (fun p hp => hh p (mem_erase.mp hp).2 (mem_erase.mp hp).1),
     prod_const,card_erase_of_mem h₃]
   exact_mod_cast hx
 rw[prod_congr rfl (fun p hp => hh p hp (fun he => h₃ (he ▸ hp))),prod_const]
 have ht:0<V.card:=card_pos.mpr hv
 exact_mod_cast (show 2^V.card≤H by
   calc
     _=2*2^(V.card-1):=by rw[←pow_succ',subAdd ht]
     _≤_:=(mulR _ (by decide:2≤3)).trans hx)
lemma simple_tail (h:Chain V H)
   (hs:∀ q∈s,3≤q∧a^2≤q∧(q+1).primeFactors ⊆ insert 2 V):
   (∑ q∈s,(a:ℝ)*(q:ℝ)⁻¹)≤8*H:=by
 let u:=insert 2 V
 let f:=fun q:ℕ => q+1
 have hw:∀ p∈u,0≤ simpleRate p∧simpleRate p<1∧1≤(simpleRate p)^(2*1)*p:=by
   intro p hp
   apply simple_facts
   rcases mem_insert.mp hp with rfl|hp
   · exact pr2
   exact (h.primes _ hp).1
 have hv:=(finite_weight (s:=u) (t:=s.image f) (w:=simpleRate)
   (fun p hp => ⟨(hw p hp).1,(hw p hp).2.1⟩) (by
     intro x hx
     obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
     exact ⟨Nat.succ_pos q,(hs _ hq).2.2⟩)).trans (simple_price h)
 have hi:Set.InjOn f (s:Set ℕ):=fun _ _ _ _ he => Nat.succ.inj he
 rw[sum_image hi] at hv
 rw[show (8:ℝ)*H=2*(4*H) by ring]
 apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num:(0:ℝ)≤2))
 rw[mul_sum]
 apply sum_le_sum
 intro q hq
 obtain ⟨hq',hh,hd⟩:=hs q hq
 exact reciprocal_price (by decide:0<1) (by omega) (show q+1≤block q 1 by
     norm_num[block,sum_range_succ])
   hh (OrderSum.nonneg (fun p h => (hw p h).1) _)
   (OrderSum.value (fun p h => ⟨(hw p h).1,(hw p h).2.2⟩) (by omega:0<q+1) hd)
end NR.OrderCost
namespace NR.OrderCost
open Finset Cut Tower Balance Deficit
variable {n J C D:ℕ} {P:Finset ℕ}
def pool (n C:ℕ):=primes (2*n) ∪ C.primeFactors.erase 2
lemma pool_prime {p:ℕ} (hp:p∈pool n C):p.Prime∧3≤p:=by
 rcases mem_union.mp hp with h|h
 · exact ⟨(Tower.prime h).1,(Tower.prime h).2.1⟩
 obtain ⟨hne,hh⟩:=mem_erase.mp h
 have ht:=pfPrime hh
 exact ⟨ht,by have:=ht.two_le;omega⟩
lemma center_equation (w:Bad n) (hj:QuotientAt (2*n) J)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   C*R (primes (2*n))=D*W (primes (2*n))*J:=by
 have hn:=w.gt
 have ht:=Routes.all_outputs w.lower hj
 have hc:=(Routes.cost hn (Subset.refl (primes (2*n)))).1
 apply cancelL (Nat.mul_pos (show 0<n by omega) (show 0<n by omega))
 calc
   _=D*(sigma (2*n-1)*sigma (2*n+1))*R (primes (2*n)):=by rw[he];ring
   _=D*n*(Routes.target n (primes (2*n))*R (primes (2*n)))*J:=by rw[ht];ring
   _=_:=by rw[hc];ring
lemma make_chain (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):Chain (pool n C) (D*J):=by
 refine ⟨Nat.mul_pos hd (Predecessors.quotient_pos w.gt hj),fun _ hp => pool_prime hp,?_⟩
 let P:=primes (2*n)
 let V:=pool n C
 have hp:P ⊆ V:=subset_union_left
 have hv:V \ P ⊆ C.primeFactors:=by
   intro p h
   obtain ⟨hh,hn⟩:=mem_sdiff.mp h
   exact (mem_erase.mp ((mem_union.mp hh).resolve_left hn)).2
 have hx:R (V \ P)∣C:=(rdiv hv).trans (Nat.prod_primeFactors_dvd C)
 have ht:R V=R (V \ P)*R P:=(prod_sdiff hp).symm
 change R V∣D*J*W V
 rw[ht]
 apply (Nat.mul_dvd_mul_right hx (R P)).trans
 rw[show C*R P=D*W P*J from center_equation w hj he,mul_right_comm]
 exact Nat.mul_dvd_mul_left _ (wdiv hp)
lemma outputs (hn:1<n) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   (sigma (Prefix.side (2*n))).primeFactors ⊆ insert 2 (pool n C):=by
 intro p hp
 have hh:=pfPrime hp
 have hs:=pfDvd hp
 rw[Prefix.side,show (2*n)^2=4*n^2 by ring,sigma_identity hn] at hs
 have hx:p∣n*n*C:=by rw[←he];exact dvd_mul_of_dvd_right hs _
 by_cases h₂:p=2
 · simp[h₂]
 apply mem_insert_of_mem
 rcases hh.dvd_mul.mp hx with hu|hu
 · have hv:p∣n:=(hh.dvd_mul.mp hu).elim id id
   exact mem_union_left _ (mem_erase.mpr ⟨h₂,memPF.mpr
     ⟨hh,dvd_mul_of_dvd_right hv _,by omega⟩⟩)
 have ht:0<n*n*C:=by
   rw[←he]
   exact Nat.mul_pos hd (Nat.mul_pos (sigma_pos (by omega)) (sigma_pos (by omega)))
 exact mem_union_right _ (mem_erase.mpr ⟨h₂,memPF.mpr
   ⟨hh,hu,(posL ht).ne'⟩⟩)
end NR.OrderCost
namespace NR.OrderCost
open Finset Cut Tower Balance Deficit Prefix Size
variable {n J C D H a:ℕ} {V s:Finset ℕ}
lemma both (h:Chain V H)
   (hs:∀ q∈s,3≤q∧a^2≤q∧((q+1).primeFactors ⊆ insert 2 V∨OddLength V q)):
   (a:ℝ)*(∑ q∈s,(q:ℝ)⁻¹)<12*H:=by
 let u:=fun q:ℕ => (q+1).primeFactors ⊆ insert 2 V
 rw[mul_sum,←sum_filter_add_sum_filter_not s u]
 have hu:=simple_tail (s:=s.filter u) (a:=a) h fun q hq => by
   obtain ⟨hx,ht⟩:=mem_filter.mp hq
   exact ⟨(hs _ hx).1,(hs _ hx).2.1,ht⟩
 have hv:=odd_tail (s:=s.filter (fun q => ¬u q)) (a:=a) h fun q hq => by
   obtain ⟨hx,ht⟩:=mem_filter.mp hq
   exact ⟨(hs _ hx).1,(hs _ hx).2.1,(hs _ hx).2.2.resolve_left ht⟩
 linarith only[hu,hv]
lemma alt (hn:1<n) (hs:(sigma (side (2*n))).primeFactors ⊆ insert 2 V)
   {q:ℕ} (hq:q∈(side (2*n)).primeFactors):
   (q+1).primeFactors ⊆ insert 2 V∨OddLength V q:=by
 let Y:=side (2*n)
 have hy:0<Y:=side_pos (by omega)
 have hh:=(sigma_pos hy).ne'
 by_cases he:Odd (Y.factorization q)
 · have hv:q∈Multiplicity.active Y:=mem_filter.mpr ⟨hq,he⟩
   have hd:=(dvd_prod_of_mem (fun u => u+1) hv).trans (Multiplicity.active_cost hy)
   exact .inl ((pfMono hd hh).trans hs)
 have hp:=(pfPrime hq).factorization_pos_of_dvd hy.ne'
   (pfDvd hq)
 have hd:block q (Y.factorization q)∣sigma Y:=by
   rw[sigma_blocks hy]
   exact dvd_prod_of_mem _ hq
 obtain ⟨hg,ho⟩:=OddCover.Data.base hq
 exact .inr (odd_length hg ho hp he ((pfMono hd hh).trans hs))
lemma tail (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C) (ha:D*J≤a) (ha₂:2≤a)
   (hs:∀ q∈s,q∈support (2*n)∧a^2<q):
   (a:ℝ)*(∑ q∈s,(q:ℝ)⁻¹)<12*(D*J:ℕ):=by
 have h:=make_chain w hj hd he
 have hm:0<a:=h.pos.trans_le ha
 apply both h
 intro q hq
 obtain ⟨hu,hg⟩:=hs q hq
 have hv:q∈(side (2*n)).primeFactors:=by
   refine (mem_union.mp hu).resolve_left ?_
   intro hx
   by_cases h₂:q=2
   · nlinarith
   have hp:q∈pool n C:=mem_union_left _ (mem_erase.mpr ⟨h₂,hx⟩)
   have hh:=(leMulR q (pow_pos (by decide:0<2) (higher (pool n C) q).card)).trans
     ((base_payment h hp).trans ha)
   nlinarith
 exact ⟨(OddCover.Data.base hv).1,hg.le,alt w.gt (outputs w.gt hd he) hv⟩
end NR.OrderCost
namespace NR.OrderCost
open Finset Real Balance Deficit Prefix Size
variable {n J C D H a:ℕ} {V s:Finset ℕ}
lemma split_bound (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C) (ha:D*J≤a) (ha₂:2≤a)
   {b:ℝ} (hb:0<b) (hcost:12*(D:ℝ)*J≤(1-b)*a)
   {M:ℝ} (hhead:∀ u:Finset ℕ,(∀ p∈u,p.Prime∧p≤a^2)→ ratio u≤M):
   b*J<2*M:=by
 let S:=support (2*n)
 let U:=S.filter fun p => p≤a^2
 let T:=S.filter fun p => ¬p≤a^2
 have hn:=w.gt
 have h₁:∀ p∈S,p.Prime:=fun p hp => (Prefix.mem (by omega) hp).1
 have hh:=hhead U fun p hp => ⟨h₁ _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
 have hh':0<ratio U:=ratio_pos fun p hp => (h₁ _ (mem_filter.mp hp).1).one_lt
 have ht:=tail (s:=T) w hj hd he ha ha₂ (fun q hq =>
   ⟨(mem_filter.mp hq).1,lt_of_not_ge (mem_filter.mp hq).2⟩)
 have ht':∀ q∈T,1<q:=fun q hq => (h₁ _ (mem_filter.mp hq).1).one_lt
 have hx:(∑ q∈T,(q:ℝ)⁻¹)<1-b:=by
   apply lt_of_mul_lt_mul_left _ (castPos (α:=ℝ) a)
   rw[castMul,←mul_assoc] at ht
   rw[mul_comm (a:ℝ) (1-b)]
   exact ht.trans_le hcost
 have hm:b*ratio T≤1:=by
   rw[mul_comm]
   exact (mul_le_mul_of_nonneg_left (by linarith only[hx]) (ratio_pos ht').le).trans
     (loss ht')
 have hq:=Size.ratio_bound hn hj
 rw[show ratio (support (2*n))=ratio U*ratio T from
   (prod_filter_mul_prod_filter_not S (fun p => p≤a^2) (fun p => (p:ℝ)/(p-1))).symm] at hq
 nlinarith only[mul_lt_mul_of_pos_left hq hb,mul_le_mul_of_nonneg_left hm hh'.le,hh]
lemma relative (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   29/32*(J:ℝ)<8+64*log (128*D*J:ℝ):=by
 let a:=128*D*J
 have hp:=Predecessors.quotient_pos w.gt hj
 have ha:2≤a:=by unfold a;nlinarith[Nat.mul_pos hd hp]
 have hu:1<a^2:=by nlinarith
 have ht:=split_bound (a:=a) (b:=29/32) w hj hd he
   (by unfold a;nlinarith) ha (by norm_num) (by unfold a;push_cast;linarith)
   (fun _ hs => euler hs hu)
 rw[castPow,log_pow] at ht
 unfold a at ht
 push_cast at ht
 linarith
lemma absolute (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   (J:ℝ)<840+76*log (D:ℝ):=by
 have ht:=relative w hj hd he
 have hp:=Predecessors.quotient_pos w.gt hj
 have hl:=log_le_sub_one_of_pos (show (0:ℝ)<(J:ℝ)/1024 by positivity)
 rw[log_div (by positivity) (by norm_num),show (1024:ℝ)=2^10 by norm_num,log_pow] at hl
 rw[log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
   show (128:ℝ)=2^7 by norm_num,log_pow] at ht
 push_cast at ht hl
 linarith only[ht,hl,log_two_lt_d9,log_natCast_nonneg D]
end NR.OrderCost
namespace NR.OrderCost
open Finset Real Balance Tower Deficit Cut
variable {n J C D:ℕ}
lemma majorants (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   C≤D*J∧(∀ p∈pool n C,p*2^(higher (pool n C) p).card≤D*J)∧
   (J:ℝ)<840+76*log (D:ℝ):=by
 refine ⟨?_,fun _ hp => base_payment (make_chain w hj hd he) hp,absolute w hj hd he⟩
 let P:=primes (2*n)
 have hu:0<R P:=prod_pos fun p h => (Tower.prime h).1.pos
 apply Nat.le_of_mul_le_mul_right _ hu
 rw[center_equation w hj he,mul_right_comm]
 exact mulL _ (Nielsen.upper _)
end NR.OrderCost
namespace NR.Triangle
open Finset Real Size
variable {L:ℝ} {N:ℕ} {s:Finset ℕ}
noncomputable def piece (L:ℝ) (x:ℕ):=(L-log x)/x
lemma positive (h:log N≤L) (_hx:0<N):0≤piece L N:=
 div_nonneg (sub_nonneg.mpr h) (castPos _)
lemma jump (hn:0<N):(1:ℝ)/(N+1)≤log ((N:ℝ)+1)-log N:=by
 have hu:(0:ℝ)<N:=by positivity
 have ht:=log_le_sub_one_of_pos (show (0:ℝ)<(N:ℝ)/(N+1) by positivity)
 rw[log_div (by positivity) (by positivity)] at ht
 have hh:(N:ℝ)/(N+1)+1/(N+1)=1:=by field_simp
 linarith
lemma step (hn:0<N) (h:log ((N:ℝ)+1)≤L):
   2*piece L (N+1)≤(L-log (N:ℝ))^2-(L-log ((N:ℝ)+1))^2:=by
 have hv:=mul_le_mul_of_nonneg_left (jump hn) (sub_nonneg.mpr h)
 rw[piece,Nat.cast_add,castOne,←mul_one_div]
 nlinarith only[hv,sq_nonneg (log ((N:ℝ)+1)-log N)]
lemma partial_sum (hn:0<N) (h:log N≤L):
   2*(∑ i∈Icc 1 N,piece L i)≤2*L+L^2-(L-log (N:ℝ))^2:=by
 induction N,hn using Nat.le_induction with
 | base => simp[piece]
 | succ N hn ih =>
   rw[Nat.cast_add,castOne] at h ⊢
   have hh:=ih ((log_le_log (by positivity) (by linarith:(N:ℝ)≤N+1)).trans h)
   have hv:=step hn h
   rw[show Icc 1 (N+1)=insert (N+1) (Icc 1 N) by
         ext i;simp;omega,sum_insert (by simp)]
   linarith
lemma upper (hL:0≤L) (hs:∀ x∈s,0<x∧log x≤L):
   2*(∑ i∈s,piece L i)≤2*L+L^2:=by
 rcases s.eq_empty_or_nonempty with h|h
 · rw[h,sum_empty,mul_zero];positivity
 let N:=s.max' h
 have hh:=hs N (max'_mem _ _)
 have ht:s ⊆ Icc 1 N:=fun x hx => mem_Icc.mpr ⟨(hs _ hx).1,le_max' _ _ hx⟩
 have hu:(∑ i∈s,piece L i)≤∑ i∈Icc 1 N,piece L i:=by
   apply sum_le_sum_of_subset_of_nonneg ht
   intro x hx _
   obtain ⟨hx,hv⟩:=mem_Icc.mp hx
   exact positive ((log_le_log (by positivity) (by exact_mod_cast hv:(x:ℝ)≤N)).trans hh.2) hx
 linarith only[hu,partial_sum hh.1 hh.2,sq_nonneg (L-log N)]
end NR.Triangle
namespace NR.Triangle
open Finset Real Size
variable {L:ℝ} {N p:ℕ} {s t u:Finset ℕ}
noncomputable def mean (s:Finset ℕ):=∑ p∈s,log p/(p-1)
noncomputable def target (s:Finset ℕ) (L:ℝ):=ratio s*(L-mean s)
lemma recurrence (hp:1<p) (hm:p∈s):
   target s L=target (s.erase p) L+target s (L-log p)/p:=by
 have hp₁:(1:ℝ)<p:=by exact_mod_cast hp
 have hp₀:(0:ℝ)<p:=by linarith
 have hd:(0:ℝ)<p-1:=by linarith
 have hr:ratio s=((p:ℝ)/(p-1))*ratio (s.erase p):=(mul_prod_erase _ _ hm).symm
 have ht:mean s=log p/((p:ℝ)-1)+mean (s.erase p):=(add_sum_erase _ _ hm).symm
 unfold target
 rw[hr,ht]
 field_simp
 ring
def lower (s:Finset ℕ) (L:ℝ):Prop:=
 ∃ t:Finset ℕ,(∀ x∈t,0<x∧log x≤L∧x.primeFactors⊆s)∧
   target s L≤∑ x∈t,piece L x
lemma split (hp:p.Prime) (hm:p∈s)
   (ht:lower (s.erase p) L) (hu:lower s (L-log p)):lower s L:=by
 obtain ⟨t,ht,ht'⟩:=ht
 obtain ⟨u,hu,hu'⟩:=hu
 let f:=fun x => p*x
 have hd:Disjoint t (u.image f):=by
   apply disjoint_left.mpr
   intro x hx hy
   obtain ⟨y,hy,rfl⟩:=mem_image.mp hy
   have hv:=ht _ hx
   exact notMem_erase p s (hv.2.2 (memPF.mpr ⟨hp,dvd_mul_right _ _,hv.1.ne'⟩))
 have hlog (x) (hx:x∈u):log (f x)=log p+log x:=by
   have hv:=(hu x hx).1
   have hh:=hp.pos
   rw[show f x=p*x from rfl,castMul,log_mul (by positivity) (by positivity)]
 refine ⟨t∪u.image f,?_,?_⟩
 · intro x hx
   rcases mem_union.mp hx with h|h
   · obtain ⟨h₁,h₂,h₃⟩:=ht x h
     exact ⟨h₁,h₂,h₃.trans (erase_subset _ _)⟩
   obtain ⟨x,hy,rfl⟩:=mem_image.mp h
   obtain ⟨h₁,h₂,h₃⟩:=hu _ hy
   refine ⟨Nat.mul_pos hp.pos h₁,by rw[hlog x hy];linarith,?_⟩
   intro q hq
   have hq':=pfPrime hq
   rcases hq'.dvd_mul.mp (show q∣p*x from pfDvd hq) with h|h
   · rwa[(Nat.prime_dvd_prime_iff_eq hq' hp).mp h]
   exact h₃ (memPF.mpr ⟨hq',h,h₁.ne'⟩)
 have hi:Set.InjOn f (u:Set ℕ):=fun _ _ _ _ h => cancelL hp.pos h
 rw[recurrence hp.one_lt hm,sum_union hd,sum_image hi]
 apply add_le_add ht'
 apply (div_le_div_of_nonneg_right hu' (castPos p)).trans
 rw[sum_div]
 exact le_of_eq (sum_congr rfl fun x hx => by
   have hh:=hp.pos
   have hh':=(hu x hx).1
   rw[piece,piece,hlog x hx,show f x=p*x from rfl,castMul]
   field_simp
   ring)
end NR.Triangle
namespace NR.Triangle
open Finset Real Size
variable {L:ℝ} {N p:ℕ} {s t u:Finset ℕ}
lemma mean_nonneg (hs:∀ p∈s,p.Prime):0≤ mean s:=by
 refine sum_nonneg ?_
 intro p hp
 have h:(1:ℝ)<p:=by exact_mod_cast (hs p hp).one_lt
 exact div_nonneg (log_natCast_nonneg _) (sub_nonneg.mpr h.le)
lemma small (hs:∀ p∈s,p.Prime) (hL:L≤0):lower s L:=by
 refine ⟨∅,by simp,?_⟩
 rw[sum_empty]
 exact mul_nonpos_of_nonneg_of_nonpos (ratio_pos fun _ h => (hs _ h).one_lt).le
   (sub_nonpos.mpr (hL.trans (mean_nonneg hs)))
lemma finite_lower (hs:∀ p∈s,p.Prime) (hL:L≤N*log 2):lower s L:=by
 induction N generalizing s L with
 | zero => exact small hs (by simpa using hL)
 | succ N ih =>
   induction s using Finset.strongInductionOn with
   | _ s recs =>
     rcases s.eq_empty_or_nonempty with he|⟨p,hp⟩
     · rw[he]
       rcases le_total L 0 with h|h
       · exact small (by simp) h
       exact ⟨{1},by simp[h],by simp[target,ratio,mean,piece]⟩
     have hh:=hs p hp
     have ht:log 2≤log p:=log_le_log (by norm_num) (by exact_mod_cast hh.two_le)
     apply split hh hp
     · exact recs _ (erase_ssubset hp) (fun q hq => hs q (mem_erase.mp hq).2)
     apply ih hs
     push_cast at hL
     linarith
lemma truncation (hs:∀ p∈s,p.Prime) (hL:0≤L):
   2*ratio s*(L-mean s)≤2*L+L^2:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (L/log 2)
 obtain ⟨t,ht,hu⟩:=finite_lower hs
   ((div_lt_iff₀ (log_pos (by norm_num:(1:ℝ)<2))).mp hN).le
 rw[mul_assoc]
 exact (mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℝ)≤2)).trans
   (upper hL fun x hx => ⟨(ht x hx).1,(ht x hx).2.1⟩)
lemma ratio_mean (hs:∀ p∈s,p.Prime):ratio s≤2*mean s+2:=by
 have hm:=mean_nonneg hs
 have hp:=(ratio_pos (s:=s) fun _ h => (hs _ h).one_lt).le
 have ht:=truncation (L:=2*mean s+1) hs (by linarith)
 by_contra! h
 nlinarith only[ht,mul_lt_mul_of_pos_right h (by linarith only[hm]:0< mean s+1)]
end NR.Triangle
namespace NR.Triangle
open Finset Real Size
variable {K p:ℕ} {s:Finset ℕ}
noncomputable def loose (p:ℕ):ℝ:=(log p+2)/p
lemma loose_step (hp:1<p):
   log p/((p:ℝ)-1)-log p/p≤loose (p-1)-loose p:=by
 have h:(1:ℝ)<p:=by exact_mod_cast hp
 have h₀:(0:ℝ)<p:=by linarith
 have h₁:(0:ℝ)<p-1:=by linarith
 have hx:=log_le_sub_one_of_pos (show (0:ℝ)<(p:ℝ)/(p-1) by positivity)
 rw[log_div (by positivity) (by positivity),show (p:ℝ)/(p-1)-1=1/(p-1) by field_simp;ring] at hx
 have ht:(p:ℝ)≤2*(p-1):=by
   have:(2:ℝ)≤p:=by exact_mod_cast hp
   linarith
 have hv:(log p-log ((p:ℝ)-1))*p≤2:=((mul_le_mul_of_nonneg_right hx h₀.le).trans
   (by rw[one_div,inv_mul_eq_div];exact (div_le_iff₀ h₁).mpr ht))
 unfold loose
 rw[castSub hp.le,castOne]
 field_simp
 linarith
lemma loose_interval (hk:0<K):
   (∑ p∈Icc 2 K,(loose (p-1)-loose p))=2-loose K:=by
 induction K,hk using Nat.le_induction with
 | base => norm_num[loose]
 | succ K hk ih =>
   rw[sum_Icc_succ_top (by omega),addSub,ih]
   ring
lemma difference (hs:∀ p∈s,p.Prime∧p≤K) (hk:0<K):
   mean s≤(∑ p∈s,log (p:ℝ)/p)+2:=by
 have hsub:s ⊆ Icc 2 K:=fun p hp => mem_Icc.mpr ⟨(hs p hp).1.two_le,(hs p hp).2⟩
 have hu (p:ℕ) (hp:p∈Icc 2 K):0≤loose (p-1)-loose p:=by
   have hx:1<p:=(mem_Icc.mp hp).1
   have h:(1:ℝ)<p:=by exact_mod_cast hx
   exact (sub_nonneg.mpr (div_le_div_of_nonneg_left (log_natCast_nonneg p)
     (by linarith) (by linarith))).trans (loose_step hx)
 rw[mean,←sub_le_iff_le_add',←sum_sub_distrib]
 apply (sum_le_sum (fun p hp => loose_step (hs p hp).1.one_lt)).trans
 apply (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hu p hp)).trans
 rw[loose_interval hk]
 exact sub_le_self _ (div_nonneg (add_nonneg (log_natCast_nonneg K) (by norm_num))
   (castPos K))
end NR.Triangle
namespace NR.Triangle
open Finset Real Size
variable {K p:ℕ} {s:Finset ℕ}
lemma primorial_cost (hs:∀ p∈s,p.Prime∧p≤K):
   (∏ p∈s,p^(K/p+1))≤K^K*4^K:=by
 simp_rw [pow_succ,prod_mul_distrib]
 have hsub:s ⊆ (range (K+1)).filter prN:=fun p hp =>
   mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2),(hs p hp).1⟩
 have hx:(∏ p∈s,p)∣primorial K:=prod_dvd_prod_of_subset _ _ _ hsub
 exact mulBoth ((leDvd (Nat.factorial_pos K) (cost_factorial hs)).trans
   (Nat.factorial_le_pow K))
   ((leDvd (primorial_pos _) hx).trans (primorial_le_four_pow K))
lemma log_price (hs:∀ p∈s,p.Prime∧p≤K) (hk:0<K):
   (∑ p∈s,log (p:ℝ)/p)≤log (K:ℝ)+log 4:=by
 have hp:∀ p∈s,0<(p:ℝ):=fun p h => by exact_mod_cast (hs p h).1.pos
 have hh:(∏ p∈s,(p:ℝ)^(K/p+1))≤(K:ℝ)^K*4^K:=by exact_mod_cast primorial_cost hs
 have ht:=log_le_log (prod_pos fun p h => pow_pos (hp p h) _) hh
 rw[log_prod (fun p h => (pow_pos (hp p h) _).ne'),
   log_mul (by positivity) (by positivity),log_pow,log_pow,←mul_add] at ht
 apply le_of_mul_le_mul_left _ (show 0<(K:ℝ) by positivity)
 apply le_trans _ ht
 rw[mul_sum]
 apply sum_le_sum
 intro p h
 have hv:K≤(K/p+1)*p:=by rw[add_mul,one_mul];exact (Nat.lt_div_mul_add (a:=K) (hs p h).1.pos).le
 have hu:(K:ℝ)/p≤((K/p+1:ℕ):ℝ):=(div_le_iff₀ (hp p h)).mpr (by exact_mod_cast hv)
 rw[log_pow,show (K:ℝ)*(log (p:ℝ)/p)=(K:ℝ)/p*log p by ring]
 exact mul_le_mul_of_nonneg_right hu (log_natCast_nonneg p)
lemma euler (hs:∀ p∈s,p.Prime∧p≤K) (hk:0<K):
   ratio s≤2*log (K:ℝ)+9:=by
 have hh:=ratio_mean (s:=s) fun p h => (hs p h).1
 have hx:=difference hs hk
 have hu:=log_price hs hk
 rw[show (4:ℝ)=2^2 by norm_num,log_pow] at hu
 push_cast at hu
 linarith only[hh,hx,hu,log_two_lt_d9]
end NR.Triangle
namespace NR.Triangle
open Finset Real Balance Deficit Prefix OrderCost
variable {n J C D:ℕ}
lemma relative (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   29/32*(J:ℝ)<18+8*log (128*D*J:ℝ):=by
 let a:=128*D*J
 have hp:=Predecessors.quotient_pos w.gt hj
 have ha:2≤a:=by unfold a;nlinarith[Nat.mul_pos hd hp]
 have hu:1<a^2:=by nlinarith
 have ht:=split_bound (a:=a) (b:=29/32) w hj hd he
   (by unfold a;nlinarith) ha (by norm_num) (by unfold a;push_cast;linarith)
   (fun _ hs => Triangle.euler hs (by omega:0<a^2))
 rw[castPow,log_pow] at ht
 unfold a at ht
 push_cast at ht
 linarith
lemma absolute (w:Bad n) (hj:QuotientAt (2*n) J) (hd:0<D)
   (he:D*(sigma (2*n-1)*sigma (2*n+1))=n*n*C):
   (J:ℝ)<104+10*log (D:ℝ):=by
 have ht:=relative w hj hd he
 have hp:=Predecessors.quotient_pos w.gt hj
 have hl:=log_le_sub_one_of_pos (show (0:ℝ)<(J:ℝ)/128 by positivity)
 rw[log_div (by positivity) (by norm_num),show (128:ℝ)=2^7 by norm_num,log_pow] at hl
 rw[log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
   show (128:ℝ)=2^7 by norm_num,log_pow] at ht
 push_cast at ht hl
 linarith only[ht,hl,log_two_lt_d9,log_natCast_nonneg D]
end NR.Triangle
namespace NR.Triangle
open Finset Predecessors OddPower OddCover
variable {n p t a q i j:ℕ} {s:Finset ℕ} {V:List ℕ}
def initialPairs (p t:ℕ):Prop:=
 4≤p∧9≤t∧p≠t∧∀ a∈[1,3],∀ i∈List.range 7,∀ j∈List.range 5,
   let u:=a*(p^i*t^j)
   let x:=Nat.sqrt u
   x^2+(x+1)=u→ x%2=1→ x.Prime→ x=3
instance (p t:ℕ):Decidable (initialPairs p t):=by unfold initialPairs;infer_instance
lemma test13:initialPairs 7 13:=by decide +kernel
lemma test79:initialPairs 13 79:=by decide +kernel
lemma escapes (ht:initialPairs p t) (ha:a∈({1,3}:Finset ℕ))
   (hq:q.Prime) (ho:Odd q) (hne:q≠3)
   (he:block q 2=a*(p^i*t^j)):7≤ i∨5≤j:=by
 by_contra! h
 have hu:=ht.2.2.2 a (by simpa using ha) i (List.mem_range.mpr h.1)
   j (List.mem_range.mpr h.2)
 have hv:q^2+(q+1)=a*(p^i*t^j):=by
   rw[←he]
   norm_num[block,sum_range_succ]
   ring
 have hx:Nat.sqrt (a*(p^i*t^j))=q:=by
   rw[←hv,Nat.sqrt_add_eq' q (by have:=hq.two_le;omega:q+1≤q+q)]
 dsimp only at hu
 rw[hx] at hu
 exact hne (hu hv (oddMod.mp ho) hq)
lemma price (hp:4≤p) (ht:9≤t) (ha:0<a) (hq:2≤q)
   (he:block q 2=a*(p^i*t^j)):(q:ℝ)⁻¹≤2*term (1/2) (1/3) (i,j):=by
 apply OrderSum.compare (by decide:0<2) hq
   (show p^i*t^j≤block q 2 by rw[he];exact leMulL _ ha)
   (by unfold term;positivity)
 simp only[term,mul_pow,castMul,castPow]
 rw[mul_mul_mul_comm,pow_right_comm,pow_right_comm (1/3:ℝ),←mul_pow,←mul_pow]
 have hh:(4:ℝ)≤p:=by exact_mod_cast hp
 have hu:(9:ℝ)≤t:=by exact_mod_cast ht
 exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
lemma box75 (s:Finset (ℕ × ℕ)) (hs:∀ e∈s,7≤e.1∨5≤e.2):
   ∑ e∈s,term (1/2) (1/3) e≤5/100:=by
 refine (outside_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) s hs).trans ?_
 norm_num[sum_range_succ]
lemma both (ht:initialPairs p t) (ha:a∈({1,3}:Finset ℕ))
   (hs:∀ q∈s,q.Prime∧Odd q∧q≠3∧∃ i j:ℕ,block q 2=a*(p^i*t^j)):
   ∑ q∈s,(q:ℝ)⁻¹≤10/100:=by
 choose! f g h using fun q h => (hs q h).2.2.2
 let u:=fun q => (f q,g q)
 have hi:Set.InjOn u (s:Set ℕ):=by
   intro q hq x hx he
   have hh:block q 2=block x 2:=by
     rw[h q hq,h x hx,show f q=f x from congrArg Prod.fst he,
       show g q=g x from congrArg Prod.snd he]
   exact le_antisymm (le_of_not_gt fun hn => (block_mono (by decide:0<2) hn).ne hh.symm)
     (le_of_not_gt fun hn => (block_mono (by decide:0<2) hn).ne hh)
 have hv:=box75 (s.image u) (by
   intro e he
   obtain ⟨q,hq,rfl⟩:=mem_image.mp he
   obtain ⟨h₁,h₂,h₃,_⟩:=hs q hq
   exact escapes ht ha h₁ h₂ h₃ (h q hq))
 rw[sum_image hi] at hv
 have ha':0<a:=by simp at ha;omega
 have hb:=sum_le_sum (s:=s) (fun q hq => price ht.1 ht.2.1 ha' (hs q hq).1.two_le (h q hq))
 rw[←mul_sum] at hb
 exact hb.trans (by change 2*(∑ q∈s,term (1/2) (1/3) (u q))≤10/100;linarith)
end NR.Triangle
namespace NR.Triangle
open Finset Predecessors OddPower OddCover
variable {n p t a q i j K:ℕ} {s:Finset ℕ} {V P:List ℕ}
def sends (V:List ℕ) (p t:ℕ):=
 ∀ u∈V,3∣u-1→ u=p∨u=t
instance (V:List ℕ) (p t:ℕ):Decidable (sends V p t):=by unfold sends;infer_instance
lemma two (hp:p≠t) (h:sends V p t) (hs:singles V 3 q)
   (ha:part 3 (block q 2)=a):∃ i j:ℕ,block q 2=a*(p^i*t^j):=by
 let X:=rest 3 (block q 2)
 have hv:X.primeFactors ⊆ ({p,t}:Finset ℕ):=by
   intro u hu
   obtain ⟨hh,hd⟩:=mem_filter.mp (hs.1 hu)
   simpa using h _ (List.mem_toFinset.mp hh) hd
 have hl:1<X:=hs.2.1
 have hx:X=p^X.factorization p*t^X.factorization t:=by
   simpa[prod_insert,hp] using (Size.recover (by omega:0<X) hv).symm
 exact ⟨_,_,(part_rest 3 _).symm.trans (congrArg₂ (· * ·) ha hx)⟩
lemma shared (ht:initialPairs p t) (h:sends V p t)
   (v:Support K P V):Cost (n:=n) V 3 20:=by
 intro s hs
 let f:=fun q => part 3 (block q 2)
 have hm:∀ q∈s,f q∈({1,3}:Finset ℕ):=fun q h => (hs _ h).2.2.2
 rw[←sum_fiberwise_of_maps_to hm (fun q => (q:ℝ)⁻¹)]
 have hv (a) (ha:a∈({1,3}:Finset ℕ)):
     ∑ q∈s.filter (fun q => f q=a),(q:ℝ)⁻¹≤10/100:=by
   apply both ht ha
   intro q hq
   obtain ⟨h₁,h₂⟩:=mem_filter.mp hq
   obtain ⟨hl,hu⟩:=hs q h₁
   obtain ⟨hf,h₃⟩:=mem_filter.mp hl
   have hn:q≠3:=by
     intro he
     apply h₃
     intro u hu
     have hh:=pfPrime hu
     have hd:u∣2^2:=by rw[he] at hu;exact pfDvd hu
     rw[(Nat.prime_dvd_prime_iff_eq hh pr2).mp (hh.dvd_of_dvd_pow hd)]
     exact List.mem_toFinset.mpr v.two
   exact ⟨pfPrime hf,Cross.odd_side hf,hn,two ht.2.2.1 h hu h₂⟩
 have hh:=sum_le_sum hv
 rw[sum_pair (by decide:1≠(3:ℕ))] at hh ⊢
 norm_num at hh ⊢
 linarith
end NR.Triangle
namespace NR.Triangle
open Finset OddCover
variable {n K:ℕ} {s:Finset ℕ} {V P:List ℕ}
def extra (V:List ℕ):=13∈V∧(7∈V∨79∈V)
instance (V:List ℕ):Decidable (extra V):=by unfold extra;infer_instance
def pairOK (V:List ℕ):=sends V 7 13∨sends V 13 79
instance (V:List ℕ):Decidable (pairOK V):=by unfold pairOK;infer_instance
def fee (V:List ℕ):=if extra V then 20 else 0
def more (V:List ℕ) (L:List Entry):=
 if extra V then (3::L.map Entry.l) else L.map Entry.l
def TotalAt (K:ℕ) (P V:List ℕ) (L:List Entry) (E:List ℕ):Prop:=
 Support K P V∧Covers V (more V L)∧(extra V→ pairOK V)∧
   (∀ e∈L,Entry.ok V e)∧bill V L+fee V≤100∧
     CheckedAt (30000*(100-(bill V L+fee V))) K V E (OddCover.upper P [])
instance (K:ℕ) (P V:List ℕ) (L:List Entry) (E:List ℕ):Decidable (TotalAt K P V L E):=by
 unfold TotalAt;infer_instance
lemma total_at {L:List Entry} {E:List ℕ} (h:TotalAt K P V L E)
   (hs:s ⊆ (Prefix.side (2*n)).primeFactors)
   (hg:(K:ℝ)/4 < ∏ q∈s,rate q ((Prefix.side (2*n)).factorization q)) (hk':0<K)
   (ha:∀ q∈s,Limit n (OddCover.upper P []) q)
   (orders:∀ {q:ℕ} {A:List ℕ},q∈leaks n V→ Covers V A→∃ l∈A,singles V l q):
   False:=by
 classical
 obtain ⟨v,hc,hh,ho,hb,hk⟩:=h
 have hx:100*(∑ q∈leaks n V,(q:ℝ)⁻¹)≤((bill V L+fee V:ℕ):ℝ):=by
   by_cases hv:extra V
   · have ha:Cost (n:=n) V 3 20:=by
       rcases hh hv with h₁|h₁
       · exact shared test13 h₁ v
       exact shared test79 h₁ v
     rw[more,if_pos hv] at hc
     rw[←sum_filter_add_sum_filter_not (leaks n V) (singles V 3),mul_add,fee,if_pos hv,
       add_comm (bill V L),Nat.cast_add]
     refine add_le_add (ha _ fun q hq => mem_filter.mp hq) (collect (n:=n) v L ho ?_)
     intro q hq
     obtain ⟨h₁,h₂⟩:=mem_filter.mp hq
     obtain ⟨l,hl,h₃⟩:=orders h₁ hc
     exact ⟨h₁,l,(List.mem_cons.mp hl).resolve_left (fun he => h₂ (he ▸ h₃)),h₃⟩
   rw[more,if_neg hv] at hc
   rw[fee,if_neg hv,add_zero]
   exact collect (n:=n) v L ho fun q hq => ⟨hq,orders hq hc⟩
 refine certAt_subset hs hg hk' v hk ?_ (fun q h _ => ha q h)
 rw[castMul,castSub hb]
 norm_num at hx ⊢
 linarith only[hx]
def Total (K:ℕ) (P V:List ℕ) (L:List Entry):=TotalAt K P V L (initial V)
instance (K:ℕ) (P V:List ℕ) (L:List Entry):Decidable (Total K P V L):=by
 unfold Total;infer_instance
lemma total_subset {L:List Entry} (h:Total K P V L)
   (hs:s ⊆ (Prefix.side (2*n)).primeFactors)
   (hg:(K:ℝ)/4 < ∏ q∈s,rate q ((Prefix.side (2*n)).factorization q)) (hk':0<K)
   (ha:∀ q∈s,Limit n (OddCover.upper P []) q)
   (orders:∀ {q:ℕ} {A:List ℕ},q∈leaks n V→ Covers V A→∃ l∈A,singles V l q):
   False:=total_at h hs hg hk' ha orders
lemma total_cost {L:List Entry} (w:Data n K P) (h:Total K P V L):False:=
 total_subset h (Finset.Subset.refl _) w.gain w.pos
   (fun _ hq => basic w (by simp[Absences]) hq)
   (fun hq hc => cover_order w h.1 hq hc)
end NR.Triangle
namespace NR.Triangle
open OddCover SquareGap
def additional:List Entry:=[
 ⟨3,73,3,2,
   [8,72],
   [14,125]⟩,
 ⟨3,97,3,2,
   [9,96],
   [16,167]⟩,
 ⟨3,103,3,2,
   [9,102],
   [17,177]⟩,
 ⟨5,101,6,2,
   [0,9,31,100,319],
   [4,14,47,150,478]⟩,
 ⟨11,89,15,3,
   [0,0,3,5,9,14,23,36,56,88,139,218,342,535],
   [0,0,4,7,11,18,29,45,72,113,177,277,434,681]⟩,
 ⟨13,79,19,4,
   [0,0,0,4,6,8,12,18,26,38,54,78,113,163,235,338,
    487,702],
   [0,0,3,5,7,10,15,22,32,47,67,97,140,202,291,419,
    604,869]⟩,
 ⟨17,103,24,4,
   [0,0,0,3,4,5,7,10,13,18,24,32,43,57,77,102,
    137,183,245,328,438,585,782],
   [0,0,0,3,5,6,9,12,16,21,28,38,51,68,91,122,
    164,219,293,391,523,699,933]⟩,
 ⟨41,83,69,10,
   [0,0,0,0,0,0,0,0,0,0,3,3,4,4,5,5,
    6,7,8,9,10,11,12,14,15,17,19,22,24,27,30,34,
    38,42,47,53,59,66,74,82,92,103,115,129,144,161,179,200,
    224,250,279,312,348,389,435,486,542,606,677,756,844,943,1053,1176,
    1313,1467,1638,1829],
   [0,0,0,0,0,0,0,0,0,3,3,4,4,5,5,6,
    7,7,8,9,11,12,13,15,17,19,21,24,26,30,33,37,
    42,46,52,58,65,72,81,91,101,113,126,141,158,176,197,220,
    246,274,306,342,382,427,477,533,595,665,742,829,926,1034,1155,1290,
    1441,1609,1797,2007]⟩]
def select (V:List ℕ):=(schedule++additional).filter
 (fun e => decide (e.p∈V∧(e.l≠3∨¬extra V)))
def allowed (K:ℕ) (P:List ℕ):List ℕ:=
 P ++ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].filter fun p => decide (p∣K∧p∉P))
def Priced (K:ℕ) (P:List ℕ):Prop:=
 P=[]∨P=[3]∨P=[5]∨P=[7]∨
 Total K P (allowed K P) (select (allowed K P))
instance (K:ℕ) (P:List ℕ):Decidable (Priced K P):=by unfold Priced;infer_instance
def Band (t:ℕ):Prop:=
 21≤t→∀ u∈restore 6 (2*t) 2 [],u.1<104→ Priced (2*t) u.2
instance (t:ℕ):Decidable (Band t):=by unfold Band;infer_instance
set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
lemma bands:∀ t∈List.range 52,Band t:=by decide +kernel
end NR.Triangle
namespace NR.Triangle
open Finset Prefix SmoothCenter Tower Balance Deficit Routes Cut SquareGap OddCover
variable {n K J:ℕ}
lemma restored (w:Bad n) (hj:QuotientAt (2*n) J)
   (he:sigma (2*n-1)*sigma (2*n+1)=n*n*K):
   4<K∧2∣K∧K≤J∧J<104∧
     ∃ L,(J,L)∈SquareGap.restore 6 K 2 []∧Data n K L:=by
 let P:=primes (2*n)
 have hn:=w.gt
 have hx:1*(sigma (2*n-1)*sigma (2*n+1))=n*n*K:=by simpa using he
 obtain ⟨v,_⟩:=Multiplicity.setup w (by decide:0<1) (Nat.coprime_one_left K) hx
 have hl:4<K:=v.lower
 have hc:0<P.card:=by
   by_contra! h
   exact OddCover.small w (.inl (card_eq_zero.mp (by change P.card=0;omega)))
 have hv:2^P.card∣K:=v.twos
 have hK:K≤J:=by simpa using (OrderCost.majorants w hj (by decide:0<1) hx).1
 have hJ:J<104:=by
   have ht:=absolute w hj (by decide:0<1) hx
   norm_num at ht
   exact_mod_cast ht
 have ht:P.card≤6:=by
   by_contra! h
   have:2^7≤K:=(powR (by decide:0<2) h).trans
     (leDvd (by omega) hv)
   omega
 have hf:Feasible P K:=⟨v.primes,by simpa[P] using v.back⟩
 have hd:K*R P=W P*J:=by
   simpa[P] using OrderCost.center_equation w hj hx
 obtain ⟨L,hL,hm⟩:=SquareGap.complete (l:=[]) hf (by omega)
   (lo:=2) (fun p h => (hf.1 p h).2) ht hd
 have h₁:primes (2*n)=L.toFinset:=by simpa[P] using hL.symm
 have h₂:sigma (side (2*n))=n*n*K:=by
   rw[side,show (2*n)^2=4*n^2 by ring,sigma_identity hn,he]
 exact ⟨hl,dvd_trans (dvd_pow_self 2 hc.ne') hv,hK,hJ,L,hm,⟨w,by omega,h₁,h₂⟩⟩
lemma integral (w:Bad n) (he:sigma (2*n-1)*sigma (2*n+1)=n*n*K):False:=by
 by_cases hb:K≤40
 · exact OddCover.forty w he hb
 obtain ⟨J,hj⟩:=has_quotient w.cover
 obtain ⟨_,ht,hK,hJ,L,hL,h⟩:=restored w hj he
 obtain ⟨t,rfl⟩:=ht
 have hr:=bands t (List.mem_range.mpr (by omega)) (by omega) _ hL hJ
 change Priced (2*t) L at hr
 have hv:=h.center
 rcases hr with h'|h'|h'|h'|h'
 · exact OddCover.small w (.inl (by simpa[h'] using hv))
 · exact OddCover.small w (.inr (.inl (by simpa[h'] using hv)))
 · exact OddCover.small w (.inr (.inr (.inl (by simpa[h'] using hv))))
 · exact OddCover.small w (.inr (.inr (.inr (by simpa[h'] using hv))))
 exact total_cost h h'
end NR.Triangle
namespace NR

-- Full square coverage allows arbitrary neighbor multiplicities.
lemma full_square_coverage_original {n:ℕ} (hn:1<n)
   (hs:n^2∣sigma (4*n^2-1))
   (hc:(2*n^2).totient∣∑ r∈(4*n^2-1).divisors,r):(2*n-1).Prime:=by
 by_contra hl
 have hv:Covered n:=by
   change (2*n^2).totient∣sigma (4*n^2-1) at hc
   rwa[totient_identity hn,sigma_identity hn] at hc
 obtain ⟨K,hK⟩:=hs
 rw[sigma_identity hn,sq] at hK
 exact Triangle.integral ⟨hn,hv,hl⟩ hK
end NR

open NR
theorem OMA.solution : OMA.R_mo_461219_R2_H2_R3.H1 := by
  intro n J C D hn _ _ hJ hd _ he hc
  change sigma (4*n^2-1) = _ at hJ
  change D * sigma (4*n^2-1) = _ at he
  have hv : Covered n := by
    rw [totient_identity hn, sigma_identity hn] at hJ
    exact ⟨J,hJ⟩
  have w : Balance.Bad n := ⟨hn,hv,hc⟩
  have hj : QuotientAt (2*n) J := by
    rw [totient_identity hn, sigma_identity hn] at hJ
    unfold QuotientAt
    rw [hJ]
    ring
  have he0 := he
  rw [sigma_identity hn,sq] at he
  refine ⟨?_,(OrderCost.majorants w hj hd he).1,Triangle.absolute w hj hd he⟩
  by_contra! hd1
  have : D = 1 := by omega
  rw [this,one_mul] at he0
  exact hc (full_square_coverage_original hn ⟨C,he0⟩ ⟨J,hJ⟩)
