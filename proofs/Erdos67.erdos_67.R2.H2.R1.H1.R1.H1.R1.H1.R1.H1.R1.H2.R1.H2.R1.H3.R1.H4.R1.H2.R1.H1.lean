import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
section
open Finset Real MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
def H1:Prop:=
 ∃C:ℝ,0< C∧∀u h:ℝ,2≤ u → 2≤ h →
  (((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
   C*h/Real.log h
def H2:Prop:=
 ∃C x₀:ℝ,0< C∧∀x T M:ℝ,x₀≤ x → 1≤ T → T≤ Real.log x → 0≤ M →
  ∀h:ℕ → ℂ,h 1=1 →
  (∀m n:ℕ,Nat.Coprime m n → h (m*n)=h m*h n) →
  (∀n:ℕ,‖h n‖≤ 1) →
  (∀n:ℕ,2∣n∨3∣n → h n=0) →
  (∀τ:ℝ,|τ| ≤ T →
   M≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)) →
  ∫ y in Set.Icc (Real.exp 2) x,
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,h n‖/y ^2≤
    C*Real.log x*(Real.exp (-M)*(M+1)+1/T)
lemma prod_primes_Ioc_dvd_choose(m:ℕ):
  ∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p∣Nat.choose (2*m) m:=by
 have hsq:∀p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p∣Nat.choose (2*m) m:=by
  intro p hp
  simp only[Finset.mem_filter,Finset.mem_Ioc]at hp
  have h1:p∣(2*m).factorial:=hp.2.dvd_factorial.2 hp.1.2
  have h2:¬p∣m.factorial:=fun h=> by
   have:=hp.2.dvd_factorial.1 h;omega
  have h3:Nat.choose (2*m) m*(m.factorial*m.factorial)=(2*m).factorial:=by
   have:=Nat.choose_mul_factorial_mul_factorial (show m≤ 2*m by omega)
   have hsub:2*m -m=m:=by omega
   rw[hsub]at this
   linarith
  rw[← h3]at h1
  rcases hp.2.dvd_mul.1 h1 with h|h
  ·exact h
  ·exfalso
   rcases hp.2.dvd_mul.1 h with h'|h'<;> exact h2 h'
 exact Finset.prod_primes_dvd _ (fun p hp=> (Finset.mem_filter.mp hp).2.prime) hsq
lemma sum_log_primes_Ioc_le(m:ℕ):
  ∑p∈(Finset.Ioc m (2*m)).filter Nat.Prime,Real.log (p:ℝ)≤ (2*m:ℝ)*Real.log 2:=by
 by_cases hm:m=0
 ·subst hm;simp
 ·have hpos:0< Nat.choose (2*m) m:=Nat.choose_pos (by omega)
  have hdvd:=prod_primes_Ioc_dvd_choose m
  have hle_nat:∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p≤ Nat.choose (2*m) m:=
   Nat.le_of_dvd hpos hdvd
  have hchoose_le:Nat.choose (2*m) m≤ 2 ^(2*m):=by
   have h:=Nat.sum_range_choose (2*m)
   have hmem:m∈Finset.range (2*m+1):=Finset.mem_range.2 (by omega)
   exact(Finset.single_le_sum (fun _ _=> Nat.zero_le _) hmem).trans h.le
  have hprod_le:((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ)≤ (2:ℝ) ^(2*m):=by
   exact_mod_cast hle_nat.trans hchoose_le
  have hprod_pos:(0:ℝ)< ((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ):=by
   rw[Nat.cast_prod]
   exact Finset.prod_pos fun p hp=> by
    have:=(Finset.mem_filter.mp hp).2.pos
    positivity
  have hlog:=Real.log_le_log hprod_pos hprod_le
  rw[Nat.cast_prod,Real.log_prod (fun p hp=> by
   have:=(Finset.mem_filter.mp hp).2.pos;positivity),Real.log_pow]at hlog
  simpa[Nat.cast_mul] using hlog
lemma chebyshev_theta_le(N:ℕ):
  ∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)≤ 4*(N:ℝ):=by
 have hlog2_pos:0< Real.log 2:=Real.log_pos (by norm_num)
 have hlog2_le:Real.log 2≤ 1:=by
  linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
 suffices∀n:ℕ,∑p∈(Finset.Icc 1 n).filter Nat.Prime,Real.log (p:ℝ)≤ 4*Real.log 2*(n:ℝ) by
  have h:=this N
  have hN:(0:ℝ)≤ N:=Nat.cast_nonneg N
  nlinarith
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
  by_cases hn:n≤ 1
  ·have hempty:(Finset.Icc 1 n).filter Nat.Prime=∅:=by
    ext p;simp only[Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false,not_and]
    intro _ hp;have:=hp.two_le;omega
   rw[hempty,Finset.sum_empty]
   positivity
  ·push_neg at hn
   set m:=n/2 with hm_def
   have hm_lt:m< n:=by omega
   have hlog_nonneg:∀p:ℕ,0≤ Real.log (p:ℝ):=fun p=> by
    by_cases hp0:p=0
    ·subst hp0;simp
    ·exact Real.log_nonneg (by exact_mod_cast (by omega:1≤ p))
   by_cases heven:Even n
   ·have hn2m:n=2*m:=by rcases heven with⟨k,rfl⟩;omega
    have hsub:(Finset.Icc 1 n).filter Nat.Prime⊆
      (Finset.Icc 1 m).filter Nat.Prime∪(Finset.Ioc m (2*m)).filter Nat.Prime:=by
     intro p hp
     simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]at hp ⊢
     by_cases hpm:p≤ m
     ·left;exact⟨⟨hp.1.1,hpm⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have h1:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=> hlog_nonneg p)
    have h2:∑p∈(Finset.Icc 1 m).filter Nat.Prime∪(Finset.Ioc m (2*m)).filter Nat.Prime,Real.log (p:ℝ)=
      (∑p∈(Finset.Icc 1 m).filter Nat.Prime,Real.log (p:ℝ))+
      (∑p∈(Finset.Ioc m (2*m)).filter Nat.Prime,Real.log (p:ℝ)):=
     Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2=> by
      simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]at h1 h2;omega)
    have hih:=ih m hm_lt
    have hioc:=sum_log_primes_Ioc_le m
    have hcast:(n:ℝ)=2*(m:ℝ):=by exact_mod_cast hn2m
    nlinarith
   ·have hn2m1:n=2*m+1:=by
     rw[Nat.not_even_iff_odd,Nat.odd_iff]at heven;omega
    have hsub:(Finset.Icc 1 n).filter Nat.Prime⊆
      (Finset.Icc 1 (m+1)).filter Nat.Prime∪(Finset.Ioc (m+1) (2*(m+1))).filter Nat.Prime:=by
     intro p hp
     simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]at hp ⊢
     by_cases hpm:p≤ m+1
     ·left;exact⟨⟨hp.1.1,hpm⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have hm1_lt:m+1< n:=by omega
    have h1:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=> hlog_nonneg p)
    have h2:∑p∈(Finset.Icc 1 (m+1)).filter Nat.Prime∪(Finset.Ioc (m+1) (2*(m+1))).filter Nat.Prime,Real.log (p:ℝ)=
      (∑p∈(Finset.Icc 1 (m+1)).filter Nat.Prime,Real.log (p:ℝ))+
      (∑p∈(Finset.Ioc (m+1) (2*(m+1))).filter Nat.Prime,Real.log (p:ℝ)):=
     Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2=> by
      simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]at h1 h2;omega)
    have hih:=ih (m+1) hm1_lt
    have hioc:=sum_log_primes_Ioc_le (m+1)
    have hcast:(n:ℝ)=2*(m:ℝ)+1:=by exact_mod_cast hn2m1
    push_cast at hih hioc
    have hm1:(1:ℝ)≤ (m:ℝ):=by exact_mod_cast (by omega:1≤ m)
    nlinarith
lemma harmonic_le_log_add_one(N:ℕ) (hN:1≤ N):
  ∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 induction N with
 | zero=> omega
 | succ m ih=>
  by_cases hm:m=0
  ·subst hm;simp
  ·have hm1:1≤ m:=by omega
   have hIcc:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
    ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
   rw[hIcc,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)]
   have hih:=ih hm1
   have hm_pos:(0:ℝ)< (m:ℝ):=by positivity
   have hm1_pos:(0:ℝ)< (m:ℝ)+1:=by positivity
   have hlog:Real.log ((m:ℝ)/((m:ℝ)+1))≤ (m:ℝ)/((m:ℝ)+1) -1:=
    Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
   rw[Real.log_div hm_pos.ne' hm1_pos.ne']at hlog
   have hdiff:(m:ℝ)/((m:ℝ)+1) -1=-(1/((m:ℝ)+1)):=by
    field_simp[hm1_pos.ne'];ring
   push_cast
   linarith
lemma sum_log_prime_div_le(N:ℕ) (hN:1≤ N):
  ∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)≤
   4*(Real.log (N:ℝ)+2):=by
 let a:ℕ → ℝ:=fun n=> if Nat.Prime n then Real.log (n:ℝ) else 0
 let A:ℕ → ℝ:=fun k=>∑n∈Finset.Icc 1 k,a n
 have hA_eq:∀k:ℕ,A k=∑p∈(Finset.Icc 1 k).filter Nat.Prime,Real.log (p:ℝ):=by
  intro k;simp only[A,a,Finset.sum_filter]
 have hA_le:∀k:ℕ,A k≤ 4*(k:ℝ):=fun k=> by rw[hA_eq];exact chebyshev_theta_le k
 have hsum_eq:∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)=
   ∑n∈Finset.Icc 1 N,a n/(n:ℝ):=by
  rw[Finset.sum_filter];refine Finset.sum_congr rfl fun n _=> ?_
  simp only[a];split_ifs<;> simp
 rw[hsum_eq]
 have habel:∀M:ℕ,1≤ M →
   ∑n∈Finset.Icc 1 M,a n/(n:ℝ)=
    A M/(M:ℝ)+∑n∈Finset.Icc 1 (M -1),A n*(1/(n:ℝ) -1/((n:ℝ)+1)):=by
  intro M hM
  induction M with
  | zero=> omega
  | succ m ih=>
   by_cases hm:m=0
   ·subst hm;simp[A]
   ·have hm1:1≤ m:=by omega
    have hIcc1:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
     ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    have hIcc2:Finset.Icc 1 m=insert m (Finset.Icc 1 (m -1)):=by
     ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    rw[hIcc1,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih hm1]
    have hAm:A (m+1)=A m+a (m+1):=by
     simp only[A];rw[hIcc1,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)];ring
    have hsub:m+1 -1=m:=by omega
    rw[hsub,hIcc2,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),hAm]
    push_cast;ring
 rw[habel N hN]
 have h1:A N/(N:ℝ)≤ 4:=by
  rw[div_le_iff₀ (by positivity:(0:ℝ)< N)]
  exact hA_le N
 have h2:∑n∈Finset.Icc 1 (N -1),A n*(1/(n:ℝ) -1/((n:ℝ)+1))≤
   4*∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by
  calc∑n∈Finset.Icc 1 (N -1),A n*(1/(n:ℝ) -1/((n:ℝ)+1))
      ≤∑n∈Finset.Icc 1 (N -1),(4*(n:ℝ))*(1/((n:ℝ)*((n:ℝ)+1))):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        have hn1:(0:ℝ)< (n:ℝ):=by have:=(Finset.mem_Icc.mp hn).1;positivity
        have hdiff:1/(n:ℝ) -1/((n:ℝ)+1)=1/((n:ℝ)*((n:ℝ)+1)):=by
          field_simp[hn1.ne',(by positivity:(n:ℝ)+1≠0)];ring
        rw[hdiff]
        exact mul_le_mul_of_nonneg_right (hA_le n) (by positivity)
    _≤∑n∈Finset.Icc 1 (N -1),4*(1/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        have hn1:(0:ℝ)< (n:ℝ):=by have:=(Finset.mem_Icc.mp hn).1;positivity
        have hmul:(4*(n:ℝ))*(1/((n:ℝ)*((n:ℝ)+1)))=4/((n:ℝ)+1):=by
          field_simp[hn1.ne',(by positivity:(n:ℝ)+1≠0)]
        rw[hmul]
        have:4/((n:ℝ)+1)≤ 4/(n:ℝ):=by gcongr;linarith
        rwa[mul_one_div]
    _≤∑n∈Finset.Icc 1 N,4*(1/(n:ℝ)):=by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> by positivity)
        intro n hn;simp only[Finset.mem_Icc]at hn ⊢;omega
    _=4*∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by rw[← Finset.mul_sum]
 have hharm:=harmonic_le_log_add_one N hN
 linarith
lemma sum_inv_prime_tail_le(x y:ℝ) (hx:Real.exp 4≤ x)
  (hy:x ^(3/4:ℝ)≤ y):
  ∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),(1:ℝ)/(p:ℝ)≤ 16:=by
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 4) hx
 have hlogx_ge:4≤ Real.log x:=by
  have:=Real.log_le_log (Real.exp_pos 4) hx
  rwa[Real.log_exp]at this
 have hN1:1≤ ⌊x⌋₊:=Nat.le_floor (by norm_num;linarith[Real.add_one_le_exp 4])
 have hlogy_ge:(3/4:ℝ)*Real.log x≤ Real.log y:=by
  have h1:=Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy
  rwa[Real.log_rpow hx_pos]at h1
 have hstep:∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),(1:ℝ)/(p:ℝ)≤
   (1/((3/4:ℝ)*Real.log x))*
    ∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ):=by
  rw[Finset.mul_sum]
  calc∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),(1:ℝ)/(p:ℝ)
      ≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),
          (1/((3/4:ℝ)*Real.log x))*(Real.log (p:ℝ)/(p:ℝ)):=by
        refine Finset.sum_le_sum fun p hp=> ?_
        simp only[Finset.mem_filter]at hp
        have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.1.pos
        have hlogp_ge:(3/4:ℝ)*Real.log x≤ Real.log (p:ℝ):=by
          have hy_pos:0< y:=lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy
          exact hlogy_ge.trans (Real.log_le_log hy_pos hp.2.2.le)
        have hden:0< (3/4:ℝ)*Real.log x:=by linarith
        calc(1:ℝ)/(p:ℝ)=(1/((3/4:ℝ)*Real.log x))*(((3/4:ℝ)*Real.log x)/(p:ℝ)):=by
              field_simp[hden.ne',hp_pos.ne']
          _≤ (1/((3/4:ℝ)*Real.log x))*(Real.log (p:ℝ)/(p:ℝ)):=by gcongr
    _≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (1/((3/4:ℝ)*Real.log x))*(Real.log (p:ℝ)/(p:ℝ)):=by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _=> ?_)
        · intro p hp;simp only[Finset.mem_filter]at hp ⊢;exact⟨hp.1,hp.2.1⟩
        · have:=(Finset.mem_filter.mp hp).2.one_le
          have:(0:ℝ)≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast this)
          positivity
 have hlogN_le:Real.log (⌊x⌋₊:ℝ)≤ Real.log x:=
  Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hx_pos.le)
 have hprime:=sum_log_prime_div_le ⌊x⌋₊ hN1
 have hden:0< (3/4:ℝ)*Real.log x:=by linarith
 calc∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),(1:ℝ)/(p:ℝ)
     ≤ (1/((3/4:ℝ)*Real.log x))*(4*(Real.log x+2)):=
       hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
   _≤ 16:=by
       rw[one_div,inv_mul_eq_div,div_le_iff₀ hden]
       linarith
lemma sum_log_div_sq_le(N:ℕ):
  ∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/((n:ℝ) ^2)≤ 4:=by
 have hterm:∀n:ℕ,2≤ n →
   Real.log (n:ℝ)/((n:ℝ) ^2)≤ 4*(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=by
  intro n hn
  have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
  have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
  have hsq_pos:0< Real.sqrt (n:ℝ):=Real.sqrt_pos.2 hn_pos
  have hsqm1_pos:0< Real.sqrt ((n -1:ℕ):ℝ):=Real.sqrt_pos.2 hnm1_pos
  have hlog_le:Real.log (n:ℝ)≤ 2*Real.sqrt (n:ℝ):=by
   have h1:Real.log (Real.sqrt (n:ℝ))≤ Real.sqrt (n:ℝ) -1:=
    Real.log_le_sub_one_of_pos hsq_pos
   have h2:Real.log (n:ℝ)=2*Real.log (Real.sqrt (n:ℝ)):=by
    conv_lhs=> rw[← Real.sq_sqrt hn_pos.le]
    rw[Real.log_pow];ring
   linarith
  have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by
   rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
  have hdiff_ge:1/(2*(n:ℝ)*Real.sqrt (n:ℝ))≤
    1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ):=by
   have hnum:Real.sqrt (n:ℝ) -Real.sqrt ((n -1:ℕ):ℝ)=
     1/(Real.sqrt (n:ℝ)+Real.sqrt ((n -1:ℕ):ℝ)):=by
    rw[eq_div_iff (by positivity)]
    have hsq1:Real.sqrt (n:ℝ) ^2=(n:ℝ):=Real.sq_sqrt hn_pos.le
    have hsq2:Real.sqrt ((n -1:ℕ):ℝ) ^2=(n:ℝ) -1:=by
     rw[Real.sq_sqrt hnm1_pos.le,hcast]
    nlinarith
   have hsum_le:Real.sqrt (n:ℝ)+Real.sqrt ((n -1:ℕ):ℝ)≤ 2*Real.sqrt (n:ℝ):=by
    have:Real.sqrt ((n -1:ℕ):ℝ)≤ Real.sqrt (n:ℝ):=
     Real.sqrt_le_sqrt (by rw[hcast];linarith)
    linarith
   have hprod_le:Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)≤ (n:ℝ):=by
    have:Real.sqrt ((n -1:ℕ):ℝ)≤ Real.sqrt (n:ℝ):=
     Real.sqrt_le_sqrt (by rw[hcast];linarith)
    calc Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)
        ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=by gcongr
      _=(n:ℝ):=Real.mul_self_sqrt hn_pos.le
   have hrew:1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)=
     (Real.sqrt (n:ℝ) -Real.sqrt ((n -1:ℕ):ℝ))/
      (Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)):=by
    field_simp[hsq_pos.ne',hsqm1_pos.ne']
   rw[hrew,hnum,div_div]
   refine one_div_le_one_div_of_le (by positivity) ?_
   calc(Real.sqrt (n:ℝ)+Real.sqrt ((n -1:ℕ):ℝ))*
           (Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ))
       ≤ (2*Real.sqrt (n:ℝ))*(n:ℝ):=by gcongr
     _=2*(n:ℝ)*Real.sqrt (n:ℝ):=by ring
  have hsq_eq:(n:ℝ) ^2=(n:ℝ)*Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=by
   rw[mul_assoc,Real.mul_self_sqrt hn_pos.le];ring
  have hstep1:Real.log (n:ℝ)/((n:ℝ) ^2)≤ 2/((n:ℝ)*Real.sqrt (n:ℝ)):=by
   calc Real.log (n:ℝ)/((n:ℝ) ^2)
       ≤ (2*Real.sqrt (n:ℝ))/((n:ℝ) ^2):=by gcongr
     _=2/((n:ℝ)*Real.sqrt (n:ℝ)):=by
         rw[hsq_eq];field_simp[hn_pos.ne',hsq_pos.ne']
  have hstep2:2/((n:ℝ)*Real.sqrt (n:ℝ))=4*(1/(2*(n:ℝ)*Real.sqrt (n:ℝ))):=by
   field_simp[hn_pos.ne',hsq_pos.ne'];ring
  linarith[mul_le_mul_of_nonneg_left hdiff_ge (by norm_num:(0:ℝ)≤ 4)]
 calc∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/((n:ℝ) ^2)
     ≤∑n∈Finset.Icc 2 N,4*(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=
       Finset.sum_le_sum fun n hn=> hterm n (Finset.mem_Icc.mp hn).1
   _=4*∑n∈Finset.Icc 2 N,(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=by
       rw[← Finset.mul_sum]
   _≤ 4:=by
       have htel:∀k:ℕ,1≤ k →
           ∑n∈Finset.Icc 2 k,(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ))=
             1 -1/Real.sqrt (k:ℝ):=by
         intro k hk
         induction k with
         | zero=> omega
         | succ j ihj=>
           by_cases hj:j=0
           · subst hj;simp
           · have hj1:1≤ j:=by omega
             have hI:Finset.Icc 2 (j+1)=insert (j+1) (Finset.Icc 2 j):=by
               ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
             rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ihj hj1]
             simp only[Nat.add_sub_cancel];ring
       by_cases hN1:1≤ N
       · rw[htel N hN1]
         have:0≤ 1/Real.sqrt (N:ℝ):=by positivity
         linarith
       · have hN0:N=0:=by omega
         subst hN0;simp
lemma sum_log_div_le(N:ℕ) (hN:1≤ N):
  ∑n∈Finset.Icc 1 N,Real.log ((N:ℝ)/(n:ℝ))≤ (N:ℝ):=by
 have hstep:∀k:ℕ,1≤ k →
   ((k:ℝ)*Real.log (k:ℝ) -(k:ℝ)) -
    (((k -1:ℕ):ℝ)*Real.log ((k -1:ℕ):ℝ) -((k -1:ℕ):ℝ))≤ Real.log (k:ℝ):=by
  intro k hk
  rcases eq_or_lt_of_le hk with rfl|hk2
  ·simp
  ·have hk_pos:(0:ℝ)< (k:ℝ):=by positivity
   have hkm1_pos:(0:ℝ)< ((k -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< k -1)
   have hcast:((k -1:ℕ):ℝ)=(k:ℝ) -1:=by
    rw[Nat.cast_sub (by omega:1≤ k),Nat.cast_one]
   have hlog:Real.log ((k:ℝ)/((k -1:ℕ):ℝ))≤ (k:ℝ)/((k -1:ℕ):ℝ) -1:=
    Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
   have hmul:((k -1:ℕ):ℝ)*Real.log ((k:ℝ)/((k -1:ℕ):ℝ))≤ 1:=by
    have h1:=mul_le_mul_of_nonneg_left hlog hkm1_pos.le
    have h2:((k -1:ℕ):ℝ)*((k:ℝ)/((k -1:ℕ):ℝ) -1)=1:=by
     field_simp[hkm1_pos.ne'];linarith[hcast]
    linarith
   rw[Real.log_div hk_pos.ne' hkm1_pos.ne']at hmul
   rw[hcast]at hmul ⊢
   linarith
 have htel:(N:ℝ)*Real.log (N:ℝ) -(N:ℝ)≤∑n∈Finset.Icc 1 N,Real.log (n:ℝ):=by
  have hsum:=Finset.sum_le_sum (s:=Finset.Icc 1 N) fun k hk=> hstep k (Finset.mem_Icc.mp hk).1
  have hleft:∀M:ℕ,∑k∈Finset.Icc 1 M,
    (((k:ℝ)*Real.log (k:ℝ) -(k:ℝ)) -
     (((k -1:ℕ):ℝ)*Real.log ((k -1:ℕ):ℝ) -((k -1:ℕ):ℝ)))=
    (M:ℝ)*Real.log (M:ℝ) -(M:ℝ):=by
   intro M
   induction M with
   | zero=> simp
   | succ m ih=>
    have hI:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
     ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih]
    simp only[Nat.add_sub_cancel];ring
  rw[hleft N]at hsum
  exact hsum
 have hrew:∑n∈Finset.Icc 1 N,Real.log ((N:ℝ)/(n:ℝ))=
   (N:ℝ)*Real.log (N:ℝ) -∑n∈Finset.Icc 1 N,Real.log (n:ℝ):=by
  have hN_pos:(0:ℝ)< (N:ℝ):=by positivity
  calc∑n∈Finset.Icc 1 N,Real.log ((N:ℝ)/(n:ℝ))
      =∑n∈Finset.Icc 1 N,(Real.log (N:ℝ) -Real.log (n:ℝ)):=
        Finset.sum_congr rfl fun n hn=>
          Real.log_div hN_pos.ne' (by have:=(Finset.mem_Icc.mp hn).1;positivity)
    _=(Finset.Icc 1 N).card*Real.log (N:ℝ) -∑n∈Finset.Icc 1 N,Real.log (n:ℝ):=by
        rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    _=(N:ℝ)*Real.log (N:ℝ) -∑n∈Finset.Icc 1 N,Real.log (n:ℝ):=by
        simp
 linarith
lemma norm_Ssum_le(h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1) (y:ℝ) (hy:0≤ y):
  ‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)‖≤ y:=by
 calc ‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)‖≤∑n∈Finset.Icc 1 ⌊y⌋₊,‖h n‖:=norm_sum_le _ _
   _≤∑_n∈Finset.Icc 1 ⌊y⌋₊,(1:ℝ):=Finset.sum_le_sum fun n _=> hh_bd n
   _=(⌊y⌋₊:ℝ):=by simp
   _≤ y:=Nat.floor_le hy
lemma norm_Ssum_sub_le(h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1) {w v:ℝ}
  (hw:0≤ w) (hwv:w≤ v):
  ‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖≤ ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖+(v -w)+1:=by
 have hsub:Finset.Icc 1 ⌊w⌋₊⊆Finset.Icc 1 ⌊v⌋₊:=by
  intro n hn;simp only[Finset.mem_Icc]at hn ⊢
  exact⟨hn.1,hn.2.trans (Nat.floor_mono hwv)⟩
 have hdiff:(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)=∑n∈Finset.Ioc ⌊w⌋₊ ⌊v⌋₊,h n:=by
  rw[← Finset.sum_sdiff hsub]
  have hsdiff:Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊=Finset.Ioc ⌊w⌋₊ ⌊v⌋₊:=by
   ext n;simp only[Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc];omega
  rw[hsdiff];ring
 have hnorm:‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖≤ (v -w)+1:=by
  rw[hdiff]
  calc ‖∑n∈Finset.Ioc ⌊w⌋₊ ⌊v⌋₊,h n‖
      ≤∑n∈Finset.Ioc ⌊w⌋₊ ⌊v⌋₊,‖h n‖:=norm_sum_le _ _
    _≤∑_n∈Finset.Ioc ⌊w⌋₊ ⌊v⌋₊,(1:ℝ):=Finset.sum_le_sum fun n _=> hh_bd n
    _=((⌊v⌋₊ -⌊w⌋₊:ℕ):ℝ):=by simp
    _=(⌊v⌋₊:ℝ) -(⌊w⌋₊:ℝ):=by rw[Nat.cast_sub (Nat.floor_mono hwv)]
    _≤ (v -w)+1:=by
        have h1:(⌊v⌋₊:ℝ)≤ v:=Nat.floor_le (hw.trans hwv)
        have h2:w -1< (⌊w⌋₊:ℝ):=by linarith[Nat.lt_floor_add_one w]
        linarith
 have htri:‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖≤ ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖+‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖:=by
  have:(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)=(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -((∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)):=by ring
  calc ‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖=‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -((∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n))‖:=by conv_lhs=> rw[this]
    _≤ ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖+‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖:=norm_sub_le _ _
 linarith
lemma norm_Ssum_mul_log_le(h:ℕ → ℂ)
  (hh_mul:∀m n:ℕ,Nat.Coprime m n → h (m*n)=h m*h n)
  (hh_bd:∀n:ℕ,‖h n‖≤ 1)
  (y:ℝ) (hy:2≤ y):
  ‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)‖*Real.log y≤
   ∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖+18*y:=by
 set N:=⌊y⌋₊ with hN_def
 have hN2:2≤ N:=Nat.le_floor hy
 have hN1:1≤ N:=by omega
 have hN_pos:(0:ℝ)< (N:ℝ):=by positivity
 have hN_le:(N:ℝ)≤ y:=Nat.floor_le (by linarith)
 have hy_lt:y< (N:ℝ)+1:=Nat.lt_floor_add_one y
 have hstep1:‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ) -∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)‖≤ 2*y:=by
  have hrew:(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ) -∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)=
    ∑n∈Finset.Icc 1 N,h n*((Real.log (y/(n:ℝ)):ℝ):ℂ):=by
   rw[← hN_def,Finset.sum_mul,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun n hn=> ?_
   have hn_pos:(0:ℝ)< (n:ℝ):=by have:=(Finset.mem_Icc.mp hn).1;positivity
   rw[Real.log_div (by linarith) hn_pos.ne'];push_cast;ring
  rw[hrew]
  calc ‖∑n∈Finset.Icc 1 N,h n*((Real.log (y/(n:ℝ)):ℝ):ℂ)‖
      ≤∑n∈Finset.Icc 1 N,‖h n*((Real.log (y/(n:ℝ)):ℝ):ℂ)‖:=norm_sum_le _ _
    _≤∑n∈Finset.Icc 1 N,Real.log (y/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        have hlog_nn:0≤ Real.log (y/(n:ℝ)):=Real.log_nonneg (by
          rw[one_le_div (by have:=(Finset.mem_Icc.mp hn).1;positivity)]
          exact(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans hN_le)
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hlog_nn]
        calc ‖h n‖*Real.log (y/(n:ℝ))≤ 1*Real.log (y/(n:ℝ)):=
              mul_le_mul_of_nonneg_right (hh_bd n) hlog_nn
          _=Real.log (y/(n:ℝ)):=one_mul _
    _=∑n∈Finset.Icc 1 N,(Real.log (y/(N:ℝ))+Real.log ((N:ℝ)/(n:ℝ))):=by
        refine Finset.sum_congr rfl fun n hn=> ?_
        have hn_pos:(0:ℝ)< (n:ℝ):=by have:=(Finset.mem_Icc.mp hn).1;positivity
        rw[← Real.log_mul (div_pos (by linarith) hN_pos).ne' (div_pos hN_pos hn_pos).ne']
        congr 1;field_simp[hN_pos.ne',hn_pos.ne']
    _=(N:ℝ)*Real.log (y/(N:ℝ))+∑n∈Finset.Icc 1 N,Real.log ((N:ℝ)/(n:ℝ)):=by
        rw[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul];simp
    _≤ (N:ℝ)*(y/(N:ℝ) -1)+(N:ℝ):=by
        have h1:=Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
        have h2:=mul_le_mul_of_nonneg_left h1 hN_pos.le
        linarith[sum_log_div_le N hN1]
    _=y:=by field_simp[hN_pos.ne'];ring
    _≤ 2*y:=by linarith
 have hstep2:∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)=
   ∑d∈Finset.Icc 1 N,(Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m):=by
  have h1:∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)=
    ∑n∈Finset.Icc 1 N,∑d∈Finset.Icc 1 N,if d∣n then (Λ d:ℂ)*h n else 0:=by
   refine Finset.sum_congr rfl fun n hn=> ?_
   have hn_pos:0< n:=(Finset.mem_Icc.mp hn).1
   have hn_le:n≤ N:=(Finset.mem_Icc.mp hn).2
   rw[← ArithmeticFunction.vonMangoldt_sum,Complex.ofReal_sum,Finset.mul_sum]
   conv_rhs=> rw[← Finset.sum_filter]
   refine Finset.sum_congr ?_ fun d _=> mul_comm _ _
   ext d;simp only[Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
   exact⟨fun⟨hdn,_⟩=> ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos,(Nat.le_of_dvd hn_pos hdn).trans hn_le⟩,hdn⟩,
       fun⟨_,hdn⟩=> ⟨hdn,hn_pos.ne'⟩⟩
  rw[h1,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd=> ?_
  have hd_pos:0< d:=(Finset.mem_Icc.mp hd).1
  rw[← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_bij (fun n _=> n/d) ?_ ?_ ?_ ?_
  ·intro n hn
   simp only[Finset.mem_filter,Finset.mem_Icc]at hn ⊢
   exact⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd_pos,Nat.div_le_div_right hn.1.2⟩
  ·intro n₁ hn₁ n₂ hn₂ heq
   simp only[Finset.mem_filter]at hn₁ hn₂
   rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq]
  ·intro m hm
   simp only[Finset.mem_Icc]at hm
   refine⟨d*m,?_,Nat.mul_div_cancel_left m hd_pos⟩
   simp only[Finset.mem_filter,Finset.mem_Icc]
   exact⟨⟨Nat.mul_pos hd_pos hm.1,(Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩,dvd_mul_right d m⟩
  ·intro n hn
   simp only[Finset.mem_filter]at hn
   rw[Nat.mul_div_cancel' hn.2]
 have hfloor_div:∀d:ℕ,0< d → N/d=⌊y/(d:ℝ)⌋₊:=by
  intro d hd
  have hd_pos:(0:ℝ)< (d:ℝ):=by positivity
  rw[eq_comm,Nat.floor_eq_iff (by positivity)]
  constructor
  ·rw[le_div_iff₀ hd_pos]
   have h1:(N/d:ℕ)*d≤ N:=Nat.div_mul_le_self N d
   have h2:((N/d:ℕ):ℝ)*(d:ℝ)≤ (N:ℝ):=by exact_mod_cast h1
   exact h2.trans hN_le
  ·rw[div_lt_iff₀ hd_pos]
   have h1:N< (N/d+1)*d:=by
    have:=Nat.lt_div_mul_add (a:=N) hd;linarith
   have h2:(N:ℝ)+1≤ ((N/d+1)*d:ℕ):=by exact_mod_cast h1
   push_cast at h2
   linarith
 have hprime_err:‖∑p∈(Finset.Icc 1 N).filter Nat.Prime,
   (Real.log (p:ℝ):ℂ)*(∑m∈Finset.Icc 1 (N/p),h (p*m) -h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n))‖≤ 8*y:=by
  calc ‖∑p∈(Finset.Icc 1 N).filter Nat.Prime,
          (Real.log (p:ℝ):ℂ)*(∑m∈Finset.Icc 1 (N/p),h (p*m) -h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n))‖
      ≤∑p∈(Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p:ℝ)*‖∑m∈Finset.Icc 1 (N/p),h (p*m) -h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖:=by
        refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp=> ?_)
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by
          have:=(Finset.mem_filter.mp hp).2.one_le;exact_mod_cast this))]
    _≤∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)*(2*y/((p:ℝ) ^2)):=by
        refine Finset.sum_le_sum fun p hp=> ?_
        have hp_pr:=(Finset.mem_filter.mp hp).2
        have hp_pos:0< p:=hp_pr.pos
        have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
        refine mul_le_mul_of_nonneg_left ?_ hlog_nn
        simp only[← hfloor_div p hp_pos,Finset.mul_sum,← Finset.sum_sub_distrib]
        have hfilt:∑m∈Finset.Icc 1 (N/p),(h (p*m) -h p*h m)=
            ∑m∈(Finset.Icc 1 (N/p)).filter (fun m=> p∣m),(h (p*m) -h p*h m):=by
          rw[Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _=> ?_
          split_ifs with hdvd
          · rfl
          · have hcop:Nat.Coprime p m:=hp_pr.coprime_iff_not_dvd.2 hdvd
            rw[hh_mul p m hcop,sub_self]
        rw[hfilt]
        calc ‖∑m∈(Finset.Icc 1 (N/p)).filter (fun m=> p∣m),(h (p*m) -h p*h m)‖
            ≤∑m∈(Finset.Icc 1 (N/p)).filter (fun m=> p∣m),‖h (p*m) -h p*h m‖:=
              norm_sum_le _ _
          _≤∑_m∈(Finset.Icc 1 (N/p)).filter (fun m=> p∣m),(2:ℝ):=by
              refine Finset.sum_le_sum fun m _=> ?_
              calc ‖h (p*m) -h p*h m‖≤ ‖h (p*m)‖+‖h p*h m‖:=norm_sub_le _ _
                _=‖h (p*m)‖+‖h p‖*‖h m‖:=by rw[norm_mul]
                _≤ 1+1*1:=by gcongr;exact hh_bd _;exact hh_bd _;exact hh_bd _
                _=2:=by norm_num
          _=2*(((Finset.Icc 1 (N/p)).filter (fun m=> p∣m)).card:ℝ):=by
              rw[Finset.sum_const,nsmul_eq_mul];ring
          _≤ 2*((N/(p*p):ℕ):ℝ):=by
              have hcard:((Finset.Icc 1 (N/p)).filter (fun m=> p∣m)).card≤ N/(p*p):=by
                have hbij:((Finset.Icc 1 (N/p)).filter (fun m=> p∣m)).card≤
                    (Finset.Icc 1 (N/(p*p))).card:=by
                  refine Finset.card_le_card_of_injOn (fun m=> m/p) ?_ ?_
                  · intro m hm
                    simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_Icc]at hm ⊢
                    refine⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hp_pos,?_⟩
                    rw[← Nat.div_div_eq_div_mul]
                    exact Nat.div_le_div_right hm.1.2
                  · intro m₁ hm₁ m₂ hm₂ heq
                    simp only[Finset.mem_coe,Finset.mem_filter]at hm₁ hm₂
                    dsimp only at heq
                    rw[← Nat.mul_div_cancel' hm₁.2,← Nat.mul_div_cancel' hm₂.2,heq]
                simpa using hbij
              gcongr
          _≤ 2*y/((p:ℝ) ^2):=by
              rw[mul_div_assoc]
              gcongr
              rw[le_div_iff₀ (by positivity)]
              have h1:(N/(p*p))*(p*p)≤ N:=Nat.div_mul_le_self N (p*p)
              have h2:((N/(p*p):ℕ):ℝ)*((p:ℝ) ^2)≤ (N:ℝ):=by
                have:((N/(p*p)*(p*p):ℕ):ℝ)≤ (N:ℝ):=by exact_mod_cast h1
                push_cast at this;linarith
              linarith
    _=2*y*∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ) ^2):=by
        rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=> by ring
    _≤ 2*y*∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/((n:ℝ) ^2):=by
        gcongr
        intro p hp
        simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
        exact⟨hp.2.two_le,hp.1.2⟩
    _≤ 2*y*4:=by gcongr;exact sum_log_div_sq_le N
    _=8*y:=by ring
 have hnonprime_err:‖∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),
   (Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m)‖≤ 8*y:=by
  calc ‖∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),
          (Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m)‖
      ≤∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),
          Λ d*((N/d:ℕ):ℝ):=by
        refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun d _=> ?_)
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        calc ‖∑m∈Finset.Icc 1 (N/d),h (d*m)‖
            ≤∑m∈Finset.Icc 1 (N/d),‖h (d*m)‖:=norm_sum_le _ _
          _≤∑_m∈Finset.Icc 1 (N/d),(1:ℝ):=Finset.sum_le_sum fun m _=> hh_bd _
          _=((N/d:ℕ):ℝ):=by simp
    _≤∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),Λ d*(y/(d:ℝ)):=by
        refine Finset.sum_le_sum fun d hd=> ?_
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        have hd_pos:0< d:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        rw[le_div_iff₀ (by positivity)]
        have h1:(N/d)*d≤ N:=Nat.div_mul_le_self N d
        exact(by exact_mod_cast h1:((N/d:ℕ):ℝ)*(d:ℝ)≤ (N:ℝ)).trans hN_le
    _≤ 2*y*∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ) ^2):=by
        have hfilt_pp:∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),Λ d*(y/(d:ℝ))=
            ∑d∈(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d),Λ d*(y/(d:ℝ)):=by
          rw[Finset.sum_filter,Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _=> ?_
          by_cases hnp:¬Nat.Prime d
          · by_cases hpp:IsPrimePow d
            · simp[hnp,hpp]
            · simp[hnp,hpp,ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]
          · simp[hnp]
        rw[hfilt_pp,Finset.mul_sum]
        have hfiber:=Finset.sum_fiberwise_of_maps_to
          (s:=(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d))
          (t:=(Finset.Icc 1 N).filter Nat.Prime)
          (g:=Nat.minFac)
          (fun d hd=> by
            simp only[Finset.mem_filter,Finset.mem_Icc]at hd ⊢
            have hd_ne1:d≠1:=hd.2.1.ne_one
            have hmf:Nat.Prime d.minFac:=Nat.minFac_prime hd_ne1
            exact⟨⟨hmf.pos,(Nat.minFac_le hd.1.1).trans hd.1.2⟩,hmf⟩)
          (fun d=> Λ d*(y/(d:ℝ)))
        rw[← hfiber]
        refine Finset.sum_le_sum fun p hp=> ?_
        have hp_pr:=(Finset.mem_filter.mp hp).2
        have hp_ge2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
        have hp_pos:(0:ℝ)< (p:ℝ):=by linarith
        set Fp:=((Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d)).filter
          (fun d=> d.minFac=p) with hFp_def
        have hFp_struct:∀d∈Fp,∃k:ℕ,2≤ k∧k≤ N∧d=p ^k∧Λ d=Real.log (p:ℝ):=by
          intro d hd
          simp only[Fp,Finset.mem_filter,Finset.mem_Icc]at hd
          rcases (isPrimePow_nat_iff d).1 hd.1.2.1 with⟨q,k,hq,hk_pos,rfl⟩
          have hq_eq:q=p:=by
            have hmf:(q ^k).minFac=q:=by
              have hne1:q ^k≠1:=(Nat.one_lt_pow hk_pos.ne' hq.one_lt).ne'
              have hpr:=Nat.minFac_prime hne1
              have hdvd:(q ^k).minFac∣q:=hpr.dvd_of_dvd_pow (Nat.minFac_dvd _)
              exact(Nat.prime_dvd_prime_iff_eq hpr hq).1 hdvd
            rw[← hd.2,hmf]
          subst hq_eq
          have hk2:2≤ k:=by
            by_contra hlt
            have hk1:k=1:=by omega
            subst hk1;simp at hd;exact hd.1.2.2 hp_pr
          have hkN:k≤ N:=by
            have h1:k≤ q ^k:=by
              calc k≤ 2 ^k:=Nat.lt_two_pow_self.le
                _≤ q ^k:=Nat.pow_le_pow_left hp_pr.two_le k
            exact h1.trans hd.1.1.2
          refine⟨k,hk2,hkN,rfl,?_⟩
          rw[ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
              ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
        have hsum_le_pow:∑d∈Fp,Λ d*(y/(d:ℝ))≤
            ∑k∈Finset.Icc 2 N,Real.log (p:ℝ)*(y/((p:ℝ) ^k)):=by
          let e:ℕ → ℕ:=fun d=> d.factorization p
          have hinj:Set.InjOn e (Fp:Set ℕ):=by
            intro d₁ hd₁ d₂ hd₂ heq
            rcases hFp_struct d₁ hd₁ with⟨k₁,_,_,rfl,_⟩
            rcases hFp_struct d₂ hd₂ with⟨k₂,_,_,rfl,_⟩
            simp only[e,hp_pr.factorization_pow,Finsupp.single_eq_same]at heq
            rw[heq]
          have hmaps:Fp.image e⊆Finset.Icc 2 N:=by
            intro k hk
            rcases Finset.mem_image.1 hk with⟨d,hd,rfl⟩
            rcases hFp_struct d hd with⟨k',hk2,hkN,rfl,_⟩
            simp only[e,hp_pr.factorization_pow,Finsupp.single_eq_same,Finset.mem_Icc]
            exact⟨hk2,hkN⟩
          have hrew_img:∑d∈Fp,Λ d*(y/(d:ℝ))=
              ∑k∈Fp.image e,Real.log (p:ℝ)*(y/((p:ℝ) ^k)):=by
            rw[Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h=> hinj hd₁ hd₂ h)]
            refine Finset.sum_congr rfl fun d hd=> ?_
            rcases hFp_struct d hd with⟨k,_,_,rfl,hLam⟩
            simp only[e,hp_pr.factorization_pow,Finsupp.single_eq_same,hLam,Nat.cast_pow]
          rw[hrew_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun k _ _=> ?_)
          have:(0:ℝ)≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
          positivity
        have hgeom:∑k∈Finset.Icc 2 N,(1:ℝ)/((p:ℝ) ^k)≤ 2/((p:ℝ) ^2):=by
          have hsub_r:∑k∈Finset.Icc 2 N,(1:ℝ)/((p:ℝ) ^k)≤
              (1/((p:ℝ) ^2))*∑j∈Finset.range (N+1),((1:ℝ)/(p:ℝ)) ^j:=by
            rw[Finset.mul_sum]
            have hrew:∑k∈Finset.Icc 2 N,(1:ℝ)/((p:ℝ) ^k)=
                ∑j∈Finset.range (N -1),(1/((p:ℝ) ^2))*((1:ℝ)/(p:ℝ)) ^j:=by
              refine Finset.sum_bij (fun k _=> k -2) ?_ ?_ ?_ ?_
              · intro k hk;simp only[Finset.mem_Icc,Finset.mem_range]at hk ⊢;omega
              · intro k₁ hk₁ k₂ hk₂ heq;simp only[Finset.mem_Icc]at hk₁ hk₂;omega
              · intro j hj;simp only[Finset.mem_range]at hj
                refine⟨j+2,by simp only[Finset.mem_Icc];omega,by omega⟩
              · intro k hk
                simp only[Finset.mem_Icc]at hk
                have hk_eq:k=2+(k -2):=by omega
                conv_lhs=> rw[hk_eq,pow_add]
                rw[one_div_pow];field_simp[hp_pos.ne']
            rw[hrew]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> by positivity)
            intro j hj;simp only[Finset.mem_range]at hj ⊢;omega
          have hgp:∑j∈Finset.range (N+1),((1:ℝ)/(p:ℝ)) ^j≤ 2:=by
            rw[geom_sum_eq (by
              have:(1:ℝ)/(p:ℝ)≤ 1/2:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
              linarith)]
            have hr_le:(1:ℝ)/(p:ℝ)≤ 1/2:=by
              rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
            have hden_neg:(1:ℝ)/(p:ℝ) -1≤-(1/2):=by linarith
            have hnum_ge:-1≤ ((1:ℝ)/(p:ℝ)) ^(N+1) -1:=by
              have:0≤ ((1:ℝ)/(p:ℝ)) ^(N+1):=by positivity
              linarith
            rw[div_le_iff_of_neg (by linarith)]
            have:0≤ ((1:ℝ)/(p:ℝ)) ^(N+1):=by positivity
            linarith
          calc∑k∈Finset.Icc 2 N,(1:ℝ)/((p:ℝ) ^k)
              ≤ (1/((p:ℝ) ^2))*2:=hsub_r.trans (mul_le_mul_of_nonneg_left hgp (by positivity))
            _=2/((p:ℝ) ^2):=by ring
        have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
        calc∑d∈Fp,Λ d*(y/(d:ℝ))
            ≤∑k∈Finset.Icc 2 N,Real.log (p:ℝ)*(y/((p:ℝ) ^k)):=hsum_le_pow
          _=Real.log (p:ℝ)*y*∑k∈Finset.Icc 2 N,(1:ℝ)/((p:ℝ) ^k):=by
              rw[Finset.mul_sum];refine Finset.sum_congr rfl fun k _=> by ring
          _≤ Real.log (p:ℝ)*y*(2/((p:ℝ) ^2)):=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _=2*y*(Real.log (p:ℝ)/((p:ℝ) ^2)):=by ring
    _≤ 2*y*∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/((n:ℝ) ^2):=by
        gcongr
        intro p hp
        simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
        exact⟨hp.2.two_le,hp.1.2⟩
    _≤ 2*y*4:=by gcongr;exact sum_log_div_sq_le N
    _=8*y:=by ring
 have hsplit:∑d∈Finset.Icc 1 N,(Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m)=
   (∑p∈(Finset.Icc 1 N).filter Nat.Prime,(Real.log (p:ℝ):ℂ)*(h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)))+
   (∑p∈(Finset.Icc 1 N).filter Nat.Prime,
    (Real.log (p:ℝ):ℂ)*(∑m∈Finset.Icc 1 (N/p),h (p*m) -h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)))+
   (∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),
    (Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m)):=by
  rw[← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
  congr 1
  rw[← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp=> ?_
  have hp_pr:=(Finset.mem_filter.mp hp).2
  rw[ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
  ring
 have hmain_norm:‖∑p∈(Finset.Icc 1 N).filter Nat.Prime,
   (Real.log (p:ℝ):ℂ)*(h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n))‖≤
   ∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖:=by
  refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp=> ?_)
  have hp_pr:=(Finset.mem_filter.mp hp).2
  have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
  rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hlog_nn]
  calc Real.log (p:ℝ)*(‖h p‖*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖)
      ≤ Real.log (p:ℝ)*(1*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖):=by gcongr;exact hh_bd p
    _=Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖:=by ring
 have hlogy_nn:0≤ Real.log y:=Real.log_nonneg (by linarith)
 have hlhs:‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)‖*Real.log y=‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ)‖:=by
  rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hlogy_nn]
 rw[hlhs]
 have htri1:‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ)‖≤
   ‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ) -∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)‖+
   ‖∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)‖:=by
  have:(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ)=
    ((∑n∈Finset.Icc 1 ⌊y⌋₊,h n)*(Real.log y:ℂ) -∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ))+
    ∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ):=by ring
  conv_lhs=> rw[this]
  exact norm_add_le _ _
 have htri2:‖∑n∈Finset.Icc 1 N,h n*(Real.log (n:ℝ):ℂ)‖≤
   ‖∑p∈(Finset.Icc 1 N).filter Nat.Prime,(Real.log (p:ℝ):ℂ)*(h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n))‖+
   ‖∑p∈(Finset.Icc 1 N).filter Nat.Prime,(Real.log (p:ℝ):ℂ)*(∑m∈Finset.Icc 1 (N/p),h (p*m) -h p*(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n))‖+
   ‖∑d∈(Finset.Icc 1 N).filter (fun d=>¬Nat.Prime d),(Λ d:ℂ)*∑m∈Finset.Icc 1 (N/d),h (d*m)‖:=by
  rw[hstep2,hsplit]
  exact(norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
 linarith
lemma measurable_norm_Ssum(h:ℕ → ℂ):
  Measurable (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖):=by
 have hf:(fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖)=(fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,h n‖) ∘ Nat.floor:=rfl
 rw[hf]
 exact(measurable_of_countable _).comp Nat.measurable_floor
lemma integrableOn_norm_Ssum(h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1) (a b:ℝ) (ha:0≤ a):
  IntegrableOn (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) (Set.Icc a b):=by
 refine IntegrableOn.of_bound (measure_Icc_lt_top) (measurable_norm_Ssum h).aestronglyMeasurable (max 0 b) ?_
 filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
 rw[Real.norm_of_nonneg (norm_nonneg _)]
 exact(norm_Ssum_le h hh_bd v (ha.trans hv.1)).trans (hv.2.trans (le_max_right 0 b))
lemma integrableOn_norm_Ssum_div_sq(h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1) (a b:ℝ) (ha:0< a):
  IntegrableOn (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2) (Set.Icc a b):=by
 have hm:Measurable (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2):=
  (measurable_norm_Ssum h).div (measurable_id.pow_const 2)
 refine IntegrableOn.of_bound (measure_Icc_lt_top) hm.aestronglyMeasurable (1/a) ?_
 filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
 have hv_pos:0< v:=lt_of_lt_of_le ha hv.1
 rw[Real.norm_of_nonneg (by positivity)]
 calc ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤ v/v ^2:=by gcongr;exact norm_Ssum_le h hh_bd v hv_pos.le
   _=1/v:=by field_simp[hv_pos.ne']
   _≤ 1/a:=one_div_le_one_div_of_le ha hv.1
set_option maxHeartbeats 800000 in
lemma sum_primes_gt_p0_le
  {C₁:ℝ} (hC₁:0< C₁)
  (hBT:∀u h:ℝ,2≤ u → 2≤ h →
   (((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
    C₁*h/Real.log h)
  (h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1)
  {y δ:ℝ} (hy:Real.exp 4≤ y) (hδ_pos:0< δ) (hδ_le:δ≤ 1/2)
  (hp0_le:(2/δ) ^2≤ y/Real.exp 2):
  ∑p∈(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧(2/δ) ^2< (p:ℝ)),
   Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖≤
   (24*C₁)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)+
    (24*C₁+8)*δ*y*Real.log y+36*y:=by
 set p₀:=(2/δ) ^2 with hp0_def
 have hp0_ge16:16≤ p₀:=by
  have:4≤ 2/δ:=by rw[le_div_iff₀ hδ_pos];linarith
  nlinarith
 have hy_pos:0< y:=lt_of_lt_of_le (Real.exp_pos 4) hy
 have hlogy_ge:4≤ Real.log y:=by
  have:=Real.log_le_log (Real.exp_pos 4) hy
  rwa[Real.log_exp]at this
 have he2_pos:0< Real.exp 2:=Real.exp_pos 2
 have he2_le:Real.exp 2≤ 8:=by
  have h1:Real.exp 1≤ 2.72:=Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2:Real.exp 2=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];norm_num
  nlinarith[Real.exp_pos 1]
 set S_mid:=(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧p₀< (p:ℝ)∧(p:ℝ)≤ y/Real.exp 2)
 set S_hi:=(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧p₀< (p:ℝ)∧y/Real.exp 2< (p:ℝ))
 have hsplit_p:∑p∈(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧p₀< (p:ℝ)),
    Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖=
   (∑p∈S_mid,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖)+
   (∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖):=by
  rw[← Finset.sum_union]
  ·congr 1;ext p
   simp only[S_mid,S_hi,Finset.mem_union,Finset.mem_filter]
   constructor
   ·intro ⟨h1,h2,h3⟩
    by_cases h4:(p:ℝ)≤ y/Real.exp 2
    ·exact Or.inl ⟨h1,h2,h3,h4⟩
    ·exact Or.inr ⟨h1,h2,h3,lt_of_not_ge h4⟩
   ·rintro (⟨h1,h2,h3,_⟩ | ⟨h1,h2,h3,_⟩)<;> exact⟨h1,h2,h3⟩
  ·refine Finset.disjoint_filter.2 fun p _ h1 h2=> by linarith
 rw[hsplit_p]
 have hhi_le:∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖≤ 32*y:=by
  calc∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖
      ≤∑p∈S_hi,Real.log (p:ℝ)*8:=by
        refine Finset.sum_le_sum fun p hp=> ?_
        simp only[S_hi,Finset.mem_filter]at hp
        have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.1.pos
        have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
        refine mul_le_mul_of_nonneg_left ?_ hlog_nn
        have hdiv_lt:y/(p:ℝ)≤ Real.exp 2:=by
          rw[div_le_iff₀ hp_pos]
          have:y< (p:ℝ)*Real.exp 2:=by
            have:=(div_lt_iff₀ he2_pos).1 hp.2.2.2;linarith
          linarith
        exact(norm_Ssum_le h hh_bd (y/(p:ℝ)) (by positivity)).trans (hdiv_lt.trans he2_le)
    _=8*∑p∈S_hi,Real.log (p:ℝ):=by rw[Finset.mul_sum];refine Finset.sum_congr rfl fun _ _=> by ring
    _≤ 8*∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,Real.log (p:ℝ):=by
        gcongr
        intro p hp;simp only[S_hi,Finset.mem_filter]at hp ⊢;exact⟨hp.1,hp.2.1⟩
    _≤ 8*(4*(⌊y⌋₊:ℝ)):=by gcongr;exact chebyshev_theta_le ⌊y⌋₊
    _≤ 32*y:=by linarith[Nat.floor_le hy_pos.le]
 have hmid_pt:∀p∈S_mid,
   Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖≤
    (∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
     Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
      (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v)+
    δ*y*(Real.log (p:ℝ)/(p:ℝ))+Real.log (p:ℝ):=by
  intro p hp
  simp only[S_mid,Finset.mem_filter]at hp
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.1.pos
  have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
  set w:=y/(p:ℝ) with hw_def
  have hw_ge:Real.exp 2≤ w:=by
   rw[hw_def,le_div_iff₀ hp_pos]
   have:=(le_div_iff₀ he2_pos).1 hp.2.2.2;linarith
  have hw_pos:0< w:=lt_of_lt_of_le he2_pos hw_ge
  have hsub_Icc:Set.Icc w ((1+δ)*w)⊆Set.Icc (Real.exp 2) ((1+δ)*y):=by
   intro v hv
   refine⟨hw_ge.trans hv.1,hv.2.trans ?_⟩
   have hw_le_y:w≤ y:=by
    rw[hw_def,div_le_iff₀ hp_pos]
    have:(1:ℝ)≤ (p:ℝ):=by exact_mod_cast hp.2.1.one_le
    nlinarith
   gcongr
  have hint_le:(δ*w)*‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖≤
    (∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖)+(δ*w)*(δ*w+1):=by
   have hconst:∫ _v in Set.Icc w ((1+δ)*w),(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖ -(δ*w+1))=
     (δ*w)*(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖ -(δ*w+1)):=by
    rw[setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by nlinarith)]
    ring
   have hmono:∫ _v in Set.Icc w ((1+δ)*w),(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖ -(δ*w+1))≤
     ∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
    refine setIntegral_mono_on (integrableOn_const (by simp))
     (integrableOn_norm_Ssum h hh_bd w ((1+δ)*w) hw_pos.le) measurableSet_Icc ?_
    intro v hv
    have:=norm_Ssum_sub_le h hh_bd hw_pos.le hv.1
    linarith[hv.2]
   rw[hconst]at hmono
   linarith
  have havg:‖(∑n∈Finset.Icc 1 ⌊w⌋₊,h n)‖≤ (1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖)+δ*w+1:=by
   have hdw:0< δ*w:=mul_pos hδ_pos hw_pos
   have h1:=(le_div_iff₀' hdw).2 hint_le
   rw[add_div,mul_div_cancel_left₀ _ hdw.ne']at h1
   linarith[show(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖)/(δ*w)=
    (1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) by ring]
  have hind_eq:(Real.log (p:ℝ)/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖)=
    ∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
     Set.indicator (Set.Icc w ((1+δ)*w))
      (fun v=> (Real.log (p:ℝ)/(δ*w))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v:=by
   rw[setIntegral_indicator measurableSet_Icc,Set.inter_eq_right.2 hsub_Icc,
     integral_const_mul]
  have hmul:=mul_le_mul_of_nonneg_left havg hlog_nn
  have hrew1:Real.log (p:ℝ)*((1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖))=
    (Real.log (p:ℝ)/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖):=by ring
  have hrew2:Real.log (p:ℝ)*(δ*w)=δ*y*(Real.log (p:ℝ)/(p:ℝ)):=by
   rw[hw_def];ring
  linarith[hind_eq,hrew1,hrew2]
 have hmid_sum:=Finset.sum_le_sum hmid_pt
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib]at hmid_sum
 have hint_ind:∀p∈S_mid,
   IntegrableOn (fun v=> Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
    (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v)
    (Set.Icc (Real.exp 2) ((1+δ)*y)):=by
  intro p hp
  rw[integrableOn_indicator_iff measurableSet_Icc]
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
  exact IntegrableOn.mono_set
   ((integrableOn_norm_Ssum h hh_bd (Real.exp 2) ((1+δ)*y) he2_pos.le).const_mul _)
   Set.inter_subset_right
 rw[← integral_finset_sum S_mid hint_ind]at hmid_sum
 have hBT_sum:∀v∈Set.Icc (Real.exp 2) ((1+δ)*y),
   (∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
     (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v)≤
    (24*C₁)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2):=by
  intro v hv
  have hv_pos:0< v:=lt_of_lt_of_le he2_pos hv.1
  set Av:Finset ℕ:=S_mid.filter (fun p:ℕ=> v∈Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
  have hsum_eq:(∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
     (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v)=
    ∑p∈Av,(Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
   conv_rhs=> rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun p _=> ?_
   simp only[Set.indicator]
  rw[hsum_eq]
  by_cases hAv_empty:Av=∅
  ·rw[hAv_empty,Finset.sum_empty];positivity
  ·
   set u₀:=max (p₀/(1+δ)) (y/v) with hu0_def
   have hu0_ge:2≤ u₀:=by
    have h1:2≤ p₀/(1+δ):=by
     rw[le_div_iff₀ (by linarith)];linarith
    exact h1.trans (le_max_left _ _)
   have hstep_len:2≤ 2*δ*u₀:=by
    have h1:p₀/(1+δ)≤ u₀:=le_max_left _ _
    have h2:2≤ 2*δ*(p₀/(1+δ)):=by
     rw[hp0_def]
     have hrew:2*δ*((2/δ) ^2/(1+δ))=8/(δ*(1+δ)):=by
      field_simp[hδ_pos.ne',(by linarith:1+δ≠0)];ring
     rw[hrew,le_div_iff₀ (mul_pos hδ_pos (by linarith))]
     nlinarith
    have h3:2*δ*(p₀/(1+δ))≤ 2*δ*u₀:=by gcongr
    linarith
   set Mv:=max p₀ (y/v) with hMv_def
   have hMv_ge:p₀≤ Mv:=le_max_left _ _
   set u₁:=(1 -δ/2)*Mv with hu1_def
   set h₁:=2*δ*Mv with hh1_def
   have hu1_ge2:2≤ u₁:=by nlinarith
   have hh1_ge2:2≤ h₁:=by
    have h1:2*δ*p₀=8/δ:=by rw[hp0_def];field_simp[hδ_pos.ne'];ring
    have h2:8/δ≥ 16:=by rw[ge_iff_le,le_div_iff₀ hδ_pos];linarith
    nlinarith[mul_le_mul_of_nonneg_left hMv_ge (by linarith:0≤ 2*δ)]
   have hAv_sub:Av⊆(Finset.Icc 1 ⌊u₁+h₁⌋₊).filter (fun p=> Nat.Prime p∧u₁< (p:ℝ)):=by
    intro p hp
    simp only[Av,S_mid,Finset.mem_filter,Finset.mem_Icc,Set.mem_Icc]at hp ⊢
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.1.2.1.pos
    have hp_ge_yv:y/v≤ (p:ℝ):=by
     rw[div_le_iff₀ hv_pos]
     have:=(div_le_iff₀ hp_pos).1 hp.2.1;linarith
    have hp_le_yv:(p:ℝ)≤ (1+δ)*(y/v):=by
     have h1:v*(p:ℝ)≤ (1+δ)*y:=by
      have h2:v≤ (1+δ)*y/(p:ℝ):=by rw[mul_div_assoc];exact hp.2.2
      exact(le_div_iff₀ hp_pos).1 h2
     rw[← mul_div_assoc,le_div_iff₀ hv_pos];linarith
    have hp_ge_Mv:Mv≤ (p:ℝ):=max_le hp.1.2.2.1.le hp_ge_yv
    have hu1_lt_p:u₁< (p:ℝ):=by
     have:0< δ/2*Mv:=by positivity
     nlinarith
    have hp_le_sum:(p:ℝ)≤ u₁+h₁:=by
     have hsum_eq:u₁+h₁=(1+3*δ/2)*Mv:=by simp only[u₁,h₁];ring
     rw[hsum_eq]
     have hy_le_Mv:y/v≤ Mv:=le_max_right _ _
     nlinarith
    exact⟨⟨hp.1.1.1,Nat.le_floor hp_le_sum⟩,hp.1.2.1,hu1_lt_p⟩
   have hAv_ne:∃p₀'∈Av,True:=by
    rcases Finset.nonempty_iff_ne_empty.2 hAv_empty with⟨p₀',hp₀'⟩
    exact⟨p₀',hp₀',trivial⟩
   rcases hAv_ne with⟨p_wit,hp_wit,_⟩
   have hMv_le_yv:Mv≤ (1+δ)*(y/v):=by
    simp only[Av,S_mid,Finset.mem_filter,Set.mem_Icc]at hp_wit
    have hp_pos:(0:ℝ)< (p_wit:ℝ):=by exact_mod_cast hp_wit.1.2.1.pos
    have hp_le_yv:(p_wit:ℝ)≤ (1+δ)*(y/v):=by
     have h1:v*(p_wit:ℝ)≤ (1+δ)*y:=by
      have h2:v≤ (1+δ)*y/(p_wit:ℝ):=by rw[mul_div_assoc];exact hp_wit.2.2
      exact(le_div_iff₀ hp_pos).1 h2
     rw[← mul_div_assoc,le_div_iff₀ hv_pos];linarith
    exact max_le (hp_wit.1.2.2.1.le.trans hp_le_yv) (by nlinarith[div_pos hy_pos hv_pos])
   have hlog_ratio:Real.log (u₁+h₁)≤ 2*Real.log h₁:=by
    have hh1_sq:u₁+h₁≤ h₁ ^2:=by
     have h1:h₁ ^2=4*δ ^2*Mv ^2:=by simp only[h₁];ring
     have h2:4*δ ^2*p₀=16:=by rw[hp0_def];field_simp[hδ_pos.ne'];ring
     have h3:16*Mv≤ 4*δ ^2*Mv ^2:=by
      calc 16*Mv=(4*δ ^2*p₀)*Mv:=by rw[h2]
        _≤ (4*δ ^2*Mv)*Mv:=by gcongr
        _=4*δ ^2*Mv ^2:=by ring
     have h4:u₁+h₁≤ 2*Mv:=by
      have:u₁+h₁=(1+3*δ/2)*Mv:=by simp only[u₁,h₁];ring
      nlinarith
     nlinarith
    have hpos1:0< u₁+h₁:=by linarith
    have hlog_le:=Real.log_le_log hpos1 hh1_sq
    rwa[Real.log_pow]at hlog_le
   have hlogh1_pos:0< Real.log h₁:=Real.log_pos (by linarith)
   have hcard_le:(Av.card:ℝ)≤ C₁*h₁/Real.log h₁:=by
    have h1:(Av.card:ℝ)≤
      (((Finset.Icc 1 ⌊u₁+h₁⌋₊).filter (fun p=> Nat.Prime p∧u₁< (p:ℝ))).card:ℝ):=by
     exact_mod_cast Finset.card_le_card hAv_sub
    exact h1.trans (hBT u₁ h₁ hu1_ge2 hh1_ge2)
   calc∑p∈Av,(Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖
       ≤∑_p∈Av,(Real.log (u₁+h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
         refine Finset.sum_le_sum fun p hp=> ?_
         have hp_sub:=hAv_sub hp
         simp only[Finset.mem_filter,Finset.mem_Icc]at hp_sub
         have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_sub.2.1.pos
         have hlogp_le:Real.log (p:ℝ)≤ Real.log (u₁+h₁):=
           Real.log_le_log hp_pos ((Nat.floor_le (by linarith)).trans' (by exact_mod_cast hp_sub.1.2))
         have hp_mem:=(Finset.mem_filter.mp hp).2
         have hw_ge_v:v/(1+δ)≤ y/(p:ℝ):=by
           rw[div_le_iff₀ (by linarith)];linarith[hp_mem.2]
         have hinv_le:1/(δ*(y/(p:ℝ)))≤ (1+δ)/(δ*v):=by
           rw[div_le_div_iff₀ (mul_pos hδ_pos (div_pos hy_pos hp_pos)) (mul_pos hδ_pos hv_pos)]
           have:v≤ (1+δ)*(y/(p:ℝ)):=hp_mem.2
           nlinarith
         have hlog_nn:0≤ Real.log (u₁+h₁):=Real.log_nonneg (by linarith)
         have h1:Real.log (p:ℝ)/(δ*(y/(p:ℝ)))≤ Real.log (u₁+h₁)*((1+δ)/(δ*v)):=by
           calc Real.log (p:ℝ)/(δ*(y/(p:ℝ)))
               =Real.log (p:ℝ)*(1/(δ*(y/(p:ℝ)))):=by ring
             _≤ Real.log (u₁+h₁)*((1+δ)/(δ*v)):=
                 mul_le_mul hlogp_le hinv_le (by positivity) hlog_nn
         exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
     _=(Av.card:ℝ)*(Real.log (u₁+h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
         rw[Finset.sum_const,nsmul_eq_mul];ring
     _≤ (C₁*h₁/Real.log h₁)*((2*Real.log h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
         have hlog_nn:0≤ Real.log (u₁+h₁):=Real.log_nonneg (by linarith)
         gcongr
     _=(2*C₁*(1+δ)*(h₁/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=by
         field_simp[hlogh1_pos.ne',hδ_pos.ne',hv_pos.ne']
     _≤ (24*C₁)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2):=by
         have hh1_div:h₁/(δ*v)≤ 2*(1+δ)*y/v ^2:=by
           rw[hh1_def,div_le_div_iff₀ (mul_pos hδ_pos hv_pos) (sq_pos_of_pos hv_pos)]
           have hMv_v:Mv*v≤ (1+δ)*y:=(le_div_iff₀ hv_pos).1 (by rwa[← mul_div_assoc]at hMv_le_yv)
           calc 2*δ*Mv*v ^2=(2*δ*v)*(Mv*v):=by ring
             _≤ (2*δ*v)*((1+δ)*y):=mul_le_mul_of_nonneg_left hMv_v (by positivity)
             _=2*(1+δ)*y*(δ*v):=by ring
         have hcoeff:2*C₁*(1+δ)*(h₁/(δ*v))≤ (24*C₁)*y/v ^2:=by
           calc 2*C₁*(1+δ)*(h₁/(δ*v))
               ≤ 2*C₁*(1+δ)*(2*(1+δ)*y/v ^2):=by gcongr
             _=4*(1+δ) ^2*C₁*y/v ^2:=by ring
             _≤ (24*C₁)*y/v ^2:=by
                 gcongr
                 have:(1+δ) ^2≤ 9/4:=by nlinarith
                 nlinarith
         calc(2*C₁*(1+δ)*(h₁/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖
             ≤ ((24*C₁)*y/v ^2)*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖:=
               mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
           _=(24*C₁)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2):=by ring
 have hint_bound:(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
   ∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
    (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖) v)≤
   (24*C₁)*y*(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2):=by
  rw[← integral_const_mul]
  refine setIntegral_mono_on (integrable_finset_sum S_mid hint_ind)
   ((integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) ((1+δ)*y) he2_pos).const_mul _)
   measurableSet_Icc hBT_sum
 have hint_split:(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)≤
   (∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)+δ:=by
  have he2_le_y:Real.exp 2≤ y:=(Real.exp_le_exp.2 (by norm_num:(2:ℝ)≤ 4)).trans hy
  have hy_le_dy:y≤ (1+δ)*y:=by nlinarith
  have hunion:Set.Icc (Real.exp 2) ((1+δ)*y)=Set.Icc (Real.exp 2) y∪Set.Ioc y ((1+δ)*y):=by
   ext v;simp only[Set.mem_Icc,Set.mem_union,Set.mem_Ioc]
   constructor
   ·intro ⟨h1,h2⟩
    by_cases hvy:v≤ y
    ·exact Or.inl ⟨h1,hvy⟩
    ·exact Or.inr ⟨lt_of_not_ge hvy,h2⟩
   ·rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    ·exact⟨h1,h2.trans hy_le_dy⟩
    ·exact⟨he2_le_y.trans h1.le,h2⟩
  have hdisj:Disjoint (Set.Icc (Real.exp 2) y) (Set.Ioc y ((1+δ)*y)):=by
   rw[Set.disjoint_left];intro v h1 h2;linarith[h1.2,h2.1]
  rw[hunion,setIntegral_union hdisj measurableSet_Ioc
   (integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) y he2_pos)
   ((integrableOn_norm_Ssum_div_sq h hh_bd y ((1+δ)*y) hy_pos).mono_set Set.Ioc_subset_Icc_self)]
  have htail:∫ v in Set.Ioc y ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤ δ:=by
   calc ∫ v in Set.Ioc y ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2
       ≤ ∫ _v in Set.Ioc y ((1+δ)*y),(1/y):=by
         refine setIntegral_mono_on
           ((integrableOn_norm_Ssum_div_sq h hh_bd y ((1+δ)*y) hy_pos).mono_set Set.Ioc_subset_Icc_self)
           (integrableOn_const (by simp)) measurableSet_Ioc fun v hv=> ?_
         have hv_pos:0< v:=lt_trans hy_pos hv.1
         calc ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤ v/v ^2:=by gcongr;exact norm_Ssum_le h hh_bd v hv_pos.le
           _=1/v:=by field_simp[hv_pos.ne']
           _≤ 1/y:=one_div_le_one_div_of_le hy_pos hv.1.le
     _=δ:=by
         rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hy_le_dy]
         field_simp[hy_pos.ne'];ring
  linarith
 have hN1:1≤ ⌊y⌋₊:=Nat.le_floor (by norm_num;linarith[Real.add_one_le_exp 4])
 have hsum2_le:∑p∈S_mid,δ*y*(Real.log (p:ℝ)/(p:ℝ))≤ 8*δ*y*Real.log y:=by
  rw[← Finset.mul_sum]
  have hsub:S_mid⊆(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime:=fun p hp=> by
   simp only[S_mid,Finset.mem_filter]at hp ⊢;exact⟨hp.1,hp.2.1⟩
  have h1:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> Real.log (p:ℝ)/(p:ℝ)) hsub (fun p hp _=> by
   have:=(Finset.mem_filter.mp hp).2.one_le
   have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast this)
   positivity)
  have h2:=sum_log_prime_div_le ⌊y⌋₊ hN1
  have h3:Real.log (⌊y⌋₊:ℝ)≤ Real.log y:=
   Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hy_pos.le)
  have h4:4*(Real.log (⌊y⌋₊:ℝ)+2)≤ 8*Real.log y:=by linarith
  calc δ*y*∑p∈S_mid,Real.log (p:ℝ)/(p:ℝ)
      ≤ δ*y*(8*Real.log y):=mul_le_mul_of_nonneg_left (h1.trans (h2.trans h4)) (by positivity)
    _=8*δ*y*Real.log y:=by ring
 have hsum3_le:∑p∈S_mid,Real.log (p:ℝ)≤ 4*y:=by
  have hsub:S_mid⊆(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime:=fun p hp=> by
   simp only[S_mid,Finset.mem_filter]at hp ⊢;exact⟨hp.1,hp.2.1⟩
  have h1:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> Real.log (p:ℝ)) hsub (fun p hp _=>
   Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  exact h1.trans ((chebyshev_theta_le ⌊y⌋₊).trans (by linarith[Nat.floor_le hy_pos.le]))
 have hδy_le:(24*C₁)*y*δ≤ (24*C₁)*δ*y*Real.log y:=by
  have:0≤ (24*C₁)*δ*y:=by positivity
  nlinarith
 have hmid_final:∑p∈S_mid,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖≤
   (24*C₁)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)+
    (24*C₁+8)*δ*y*Real.log y+4*y:=by
  have h1:=hint_bound.trans (mul_le_mul_of_nonneg_left hint_split (by positivity))
  linarith
 linarith
set_option maxHeartbeats 1600000 in
lemma halasz_coprime6
  (hH1:H1) (hH2:H2):
  ∃C x₀:ℝ,0< C∧Real.exp 16≤ x₀∧∀x T M:ℝ,x₀≤ x → 1≤ T → T≤ Real.log x → 0≤ M →
   ∀h:ℕ → ℂ,h 1=1 →
   (∀m n:ℕ,Nat.Coprime m n → h (m*n)=h m*h n) →
   (∀n:ℕ,‖h n‖≤ 1) →
   (∀n:ℕ,2∣n∨3∣n → h n=0) →
   (∀τ:ℝ,|τ| ≤ T →
    M≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
     (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)) →
   ‖(∑n∈Finset.Icc 1 ⌊x⌋₊,h n)‖≤ C*x*(Real.exp (-M)*(M+1)+1/T):=by
 rcases hH1 with⟨C₁,hC₁,hBT⟩
 rcases hH2 with⟨C₂,x₂,hC₂,hInt⟩
 set C_big:=(24*C₁)*C₂+(24*C₁+8)+1000
 refine⟨100*C_big+100,max (max x₂ (Real.exp 32)) (Real.exp (Real.exp 10)),
  by positivity,(Real.exp_le_exp.2 (by norm_num:(16:ℝ)≤ 32)).trans
   ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
 intro x T M hx hT1 hTlog hM0 h hh1 hh_mul hh_bd hh6 hM
 have hx_ge_x2:x₂≤ x:=((le_max_left _ _).trans (le_max_left _ _)).trans hx
 have hx_ge_e32:Real.exp 32≤ x:=((le_max_right _ _).trans (le_max_left _ _)).trans hx
 have hx_ge_ee10:Real.exp (Real.exp 10)≤ x:=(le_max_right _ _).trans hx
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 32) hx_ge_e32
 have hlogx_ge:Real.exp 10≤ Real.log x:=by
  have:=Real.log_le_log (Real.exp_pos (Real.exp 10)) hx_ge_ee10
  rwa[Real.log_exp]at this
 have he10_ge:(1000:ℝ)≤ Real.exp 10:=by
  have h1:(2:ℝ)≤ Real.exp 1:=by linarith[Real.add_one_le_exp 1]
  have h2:Real.exp 10=(Real.exp 1) ^10:=by rw[← Real.exp_nat_mul];norm_num
  rw[h2];calc(1000:ℝ)≤ 2 ^10:=by norm_num
   _≤ (Real.exp 1) ^10:=pow_le_pow_left₀ (by norm_num) h1 10
 have hlogx_ge1000:1000≤ Real.log x:=he10_ge.trans hlogx_ge
 set B:=Real.exp (-M)*(M+1)+1/T with hB_def
 have hB_pos:0< B:=by positivity
 by_cases hB_large:1/2≤ B
 · calc ‖(∑n∈Finset.Icc 1 ⌊x⌋₊,h n)‖≤ x:=norm_Ssum_le h hh_bd x hx_pos.le
     _≤ 2*x*B:=by nlinarith
     _≤ (100*C_big+100)*x*B:=by
         have:0≤ x*B:=by positivity
         have:0≤ C_big:=by positivity
         nlinarith
 ·push_neg at hB_large
  set δ:=B with hδ_def
  have hδ_pos:0< δ:=hB_pos
  have hδ_le:δ≤ 1/2:=hB_large.le
  have hδ_ge_invlog:1/Real.log x≤ δ:=by
   have h1:1/Real.log x≤ 1/T:=one_div_le_one_div_of_le (by linarith) hTlog
   have h2:0≤ Real.exp (-M)*(M+1):=by positivity
   linarith
  set p₀:=(2/δ) ^2 with hp0_def
  have hp0_le_logsq:p₀≤ 4*(Real.log x) ^2:=by
   have h1:2/δ≤ 2*Real.log x:=by
    rw[div_le_iff₀ hδ_pos]
    have:=(div_le_iff₀ (by linarith:0< Real.log x)).1 hδ_ge_invlog
    linarith
   have h2:0≤ 2/δ:=by positivity
   calc p₀=(2/δ) ^2:=rfl
     _≤ (2*Real.log x) ^2:=sq_le_sq' (by linarith) h1
     _=4*(Real.log x) ^2:=by ring
  have hlogx_le_rpow:Real.log x≤ x ^(1/16:ℝ):=by
   have h1:Real.log (x ^(1/16:ℝ))≤ x ^(1/16:ℝ) -1:=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
   rw[Real.log_rpow hx_pos]at h1
   have h2:Real.log (x ^(1/32:ℝ))≤ x ^(1/32:ℝ):=by
    linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1/32:ℝ))]
   rw[Real.log_rpow hx_pos]at h2
   have h3:(32:ℝ)≤ x ^(1/32:ℝ):=by
    rw[Real.rpow_def_of_pos hx_pos]
    have h32:Real.log 32≤ 32*(1/32:ℝ)*1000/32:=by
     have:Real.log 32≤ 32 -1:=Real.log_le_sub_one_of_pos (by norm_num)
     linarith
    have hexp:Real.exp (Real.log 32)≤ Real.exp (Real.log x*(1/32)):=
     Real.exp_le_exp.2 (by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 32)])
    rwa[Real.exp_log (by norm_num)]at hexp
   have h4:x ^(1/32:ℝ)*x ^(1/32:ℝ)=x ^(1/16:ℝ):=by
    rw[← Real.rpow_add hx_pos];norm_num
   nlinarith[Real.rpow_pos_of_pos hx_pos (1/32:ℝ)]
  have hp0_le_xquarter:p₀≤ x ^(1/4:ℝ):=by
   have h1:4*(Real.log x) ^2≤ 4*(x ^(1/16:ℝ)) ^2:=by gcongr
   have h2:(x ^(1/16:ℝ)) ^2=x ^(1/8:ℝ):=by
    rw[sq,← Real.rpow_add hx_pos];norm_num
   have h3:(4:ℝ)≤ x ^(1/8:ℝ):=by
    rw[Real.rpow_def_of_pos hx_pos]
    have:Real.exp (Real.log 4)≤ Real.exp (Real.log x*(1/8)):=
     Real.exp_le_exp.2 (by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 4)])
    rwa[Real.exp_log (by norm_num)]at this
   have h4:x ^(1/8:ℝ)*x ^(1/8:ℝ)=x ^(1/4:ℝ):=by
    rw[← Real.rpow_add hx_pos];norm_num
   have hpos8:0< x ^(1/8:ℝ):=Real.rpow_pos_of_pos hx_pos _
   nlinarith
  have hInt_x:∫ v in Set.Icc (Real.exp 2) x,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤ C₂*Real.log x*δ:=
   hInt x T M hx_ge_x2 hT1 hTlog hM0 h hh1 hh_mul hh_bd hh6 hM
  have hgt_bound:∀y:ℝ,x ^(3/4:ℝ)≤ y → y≤ x →
    ∑p∈(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧p₀< (p:ℝ)),
     Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,h n)‖≤ (2*C_big)*δ*y*Real.log y:=by
   intro y hy_lo hy_hi
   have hy_pos:0< y:=lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy_lo
   have hlogy_lo:(3/4:ℝ)*Real.log x≤ Real.log y:=by
    have:=Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
    rwa[Real.log_rpow hx_pos]at this
   have hlogy_hi:Real.log y≤ Real.log x:=Real.log_le_log hy_pos hy_hi
   have hy_ge_e4:Real.exp 4≤ y:=by
    have:Real.exp 4≤ Real.exp (Real.log y):=Real.exp_le_exp.2 (by linarith)
    rwa[Real.exp_log hy_pos]at this
   have hp0_le_ye2:p₀≤ y/Real.exp 2:=by
    rw[le_div_iff₀ (Real.exp_pos 2)]
    have he2_le_x4:Real.exp 2≤ x ^(1/2:ℝ):=by
     rw[Real.rpow_def_of_pos hx_pos]
     exact Real.exp_le_exp.2 (by linarith)
    have hmul:x ^(1/4:ℝ)*x ^(1/2:ℝ)=x ^(3/4:ℝ):=by
     rw[← Real.rpow_add hx_pos];norm_num
    calc p₀*Real.exp 2≤ x ^(1/4:ℝ)*x ^(1/2:ℝ):=by gcongr
      _=x ^(3/4:ℝ):=hmul
      _≤ y:=hy_lo
   have hInt_y:∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤ C₂*Real.log x*δ:=by
    have hmono:∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2≤
      ∫ v in Set.Icc (Real.exp 2) x,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2:=
     setIntegral_mono_set (integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) x (Real.exp_pos 2))
      (Filter.Eventually.of_forall fun v=> by positivity)
      (Filter.Eventually.of_forall fun v hv=> ⟨hv.1,hv.2.trans hy_hi⟩)
    exact hmono.trans hInt_x
   have hsm:=sum_primes_gt_p0_le hC₁ hBT h hh_bd hy_ge_e4 hδ_pos hδ_le hp0_le_ye2
   have h36y:36*y≤ 48*δ*y*Real.log y:=by
    have h1:1≤ δ*Real.log x:=(div_le_iff₀ (by linarith)).1 hδ_ge_invlog
    have h2:3/4≤ δ*Real.log y:=by nlinarith
    nlinarith
   have hterm1:(24*C₁)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)≤
     2*((24*C₁)*C₂)*δ*y*Real.log y:=by
    have h1:=mul_le_mul_of_nonneg_left hInt_y (by positivity:0≤ (24*C₁)*y)
    have h2:Real.log x≤ 2*Real.log y:=by linarith
    have h3:0≤ (24*C₁)*C₂*δ*y:=by positivity
    calc(24*C₁)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,h n)‖/v ^2)
        ≤ (24*C₁)*y*(C₂*Real.log x*δ):=h1
      _=((24*C₁)*C₂*δ*y)*Real.log x:=by ring
      _≤ ((24*C₁)*C₂*δ*y)*(2*Real.log y):=mul_le_mul_of_nonneg_left h2 h3
      _=2*((24*C₁)*C₂)*δ*y*Real.log y:=by ring
   have hlogy_nn:0≤ Real.log y:=by linarith
   have hterm2:(24*C₁+8)*δ*y*Real.log y≤ 2*(24*C₁+8)*δ*y*Real.log y:=by
    have:0≤ (24*C₁+8)*δ*y*Real.log y:=by positivity
    linarith
   have hcb:2*C_big*δ*y*Real.log y=
     (2*((24*C₁)*C₂)+2*(24*C₁+8)+2000)*δ*y*Real.log y:=by
    simp only[C_big];ring
   have:0≤ δ*y*Real.log y:=by positivity
   linarith
  have hp0_ge1:1≤ ⌊p₀⌋₊:=by
   have:(16:ℝ)≤ p₀:=by
    have:4≤ 2/δ:=by rw[le_div_iff₀ hδ_pos];linarith
    nlinarith
   exact Nat.le_floor (by norm_num;linarith)
  have hlogp0_le:Real.log (⌊p₀⌋₊:ℝ)+2≤ 4*Real.log (Real.log x):=by
   have h1:Real.log (⌊p₀⌋₊:ℝ)≤ Real.log (4*(Real.log x) ^2):=
    Real.log_le_log (by exact_mod_cast hp0_ge1) ((Nat.floor_le (by positivity)).trans hp0_le_logsq)
   rw[Real.log_mul (by norm_num) (by positivity),Real.log_pow]at h1
   push_cast at h1
   have hlog4:Real.log 4≤ 2:=by
    have:Real.log 4=2*Real.log 2:=by
     have:(4:ℝ)=2 ^2:=by norm_num
     rw[this,Real.log_pow];ring
    linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
   have hllx:10≤ Real.log (Real.log x):=by
    have:=Real.log_le_log (Real.exp_pos 10) hlogx_ge
    rwa[Real.log_exp]at this
   linarith
  have hsmall_sum_le:∑p∈(Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)≤
    16*Real.log (Real.log x):=by
   have h1:=sum_log_prime_div_le ⌊p₀⌋₊ hp0_ge1
   linarith
  have hllx_pos:0< Real.log (Real.log x):=by
   have:=Real.log_le_log (Real.exp_pos 10) hlogx_ge
   rw[Real.log_exp]at this;linarith
  have hllx_le_sq:Real.log (Real.log x)≤ Real.sqrt (Real.log x):=by
   have h1:Real.log (Real.sqrt (Real.log x))≤ Real.sqrt (Real.log x) -1:=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
   have h2:Real.log (Real.log x)=2*Real.log (Real.sqrt (Real.log x)):=by
    conv_lhs=> rw[← Real.sq_sqrt (by linarith:0≤ Real.log x)]
    rw[Real.log_pow];ring
   have h3:Real.log ((Real.log x) ^(1/4:ℝ))≤ (Real.log x) ^(1/4:ℝ):=by
    linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith:0< Real.log x) (1/4:ℝ))]
   rw[Real.log_rpow (by linarith)]at h3
   have h4:(4:ℝ)≤ (Real.log x) ^(1/4:ℝ):=by
    have:(4:ℝ) ^(4:ℝ)≤ Real.log x:=by norm_num;linarith
    calc(4:ℝ)=((4:ℝ) ^(4:ℝ)) ^(1/4:ℝ):=by
          rw[← Real.rpow_mul (by norm_num)];norm_num
      _≤ (Real.log x) ^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) this (by norm_num)
   have h5:(Real.log x) ^(1/4:ℝ)*(Real.log x) ^(1/4:ℝ)=Real.sqrt (Real.log x):=by
    rw[← Real.rpow_add (by linarith),Real.sqrt_eq_rpow];norm_num
   nlinarith[Real.rpow_pos_of_pos (by linarith:0< Real.log x) (1/4:ℝ)]
  have hllx_div:Real.log (Real.log x)/Real.log x≤ 1/16:=by
   rw[div_le_iff₀ (by linarith)]
   have hsq:16*Real.sqrt (Real.log x)≤ Real.log x:=by
    have h1:(16:ℝ)≤ Real.sqrt (Real.log x):=by
     rw[Real.le_sqrt (by norm_num) (by linarith)];norm_num;linarith
    have h2:Real.sqrt (Real.log x)*Real.sqrt (Real.log x)=Real.log x:=
     Real.mul_self_sqrt (by linarith)
    nlinarith[Real.sqrt_nonneg (Real.log x)]
   linarith
  have hiter_p:∀p∈(Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime,
    ‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖≤ (x/(p:ℝ))*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x):=by
   intro p hp
   simp only[Finset.mem_filter,Finset.mem_Icc]at hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.pos
   have hp_le_p0:(p:ℝ)≤ p₀:=(Nat.cast_le.2 hp.1.2).trans (Nat.floor_le (by positivity))
   set y:=x/(p:ℝ) with hy_def
   have hy_lo:x ^(3/4:ℝ)≤ y:=by
    rw[hy_def,le_div_iff₀ hp_pos]
    have hmul:x ^(3/4:ℝ)*x ^(1/4:ℝ)=x:=by
     rw[← Real.rpow_add hx_pos];norm_num
    calc x ^(3/4:ℝ)*(p:ℝ)≤ x ^(3/4:ℝ)*x ^(1/4:ℝ):=
          mul_le_mul_of_nonneg_left (hp_le_p0.trans hp0_le_xquarter) (by positivity)
      _=x:=hmul
   have hy_hi:y≤ x:=by
    rw[hy_def,div_le_iff₀ hp_pos]
    have:(1:ℝ)≤ (p:ℝ):=by exact_mod_cast hp.2.one_le
    nlinarith
   have hy_pos:0< y:=div_pos hx_pos hp_pos
   have hlogy_lo:(3/4:ℝ)*Real.log x≤ Real.log y:=by
    have:=Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
    rwa[Real.log_rpow hx_pos]at this
   have hy2:2≤ y:=by
    have:Real.exp 4≤ y:=by
     have:=Real.exp_le_exp.2 (show(4:ℝ)≤ Real.log y by linarith)
     rwa[Real.exp_log hy_pos]at this
    linarith[Real.add_one_le_exp 4]
   have hlogw:=norm_Ssum_mul_log_le h hh_mul hh_bd y hy2
   have hsplit_q:∑q∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖=
     (∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧(q:ℝ)≤ p₀),
      Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖)+
     (∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧p₀< (q:ℝ)),
      Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖):=by
    rw[← Finset.sum_union]
    ·congr 1;ext q;simp only[Finset.mem_union,Finset.mem_filter];constructor
     ·intro ⟨h1,h2⟩
      by_cases hq:(q:ℝ)≤ p₀
      ·exact Or.inl ⟨h1,h2,hq⟩
      ·exact Or.inr ⟨h1,h2,lt_of_not_ge hq⟩
     ·rintro (⟨h1,h2,_⟩ | ⟨h1,h2,_⟩)<;> exact⟨h1,h2⟩
    ·refine Finset.disjoint_filter.2 fun q _ h1 h2=> by linarith
   rw[hsplit_q]at hlogw
   have hq_small:∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧(q:ℝ)≤ p₀),
      Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖≤ y*(16*Real.log (Real.log x)):=by
    calc∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧(q:ℝ)≤ p₀),
            Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖
        ≤∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧(q:ℝ)≤ p₀),
            y*(Real.log (q:ℝ)/(q:ℝ)):=by
          refine Finset.sum_le_sum fun q hq=> ?_
          simp only[Finset.mem_filter]at hq
          have hq_pos:(0:ℝ)< (q:ℝ):=by exact_mod_cast hq.2.1.pos
          have hlogq_nn:0≤ Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast hq.2.1.one_le)
          calc Real.log (q:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(q:ℝ))⌋₊,h n)‖
              ≤ Real.log (q:ℝ)*(y/(q:ℝ)):=
                mul_le_mul_of_nonneg_left (norm_Ssum_le h hh_bd _ (by positivity)) hlogq_nn
            _=y*(Real.log (q:ℝ)/(q:ℝ)):=by ring
      _=y*∑q∈(Finset.Icc 1 ⌊y⌋₊).filter (fun q=> Nat.Prime q∧(q:ℝ)≤ p₀),
            Real.log (q:ℝ)/(q:ℝ):=by rw[← Finset.mul_sum]
      _≤ y*∑q∈(Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime,Real.log (q:ℝ)/(q:ℝ):=by
          gcongr
          intro q hq
          simp only[Finset.mem_filter,Finset.mem_Icc]at hq ⊢
          exact⟨⟨hq.1.1,Nat.le_floor hq.2.2⟩,hq.2.1⟩
      _≤ y*(16*Real.log (Real.log x)):=by gcongr
   have hq_big:=hgt_bound y hy_lo hy_hi
   have hlogy_pos:0< Real.log y:=by linarith
   have h18y:18*y≤ 24*δ*y*Real.log y:=by
    have h1:1≤ δ*Real.log x:=(div_le_iff₀ (by linarith)).1 hδ_ge_invlog
    have h2:3/4≤ δ*Real.log y:=by nlinarith
    nlinarith
   have htot:‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h n)‖*Real.log y≤
     (2*C_big+24)*δ*y*Real.log y+y*(16*Real.log (Real.log x)):=by linarith
   have hdiv:=(le_div_iff₀ hlogy_pos).2 htot
   have hrew1:((2*C_big+24)*δ*y*Real.log y+y*(16*Real.log (Real.log x)))/Real.log y=
     y*((2*C_big+24)*δ+16*Real.log (Real.log x)/Real.log y):=by
    field_simp[hlogy_pos.ne']
   rw[hrew1]at hdiv
   have h24:(2*C_big+24)*δ≤ 3*C_big*δ:=by
    have:(24:ℝ)≤ C_big:=by simp only[C_big];linarith[mul_pos hC₁ hC₂]
    nlinarith
   have h16:16*Real.log (Real.log x)/Real.log y≤ 32*Real.log (Real.log x)/Real.log x:=by
    rw[div_le_div_iff₀ hlogy_pos (by linarith)]
    have hmul:16*Real.log x≤ 32*Real.log y:=by linarith
    calc 16*Real.log (Real.log x)*Real.log x=Real.log (Real.log x)*(16*Real.log x):=by ring
      _≤ Real.log (Real.log x)*(32*Real.log y):=mul_le_mul_of_nonneg_left hmul hllx_pos.le
      _=32*Real.log (Real.log x)*Real.log y:=by ring
   exact hdiv.trans (mul_le_mul_of_nonneg_left (by linarith) hy_pos.le)
  have hx2:2≤ x:=by linarith[Real.add_one_le_exp 32]
  have hlogx_main:=norm_Ssum_mul_log_le h hh_mul hh_bd x hx2
  have hsplit_x:∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖=
    (∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧(p:ℝ)≤ p₀),
     Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖)+
    (∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧p₀< (p:ℝ)),
     Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖):=by
   rw[← Finset.sum_union]
   ·congr 1;ext p;simp only[Finset.mem_union,Finset.mem_filter];constructor
    ·intro ⟨h1,h2⟩
     by_cases hp:(p:ℝ)≤ p₀
     ·exact Or.inl ⟨h1,h2,hp⟩
     ·exact Or.inr ⟨h1,h2,lt_of_not_ge hp⟩
    ·rintro (⟨h1,h2,_⟩ | ⟨h1,h2,_⟩)<;> exact⟨h1,h2⟩
   ·refine Finset.disjoint_filter.2 fun p _ h1 h2=> by linarith
  rw[hsplit_x]at hlogx_main
  have hx_big:=hgt_bound x (by
   calc x ^(3/4:ℝ)≤ x ^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
     _=x:=Real.rpow_one x) le_rfl
  have hx_small:∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧(p:ℝ)≤ p₀),
     Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖≤
    x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x)):=by
   calc∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧(p:ℝ)≤ p₀),
           Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖
       ≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧(p:ℝ)≤ p₀),
           (x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x))*(Real.log (p:ℝ)/(p:ℝ)):=by
         refine Finset.sum_le_sum fun p hp=> ?_
         simp only[Finset.mem_filter,Finset.mem_Icc]at hp
         have hp_mem:p∈(Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime:=by
           simp only[Finset.mem_filter,Finset.mem_Icc]
           exact⟨⟨hp.1.1,Nat.le_floor hp.2.2⟩,hp.2.1⟩
         have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
         calc Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(x/(p:ℝ))⌋₊,h n)‖
             ≤ Real.log (p:ℝ)*((x/(p:ℝ))*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x)):=
               mul_le_mul_of_nonneg_left (hiter_p p hp_mem) hlogp_nn
           _=(x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x))*(Real.log (p:ℝ)/(p:ℝ)):=by ring
     _=(x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x))*
           ∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧(p:ℝ)≤ p₀),Real.log (p:ℝ)/(p:ℝ):=by
         rw[← Finset.mul_sum]
     _≤ (x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x))*(16*Real.log (Real.log x)):=by
         have hcoeff_nn:0≤ x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x):=by positivity
         refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
         refine(Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _=> by
           have:=(Finset.mem_filter.mp hp).2.one_le
           have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast this)
           positivity)).trans hsmall_sum_le
         intro p hp;simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
         exact⟨⟨hp.1.1,Nat.le_floor hp.2.2⟩,hp.2.1⟩
  have hlogx_pos:0< Real.log x:=by linarith
  have hdiv:=(le_div_iff₀ hlogx_pos).2 (by linarith:‖(∑n∈Finset.Icc 1 ⌊x⌋₊,h n)‖*Real.log x≤
   x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x))+
    2*C_big*δ*x*Real.log x+18*x)
  have hterm_a:(x*(3*C_big*δ)*(16*Real.log (Real.log x)))/Real.log x≤ 3*C_big*δ*x:=by
   have hrew:(x*(3*C_big*δ)*(16*Real.log (Real.log x)))/Real.log x=
     (3*C_big*δ*x)*(16*(Real.log (Real.log x)/Real.log x)):=by ring
   rw[hrew]
   have:16*(Real.log (Real.log x)/Real.log x)≤ 1:=by linarith
   have:0≤ 3*C_big*δ*x:=by positivity
   nlinarith
  have hterm_b:(x*(32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x)))/Real.log x≤
    512*x*δ:=by
   have hsq:(Real.log (Real.log x)) ^2≤ Real.log x:=by
    calc(Real.log (Real.log x)) ^2≤ (Real.sqrt (Real.log x)) ^2:=
          sq_le_sq' (by linarith) hllx_le_sq
      _=Real.log x:=Real.sq_sqrt hlogx_pos.le
   have hrew:(x*(32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x)))/Real.log x=
     512*x*((Real.log (Real.log x)) ^2/(Real.log x) ^2):=by ring
   rw[hrew]
   have hrat:(Real.log (Real.log x)) ^2/(Real.log x) ^2≤ 1/Real.log x:=by
    rw[div_le_div_iff₀ (sq_pos_of_pos hlogx_pos) hlogx_pos]
    nlinarith
   have:0≤ 512*x:=by positivity
   nlinarith[hrat.trans hδ_ge_invlog]
  have hterm_c:(2*C_big*δ*x*Real.log x)/Real.log x=2*C_big*δ*x:=by
   field_simp[hlogx_pos.ne']
  have hterm_d:18*x/Real.log x≤ 18*x*δ:=by
   have:18*x/Real.log x=18*x*(1/Real.log x):=by ring
   rw[this];exact mul_le_mul_of_nonneg_left hδ_ge_invlog (by positivity)
  have hsum_div:
    (x*(3*C_big*δ+32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x))+
     2*C_big*δ*x*Real.log x+18*x)/Real.log x=
    (x*(3*C_big*δ)*(16*Real.log (Real.log x)))/Real.log x+
    (x*(32*Real.log (Real.log x)/Real.log x)*(16*Real.log (Real.log x)))/Real.log x+
    (2*C_big*δ*x*Real.log x)/Real.log x+
    18*x/Real.log x:=by ring
  rw[hsum_div]at hdiv
  have hcb_ge:1000≤ C_big:=by simp only[C_big];linarith[mul_pos hC₁ hC₂]
  have:0≤ x*δ:=by positivity
  nlinarith
lemma geom_half_sum_le(K:ℕ):
  ∑a∈Finset.range K,((1:ℝ)/2) ^a≤ 2:=by
 rw[geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
 have:(0:ℝ)≤ ((1:ℝ)/2) ^K:=by positivity
 linarith
lemma geom_third_sum_le(K:ℕ):
  ∑b∈Finset.range K,((1:ℝ)/3) ^b≤ 3/2:=by
 rw[geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
 have:(0:ℝ)≤ ((1:ℝ)/3) ^K:=by positivity
 linarith
lemma geom_sqrt_half_sum_le(K:ℕ):
  ∑a∈Finset.range K,(1/Real.sqrt 2) ^a≤ 4:=by
 have hsq:Real.sqrt 2≥ 4/3:=by
  rw[ge_iff_le,Real.le_sqrt (by norm_num) (by norm_num)];norm_num
 have hr:1/Real.sqrt 2≤ 3/4:=by
  rw[div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)];linarith
 calc∑a∈Finset.range K,(1/Real.sqrt 2) ^a
     ≤∑a∈Finset.range K,((3:ℝ)/4) ^a:=
       Finset.sum_le_sum fun a _=> pow_le_pow_left₀ (by positivity) hr a
   _≤ 4:=by
       rw[geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
       have:(0:ℝ)≤ ((3:ℝ)/4) ^K:=by positivity
       linarith
lemma geom_sqrt_third_sum_le(K:ℕ):
  ∑b∈Finset.range K,(1/Real.sqrt 3) ^b≤ 3:=by
 have hsq:Real.sqrt 3≥ 3/2:=by
  rw[ge_iff_le,Real.le_sqrt (by norm_num) (by norm_num)];norm_num
 have hr:1/Real.sqrt 3≤ 2/3:=by
  rw[div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)];linarith
 calc∑b∈Finset.range K,(1/Real.sqrt 3) ^b
     ≤∑b∈Finset.range K,((2:ℝ)/3) ^b:=
       Finset.sum_le_sum fun b _=> pow_le_pow_left₀ (by positivity) hr b
   _≤ 3:=by
       rw[geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
       have:(0:ℝ)≤ ((2:ℝ)/3) ^K:=by positivity
       linarith
set_option maxHeartbeats 800000 in
theorem main:H1 → H2 →
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1:=by
 intro hH1 hH2
 rcases halasz_coprime6 hH1 hH2 with⟨C₆,x₆,hC₆,hx₆_ge,hHal6⟩
 set x₀:=max (max (x₆ ^(4/3:ℝ)) (Real.exp 32)) (Real.exp (Real.exp 10))
 refine⟨3*C₆*Real.exp 40+36,x₀,by positivity,?_⟩
 intro x T M hx hT1 hTlog hM0 h hh1 hh_mul hh_bd hM
 have hx_ge_x6:x₆ ^(4/3:ℝ)≤ x:=((le_max_left _ _).trans (le_max_left _ _)).trans hx
 have hx_ge_e32:Real.exp 32≤ x:=((le_max_right _ _).trans (le_max_left _ _)).trans hx
 have hx_ge_ee10:Real.exp (Real.exp 10)≤ x:=(le_max_right _ _).trans hx
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 32) hx_ge_e32
 have hx₆_pos:0< x₆:=lt_of_lt_of_le (Real.exp_pos 16) hx₆_ge
 have hx_ge_e4:Real.exp 4≤ x:=(Real.exp_le_exp.2 (by norm_num:(4:ℝ)≤ 32)).trans hx_ge_e32
 have hlogx_ge:Real.exp 10≤ Real.log x:=by
  have:=Real.log_le_log (Real.exp_pos (Real.exp 10)) hx_ge_ee10
  rwa[Real.log_exp]at this
 have hlogx_ge1000:1000≤ Real.log x:=by
  have h1:(2:ℝ)≤ Real.exp 1:=by linarith[Real.add_one_le_exp 1]
  have h2:Real.exp 10=(Real.exp 1) ^10:=by rw[← Real.exp_nat_mul];norm_num
  have h3:(1000:ℝ)≤ Real.exp 10:=by
   rw[h2];calc(1000:ℝ)≤ 2 ^10:=by norm_num
    _≤ (Real.exp 1) ^10:=pow_le_pow_left₀ (by norm_num) h1 10
  linarith
 have hTsq_le:T ^2≤ x ^(1/4:ℝ):=by
  have hlogx_le:Real.log x≤ x ^(1/8:ℝ):=by
   have h1:Real.log (x ^(1/16:ℝ))≤ x ^(1/16:ℝ):=by
    linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1/16:ℝ))]
   rw[Real.log_rpow hx_pos]at h1
   have h2:(16:ℝ)≤ x ^(1/16:ℝ):=by
    rw[Real.rpow_def_of_pos hx_pos]
    have:Real.exp (Real.log 16)≤ Real.exp (Real.log x*(1/16)):=
     Real.exp_le_exp.2 (by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 16)])
    rwa[Real.exp_log (by norm_num)]at this
   have h3:x ^(1/16:ℝ)*x ^(1/16:ℝ)=x ^(1/8:ℝ):=by
    rw[← Real.rpow_add hx_pos];norm_num
   nlinarith[Real.rpow_pos_of_pos hx_pos (1/16:ℝ)]
  have h1:T ^2≤ (Real.log x) ^2:=sq_le_sq' (by linarith) hTlog
  have h2:(Real.log x) ^2≤ (x ^(1/8:ℝ)) ^2:=sq_le_sq' (by linarith[Real.rpow_pos_of_pos hx_pos (1/8:ℝ)]) hlogx_le
  have h3:(x ^(1/8:ℝ)) ^2=x ^(1/4:ℝ):=by
   rw[sq,← Real.rpow_add hx_pos];norm_num
  linarith
 let h₆:ℕ → ℂ:=fun n=> if 2∣n∨3∣n then 0 else h n
 have hh₆_1:h₆ 1=1:=by simp[h₆,hh1]
 have hh₆_mul:∀m n:ℕ,Nat.Coprime m n → h₆ (m*n)=h₆ m*h₆ n:=by
  intro m n hcop
  simp only[h₆]
  by_cases hm:2∣m∨3∣m
  ·have hmn:2∣m*n∨3∣m*n:=hm.imp (fun h=> dvd_mul_of_dvd_left h n) (fun h=> dvd_mul_of_dvd_left h n)
   simp[hm,hmn]
  ·by_cases hn:2∣n∨3∣n
   ·have hmn:2∣m*n∨3∣m*n:=hn.imp (fun h=> dvd_mul_of_dvd_right h m) (fun h=> dvd_mul_of_dvd_right h m)
    simp[hm,hn,hmn]
   ·have hmn:¬(2∣m*n∨3∣m*n):=by
     rintro (h2 | h3)
     ·rcases Nat.Prime.dvd_mul Nat.prime_two |>.1 h2 with h|h
      ·exact hm (Or.inl h)
      ·exact hn (Or.inl h)
     ·rcases Nat.Prime.dvd_mul Nat.prime_three |>.1 h3 with h|h
      ·exact hm (Or.inr h)
      ·exact hn (Or.inr h)
    simp[hm,hn,hmn,hh_mul m n hcop]
 have hh₆_bd:∀n:ℕ,‖h₆ n‖≤ 1:=by
  intro n;simp only[h₆];split_ifs
  ·simp
  ·exact hh_bd n
 have hh₆_zero:∀n:ℕ,2∣n∨3∣n → h₆ n=0:=by
  intro n hn;simp[h₆,hn]
 set N:=⌊x⌋₊ with hN_def
 set AB:=Finset.range (N+1)×ˢ Finset.range (N+1) with hAB_def
 have hfactor:∑n∈Finset.Icc 1 N,h n=
   ∑ab∈AB,h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n):=by
  have hfiber:=Finset.sum_fiberwise_of_maps_to
   (s:=Finset.Icc 1 N) (t:=AB)
   (g:=fun n=> (n.factorization 2,n.factorization 3))
   (fun n hn=> by
    simp only[Finset.mem_Icc]at hn
    simp only[AB,Finset.mem_product,Finset.mem_range]
    have ha:n.factorization 2≤ n:=Nat.le_of_lt (Nat.lt_two_pow_self.trans_le
     (Nat.le_of_dvd hn.1 (Nat.ordProj_dvd n 2)))
    have hb:n.factorization 3≤ n:=by
     have h1:3 ^(n.factorization 3)≤ n:=Nat.le_of_dvd hn.1 (Nat.ordProj_dvd n 3)
     have h2:n.factorization 3< 2 ^(n.factorization 3):=Nat.lt_two_pow_self
     have h3:2 ^(n.factorization 3)≤ 3 ^(n.factorization 3):=Nat.pow_le_pow_left (by norm_num) _
     omega
    omega)
   h
  rw[← hfiber]
  refine Finset.sum_congr rfl fun ab hab=> ?_
  set d:=2 ^ab.1*3 ^ab.2 with hd_def
  have hd_pos:0< d:=by positivity
  have hfl:N/d=⌊x/(d:ℝ)⌋₊:=by
   have hd_rpos:(0:ℝ)< (d:ℝ):=by positivity
   rw[eq_comm,Nat.floor_eq_iff (by positivity)]
   constructor
   ·rw[le_div_iff₀ hd_rpos]
    exact(by exact_mod_cast Nat.div_mul_le_self N d:((N/d:ℕ):ℝ)*(d:ℝ)≤ (N:ℝ)).trans (Nat.floor_le hx_pos.le)
   ·rw[div_lt_iff₀ hd_rpos]
    have h1:N< (N/d+1)*d:=by have:=Nat.lt_div_mul_add (a:=N) hd_pos;linarith
    have h2:(N:ℝ)+1≤ ((N/d+1)*d:ℕ):=by exact_mod_cast h1
    push_cast at h2
    linarith[Nat.lt_floor_add_one x]
  simp only[← hfl,Finset.mul_sum]
  have hsum_h6:∑m∈Finset.Icc 1 (N/d),h (2 ^ab.1)*h (3 ^ab.2)*h₆ m=
    ∑m∈(Finset.Icc 1 (N/d)).filter (fun m=>¬(2∣m∨3∣m)),
     h (2 ^ab.1)*h (3 ^ab.2)*h m:=by
   rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun m _=> ?_
   simp only[h₆];split_ifs<;> simp
  rw[hsum_h6]
  refine Finset.sum_bij (fun n _=> n/d) ?_ ?_ ?_ ?_
  ·intro n hn
   simp only[Finset.mem_filter,Finset.mem_Icc]at hn ⊢
   have ⟨hfac2,hfac3⟩:n.factorization 2=ab.1∧n.factorization 3=ab.2:=by
    rcases ab with⟨a,b⟩;exact Prod.mk.inj hn.2
   have h2dvd:2 ^ab.1∣n:=by rw[← hfac2];exact Nat.ordProj_dvd n 2
   have h3dvd:3 ^ab.2∣n:=by rw[← hfac3];exact Nat.ordProj_dvd n 3
   have hcop23:Nat.Coprime (2 ^ab.1) (3 ^ab.2):=
    (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
   have hddvd:d∣n:=hcop23.mul_dvd_of_dvd_of_dvd h2dvd h3dvd
   refine⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hddvd) hd_pos,Nat.div_le_div_right hn.1.2⟩,?_⟩
   rintro (h2m | h3m)
   ·have h2pow:2 ^(ab.1+1)∣n:=by
     rcases h2m with⟨k,hk⟩
     refine⟨3 ^ab.2*k,?_⟩
     have hmul:n=d*(n/d):=(Nat.mul_div_cancel' hddvd).symm
     rw[hmul,hk,hd_def,pow_succ];ring
    have hle:=(Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega:n≠0)).1 h2pow
    omega
   ·have h3pow:3 ^(ab.2+1)∣n:=by
     rcases h3m with⟨k,hk⟩
     refine⟨2 ^ab.1*k,?_⟩
     have hmul:n=d*(n/d):=(Nat.mul_div_cancel' hddvd).symm
     rw[hmul,hk,hd_def,pow_succ];ring
    have hle:=(Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega:n≠0)).1 h3pow
    omega
  ·intro n₁ hn₁ n₂ hn₂ heq
   simp only[Finset.mem_filter]at hn₁ hn₂
   have ⟨hfac12,hfac13⟩:n₁.factorization 2=ab.1∧n₁.factorization 3=ab.2:=by
    rcases ab with⟨a,b⟩;exact Prod.mk.inj hn₁.2
   have ⟨hfac22,hfac23⟩:n₂.factorization 2=ab.1∧n₂.factorization 3=ab.2:=by
    rcases ab with⟨a,b⟩;exact Prod.mk.inj hn₂.2
   have hcop23:Nat.Coprime (2 ^ab.1) (3 ^ab.2):=
    (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
   have hd₁:d∣n₁:=hcop23.mul_dvd_of_dvd_of_dvd
    (by rw[← hfac12];exact Nat.ordProj_dvd n₁ 2)
    (by rw[← hfac13];exact Nat.ordProj_dvd n₁ 3)
   have hd₂:d∣n₂:=hcop23.mul_dvd_of_dvd_of_dvd
    (by rw[← hfac22];exact Nat.ordProj_dvd n₂ 2)
    (by rw[← hfac23];exact Nat.ordProj_dvd n₂ 3)
   rw[← Nat.mul_div_cancel' hd₁,← Nat.mul_div_cancel' hd₂,heq]
  ·intro m hm
   simp only[Finset.mem_filter,Finset.mem_Icc]at hm
   refine⟨d*m,?_,Nat.mul_div_cancel_left m hd_pos⟩
   simp only[Finset.mem_filter,Finset.mem_Icc]
   have hm_ne:m≠0:=by omega
   have hfac2:(d*m).factorization 2=ab.1:=by
    rw[Nat.factorization_mul hd_pos.ne' hm_ne,Finsupp.add_apply,hd_def,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (fun h=> hm.2 (Or.inl h))]
    omega
   have hfac3:(d*m).factorization 3=ab.2:=by
    rw[Nat.factorization_mul hd_pos.ne' hm_ne,Finsupp.add_apply,hd_def,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_of_ne (by norm_num),Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h=> hm.2 (Or.inr h))]
    omega
   exact⟨⟨Nat.mul_pos hd_pos hm.1.1,(Nat.mul_le_mul_left d hm.1.2).trans (Nat.mul_div_le N d)⟩,
    Prod.ext hfac2 hfac3⟩
  ·intro n hn
   simp only[Finset.mem_filter,Finset.mem_Icc]at hn
   have hcop23:Nat.Coprime (2 ^ab.1) (3 ^ab.2):=
    (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
   have ⟨hfac2,hfac3⟩:n.factorization 2=ab.1∧n.factorization 3=ab.2:=by
    rcases ab with⟨a,b⟩;exact Prod.mk.inj hn.2
   have hddvd:d∣n:=hcop23.mul_dvd_of_dvd_of_dvd
    (by rw[← hfac2];exact Nat.ordProj_dvd n 2)
    (by rw[← hfac3];exact Nat.ordProj_dvd n 3)
   have hcop_dm:Nat.Coprime d (n/d):=by
    refine Nat.Coprime.mul_left ?_ ?_
    ·refine(Nat.prime_two.coprime_iff_not_dvd.2 ?_).pow_left ab.1
     intro h2m
     have h2pow:2 ^(ab.1+1)∣n:=by
      rcases h2m with⟨k,hk⟩
      refine⟨3 ^ab.2*k,?_⟩
      have hmul:n=d*(n/d):=(Nat.mul_div_cancel' hddvd).symm
      rw[hmul,hk,hd_def,pow_succ];ring
     have hle:=(Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega:n≠0)).1 h2pow
     omega
    ·refine(Nat.prime_three.coprime_iff_not_dvd.2 ?_).pow_left ab.2
     intro h3m
     have h3pow:3 ^(ab.2+1)∣n:=by
      rcases h3m with⟨k,hk⟩
      refine⟨2 ^ab.1*k,?_⟩
      have hmul:n=d*(n/d):=(Nat.mul_div_cancel' hddvd).symm
      rw[hmul,hk,hd_def,pow_succ];ring
     have hle:=(Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega:n≠0)).1 h3pow
     omega
   conv_lhs=> rw[← Nat.mul_div_cancel' hddvd]
   rw[hh_mul d (n/d) hcop_dm,hd_def,hh_mul (2 ^ab.1) (3 ^ab.2) hcop23]
 rw[hfactor]
 have hsplit_AB:∑ab∈AB,h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)=
   (∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
    h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n))+
   (∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
    h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)):=by
  rw[← Finset.sum_union]
  ·congr 1;ext ab;simp only[Finset.mem_union,Finset.mem_filter];constructor
   ·intro hab;by_cases hle:((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2
    ·exact Or.inl ⟨hab,hle⟩
    ·exact Or.inr ⟨hab,lt_of_not_ge hle⟩
   ·rintro (⟨hab,_⟩ | ⟨hab,_⟩)<;> exact hab
  ·refine Finset.disjoint_filter.2 fun ab _ h1 h2=> by linarith
 rw[hsplit_AB]
 have hpartA:‖∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
   h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)‖≤
   3*C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T):=by
  calc ‖∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
          h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)‖
      ≤∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
          ‖(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)‖:=by
        refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _=> ?_)
        rw[norm_mul,norm_mul]
        calc ‖h (2 ^ab.1)‖*‖h (3 ^ab.2)‖*‖(∑n∈Finset.Icc 1 ⌊_⌋₊,h₆ n)‖
            ≤ 1*1*‖(∑n∈Finset.Icc 1 ⌊_⌋₊,h₆ n)‖:=by gcongr;exact hh_bd _;exact hh_bd _
          _=‖(∑n∈Finset.Icc 1 ⌊_⌋₊,h₆ n)‖:=by ring
    _≤∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
          (C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T))*
            (((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2):=by
        refine Finset.sum_le_sum fun ab hab=> ?_
        have hab_le:((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2:=(Finset.mem_filter.mp hab).2
        set d:=((2 ^ab.1*3 ^ab.2:ℕ):ℝ) with hd_def
        have hd_pos:0< d:=by positivity
        set y:=x/d with hy_def
        have hy_ge_x34:x ^(3/4:ℝ)≤ y:=by
          rw[hy_def,le_div_iff₀ hd_pos]
          have hmul:x ^(3/4:ℝ)*x ^(1/4:ℝ)=x:=by
            rw[← Real.rpow_add hx_pos];norm_num
          calc x ^(3/4:ℝ)*d≤ x ^(3/4:ℝ)*x ^(1/4:ℝ):=
                mul_le_mul_of_nonneg_left (hab_le.trans hTsq_le) (by positivity)
            _=x:=hmul
        have hy_ge_x6:x₆≤ y:=by
          calc x₆=(x₆ ^(4/3:ℝ)) ^(3/4:ℝ):=by
                rw[← Real.rpow_mul hx₆_pos.le];norm_num
            _≤ x ^(3/4:ℝ):=Real.rpow_le_rpow (by positivity) hx_ge_x6 (by norm_num)
            _≤ y:=hy_ge_x34
        have hy_pos:0< y:=lt_of_lt_of_le hx₆_pos hy_ge_x6
        have hlogy_ge:(3/4:ℝ)*Real.log x≤ Real.log y:=by
          have:=Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_ge_x34
          rwa[Real.log_rpow hx_pos]at this
        set T':=min T (Real.log y) with hT'_def
        have hT'_ge1:1≤ T':=le_min hT1 (by linarith)
        have hT'_le_logy:T'≤ Real.log y:=min_le_right _ _
        have hT'_le_T:T'≤ T:=min_le_left _ _
        have hT'_ge_34T:(3/4:ℝ)*T≤ T':=le_min (by linarith) (by linarith)
        set M':=max 0 (M -36) with hM'_def
        have hM'_hyp:∀τ:ℝ,|τ| ≤ T' →
            M'≤∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
              (1 -(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ):=by
          intro τ hτ
          by_cases hM36:M≤ 36
          · have hM'0:M'=0:=max_eq_left (by linarith)
            rw[hM'0]
            refine Finset.sum_nonneg fun p hp=> ?_
            have hp_pr:=(Finset.mem_filter.mp hp).2
            have hre:(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re≤ 1:=by
              calc(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re
                  ≤ ‖h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))‖:=Complex.re_le_norm _
                _=‖h₆ p‖*‖Complex.exp ((-τ*Real.log (p:ℝ):ℝ)*Complex.I)‖:=by
                    rw[norm_mul];congr 3;push_cast;ring
                _=‖h₆ p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
                _≤ 1:=by linarith[hh₆_bd p]
            exact div_nonneg (by linarith) (Nat.cast_nonneg p)
          · push_neg at hM36
            have hM'_eq:M'=M -36:=max_eq_right (by linarith)
            rw[hM'_eq]
            have hMτ:=hM τ (hτ.trans hT'_le_T)
            have hdiff_le:
                (∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
                  (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)) -
                (∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                  (1 -(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ))≤ 36:=by
              have hy_le_x:y≤ x:=by
                rw[hy_def,div_le_iff₀ hd_pos]
                have:(1:ℝ)≤ d:=by
                  rw[hd_def]
                  exact_mod_cast Nat.mul_pos (pow_pos (by norm_num:0< 2) ab.1) (pow_pos (by norm_num:0< 3) ab.2)
                nlinarith
              have hsub_y:(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime:=by
                intro p hp;simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
                exact⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono hy_le_x)⟩,hp.2⟩
              rw[← Finset.sum_sdiff hsub_y]
              have htail_le:∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                  (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)≤ 32:=by
                calc∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                        (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)
                    ≤∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                        2*((1:ℝ)/(p:ℝ)):=by
                      refine Finset.sum_le_sum fun p hp=> ?_
                      have hre:-1≤ (h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re:=by
                        have h1:|(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re| ≤ 1:=by
                          calc |(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re|
                              ≤ ‖h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))‖:=Complex.abs_re_le_norm _
                            _=‖h p‖*‖Complex.exp ((-τ*Real.log (p:ℝ):ℝ)*Complex.I)‖:=by
                                rw[norm_mul];congr 3;push_cast;ring
                            _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
                            _≤ 1:=by linarith[hh_bd p]
                        linarith[(abs_le.1 h1).1]
                      have:0≤ (p:ℝ):=Nat.cast_nonneg p
                      rw[mul_one_div];exact div_le_div_of_nonneg_right (by linarith) this
                  _=2*∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                        (1:ℝ)/(p:ℝ):=by rw[← Finset.mul_sum]
                  _≤ 2*∑p∈(Finset.Icc 1 ⌊x⌋₊).filter (fun p=> Nat.Prime p∧y< (p:ℝ)),
                        (1:ℝ)/(p:ℝ):=by
                      gcongr
                      intro p hp
                      simp only[Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc]at hp ⊢
                      refine⟨hp.1.1,hp.1.2,?_⟩
                      have hnot:¬p≤ ⌊y⌋₊:=fun hle=> hp.2 ⟨⟨hp.1.1.1,hle⟩,hp.1.2⟩
                      have:⌊y⌋₊< p:=by omega
                      have h1:(⌊y⌋₊:ℝ)+1≤ (p:ℝ):=by exact_mod_cast this
                      linarith[Nat.lt_floor_add_one y]
                  _≤ 2*16:=by gcongr;exact sum_inv_prime_tail_le x y hx_ge_e4 hy_ge_x34
                  _=32:=by ring
              have h23_le:
                  (∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                    (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)) -
                  (∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                    (1 -(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ))≤ 4:=by
                rw[← Finset.sum_sub_distrib]
                let diff_term:ℕ → ℝ:=fun p=>
                  (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ) -
                  (1 -(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)
                have hsub23:∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,diff_term p≤
                    ∑_p∈({2,3}:Finset ℕ),(2:ℝ):=by
                  calc∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,diff_term p
                      =∑p∈((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p=> p=2∨p=3),diff_term p:=by
                        conv_rhs=> rw[Finset.sum_filter]
                        refine Finset.sum_congr rfl fun p hp=> ?_
                        have hp_pr:=(Finset.mem_filter.mp hp).2
                        split_ifs with h23
                        · rfl
                        · have hndvd:¬(2∣p∨3∣p):=by
                            rintro (h2 | h3)
                            · exact h23 (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).1 h2).symm)
                            · exact h23 (Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).1 h3).symm)
                          simp[diff_term,h₆,hndvd]
                    _≤∑_p∈((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p=> p=2∨p=3),(2:ℝ):=by
                        refine Finset.sum_le_sum fun p hp=> ?_
                        have hp_pr:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                        have hp_ge1:(1:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.one_le
                        have h1:(1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)≤ 2:=by
                          have hab:|(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re| ≤ 1:=by
                            calc |(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re|
                                ≤ ‖h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))‖:=Complex.abs_re_le_norm _
                              _=‖h p‖*‖Complex.exp ((-τ*Real.log (p:ℝ):ℝ)*Complex.I)‖:=by
                                  rw[norm_mul];congr 3;push_cast;ring
                              _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
                              _≤ 1:=by linarith[hh_bd p]
                          linarith[(abs_le.1 hab).1]
                        have h2:0≤ (1 -(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ):=by
                          have hab:(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re≤ 1:=by
                            calc(h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re
                                ≤ ‖h₆ p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))‖:=Complex.re_le_norm _
                              _=‖h₆ p‖*‖Complex.exp ((-τ*Real.log (p:ℝ):ℝ)*Complex.I)‖:=by
                                  rw[norm_mul];congr 3;push_cast;ring
                              _=‖h₆ p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
                              _≤ 1:=by linarith[hh₆_bd p]
                          exact div_nonneg (by linarith) (by linarith)
                        have h3:(1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)≤ 2:=by
                          rw[div_le_iff₀ (by linarith)];linarith
                        simp only[diff_term];linarith
                    _≤∑_p∈({2,3}:Finset ℕ),(2:ℝ):=by
                        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> by norm_num)
                        intro p hp
                        simp only[Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]at hp ⊢
                        exact hp.2
                calc∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,diff_term p
                    ≤∑_p∈({2,3}:Finset ℕ),(2:ℝ):=hsub23
                  _=4:=by norm_num
              linarith
            linarith
        have hbound_y:=hHal6 y T' M' hy_ge_x6 hT'_ge1 hT'_le_logy (le_max_left _ _)
          h₆ hh₆_1 hh₆_mul hh₆_bd hh₆_zero hM'_hyp
        have hshift:Real.exp (-M')*(M'+1)+1/T'≤
            Real.exp 40*(Real.exp (-M)*(M+1)+1/T):=by
          have hM'_ge:M -36≤ M':=le_max_right _ _
          have hM'_le:M'≤ M:=max_le hM0 (by linarith)
          have hexp_le:Real.exp (-M')≤ Real.exp 36*Real.exp (-M):=by
            rw[← Real.exp_add];exact Real.exp_le_exp.2 (by linarith)
          have h1:Real.exp (-M')*(M'+1)≤ Real.exp 36*(Real.exp (-M)*(M+1)):=by
            have hM'_nn:0≤ M'+1:=by linarith[le_max_left 0 (M -36)]
            calc Real.exp (-M')*(M'+1)≤ (Real.exp 36*Real.exp (-M))*(M+1):=by
                  gcongr
              _=Real.exp 36*(Real.exp (-M)*(M+1)):=by ring
          have h2:1/T'≤ (4/3)*(1/T):=by
            rw[mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)];linarith
          have he36_40:Real.exp 36≤ Real.exp 40:=Real.exp_le_exp.2 (by norm_num)
          have h43_40:(4/3:ℝ)≤ Real.exp 40:=by linarith[Real.add_one_le_exp 40]
          have hpos1:0≤ Real.exp (-M)*(M+1):=by positivity
          have hpos2:0≤ 1/T:=by positivity
          nlinarith
        have hd_inv:x/d=x*(((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2):=by
          simp only[hd_def,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div_pow]
          field_simp[hd_pos.ne']
        calc ‖(∑n∈Finset.Icc 1 ⌊y⌋₊,h₆ n)‖≤ C₆*y*(Real.exp (-M')*(M'+1)+1/T'):=hbound_y
          _≤ C₆*y*(Real.exp 40*(Real.exp (-M)*(M+1)+1/T)):=by gcongr
          _=(C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T))*
                (((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2):=by rw[hy_def,hd_inv];ring
    _=(C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T))*
          ∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
            (((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2):=by rw[← Finset.mul_sum]
    _≤ (C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T))*3:=by
        gcongr
        calc∑ab∈AB.filter (fun ab=> ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)≤ T ^2),
                (((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2)
            ≤∑ab∈AB,(((1:ℝ)/2) ^ab.1*((1:ℝ)/3) ^ab.2):=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=> by positivity)
          _=(∑a∈Finset.range (N+1),((1:ℝ)/2) ^a)*
              (∑b∈Finset.range (N+1),((1:ℝ)/3) ^b):=by
              simp only[AB];rw[Finset.sum_product,Finset.sum_mul_sum]
          _≤ 2*(3/2):=mul_le_mul (geom_half_sum_le (N+1)) (geom_third_sum_le (N+1))
              (Finset.sum_nonneg fun _ _=> by positivity) (by norm_num)
          _=3:=by norm_num
    _=3*C₆*Real.exp 40*x*(Real.exp (-M)*(M+1)+1/T):=by ring
 have hpartB:‖∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
   h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)‖≤
   12*x*(1/T):=by
  calc ‖∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
          h (2 ^ab.1)*h (3 ^ab.2)*(∑n∈Finset.Icc 1 ⌊(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ))⌋₊,h₆ n)‖
      ≤∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
          x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ):=by
        refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _=> ?_)
        rw[norm_mul,norm_mul]
        calc ‖h (2 ^ab.1)‖*‖h (3 ^ab.2)‖*‖(∑n∈Finset.Icc 1 ⌊_⌋₊,h₆ n)‖
            ≤ 1*1*(x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ)):=by
              gcongr
              · exact hh_bd _
              · exact hh_bd _
              · exact norm_Ssum_le h₆ hh₆_bd _ (by positivity)
          _=x/((2 ^ab.1*3 ^ab.2:ℕ):ℝ):=by ring
    _≤∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
          (x/T)*((1/Real.sqrt 2) ^ab.1*(1/Real.sqrt 3) ^ab.2):=by
        refine Finset.sum_le_sum fun ab hab=> ?_
        have hgt:T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ):=(Finset.mem_filter.mp hab).2
        set d:=((2 ^ab.1*3 ^ab.2:ℕ):ℝ) with hd_def
        have hd_pos:0< d:=by positivity
        have hT_le_sqd:T≤ Real.sqrt d:=by
          rw[Real.le_sqrt (by linarith) hd_pos.le];exact hgt.le
        have hsqrt_pow:∀(a:ℝ),0≤ a →∀k:ℕ,Real.sqrt (a ^k)=(Real.sqrt a) ^k:=by
          intro a ha k
          induction k with
          | zero=> simp
          | succ m ih=> rw[pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg ha m),ih]
        have hsqd:Real.sqrt d=(Real.sqrt 2) ^ab.1*(Real.sqrt 3) ^ab.2:=by
          simp only[d,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
          rw[Real.sqrt_mul (by positivity),hsqrt_pow 2 (by norm_num),hsqrt_pow 3 (by norm_num)]
        have h1:x/d≤ (x/T)*(1/Real.sqrt d):=by
          rw[mul_one_div,div_div,div_le_div_iff₀ hd_pos (mul_pos (by linarith) (Real.sqrt_pos.2 hd_pos))]
          have hmul:Real.sqrt d*Real.sqrt d=d:=Real.mul_self_sqrt hd_pos.le
          have hTd:T*Real.sqrt d≤ d:=by nlinarith[Real.sqrt_pos.2 hd_pos]
          exact mul_le_mul_of_nonneg_left hTd hx_pos.le
        rw[hsqd]at h1
        have h2:1/((Real.sqrt 2) ^ab.1*(Real.sqrt 3) ^ab.2)=
            (1/Real.sqrt 2) ^ab.1*(1/Real.sqrt 3) ^ab.2:=by
          rw[one_div_pow,one_div_pow];field_simp
        rwa[h2]at h1
    _=(x/T)*∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
          ((1/Real.sqrt 2) ^ab.1*(1/Real.sqrt 3) ^ab.2):=by rw[← Finset.mul_sum]
    _≤ (x/T)*12:=by
        gcongr
        calc∑ab∈AB.filter (fun ab=> T ^2< ((2 ^ab.1*3 ^ab.2:ℕ):ℝ)),
                ((1/Real.sqrt 2) ^ab.1*(1/Real.sqrt 3) ^ab.2)
            ≤∑ab∈AB,((1/Real.sqrt 2) ^ab.1*(1/Real.sqrt 3) ^ab.2):=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=> by positivity)
          _=(∑a∈Finset.range (N+1),(1/Real.sqrt 2) ^a)*
              (∑b∈Finset.range (N+1),(1/Real.sqrt 3) ^b):=by
              simp only[AB];rw[Finset.sum_product,Finset.sum_mul_sum]
          _≤ 4*3:=mul_le_mul (geom_sqrt_half_sum_le (N+1)) (geom_sqrt_third_sum_le (N+1))
              (Finset.sum_nonneg fun _ _=> by positivity) (by norm_num)
          _=12:=by norm_num
    _=12*x*(1/T):=by ring
 refine(norm_add_le _ _).trans ?_
 have hposM:0≤ Real.exp (-M)*(M+1):=by positivity
 have hposT:0≤ 1/T:=by positivity
 nlinarith[hpartA,hpartB]
end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
end
section
open Finset Real
open scoped Classical ArithmeticFunction.Moebius
namespace SelbergBT
private lemma harmonic_ge_log_succ(z:ℕ):
  Real.log ((z:ℝ)+1)≤∑k∈Finset.Icc 1 z,(1:ℝ)/(k:ℝ):=by
 induction z with
 | zero=> simp
 | succ m ih=>
  have hIcc:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
   ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
  rw[hIcc,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)]
  have hm1_pos:(0:ℝ)< (m:ℝ)+1:=by positivity
  have hm2_pos:(0:ℝ)< (m:ℝ)+2:=by positivity
  have hlog:Real.log (((m:ℝ)+2)/((m:ℝ)+1))≤ ((m:ℝ)+2)/((m:ℝ)+1) -1:=
   Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
  rw[Real.log_div hm2_pos.ne' hm1_pos.ne']at hlog
  have hdiff:((m:ℝ)+2)/((m:ℝ)+1) -1=1/((m:ℝ)+1):=by
   field_simp[hm1_pos.ne'];ring
  push_cast
  have hadd:(m:ℝ)+1+1=(m:ℝ)+2:=by ring
  rw[hadd]
  linarith
private def rad(k:ℕ):ℕ:=
 ∏p∈k.primeFactors,p
private lemma rad_one:rad 1=1:=by simp[rad]
private lemma rad_pos{k:ℕ}:0< rad k:=by
 unfold rad
 exact Finset.prod_pos fun p hp=> (Nat.prime_of_mem_primeFactors hp).pos
private lemma rad_dvd{k:ℕ} (hk:k≠0):rad k∣k:=by
 unfold rad
 exact Finset.prod_primes_dvd _ (fun p hp=> (Nat.prime_of_mem_primeFactors hp).prime)
  (fun p hp=> Nat.dvd_of_mem_primeFactors hp)
private lemma rad_squarefree(k:ℕ):Squarefree (rad k):=by
 unfold rad
 rw[Nat.squarefree_iff_prime_squarefree]
 intro p hp hdvd
 have hsq:∀q∈k.primeFactors,Squarefree q:=fun q hq=>
  (Nat.prime_of_mem_primeFactors hq).squarefree
 have hprod_sf:∀s:Finset ℕ,(∀q∈s,Nat.Prime q) → Squarefree (∏q∈s,q):=by
  intro s hs
  induction s using Finset.induction_on with
  | empty=> simp
  | insert a s ha ih=>
   rw[Finset.prod_insert ha]
   have ha_pr:Nat.Prime a:=hs a (Finset.mem_insert_self a s)
   have hs_pr:∀q∈s,Nat.Prime q:=fun q hq=> hs q (Finset.mem_insert_of_mem hq)
   have hcop:Nat.Coprime a (∏q∈s,q):=by
    refine Nat.Coprime.prod_right fun q hq=> ?_
    have hq_pr:=hs_pr q hq
    exact(Nat.coprime_primes ha_pr hq_pr).2 (fun h=> ha (h▸hq))
   exact(Nat.squarefree_mul hcop).2 ⟨ha_pr.squarefree,ih hs_pr⟩
 exact(Nat.squarefree_iff_prime_squarefree.1
  (hprod_sf k.primeFactors (fun q hq=> Nat.prime_of_mem_primeFactors hq))) p hp hdvd
private lemma rad_eq_one_iff{k:ℕ} (hk:1≤ k):rad k=1 ↔ k=1:=by
 constructor
 ·intro h
  by_contra hne
  have hmf:Nat.Prime k.minFac:=Nat.minFac_prime hne
  have hmem:k.minFac∈k.primeFactors:=
   Nat.mem_primeFactors.2 ⟨hmf,Nat.minFac_dvd k,by omega⟩
  have hdvd:k.minFac∣rad k:=Finset.dvd_prod_of_mem _ hmem
  rw[h]at hdvd
  exact hmf.not_dvd_one hdvd
 ·rintro rfl;exact rad_one
private lemma rad_mul_prime_pow{p e k':ℕ} (hp:Nat.Prime p) (he:1≤ e) (hk':1≤ k')
  (hndvd:¬p∣k'):
  rad (p ^e*k')=p*rad k':=by
 have hpf:(p ^e*k').primeFactors=insert p k'.primeFactors:=by
  ext q
  simp only[Nat.mem_primeFactors,Finset.mem_insert]
  constructor
  ·rintro⟨hq,hqdvd,-⟩
   rcases hq.dvd_mul.1 hqdvd with h1|h2
   ·left;exact(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)
   ·right;exact⟨hq,h2,by omega⟩
  ·rintro (rfl | ⟨hq,hqdvd,-⟩)
   ·refine⟨hp,dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 he)) k',(Nat.mul_pos (pow_pos hp.pos e) hk').ne'⟩
   ·exact⟨hq,dvd_mul_of_dvd_right hqdvd _,(Nat.mul_pos (pow_pos hp.pos e) hk').ne'⟩
 have hnotmem:p∉k'.primeFactors:=fun h=> hndvd (Nat.dvd_of_mem_primeFactors h)
 unfold rad
 rw[hpf,Finset.prod_insert hnotmem]
private lemma sum_rad_fiber_le(z:ℕ) (m:ℕ) (hm_pos:1≤ m) (hm_sf:Squarefree m):
  ∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=m),(1:ℝ)/(k:ℝ)≤
   1/(Nat.totient m:ℝ):=by
 induction m using Nat.strong_induction_on with
 | _ m ih=>
  by_cases hm1:m=1
  ·subst hm1
   have hsub:(Finset.Icc 1 z).filter (fun k=> rad k=1)⊆{1}:=by
    intro k hk
    simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]at hk ⊢
    exact(rad_eq_one_iff hk.1.1).1 hk.2
   calc∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=1),(1:ℝ)/(k:ℝ)
       ≤∑k∈({1}:Finset ℕ),(1:ℝ)/(k:ℝ):=
         Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)
     _=1/(Nat.totient 1:ℝ):=by simp
  ·set p:=m.minFac with hp_def
   have hp_pr:Nat.Prime p:=Nat.minFac_prime hm1
   have hp_dvd:p∣m:=Nat.minFac_dvd m
   set m':=m/p with hm'_def
   have hm_eq:m=p*m':=(Nat.mul_div_cancel' hp_dvd).symm
   have hm'_pos:1≤ m':=Nat.div_pos (Nat.le_of_dvd hm_pos hp_dvd) hp_pr.pos
   have hm'_lt:m'< m:=Nat.div_lt_self hm_pos hp_pr.one_lt
   have hcop:Nat.Coprime p m':=by
    rw[hp_pr.coprime_iff_not_dvd]
    intro hpm'
    have hpsq:p*p∣m:=by rw[hm_eq];exact mul_dvd_mul_left p hpm'
    exact hp_pr.ne_one (Nat.isUnit_iff.1 (hm_sf p hpsq))
   have hm'_sf:Squarefree m':=((Nat.squarefree_mul hcop).1 (hm_eq▸hm_sf)).2
   have hprod_le:∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=m),(1:ℝ)/(k:ℝ)≤
     (∑e∈Finset.Icc 1 z,(1:ℝ)/((p:ℝ) ^e))*
     (∑k'∈(Finset.Icc 1 z).filter (fun k'=> rad k'=m'),(1:ℝ)/(k':ℝ)):=by
    rw[Finset.sum_mul_sum]
    let g:ℕ → ℕ×ℕ:=fun k=> (k.factorization p,k/p ^(k.factorization p))
    have hinj:Set.InjOn g (((Finset.Icc 1 z).filter (fun k=> rad k=m)):Set ℕ):=by
     intro k₁ hk₁ k₂ hk₂ heq
     simp only[g,Prod.mk.injEq]at heq
     have hd₁:p ^(k₁.factorization p)∣k₁:=Nat.ordProj_dvd k₁ p
     have hd₂:p ^(k₂.factorization p)∣k₂:=Nat.ordProj_dvd k₂ p
     rw[← Nat.mul_div_cancel' hd₁,← Nat.mul_div_cancel' hd₂,heq.2,heq.1]
    have hmaps:(((Finset.Icc 1 z).filter (fun k=> rad k=m)).image g)⊆
      Finset.Icc 1 z×ˢ (Finset.Icc 1 z).filter (fun k'=> rad k'=m'):=by
     intro ek' hek'
     rcases Finset.mem_image.1 hek' with⟨k,hk,rfl⟩
     simp only[Finset.mem_filter,Finset.mem_Icc]at hk
     simp only[g,Finset.mem_product,Finset.mem_Icc,Finset.mem_filter]
     have hk_ne:k≠0:=by omega
     have hp_dvd_k:p∣k:=by
      have:=rad_dvd hk_ne;rw[hk.2]at this;exact hp_dvd.trans this
     have he1:1≤ k.factorization p:=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
       ((Nat.support_factorization k▸Nat.mem_primeFactors.2 ⟨hp_pr,hp_dvd_k,hk_ne⟩)))
     have hez:k.factorization p≤ z:=by
      have h1:k.factorization p≤ 2 ^(k.factorization p):=Nat.lt_two_pow_self.le
      have h2:2 ^(k.factorization p)≤ p ^(k.factorization p):=Nat.pow_le_pow_left hp_pr.two_le _
      have h3:p ^(k.factorization p)≤ k:=Nat.le_of_dvd hk.1.1 (Nat.ordProj_dvd k p)
      omega
     have hdvd_k:p ^(k.factorization p)∣k:=Nat.ordProj_dvd k p
     set k':=k/p ^(k.factorization p) with hk'_def
     have hk'_pos:1≤ k':=Nat.div_pos (Nat.le_of_dvd hk.1.1 hdvd_k) (pow_pos hp_pr.pos _)
     have hk'_le:k'≤ z:=(Nat.div_le_self k _).trans hk.1.2
     have hndvd_k':¬p∣k':=Nat.not_dvd_ordCompl hp_pr hk_ne
     have hrad_k':rad k'=m':=by
      have hmul:p ^(k.factorization p)*k'=k:=Nat.mul_div_cancel' hdvd_k
      have hrad:=rad_mul_prime_pow hp_pr he1 hk'_pos hndvd_k'
      rw[hmul,hk.2,hm_eq]at hrad
      exact Nat.eq_of_mul_eq_mul_left hp_pr.pos hrad.symm
     exact⟨⟨he1,hez⟩,⟨hk'_pos,hk'_le⟩,hrad_k'⟩
    have hrew:∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=m),(1:ℝ)/(k:ℝ)=
      ∑ek'∈((Finset.Icc 1 z).filter (fun k=> rad k=m)).image g,
       (1:ℝ)/((p:ℝ) ^ek'.1)*((1:ℝ)/(ek'.2:ℝ)):=by
     rw[Finset.sum_image (fun a ha b hb h=> hinj ha hb h)]
     refine Finset.sum_congr rfl fun k _=> ?_
     have hdvd_k:p ^(k.factorization p)∣k:=Nat.ordProj_dvd k p
     have hmul:((p ^(k.factorization p)*(k/p ^(k.factorization p)):ℕ):ℝ)=(k:ℝ):=by
      exact_mod_cast Nat.mul_div_cancel' hdvd_k
     simp only[g]
     rw[← hmul];push_cast;ring
    rw[hrew,← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _=> by positivity)
   have hgeom:∑e∈Finset.Icc 1 z,(1:ℝ)/((p:ℝ) ^e)≤ 1/((p:ℝ) -1):=by
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
    have hp_ge2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
    have hrew:∑e∈Finset.Icc 1 z,(1:ℝ)/((p:ℝ) ^e)=
      (1/(p:ℝ))*∑j∈Finset.range z,((1:ℝ)/(p:ℝ)) ^j:=by
     rw[Finset.mul_sum]
     refine Finset.sum_bij (fun e _=> e -1) ?_ ?_ ?_ ?_
     ·intro e he;simp only[Finset.mem_Icc,Finset.mem_range]at he ⊢;omega
     ·intro e₁ he₁ e₂ he₂ heq;simp only[Finset.mem_Icc]at he₁ he₂;omega
     ·intro j hj;simp only[Finset.mem_range]at hj
      exact⟨j+1,by simp only[Finset.mem_Icc];omega,by omega⟩
     ·intro e he
      simp only[Finset.mem_Icc]at he
      have he_eq:e=1+(e -1):=by omega
      conv_lhs=> rw[he_eq,pow_add,pow_one]
      rw[one_div_pow];field_simp[hp_pos.ne']
    rw[hrew,geom_sum_eq (by
     have:(1:ℝ)/(p:ℝ)≤ 1/2:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
     linarith)]
    have h1:(((1:ℝ)/(p:ℝ)) ^z -1)/((1:ℝ)/(p:ℝ) -1)≤ 1/(1 -(1:ℝ)/(p:ℝ)):=by
     have hrew2:(((1:ℝ)/(p:ℝ)) ^z -1)/((1:ℝ)/(p:ℝ) -1)=
       (1 -((1:ℝ)/(p:ℝ)) ^z)/(1 -(1:ℝ)/(p:ℝ)):=by
      have h1p:(1:ℝ)/(p:ℝ)≤ 1/2:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
      have hne1:(1:ℝ)/(p:ℝ) -1≠0:=by linarith
      have hne2:1 -(1:ℝ)/(p:ℝ)≠0:=by linarith
      rw[div_eq_div_iff hne1 hne2];ring
     rw[hrew2]
     have hden:0< 1 -(1:ℝ)/(p:ℝ):=by
      have:(1:ℝ)/(p:ℝ)≤ 1/2:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
      linarith
     have:0≤ ((1:ℝ)/(p:ℝ)) ^z:=by positivity
     exact div_le_div_of_nonneg_right (by linarith) hden.le
    have h2:(1/(p:ℝ))*(1/(1 -(1:ℝ)/(p:ℝ)))=1/((p:ℝ) -1):=by
     have hden:1 -(1:ℝ)/(p:ℝ)≠0:=by
      have:(1:ℝ)/(p:ℝ)≤ 1/2:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
      linarith
     field_simp[hp_pos.ne',hden,(by linarith:(p:ℝ) -1≠0)]
    calc(1/(p:ℝ))*((((1:ℝ)/(p:ℝ)) ^z -1)/((1:ℝ)/(p:ℝ) -1))
        ≤ (1/(p:ℝ))*(1/(1 -(1:ℝ)/(p:ℝ))):=mul_le_mul_of_nonneg_left h1 (by positivity)
      _=1/((p:ℝ) -1):=h2
   have hih:=ih m' hm'_lt hm'_pos hm'_sf
   have hphi_mul:(Nat.totient m:ℝ)=((p:ℝ) -1)*(Nat.totient m':ℝ):=by
    rw[hm_eq,Nat.totient_mul hcop,Nat.totient_prime hp_pr]
    push_cast [Nat.cast_sub hp_pr.one_le];ring
   calc∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=m),(1:ℝ)/(k:ℝ)
       ≤ (∑e∈Finset.Icc 1 z,(1:ℝ)/((p:ℝ) ^e))*
         (∑k'∈(Finset.Icc 1 z).filter (fun k'=> rad k'=m'),(1:ℝ)/(k':ℝ)):=hprod_le
     _≤ (1/((p:ℝ) -1))*(1/(Nat.totient m':ℝ)):=
         mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _=> by positivity) (by
           have:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
           exact div_nonneg zero_le_one (by linarith))
     _=1/(Nat.totient m:ℝ):=by rw[hphi_mul,one_div_mul_one_div]
private lemma sum_inv_totient_ge_log_succ(z:ℕ):
  Real.log ((z:ℝ)+1)≤∑m∈(Finset.Icc 1 z).filter Squarefree,(1:ℝ)/(Nat.totient m:ℝ):=by
 calc Real.log ((z:ℝ)+1)
     ≤∑k∈Finset.Icc 1 z,(1:ℝ)/(k:ℝ):=harmonic_ge_log_succ z
   _=∑m∈(Finset.Icc 1 z).filter Squarefree,
         ∑k∈(Finset.Icc 1 z).filter (fun k=> rad k=m),(1:ℝ)/(k:ℝ):=by
       rw[Finset.sum_fiberwise_of_maps_to]
       intro k hk
       simp only[Finset.mem_Icc,Finset.mem_filter]at hk ⊢
       exact⟨⟨rad_pos,(Nat.le_of_dvd hk.1 (rad_dvd (by omega))).trans hk.2⟩,rad_squarefree k⟩
   _≤∑m∈(Finset.Icc 1 z).filter Squarefree,(1:ℝ)/(Nat.totient m:ℝ):=by
       refine Finset.sum_le_sum fun m hm=> ?_
       simp only[Finset.mem_filter,Finset.mem_Icc]at hm
       exact sum_rad_fiber_le z m hm.1.1 hm.2
private lemma div_totient_eq_sum_divisors(d:ℕ) (hd_pos:1≤ d) (hd_sf:Squarefree d):
  (d:ℝ)/(Nat.totient d:ℝ)=∑a∈d.divisors,(1:ℝ)/(Nat.totient a:ℝ):=by
 induction d using Nat.strong_induction_on with
 | _ d ih=>
  by_cases hd1:d=1
  ·subst hd1;simp
  ·set p:=d.minFac with hp_def
   have hp_pr:Nat.Prime p:=Nat.minFac_prime hd1
   have hp_dvd:p∣d:=Nat.minFac_dvd d
   set d':=d/p with hd'_def
   have hd_eq:d=p*d':=(Nat.mul_div_cancel' hp_dvd).symm
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp_pr.pos
   have hd'_lt:d'< d:=Nat.div_lt_self hd_pos hp_pr.one_lt
   have hcop:Nat.Coprime p d':=by
    rw[hp_pr.coprime_iff_not_dvd]
    intro hpd'
    exact hp_pr.ne_one (Nat.isUnit_iff.1 (hd_sf p (by rw[hd_eq];exact mul_dvd_mul_left p hpd')))
   have hd'_sf:Squarefree d':=((Nat.squarefree_mul hcop).1 (hd_eq▸hd_sf)).2
   have hih:=ih d' hd'_lt hd'_pos hd'_sf
   have hdiv_eq:d.divisors=d'.divisors∪d'.divisors.image (p*·):=by
    rw[hd_eq]
    ext a
    simp only[Nat.mem_divisors,Finset.mem_union,Finset.mem_image]
    constructor
    ·rintro⟨ha,hne⟩
     by_cases hpa:p∣a
     ·right
      rcases hpa with⟨b,rfl⟩
      exact⟨b,⟨Nat.dvd_of_mul_dvd_mul_left hp_pr.pos ha,by omega⟩,rfl⟩
     ·left
      exact⟨(hp_pr.coprime_iff_not_dvd.2 hpa).symm.dvd_of_dvd_mul_left ha,by omega⟩
    ·rintro (⟨ha,-⟩ | ⟨b,⟨hb,-⟩,rfl⟩)
     ·exact⟨dvd_mul_of_dvd_right ha p,(Nat.mul_pos hp_pr.pos hd'_pos).ne'⟩
     ·exact⟨mul_dvd_mul_left p hb,(Nat.mul_pos hp_pr.pos hd'_pos).ne'⟩
   have hdisj:Disjoint d'.divisors (d'.divisors.image (p*·)):=by
    rw[Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.1 ha2 with⟨b,_,rfl⟩
    have hpd':p∣d':=(dvd_mul_right p b).trans (Nat.dvd_of_mem_divisors ha1)
    exact(hp_pr.coprime_iff_not_dvd.1 hcop) hpd'
   rw[hdiv_eq,Finset.sum_union hdisj,Finset.sum_image (fun a _ b _ h=> Nat.eq_of_mul_eq_mul_left hp_pr.pos h)]
   have himg_eq:∑a∈d'.divisors,(1:ℝ)/(Nat.totient (p*a):ℝ)=
     (1/((p:ℝ) -1))*∑a∈d'.divisors,(1:ℝ)/(Nat.totient a:ℝ):=by
    rw[Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha=> ?_
    have hcop_pa:Nat.Coprime p a:=hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ha)
    rw[Nat.totient_mul hcop_pa,Nat.totient_prime hp_pr,Nat.cast_mul,Nat.cast_sub hp_pr.one_le,Nat.cast_one,one_div_mul_one_div]
   rw[himg_eq,← hih]
   have hphi_d:(Nat.totient d:ℝ)=((p:ℝ) -1)*(Nat.totient d':ℝ):=by
    rw[hd_eq,Nat.totient_mul hcop,Nat.totient_prime hp_pr]
    push_cast [Nat.cast_sub hp_pr.one_le];ring
   have hp_ge2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
   have hphi_d'_pos:(0:ℝ)< (Nat.totient d':ℝ):=by
    exact_mod_cast Nat.totient_pos.2 hd'_pos
   rw[hphi_d,hd_eq];push_cast
   field_simp[(by linarith:(p:ℝ) -1≠0),hphi_d'_pos.ne'];ring
private lemma count_multiples_Ioc_le(u h:ℝ) (hu:0≤ u) (hh:0≤ h) (L:ℕ) (hL:1≤ L):
  |(((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> L∣n)).card:ℝ) -h/(L:ℝ)| ≤ 2:=by
 have hcard:((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> L∣n)).card=
   ⌊u+h⌋₊/L -⌊u⌋₊/L:=by
  have hbij:((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> L∣n)).card=
    (Finset.Ioc (⌊u⌋₊/L) (⌊u+h⌋₊/L)).card:=by
   refine Finset.card_bij (fun n _=> n/L) ?_ ?_ ?_
   ·intro n hn
    simp only[Finset.mem_filter,Finset.mem_Ioc]at hn ⊢
    refine⟨?_,Nat.div_le_div_right hn.1.2⟩
    by_contra hle
    push_neg at hle
    have h1:n/L*L≤ ⌊u⌋₊/L*L:=Nat.mul_le_mul_right L hle
    rw[Nat.div_mul_cancel hn.2]at h1
    have h2:⌊u⌋₊/L*L≤ ⌊u⌋₊:=Nat.div_mul_le_self ⌊u⌋₊ L
    omega
   ·intro n₁ hn₁ n₂ hn₂ heq
    simp only[Finset.mem_filter]at hn₁ hn₂
    rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq]
   ·intro m hm
    simp only[Finset.mem_Ioc]at hm
    refine⟨L*m,?_,Nat.mul_div_cancel_left m hL⟩
    simp only[Finset.mem_filter,Finset.mem_Ioc]
    refine⟨⟨?_,(Nat.mul_le_mul_left L hm.2).trans (Nat.mul_div_le ⌊u+h⌋₊ L)⟩,dvd_mul_right L m⟩
    have h1:⌊u⌋₊< (⌊u⌋₊/L+1)*L:=by have:=Nat.lt_div_mul_add (a:=⌊u⌋₊) hL;linarith
    have h2:(⌊u⌋₊/L+1)*L≤ m*L:=Nat.mul_le_mul_right L hm.1
    linarith[mul_comm L m]
  rw[hbij];simp
 rw[hcard,Nat.cast_sub (Nat.div_le_div_right (Nat.floor_mono (by linarith)))]
 have hL_pos:(0:ℝ)< (L:ℝ):=by positivity
 have h1:(⌊u+h⌋₊/L:ℕ)≤ (u+h)/(L:ℝ):=by
  rw[le_div_iff₀ hL_pos]
  exact(by exact_mod_cast Nat.div_mul_le_self ⌊u+h⌋₊ L:((⌊u+h⌋₊/L:ℕ):ℝ)*(L:ℝ)≤ (⌊u+h⌋₊:ℝ)).trans
   (Nat.floor_le (by linarith))
 have h2:(u+h)/(L:ℝ) -2≤ (⌊u+h⌋₊/L:ℕ):=by
  have ha:(u+h) -1< (⌊u+h⌋₊:ℝ):=by linarith[Nat.lt_floor_add_one (u+h)]
  have hb:(⌊u+h⌋₊:ℝ)< ((⌊u+h⌋₊/L:ℕ):ℝ)*(L:ℝ)+(L:ℝ):=by
   have:=Nat.lt_div_mul_add (a:=⌊u+h⌋₊) hL
   have hcast:(⌊u+h⌋₊:ℝ)< ((⌊u+h⌋₊/L*L+L:ℕ):ℝ):=by exact_mod_cast this
   push_cast at hcast;linarith
  have hdiv:(u+h -1)/(L:ℝ)< ((⌊u+h⌋₊/L:ℕ):ℝ)+1:=by
   rw[div_lt_iff₀ hL_pos];linarith
  have h1L:1/(L:ℝ)≤ 1:=by rw[div_le_one hL_pos];exact_mod_cast hL
  have:(u+h -1)/(L:ℝ)=(u+h)/(L:ℝ) -1/(L:ℝ):=by ring
  linarith
 have h3:(⌊u⌋₊/L:ℕ)≤ u/(L:ℝ):=by
  rw[le_div_iff₀ hL_pos]
  exact(by exact_mod_cast Nat.div_mul_le_self ⌊u⌋₊ L:((⌊u⌋₊/L:ℕ):ℝ)*(L:ℝ)≤ (⌊u⌋₊:ℝ)).trans
   (Nat.floor_le hu)
 have h4:u/(L:ℝ) -2≤ (⌊u⌋₊/L:ℕ):=by
  have ha:u -1< (⌊u⌋₊:ℝ):=by linarith[Nat.lt_floor_add_one u]
  have hb:(⌊u⌋₊:ℝ)< ((⌊u⌋₊/L:ℕ):ℝ)*(L:ℝ)+(L:ℝ):=by
   have:=Nat.lt_div_mul_add (a:=⌊u⌋₊) hL
   have hcast:(⌊u⌋₊:ℝ)< ((⌊u⌋₊/L*L+L:ℕ):ℝ):=by exact_mod_cast this
   push_cast at hcast;linarith
  have hdiv:(u -1)/(L:ℝ)< ((⌊u⌋₊/L:ℕ):ℝ)+1:=by
   rw[div_lt_iff₀ hL_pos];linarith
  have h1L:1/(L:ℝ)≤ 1:=by rw[div_le_one hL_pos];exact_mod_cast hL
  have:(u -1)/(L:ℝ)=u/(L:ℝ) -1/(L:ℝ):=by ring
  linarith
 have hrew:(u+h)/(L:ℝ) -u/(L:ℝ)=h/(L:ℝ):=by ring
 rw[abs_le]
 constructor<;> linarith
set_option maxHeartbeats 800000 in
private lemma selberg_sieve_bound(u h:ℝ) (hu:2≤ u) (hh:256< h):
  (((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
   16*h/Real.log h:=by
 set z:=⌊h ^(1/4:ℝ)⌋₊ with hz_def
 have hh_pos:0< h:=by linarith
 have hq_gt4:4< h ^(1/4:ℝ):=by
  calc(4:ℝ)=(256:ℝ) ^(1/4:ℝ):=by
        have:(256:ℝ)=4 ^(4:ℝ):=by norm_num
        rw[this,← Real.rpow_mul (by norm_num)];norm_num
    _< h ^(1/4:ℝ):=Real.rpow_lt_rpow (by norm_num) hh (by norm_num)
 have hz4:4≤ z:=Nat.le_floor hq_gt4.le
 have hz_le:(z:ℝ)≤ h ^(1/4:ℝ):=Nat.floor_le (by positivity)
 have hz_gt:h ^(1/4:ℝ)< (z:ℝ)+1:=Nat.lt_floor_add_one _
 set D:=(Finset.Icc 1 z).filter Squarefree with hD_def
 set G:ℝ:=∑m∈D,(1:ℝ)/(Nat.totient m:ℝ) with hG_def
 have hG_ge:(1/4:ℝ)*Real.log h≤ G:=by
  have h1:=sum_inv_totient_ge_log_succ z
  have h2:(1/4:ℝ)*Real.log h≤ Real.log ((z:ℝ)+1):=by
   have:=Real.log_le_log (Real.rpow_pos_of_pos hh_pos _) hz_gt.le
   rwa[Real.log_rpow hh_pos]at this
  linarith
 have hlogh_pos:0< Real.log h:=Real.log_pos (by linarith)
 have hG_pos:0< G:=lt_of_lt_of_le (by positivity) hG_ge
 let lam:ℕ → ℝ:=fun d=>
  ((μ d:ℤ):ℝ)*((d:ℝ)/(Nat.totient d:ℝ))*
   (∑m∈D.filter (fun m=> m≤ z/d∧Nat.Coprime m d),(1:ℝ)/(Nat.totient m:ℝ))/G
 have hlam1:lam 1=1:=by
  simp only[lam,ArithmeticFunction.moebius_apply_one,Int.cast_one,Nat.cast_one,
   Nat.totient_one,div_one,one_mul,Nat.div_one,Nat.coprime_one_right_eq_true,and_true]
  have hfilt:D.filter (fun m=> m≤ z)=D:=
   Finset.filter_true_of_mem fun m hm=> (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  rw[hfilt]
  exact div_self hG_pos.ne'
 have hlam_abs:∀d∈D,|lam d| ≤ 1:=by
  intro d hd
  simp only[D,Finset.mem_filter,Finset.mem_Icc]at hd
  have hphi_pos:(0:ℝ)< (Nat.totient d:ℝ):=by exact_mod_cast Nat.totient_pos.2 hd.1.1
  have hmu_abs:|((μ d:ℤ):ℝ)| ≤ 1:=by
   have:|μ d| ≤ 1:=by
    rw[ArithmeticFunction.moebius_apply_of_squarefree hd.2]
    simp
   exact_mod_cast this
  have hprod_le_G:((d:ℝ)/(Nat.totient d:ℝ))*
    (∑m∈D.filter (fun m=> m≤ z/d∧Nat.Coprime m d),(1:ℝ)/(Nat.totient m:ℝ))≤ G:=by
   rw[div_totient_eq_sum_divisors d hd.1.1 hd.2,Finset.sum_mul_sum]
   set S:=d.divisors×ˢ D.filter (fun m=> m≤ z/d∧Nat.Coprime m d)
   let f:ℕ×ℕ → ℕ:=fun am=> am.1*am.2
   have hinj:Set.InjOn f (S:Set (ℕ×ℕ)):=by
    intro am₁ ham₁ am₂ ham₂ heq
    simp only[S,Finset.mem_coe,Finset.mem_product,Nat.mem_divisors,D,Finset.mem_filter]at ham₁ ham₂
    have hg1:Nat.gcd (am₁.1*am₁.2) d=am₁.1:=
     Nat.dvd_antisymm
      ((ham₁.2.2.2.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
      (Nat.dvd_gcd (dvd_mul_right _ _) ham₁.1.1)
    have hg2:Nat.gcd (am₂.1*am₂.2) d=am₂.1:=
     Nat.dvd_antisymm
      ((ham₂.2.2.2.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
      (Nat.dvd_gcd (dvd_mul_right _ _) ham₂.1.1)
    dsimp only[f]at heq
    have ha_eq:am₁.1=am₂.1:=by rw[← hg1,← hg2];exact congrArg (fun t=> Nat.gcd t d) heq
    have ha_pos:0< am₁.1:=Nat.pos_of_dvd_of_pos ham₁.1.1 hd.1.1
    have hm_eq:am₁.2=am₂.2:=Nat.eq_of_mul_eq_mul_left ha_pos (ha_eq▸heq)
    exact Prod.ext ha_eq hm_eq
   have hmaps:S.image f⊆D:=by
    intro n hn
    rcases Finset.mem_image.1 hn with⟨am,ham,rfl⟩
    simp only[S,Finset.mem_product,Nat.mem_divisors,D,Finset.mem_filter,Finset.mem_Icc]at ham ⊢
    have ha_pos:0< am.1:=Nat.pos_of_dvd_of_pos ham.1.1 hd.1.1
    have ha_le:am.1≤ d:=Nat.le_of_dvd hd.1.1 ham.1.1
    have hcop_am:Nat.Coprime am.1 am.2:=(ham.2.2.2.coprime_dvd_right ham.1.1).symm
    have ha_sf:Squarefree am.1:=hd.2.squarefree_of_dvd ham.1.1
    refine⟨⟨Nat.mul_pos ha_pos ham.2.1.1.1,?_⟩,(Nat.squarefree_mul hcop_am).2 ⟨ha_sf,ham.2.1.2⟩⟩
    calc am.1*am.2≤ d*(z/d):=Nat.mul_le_mul ha_le ham.2.2.1
      _≤ z:=Nat.mul_div_le z d
   have hrew:∑am∈S,(1:ℝ)/(Nat.totient am.1:ℝ)*((1:ℝ)/(Nat.totient am.2:ℝ))=
     ∑n∈S.image f,(1:ℝ)/(Nat.totient n:ℝ):=by
    rw[Finset.sum_image (fun x hx y hy h=> hinj hx hy h)]
    refine Finset.sum_congr rfl fun am ham=> ?_
    simp only[S,Finset.mem_product,Nat.mem_divisors,Finset.mem_filter]at ham
    have hcop_am:Nat.Coprime am.1 am.2:=(ham.2.2.2.coprime_dvd_right ham.1.1).symm
    simp only[f,Nat.totient_mul hcop_am];push_cast;ring
   rw[← Finset.sum_product',hrew]
   exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _=> by positivity)
  have hnn:0≤ ((d:ℝ)/(Nat.totient d:ℝ))*
    (∑m∈D.filter (fun m=> m≤ z/d∧Nat.Coprime m d),(1:ℝ)/(Nat.totient m:ℝ)):=by
   have:0≤∑m∈D.filter (fun m=> m≤ z/d∧Nat.Coprime m d),(1:ℝ)/(Nat.totient m:ℝ):=
    Finset.sum_nonneg fun _ _=> by positivity
   positivity
  simp only[lam]
  rw[abs_div,mul_assoc,abs_mul,abs_of_nonneg hnn,abs_of_pos hG_pos,div_le_one hG_pos]
  calc |((μ d:ℤ):ℝ)| *(((d:ℝ)/(Nat.totient d:ℝ))*_)
      ≤ 1*(((d:ℝ)/(Nat.totient d:ℝ))*_):=mul_le_mul_of_nonneg_right hmu_abs hnn
    _=((d:ℝ)/(Nat.totient d:ℝ))*_:=one_mul _
    _≤ G:=hprod_le_G
 have hy_eval:∀r∈D,
   ∑d∈D.filter (fun d=> r∣d),lam d/(d:ℝ)=((μ r:ℤ):ℝ)/(G*(Nat.totient r:ℝ)):=by
  intro r hr
  simp only[D,Finset.mem_filter,Finset.mem_Icc]at hr
  have hr_pos:0< r:=hr.1.1
  set Kr:=D.filter (fun k=> k≤ z/r∧Nat.Coprime k r)
  have hbij_k:∑d∈D.filter (fun d=> r∣d),lam d/(d:ℝ)=
    ∑k∈Kr,lam (r*k)/((r*k:ℕ):ℝ):=by
   refine Finset.sum_bij (fun d _=> d/r) ?_ ?_ ?_ ?_
   ·intro d hd
    simp only[Kr,D,Finset.mem_filter,Finset.mem_Icc]at hd ⊢
    have hk_pos:1≤ d/r:=Nat.div_pos (Nat.le_of_dvd hd.1.1.1 hd.2) hr_pos
    have hk_le:d/r≤ z/r:=Nat.div_le_div_right hd.1.1.2
    have hdmul:r*(d/r)=d:=Nat.mul_div_cancel' hd.2
    have hcop_kr:Nat.Coprime (d/r) r:=by
     rw[Nat.coprime_comm]
     exact Nat.coprime_of_squarefree_mul (hdmul.symm▸hd.1.2)
    have hk_sf:Squarefree (d/r):=hd.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hd.2)
    exact⟨⟨⟨hk_pos,hk_le.trans (Nat.div_le_self z r)⟩,hk_sf⟩,hk_le,hcop_kr⟩
   ·intro d₁ hd₁ d₂ hd₂ heq
    simp only[Finset.mem_filter]at hd₁ hd₂
    rw[← Nat.mul_div_cancel' hd₁.2,← Nat.mul_div_cancel' hd₂.2,heq]
   ·intro k hk
    simp only[Kr,D,Finset.mem_filter,Finset.mem_Icc]at hk
    refine⟨r*k,?_,Nat.mul_div_cancel_left k hr_pos⟩
    simp only[D,Finset.mem_filter,Finset.mem_Icc]
    refine⟨⟨⟨Nat.mul_pos hr_pos hk.1.1.1,(Nat.mul_le_mul_left r hk.2.1).trans (Nat.mul_div_le z r)⟩,
     (Nat.squarefree_mul hk.2.2.symm).2 ⟨hr.2,hk.1.2⟩⟩,dvd_mul_right r k⟩
   ·intro d hd
    simp only[Finset.mem_filter]at hd
    rw[Nat.mul_div_cancel' hd.2]
  rw[hbij_k]
  have hexp:∑k∈Kr,lam (r*k)/((r*k:ℕ):ℝ)=
    (((μ r:ℤ):ℝ)/(G*(Nat.totient r:ℝ)))*
     ∑k∈Kr,∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),
      ((μ k:ℤ):ℝ)/((Nat.totient k:ℝ)*(Nat.totient m:ℝ)):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun k hk=> ?_
   simp only[Kr,D,Finset.mem_filter,Finset.mem_Icc]at hk
   have hcop_rk:Nat.Coprime r k:=hk.2.2.symm
   have hrk_ne:((r*k:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.mul_pos hr_pos hk.1.1.1).ne'
   have hphi_rk:(Nat.totient (r*k):ℝ)=(Nat.totient r:ℝ)*(Nat.totient k:ℝ):=by
    rw[Nat.totient_mul hcop_rk];push_cast;ring
   have hmu_rk:((μ (r*k):ℤ):ℝ)=((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ):=by
    rw[ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk];push_cast;ring
   simp only[lam,hphi_rk,hmu_rk]
   have hsimp:(((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ)*(((r*k:ℕ):ℝ)/((Nat.totient r:ℝ)*(Nat.totient k:ℝ)))*
     ∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),(1:ℝ)/(Nat.totient m:ℝ))/
     G/((r*k:ℕ):ℝ)=
     (((μ r:ℤ):ℝ)/(G*(Nat.totient r:ℝ)))*
     ∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),
      ((μ k:ℤ):ℝ)/((Nat.totient k:ℝ)*(Nat.totient m:ℝ)):=by
    have h1:(((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ)*(((r*k:ℕ):ℝ)/((Nat.totient r:ℝ)*(Nat.totient k:ℝ)))*
      ∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),(1:ℝ)/(Nat.totient m:ℝ))/
      G/((r*k:ℕ):ℝ)=
      ((((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ))/(G*(Nat.totient r:ℝ)*(Nat.totient k:ℝ)))*
      ∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),(1:ℝ)/(Nat.totient m:ℝ):=by
     field_simp[hrk_ne,hG_pos.ne',
      (show(Nat.totient r:ℝ)≠0 by exact_mod_cast (Nat.totient_pos.2 hr_pos).ne'),
      (show(Nat.totient k:ℝ)≠0 by exact_mod_cast (Nat.totient_pos.2 hk.1.1.1).ne')]
    rw[h1,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _=> by ring
   exact hsimp
  rw[hexp]
  have hdouble:∑k∈Kr,∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),
    ((μ k:ℤ):ℝ)/((Nat.totient k:ℝ)*(Nat.totient m:ℝ))=1:=by
   have hswap:∑k∈Kr,∑m∈D.filter (fun m=> m≤ z/(r*k)∧Nat.Coprime m (r*k)),
     ((μ k:ℤ):ℝ)/((Nat.totient k:ℝ)*(Nat.totient m:ℝ))=
     ∑n∈Kr,(1/(Nat.totient n:ℝ))*∑k∈n.divisors,((μ k:ℤ):ℝ):=by
    conv_lhs=> rw[Finset.sum_sigma']
    conv_rhs=>
     rw[Finset.sum_congr rfl (fun n _=> Finset.mul_sum n.divisors _ _)]
     rw[Finset.sum_sigma']
    refine Finset.sum_bij (fun km _=> ⟨km.1*km.2,km.1⟩) ?_ ?_ ?_ ?_
    ·intro km hkm
     simp only[Finset.mem_sigma,Kr,D,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]at hkm ⊢
     have hcop_mk:Nat.Coprime km.2 km.1:=hkm.2.2.2.coprime_dvd_right (dvd_mul_left km.1 r)
     have hcop_mr:Nat.Coprime km.2 r:=hkm.2.2.2.coprime_dvd_right (dvd_mul_right r km.1)
     have hle_zr:km.1*km.2≤ z/r:=by
      have h1:km.2≤ (z/r)/km.1:=by rw[Nat.div_div_eq_div_mul];exact hkm.2.2.1
      exact(Nat.mul_le_mul_left km.1 h1).trans (Nat.mul_div_le (z/r) km.1)
     refine⟨⟨⟨⟨Nat.mul_pos hkm.1.1.1.1 hkm.2.1.1.1,hle_zr.trans (Nat.div_le_self z r)⟩,
      (Nat.squarefree_mul hcop_mk.symm).2 ⟨hkm.1.1.2,hkm.2.1.2⟩⟩,
      hle_zr,hkm.1.2.2.mul_left hcop_mr⟩,dvd_mul_right km.1 km.2,(Nat.mul_pos hkm.1.1.1.1 hkm.2.1.1.1).ne'⟩
    ·intro km₁ hkm₁ km₂ hkm₂ heq
     simp only[Sigma.mk.inj_iff,heq_eq_eq]at heq
     rcases heq with⟨hprod,hk_eq⟩
     simp only[Finset.mem_sigma,Kr,D,Finset.mem_filter,Finset.mem_Icc]at hkm₁
     have hm_eq:km₁.2=km₂.2:=Nat.eq_of_mul_eq_mul_left hkm₁.1.1.1.1 (hk_eq▸hprod)
     cases km₁;cases km₂;simp only at hk_eq hm_eq;subst hk_eq;subst hm_eq;rfl
    ·intro nk hnk
     simp only[Finset.mem_sigma,Kr,D,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]at hnk
     have hk_pos:1≤ nk.2:=Nat.pos_of_dvd_of_pos hnk.2.1 hnk.1.1.1.1
     have hm_pos:1≤ nk.1/nk.2:=Nat.div_pos (Nat.le_of_dvd hnk.1.1.1.1 hnk.2.1) hk_pos
     have hmul:nk.2*(nk.1/nk.2)=nk.1:=Nat.mul_div_cancel' hnk.2.1
     have hcop_km:Nat.Coprime nk.2 (nk.1/nk.2):=
      Nat.coprime_of_squarefree_mul (hmul.symm▸hnk.1.1.2)
     refine⟨⟨nk.2,nk.1/nk.2⟩,?_,?_⟩
     ·simp only[Finset.mem_sigma,Kr,D,Finset.mem_filter,Finset.mem_Icc]
      have hk_le_n:nk.2≤ nk.1:=Nat.le_of_dvd hnk.1.1.1.1 hnk.2.1
      have hm_le:nk.1/nk.2≤ z/(r*nk.2):=by
       rw[← Nat.div_div_eq_div_mul];exact Nat.div_le_div_right hnk.1.2.1
      refine⟨⟨⟨⟨hk_pos,hk_le_n.trans hnk.1.1.1.2⟩,hnk.1.1.2.squarefree_of_dvd hnk.2.1⟩,
       hk_le_n.trans hnk.1.2.1,hnk.1.2.2.coprime_dvd_left hnk.2.1⟩,
       ⟨⟨hm_pos,(Nat.div_le_self nk.1 nk.2).trans hnk.1.1.1.2⟩,
        hnk.1.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hnk.2.1)⟩,
       hm_le,(hnk.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hnk.2.1)).mul_right hcop_km.symm⟩
     ·simp only[hmul]
    ·intro km hkm
     simp only[Finset.mem_sigma,Finset.mem_filter]at hkm
     have hcop_mk:Nat.Coprime km.1 km.2:=(hkm.2.2.2.coprime_dvd_right (dvd_mul_left km.1 r)).symm
     rw[Nat.totient_mul hcop_mk];push_cast;ring
   rw[hswap]
   have h1_mem:1∈Kr:=by
    simp only[Kr,D,Finset.mem_filter,Finset.mem_Icc]
    exact⟨⟨⟨le_rfl,by omega⟩,squarefree_one⟩,Nat.div_pos hr.1.2 hr_pos,Nat.coprime_one_left r⟩
   rw[Finset.sum_eq_single 1]
   ·simp
   ·intro n _ hn1
    have hmu_sum:∑k∈n.divisors,(μ k:ℤ)=0:=by
     have:=ArithmeticFunction.moebius_mul_coe_zeta
     have h:=congrFun (congrArg DFunLike.coe this) n
     simp only[ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,if_neg hn1]at h
     have h1:∀x∈n.divisorsAntidiagonal,(μ x.1:ℤ)*((ArithmeticFunction.zeta:ArithmeticFunction ℕ):ArithmeticFunction ℤ) x.2=μ x.1:=by
      intro x hx
      have hx2:x.2≠0:=by
       intro h0
       have hm:=(Nat.mem_divisorsAntidiagonal.1 hx).1
       rw[h0,mul_zero]at hm
       exact(Nat.mem_divisorsAntidiagonal.1 hx).2 hm.symm
      rw[ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,if_neg hx2]
      simp
     rw[Finset.sum_congr rfl h1,Nat.sum_divisorsAntidiagonal (f:=fun a _=> (μ a:ℤ))]at h
     exact h
    have hmu_r:∑k∈n.divisors,((μ k:ℤ):ℝ)=0:=by exact_mod_cast hmu_sum
    rw[hmu_r,mul_zero]
   ·intro h;exact absurd h1_mem h
  rw[hdouble,mul_one]
 have hQ_eq:∑d₁∈D,∑d₂∈D,lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ)=1/G:=by
  have hrew:∑d₁∈D,∑d₂∈D,lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ)=
    ∑r∈D,(Nat.totient r:ℝ)*(∑d∈D.filter (fun d=> r∣d),lam d/(d:ℝ)) ^2:=by
   have hterm:∀d₁∈D,∀d₂∈D,
     lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ)=
      ∑r∈D,if r∣d₁∧r∣d₂ then (Nat.totient r:ℝ)*(lam d₁/(d₁:ℝ))*(lam d₂/(d₂:ℝ)) else 0:=by
    intro d₁ hd₁ d₂ hd₂
    simp only[D,Finset.mem_filter,Finset.mem_Icc]at hd₁ hd₂
    have hg_pos:0< Nat.gcd d₁ d₂:=Nat.gcd_pos_of_pos_left d₂ hd₁.1.1
    have hlcm_eq:((Nat.gcd d₁ d₂:ℕ):ℝ)*(Nat.lcm d₁ d₂:ℝ)=(d₁:ℝ)*(d₂:ℝ):=by
     exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hsum_phi:(Nat.gcd d₁ d₂:ℝ)=∑r∈(Nat.gcd d₁ d₂).divisors,(Nat.totient r:ℝ):=by
     exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
    have hsub:(Nat.gcd d₁ d₂).divisors=D.filter (fun r=> r∣d₁∧r∣d₂):=by
     ext r
     simp only[Nat.mem_divisors,D,Finset.mem_filter,Finset.mem_Icc]
     constructor
     ·rintro⟨hrg,-⟩
      have hr1:r∣d₁:=hrg.trans (Nat.gcd_dvd_left d₁ d₂)
      have hr2:r∣d₂:=hrg.trans (Nat.gcd_dvd_right d₁ d₂)
      exact⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 hd₁.1.1,(Nat.le_of_dvd hd₁.1.1 hr1).trans hd₁.1.2⟩,
       hd₁.2.squarefree_of_dvd hr1⟩,hr1,hr2⟩
     ·rintro⟨-,hr1,hr2⟩
      exact⟨Nat.dvd_gcd hr1 hr2,hg_pos.ne'⟩
    rw[← Finset.sum_filter,← hsub,← Finset.sum_mul,← Finset.sum_mul,← hsum_phi]
    have hd1_ne:(d₁:ℝ)≠0:=by exact_mod_cast (by omega:d₁≠0)
    have hd2_ne:(d₂:ℝ)≠0:=by exact_mod_cast (by omega:d₂≠0)
    have hlcm_ne:(Nat.lcm d₁ d₂:ℝ)≠0:=by
     have:0< Nat.lcm d₁ d₂:=Nat.lcm_pos hd₁.1.1 hd₂.1.1
     positivity
    field_simp[hd1_ne,hd2_ne,hlcm_ne]
    calc lam d₁*lam d₂*(d₁:ℝ)*(d₂:ℝ)
        =lam d₁*lam d₂*((d₁:ℝ)*(d₂:ℝ)):=by ring
      _=lam d₁*lam d₂*(((Nat.gcd d₁ d₂:ℕ):ℝ)*(Nat.lcm d₁ d₂:ℝ)):=by rw[← hlcm_eq]
      _=lam d₁*lam d₂*(Nat.lcm d₁ d₂:ℝ)*((Nat.gcd d₁ d₂:ℕ):ℝ):=by ring
   calc∑d₁∈D,∑d₂∈D,lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ)
       =∑d₁∈D,∑d₂∈D,∑r∈D,
           if r∣d₁∧r∣d₂ then (Nat.totient r:ℝ)*(lam d₁/(d₁:ℝ))*(lam d₂/(d₂:ℝ)) else 0:=by
         refine Finset.sum_congr rfl fun d₁ hd₁=> Finset.sum_congr rfl fun d₂ hd₂=> hterm d₁ hd₁ d₂ hd₂
     _=∑d₁∈D,∑r∈D,∑d₂∈D,
           if r∣d₁∧r∣d₂ then (Nat.totient r:ℝ)*(lam d₁/(d₁:ℝ))*(lam d₂/(d₂:ℝ)) else 0:=
         Finset.sum_congr rfl fun d₁ _=> Finset.sum_comm
     _=∑r∈D,∑d₁∈D,∑d₂∈D,
           if r∣d₁∧r∣d₂ then (Nat.totient r:ℝ)*(lam d₁/(d₁:ℝ))*(lam d₂/(d₂:ℝ)) else 0:=
         Finset.sum_comm
     _=∑r∈D,(Nat.totient r:ℝ)*(∑d∈D.filter (fun d=> r∣d),lam d/(d:ℝ)) ^2:=by
         refine Finset.sum_congr rfl fun r _=> ?_
         conv_rhs=> rw[sq,Finset.sum_mul_sum,Finset.mul_sum,Finset.sum_filter]
         refine Finset.sum_congr rfl fun d₁ _=> ?_
         split_ifs with h1
         · conv_rhs=> rw[Finset.mul_sum,Finset.sum_filter]
           refine Finset.sum_congr rfl fun d₂ _=> ?_
           by_cases h2:r∣d₂<;> simp[h1,h2];ring
         · simp[h1]
  rw[hrew]
  calc∑r∈D,(Nat.totient r:ℝ)*(∑d∈D.filter (fun d=> r∣d),lam d/(d:ℝ)) ^2
      =∑r∈D,(Nat.totient r:ℝ)*(((μ r:ℤ):ℝ)/(G*(Nat.totient r:ℝ))) ^2:=
        Finset.sum_congr rfl fun r hr=> by rw[hy_eval r hr]
    _=(1/G ^2)*∑r∈D,(1:ℝ)/(Nat.totient r:ℝ):=by
        rw[Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr=> ?_
        simp only[D,Finset.mem_filter,Finset.mem_Icc]at hr
        have hmu_sq:((μ r:ℤ):ℝ) ^2=1:=by
          rw[ArithmeticFunction.moebius_apply_of_squarefree hr.2]
          push_cast;simp[← pow_mul,mul_comm 2]
        have hphi_ne:(Nat.totient r:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.2 hr.1.1).ne'
        rw[div_pow,hmu_sq]
        field_simp[hG_pos.ne',hphi_ne]
    _=(1/G ^2)*G:=rfl
    _=1/G:=by field_simp[hG_pos.ne']
 set P_all:=(Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))
 set P_sm:=P_all.filter (fun p=> p≤ z)
 set P_lg:=P_all.filter (fun p=> z< p)
 have hcard_split:(P_all.card:ℝ)=(P_sm.card:ℝ)+(P_lg.card:ℝ):=by
  have:P_all.card=P_sm.card+P_lg.card:=by
   rw[← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2=> by omega)]
   congr 1;ext p;simp only[P_sm,P_lg,Finset.mem_union,Finset.mem_filter]
   constructor
   ·intro hp;by_cases hpz:p≤ z
    ·exact Or.inl ⟨hp,hpz⟩
    ·exact Or.inr ⟨hp,by omega⟩
   ·rintro (⟨hp,_⟩ | ⟨hp,_⟩)<;> exact hp
  exact_mod_cast this
 have hsm_le:(P_sm.card:ℝ)≤ (z:ℝ):=by
  have hsub:P_sm⊆Finset.Icc 1 z:=fun p hp=> by
   simp only[P_sm,P_all,Finset.mem_filter,Finset.mem_Icc]at hp ⊢
   exact⟨hp.1.1.1,hp.2⟩
  have:=Finset.card_le_card hsub
  simpa using (Nat.cast_le.2 this:(P_sm.card:ℝ)≤ ((Finset.Icc 1 z).card:ℝ))
 have hlg_le:(P_lg.card:ℝ)≤
   ∑n∈Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=> d∣n),lam d) ^2:=by
  have hsub:P_lg⊆Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊:=by
   intro p hp
   simp only[P_lg,P_all,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]at hp ⊢
   exact⟨Nat.floor_lt (by linarith) |>.2 hp.1.2.2,hp.1.1.2⟩
  calc(P_lg.card:ℝ)=∑_p∈P_lg,(1:ℝ):=by simp
    _=∑p∈P_lg,(∑d∈D.filter (fun d=> d∣p),lam d) ^2:=by
        refine Finset.sum_congr rfl fun p hp=> ?_
        simp only[P_lg,P_all,Finset.mem_filter]at hp
        have hfilt1:D.filter (fun d=> d∣p)={1}:=by
          ext d
          simp only[D,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
          constructor
          · rintro⟨⟨⟨_,hdz⟩,_⟩,hdp⟩
            rcases (Nat.dvd_prime hp.1.2.1).1 hdp with rfl|rfl
            · rfl
            · omega
          · rintro rfl;exact⟨⟨⟨le_rfl,by omega⟩,squarefree_one⟩,one_dvd p⟩
        rw[hfilt1,Finset.sum_singleton,hlam1,one_pow]
    _≤∑n∈Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=> d∣n),lam d) ^2:=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> sq_nonneg _)
 have hexpand:∑n∈Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=> d∣n),lam d) ^2=
   ∑d₁∈D,∑d₂∈D,lam d₁*lam d₂*
    (((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> Nat.lcm d₁ d₂∣n)).card:ℝ):=by
  have h1:∑n∈Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=> d∣n),lam d) ^2=
    ∑n∈Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊,∑d₁∈D,∑d₂∈D,
     if Nat.lcm d₁ d₂∣n then lam d₁*lam d₂ else 0:=by
   refine Finset.sum_congr rfl fun n _=> ?_
   rw[sq,Finset.sum_mul_sum,Finset.sum_filter]
   refine Finset.sum_congr rfl fun d₁ _=> ?_
   split_ifs with h1
   ·rw[Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₂ _=> ?_
    by_cases h2:d₂∣n<;> simp[h1,h2,Nat.lcm_dvd_iff]
   ·symm;refine Finset.sum_eq_zero fun d₂ _=> ?_
    rw[if_neg (fun h3=> h1 ((Nat.dvd_lcm_left d₁ d₂).trans h3))]
  rw[h1,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _=> ?_
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _=> ?_
  rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul];ring
 have hmain_err:∑d₁∈D,∑d₂∈D,lam d₁*lam d₂*
    (((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> Nat.lcm d₁ d₂∣n)).card:ℝ)≤
   h*(1/G)+2*(z:ℝ) ^2:=by
  rw[← hQ_eq,Finset.mul_sum]
  have hdiff:∑d₁∈D,∑d₂∈D,lam d₁*lam d₂*
     (((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> Nat.lcm d₁ d₂∣n)).card:ℝ) -
    ∑d₁∈D,h*∑d₂∈D,lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ)≤
    2*(z:ℝ) ^2:=by
   rw[← Finset.sum_sub_distrib]
   calc∑d₁∈D,(∑d₂∈D,lam d₁*lam d₂*
             (((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> Nat.lcm d₁ d₂∣n)).card:ℝ) -
           h*∑d₂∈D,lam d₁*lam d₂/(Nat.lcm d₁ d₂:ℝ))
       =∑d₁∈D,∑d₂∈D,lam d₁*lam d₂*
           ((((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=> Nat.lcm d₁ d₂∣n)).card:ℝ) -
             h/(Nat.lcm d₁ d₂:ℝ)):=by
         refine Finset.sum_congr rfl fun d₁ _=> ?_
         rw[Finset.mul_sum,← Finset.sum_sub_distrib]
         refine Finset.sum_congr rfl fun d₂ _=> by ring
     _≤∑d₁∈D,∑d₂∈D,(2:ℝ):=by
         refine Finset.sum_le_sum fun d₁ hd₁=> Finset.sum_le_sum fun d₂ hd₂=> ?_
         have hlcm1:1≤ Nat.lcm d₁ d₂:=
           Nat.lcm_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
             (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
         have hc:=count_multiples_Ioc_le u h (by linarith) hh_pos.le (Nat.lcm d₁ d₂) hlcm1
         calc lam d₁*lam d₂*((((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ) -h/(Nat.lcm d₁ d₂:ℝ))
             ≤ |lam d₁*lam d₂*((((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ) -h/(Nat.lcm d₁ d₂:ℝ))|:=
               le_abs_self _
           _=|lam d₁| *|lam d₂| *|(((Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ) -h/(Nat.lcm d₁ d₂:ℝ)|:=by
               rw[abs_mul,abs_mul]
           _≤ 1*1*2:=by gcongr;exact hlam_abs d₁ hd₁;exact hlam_abs d₂ hd₂
           _=2:=by norm_num
     _=2*(D.card:ℝ) ^2:=by simp[sq];ring
     _≤ 2*(z:ℝ) ^2:=by
         have hD_le:(D.card:ℝ)≤ (z:ℝ):=by
           have:=Finset.card_le_card (Finset.filter_subset Squarefree (Finset.Icc 1 z))
           simpa using (Nat.cast_le.2 this:(D.card:ℝ)≤ ((Finset.Icc 1 z).card:ℝ))
         gcongr
  linarith
 have hG_inv:h*(1/G)≤ 4*h/Real.log h:=by
  rw[mul_one_div,div_le_div_iff₀ hG_pos hlogh_pos]
  nlinarith
 have hz_sq_le:(z:ℝ) ^2≤ h/Real.log h:=by
  have h1:(z:ℝ) ^2≤ (h ^(1/4:ℝ)) ^2:=sq_le_sq' (by linarith) hz_le
  have h2:(h ^(1/4:ℝ)) ^2=h ^(1/2:ℝ):=by
   rw[sq,← Real.rpow_add hh_pos];norm_num
  have hlog_le_sq:Real.log h≤ h ^(1/2:ℝ):=by
   have ha:Real.log (h ^(1/4:ℝ))≤ h ^(1/4:ℝ):=by
    linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hh_pos (1/4:ℝ))]
   rw[Real.log_rpow hh_pos]at ha
   have hb:h ^(1/4:ℝ)*h ^(1/4:ℝ)=h ^(1/2:ℝ):=by
    rw[← Real.rpow_add hh_pos];norm_num
   nlinarith[Real.rpow_pos_of_pos hh_pos (1/4:ℝ)]
  have h3:h ^(1/2:ℝ)≤ h/Real.log h:=by
   rw[le_div_iff₀ hlogh_pos]
   have hb:h ^(1/2:ℝ)*h ^(1/2:ℝ)=h:=by
    rw[← Real.rpow_add hh_pos];norm_num
   calc h ^(1/2:ℝ)*Real.log h≤ h ^(1/2:ℝ)*h ^(1/2:ℝ):=
         mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
     _=h:=hb
  linarith
 have hz_le_sq:(z:ℝ)≤ (z:ℝ) ^2:=by
  have:(1:ℝ)≤ (z:ℝ):=by exact_mod_cast (by omega:1≤ z)
  nlinarith
 have h4div:4*h/Real.log h=4*(h/Real.log h):=by ring
 have h16div:16*h/Real.log h=16*(h/Real.log h):=by ring
 have hdiv_nn:0≤ h/Real.log h:=by positivity
 linarith[hcard_split,hsm_le,hlg_le,hexpand,hmain_err,hG_inv,hz_sq_le,hz_le_sq,h4div,h16div,hdiv_nn]
end SelbergBT
theorem sub_H1:
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1:=by
 refine⟨16,by norm_num,fun u h hu hh=> ?_⟩
 by_cases h256:h≤ 256
 ·have hlogh_pos:0< Real.log h:=Real.log_pos (by linarith)
  have hlogh_le:Real.log h≤ 8:=by
   have h1:Real.log h≤ Real.log 256:=Real.log_le_log (by linarith) h256
   have h2:(256:ℝ)=2 ^8:=by norm_num
   rw[h2,Real.log_pow]at h1
   push_cast at h1
   linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  have hsub:(Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))⊆
    Finset.Ioc ⌊u⌋₊ ⌊u+h⌋₊:=by
   intro p hp
   simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]at hp ⊢
   exact⟨(Nat.floor_lt (by linarith)).2 hp.2.2,hp.1.2⟩
  have hcard:(((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤ h+1:=by
   have h1:((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card≤
     ⌊u+h⌋₊ -⌊u⌋₊:=by
    simpa using Finset.card_le_card hsub
   have h2:(((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
     (⌊u+h⌋₊:ℝ) -(⌊u⌋₊:ℝ):=by
    rw[← Nat.cast_sub (Nat.floor_mono (by linarith))];exact_mod_cast h1
   linarith[Nat.floor_le (by linarith:0≤ u+h),Nat.lt_floor_add_one u]
  rw[le_div_iff₀ hlogh_pos]
  nlinarith
 ·push_neg at h256
  exact SelbergBT.selberg_sieve_bound u h hu h256
end
section
open Finset Real MeasureTheory Set Complex
open scoped Classical FourierTransform ArithmeticFunction.vonMangoldt
namespace IntegralHalasz
private noncomputable def f0:ℝ → ℂ:=fun x=> ((Real.exp (-|x|):ℝ):ℂ)
private lemma f0_cont:Continuous f0:=by unfold f0;fun_prop
private lemma f0_Ioi(x:ℝ) (hx:0< x):f0 x=Complex.exp ((-1:ℂ)*x):=by
 simp[f0,abs_of_pos hx,Complex.ofReal_exp]
private lemma f0_Iic(x:ℝ) (hx:x≤ 0):f0 x=Complex.exp ((1:ℂ)*x):=by
 simp[f0,abs_of_nonpos hx,Complex.ofReal_exp]
private lemma f0_integrable:Integrable f0:=by
 have h1:IntegrableOn f0 (Ioi 0):=by
  have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0
  exact this.congr_fun (fun x hx=> (f0_Ioi x hx).symm) measurableSet_Ioi
 have h2:IntegrableOn f0 (Iic 0):=by
  have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0
  exact this.congr_fun (fun x hx=> (f0_Iic x hx).symm) measurableSet_Iic
 have:=h2.union h1
 rwa[Iic_union_Ioi,integrableOn_univ]at this
private lemma one_add_ne(c:ℝ):(1:ℂ)+c*I≠0:=by
 intro h;have:=congrArg Complex.re h;simp at this
private lemma one_sub_ne(c:ℝ):(1:ℂ) -c*I≠0:=by
 intro h;have:=congrArg Complex.re h;simp at this
private lemma f0_fourier(ξ:ℝ):𝓕 f0 ξ=((2/(1+(2*Real.pi*ξ) ^2):ℝ):ℂ):=by
 rw[Real.fourier_real_eq_integral_exp_smul]
 set g:ℝ → ℂ:=fun v=> Complex.exp (↑(-2*Real.pi*v*ξ)*Complex.I)• f0 v with hg
 have hg_int:Integrable g:=by
  refine f0_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun v=> ?_)
  ·exact(Continuous.smul (by fun_prop:Continuous fun v:ℝ=> Complex.exp (↑(-2*Real.pi*v*ξ)*Complex.I)) f0_cont).aestronglyMeasurable
  ·simp only[hg,smul_eq_mul,norm_mul]
   rw[Complex.norm_exp_ofReal_mul_I,one_mul]
 rw[← integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hg_int,compl_Ioi]
 set c:ℝ:=2*Real.pi*ξ with hc
 have e1:∫ v in Ioi (0:ℝ),g v=∫ v in Ioi (0:ℝ),Complex.exp ((-1 -c*I)*v):=by
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv=> ?_
  simp only[hg,smul_eq_mul,f0_Ioi v hv,← Complex.exp_add]
  congr 1;rw[hc];push_cast;ring
 have e2:∫ v in Iic (0:ℝ),g v=∫ v in Iic (0:ℝ),Complex.exp ((1 -c*I)*v):=by
  refine setIntegral_congr_fun measurableSet_Iic fun v hv=> ?_
  simp only[hg,smul_eq_mul,f0_Iic v hv,← Complex.exp_add]
  congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0]
 have h1:=one_add_ne c
 have h2:=one_sub_ne c
 have h3:(-1:ℂ) -c*I≠0:=by
  intro h;apply h1;linear_combination-h
 have hden:((1+c ^2:ℝ):ℂ)≠0:=by exact_mod_cast (by positivity:(1+c ^2:ℝ)≠0)
 have hden':(1:ℂ)+(c:ℂ) ^2≠0:=by exact_mod_cast hden
 have hcc:((2/(1+c ^2):ℝ):ℂ)=2/(1+(c:ℂ) ^2):=by push_cast;ring
 rw[hcc]
 simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero]
 field_simp
 linear_combination (-2*(c:ℂ) ^2)*Complex.I_sq
private lemma f0_fourier_integrable:Integrable (𝓕 f0):=by
 have h:Integrable fun ξ:ℝ=> ((2*(1+(2*Real.pi*ξ) ^2)⁻¹:ℝ):ℂ):=by
  have:=(integrable_inv_one_add_sq.comp_mul_left' (by positivity:(2*Real.pi)≠0))
  exact(this.const_mul 2).ofReal
 refine h.congr (Filter.Eventually.of_forall fun ξ=> ?_)
 dsimp only;rw[f0_fourier];push_cast;ring
private lemma cauchy_integral(x:ℝ):
  ∫ t:ℝ,Complex.exp (↑(t*x)*I)*((1+t ^2:ℝ):ℂ)⁻¹=Real.pi*Real.exp (-|x|):=by
 have hinv:=congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
 rw[Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]at hinv
 simp only[f0_fourier,smul_eq_mul]at hinv
 set G:ℝ → ℂ:=fun t=> Complex.exp (↑(t*x)*I)*((1+t ^2:ℝ):ℂ)⁻¹ with hG
 have hsub:(fun v:ℝ=> Complex.exp (↑(-2*Real.pi*v*-x)*I)*
   ((2/(1+(2*Real.pi*v) ^2):ℝ):ℂ))=fun v=> 2*G (2*Real.pi*v):=by
  funext v;simp only[hG]
  have h1:(↑(-2*Real.pi*v*-x):ℂ)*I=↑(2*Real.pi*v*x)*I:=by push_cast;ring
  rw[h1];push_cast;ring
 rw[hsub,integral_const_mul,Measure.integral_comp_mul_left G (2*Real.pi)]at hinv
 have hpi:0< Real.pi:=Real.pi_pos
 rw[abs_of_pos (inv_pos.2 (by positivity:(0:ℝ)< 2*Real.pi))]at hinv
 have hf0:f0 x=((Real.exp (-|x|):ℝ):ℂ):=rfl
 rw[hf0,Complex.real_smul]at hinv
 have:(2:ℂ)*(((2*Real.pi)⁻¹:ℝ):ℂ)=((Real.pi:ℝ):ℂ)⁻¹:=by
  push_cast;field_simp
 calc ∫ t,G t=(Real.pi:ℂ)*(2*((((2*Real.pi)⁻¹:ℝ):ℂ)*∫ t,G t)):=by
       rw[← mul_assoc,← mul_assoc,mul_assoc (Real.pi:ℂ),this,
         mul_inv_cancel₀ (by exact_mod_cast hpi.ne'),one_mul]
   _=_:=by rw[hinv]
private lemma cauchy_integral_scaled(T x:ℝ) (hT:0< T):
  ∫ t:ℝ,Complex.exp (↑(t*x)*I)*((1+(t/T) ^2:ℝ):ℂ)⁻¹=
   (T:ℂ)*Real.pi*Real.exp (-(T*|x|)):=by
 have hsub:=Measure.integral_comp_mul_left
  (fun u:ℝ=> Complex.exp (↑(u*(T*x))*I)*((1+u ^2:ℝ):ℂ)⁻¹) T⁻¹
 have hsimp:(fun t:ℝ=> Complex.exp (↑(T⁻¹*t*(T*x))*I)*
   ((1+(T⁻¹*t) ^2:ℝ):ℂ)⁻¹)=
   fun t:ℝ=> Complex.exp (↑(t*x)*I)*((1+(t/T) ^2:ℝ):ℂ)⁻¹:=by
  funext t
  have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[hsimp]at hsub
 rw[hsub,inv_inv,abs_of_pos hT,cauchy_integral (T*x),abs_mul,abs_of_pos hT,
  Complex.real_smul]
 push_cast;ring
private lemma integral_exp_neg_abs_kernel(R:ℝ) (hR:0< R):
  ∫ t:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=1:=by
 have h0:∫ t:ℝ,Real.exp (-|t|)=2:=by
  have h:=f0_fourier 0
  rw[Real.fourier_real_eq_integral_exp_smul]at h
  simp only[mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,f0,
   zero_pow (by norm_num:2≠0),add_zero,div_one]at h
  have h1:((∫ t:ℝ,Real.exp (-|t|):ℝ):ℂ)=2:=
   (integral_ofReal (f:=fun t:ℝ=> Real.exp (-|t|))).symm.trans h
  exact_mod_cast h1
 have hsub:=Measure.integral_comp_mul_left (fun u:ℝ=> Real.exp (-|u|)) (2*Real.pi*R)
 have hsimp:(fun t:ℝ=> Real.exp (-|(2*Real.pi*R)*t|))=
   fun t:ℝ=> Real.exp (-(2*Real.pi*R*|t|)):=by
  funext t;rw[abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R)]
 rw[hsimp,h0,smul_eq_mul,abs_of_pos (inv_pos.2 (by positivity:(0:ℝ)< 2*Real.pi*R))]at hsub
 rw[integral_const_mul,hsub]
 field_simp[hR.ne',Real.pi_pos.ne']
private lemma continuous_fourier_of_integrable(φ:ℝ → ℂ) (hφ:Integrable φ):Continuous (𝓕 φ):=by
 have heq:𝓕 φ=fun w:ℝ=> ∫ v:ℝ,Complex.exp (↑(-2*Real.pi*v*w)*I)• φ v:=
  funext fun w=> Real.fourier_real_eq_integral_exp_smul φ w
 rw[heq]
 refine MeasureTheory.continuous_of_dominated (bound:=fun v=> ‖φ v‖) ?_ ?_ hφ.norm ?_
 ·intro w
  exact((by fun_prop:Continuous fun v:ℝ=> Complex.exp (↑(-2*Real.pi*v*w)*I)).aestronglyMeasurable).smul hφ.aestronglyMeasurable
 ·intro w
  exact Filter.Eventually.of_forall fun v=> by
   rw[smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
 ·exact Filter.Eventually.of_forall fun v=> by fun_prop
private lemma continuous_inv_one_add_div_sq(R:ℝ):Continuous (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=
 Continuous.inv₀ (by fun_prop) (fun w=> by positivity)
private lemma plancherel_upper(φ:ℝ → ℂ) (hφ1:Integrable φ)
  (hφ2:Integrable (fun u:ℝ=> ‖φ u‖ ^2)):
  Integrable (fun w:ℝ=> ‖𝓕 φ w‖ ^2)∧∫ w:ℝ,‖𝓕 φ w‖ ^2≤ ∫ u:ℝ,‖φ u‖ ^2:=by
 have hF_cont:Continuous (𝓕 φ):=continuous_fourier_of_integrable φ hφ1
 have hφ1_conj:Integrable (fun v:ℝ=> starRingEnd ℂ (φ v)):=
  hφ1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hφ1.aestronglyMeasurable)
   (Filter.Eventually.of_forall fun u=> by simp)
 have hR_bound:∀R:ℝ,0< R →
   ∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2≤ ∫ u:ℝ,‖φ u‖ ^2:=by
  intro R hR
  have hK_int:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
   have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hR.ne')
   exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
  have hKexp_int:Integrable (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))):=by
   have h:=f0_integrable.norm.comp_mul_left' (by positivity:(2*Real.pi*R)≠0)
   refine(h.const_mul (R*Real.pi)).congr (Filter.Eventually.of_forall fun t=> ?_)
   simp only[f0,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,abs_mul,
    abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R)]
  have hC_int:Integrable (fun p:ℝ×(ℝ×ℝ)=>
    (((1+(p.1/R) ^2)⁻¹:ℝ):ℂ)*
     (Complex.exp (↑(2*Real.pi*p.1*(p.2.2 -p.2.1))*I)*(φ p.2.1*starRingEnd ℂ (φ p.2.2)))):=by
   have hprod1:Integrable (fun p:ℝ×ℝ=> φ p.1*starRingEnd ℂ (φ p.2)):=
    hφ1.mul_prod hφ1_conj
   have hprod2:Integrable (fun p:ℝ×(ℝ×ℝ)=>
     (((1+(p.1/R) ^2)⁻¹:ℝ):ℂ)*(φ p.2.1*starRingEnd ℂ (φ p.2.2))):=
    hK_int.ofReal.mul_prod hprod1
   refine hprod2.norm.mono' ?_ (Filter.Eventually.of_forall fun p=> ?_)
   ·exact(hK_int.ofReal.aestronglyMeasurable.comp_fst.mul
     ((by fun_prop:Continuous fun p:ℝ×(ℝ×ℝ)=>
      Complex.exp (↑(2*Real.pi*p.1*(p.2.2 -p.2.1))*I)).aestronglyMeasurable.mul
      hprod1.aestronglyMeasurable.comp_snd))
   ·rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← norm_mul]
  have hlhs_eq:((∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ)=
    ∫ w:ℝ,∫ uv:ℝ×ℝ,(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*
     (Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I)*(φ uv.1*starRingEnd ℂ (φ uv.2))):=by
   have hof:((∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ)=
     ∫ w:ℝ,(((1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ):=
    (integral_ofReal (f:=fun w:ℝ=> (1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2)).symm
   rw[hof]
   refine integral_congr_ae (Filter.Eventually.of_forall fun w=> ?_)
   dsimp only
   have hsq:((‖𝓕 φ w‖ ^2:ℝ):ℂ)=𝓕 φ w*starRingEnd ℂ (𝓕 φ w):=by
    rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
   rw[Complex.ofReal_mul,hsq,integral_const_mul]
   congr 1
   rw[Real.fourier_real_eq_integral_exp_smul]
   have hconj:starRingEnd ℂ (∫ v:ℝ,Complex.exp (↑(-2*Real.pi*v*w)*I)• φ v)=
     ∫ v:ℝ,Complex.exp (↑(2*Real.pi*v*w)*I)*starRingEnd ℂ (φ v):=by
    rw[← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v=> ?_)
    dsimp only
    rw[smul_eq_mul,map_mul,← Complex.exp_conj]
    congr 2;rw[map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
   rw[hconj,← integral_prod_mul,← Measure.volume_eq_prod]
   refine integral_congr_ae (Filter.Eventually.of_forall fun uv=> ?_)
   dsimp only
   rw[smul_eq_mul]
   have hexp:Complex.exp (↑(-2*Real.pi*uv.1*w)*I)*Complex.exp (↑(2*Real.pi*uv.2*w)*I)=
     Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I):=by
    rw[← Complex.exp_add];congr 1;push_cast;ring
   calc Complex.exp (↑(-2*Real.pi*uv.1*w)*I)*φ uv.1*
           (Complex.exp (↑(2*Real.pi*uv.2*w)*I)*starRingEnd ℂ (φ uv.2))
       =(Complex.exp (↑(-2*Real.pi*uv.1*w)*I)*Complex.exp (↑(2*Real.pi*uv.2*w)*I))*
           (φ uv.1*starRingEnd ℂ (φ uv.2)):=by ring
     _=Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I)*(φ uv.1*starRingEnd ℂ (φ uv.2)):=by rw[hexp]
  rw[integral_integral_swap hC_int]at hlhs_eq
  have hrhs_eval:∫ uv:ℝ×ℝ,∫ w:ℝ,(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*
     (Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I)*(φ uv.1*starRingEnd ℂ (φ uv.2)))=
    ∫ uv:ℝ×ℝ,((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)*
     (φ uv.1*starRingEnd ℂ (φ uv.2)):=by
   refine integral_congr_ae (Filter.Eventually.of_forall fun uv=> ?_)
   dsimp only
   have hpull:(fun w:ℝ=> (((1+(w/R) ^2)⁻¹:ℝ):ℂ)*
     (Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I)*(φ uv.1*starRingEnd ℂ (φ uv.2))))=
     fun w=> (Complex.exp (↑(w*(2*Real.pi*(uv.2 -uv.1)))*I)*((1+(w/R) ^2:ℝ):ℂ)⁻¹)*
      (φ uv.1*starRingEnd ℂ (φ uv.2)):=by
    funext w
    have heq:(↑(2*Real.pi*w*(uv.2 -uv.1)):ℂ)*I=↑(w*(2*Real.pi*(uv.2 -uv.1)))*I:=by
     push_cast;ring
    rw[heq,Complex.ofReal_inv];ring
   rw[hpull,integral_mul_const,cauchy_integral_scaled R (2*Real.pi*(uv.2 -uv.1)) hR]
   rw[abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi)]
   have hexp_eq:-(R*(2*Real.pi*|uv.2 -uv.1|))=-(2*Real.pi*R*|uv.2 -uv.1|):=by ring
   rw[hexp_eq,Complex.ofReal_mul,Complex.ofReal_mul]
  rw[hrhs_eval]at hlhs_eq
  have hK_shift:∀u:ℝ,∫ v:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|))=1:=fun u=> by
   rw[integral_sub_right_eq_self (fun t=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) u]
   exact integral_exp_neg_abs_kernel R hR
  have hpart1_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2)):=by
   rw[Measure.volume_eq_prod,integrable_prod_iff]
   ·refine⟨Filter.Eventually.of_forall fun u=> ?_,?_⟩
    ·dsimp only
     exact(hKexp_int.comp_sub_right u).mul_const _
    ·dsimp only
     have heq:(fun u:ℝ=> ∫ v:ℝ,‖(R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2)‖)=
       fun u=> ‖φ u‖ ^2/2:=by
      funext u
      have hnn:∀v,‖(R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2)‖=
        (R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2):=fun v=>
       Real.norm_of_nonneg (by positivity)
      simp_rw[hnn,integral_mul_const,hK_shift u,one_mul]
     rw[heq];exact hφ2.div_const 2
   ·exact((by fun_prop:Continuous fun uv:ℝ×ℝ=>
     R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|))).aestronglyMeasurable.mul
     (hφ2.div_const 2).aestronglyMeasurable.comp_fst)
  have hpart2_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.2‖ ^2/2)):=by
   have h:=(Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.2 hpart1_int
   refine h.congr (Filter.Eventually.of_forall fun uv=> ?_)
   dsimp only[Function.comp_apply,Prod.swap]
   rw[abs_sub_comm]
  have hdom_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*((‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2)):=by
   refine(hpart1_int.add hpart2_int).congr (Filter.Eventually.of_forall fun uv=> by dsimp only[Pi.add_apply];ring)
  have hprod_int:Integrable (fun uv:ℝ×ℝ=>
    ‖((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)*
     (φ uv.1*starRingEnd ℂ (φ uv.2))‖):=by
   refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun uv=> ?_)
   ·exact(((by fun_prop:Continuous fun uv:ℝ×ℝ=>
     ((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)).aestronglyMeasurable.mul
     (hφ1.mul_prod hφ1_conj).aestronglyMeasurable).norm)
   ·rw[Real.norm_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_conj]
    have hamgm:‖φ uv.1‖*‖φ uv.2‖≤ (‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2:=by
     nlinarith[sq_nonneg (‖φ uv.1‖ -‖φ uv.2‖)]
    exact mul_le_mul_of_nonneg_left hamgm (by positivity)
  have hpart1_val:∫ uv:ℝ×ℝ,(R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2)=
    (∫ u:ℝ,‖φ u‖ ^2)/2:=by
   rw[Measure.volume_eq_prod,integral_prod _ (Measure.volume_eq_prod ℝ ℝ▸hpart1_int)]
   simp_rw[integral_mul_const,hK_shift,one_mul,integral_div]
  have hpart2_val:∫ uv:ℝ×ℝ,(R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.2‖ ^2/2)=
    (∫ u:ℝ,‖φ u‖ ^2)/2:=by
   rw[Measure.volume_eq_prod,integral_prod_symm _ (Measure.volume_eq_prod ℝ ℝ▸hpart2_int)]
   have hK_shift2:∀v:ℝ,∫ u:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|))=1:=fun v=> by
    simp_rw[abs_sub_comm v];exact hK_shift v
   simp_rw[integral_mul_const,hK_shift2,one_mul,integral_div]
  have hnn:0≤ ∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:=
   integral_nonneg fun w=> by positivity
  calc ∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2
      =‖((∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ)‖:=by
        rw[Complex.norm_real,Real.norm_of_nonneg hnn]
    _=‖∫ uv:ℝ×ℝ,((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)*
          (φ uv.1*starRingEnd ℂ (φ uv.2))‖:=by rw[hlhs_eq]
    _≤ ∫ uv:ℝ×ℝ,‖((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)*
          (φ uv.1*starRingEnd ℂ (φ uv.2))‖:=norm_integral_le_integral_norm _
    _≤ ∫ uv:ℝ×ℝ,(R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*
          ((‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2):=by
        refine integral_mono hprod_int hdom_int fun uv=> ?_
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_conj]
        have hamgm:‖φ uv.1‖*‖φ uv.2‖≤ (‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2:=by
          nlinarith[sq_nonneg (‖φ uv.1‖ -‖φ uv.2‖)]
        exact mul_le_mul_of_nonneg_left hamgm (by positivity)
    _=∫ uv:ℝ×ℝ,((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2)+
          (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.2‖ ^2/2)):=by
        refine integral_congr_ae (Filter.Eventually.of_forall fun uv=> by ring)
    _=(∫ u:ℝ,‖φ u‖ ^2)/2+(∫ u:ℝ,‖φ u‖ ^2)/2:=by
        rw[integral_add hpart1_int hpart2_int,hpart1_val,hpart2_val]
    _=∫ u:ℝ,‖φ u‖ ^2:=by ring
 have hF_lint:∫⁻ w:ℝ,ENNReal.ofReal (‖𝓕 φ w‖ ^2)≤ ENNReal.ofReal (∫ u:ℝ,‖φ u‖ ^2):=by
  let g:ℕ → ℝ → ENNReal:=fun n w=> ENNReal.ofReal ((1+(w/((n:ℝ)+1)) ^2)⁻¹*‖𝓕 φ w‖ ^2)
  have hmeas:∀n:ℕ,Measurable (g n):=fun n=>
   ENNReal.measurable_ofReal.comp ((continuous_inv_one_add_div_sq ((n:ℝ)+1)).measurable.mul
    (hF_cont.norm.pow 2).measurable)
  have hlim:∀w:ℝ,Filter.Tendsto (fun n:ℕ=> g n w) Filter.atTop (nhds (ENNReal.ofReal (‖𝓕 φ w‖ ^2))):=by
   intro w
   refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
   have h1:Filter.Tendsto (fun n:ℕ=> w/((n:ℝ)+1)) Filter.atTop (nhds 0):=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
   have h2:Filter.Tendsto (fun n:ℕ=> (1+(w/((n:ℝ)+1)) ^2)⁻¹*‖𝓕 φ w‖ ^2) Filter.atTop
     (nhds ((1+(0:ℝ) ^2)⁻¹*‖𝓕 φ w‖ ^2)):=
    (((tendsto_const_nhds.add (h1.pow 2)).inv₀ (by norm_num)).mul_const _)
   simpa using h2
  have hfatou:∫⁻ w:ℝ,ENNReal.ofReal (‖𝓕 φ w‖ ^2)≤ Filter.liminf (fun n:ℕ=> ∫⁻ w:ℝ,g n w) Filter.atTop:=by
   have heq:(fun w=> ENNReal.ofReal (‖𝓕 φ w‖ ^2))=fun w=> Filter.liminf (fun n=> g n w) Filter.atTop:=by
    funext w;exact(hlim w).liminf_eq.symm
   rw[heq]
   exact lintegral_liminf_le hmeas
  refine hfatou.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n=> ?_))
  have hn_pos:(0:ℝ)< (n:ℝ)+1:=by positivity
  have hK_int:Integrable (fun w:ℝ=> (1+(w/((n:ℝ)+1)) ^2)⁻¹*‖𝓕 φ w‖ ^2):=by
   have hK:Integrable (fun w:ℝ=> (1+(w/((n:ℝ)+1)) ^2)⁻¹):=by
    have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hn_pos.ne')
    exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
   have hbd:∀w:ℝ,‖𝓕 φ w‖≤ ∫ u:ℝ,‖φ u‖:=fun w=> by
    rw[Real.fourier_real_eq_integral_exp_smul]
    calc ‖∫ u:ℝ,Complex.exp (↑(-2*Real.pi*u*w)*I)• φ u‖
        ≤ ∫ u:ℝ,‖Complex.exp (↑(-2*Real.pi*u*w)*I)• φ u‖:=norm_integral_le_integral_norm _
      _=∫ u:ℝ,‖φ u‖:=integral_congr_ae (Filter.Eventually.of_forall fun u=> by
          dsimp only;rw[smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])
   refine(hK.mul_const ((∫ u:ℝ,‖φ u‖) ^2)).mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
   ·exact((continuous_inv_one_add_div_sq ((n:ℝ)+1)).mul
     (hF_cont.norm.pow 2)).aestronglyMeasurable
   ·rw[Real.norm_of_nonneg (by positivity)]
    have hint_nn:0≤ ∫ u:ℝ,‖φ u‖:=integral_nonneg fun u=> norm_nonneg (φ u)
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith[norm_nonneg (𝓕 φ w)]) (hbd w)) (by positivity)
  rw[← ofReal_integral_eq_lintegral_ofReal hK_int (Filter.Eventually.of_forall fun w=> by positivity)]
  exact ENNReal.ofReal_le_ofReal (hR_bound ((n:ℝ)+1) hn_pos)
 have hF_int:Integrable (fun w:ℝ=> ‖𝓕 φ w‖ ^2):=by
  refine⟨(hF_cont.norm.pow 2).aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w=> by positivity)]
  exact hF_lint.trans_lt ENNReal.ofReal_lt_top
 refine⟨hF_int,?_⟩
 have h1:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_lint
 rw[← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun w=> by positivity),
   ENNReal.toReal_ofReal (integral_nonneg fun w=> by positivity),
   ENNReal.toReal_ofReal (integral_nonneg fun u=> by positivity)]at h1
 exact h1
private lemma plancherel_lower(φ:ℝ → ℂ) (hφ1:Integrable φ)
  (hφ2:Integrable (fun u:ℝ=> ‖φ u‖ ^2))
  (hφ_bd:∃M:ℝ,∀u:ℝ,‖φ u‖≤ M)
  (hφ_cont:∀ᵐ u:ℝ,ContinuousAt φ u):
  ∫ u:ℝ,‖φ u‖ ^2≤ ∫ w:ℝ,‖𝓕 φ w‖ ^2:=by
 rcases hφ_bd with⟨M,hM⟩
 have hM_nn:0≤ M:=(norm_nonneg (φ 0)).trans (hM 0)
 have hF_int:=(plancherel_upper φ hφ1 hφ2).1
 have hF_cont:Continuous (𝓕 φ):=continuous_fourier_of_integrable φ hφ1
 have hF_bd:∀w:ℝ,‖𝓕 φ w‖≤ ∫ u:ℝ,‖φ u‖:=fun w=> by
  rw[Real.fourier_real_eq_integral_exp_smul]
  calc ‖∫ u:ℝ,Complex.exp (↑(-2*Real.pi*u*w)*I)• φ u‖
      ≤ ∫ u:ℝ,‖Complex.exp (↑(-2*Real.pi*u*w)*I)• φ u‖:=norm_integral_le_integral_norm _
    _=∫ u:ℝ,‖φ u‖:=integral_congr_ae (Filter.Eventually.of_forall fun u=> by
        dsimp only;rw[smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])
 let ψ:ℕ → ℝ → ℂ:=fun n w=> (((1+(w/((n:ℝ)+1)) ^2)⁻¹:ℝ):ℂ)*𝓕 φ w
 let conv:ℕ → ℝ → ℂ:=fun n u=>
  ∫ v:ℝ,φ v*((((n:ℝ)+1)*Real.pi*Real.exp (-(2*Real.pi*((n:ℝ)+1)*|u -v|)):ℝ):ℂ)
 have hconv_eq:∀n:ℕ,∀u:ℝ,conv n u=𝓕 (ψ n) (-u):=by
  intro n u
  set R:ℝ:=(n:ℝ)+1
  have hR:0< R:=by positivity
  rw[Real.fourier_real_eq_integral_exp_smul]
  have hK_int:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
   have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hR.ne')
   exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
  have hprod_int:Integrable (fun p:ℝ×ℝ=>
    Complex.exp (↑(2*Real.pi*p.1*(u -p.2))*I)*(((1+(p.1/R) ^2)⁻¹:ℝ):ℂ)*φ p.2):=by
   refine(hK_int.ofReal.mul_prod hφ1).norm.mono' ?_ (Filter.Eventually.of_forall fun p=> ?_)
   ·exact(((by fun_prop:Continuous fun p:ℝ×ℝ=>
     Complex.exp (↑(2*Real.pi*p.1*(u -p.2))*I)).mul
     (Complex.continuous_ofReal.comp ((continuous_inv_one_add_div_sq R).comp continuous_fst))).aestronglyMeasurable.mul
     hφ1.aestronglyMeasurable.comp_snd)
   ·rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← norm_mul];exact le_rfl
  have h1:∫ w:ℝ,Complex.exp (↑(-2*Real.pi*w*-u)*I)• ψ n w=
    ∫ w:ℝ,∫ v:ℝ,Complex.exp (↑(2*Real.pi*w*(u -v))*I)*(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v:=by
   refine integral_congr_ae (Filter.Eventually.of_forall fun w=> ?_)
   simp only[ψ,smul_eq_mul,Real.fourier_real_eq_integral_exp_smul]
   rw[← integral_const_mul,← integral_const_mul]
   refine integral_congr_ae (Filter.Eventually.of_forall fun v=> ?_)
   dsimp only
   have hexp:Complex.exp (↑(-2*Real.pi*w*-u)*I)*Complex.exp (↑(-2*Real.pi*v*w)*I)=
     Complex.exp (↑(2*Real.pi*w*(u -v))*I):=by
    rw[← Complex.exp_add];congr 1;push_cast;ring
   calc Complex.exp (↑(-2*Real.pi*w*-u)*I)*
           ((((1+(w/R) ^2)⁻¹:ℝ):ℂ)*(Complex.exp (↑(-2*Real.pi*v*w)*I)*φ v))
       =(Complex.exp (↑(-2*Real.pi*w*-u)*I)*Complex.exp (↑(-2*Real.pi*v*w)*I))*
           (((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v:=by ring
     _=Complex.exp (↑(2*Real.pi*w*(u -v))*I)*(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v:=by rw[hexp]
  rw[h1,integral_integral_swap hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v=> ?_)
  dsimp only
  have hpull:(fun w:ℝ=> Complex.exp (↑(2*Real.pi*w*(u -v))*I)*(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v)=
    fun w=> (Complex.exp (↑(w*(2*Real.pi*(u -v)))*I)*((1+(w/R) ^2:ℝ):ℂ)⁻¹)*φ v:=by
   funext w
   have heq:(↑(2*Real.pi*w*(u -v)):ℂ)*I=↑(w*(2*Real.pi*(u -v)))*I:=by
    push_cast;ring
   rw[heq,Complex.ofReal_inv]
  rw[hpull,integral_mul_const,cauchy_integral_scaled R (2*Real.pi*(u -v)) hR,
    abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi)]
  have hexp_eq:-(R*(2*Real.pi*|u -v|))=-(2*Real.pi*((n:ℝ)+1)*|u -v|):=by
   dsimp only[R];ring
  rw[hexp_eq,Complex.ofReal_mul,Complex.ofReal_mul]
  dsimp only[R];push_cast;ring
 have hconv_lim:∀u:ℝ,ContinuousAt φ u → Filter.Tendsto (fun n:ℕ=> conv n u) Filter.atTop (nhds (φ u)):=by
  intro u hu
  rw[Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.continuousAt_iff.1 hu (ε/2) (by linarith) with⟨δ,hδ_pos,hδ⟩
  obtain⟨N,hN⟩:=exists_nat_gt (Real.log (4*(M+1)/ε)/(2*Real.pi*δ))
  refine⟨N,fun n hn=> ?_⟩
  set R:ℝ:=(n:ℝ)+1 with hR_def
  have hR:0< R:=by positivity
  have hK_int:Integrable (fun v:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))):=by
   have h:=f0_integrable.norm.comp_mul_left' (by positivity:(2*Real.pi*R)≠0)
   have h2:=(h.const_mul (R*Real.pi)).comp_sub_right u
   refine h2.congr (Filter.Eventually.of_forall fun v=> ?_)
   simp only[f0,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,abs_mul,
    abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R),abs_sub_comm u v]
  have hK_one:∫ v:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))=1:=by
   simp_rw[abs_sub_comm u]
   rw[integral_sub_right_eq_self (fun t=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) u]
   exact integral_exp_neg_abs_kernel R hR
  have hdiff:conv n u -φ u=
    ∫ v:ℝ,(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ):=by
   have h1:φ u=∫ v:ℝ,φ u*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ):=by
    have hof:∫ v:ℝ,((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)=
      ((∫ v:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ):=integral_ofReal
    rw[integral_const_mul,hof,hK_one,Complex.ofReal_one,mul_one]
   have hint1:Integrable (fun v:ℝ=> φ v*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)):=by
    refine(hK_int.const_mul M).mono' ?_ (Filter.Eventually.of_forall fun v=> ?_)
    ·exact hφ1.aestronglyMeasurable.mul hK_int.ofReal.aestronglyMeasurable
    ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
     exact mul_le_mul_of_nonneg_right (hM v) (by positivity)
   have hint2:Integrable (fun v:ℝ=> φ u*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)):=
    hK_int.ofReal.const_mul (φ u)
   conv_lhs=> rw[h1]
   simp only[conv,← hR_def]
   rw[← integral_sub hint1 hint2]
   refine integral_congr_ae (Filter.Eventually.of_forall fun v=> by ring)
  rw[dist_eq_norm,hdiff]
  set S_in:={v:ℝ | |u -v|< δ}
  have hSin_meas:MeasurableSet S_in:=measurableSet_lt (by fun_prop) measurable_const
  have hdiff_int:Integrable (fun v:ℝ=> (φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)):=by
   refine(hK_int.const_mul (2*M)).mono' ?_ (Filter.Eventually.of_forall fun v=> ?_)
   ·exact(hφ1.aestronglyMeasurable.sub aestronglyMeasurable_const).mul hK_int.ofReal.aestronglyMeasurable
   ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have htri:‖φ v -φ u‖≤ 2*M:=(norm_sub_le _ _).trans (by linarith[hM v,hM u])
    exact mul_le_mul_of_nonneg_right htri (by positivity)
  calc ‖∫ v:ℝ,(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖
      ≤ ∫ v:ℝ,‖(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖:=
        norm_integral_le_integral_norm _
    _=(∫ v in S_in,‖(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖)+
        (∫ v in S_inᶜ,‖(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖):=by
        rw[integral_add_compl hSin_meas hdiff_int.norm]
    _≤ (ε/2)*1+(2*(M+1))*Real.exp (-(2*Real.pi*R*δ)):=by
        gcongr
        · calc ∫ v in S_in,‖(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖
              ≤ ∫ v in S_in,(ε/2)*(R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))):=by
                refine setIntegral_mono_on hdiff_int.norm.integrableOn (hK_int.const_mul (ε/2)).integrableOn hSin_meas fun v hv=> ?_
                rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
                have hlt:dist v u< δ:=by rwa[Real.dist_eq,abs_sub_comm]
                exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa[dist_eq_norm] using hδ hlt)) (by positivity)
            _≤ ∫ v:ℝ,(ε/2)*(R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))):=
                setIntegral_le_integral (hK_int.const_mul (ε/2)) (Filter.Eventually.of_forall fun v=> by positivity)
            _=(ε/2)*1:=by rw[integral_const_mul,hK_one]
        · have htail_eq:∫ v in S_inᶜ,R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))=
              Real.exp (-(2*Real.pi*R*δ)):=by
            have hcomp:∫ v in S_inᶜ,R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))=
                ∫ t in {t:ℝ | δ≤ |t|},R*Real.pi*Real.exp (-(2*Real.pi*R*|t|)):=by
              have hmeas:MeasurePreserving (fun v:ℝ=> v -u) volume volume:=measurePreserving_sub_right volume u
              have hset:(fun v:ℝ=> v -u) ⁻¹' {t:ℝ | δ≤ |t|}=S_inᶜ:=by
                ext v;simp[S_in,abs_sub_comm]
              have h1:=hmeas.setIntegral_preimage_emb (measurableEmbedding_subRight u)
                (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) {t:ℝ | δ≤ |t|}
              rw[hset]at h1
              rw[← h1]
              refine setIntegral_congr_fun hSin_meas.compl fun v _=> by rw[abs_sub_comm]
            rw[hcomp]
            have hunion:{t:ℝ | δ≤ |t|}=Iic (-δ)∪Ici δ:=by
              ext t;simp[le_abs,le_neg];tauto
            have hdisj:Disjoint (Iic (-δ)) (Ici δ):=by
              rw[Set.disjoint_left];intro t h1 h2;linarith[mem_Iic.1 h1,mem_Ici.1 h2]
            have hK_int0:Integrable (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))):=by
              have h:=f0_integrable.norm.comp_mul_left' (by positivity:(2*Real.pi*R)≠0)
              refine(h.const_mul (R*Real.pi)).congr (Filter.Eventually.of_forall fun t=> ?_)
              simp only[f0,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,abs_mul,
                abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R)]
            rw[hunion,setIntegral_union hdisj measurableSet_Ici hK_int0.integrableOn hK_int0.integrableOn]
            have hIci:∫ t in Ici δ,R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                (1/2)*Real.exp (-(2*Real.pi*R*δ)):=by
              rw[setIntegral_congr_fun measurableSet_Ici (fun t ht=> by
                rw[abs_of_pos (lt_of_lt_of_le hδ_pos (Set.mem_Ici.1 ht))]),
                integral_const_mul,integral_Ici_eq_integral_Ioi]
              have h1:=integral_exp_mul_Ioi (a:=-(2*Real.pi*R)) (neg_lt_zero.2 (by positivity)) δ
              have hrew:(fun t:ℝ=> Real.exp (-(2*Real.pi*R*t)))=fun t=> Real.exp (-(2*Real.pi*R)*t):=by
                funext t;congr 1;ring
              rw[hrew,h1]
              field_simp[hR.ne',Real.pi_pos.ne'];try ring
            have hIic:∫ t in Iic (-δ),R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                (1/2)*Real.exp (-(2*Real.pi*R*δ)):=by
              have hneg:∫ t in Iic (-δ),R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                  ∫ t in Ici δ,R*Real.pi*Real.exp (-(2*Real.pi*R*|t|)):=by
                have hmp:=Measure.measurePreserving_neg (volume:Measure ℝ)
                have hpre:Neg.neg ⁻¹' (Ici δ)=Iic (-δ):=by ext t;simp
                have h1:=hmp.setIntegral_preimage_emb measurableEmbedding_neg
                  (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) (Ici δ)
                rw[hpre]at h1
                rw[← h1]
                refine setIntegral_congr_fun measurableSet_Iic fun t _=> by simp
              rw[hneg,hIci]
            rw[hIic,hIci];ring
          calc ∫ v in S_inᶜ,‖(φ v -φ u)*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)‖
              ≤ ∫ v in S_inᶜ,(2*(M+1))*(R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|))):=by
                refine setIntegral_mono_on hdiff_int.norm.integrableOn (hK_int.const_mul (2*(M+1))).integrableOn hSin_meas.compl fun v _=> ?_
                rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
                have htri:‖φ v -φ u‖≤ 2*(M+1):=(norm_sub_le _ _).trans (by linarith[hM v,hM u])
                exact mul_le_mul_of_nonneg_right htri (by positivity)
            _=(2*(M+1))*Real.exp (-(2*Real.pi*R*δ)):=by
                rw[integral_const_mul,htail_eq]
    _< ε:=by
        have h1:Real.log (4*(M+1)/ε)< 2*Real.pi*R*δ:=by
          have hN_le:(N:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
          have hNR:(N:ℝ)< R:=by dsimp only[R];linarith
          have h2:=(div_lt_iff₀ (by positivity:0< 2*Real.pi*δ)).1 hN
          have h3:(N:ℝ)*(2*Real.pi*δ)< R*(2*Real.pi*δ):=
            mul_lt_mul_of_pos_right hNR (by positivity)
          linarith[show R*(2*Real.pi*δ)=2*Real.pi*R*δ by ring]
        have h2:4*(M+1)/ε< Real.exp (2*Real.pi*R*δ):=by
          have:=Real.exp_lt_exp.2 h1
          rwa[Real.exp_log (by positivity)]at this
        have h3:(2*(M+1))*Real.exp (-(2*Real.pi*R*δ))< ε/2:=by
          rw[Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
          have h4:=(div_lt_iff₀ hε).1 h2
          linarith[show ε/2*Real.exp (2*Real.pi*R*δ)=(Real.exp (2*Real.pi*R*δ)*ε)/2 by ring]
        linarith
 have hlint:∫⁻ u:ℝ,ENNReal.ofReal (‖φ u‖ ^2)≤ ENNReal.ofReal (∫ w:ℝ,‖𝓕 φ w‖ ^2):=by
  have hfatou:∫⁻ u:ℝ,ENNReal.ofReal (‖φ u‖ ^2)≤
    Filter.liminf (fun n:ℕ=> ∫⁻ u:ℝ,ENNReal.ofReal (‖conv n u‖ ^2)) Filter.atTop:=by
   have hmeas:∀n:ℕ,Measurable (fun u:ℝ=> ENNReal.ofReal (‖conv n u‖ ^2)):=fun n=> by
    have hψ1:Integrable (ψ n):=by
     set R:ℝ:=(n:ℝ)+1 with hR_def
     have hK:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
      have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (by positivity:R≠0))
      exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
     refine(hK.mul_const (∫ u:ℝ,‖φ u‖)).mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
     ·exact((Complex.continuous_ofReal.comp (continuous_inv_one_add_div_sq R)).mul hF_cont).aestronglyMeasurable
     ·simp only[ψ,← hR_def,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/R) ^2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hF_bd w) (by positivity)
    have hcont:Continuous (conv n):=by
     have:conv n=fun u=> 𝓕 (ψ n) (-u):=funext (hconv_eq n)
     rw[this];exact(continuous_fourier_of_integrable (ψ n) hψ1).comp continuous_neg
    exact ENNReal.measurable_ofReal.comp (hcont.norm.pow 2).measurable
   have hae:(fun u:ℝ=> ENNReal.ofReal (‖φ u‖ ^2))=ᵐ[volume]
     fun u=> Filter.liminf (fun n=> ENNReal.ofReal (‖conv n u‖ ^2)) Filter.atTop:=by
    filter_upwards [hφ_cont] with u hu
    have hlim:Filter.Tendsto (fun n=> ENNReal.ofReal (‖conv n u‖ ^2)) Filter.atTop
      (nhds (ENNReal.ofReal (‖φ u‖ ^2))):=
     ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hconv_lim u hu).norm).pow 2)
    exact hlim.liminf_eq.symm
   rw[lintegral_congr_ae hae]
   exact lintegral_liminf_le hmeas
  refine hfatou.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n=> ?_))
  set R:ℝ:=(n:ℝ)+1 with hR_def
  have hR:0< R:=by positivity
  have hK:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
   have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hR.ne')
   exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
  have hψ1:Integrable (ψ n):=by
   refine(hK.mul_const (∫ u:ℝ,‖φ u‖)).mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
   ·exact((Complex.continuous_ofReal.comp (continuous_inv_one_add_div_sq R)).mul hF_cont).aestronglyMeasurable
   ·simp only[ψ,← hR_def,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/R) ^2)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hF_bd w) (by positivity)
  have hψ2:Integrable (fun w:ℝ=> ‖ψ n w‖ ^2):=by
   refine hF_int.mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
   ·exact(((Complex.continuous_ofReal.comp (continuous_inv_one_add_div_sq R)).mul hF_cont).norm.pow 2).aestronglyMeasurable
   ·rw[Real.norm_of_nonneg (sq_nonneg _)]
    simp only[ψ,← hR_def,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/R) ^2)⁻¹)]
    have h1:(1+(w/R) ^2)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith[sq_nonneg (w/R)])
    calc((1+(w/R) ^2)⁻¹*‖𝓕 φ w‖) ^2≤ (1*‖𝓕 φ w‖) ^2:=by gcongr
      _=‖𝓕 φ w‖ ^2:=by ring
  have hup:=plancherel_upper (ψ n) hψ1 hψ2
  have hconv_int:Integrable (fun u:ℝ=> ‖conv n u‖ ^2):=by
   have heq:(fun u:ℝ=> ‖conv n u‖ ^2)=fun u=> ‖𝓕 (ψ n) (-u)‖ ^2:=by
    funext u;rw[hconv_eq n u]
   rw[heq];exact hup.1.comp_neg
  rw[← ofReal_integral_eq_lintegral_ofReal hconv_int (Filter.Eventually.of_forall fun u=> by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hneg:∫ u:ℝ,‖conv n u‖ ^2=∫ u:ℝ,‖𝓕 (ψ n) u‖ ^2:=by
   have heq:(fun u:ℝ=> ‖conv n u‖ ^2)=fun u=> ‖𝓕 (ψ n) (-u)‖ ^2:=by
    funext u;rw[hconv_eq n u]
   rw[heq,MeasureTheory.integral_neg_eq_self (fun u:ℝ=> ‖𝓕 (ψ n) u‖ ^2) volume]
  rw[hneg]
  refine hup.2.trans (integral_mono hψ2 hF_int fun w=> ?_)
  simp only[ψ,← hR_def,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/R) ^2)⁻¹)]
  have h1:(1+(w/R) ^2)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith[sq_nonneg (w/R)])
  calc((1+(w/R) ^2)⁻¹*‖𝓕 φ w‖) ^2≤ (1*‖𝓕 φ w‖) ^2:=by gcongr
    _=‖𝓕 φ w‖ ^2:=by ring
 have h1:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
 rw[← ofReal_integral_eq_lintegral_ofReal hφ2 (Filter.Eventually.of_forall fun u=> by positivity),
   ENNReal.toReal_ofReal (integral_nonneg fun u=> by positivity),
   ENNReal.toReal_ofReal (integral_nonneg fun w=> by positivity)]at h1
 exact h1
private lemma geom_exp_sum(α:ℝ) (hα:0< α) (N:ℕ):
  ∑k∈Finset.range N,Real.exp (-(α*k))≤ 1+1/α:=by
 have hr_nn:0≤ Real.exp (-α):=(Real.exp_pos _).le
 have hr_lt:Real.exp (-α)< 1:=by rw[Real.exp_lt_one_iff];linarith
 have hterm:∀k∈Finset.range N,Real.exp (-(α*k))=(Real.exp (-α)) ^k:=fun k _=> by
  rw[← Real.exp_nat_mul];congr 1;ring
 rw[Finset.sum_congr rfl hterm,geom_sum_eq hr_lt.ne]
 have hden_pos:0< 1 -Real.exp (-α):=by linarith
 have hle:((Real.exp (-α)) ^N -1)/(Real.exp (-α) -1)≤ 1/(1 -Real.exp (-α)):=by
  have heq:((Real.exp (-α)) ^N -1)/(Real.exp (-α) -1)=
    (1 -(Real.exp (-α)) ^N)/(1 -Real.exp (-α)):=by
   rw[← neg_div_neg_eq];congr 1<;> ring
  rw[heq];gcongr;linarith[pow_nonneg hr_nn N]
 refine hle.trans ?_
 have hexp:1+α≤ Real.exp α:=by linarith[Real.add_one_le_exp α]
 have hinv:Real.exp (-α)≤ 1/(1+α):=by
  rw[Real.exp_neg,one_div];exact inv_anti₀ (by positivity) hexp
 have h1sub:α/(1+α)≤ 1 -Real.exp (-α):=by
  have:1 -1/(1+α)=α/(1+α):=by field_simp;try ring
  linarith
 calc 1/(1 -Real.exp (-α))≤ 1/(α/(1+α)):=one_div_le_one_div_of_le (by positivity) h1sub
   _=1+1/α:=by field_simp;try ring
private lemma exp_abs_sub_sum(I:Finset ℕ) (m:ℕ) (α:ℝ) (hα:0< α):
  ∑n∈I,Real.exp (-(α*|(n:ℝ) -m|))≤ 2*(1+1/α):=by
 set I1:=I.filter (fun n=> m≤ n)
 set I2:=I.filter (fun n=> n< m)
 have hdisj:Disjoint I1 I2:=Finset.disjoint_filter.2 fun _ _ h1 h2=> not_lt.2 h1 h2
 have hunion:I=I1∪I2:=by
  ext n;simp only[I1,I2,Finset.mem_union,Finset.mem_filter]
  constructor
  ·intro hn;rcases le_or_gt m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro (⟨hn,_⟩ | ⟨hn,_⟩)<;> exact hn
 rw[hunion,Finset.sum_union hdisj]
 set N:=(I.sup id)+m+1
 have h1:∑n∈I1,Real.exp (-(α*|(n:ℝ) -m|))≤∑k∈Finset.range N,Real.exp (-(α*k)):=by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s:=I1.image (fun n:ℕ=> n -m))
   (t:=Finset.range N) (f:=fun k:ℕ=> Real.exp (-(α*(k:ℝ)))) ?_ (fun _ _ _=> (Real.exp_pos _).le))
  ·rw[Finset.sum_image]
   ·refine le_of_eq (Finset.sum_congr rfl fun n hn=> ?_)
    have hmn:m≤ n:=(Finset.mem_filter.1 hn).2
    have hmnR:(m:ℝ)≤ n:=by exact_mod_cast hmn
    rw[abs_of_nonneg (sub_nonneg.2 hmnR),Nat.cast_sub hmn]
   ·intro a ha b hb hab;dsimp only at hab
    have ha':m≤ a:=(Finset.mem_filter.1 ha).2
    have hb':m≤ b:=(Finset.mem_filter.1 hb).2;omega
  ·intro k hk;rcases Finset.mem_image.1 hk with⟨n,hn,rfl⟩
   rw[Finset.mem_range]
   have hle:n≤ I.sup id:=Finset.le_sup (f:=id) (Finset.mem_filter.1 hn).1;omega
 have h2:∑n∈I2,Real.exp (-(α*|(n:ℝ) -m|))≤∑k∈Finset.range N,Real.exp (-(α*k)):=by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s:=I2.image (fun n:ℕ=> m -n))
   (t:=Finset.range N) (f:=fun k:ℕ=> Real.exp (-(α*(k:ℝ)))) ?_ (fun _ _ _=> (Real.exp_pos _).le))
  ·rw[Finset.sum_image]
   ·refine le_of_eq (Finset.sum_congr rfl fun n hn=> ?_)
    have hnm:n< m:=(Finset.mem_filter.1 hn).2
    have hnmR:(n:ℝ)≤ m:=by exact_mod_cast hnm.le
    rw[abs_sub_comm,abs_of_nonneg (sub_nonneg.2 hnmR),Nat.cast_sub hnm.le]
   ·intro a ha b hb hab;dsimp only at hab
    have ha':a< m:=(Finset.mem_filter.1 ha).2
    have hb':b< m:=(Finset.mem_filter.1 hb).2;omega
  ·intro k hk;rcases Finset.mem_image.1 hk with⟨n,hn,rfl⟩
   rw[Finset.mem_range];omega
 linarith[geom_exp_sum α hα N]
private lemma sum_exp_log_dist_le(N m:ℕ) (hm:1≤ m) (T:ℝ) (hT:1≤ T):
  ∑n∈Finset.Icc 1 N,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))≤
   2+4*(m:ℝ)/T:=by
 have hm_pos:(0:ℝ)< (m:ℝ):=by positivity
 set S_lo:=(Finset.Icc 1 N).filter (fun n=> 2*n< m)
 set S_mid:=(Finset.Icc 1 N).filter (fun n=> m≤ 2*n∧n≤ 2*m)
 set S_hi:=(Finset.Icc 1 N).filter (fun n=> 2*m< n)
 have hsplit:∑n∈Finset.Icc 1 N,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))=
   (∑n∈S_lo,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)))+
   (∑n∈S_mid,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)))+
   (∑n∈S_hi,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))):=by
  have hd1:Disjoint S_lo S_mid:=Finset.disjoint_filter.2 fun _ _ h1 h2=> by omega
  have hd2:Disjoint (S_lo∪S_mid) S_hi:=Finset.disjoint_union_left.2
   ⟨Finset.disjoint_filter.2 fun _ _ h1 h2=> by omega,
    Finset.disjoint_filter.2 fun _ _ h1 h2=> by omega⟩
  rw[← Finset.sum_union hd1,← Finset.sum_union hd2]
  congr 1;ext n;by_cases hn:n∈Finset.Icc 1 N<;> simp[S_lo,S_mid,S_hi,hn]<;> omega
 rw[hsplit]
 have hmid:∑n∈S_mid,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))≤
   2*(1+(m:ℝ)/T):=by
  calc∑n∈S_mid,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑n∈S_mid,Real.exp (-((T/(m:ℝ))*|(n:ℝ) -(m:ℝ)|)):=by
        refine Finset.sum_le_sum fun n hn=> Real.exp_le_exp.2 ?_
        simp only[S_mid,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=Nat.cast_pos.2 (by omega)
        have hdist:|(n:ℝ) -(m:ℝ)| /(2*(m:ℝ))≤ |Real.log (n:ℝ) -Real.log (m:ℝ)|:=by
          rcases le_total (m:ℝ) (n:ℝ) with hmn|hnm
          · rw[abs_of_nonneg (sub_nonneg.2 hmn),abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hm_pos hmn))]
            have h1:=Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
            rw[Real.log_div hm_pos.ne' hn_pos.ne']at h1
            have h2:1 -(m:ℝ)/(n:ℝ)=((n:ℝ) -(m:ℝ))/(n:ℝ):=by field_simp[hn_pos.ne']
            have hn_le:(n:ℝ)≤ 2*(m:ℝ):=by exact_mod_cast hn.2.2
            calc((n:ℝ) -(m:ℝ))/(2*(m:ℝ))≤ ((n:ℝ) -(m:ℝ))/(n:ℝ):=by gcongr
              _≤ Real.log (n:ℝ) -Real.log (m:ℝ):=by linarith
          · rw[abs_sub_comm (n:ℝ),abs_of_nonneg (sub_nonneg.2 hnm),
                abs_sub_comm (Real.log (n:ℝ)),abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hn_pos hnm))]
            have h1:=Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
            rw[Real.log_div hn_pos.ne' hm_pos.ne']at h1
            have h2:1 -(n:ℝ)/(m:ℝ)=((m:ℝ) -(n:ℝ))/(m:ℝ):=by field_simp[hm_pos.ne']
            calc((m:ℝ) -(n:ℝ))/(2*(m:ℝ))≤ ((m:ℝ) -(n:ℝ))/(m:ℝ):=by gcongr;linarith
              _≤ Real.log (m:ℝ) -Real.log (n:ℝ):=by linarith
        have hmul:=mul_le_mul_of_nonneg_left hdist (by linarith:0≤ 2*T)
        have hrew:2*T*(|(n:ℝ) -(m:ℝ)| /(2*(m:ℝ)))=(T/(m:ℝ))*|(n:ℝ) -(m:ℝ)|:=by
          field_simp[hm_pos.ne']
        linarith
    _≤ 2*(1+1/(T/(m:ℝ))):=exp_abs_sub_sum S_mid m (T/(m:ℝ)) (by positivity)
    _=2*(1+(m:ℝ)/T):=by field_simp[hm_pos.ne',(by linarith:T≠0)]
 have hlo:∑n∈S_lo,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))≤ (m:ℝ)/T:=by
  have h2T:2*T≤ Real.exp (2*T*Real.log 2):=by
   have hlog2:(1/2:ℝ)≤ Real.log 2:=by
    have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 1/2)
    rw[Real.log_div (by norm_num) (by norm_num),Real.log_one]at this;linarith
   have h1:1+2*T*Real.log 2≤ Real.exp (2*T*Real.log 2):=by linarith[Real.add_one_le_exp (2*T*Real.log 2)]
   have h2:1+T/2≤ Real.exp (T*Real.log 2):=by
    have:=Real.add_one_le_exp (T*Real.log 2);nlinarith
   have hsq:Real.exp (2*T*Real.log 2)=(Real.exp (T*Real.log 2)) ^2:=by
    rw[sq,← Real.exp_add];congr 1;ring
   have h3:(1+T/2) ^2≤ (Real.exp (T*Real.log 2)) ^2:=by gcongr
   rw[hsq];nlinarith[sq_nonneg (T/2 -1)]
  calc∑n∈S_lo,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑_n∈S_lo,(1/(2*T)):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        simp only[S_lo,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=Nat.cast_pos.2 (by omega)
        have h2n_le:2*(n:ℝ)≤ (m:ℝ):=by exact_mod_cast hn.2.le
        have hlog_ge:Real.log 2≤ |Real.log (n:ℝ) -Real.log (m:ℝ)|:=by
          rw[abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hn_pos (by linarith))),
              ← Real.log_div hm_pos.ne' hn_pos.ne']
          exact Real.log_le_log (by norm_num) (by rw[le_div_iff₀ hn_pos];linarith)
        calc Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
            ≤ Real.exp (-(2*T*Real.log 2)):=Real.exp_le_exp.2 (by nlinarith)
          _=1/Real.exp (2*T*Real.log 2):=by rw[Real.exp_neg,one_div]
          _≤ 1/(2*T):=one_div_le_one_div_of_le (by positivity) h2T
    _=(S_lo.card:ℝ)*(1/(2*T)):=by rw[Finset.sum_const,nsmul_eq_mul]
    _≤ (m:ℝ)*(1/(2*T)):=by
        have hsub:S_lo⊆Finset.Icc 1 m:=fun n hn=> by
          simp only[S_lo,Finset.mem_filter,Finset.mem_Icc]at hn ⊢;omega
        have hcard:(S_lo.card:ℝ)≤ (m:ℝ):=by
          simpa using (Nat.cast_le.2 (Finset.card_le_card hsub):(S_lo.card:ℝ)≤ ((Finset.Icc 1 m).card:ℝ))
        gcongr
    _≤ (m:ℝ)/T:=by rw[mul_one_div];gcongr;linarith
 have hhi:∑n∈S_hi,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))≤ (m:ℝ)/T:=by
  have h2Tm2:T≤ Real.exp (2*(T -1)*Real.log 2):=by
   have hlog2:(1/2:ℝ)≤ Real.log 2:=by
    have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 1/2)
    rw[Real.log_div (by norm_num) (by norm_num),Real.log_one]at this;linarith
   have h1:1+2*(T -1)*Real.log 2≤ Real.exp (2*(T -1)*Real.log 2):=by linarith[Real.add_one_le_exp (2*(T -1)*Real.log 2)]
   nlinarith
  calc∑n∈S_hi,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑n∈S_hi,(1/T)*((m:ℝ) ^2*(1/((n -1:ℕ):ℝ) -1/(n:ℝ))):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        simp only[S_hi,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=Nat.cast_pos.2 (by omega)
        have hn2:2≤ n:=by omega
        have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
        have hlog_eq:|Real.log (n:ℝ) -Real.log (m:ℝ)| =Real.log ((n:ℝ)/(m:ℝ)):=by
          rw[abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hm_pos (by exact_mod_cast (by omega:m≤ n)))),
              ← Real.log_div hn_pos.ne' hm_pos.ne']
        rw[hlog_eq]
        have hsplit_exp:-(2*T*Real.log ((n:ℝ)/(m:ℝ)))=
            -(2*(T -1)*Real.log ((n:ℝ)/(m:ℝ)))+-(2*Real.log ((n:ℝ)/(m:ℝ))):=by ring
        rw[hsplit_exp,Real.exp_add]
        have hfac1:Real.exp (-(2*(T -1)*Real.log ((n:ℝ)/(m:ℝ))))≤ 1/T:=by
          have hlog_ge:Real.log 2≤ Real.log ((n:ℝ)/(m:ℝ)):=
            Real.log_le_log (by norm_num) (by rw[le_div_iff₀ hm_pos];exact_mod_cast (by omega:2*m≤ n))
          calc Real.exp (-(2*(T -1)*Real.log ((n:ℝ)/(m:ℝ))))
              ≤ Real.exp (-(2*(T -1)*Real.log 2)):=Real.exp_le_exp.2 (by nlinarith)
            _=1/Real.exp (2*(T -1)*Real.log 2):=by rw[Real.exp_neg,one_div]
            _≤ 1/T:=one_div_le_one_div_of_le (by linarith) h2Tm2
        have hfac2:Real.exp (-(2*Real.log ((n:ℝ)/(m:ℝ))))≤
            (m:ℝ) ^2*(1/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
          have heq2:Real.exp (-(2*Real.log ((n:ℝ)/(m:ℝ))))=(m:ℝ) ^2/(n:ℝ) ^2:=by
            rw[Real.exp_neg,show 2*Real.log ((n:ℝ)/(m:ℝ))=Real.log (((n:ℝ)/(m:ℝ)) ^2) by
              rw[Real.log_pow];push_cast;ring,Real.exp_log (by positivity),div_pow,inv_div]
          rw[heq2]
          have hdiff:1/((n -1:ℕ):ℝ) -1/(n:ℝ)=1/(((n -1:ℕ):ℝ)*(n:ℝ)):=by
            have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
            field_simp[hn_pos.ne',hnm1_pos.ne'];linarith[hcast]
          rw[hdiff,mul_one_div]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hnm1_pos hn_pos) ?_
          have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
          rw[hcast];nlinarith
        exact mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (by positivity)
    _=((m:ℝ) ^2/T)*∑n∈S_hi,(1/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
        rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=> by ring
    _≤ ((m:ℝ) ^2/T)*(1/(2*(m:ℝ))):=by
        gcongr
        have hsub:S_hi⊆Finset.Icc (2*m+1) (max N (2*m+1)):=fun n hn=> by
          simp only[S_hi,Finset.mem_filter,Finset.mem_Icc]at hn ⊢;omega
        have hnn:∀n∈Finset.Icc (2*m+1) (max N (2*m+1)),
            0≤ 1/((n -1:ℕ):ℝ) -1/(n:ℝ):=fun n hn=> by
          simp only[Finset.mem_Icc]at hn
          have h1:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
          have h2:((n -1:ℕ):ℝ)≤ (n:ℝ):=by exact_mod_cast (Nat.sub_le n 1)
          linarith[one_div_le_one_div_of_le h1 h2]
        refine(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _=> hnn n hn)).trans ?_
        have htel:∀k:ℕ,2*m≤ k →
            ∑n∈Finset.Icc (2*m+1) k,(1/((n -1:ℕ):ℝ) -1/(n:ℝ))=
              1/((2*m:ℕ):ℝ) -1/(k:ℝ):=by
          intro k hk
          induction k with
          | zero=> omega
          | succ j ih=>
            by_cases hj:j< 2*m
            · have:j+1=2*m:=by omega
              have hempty:Finset.Icc (2*m+1) (j+1)=∅:=by
                ext r;simp only[Finset.mem_Icc,Finset.notMem_empty,iff_false];omega
              rw[hempty,Finset.sum_empty,this];ring
            · have hI:Finset.Icc (2*m+1) (j+1)=insert (j+1) (Finset.Icc (2*m+1) j):=by
                ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
              rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
              simp only[Nat.add_sub_cancel];ring
        rw[htel (max N (2*m+1)) (by omega)]
        push_cast
        have:0≤ 1/max (N:ℝ) (2*(m:ℝ)+1):=by positivity
        linarith
    _=(m:ℝ)/(2*T):=by field_simp[hm_pos.ne',(by linarith:T≠0)];try ring
    _≤ (m:ℝ)/T:=by gcongr;linarith
 linarith[show 2*(1+(m:ℝ)/T)+(m:ℝ)/T+(m:ℝ)/T=2+4*(m:ℝ)/T by ring]
private lemma mvt_l2_all(t₀ T:ℝ) (hT:1≤ T) (N:ℕ) (a:ℕ → ℂ):
  ∫ y in Set.Icc (t₀ -T) (t₀+T),
   ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2≤
   80*∑n∈Finset.Icc 1 N,(T+(n:ℝ))*‖a n‖ ^2:=by
 have hT_pos:0< T:=by linarith
 let a':ℕ → ℂ:=fun n=> a n*Complex.exp (↑(-(t₀*Real.log (n:ℝ)))*I)
 have ha'_norm:∀n,‖a' n‖=‖a n‖:=fun n=> by
  simp only[a',norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
 have hshift:∫ y in Set.Icc (t₀ -T) (t₀+T),
    ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2=
   ∫ t in Set.Icc (-T) T,
    ‖∑n∈Finset.Icc 1 N,a' n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I)‖ ^2:=by
  have hmp:=measurePreserving_add_left (volume:Measure ℝ) t₀
  have hpre:(fun t:ℝ=> t₀+t) ⁻¹' Set.Icc (t₀ -T) (t₀+T)=Set.Icc (-T) T:=by
   ext t;simp only[Set.mem_preimage,Set.mem_Icc];constructor<;> intro ⟨h1,h2⟩<;> constructor<;> linarith
  have h1:=hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft t₀)
   (fun y:ℝ=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
   (Set.Icc (t₀ -T) (t₀+T))
  rw[hpre]at h1
  rw[← h1]
  refine setIntegral_congr_fun measurableSet_Icc fun t _=> ?_
  congr 2;refine Finset.sum_congr rfl fun n _=> ?_
  simp only[a',mul_assoc,← Complex.exp_add]
  congr 2;push_cast;ring
 rw[hshift]
 set P:ℝ → ℂ:=fun t=>∑n∈Finset.Icc 1 N,a' n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I)
 have hP_cont:Continuous P:=by
  show Continuous (fun t:ℝ=>∑n∈Finset.Icc 1 N,a' n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I))
  fun_prop
 have hP_bd:∃M:ℝ,∀t:ℝ,‖P t‖ ^2≤ M:=by
  refine⟨(∑n∈Finset.Icc 1 N,‖a' n‖) ^2,fun t=> ?_⟩
  have h1:‖P t‖≤∑n∈Finset.Icc 1 N,‖a' n‖:=by
   refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_)
   rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hnn:0≤∑n∈Finset.Icc 1 N,‖a' n‖:=Finset.sum_nonneg fun _ _=> norm_nonneg _
  exact sq_le_sq' (by linarith[norm_nonneg (P t)]) h1
 have hK_int:Integrable (fun t:ℝ=> (1+(t/(2*T)) ^2)⁻¹):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (by positivity:2*T≠0))
  exact h.congr (Filter.Eventually.of_forall fun t=> by simp[div_eq_inv_mul])
 have hKP_int:Integrable (fun t:ℝ=> (1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2):=by
  rcases hP_bd with⟨M,hM⟩
  refine(hK_int.mul_const M).mono' ?_ (Filter.Eventually.of_forall fun t=> ?_)
  ·exact((continuous_inv_one_add_div_sq (2*T)).mul (hP_cont.norm.pow 2)).aestronglyMeasurable
  ·rw[Real.norm_of_nonneg (by positivity)]
   exact mul_le_mul_of_nonneg_left (hM t) (by positivity)
 have hmaj:∫ t in Set.Icc (-T) T,‖P t‖ ^2≤ (5/4:ℝ)*∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:=by
  rw[← integral_const_mul]
  calc ∫ t in Set.Icc (-T) T,‖P t‖ ^2
      ≤ ∫ t in Set.Icc (-T) T,(5/4:ℝ)*((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2):=by
        refine setIntegral_mono_on (hP_cont.norm.pow 2).integrableOn_Icc (hKP_int.const_mul _).integrableOn measurableSet_Icc fun t ht=> ?_
        have htsq:(t/(2*T)) ^2≤ 1/4:=by
          have hab:|t| ≤ T:=abs_le.2 (Set.mem_Icc.1 ht)
          have h1:|t/(2*T)| ≤ 1/2:=by
            rw[abs_div,abs_of_pos (by positivity:0< 2*T),div_le_iff₀ (by positivity)];linarith
          calc(t/(2*T)) ^2=|t/(2*T)| ^2:=(sq_abs _).symm
            _≤ (1/2) ^2:=sq_le_sq' (by linarith[abs_nonneg (t/(2*T))]) h1
            _=1/4:=by norm_num
        have hinv:(4/5:ℝ)≤ (1+(t/(2*T)) ^2)⁻¹:=by
          rw[inv_eq_one_div,le_div_iff₀ (by positivity)];linarith
        nlinarith[sq_nonneg ‖P t‖]
    _≤ ∫ t:ℝ,(5/4:ℝ)*((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2):=
        setIntegral_le_integral (hKP_int.const_mul _) (Filter.Eventually.of_forall fun t=> by positivity)
 have hexpand:((∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ)=
   ∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
    a' m*starRingEnd ℂ (a' n)*(((2*T:ℝ):ℂ)*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))):=by
  have hof:((∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ)=
    ∫ t:ℝ,(((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ):=
   (integral_ofReal (f:=fun t:ℝ=> (1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2)).symm
  rw[hof]
  have hrew:(fun t:ℝ=> (((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ))=
    fun t=>∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
     (a' m*starRingEnd ℂ (a' n))*
      (Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)*((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹):=by
   funext t
   have hsq:((‖P t‖ ^2:ℝ):ℂ)=P t*starRingEnd ℂ (P t):=by
    rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
   rw[Complex.ofReal_mul,hsq]
   simp only[P,map_sum,Finset.sum_mul,Finset.mul_sum]
   rw[Finset.sum_comm]
   refine Finset.sum_congr rfl fun m _=> Finset.sum_congr rfl fun n _=> ?_
   rw[map_mul,← Complex.exp_conj]
   have hconj:starRingEnd ℂ (↑(-(t*Real.log (n:ℝ)))*I)=↑(t*Real.log (n:ℝ))*I:=by
    rw[map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
   rw[hconj]
   have hexp:Complex.exp (↑(-(t*Real.log (m:ℝ)))*I)*Complex.exp (↑(t*Real.log (n:ℝ))*I)=
     Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I):=by
    rw[← Complex.exp_add];congr 1;push_cast;ring
   rw[Complex.ofReal_inv]
   calc((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹*
           (a' m*Complex.exp (↑(-(t*Real.log (m:ℝ)))*I)*
             (starRingEnd ℂ (a' n)*Complex.exp (↑(t*Real.log (n:ℝ))*I)))
       =(a' m*starRingEnd ℂ (a' n))*
           ((Complex.exp (↑(-(t*Real.log (m:ℝ)))*I)*Complex.exp (↑(t*Real.log (n:ℝ))*I))*
             ((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹):=by ring
     _=(a' m*starRingEnd ℂ (a' n))*
           (Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)*((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹):=by
         rw[hexp]
  rw[hrew]
  have hint_term:∀m∈Finset.Icc 1 N,∀n∈Finset.Icc 1 N,
    Integrable (fun t:ℝ=> (a' m*starRingEnd ℂ (a' n))*
     (Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)*((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _
   refine(hK_int.const_mul ‖a' m*starRingEnd ℂ (a' n)‖).mono' ?_ (Filter.Eventually.of_forall fun t=> ?_)
   ·exact(continuous_const.mul
     ((by fun_prop:Continuous fun t:ℝ=> Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)).mul
      ((Complex.continuous_ofReal.comp (by fun_prop:Continuous fun t:ℝ=> 1+(t/(2*T)) ^2)).inv₀
       (fun t=> by rw[Function.comp_apply];exact_mod_cast (by positivity:(1+(t/(2*T)) ^2:ℝ)≠0))))).aestronglyMeasurable
   ·refine le_of_eq ?_
    rw[norm_mul]
    congr 1
    rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw[integral_finset_sum _ (fun m hm=> integrable_finset_sum _ (fun n hn=> hint_term m hm n hn))]
  refine Finset.sum_congr rfl fun m hm=> ?_
  rw[integral_finset_sum _ (fun n hn=> hint_term m hm n hn)]
  refine Finset.sum_congr rfl fun n _=> ?_
  rw[integral_const_mul,cauchy_integral_scaled (2*T) (Real.log (n:ℝ) -Real.log (m:ℝ)) (by positivity)]
 have hnorm_eval:∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2≤
   2*T*Real.pi*∑m∈Finset.Icc 1 N,‖a' m‖ ^2*(2+4*(m:ℝ)/T):=by
  have hnn:0≤ ∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:=integral_nonneg fun t=> by positivity
  calc ∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2
      =‖((∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ)‖:=by
        rw[Complex.norm_real,Real.norm_of_nonneg hnn]
    _≤∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
          ‖a' m‖*‖a' n‖*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))):=by
        rw[hexpand]
        refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun m _=>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_))
        refine le_of_eq ?_
        rw[norm_mul,norm_mul,Complex.norm_conj]
        congr 1
        rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
            Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
            Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    _≤∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
          ((‖a' m‖ ^2+‖a' n‖ ^2)/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))):=by
        refine Finset.sum_le_sum fun m _=> Finset.sum_le_sum fun n _=> ?_
        have hamgm:‖a' m‖*‖a' n‖≤ (‖a' m‖ ^2+‖a' n‖ ^2)/2:=by
          nlinarith[sq_nonneg (‖a' m‖ -‖a' n‖)]
        exact mul_le_mul_of_nonneg_right hamgm (by positivity)
    _=2*T*Real.pi*∑m∈Finset.Icc 1 N,‖a' m‖ ^2*
          ∑n∈Finset.Icc 1 N,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)):=by
        have h1:∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
              ((‖a' m‖ ^2+‖a' n‖ ^2)/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)))=
            (∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
              (‖a' m‖ ^2/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))))+
            (∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
              (‖a' n‖ ^2/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)))):=by
          rw[← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _=> ?_
          rw[← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _=> by ring
        rw[h1]
        have hsym:∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
              (‖a' n‖ ^2/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|)))=
            ∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
              (‖a' m‖ ^2/2)*(2*T*Real.pi*Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))):=by
          rw[Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _=> Finset.sum_congr rfl fun n _=> by
            rw[abs_sub_comm (Real.log (m:ℝ))]
        rw[hsym,← two_mul,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _=> ?_
        rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _=> by ring
    _≤ 2*T*Real.pi*∑m∈Finset.Icc 1 N,‖a' m‖ ^2*(2+4*(m:ℝ)/T):=by
        gcongr with m hm
        exact sum_exp_log_dist_le N m (Finset.mem_Icc.mp hm).1 T hT
 have hpi_le:Real.pi≤ 4:=Real.pi_lt_four.le
 calc ∫ t in Set.Icc (-T) T,‖P t‖ ^2
     ≤ (5/4:ℝ)*(2*T*Real.pi*∑m∈Finset.Icc 1 N,‖a' m‖ ^2*(2+4*(m:ℝ)/T)):=
       hmaj.trans (mul_le_mul_of_nonneg_left hnorm_eval (by norm_num))
   _=(5/2*Real.pi)*∑m∈Finset.Icc 1 N,(2*T+4*(m:ℝ))*‖a m‖ ^2:=by
       rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
       refine Finset.sum_congr rfl fun m _=> ?_
       rw[ha'_norm m];field_simp[hT_pos.ne'];try ring
   _≤ 80*∑m∈Finset.Icc 1 N,(T+(m:ℝ))*‖a m‖ ^2:=by
       rw[Finset.mul_sum,Finset.mul_sum]
       refine Finset.sum_le_sum fun m _=> ?_
       have h1:5/2*Real.pi*(2*T+4*(m:ℝ))≤ 80*(T+(m:ℝ)):=by
         have:0≤ (m:ℝ):=Nat.cast_nonneg m
         nlinarith[Real.pi_pos]
       have h2:=mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a m‖)
       linarith[show 5/2*Real.pi*((2*T+4*(m:ℝ))*‖a m‖ ^2)=
           5/2*Real.pi*(2*T+4*(m:ℝ))*‖a m‖ ^2 by ring,
         show 80*((T+(m:ℝ))*‖a m‖ ^2)=80*(T+(m:ℝ))*‖a m‖ ^2 by ring]
private lemma poisson_dirichlet_bound
  (α T B:ℝ) (hα:0< α) (hT:1≤ T) (hB:0≤ B)
  (a:ℕ → ℂ) (ha0:a 0=0)
  (hsum:Summable (fun n:ℕ=> ‖a n‖/(n:ℝ)))
  (hbd:∀u:ℝ,|u| ≤ T →
   ‖∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))‖≤ B)
  (y:ℝ) (hy:|y| ≤ T/2):
  ‖∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖≤
   B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
 have hpi_pos:0< Real.pi:=Real.pi_pos
 have hT_pos:0< T:=by linarith
 have hpoiss_n:∀n:ℕ,1≤ n →
   ((n:ℝ):ℂ) ^(-(α:ℂ))=
    ((Real.pi:ℂ)⁻¹)*∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*((n:ℝ):ℂ) ^(-(Complex.I*ξ)):=by
  intro n hn
  have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
  have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn)
  have h1:=cauchy_integral_scaled α (-(Real.log (n:ℝ))) hα
  rw[abs_neg,abs_of_nonneg hlog_nn]at h1
  have hlhs:((n:ℝ):ℂ) ^(-(α:ℂ))=((Real.exp (-(α*Real.log (n:ℝ))):ℝ):ℂ):=by
   rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
     ← Complex.ofReal_log hn_pos.le,Complex.ofReal_exp]
   congr 1;push_cast;ring
  have hrhs_eq:∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*((n:ℝ):ℂ) ^(-(Complex.I*ξ))=
    (α:ℂ)⁻¹*∫ ξ:ℝ,Complex.exp (↑(ξ*-(Real.log (n:ℝ)))*I)*((1+(ξ/α) ^2:ℝ):ℂ)⁻¹:=by
   rw[← integral_const_mul]
   refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
   have hcp:((n:ℝ):ℂ) ^(-(Complex.I*ξ))=Complex.exp (↑(ξ*-(Real.log (n:ℝ)))*I):=by
    rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
      ← Complex.ofReal_log hn_pos.le]
    congr 1;push_cast;ring
   have hker:((α/(α ^2+ξ ^2):ℝ):ℂ)=(α:ℂ)⁻¹*((1+(ξ/α) ^2:ℝ):ℂ)⁻¹:=by
    have h1':α/(α ^2+ξ ^2)=α⁻¹*(1+(ξ/α) ^2)⁻¹:=by
     field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)];try ring
    rw[h1'];push_cast;ring
   dsimp only
   rw[hcp,hker];ring
  rw[hlhs,hrhs_eq,h1]
  have hpi_ne:(Real.pi:ℂ)≠0:=by exact_mod_cast hpi_pos.ne'
  have hα_ne:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
  field_simp[hpi_ne,hα_ne];try ring
 have hK_int:Integrable (fun ξ:ℝ=> α/(α ^2+ξ ^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  refine(h.const_mul (α⁻¹)).congr (Filter.Eventually.of_forall fun ξ=> ?_)
  have:α⁻¹*(1+(α⁻¹*ξ) ^2)⁻¹=α/(α ^2+ξ ^2):=by
   field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)];try ring
  exact this
 have hK_cont:Continuous (fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)):=
  Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun ξ=> by positivity))
 have hK_val:∫ ξ:ℝ,α/(α ^2+ξ ^2)=Real.pi:=by
  have h1:=cauchy_integral_scaled α 0 hα
  simp only[mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,abs_zero,
   neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one]at h1
  have h2:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=(α:ℂ)⁻¹*∫ ξ:ℝ,((1+(ξ/α) ^2:ℝ):ℂ)⁻¹:=by
   have hof:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ):=
    (integral_ofReal (f:=fun ξ:ℝ=> α/(α ^2+ξ ^2))).symm
   rw[hof,← integral_const_mul]
   refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
   dsimp only
   have:α/(α ^2+ξ ^2)=α⁻¹*(1+(ξ/α) ^2)⁻¹:=by
    field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)];try ring
   rw[this];push_cast;ring
  rw[h1]at h2
  have hα_ne:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
  have h3:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=(Real.pi:ℂ):=by
   rw[h2];field_simp[hα_ne];try ring
  exact_mod_cast h3
 have hcpow_norm:∀n:ℕ,1≤ n →∀u:ℝ,‖((n:ℝ):ℂ) ^(-(1+Complex.I*u))‖=1/(n:ℝ):=by
  intro n hn u
  have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
  rw[Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp only[Complex.neg_re,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,
   zero_mul,Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,add_zero,Real.rpow_neg_one,one_div]
 have hswap:∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))=
   ((Real.pi:ℂ)⁻¹)*∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*
    (∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by
  have hterm_eq:∀n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))=
    ((Real.pi:ℂ)⁻¹)*∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*
     (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by
   intro n
   by_cases hn:n=0
   ·subst hn;simp[ha0]
   ·have hn1:1≤ n:=by omega
    have hn_ne:((n:ℝ):ℂ)≠0:=by exact_mod_cast (by positivity:(n:ℝ)≠0)
    have hsplit:((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))=
      ((n:ℝ):ℂ) ^(-(1+Complex.I*y))*((n:ℝ):ℂ) ^(-(α:ℂ)):=by
     rw[← Complex.cpow_add _ _ hn_ne];congr 1;ring
    rw[hsplit,hpoiss_n n hn1]
    have hmul_in:a n*(((n:ℝ):ℂ) ^(-(1+Complex.I*y))*
      ((Real.pi:ℂ)⁻¹*∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*((n:ℝ):ℂ) ^(-(Complex.I*ξ))))=
      (Real.pi:ℂ)⁻¹*∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*
       (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by
     rw[← mul_assoc,← mul_assoc,mul_comm (a n*_) (Real.pi:ℂ)⁻¹,mul_assoc,← integral_const_mul]
     congr 1;refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
     have hcp2:((n:ℝ):ℂ) ^(-(1+Complex.I*y))*((n:ℝ):ℂ) ^(-(Complex.I*ξ))=
       ((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))):=by
      rw[← Complex.cpow_add _ _ hn_ne];congr 1;push_cast;ring
     calc(a n*((n:ℝ):ℂ) ^(-(1+Complex.I*y)))*
             (((α/(α ^2+ξ ^2):ℝ):ℂ)*((n:ℝ):ℂ) ^(-(Complex.I*ξ)))
         =((α/(α ^2+ξ ^2):ℝ):ℂ)*
             (a n*(((n:ℝ):ℂ) ^(-(1+Complex.I*y))*((n:ℝ):ℂ) ^(-(Complex.I*ξ)))):=by ring
       _=((α/(α ^2+ξ ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by rw[hcp2]
    exact hmul_in
  simp_rw[hterm_eq,tsum_mul_left]
  congr 1
  rw[← integral_tsum]
  ·refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
   dsimp only;rw[tsum_mul_left]
  ·intro n
   by_cases hn:n=0
   ·subst hn;simp[ha0];exact aestronglyMeasurable_const
   ·have hn1:1≤ n:=by omega
    have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
    refine(hK_int.mul_const (‖a n‖/(n:ℝ))).aestronglyMeasurable |> fun _=> ?_
    have hcont:Continuous (fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*
      (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))):=by
     have hc2:Continuous (fun ξ:ℝ=> ((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by
      have heq:(fun ξ:ℝ=> ((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))=
        fun ξ:ℝ=> Complex.exp (Complex.log ((n:ℝ):ℂ)*(-(1+Complex.I*((y:ℂ)+(ξ:ℂ))))):=by
       funext ξ;exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne') _
      rw[heq];fun_prop
     exact(hK_cont.mul (continuous_const.mul hc2))
    exact hcont.aestronglyMeasurable
  ·
   have hle:∀n:ℕ,∫⁻ ξ:ℝ,‖((α/(α ^2+ξ ^2):ℝ):ℂ)*
      (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))‖ₑ≤
     ENNReal.ofReal (Real.pi*(‖a n‖/(n:ℝ))):=by
    intro n
    by_cases hn:n=0
    ·subst hn;simp[ha0]
    ·have hn1:1≤ n:=by omega
     have heq:∀ξ:ℝ,‖((α/(α ^2+ξ ^2):ℝ):ℂ)*
        (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))‖=
       (α/(α ^2+ξ ^2))*(‖a n‖/(n:ℝ)):=fun ξ=> by
      rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        ← Complex.ofReal_add,hcpow_norm n hn1]
      ring
     simp_rw[← ofReal_norm_eq_enorm,heq]
     rw[← ofReal_integral_eq_lintegral_ofReal (hK_int.mul_const _) (Filter.Eventually.of_forall fun _=> by positivity),
       integral_mul_const,hK_val]
   refine ne_of_lt ((ENNReal.tsum_le_tsum hle).trans_lt ?_)
   rw[← ENNReal.ofReal_tsum_of_nonneg (fun n=> by positivity) (hsum.mul_left Real.pi)]
   exact ENNReal.ofReal_lt_top
 rw[hswap,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hpi_pos.le]
 set F1:ℝ → ℂ:=fun u=>∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))
 have hF1_bd_all:∀u:ℝ,‖F1 u‖≤∑' n:ℕ,‖a n‖/(n:ℝ):=fun u=> by
  refine(norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun n=> ?_))
  ·refine hsum.of_nonneg_of_le (fun _=> norm_nonneg _) fun n=> ?_
   by_cases hn:n=0
   ·subst hn;simp[ha0]
   ·rw[norm_mul,hcpow_norm n (by omega)];ring_nf;rfl
  ·by_cases hn:n=0
   ·subst hn;simp[ha0]
   ·rw[norm_mul,hcpow_norm n (by omega)];ring
 have hF1_int:Integrable (fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)):=by
  have hcont_F1:Continuous F1:=by
   refine continuous_tsum (fun n=> ?_) hsum fun n u=> ?_
   ·by_cases hn:n=0
    ·subst hn;simp[ha0];exact continuous_const
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
     have heq:(fun u:ℝ=> a n*((n:ℝ):ℂ) ^(-(1+Complex.I*u)))=
       fun u:ℝ=> a n*Complex.exp (Complex.log ((n:ℝ):ℂ)*(-(1+Complex.I*(u:ℂ)))):=by
      funext u;rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne')]
     rw[heq];fun_prop
   ·by_cases hn:n=0
    ·subst hn;simp[ha0]
    ·rw[norm_mul,hcpow_norm n (by omega)];ring_nf;rfl
  refine(hK_int.mul_const (∑' n:ℕ,‖a n‖/(n:ℝ))).mono' ?_ (Filter.Eventually.of_forall fun ξ=> ?_)
  ·exact(hK_cont.mul
    (hcont_F1.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   exact mul_le_mul_of_nonneg_left (hF1_bd_all (y+ξ)) (by positivity)
 set S_in:=Set.Icc (-(T/2)) (T/2)
 have hSin_meas:MeasurableSet S_in:=measurableSet_Icc
 have hsplit_int:∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)=
   (∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ))+
   (∫ ξ in S_inᶜ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)):=
  (integral_add_compl hSin_meas hF1_int).symm
 have heq_F1:(fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*
    (∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*((y:ℂ)+(ξ:ℂ))))))=
   fun ξ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ):=by
  funext ξ;simp only[F1,Complex.ofReal_add]
 rw[heq_F1,hsplit_int]
 have hin_le:‖∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖≤ Real.pi*B:=by
  calc ‖∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖
      ≤ ∫ ξ in S_in,‖((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖:=norm_integral_le_integral_norm _
    _≤ ∫ ξ in S_in,(α/(α ^2+ξ ^2))*B:=by
        refine setIntegral_mono_on hF1_int.norm.integrableOn (hK_int.mul_const B).integrableOn hSin_meas fun ξ hξ=> ?_
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        have hsum_abs:|y+ξ| ≤ T:=(abs_add_le y ξ).trans (by linarith[abs_le.2 (Set.mem_Icc.1 hξ)])
        exact mul_le_mul_of_nonneg_left (hbd (y+ξ) hsum_abs) (by positivity)
    _≤ ∫ ξ:ℝ,(α/(α ^2+ξ ^2))*B:=
        setIntegral_le_integral (hK_int.mul_const B) (Filter.Eventually.of_forall fun _=> by positivity)
    _=Real.pi*B:=by rw[integral_mul_const,hK_val]
 have hout_le:‖∫ ξ in S_inᶜ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖≤
   (4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
  have hK_tail:∫ ξ in S_inᶜ,α/(α ^2+ξ ^2)≤ 4*α/T:=by
   have hcompl:S_inᶜ=Iio (-(T/2))∪Ioi (T/2):=by
    ext ξ;simp only[S_in,Set.mem_compl_iff,Set.mem_Icc,Set.mem_union,Set.mem_Iio,Set.mem_Ioi]
    constructor
    ·intro h;by_cases h1:ξ< -(T/2)
     ·exact Or.inl h1
     ·exact Or.inr (lt_of_not_ge fun h2=> h ⟨not_lt.1 h1,h2⟩)
    ·rintro (h | h) ⟨h1,h2⟩<;> linarith
   have hdisj:Disjoint (Iio (-(T/2))) (Ioi (T/2)):=by
    rw[Set.disjoint_left];intro ξ h1 h2;linarith[mem_Iio.1 h1,mem_Ioi.1 h2]
   rw[hcompl,setIntegral_union hdisj measurableSet_Ioi hK_int.integrableOn hK_int.integrableOn]
   have hIoi:∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2)≤ 2*α/T:=by
    calc ∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2)
        ≤ ∫ ξ in Ioi (T/2),α*ξ ^(-2:ℝ):=by
          refine setIntegral_mono_on hK_int.integrableOn
            ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)< T/2)).const_mul α)
            measurableSet_Ioi fun ξ hξ=> ?_
          have hξ_pos:0< ξ:=lt_trans (by positivity) (Set.mem_Ioi.1 hξ)
          rw[show ξ ^(-2:ℝ)=(ξ ^2)⁻¹ by rw[Real.rpow_neg hξ_pos.le,Real.rpow_two],
              ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hα.le (sq_pos_of_pos hξ_pos) (by linarith[sq_nonneg α])
      _=2*α/T:=by
          rw[integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)< T/2)]
          norm_num;rw[Real.rpow_neg_one];field_simp[hT_pos.ne'];try ring
   have hIio:∫ ξ in Iio (-(T/2)),α/(α ^2+ξ ^2)=∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2):=by
    have hmp:=Measure.measurePreserving_neg (volume:Measure ℝ)
    have hpre:Neg.neg ⁻¹' Ioi (T/2)=Iio (-(T/2)):=by ext ξ;simp[lt_neg]
    have h1:=hmp.setIntegral_preimage_emb measurableEmbedding_neg (fun ξ:ℝ=> α/(α ^2+ξ ^2)) (Ioi (T/2))
    rw[hpre]at h1
    rw[← h1]
    refine setIntegral_congr_fun measurableSet_Iio fun ξ _=> by simp
   linarith[show 2*α/T+2*α/T=4*α/T by ring]
  calc ‖∫ ξ in S_inᶜ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖
      ≤ ∫ ξ in S_inᶜ,‖((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖:=norm_integral_le_integral_norm _
    _≤ ∫ ξ in S_inᶜ,(α/(α ^2+ξ ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
        refine setIntegral_mono_on hF1_int.norm.integrableOn
          (hK_int.mul_const _).integrableOn hSin_meas.compl fun ξ _=> ?_
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hF1_bd_all (y+ξ)) (by positivity)
    _=(∫ ξ in S_inᶜ,α/(α ^2+ξ ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=integral_mul_const _ _
    _≤ (4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=
        mul_le_mul_of_nonneg_right hK_tail (tsum_nonneg fun _=> by positivity)
 have hpi_ge2:2≤ Real.pi:=by linarith[Real.pi_gt_three]
 have htri:=(norm_add_le _ _).trans (add_le_add hin_le hout_le)
 calc Real.pi⁻¹*‖(∫ ξ in S_in,_)+(∫ ξ in S_inᶜ,_)‖
     ≤ Real.pi⁻¹*(Real.pi*B+(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ))):=
       mul_le_mul_of_nonneg_left htri (by positivity)
   _=B+(4/Real.pi)*(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by field_simp[hpi_pos.ne'];try ring
   _≤ B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
       have h4pi:4/Real.pi≤ 2:=by rw[div_le_iff₀ hpi_pos];linarith
       have hnn:0≤ (α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=
         mul_nonneg (by positivity) (tsum_nonneg fun _=> by positivity)
       have h1:=mul_le_mul_of_nonneg_right h4pi hnn
       linarith[show 2*((α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)))=(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)) by ring]
private lemma dirichlet_plancherel
  (σ C:ℝ) (hσ:1< σ) (hC:0≤ C)
  (a:ℕ → ℂ) (ha0:a 0=0)
  (ha_bd:∀n:ℕ,1≤ n → ‖a n‖≤ C*(1+Real.log (n:ℝ))):
  Integrable (fun y:ℝ=>
   ‖(∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(σ+Complex.I*y)))/(σ+Complex.I*y)‖ ^2)∧
  ∫ u in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n‖ ^2*Real.exp (-2*σ*u)=
   (1/(2*Real.pi))*∫ y:ℝ,
    ‖(∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(σ+Complex.I*y)))/(σ+Complex.I*y)‖ ^2:=by
 have hσ_pos:0< σ:=by linarith
 have hδ_pos:0< σ -1:=by linarith
 let φ:ℝ → ℂ:=fun u=>
  if 0≤ u then (∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n)*Complex.exp (-(σ:ℂ)*u) else 0
 have hφ_norm:∀u:ℝ,0≤ u → ‖φ u‖≤ C*(1+u)*Real.exp (-(σ -1)*u):=by
  intro u hu
  simp only[φ,if_pos hu,norm_mul]
  have hexp_norm:‖Complex.exp (-(σ:ℂ)*u)‖=Real.exp (-σ*u):=by
   rw[Complex.norm_exp];simp[mul_comm]
  rw[hexp_norm]
  have hsum_bd:‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n‖≤ C*(1+u)*Real.exp u:=by
   calc ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n‖
       ≤∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,‖a n‖:=norm_sum_le _ _
     _≤∑_n∈Finset.Icc 1 ⌊Real.exp u⌋₊,(C*(1+u)):=by
         refine Finset.sum_le_sum fun n hn=> ?_
         have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
         have hn_le:(n:ℝ)≤ Real.exp u:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos u).le)
         have hlog_le:Real.log (n:ℝ)≤ u:=by
           have:=Real.log_le_log (by positivity) hn_le
           rwa[Real.log_exp]at this
         exact(ha_bd n hn1).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
     _=(⌊Real.exp u⌋₊:ℝ)*(C*(1+u)):=by rw[Finset.sum_const,nsmul_eq_mul];simp
     _≤ Real.exp u*(C*(1+u)):=by
         gcongr;exact Nat.floor_le (Real.exp_pos u).le
     _=C*(1+u)*Real.exp u:=by ring
  calc ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n‖*Real.exp (-σ*u)
      ≤ (C*(1+u)*Real.exp u)*Real.exp (-σ*u):=by gcongr
    _=C*(1+u)*Real.exp (-(σ -1)*u):=by
        rw[mul_assoc,← Real.exp_add];congr 2;ring
 have hpoly_exp:∀(δ u:ℝ),0< δ → 0≤ u → (1+u)*Real.exp (-δ*u)≤ (1+2/δ)*Real.exp (-(δ/2)*u):=by
  intro δ u hδ hu
  have h1:(δ/2)*u≤ Real.exp ((δ/2)*u):=by linarith[Real.add_one_le_exp ((δ/2)*u)]
  have h2:u*Real.exp (-(δ/2)*u)≤ 2/δ:=by
   rw[show-(δ/2)*u=-((δ/2)*u) by ring,Real.exp_neg,← div_eq_mul_inv,
     div_le_iff₀ (Real.exp_pos _)]
   have:(2/δ)*((δ/2)*u)=u:=by field_simp[hδ.ne']
   have h2δ:0< 2/δ:=by positivity
   nlinarith
  have h3:(1+u)*Real.exp (-(δ/2)*u)≤ 1+2/δ:=by
   have:Real.exp (-(δ/2)*u)≤ 1:=Real.exp_le_one_iff.2 (by nlinarith)
   linarith
  have hsplit:Real.exp (-δ*u)=Real.exp (-(δ/2)*u)*Real.exp (-(δ/2)*u):=by
   rw[← Real.exp_add];congr 1;ring
  rw[hsplit,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
 have hφ_meas:Measurable φ:=by
  have h1:Measurable (fun u:ℝ=>∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n):=
   ((measurable_of_countable (fun k:ℕ=>∑n∈Finset.Icc 1 k,a n)).comp Nat.measurable_floor).comp Real.measurable_exp
  exact Measurable.ite measurableSet_Ici (h1.mul (by fun_prop)) measurable_const
 have hφ1:Integrable φ:=by
  have hdom':Integrable (fun u:ℝ=> Set.indicator (Ici 0) (fun u=> C*(1+2/(σ -1))*Real.exp (-((σ -1)/2)*u)) u):=by
   rw[integrable_indicator_iff measurableSet_Ici]
   exact((integrableOn_exp_mul_Ioi (a:=-((σ -1)/2)) (by linarith) 0).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _
  refine hdom'.mono' hφ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun u=> ?_)
  by_cases hu:0≤ u
  ·simp only[Set.indicator_of_mem (Set.mem_Ici.2 hu)]
   calc ‖φ u‖≤ C*(1+u)*Real.exp (-(σ -1)*u):=hφ_norm u hu
     _=C*((1+u)*Real.exp (-(σ -1)*u)):=by ring
     _≤ C*((1+2/(σ -1))*Real.exp (-((σ -1)/2)*u)):=
         mul_le_mul_of_nonneg_left (hpoly_exp (σ -1) u hδ_pos hu) hC
     _=C*(1+2/(σ -1))*Real.exp (-((σ -1)/2)*u):=by ring
  ·simp[φ,hu]
 have hφ_bd:∃M:ℝ,∀u:ℝ,‖φ u‖≤ M:=by
  refine⟨C*(1+2/(σ -1)),fun u=> ?_⟩
  by_cases hu:0≤ u
  · calc ‖φ u‖≤ C*(1+u)*Real.exp (-(σ -1)*u):=hφ_norm u hu
      _=C*((1+u)*Real.exp (-(σ -1)*u)):=by ring
      _≤ C*((1+2/(σ -1))*Real.exp (-((σ -1)/2)*u)):=
          mul_le_mul_of_nonneg_left (hpoly_exp (σ -1) u hδ_pos hu) hC
      _≤ C*((1+2/(σ -1))*1):=by
          gcongr;exact Real.exp_le_one_iff.2 (by nlinarith)
      _=C*(1+2/(σ -1)):=by ring
  ·simp only[φ,if_neg hu,norm_zero];positivity
 have hφ2:Integrable (fun u:ℝ=> ‖φ u‖ ^2):=by
  rcases hφ_bd with⟨M,hM⟩
  refine(hφ1.norm.const_mul M).mono' (hφ_meas.norm.pow_const 2).aestronglyMeasurable
   (Filter.Eventually.of_forall fun u=> ?_)
  rw[Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _)
 have hφ_cont:∀ᵐ u:ℝ,ContinuousAt φ u:=by
  have hcount:(Set.range (fun n:ℕ=> Real.log (n:ℝ))∪{0}).Countable:=
   (Set.countable_range _).union (Set.countable_singleton 0)
  have hmeas0:volume (Set.range (fun n:ℕ=> Real.log (n:ℝ))∪{0})=0:=
   hcount.measure_zero volume
  rw[ae_iff]
  refine measure_mono_null (fun u hu=> ?_) hmeas0
  by_contra hnot
  simp only[Set.mem_union,Set.mem_range,Set.mem_singleton_iff,not_or,not_exists]at hnot
  apply hu
  by_cases hu0:u< 0
  ·have hev:φ=ᶠ[nhds u] fun _=> 0:=by
    filter_upwards [Iio_mem_nhds hu0] with v hv
    have hnotv:¬(0:ℝ)≤ v:=not_le.2 (Set.mem_Iio.1 hv)
    simp[φ,hnotv]
   exact continuousAt_const.congr hev.symm
  ·have hu_pos:0< u:=lt_of_le_of_ne (not_lt.1 hu0) (Ne.symm hnot.2)
   set k:=⌊Real.exp u⌋₊ with hk_def
   have hk_lt:(k:ℝ)< Real.exp u:=by
    refine lt_of_le_of_ne (Nat.floor_le (Real.exp_pos u).le) ?_
    intro heq
    apply hnot.1 k
    rw[heq,Real.log_exp]
   have hk1_gt:Real.exp u< (k:ℝ)+1:=Nat.lt_floor_add_one _
   have hev:φ=ᶠ[nhds u] fun v=> (∑n∈Finset.Icc 1 k,a n)*Complex.exp (-(σ:ℂ)*v):=by
    have hopen:Set.Ioo (Real.log (k:ℝ)) (Real.log ((k:ℝ)+1))∩Set.Ioi 0∈nhds u:=by
     refine Filter.inter_mem (Ioo_mem_nhds ?_ ?_) (Ioi_mem_nhds hu_pos)
     ·by_cases hk0:k=0
      ·rw[hk0];simp[hu_pos]
      ·exact(Real.log_lt_iff_lt_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0))).2 hk_lt
     ·exact(Real.lt_log_iff_exp_lt (by positivity)).2 hk1_gt
    filter_upwards [hopen] with v ⟨⟨hv1,hv2⟩,hv0⟩
    have hfl_v:⌊Real.exp v⌋₊=k:=by
     rw[Nat.floor_eq_iff (Real.exp_pos v).le]
     constructor
     ·by_cases hk0:k=0
      ·rw[hk0];simp[(Real.exp_pos v).le]
      ·exact((Real.log_lt_iff_lt_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0))).1 hv1).le
     ·exact(Real.lt_log_iff_exp_lt (by positivity)).1 hv2
    simp only[φ,if_pos (Set.mem_Ioi.1 hv0).le,hfl_v]
   exact(continuousAt_const.mul (by fun_prop)).congr hev.symm
 have hF_eval:∀w:ℝ,𝓕 φ w=
   (∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(σ+Complex.I*(2*Real.pi*w))))/
    (σ+Complex.I*(2*Real.pi*w)):=by
  intro w
  rw[Real.fourier_real_eq_integral_exp_smul]
  set s:ℂ:=σ+Complex.I*(2*Real.pi*w) with hs_def
  have hs_re:0< s.re:=by simp[hs_def,hσ_pos]
  have hs_ne:s≠0:=fun h=> by have:=congrArg Complex.re h;simp[hs_def]at this;linarith
  let term:ℕ → ℝ → ℂ:=fun n u=>
   if 1≤ n∧Real.log (n:ℝ)≤ u then a n*Complex.exp (-s*u) else 0
  have hpt:∀u:ℝ,Complex.exp (↑(-2*Real.pi*u*w)*I)• φ u=∑' n:ℕ,term n u:=by
   intro u
   by_cases hu:0≤ u
   ·simp only[φ,if_pos hu,smul_eq_mul]
    have hfin:∑' n:ℕ,term n u=∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n*Complex.exp (-s*u):=by
     rw[tsum_eq_sum (s:=Finset.Icc 1 ⌊Real.exp u⌋₊)]
     ·refine Finset.sum_congr rfl fun n hn=> ?_
      have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
      have hle:Real.log (n:ℝ)≤ u:=by
       have h1:(n:ℝ)≤ Real.exp u:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos u).le)
       have:=Real.log_le_log (by positivity) h1
       rwa[Real.log_exp]at this
      simp[term,hn1,hle]
     ·intro n hn
      simp only[Finset.mem_Icc,not_and_or,not_le]at hn
      rcases hn with hn0|hgt
      ·simp[term,show¬1≤ n by omega]
      ·have hgt_r:Real.exp u< (n:ℝ):=by
        have h1:(⌊Real.exp u⌋₊:ℝ)+1≤ (n:ℝ):=by exact_mod_cast hgt
        linarith[Nat.lt_floor_add_one (Real.exp u)]
       have hlog_gt:u< Real.log (n:ℝ):=by
        have:=Real.log_lt_log (Real.exp_pos u) hgt_r
        rwa[Real.log_exp]at this
       simp[term,not_le.2 hlog_gt]
    rw[hfin,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _=> ?_
    have hexp:Complex.exp (↑(-2*Real.pi*u*w)*I)*Complex.exp (-(σ:ℂ)*u)=
      Complex.exp (-s*u):=by
     rw[← Complex.exp_add];congr 1;simp only[hs_def];push_cast;ring
    calc Complex.exp (↑(-2*Real.pi*u*w)*I)*(a n*Complex.exp (-(σ:ℂ)*u))
        =a n*(Complex.exp (↑(-2*Real.pi*u*w)*I)*Complex.exp (-(σ:ℂ)*u)):=by ring
      _=a n*Complex.exp (-s*u):=by rw[hexp]
   ·simp only[φ,if_neg hu,smul_zero]
    have h0:∀n:ℕ,term n u=0:=fun n=> by
     by_cases hn1:1≤ n
     ·have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1:(1:ℝ)≤ (n:ℝ))
      simp[term,show¬Real.log (n:ℝ)≤ u by linarith]
     ·simp[term,hn1]
    simp[h0]
  simp_rw[hpt]
  have hterm_int:∀n:ℕ,∫ u:ℝ,term n u=a n*((n:ℝ):ℂ) ^(-s)/s:=by
   intro n
   by_cases hn1:1≤ n
   ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
    have heq:term n=Set.indicator (Ici (Real.log (n:ℝ))) (fun u=> a n*Complex.exp (-s*u)):=by
     funext u;simp only[term,Set.indicator,Set.mem_Ici,hn1,true_and]
    rw[heq,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_const_mul,integral_exp_mul_complex_Ioi (a:=-s) (by simp[hs_re]) (Real.log (n:ℝ))]
    have hcp:((n:ℝ):ℂ) ^(-s)=Complex.exp (-s*Real.log (n:ℝ)):=by
     rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
       ← Complex.ofReal_log hn_pos.le,mul_comm]
    rw[hcp];field_simp[hs_ne]
   ·have hn0:n=0:=by omega
    subst hn0;simp[term,ha0]
  have hsum_norm:Summable (fun n:ℕ=> ‖a n‖*(n:ℝ) ^(-σ)/σ):=by
   have hsumm_p:Summable (fun n:ℕ=> (n:ℝ) ^(-(1+(σ -1)/2))):=by
    have h:=(Real.summable_nat_rpow_inv (p:=1+(σ -1)/2)).2 (by linarith)
    simpa[Real.rpow_neg (Nat.cast_nonneg _)] using h
   refine(hsumm_p.mul_left (C*(1+2/(σ -1))/σ)).of_nonneg_of_le (fun _=> by positivity) fun n=> ?_
   by_cases hn1:1≤ n
   ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
    have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1:(1:ℝ)≤ (n:ℝ))
    have h1:=hpoly_exp (σ -1) (Real.log (n:ℝ)) hδ_pos hlog_nn
    have hrpow1:(n:ℝ) ^(-(σ -1))=Real.exp (-(σ -1)*Real.log (n:ℝ)):=by
     rw[Real.rpow_def_of_pos hn_pos];congr 1;ring
    have hrpow2:(n:ℝ) ^(-((σ -1)/2))=Real.exp (-((σ -1)/2)*Real.log (n:ℝ)):=by
     rw[Real.rpow_def_of_pos hn_pos];congr 1;ring
    have hmul1:(n:ℝ) ^(-σ)=(n:ℝ) ^(-1:ℝ)*(n:ℝ) ^(-(σ -1)):=by
     rw[← Real.rpow_add hn_pos];congr 1;ring
    have hmul2:(n:ℝ) ^(-(1+(σ -1)/2))=(n:ℝ) ^(-1:ℝ)*(n:ℝ) ^(-((σ -1)/2)):=by
     rw[← Real.rpow_add hn_pos];congr 1;ring
    rw[hmul1,hmul2,hrpow1,hrpow2]
    have h2:=mul_le_mul_of_nonneg_right (ha_bd n hn1) (by positivity:0≤ (n:ℝ) ^(-1:ℝ)*Real.exp (-(σ -1)*Real.log (n:ℝ)))
    have h3:C*(1+Real.log (n:ℝ))*((n:ℝ) ^(-1:ℝ)*Real.exp (-(σ -1)*Real.log (n:ℝ)))≤
      C*(1+2/(σ -1))*((n:ℝ) ^(-1:ℝ)*Real.exp (-((σ -1)/2)*Real.log (n:ℝ))):=by
     have:=mul_le_mul_of_nonneg_left h1 (by positivity:0≤ C*(n:ℝ) ^(-1:ℝ))
     calc C*(1+Real.log (n:ℝ))*((n:ℝ) ^(-1:ℝ)*Real.exp (-(σ -1)*Real.log (n:ℝ)))
         =C*(n:ℝ) ^(-1:ℝ)*((1+Real.log (n:ℝ))*Real.exp (-(σ -1)*Real.log (n:ℝ))):=by ring
       _≤ C*(n:ℝ) ^(-1:ℝ)*((1+2/(σ -1))*Real.exp (-((σ -1)/2)*Real.log (n:ℝ))):=this
       _=C*(1+2/(σ -1))*((n:ℝ) ^(-1:ℝ)*Real.exp (-((σ -1)/2)*Real.log (n:ℝ))):=by ring
    exact div_le_div_of_nonneg_right (h2.trans h3) hσ_pos.le |> fun h=> by
     linarith[show C*(1+2/(σ -1))/σ*((n:ℝ) ^(-1:ℝ)*Real.exp (-((σ -1)/2)*Real.log (n:ℝ)))=
      C*(1+2/(σ -1))*((n:ℝ) ^(-1:ℝ)*Real.exp (-((σ -1)/2)*Real.log (n:ℝ)))/σ by ring]
   ·have hn0:n=0:=by omega
    subst hn0;simp[ha0];positivity
  rw[integral_tsum]
  ·simp_rw[hterm_int,tsum_div_const]
  ·intro n
   by_cases hn1:1≤ n
   ·have heq:term n=Set.indicator (Ici (Real.log (n:ℝ))) (fun u=> a n*Complex.exp (-s*u)):=by
     funext u;simp only[term,Set.indicator,Set.mem_Ici,hn1,true_and]
    rw[heq];exact((by fun_prop:Continuous fun u:ℝ=> a n*Complex.exp (-s*u)).aestronglyMeasurable).indicator measurableSet_Ici
   ·have hn0:n=0:=by omega
    subst hn0;simp[term];exact aestronglyMeasurable_const
  ·have hle:∀n:ℕ,∫⁻ u:ℝ,‖term n u‖ₑ≤ ENNReal.ofReal (‖a n‖*(n:ℝ) ^(-σ)/σ):=by
    intro n
    by_cases hn1:1≤ n
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
     have heq:∀u:ℝ,‖term n u‖=
       Set.indicator (Ici (Real.log (n:ℝ))) (fun u=> ‖a n‖*Real.exp (-σ*u)) u:=fun u=> by
      by_cases hle':Real.log (n:ℝ)≤ u
      ·simp only[term,hn1,hle',and_self,if_true,Set.indicator_of_mem (Set.mem_Ici.2 hle'),
        norm_mul,Complex.norm_exp]
       have hre:(-s*(u:ℂ)).re=-σ*u:=by simp[hs_def];try ring
       rw[hre]
      ·simp[term,hn1,hle']
     simp_rw[← ofReal_norm_eq_enorm,heq]
     have hint_n:Integrable (Set.indicator (Ici (Real.log (n:ℝ))) (fun u=> ‖a n‖*Real.exp (-σ*u))):=by
      rw[integrable_indicator_iff measurableSet_Ici]
      exact((integrableOn_exp_mul_Ioi (a:=-σ) (by linarith) (Real.log (n:ℝ))).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _
     rw[← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall fun u=> by
        by_cases h:u∈Ici (Real.log (n:ℝ))<;> simp[Set.indicator,h];try positivity),
       integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
       integral_exp_mul_Ioi (a:=-σ) (by linarith) (Real.log (n:ℝ))]
     have hrp:Real.exp (-σ*Real.log (n:ℝ))=(n:ℝ) ^(-σ):=by
      rw[Real.rpow_def_of_pos hn_pos];congr 1;ring
     rw[hrp];refine ENNReal.ofReal_le_ofReal (le_of_eq ?_);field_simp[hσ_pos.ne']
    ·have hn0:n=0:=by omega
     subst hn0;simp[term,ha0]
   refine ne_of_lt ((ENNReal.tsum_le_tsum hle).trans_lt ?_)
   rw[← ENNReal.ofReal_tsum_of_nonneg (fun _=> by positivity) hsum_norm]
   exact ENNReal.ofReal_lt_top
 have hup:=plancherel_upper φ hφ1 hφ2
 have hlo:=plancherel_lower φ hφ1 hφ2 hφ_bd hφ_cont
 have heq_w:∫ u:ℝ,‖φ u‖ ^2=∫ w:ℝ,‖𝓕 φ w‖ ^2:=le_antisymm hlo hup.2
 have hlhs_eq:∫ u:ℝ,‖φ u‖ ^2=
   ∫ u in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n‖ ^2*Real.exp (-2*σ*u):=by
  have hsplit:∫ u:ℝ,‖φ u‖ ^2=(∫ u in Ioi (0:ℝ),‖φ u‖ ^2)+(∫ u in (Ioi (0:ℝ))ᶜ,‖φ u‖ ^2):=
   (integral_add_compl measurableSet_Ioi hφ2).symm
  have hzero:∫ u in (Ioi (0:ℝ))ᶜ,‖φ u‖ ^2=0:=by
   rw[compl_Ioi,integral_Iic_eq_integral_Iio]
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=> ?_
   have hnot:¬(0:ℝ)≤ u:=not_le.2 (Set.mem_Iio.1 hu)
   simp[φ,hnot]
  rw[hsplit,hzero,add_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu=> ?_
  have hu_pos:0< u:=hu
  simp only[φ,if_pos hu_pos.le,norm_mul,mul_pow,Complex.norm_exp]
  have hre:(-(σ:ℂ)*u).re=-σ*u:=by simp
  rw[hre,← Real.exp_nat_mul];congr 2;push_cast;ring
 set G_y:ℝ → ℝ:=fun y=>
  ‖(∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(σ+Complex.I*y)))/(σ+Complex.I*y)‖ ^2
 have hG_comp:(fun w:ℝ=> ‖𝓕 φ w‖ ^2)=fun w=> G_y (2*Real.pi*w):=by
  funext w;simp only[G_y,hF_eval w];push_cast;rfl
 have hG_int:Integrable G_y:=by
  have h1:Integrable (fun w:ℝ=> G_y (2*Real.pi*w)):=hG_comp▸hup.1
  have h2pi_ne:(2*Real.pi:ℝ)≠0:=by positivity
  have h2:=h1.comp_mul_left' (inv_ne_zero h2pi_ne)
  exact h2.congr (Filter.Eventually.of_forall fun y=> by
   simp only[Function.comp_apply];congr 1;field_simp[h2pi_ne])
 have hG_eq:∫ w:ℝ,‖𝓕 φ w‖ ^2=(1/(2*Real.pi))*∫ y:ℝ,G_y y:=by
  rw[hG_comp,Measure.integral_comp_mul_left G_y (2*Real.pi),
    abs_of_pos (inv_pos.2 (by positivity:(0:ℝ)< 2*Real.pi)),smul_eq_mul,one_div]
 exact⟨hG_int,by linarith⟩
private lemma sum_log_prime_div_le_exact(N:ℕ) (hN:1≤ N):
  ∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)≤ Real.log (N:ℝ)+4:=by
 have hN_pos:(0:ℝ)< (N:ℝ):=by positivity
 have h1:∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)*((N/p:ℕ):ℝ)≤
   (N:ℝ)*Real.log (N:ℝ):=by
  have hlog_eq:∑n∈Finset.Icc 1 N,Real.log (n:ℝ)=
    ∑d∈Finset.Icc 1 N,Λ d*((N/d:ℕ):ℝ):=by
   have ha:∑n∈Finset.Icc 1 N,Real.log (n:ℝ)=
     ∑n∈Finset.Icc 1 N,∑d∈Finset.Icc 1 N,if d∣n then Λ d else 0:=by
    refine Finset.sum_congr rfl fun n hn=> ?_
    have hn_pos:0< n:=(Finset.mem_Icc.mp hn).1
    have hn_le:n≤ N:=(Finset.mem_Icc.mp hn).2
    rw[← ArithmeticFunction.vonMangoldt_sum,← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _=> rfl
    ext d;simp only[Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    exact⟨fun⟨hdn,_⟩=> ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos,(Nat.le_of_dvd hn_pos hdn).trans hn_le⟩,hdn⟩,
        fun⟨_,hdn⟩=> ⟨hdn,hn_pos.ne'⟩⟩
   rw[ha,Finset.sum_comm]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hd_pos:0< d:=(Finset.mem_Icc.mp hd).1
   rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
   congr 1;exact_mod_cast (by
    have hbij:((Finset.Icc 1 N).filter (fun n=> d∣n)).card=(Finset.Icc 1 (N/d)).card:=by
     refine Finset.card_bij (fun n _=> n/d) ?_ ?_ ?_
     ·intro n hn;simp only[Finset.mem_filter,Finset.mem_Icc]at hn ⊢
      exact⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd_pos,Nat.div_le_div_right hn.1.2⟩
     ·intro n₁ hn₁ n₂ hn₂ heq;simp only[Finset.mem_filter]at hn₁ hn₂
      rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq]
     ·intro m hm;simp only[Finset.mem_Icc]at hm
      refine⟨d*m,?_,Nat.mul_div_cancel_left m hd_pos⟩
      simp only[Finset.mem_filter,Finset.mem_Icc]
      exact⟨⟨Nat.mul_pos hd_pos hm.1,(Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩,dvd_mul_right d m⟩
    simpa using hbij:((Finset.Icc 1 N).filter (fun n=> d∣n)).card=N/d)
  calc∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)*((N/p:ℕ):ℝ)
      =∑p∈(Finset.Icc 1 N).filter Nat.Prime,Λ p*((N/p:ℕ):ℝ):=by
        refine Finset.sum_congr rfl fun p hp=> by
          rw[ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    _≤∑d∈Finset.Icc 1 N,Λ d*((N/d:ℕ):ℝ):=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _=> mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _=∑n∈Finset.Icc 1 N,Real.log (n:ℝ):=hlog_eq.symm
    _≤∑_n∈Finset.Icc 1 N,Real.log (N:ℝ):=
        Finset.sum_le_sum fun n hn=> Real.log_le_log (by have:=(Finset.mem_Icc.mp hn).1;positivity)
          (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
    _=(N:ℝ)*Real.log (N:ℝ):=by simp
 have h2:(N:ℝ)*∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)≤
   (∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)*((N/p:ℕ):ℝ))+
   (∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)):=by
  rw[Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp=> ?_
  have hp_pr:=(Finset.mem_filter.mp hp).2
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
  have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
  have hdiv:(N:ℝ)/(p:ℝ)≤ ((N/p:ℕ):ℝ)+1:=by
   rw[div_le_iff₀ hp_pos]
   have:=Nat.lt_div_mul_add (a:=N) hp_pr.pos
   have hcast:(N:ℝ)< ((N/p*p+p:ℕ):ℝ):=by exact_mod_cast this
   push_cast at hcast;linarith
  have hmul:=mul_le_mul_of_nonneg_left hdiv hlog_nn
  linarith[show(N:ℝ)*(Real.log (p:ℝ)/(p:ℝ))=Real.log (p:ℝ)*((N:ℝ)/(p:ℝ)) by ring]
 have htheta:=OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.chebyshev_theta_le N
 have hcomb:(N:ℝ)*∑p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)≤
   (N:ℝ)*(Real.log (N:ℝ)+4):=by linarith
 exact le_of_mul_le_mul_left hcomb hN_pos
private lemma mertens_second_upper(N:ℕ) (hN:3≤ N):
  ∑p∈(Finset.Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ)≤ Real.log (Real.log (N:ℝ))+20:=by
 let a:ℕ → ℝ:=fun n=> if Nat.Prime n then Real.log (n:ℝ)/(n:ℝ) else 0
 let S:ℕ → ℝ:=fun k=>∑n∈Finset.Icc 1 k,a n
 have hS_eq:∀k:ℕ,S k=∑p∈(Finset.Icc 1 k).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ):=fun k=> by
  simp only[S,a,Finset.sum_filter]
 have hS_le:∀k:ℕ,1≤ k → S k≤ Real.log (k:ℝ)+4:=fun k hk=> by
  rw[hS_eq];exact sum_log_prime_div_le_exact k hk
 have hS1:S 1=0:=by
  rw[hS_eq]
  have:(Finset.Icc 1 1).filter Nat.Prime=∅:=by
   ext p;simp only[Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false,not_and]
   intro h1 hp;have:=hp.two_le;omega
  rw[this,Finset.sum_empty]
 have hsum_eq:∑p∈(Finset.Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ)=
   ∑n∈Finset.Icc 2 N,a n/Real.log (n:ℝ):=by
  have hsub:(Finset.Icc 1 N).filter Nat.Prime=(Finset.Icc 2 N).filter Nat.Prime:=by
   ext p;simp only[Finset.mem_filter,Finset.mem_Icc]
   constructor
   ·intro ⟨h1,hp⟩;exact⟨⟨hp.two_le,h1.2⟩,hp⟩
   ·intro ⟨h1,hp⟩;exact⟨⟨by omega,h1.2⟩,hp⟩
  rw[hsub,Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn=> ?_
  simp only[a]
  split_ifs with hp
  ·have hlog_ne:Real.log (n:ℝ)≠0:=(Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
   field_simp[hlog_ne]
  ·simp
 have habel:∀M:ℕ,2≤ M →
   ∑n∈Finset.Icc 2 M,a n/Real.log (n:ℝ)=
    S M/Real.log (M:ℝ)+
     ∑n∈Finset.Icc 2 (M -1),S n*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1)):=by
  intro M hM
  induction M with
  | zero=> omega
  | succ m ih=>
   by_cases hm:m=1
   ·subst hm
    have hI12:Finset.Icc 1 2={1,2}:=by decide
    have hI22:Finset.Icc 2 2={2}:=by decide
    simp only[S,Nat.add_sub_cancel,hI12,hI22,Finset.sum_pair (by norm_num:(1:ℕ)≠2),
      Finset.sum_singleton,Finset.Icc_eq_empty (by norm_num:¬(2≤ 1)),Finset.sum_empty,add_zero]
    simp[a,Nat.not_prime_one]
   ·have hm2:2≤ m:=by omega
    have hI1:Finset.Icc 2 (m+1)=insert (m+1) (Finset.Icc 2 m):=by
     ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    have hI2:Finset.Icc 2 m=insert m (Finset.Icc 2 (m -1)):=by
     ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    rw[hI1,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih hm2]
    have hSm:S (m+1)=S m+a (m+1):=by
     simp only[S]
     have hI:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
      ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
     rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)];ring
    have hsub:m+1 -1=m:=by omega
    rw[hsub,hI2,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),hSm]
    push_cast;ring
 rw[hsum_eq,habel N (by omega)]
 have hlog2_ge:(1/2:ℝ)≤ Real.log 2:=by
  have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 1/2)
  rw[Real.log_div (by norm_num) (by norm_num),Real.log_one]at this;linarith
 have hlogN_ge:(1:ℝ)≤ Real.log (N:ℝ):=by
  have h1:Real.log 3≤ Real.log (N:ℝ):=Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h2:(1:ℝ)≤ Real.log 3:=by
   have:Real.exp 1≤ 3:=Real.exp_one_lt_d9.le.trans (by norm_num)
   have:=Real.log_le_log (Real.exp_pos 1) this;rwa[Real.log_exp]at this
  linarith
 have hterm1:S N/Real.log (N:ℝ)≤ 5:=by
  rw[div_le_iff₀ (by linarith)]
  linarith[hS_le N (by omega)]
 have hterm2:∑n∈Finset.Icc 2 (N -1),S n*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))≤
   Real.log (Real.log (N:ℝ))+15:=by
  have hstep:∀n∈Finset.Icc 2 (N -1),
    S n*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))≤
     Real.log (Real.log ((n:ℝ)+1)) -Real.log (Real.log (n:ℝ))+
      4*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1)):=by
   intro n hn
   have hn2:2≤ n:=(Finset.mem_Icc.mp hn).1
   have hlogn_pos:0< Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< n))
   have hlogn1_pos:0< Real.log ((n:ℝ)+1):=Real.log_pos (by exact_mod_cast (by omega:1< n+1))
   have hlog_le:Real.log (n:ℝ)≤ Real.log ((n:ℝ)+1):=Real.log_le_log (by positivity) (by linarith)
   have hdiff_nn:0≤ 1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1):=by
    linarith[one_div_le_one_div_of_le hlogn_pos hlog_le]
   have h1:=mul_le_mul_of_nonneg_right (hS_le n (by omega)) hdiff_nn
   have h2:Real.log (n:ℝ)*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))≤
     Real.log (Real.log ((n:ℝ)+1)) -Real.log (Real.log (n:ℝ)):=by
    have hlg:=Real.log_le_sub_one_of_pos (div_pos hlogn_pos hlogn1_pos)
    rw[Real.log_div hlogn_pos.ne' hlogn1_pos.ne']at hlg
    have hrew:Real.log (n:ℝ)*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))=
      1 -Real.log (n:ℝ)/Real.log ((n:ℝ)+1):=by
     field_simp[hlogn_pos.ne',hlogn1_pos.ne']
    linarith
   linarith
  calc∑n∈Finset.Icc 2 (N -1),S n*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))
      ≤∑n∈Finset.Icc 2 (N -1),
          ((Real.log (Real.log ((n:ℝ)+1)) -Real.log (Real.log (n:ℝ)))+
            4*(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))):=Finset.sum_le_sum hstep
    _=(∑n∈Finset.Icc 2 (N -1),(Real.log (Real.log ((n:ℝ)+1)) -Real.log (Real.log (n:ℝ))))+
        4*∑n∈Finset.Icc 2 (N -1),(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1)):=by
        rw[Finset.sum_add_distrib,← Finset.mul_sum]
    _=(Real.log (Real.log (N:ℝ)) -Real.log (Real.log 2))+
        4*(1/Real.log 2 -1/Real.log (N:ℝ)):=by
        have htel1:∀M:ℕ,2≤ M →
            ∑n∈Finset.Icc 2 (M -1),(Real.log (Real.log ((n:ℝ)+1)) -Real.log (Real.log (n:ℝ)))=
              Real.log (Real.log (M:ℝ)) -Real.log (Real.log 2):=by
          intro M hM
          induction M with
          | zero=> omega
          | succ m ih=>
            by_cases hm:m=1
            · subst hm;simp
            · have hsub:m+1 -1=m:=by omega
              have hI:Finset.Icc 2 m=insert m (Finset.Icc 2 (m -1)):=by
                ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
              rw[hsub,hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
              push_cast;ring
        have htel2:∀M:ℕ,2≤ M →
            ∑n∈Finset.Icc 2 (M -1),(1/Real.log (n:ℝ) -1/Real.log ((n:ℝ)+1))=
              1/Real.log 2 -1/Real.log (M:ℝ):=by
          intro M hM
          induction M with
          | zero=> omega
          | succ m ih=>
            by_cases hm:m=1
            · subst hm;simp
            · have hsub:m+1 -1=m:=by omega
              have hI:Finset.Icc 2 m=insert m (Finset.Icc 2 (m -1)):=by
                ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
              rw[hsub,hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
              push_cast;ring
        rw[htel1 N (by omega),htel2 N (by omega)]
    _≤ Real.log (Real.log (N:ℝ))+15:=by
        have hll2:-1≤ Real.log (Real.log 2):=by
          have h1:Real.log (1/2)≤ Real.log (Real.log 2):=Real.log_le_log (by norm_num) hlog2_ge
          have h2:Real.log (1/2)=-Real.log 2:=by rw[Real.log_div (by norm_num) (by norm_num),Real.log_one];ring
          have h3:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
          linarith
        have h1log2:1/Real.log 2≤ 2:=by rw[div_le_iff₀ (by linarith)];linarith
        have h1logN:0≤ 1/Real.log (N:ℝ):=by positivity
        linarith
 linarith
private def isSmoothP(P:Finset ℕ) (n:ℕ):Prop:=
 1≤ n∧∀p∈n.primeFactors,p∈P
private lemma isSmoothP_empty_iff(n:ℕ):isSmoothP ∅ n ↔ n=1:=by
 constructor
 ·rintro⟨hn1,hpf⟩
  by_contra hne
  have hmf:=Nat.minFac_prime hne
  have:=hpf n.minFac (Nat.mem_primeFactors.2 ⟨hmf,Nat.minFac_dvd n,by omega⟩)
  simp at this
 ·rintro rfl;exact⟨le_rfl,fun p hp=> by simp at hp⟩
private lemma euler_prod_eq_tsum(P:Finset ℕ) (hP:∀p∈P,Nat.Prime p)
  (a:ℕ → ℂ) (ha1:a 1=1)
  (ha_mul:∀m n:ℕ,Nat.Coprime m n → a (m*n)=a m*a n)
  (ha_sum:∀p∈P,Summable (fun k:ℕ=> ‖a (p ^k)‖)):
  Summable (fun n:ℕ=> if isSmoothP P n then ‖a n‖ else 0)∧
  ∏p∈P,(∑' k:ℕ,a (p ^k))=∑' n:ℕ,if isSmoothP P n then a n else 0:=by
 induction P using Finset.induction_on with
 | empty=>
  have h1:(fun n:ℕ=> if isSmoothP ∅ n then ‖a n‖ else 0)=fun n=> if n=1 then ‖a 1‖ else 0:=by
   funext n;by_cases hn:n=1<;> simp[isSmoothP_empty_iff,hn]
  have h2:(fun n:ℕ=> if isSmoothP ∅ n then a n else 0)=fun n=> if n=1 then a 1 else 0:=by
   funext n;by_cases hn:n=1<;> simp[isSmoothP_empty_iff,hn]
  refine⟨?_,?_⟩
  ·rw[h1];exact summable_of_ne_finset_zero (s:={1}) (fun n hn=> by simp[Finset.mem_singleton.not.1 hn])
  ·rw[Finset.prod_empty,h2,tsum_ite_eq,ha1]
 | insert p P hp_not ih=>
  have hp_pr:Nat.Prime p:=hP p (Finset.mem_insert_self p P)
  have hP_pr:∀q∈P,Nat.Prime q:=fun q hq=> hP q (Finset.mem_insert_of_mem hq)
  rcases ih hP_pr (fun q hq=> ha_sum q (Finset.mem_insert_of_mem hq)) with⟨hsum_P,heq_P⟩
  have hsum_p:Summable (fun k:ℕ=> ‖a (p ^k)‖):=ha_sum p (Finset.mem_insert_self p P)
  have hprod_sum:Summable (fun km:ℕ×ℕ=> if isSmoothP P km.2 then ‖a (p ^km.1)‖*‖a km.2‖ else 0):=by
   have:=hsum_p.mul_of_nonneg hsum_P (fun _=> norm_nonneg _) (fun _=> by split_ifs<;> positivity)
   refine this.congr fun km=> by split_ifs<;> ring
  have hbij_n:∀n:ℕ,isSmoothP (insert p P) n →
    isSmoothP P (n/p ^(n.factorization p))∧
    Nat.Coprime (p ^(n.factorization p)) (n/p ^(n.factorization p))∧
    p ^(n.factorization p)*(n/p ^(n.factorization p))=n:=by
   intro n hn
   have hn_ne:n≠0:=Nat.one_le_iff_ne_zero.1 hn.1
   have hdvd:p ^(n.factorization p)∣n:=Nat.ordProj_dvd n p
   set m:=n/p ^(n.factorization p) with hm_def
   have hmul:p ^(n.factorization p)*m=n:=Nat.mul_div_cancel' hdvd
   have hm1:1≤ m:=Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (pow_pos hp_pr.pos _)
   have hndvd:¬p∣m:=Nat.not_dvd_ordCompl hp_pr hn_ne
   have hcop:Nat.Coprime (p ^(n.factorization p)) m:=
    (hp_pr.coprime_iff_not_dvd.2 hndvd).pow_left _
   have hm_sm:isSmoothP P m:=by
    refine⟨hm1,fun q hq=> ?_⟩
    have hq_pr:=Nat.prime_of_mem_primeFactors hq
    have hq_dvd_n:q∣n:=(Nat.dvd_of_mem_primeFactors hq).trans (by rw[← hmul];exact dvd_mul_left _ _)
    have hq_mem:=hn.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,hq_dvd_n,hn_ne⟩)
    rcases Finset.mem_insert.1 hq_mem with rfl|hqP
    ·exact absurd (Nat.dvd_of_mem_primeFactors hq) hndvd
    ·exact hqP
   exact⟨hm_sm,hcop,hmul⟩
  let e:ℕ → ℕ×ℕ:=fun n=> (n.factorization p,n/p ^(n.factorization p))
  have he_inj:Function.Injective e:=by
   intro n₁ n₂ heq
   simp only[e,Prod.mk.injEq]at heq
   have h1:=Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)
   have h2:=Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
   rw[← h1,← h2,heq.2,heq.1]
  have hsum_ins:Summable (fun n:ℕ=> if isSmoothP (insert p P) n then ‖a n‖ else 0):=by
   refine(hprod_sum.comp_injective he_inj).of_nonneg_of_le (fun _=> by split_ifs<;> positivity) fun n=> ?_
   by_cases hn:isSmoothP (insert p P) n
   ·rcases hbij_n n hn with⟨hm_sm,hcop,hmul⟩
    simp only[Function.comp_apply,e,if_pos hn,if_pos hm_sm]
    conv_lhs=> rw[← hmul]
    rw[ha_mul _ _ hcop,norm_mul]
   ·simp only[Function.comp_apply,e,if_neg hn];split_ifs<;> positivity
  refine⟨hsum_ins,?_⟩
  rw[Finset.prod_insert hp_not,heq_P]
  have hsum_pC:Summable (fun k:ℕ=> a (p ^k)):=hsum_p.of_norm
  have hsum_PC:Summable (fun m:ℕ=> if isSmoothP P m then a m else 0):=by
   refine hsum_P.of_norm_bounded (fun m=> by split_ifs<;> simp)
  have hsum_prodC:Summable (fun km:ℕ×ℕ=> a (p ^km.1)*(if isSmoothP P km.2 then a km.2 else 0)):=by
   refine hprod_sum.of_norm_bounded fun km=> ?_
   split_ifs<;> simp
  rw[Summable.tsum_mul_tsum hsum_pC hsum_PC hsum_prodC]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun km=> p ^km.1.1*km.1.2) ?_ ?_ ?_
  ·rintro⟨⟨k₁,m₁⟩,h₁⟩ ⟨⟨k₂,m₂⟩,h₂⟩ heq
   simp only[Function.mem_support,ne_eq,mul_eq_zero,ite_eq_right_iff,not_or]at h₁ h₂
   have hm₁_sm:isSmoothP P m₁:=by by_contra h;exact h₁.2 (fun h'=> absurd h' h)
   have hm₂_sm:isSmoothP P m₂:=by by_contra h;exact h₂.2 (fun h'=> absurd h' h)
   have hndvd₁:¬p∣m₁:=fun h=> hp_not (hm₁_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₁_sm.1⟩))
   have hndvd₂:¬p∣m₂:=fun h=> hp_not (hm₂_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₂_sm.1⟩))
   dsimp only at heq
   have hk_eq:k₁=k₂:=by
    have hf1:(p ^k₁*m₁).factorization p=k₁:=by
     rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₁_sm.1),Finsupp.add_apply,
       hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₁,add_zero]
    have hf2:(p ^k₂*m₂).factorization p=k₂:=by
     rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₂_sm.1),Finsupp.add_apply,
       hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₂,add_zero]
    rw[← hf1,← hf2,heq]
   have hm_eq:m₁=m₂:=Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos k₁) (hk_eq▸heq)
   exact Subtype.ext (Prod.ext hk_eq hm_eq)
  ·intro n hn
   simp only[Function.mem_support,ne_eq,ite_eq_right_iff]at hn
   have hn_sm:isSmoothP (insert p P) n:=by by_contra h;exact hn (fun h'=> absurd h' h)
   rcases hbij_n n hn_sm with⟨hm_sm,hcop,hmul⟩
   refine⟨⟨(n.factorization p,n/p ^(n.factorization p)),?_⟩,hmul⟩
   simp only[Function.mem_support,ne_eq,if_pos hm_sm]
   intro hzero
   apply hn;intro _
   rw[← hmul,ha_mul _ _ hcop,hzero]
  ·rintro⟨⟨k,m⟩,hkm⟩
   simp only[Function.mem_support,ne_eq,mul_eq_zero,ite_eq_right_iff,not_or]at hkm
   have hm_sm:isSmoothP P m:=by by_contra h;exact hkm.2 (fun h'=> absurd h' h)
   have hndvd:¬p∣m:=fun h=> hp_not (hm_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
   have hcop:Nat.Coprime (p ^k) m:=(hp_pr.coprime_iff_not_dvd.2 hndvd).pow_left k
   have hpm_sm:isSmoothP (insert p P) (p ^k*m):=by
    refine⟨Nat.mul_pos (pow_pos hp_pr.pos k) hm_sm.1,fun q hq=> ?_⟩
    have hq_pr:=Nat.prime_of_mem_primeFactors hq
    rcases hq_pr.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hq) with h1|h2
    ·exact Finset.mem_insert_self p P |> fun h=> by
      rwa[(Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).1 (hq_pr.dvd_of_dvd_pow h1)]
    ·exact Finset.mem_insert_of_mem (hm_sm.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,h2,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
   simp only[if_pos hm_sm,if_pos hpm_sm,ha_mul _ _ hcop]
private lemma euler_prod_log_deriv_eq_tsum(P:Finset ℕ) (hP:∀p∈P,Nat.Prime p)
  (a:ℕ → ℂ) (ha1:a 1=1)
  (ha_mul:∀m n:ℕ,Nat.Coprime m n → a (m*n)=a m*a n)
  (ha_sum:∀p∈P,Summable (fun k:ℕ=> ‖a (p ^k)‖))
  (ha_dsum:∀p∈P,Summable (fun k:ℕ=> (k:ℝ)*Real.log (p:ℝ)*‖a (p ^k)‖))
  (ha_ne:∀p∈P,∑' k:ℕ,a (p ^k)≠0):
  Summable (fun n:ℕ=> if isSmoothP P n then ‖a n‖*Real.log (n:ℝ) else 0)∧
  (∑' n:ℕ,if isSmoothP P n then a n*(Real.log (n:ℝ):ℂ) else 0)=
   (∏p∈P,∑' k:ℕ,a (p ^k))*
    ∑p∈P,(∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p ^k)):=by
 induction P using Finset.induction_on with
 | empty=>
  have h1:(fun n:ℕ=> if isSmoothP ∅ n then ‖a n‖*Real.log (n:ℝ) else 0)=fun _=> 0:=by
   funext n;by_cases hn:isSmoothP ∅ n
   ·rw[isSmoothP_empty_iff]at hn;subst hn;simp[isSmoothP_empty_iff]
   ·simp[hn]
  have h2:(fun n:ℕ=> if isSmoothP ∅ n then a n*(Real.log (n:ℝ):ℂ) else 0)=fun _=> 0:=by
   funext n;by_cases hn:isSmoothP ∅ n
   ·rw[isSmoothP_empty_iff]at hn;subst hn;simp[isSmoothP_empty_iff]
   ·simp[hn]
  rw[h1,h2];simp
 | insert p P hp_not ih=>
  have hp_pr:Nat.Prime p:=hP p (Finset.mem_insert_self p P)
  have hP_pr:∀q∈P,Nat.Prime q:=fun q hq=> hP q (Finset.mem_insert_of_mem hq)
  have hp_sum:=ha_sum p (Finset.mem_insert_self p P)
  have hp_dsum:=ha_dsum p (Finset.mem_insert_self p P)
  have hp_ne:=ha_ne p (Finset.mem_insert_self p P)
  rcases ih hP_pr (fun q hq=> ha_sum q (Finset.mem_insert_of_mem hq))
   (fun q hq=> ha_dsum q (Finset.mem_insert_of_mem hq))
   (fun q hq=> ha_ne q (Finset.mem_insert_of_mem hq)) with⟨hdsum_P,hdeq_P⟩
  rcases euler_prod_eq_tsum P hP_pr a ha1 ha_mul (fun q hq=> ha_sum q (Finset.mem_insert_of_mem hq)) with⟨hsum_P,heq_P⟩
  have hprod1:Summable (fun km:ℕ×ℕ=> if isSmoothP P km.2 then ((km.1:ℝ)*Real.log (p:ℝ)*‖a (p ^km.1)‖)*‖a km.2‖ else 0):=by
   have:=hp_dsum.mul_of_nonneg hsum_P (fun k=> by
    have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le);positivity)
    (fun _=> by split_ifs<;> positivity)
   refine this.congr fun km=> by split_ifs<;> ring
  have hprod2:Summable (fun km:ℕ×ℕ=> if isSmoothP P km.2 then ‖a (p ^km.1)‖*(‖a km.2‖*Real.log (km.2:ℝ)) else 0):=by
   have:=hp_sum.mul_of_nonneg hdsum_P (fun _=> norm_nonneg _)
    (fun m=> by
     split_ifs with hm
     ·have:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast hm.1);positivity
     ·exact le_rfl)
   refine this.congr fun km=> by split_ifs<;> ring
  let e:ℕ → ℕ×ℕ:=fun n=> (n.factorization p,n/p ^(n.factorization p))
  have he_inj:Function.Injective e:=by
   intro n₁ n₂ heq;simp only[e,Prod.mk.injEq]at heq
   rw[← Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p),← Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p),heq.2,heq.1]
  have hbij_n:∀n:ℕ,isSmoothP (insert p P) n →
    isSmoothP P (n/p ^(n.factorization p))∧
    Nat.Coprime (p ^(n.factorization p)) (n/p ^(n.factorization p))∧
    p ^(n.factorization p)*(n/p ^(n.factorization p))=n:=by
   intro n hn
   have hn_ne:n≠0:=Nat.one_le_iff_ne_zero.1 hn.1
   have hdvd:p ^(n.factorization p)∣n:=Nat.ordProj_dvd n p
   set m:=n/p ^(n.factorization p)
   have hmul:p ^(n.factorization p)*m=n:=Nat.mul_div_cancel' hdvd
   have hm1:1≤ m:=Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (pow_pos hp_pr.pos _)
   have hndvd:¬p∣m:=Nat.not_dvd_ordCompl hp_pr hn_ne
   have hcop:Nat.Coprime (p ^(n.factorization p)) m:=(hp_pr.coprime_iff_not_dvd.2 hndvd).pow_left _
   have hm_sm:isSmoothP P m:=by
    refine⟨hm1,fun q hq=> ?_⟩
    have hq_pr:=Nat.prime_of_mem_primeFactors hq
    have hq_mem:=hn.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,(Nat.dvd_of_mem_primeFactors hq).trans (by rw[← hmul];exact dvd_mul_left _ _),hn_ne⟩)
    rcases Finset.mem_insert.1 hq_mem with rfl|hqP
    ·exact absurd (Nat.dvd_of_mem_primeFactors hq) hndvd
    ·exact hqP
   exact⟨hm_sm,hcop,hmul⟩
  have hdsum_ins:Summable (fun n:ℕ=> if isSmoothP (insert p P) n then ‖a n‖*Real.log (n:ℝ) else 0):=by
   refine((hprod1.add hprod2).comp_injective he_inj).of_nonneg_of_le (fun n=> by
    split_ifs with hn
    ·have:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn.1);positivity
    ·exact le_rfl) fun n=> ?_
   by_cases hn:isSmoothP (insert p P) n
   ·rcases hbij_n n hn with⟨hm_sm,hcop,hmul⟩
    simp only[Function.comp_apply,Pi.add_apply,e,if_pos hn,if_pos hm_sm]
    have hlog_mul:Real.log (n:ℝ)=(n.factorization p:ℝ)*Real.log (p:ℝ)+Real.log ((n/p ^(n.factorization p):ℕ):ℝ):=by
     conv_lhs=> rw[← hmul]
     rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),
       Nat.cast_pow,Real.log_pow]
    have hnorm_mul:‖a n‖=‖a (p ^(n.factorization p))‖*‖a (n/p ^(n.factorization p))‖:=by
     conv_lhs=> rw[← hmul]
     rw[ha_mul _ _ hcop,norm_mul]
    rw[hlog_mul,hnorm_mul];linarith
   ·simp only[Function.comp_apply,Pi.add_apply,e,if_neg hn]
    split_ifs with hm
    ·have h1:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
     have h2:0≤ Real.log ((n/p ^(n.factorization p):ℕ):ℝ):=Real.log_nonneg (by exact_mod_cast hm.1)
     positivity
    ·norm_num
  refine⟨hdsum_ins,?_⟩
  have htsum_split:(∑' n:ℕ,if isSmoothP (insert p P) n then a n*(Real.log (n:ℝ):ℂ) else 0)=
    (∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))*(∑' m:ℕ,if isSmoothP P m then a m else 0)+
    (∑' k:ℕ,a (p ^k))*(∑' m:ℕ,if isSmoothP P m then a m*(Real.log (m:ℝ):ℂ) else 0):=by
   have hs1:Summable (fun k:ℕ=> a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=by
    refine hp_dsum.of_norm_bounded fun k=> ?_
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by
     have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le);positivity)]
    linarith
   have hs2:Summable (fun m:ℕ=> if isSmoothP P m then a m else 0):=
    hsum_P.of_norm_bounded (fun m=> by split_ifs<;> simp)
   have hs3:Summable (fun k:ℕ=> a (p ^k)):=hp_sum.of_norm
   have hs4:Summable (fun m:ℕ=> if isSmoothP P m then a m*(Real.log (m:ℝ):ℂ) else 0):=by
    refine hdsum_P.of_norm_bounded fun m=> ?_
    split_ifs with hm
    ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hm.1))]
    ·simp
   have hp1C:Summable (fun km:ℕ×ℕ=> (a (p ^km.1)*(((km.1:ℝ)*Real.log (p:ℝ):ℝ):ℂ))*
     (if isSmoothP P km.2 then a km.2 else 0)):=by
    refine hprod1.of_norm_bounded fun km=> ?_
    split_ifs with hm
    ·rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by
      have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le);positivity)];linarith
    ·simp
   have hp2C:Summable (fun km:ℕ×ℕ=> a (p ^km.1)*
     (if isSmoothP P km.2 then a km.2*(Real.log (km.2:ℝ):ℂ) else 0)):=by
    refine hprod2.of_norm_bounded fun km=> ?_
    split_ifs with hm
    ·rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hm.1))]
    ·simp
   rw[Summable.tsum_mul_tsum hs1 hs2 hp1C,Summable.tsum_mul_tsum hs3 hs4 hp2C,← Summable.tsum_add hp1C hp2C]
   refine tsum_eq_tsum_of_ne_zero_bij (fun km=> p ^km.1.1*km.1.2) ?_ ?_ ?_
   ·rintro⟨⟨k₁,m₁⟩,h₁⟩ ⟨⟨k₂,m₂⟩,h₂⟩ heq
    have hm₁_sm:isSmoothP P m₁:=by by_contra h;simp[h]at h₁
    have hm₂_sm:isSmoothP P m₂:=by by_contra h;simp[h]at h₂
    have hndvd₁:¬p∣m₁:=fun h=> hp_not (hm₁_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₁_sm.1⟩))
    have hndvd₂:¬p∣m₂:=fun h=> hp_not (hm₂_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₂_sm.1⟩))
    dsimp only at heq
    have hk_eq:k₁=k₂:=by
     have hf1:(p ^k₁*m₁).factorization p=k₁:=by
      rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₁_sm.1),Finsupp.add_apply,
        hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₁,add_zero]
     have hf2:(p ^k₂*m₂).factorization p=k₂:=by
      rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₂_sm.1),Finsupp.add_apply,
        hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₂,add_zero]
     rw[← hf1,← hf2,heq]
    have hm_eq:m₁=m₂:=Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos k₁) (hk_eq▸heq)
    exact Subtype.ext (Prod.ext hk_eq hm_eq)
   ·intro n hn
    simp only[Function.mem_support,ne_eq,ite_eq_right_iff]at hn
    have hn_sm:isSmoothP (insert p P) n:=by by_contra h;exact hn (fun h'=> absurd h' h)
    rcases hbij_n n hn_sm with⟨hm_sm,hcop,hmul⟩
    refine⟨⟨(n.factorization p,n/p ^(n.factorization p)),?_⟩,hmul⟩
    simp only[Function.mem_support,ne_eq,if_pos hm_sm]
    intro hzero
    apply hn;intro _
    have hlog_mul:(Real.log (n:ℝ):ℂ)=(((n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)+
      (Real.log ((n/p ^(n.factorization p):ℕ):ℝ):ℂ):=by
     conv_lhs=> rw[← hmul]
     rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),
       Nat.cast_pow,Real.log_pow];push_cast;ring
    have han:a n=a (p ^(n.factorization p))*a (n/p ^(n.factorization p)):=by
     conv_lhs=> rw[← hmul]
     exact ha_mul _ _ hcop
    rw[han,hlog_mul]
    linear_combination hzero
   ·rintro⟨⟨k,m⟩,hkm⟩
    have hm_sm:isSmoothP P m:=by by_contra h;simp[h]at hkm
    have hndvd:¬p∣m:=fun h=> hp_not (hm_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
    have hcop:Nat.Coprime (p ^k) m:=(hp_pr.coprime_iff_not_dvd.2 hndvd).pow_left k
    have hpm_sm:isSmoothP (insert p P) (p ^k*m):=by
     refine⟨Nat.mul_pos (pow_pos hp_pr.pos k) hm_sm.1,fun q hq=> ?_⟩
     have hq_pr:=Nat.prime_of_mem_primeFactors hq
     rcases hq_pr.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hq) with h1|h2
     ·exact Finset.mem_insert_self p P |> fun h=> by
       rwa[(Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).1 (hq_pr.dvd_of_dvd_pow h1)]
     ·exact Finset.mem_insert_of_mem (hm_sm.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,h2,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
    simp only[if_pos hm_sm,if_pos hpm_sm,ha_mul _ _ hcop]
    have hlog_mul:(Real.log ((p ^k*m:ℕ):ℝ):ℂ)=
      (((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)+(Real.log (m:ℝ):ℂ):=by
     rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),Nat.cast_pow,Real.log_pow]
     push_cast;ring
    rw[hlog_mul];ring
  rw[htsum_split,← heq_P,hdeq_P,Finset.prod_insert hp_not,Finset.sum_insert hp_not]
  have hmul_div:(∑' k:ℕ,a (p ^k))*(∏x∈P,∑' k:ℕ,a (x ^k))*
    ((∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p ^k)))=
    (∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))*(∏x∈P,∑' k:ℕ,a (x ^k)):=by
   calc(∑' k:ℕ,a (p ^k))*(∏x∈P,∑' k:ℕ,a (x ^k))*
           ((∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p ^k)))
       =(∏x∈P,∑' k:ℕ,a (x ^k))*
           ((∑' k:ℕ,a (p ^k))*((∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p ^k)))):=by ring
     _=(∏x∈P,∑' k:ℕ,a (x ^k))*(∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=by
         rw[mul_div_cancel₀ _ hp_ne]
     _=(∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))*(∏x∈P,∑' k:ℕ,a (x ^k)):=by ring
  rw[mul_add,hmul_div];ring
private lemma tsum_inv_pow_ge2(p:ℝ) (hp:5≤ p):
  (∑' k:ℕ,(1/p) ^(k+2))≤ 2/p ^2∧
  (∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p) ^(k+2))≤ 4/p ^2:=by
 have hp_pos:0< p:=by linarith
 have hr_nn:0≤ 1/p:=by positivity
 have hr_lt1:1/p< 1:=by rw[div_lt_one hp_pos];linarith
 have hr_le:1/p≤ 1/5:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
 have hgeom:∑' k:ℕ,(1/p) ^k=(1 -1/p)⁻¹:=tsum_geometric_of_lt_one hr_nn hr_lt1
 have h1:∑' k:ℕ,(1/p) ^(k+2)≤ 2/p ^2:=by
  have hrew:(fun k:ℕ=> (1/p) ^(k+2))=fun k=> (1/p) ^2*(1/p) ^k:=by
   funext k;rw[pow_add,mul_comm]
  rw[hrew,tsum_mul_left,hgeom,one_div_pow]
  have hinv:(1 -1/p)⁻¹≤ 2:=by
   rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith
  calc(1/p ^2)*(1 -1/p)⁻¹≤ (1/p ^2)*2:=mul_le_mul_of_nonneg_left hinv (by positivity)
    _=2/p ^2:=by ring
 have h2:∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p) ^(k+2)≤ 4/p ^2:=by
  have h2p_lt1:2/p< 1:=by rw[div_lt_one hp_pos];linarith
  have hsum_dom:Summable (fun k:ℕ=> (2/p ^2)*(2/p) ^k):=
   (summable_geometric_of_lt_one (by positivity) h2p_lt1).mul_left _
  have hle:∀k:ℕ,((k+2:ℕ):ℝ)*(1/p) ^(k+2)≤ (2/p ^2)*(2/p) ^k:=fun k=> by
   have hk_le:((k+2:ℕ):ℝ)≤ 2*(2:ℝ) ^k:=by
    have hnat:k+2≤ 2*2 ^k:=by
     induction k with
     | zero=> norm_num
     | succ m ih=> rw[pow_succ];omega
    exact_mod_cast hnat
   have hpow:(1/p) ^(k+2)=(1/p ^2)*(1/p) ^k:=by rw[pow_add,one_div_pow];ring
   rw[hpow]
   calc((k+2:ℕ):ℝ)*((1/p ^2)*(1/p) ^k)
       ≤ (2*(2:ℝ) ^k)*((1/p ^2)*(1/p) ^k):=by gcongr
     _=(2/p ^2)*((2:ℝ)*(1/p)) ^k:=by rw[mul_pow];ring
     _=(2/p ^2)*(2/p) ^k:=by congr 2;ring
  have hsum_l:Summable (fun k:ℕ=> ((k+2:ℕ):ℝ)*(1/p) ^(k+2)):=
   hsum_dom.of_nonneg_of_le (fun _=> by positivity) hle
  calc∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p) ^(k+2)
      ≤∑' k:ℕ,(2/p ^2)*(2/p) ^k:=hsum_l.tsum_le_tsum hle hsum_dom
    _=(2/p ^2)*(1 -2/p)⁻¹:=by rw[tsum_mul_left,tsum_geometric_of_lt_one (by positivity) h2p_lt1]
    _≤ (2/p ^2)*2:=by
        have hinv:(1 -2/p)⁻¹≤ 2:=by
          have h2p_le:2/p≤ 2/5:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
          rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _=4/p ^2:=by ring
 exact⟨h1,h2⟩
private lemma euler_factor_bounds(p:ℕ) (hp:Nat.Prime p) (hp5:5≤ p)
  (h:ℕ → ℂ) (hh1:h 1=1) (hh_bd:∀n,‖h n‖≤ 1)
  (s:ℂ) (hs:1≤ s.re):
  let Fp:=∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)
  let Fp':=∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)
  let z:=h p*((p:ℝ):ℂ) ^(-s)
  (3/4:ℝ)≤ ‖Fp‖∧
  ‖Fp'/Fp -(z*(Real.log (p:ℝ):ℂ))/(1 -z)‖≤ 14*Real.log (p:ℝ)/((p:ℝ) ^2)∧
  (s.re=1 → ‖Fp‖≤ Real.exp (z.re+4/((p:ℝ) ^2))):=by
 have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.pos
 have hp5_r:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hp5
 have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
 have hcp_norm:∀k:ℕ,‖((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖≤ (1/(p:ℝ)) ^k:=fun k=> by
  rw[Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hre:(-(k:ℂ)*s).re=-(k:ℝ)*s.re:=by simp
  rw[hre,one_div_pow,one_div,← Real.rpow_natCast,← Real.rpow_neg hp_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
 have hterm_norm:∀k:ℕ,‖h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖≤ (1/(p:ℝ)) ^k:=fun k=> by
  rw[norm_mul]
  calc ‖h (p ^k)‖*‖((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖≤ 1*(1/(p:ℝ)) ^k:=
        mul_le_mul (hh_bd _) (hcp_norm k) (norm_nonneg _) zero_le_one
    _=(1/(p:ℝ)) ^k:=one_mul _
 have hsum_geom:Summable (fun k:ℕ=> (1/(p:ℝ)) ^k):=
  summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)
 have hsum_F:Summable (fun k:ℕ=> h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)):=
  hsum_geom.of_norm_bounded hterm_norm
 have hsum_F':Summable (fun k:ℕ=> h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=by
  have h2p:Summable (fun k:ℕ=> (2*Real.log (p:ℝ))*(2/(p:ℝ)) ^k):=
   (summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)).mul_left _
  refine h2p.of_norm_bounded fun k=> ?_
  rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hk_le:(k:ℝ)≤ 2*(2:ℝ) ^k:=by
   have:k≤ 2*2 ^k:=by linarith[Nat.lt_two_pow_self (n:=k)]
   exact_mod_cast this
  calc ‖h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖*((k:ℝ)*Real.log (p:ℝ))
      ≤ (1/(p:ℝ)) ^k*((2*(2:ℝ) ^k)*Real.log (p:ℝ)):=
        mul_le_mul (hterm_norm k) (mul_le_mul_of_nonneg_right hk_le hlogp_nn) (by positivity) (by positivity)
    _=(2*Real.log (p:ℝ))*((2:ℝ)*(1/(p:ℝ))) ^k:=by rw[mul_pow];ring
    _=(2*Real.log (p:ℝ))*(2/(p:ℝ)) ^k:=by congr 2;ring
 dsimp only
 set z:ℂ:=h p*((p:ℝ):ℂ) ^(-s) with hz_def
 have hz_norm:‖z‖≤ 1/(p:ℝ):=by
  have:=hterm_norm 1;simp only[pow_one,Nat.cast_one,neg_mul,one_mul]at this;exact this
 have hz_le5:‖z‖≤ 1/5:=hz_norm.trans (by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith)
 set RF:ℂ:=∑' k:ℕ,h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)
 set RF':ℂ:=∑' k:ℕ,h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)*
  ((((k+2:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)
 have hFp_split:(∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s))=1+z+RF:=by
  have hsum_F1:Summable (fun b:ℕ=> h (p ^(b+1))*((p:ℝ):ℂ) ^(-((b+1:ℕ):ℂ)*s)):=
   hsum_F.comp_injective (add_left_injective 1)
  rw[hsum_F.tsum_eq_zero_add,hsum_F1.tsum_eq_zero_add]
  simp[hh1,hz_def,RF,add_assoc]
 have hFp'_split:(∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))=
   z*(Real.log (p:ℝ):ℂ)+RF':=by
  have hsum_F'1:Summable (fun b:ℕ=> h (p ^(b+1))*((p:ℝ):ℂ) ^(-((b+1:ℕ):ℂ)*s)*
    ((((b+1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=
   hsum_F'.comp_injective (add_left_injective 1)
  rw[hsum_F'.tsum_eq_zero_add,hsum_F'1.tsum_eq_zero_add]
  simp[hz_def,RF',add_assoc]
 have htail:=tsum_inv_pow_ge2 (p:ℝ) hp5_r
 have hRF_norm:‖RF‖≤ 2/(p:ℝ) ^2:=by
  have hs1:Summable (fun k:ℕ=> (1/(p:ℝ)) ^(k+2)):=
   hsum_geom.comp_injective (add_left_injective 2)
  have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ)) ^(k+2):=
   (norm_tsum_le_tsum_norm (hs1.of_nonneg_of_le (fun _=> norm_nonneg _) (fun k=> hterm_norm (k+2)))).trans
    ((hs1.of_nonneg_of_le (fun _=> norm_nonneg _) (fun k=> hterm_norm (k+2))).tsum_le_tsum
     (fun k=> hterm_norm (k+2)) hs1)
  exact h1.trans htail.1
 have hRF'_norm:‖RF'‖≤ 4*Real.log (p:ℝ)/(p:ℝ) ^2:=by
  have hsum_k2:Summable (fun k:ℕ=> ((k+2:ℕ):ℝ)*(1/(p:ℝ)) ^(k+2)):=by
   have hdom:Summable (fun k:ℕ=> (2/(p:ℝ) ^2)*(2/(p:ℝ)) ^k):=
    (summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)).mul_left _
   refine hdom.of_nonneg_of_le (fun _=> by positivity) fun k=> ?_
   have hk_le:((k+2:ℕ):ℝ)≤ 2*(2:ℝ) ^k:=by
    have:k+2≤ 2*2 ^k:=by induction k with |zero=> norm_num|succ m ih=> rw[pow_succ];omega
    exact_mod_cast this
   have hpow:(1/(p:ℝ)) ^(k+2)=(1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k:=by rw[pow_add,one_div_pow];ring
   rw[hpow]
   calc((k+2:ℕ):ℝ)*((1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k)
       ≤ (2*(2:ℝ) ^k)*((1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k):=by gcongr
     _=(2/(p:ℝ) ^2)*((2:ℝ)*(1/(p:ℝ))) ^k:=by rw[mul_pow];ring
     _=(2/(p:ℝ) ^2)*(2/(p:ℝ)) ^k:=by congr 2;ring
  have hpt:∀k:ℕ,‖h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)*
     ((((k+2:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤
    Real.log (p:ℝ)*(((k+2:ℕ):ℝ)*(1/(p:ℝ)) ^(k+2)):=fun k=> by
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   have h1:=hterm_norm (k+2)
   nlinarith[mul_le_mul_of_nonneg_right h1 (by positivity:0≤ ((k+2:ℕ):ℝ)*Real.log (p:ℝ))]
  have hs_dom:=hsum_k2.mul_left (Real.log (p:ℝ))
  have h1:‖RF'‖≤ Real.log (p:ℝ)*∑' k:ℕ,((k+2:ℕ):ℝ)*(1/(p:ℝ)) ^(k+2):=by
   rw[← tsum_mul_left]
   exact(norm_tsum_le_tsum_norm (hs_dom.of_nonneg_of_le (fun _=> norm_nonneg _) hpt)).trans
    ((hs_dom.of_nonneg_of_le (fun _=> norm_nonneg _) hpt).tsum_le_tsum hpt hs_dom)
  calc ‖RF'‖≤ Real.log (p:ℝ)*(4/(p:ℝ) ^2):=h1.trans (mul_le_mul_of_nonneg_left htail.2 hlogp_nn)
    _=4*Real.log (p:ℝ)/(p:ℝ) ^2:=by ring
 have hFp_ge:(3/4:ℝ)≤ ‖∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖:=by
  rw[hFp_split]
  have h1:‖z+RF‖≤ 1/5+1/20:=by
   have hRF_le20:‖RF‖≤ 1/20:=by
    have hdom5:Summable (fun k:ℕ=> (1/25:ℝ)*(1/5:ℝ) ^k):=
     (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpt5:∀k:ℕ,‖h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)‖≤
      (1/25:ℝ)*(1/5:ℝ) ^k:=fun k=> by
     have h15:1/(p:ℝ)≤ 1/5:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
     calc ‖h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)‖
         ≤ (1/(p:ℝ)) ^(k+2):=hterm_norm (k+2)
       _≤ (1/5:ℝ) ^(k+2):=pow_le_pow_left₀ (by positivity) h15 _
       _=(1/25:ℝ)*(1/5:ℝ) ^k:=by rw[pow_add];ring
    have hsum5:Summable (fun k:ℕ=> ‖h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)‖):=
     hdom5.of_nonneg_of_le (fun _=> norm_nonneg _) hpt5
    calc ‖RF‖≤∑' k:ℕ,‖h (p ^(k+2))*((p:ℝ):ℂ) ^(-((k+2:ℕ):ℂ)*s)‖:=norm_tsum_le_tsum_norm hsum5
      _≤∑' k:ℕ,(1/25:ℝ)*(1/5:ℝ) ^k:=hsum5.tsum_le_tsum hpt5 hdom5
      _=(1/25:ℝ)*(1 -1/5:ℝ)⁻¹:=by rw[tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _=1/20:=by norm_num
   exact(norm_add_le z RF).trans (by linarith)
  have h2:(1:ℝ) -‖z+RF‖≤ ‖(1:ℂ)+(z+RF)‖:=by
   have:=norm_sub_norm_le (1:ℂ) (-(z+RF))
   rw[norm_one,sub_neg_eq_add,norm_neg]at this
   exact this
  rw[add_assoc];linarith
 have h1mz_ge:(4/5:ℝ)≤ ‖(1:ℂ) -z‖:=by
  have:=norm_sub_norm_le (1:ℂ) z
  simp only[norm_one]at this;linarith
 refine⟨hFp_ge,?_,?_⟩
 ·set Fp:=∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)
  set Fp':=∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)
  have hFp_ne:Fp≠0:=norm_pos_iff.1 (by linarith)
  have h1mz_ne:(1:ℂ) -z≠0:=norm_pos_iff.1 (by linarith)
  have hdiff:Fp'/Fp -z*(Real.log (p:ℝ):ℂ)/(1 -z)=
    (-2*z ^2*(Real.log (p:ℝ):ℂ)+RF'*(1 -z) -RF*z*(Real.log (p:ℝ):ℂ))/(Fp*(1 -z)):=by
   rw[div_sub_div _ _ hFp_ne h1mz_ne]
   congr 1;rw[hFp_split,hFp'_split];ring
  rw[hdiff,norm_div,norm_mul]
  have hnum:‖-2*z ^2*(Real.log (p:ℝ):ℂ)+RF'*(1 -z) -RF*z*(Real.log (p:ℝ):ℂ)‖≤
    8*Real.log (p:ℝ)/(p:ℝ) ^2:=by
   have h1:‖-2*z ^2*(Real.log (p:ℝ):ℂ)‖≤ 2*Real.log (p:ℝ)/(p:ℝ) ^2:=by
    rw[norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_of_nonneg hlogp_nn]
    have:‖z‖ ^2≤ 1/(p:ℝ) ^2:=by
     calc ‖z‖ ^2≤ (1/(p:ℝ)) ^2:=sq_le_sq' (by linarith[norm_nonneg z]) hz_norm
       _=1/(p:ℝ) ^2:=by rw[one_div_pow]
    calc 2*‖z‖ ^2*Real.log (p:ℝ)≤ 2*(1/(p:ℝ) ^2)*Real.log (p:ℝ):=by gcongr
      _=2*Real.log (p:ℝ)/(p:ℝ) ^2:=by ring
   have h2:‖RF'*(1 -z)‖≤ 5*Real.log (p:ℝ)/(p:ℝ) ^2:=by
    rw[norm_mul]
    have h1z:‖(1:ℂ) -z‖≤ 6/5:=(norm_sub_le 1 z).trans (by simp;linarith)
    calc ‖RF'‖*‖(1:ℂ) -z‖≤ (4*Real.log (p:ℝ)/(p:ℝ) ^2)*(6/5):=
          mul_le_mul hRF'_norm h1z (norm_nonneg _) (by positivity)
      _≤ 5*Real.log (p:ℝ)/(p:ℝ) ^2:=by
          have:0≤ Real.log (p:ℝ)/(p:ℝ) ^2:=by positivity
          linarith[show(4*Real.log (p:ℝ)/(p:ℝ) ^2)*(6/5)=(24/5)*(Real.log (p:ℝ)/(p:ℝ) ^2) by ring,
                    show 5*Real.log (p:ℝ)/(p:ℝ) ^2=5*(Real.log (p:ℝ)/(p:ℝ) ^2) by ring]
   have h3:‖RF*z*(Real.log (p:ℝ):ℂ)‖≤ Real.log (p:ℝ)/(p:ℝ) ^2:=by
    rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hlogp_nn]
    calc ‖RF‖*‖z‖*Real.log (p:ℝ)≤ (2/(p:ℝ) ^2)*(1/5)*Real.log (p:ℝ):=by gcongr
      _≤ Real.log (p:ℝ)/(p:ℝ) ^2:=by
          have:0≤ Real.log (p:ℝ)/(p:ℝ) ^2:=by positivity
          linarith[show(2/(p:ℝ) ^2)*(1/5)*Real.log (p:ℝ)=(2/5)*(Real.log (p:ℝ)/(p:ℝ) ^2) by ring]
   have htri:‖-2*z ^2*(Real.log (p:ℝ):ℂ)+RF'*(1 -z) -RF*z*(Real.log (p:ℝ):ℂ)‖≤
     ‖-2*z ^2*(Real.log (p:ℝ):ℂ)‖+‖RF'*(1 -z)‖+‖RF*z*(Real.log (p:ℝ):ℂ)‖:=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
   linarith[show 2*Real.log (p:ℝ)/(p:ℝ) ^2+5*Real.log (p:ℝ)/(p:ℝ) ^2+
     Real.log (p:ℝ)/(p:ℝ) ^2=8*Real.log (p:ℝ)/(p:ℝ) ^2 by ring]
  have hden:(3/5:ℝ)≤ ‖Fp‖*‖(1:ℂ) -z‖:=by nlinarith
  calc ‖-2*z ^2*(Real.log (p:ℝ):ℂ)+RF'*(1 -z) -RF*z*(Real.log (p:ℝ):ℂ)‖/(‖Fp‖*‖(1:ℂ) -z‖)
      ≤ (8*Real.log (p:ℝ)/(p:ℝ) ^2)/(3/5):=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _≤ 14*Real.log (p:ℝ)/(p:ℝ) ^2:=by
        have:0≤ Real.log (p:ℝ)/(p:ℝ) ^2:=by positivity
        linarith[show(8*Real.log (p:ℝ)/(p:ℝ) ^2)/(3/5)=(40/3)*(Real.log (p:ℝ)/(p:ℝ) ^2) by ring,
                  show 14*Real.log (p:ℝ)/(p:ℝ) ^2=14*(Real.log (p:ℝ)/(p:ℝ) ^2) by ring]
 ·intro _
  rw[hFp_split]
  have h1pz_sq:‖(1:ℂ)+z‖ ^2≤ Real.exp (2*z.re+‖z‖ ^2):=by
   have heq:‖(1:ℂ)+z‖ ^2=1+2*z.re+‖z‖ ^2:=by
    rw[← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only[Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
    rw[← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
   rw[heq];exact Real.add_one_le_exp (2*z.re+‖z‖ ^2) |> fun h=> by linarith
  have h1pz:‖(1:ℂ)+z‖≤ Real.exp (z.re+‖z‖ ^2/2):=by
   have hsq:(Real.exp (z.re+‖z‖ ^2/2)) ^2=Real.exp (2*z.re+‖z‖ ^2):=by
    rw[sq,← Real.exp_add];congr 1;ring
   nlinarith[Real.exp_pos (z.re+‖z‖ ^2/2),norm_nonneg ((1:ℂ)+z)]
  have hzre_ge:-(1/5:ℝ)≤ z.re:=by linarith[(abs_le.1 (Complex.abs_re_le_norm z |>.trans hz_le5)).1]
  have hexp_ge:(4/5:ℝ)≤ Real.exp (z.re+‖z‖ ^2/2):=by
   have h1:(4/5:ℝ)≤ Real.exp (-(1/5:ℝ)):=by
    linarith[Real.add_one_le_exp (-(1/5:ℝ))]
   exact h1.trans (Real.exp_le_exp.2 (by linarith[sq_nonneg ‖z‖]))
  have hzsq_le:‖z‖ ^2≤ 1/(p:ℝ) ^2:=by
   calc ‖z‖ ^2≤ (1/(p:ℝ)) ^2:=sq_le_sq' (by linarith[norm_nonneg z]) hz_norm
     _=1/(p:ℝ) ^2:=by rw[one_div_pow]
  calc ‖1+z+RF‖≤ ‖(1:ℂ)+z‖+‖RF‖:=norm_add_le _ _
    _≤ Real.exp (z.re+‖z‖ ^2/2)+2/(p:ℝ) ^2:=add_le_add h1pz hRF_norm
    _≤ Real.exp (z.re+‖z‖ ^2/2)*(1+(5/2)/(p:ℝ) ^2):=by
        have:2/(p:ℝ) ^2≤ Real.exp (z.re+‖z‖ ^2/2)*((5/2)/(p:ℝ) ^2):=by
          have:0≤ 1/(p:ℝ) ^2:=by positivity
          nlinarith[show 2/(p:ℝ) ^2=2*(1/(p:ℝ) ^2) by ring,
                     show(5/2)/(p:ℝ) ^2=(5/2)*(1/(p:ℝ) ^2) by ring]
        linarith
    _≤ Real.exp (z.re+‖z‖ ^2/2)*Real.exp ((5/2)/(p:ℝ) ^2):=
        mul_le_mul_of_nonneg_left (by linarith[Real.add_one_le_exp ((5/2)/(p:ℝ) ^2)]) (Real.exp_pos _).le
    _=Real.exp (z.re+‖z‖ ^2/2+(5/2)/(p:ℝ) ^2):=(Real.exp_add _ _).symm
    _≤ Real.exp (z.re+4/(p:ℝ) ^2):=Real.exp_le_exp.2 (by
        have:0≤ 1/(p:ℝ) ^2:=by positivity
        linarith[show(5/2)/(p:ℝ) ^2=(5/2)*(1/(p:ℝ) ^2) by ring,
                  show 4/(p:ℝ) ^2=4*(1/(p:ℝ) ^2) by ring])
private lemma fubini_absorption(h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1)
  (x:ℝ) (hx:Real.exp 4≤ x):
  ∫ y in Set.Icc (Real.exp 2) x,‖∑n∈Finset.Icc 1 ⌊y⌋₊,h n‖/y ^2≤
   2*(∫ y in Set.Icc (Real.exp 2) x,
    ‖∑n∈Finset.Icc 1 ⌊y⌋₊,h n*(Real.log (n:ℝ):ℂ)‖/(y ^2*Real.log y))+16:=by
 have he2_pos:0< Real.exp 2:=Real.exp_pos 2
 have he2_le_x:Real.exp 2≤ x:=(Real.exp_le_exp.2 (by norm_num:(2:ℝ)≤ 4)).trans hx
 have he2_le8:Real.exp 2≤ 8:=by
  have h1:Real.exp 1≤ 2.72:=Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2:Real.exp 2=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];norm_num
  nlinarith[Real.exp_pos 1]
 let S:ℝ → ℂ:=fun t=>∑n∈Finset.Icc 1 ⌊t⌋₊,h n
 let L:ℝ → ℂ:=fun t=>∑n∈Finset.Icc 1 ⌊t⌋₊,h n*(Real.log (n:ℝ):ℂ)
 have hS_meas:Measurable (fun t:ℝ=> ‖S t‖):=
  ((measurable_of_countable (fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,h n‖)).comp Nat.measurable_floor)
 have hL_meas:Measurable (fun t:ℝ=> ‖L t‖):=
  ((measurable_of_countable (fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,h n*(Real.log (n:ℝ):ℂ)‖)).comp Nat.measurable_floor)
 have hS_le:∀t:ℝ,0≤ t → ‖S t‖≤ t:=fun t ht=> by
  calc ‖S t‖≤∑n∈Finset.Icc 1 ⌊t⌋₊,‖h n‖:=norm_sum_le _ _
    _≤∑_n∈Finset.Icc 1 ⌊t⌋₊,(1:ℝ):=Finset.sum_le_sum fun n _=> hh_bd n
    _=(⌊t⌋₊:ℝ):=by simp
    _≤ t:=Nat.floor_le ht
 have hL_le:∀t:ℝ,1≤ t → ‖L t‖≤ t*Real.log t:=fun t ht=> by
  calc ‖L t‖≤∑n∈Finset.Icc 1 ⌊t⌋₊,‖h n*(Real.log (n:ℝ):ℂ)‖:=norm_sum_le _ _
    _≤∑_n∈Finset.Icc 1 ⌊t⌋₊,Real.log t:=by
        refine Finset.sum_le_sum fun n hn=> ?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
        have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1)
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hlog_nn]
        calc ‖h n‖*Real.log (n:ℝ)≤ 1*Real.log t:=
              mul_le_mul (hh_bd n) (Real.log_le_log (by positivity)
                ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith)))) hlog_nn zero_le_one
          _=Real.log t:=one_mul _
    _=(⌊t⌋₊:ℝ)*Real.log t:=by simp
    _≤ t*Real.log t:=mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg ht)
 have hpt_id:∀y:ℝ,Real.exp 2≤ y →
   ‖S y‖/y ^2≤ ‖L y‖/(y ^2*Real.log y)+
    (1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=by
  intro y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy
  have hlogy_ge2:2≤ Real.log y:=by
   have:=Real.log_le_log he2_pos hy;rwa[Real.log_exp]at this
  have hlogy_pos:0< Real.log y:=by linarith
  have heq_int:S y*(Real.log y:ℂ) -L y=∫ t in Set.Icc (1:ℝ) y,S t/(t:ℂ):=by
   have hrew:S y*(Real.log y:ℂ) -L y=
     ∑n∈Finset.Icc 1 ⌊y⌋₊,h n*((Real.log (y/(n:ℝ)):ℝ):ℂ):=by
    simp only[S,L,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn=> ?_
    have hn_pos:(0:ℝ)< (n:ℝ):=by have:=(Finset.mem_Icc.mp hn).1;positivity
    rw[Real.log_div hy_pos.ne' hn_pos.ne'];push_cast;ring
   have hint_n:∀n∈Finset.Icc 1 ⌊y⌋₊,
     h n*((Real.log (y/(n:ℝ)):ℝ):ℂ)=
      ∫ t in Set.Icc (1:ℝ) y,Set.indicator (Set.Icc (n:ℝ) y) (fun t=> h n/(t:ℂ)) t:=by
    intro n hn
    have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
    have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
    have hn_le_y:(n:ℝ)≤ y:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy_pos.le)
    have hsub:Set.Icc (n:ℝ) y⊆Set.Icc (1:ℝ) y:=fun t ht=> ⟨(by exact_mod_cast hn1:(1:ℝ)≤ n).trans ht.1,ht.2⟩
    rw[setIntegral_indicator measurableSet_Icc,Set.inter_eq_right.2 hsub]
    have hdiv_eq:∀t:ℝ,h n/(t:ℂ)=h n*((t⁻¹:ℝ):ℂ):=fun t=> by
     rw[div_eq_mul_inv,Complex.ofReal_inv]
    simp_rw[hdiv_eq]
    rw[integral_const_mul]
    congr 1
    have hint_r:∫ a in Set.Icc (n:ℝ) y,a⁻¹=Real.log (y/(n:ℝ)):=by
     rw[MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hn_le_y,
       integral_inv_of_pos hn_pos hy_pos]
    rw[← hint_r]
    exact(integral_ofReal (f:=fun a:ℝ=> a⁻¹)).symm
   have hintegrable_ind:∀n∈Finset.Icc 1 ⌊y⌋₊,
     IntegrableOn (Set.indicator (Set.Icc (n:ℝ) y) (fun t:ℝ=> h n/(t:ℂ))) (Set.Icc (1:ℝ) y):=by
    intro n hn
    rw[integrableOn_indicator_iff measurableSet_Icc]
    refine IntegrableOn.of_bound ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top) ?_ 1 ?_
    ·exact(continuousOn_const.div (Complex.continuous_ofReal.continuousOn) (fun t ht=> by
      have:(1:ℝ)≤ t:=ht.2.1;exact_mod_cast (by linarith:t≠0))).aestronglyMeasurable
       (measurableSet_Icc.inter measurableSet_Icc)
    ·filter_upwards [ae_restrict_mem (measurableSet_Icc.inter measurableSet_Icc)] with t ht
     have ht1:1≤ t:=ht.2.1
     rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
     exact(div_le_one (by linarith)).2 ((hh_bd n).trans ht1)
   rw[hrew,Finset.sum_congr rfl hint_n,← integral_finset_sum _ hintegrable_ind]
   refine setIntegral_congr_fun measurableSet_Icc fun t ht=> ?_
   have ht_pos:0< t:=lt_of_lt_of_le zero_lt_one ht.1
   have hS_t:S t=∑n∈(Finset.Icc 1 ⌊y⌋₊).filter (fun n:ℕ=> (n:ℝ)≤ t),h n:=by
    simp only[S];congr 1;ext n
    simp only[Finset.mem_Icc,Finset.mem_filter]
    constructor
    ·intro ⟨h1,h2⟩
     exact⟨⟨h1,h2.trans (Nat.floor_mono ht.2)⟩,(Nat.cast_le.2 h2).trans (Nat.floor_le ht_pos.le)⟩
    ·intro ⟨⟨h1,_⟩,hle⟩
     exact⟨h1,Nat.le_floor hle⟩
   rw[hS_t,Finset.sum_div,Finset.sum_filter]
   refine Finset.sum_congr rfl fun n _=> ?_
   by_cases hnt:(n:ℝ)≤ t
   ·simp[Set.indicator,Set.mem_Icc,hnt,ht.2]
   ·simp[Set.indicator,Set.mem_Icc,hnt]
  have hnorm_id:‖S y‖*Real.log y≤ ‖L y‖+∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=by
   have htri:‖S y*(Real.log y:ℂ)‖≤ ‖L y‖+‖S y*(Real.log y:ℂ) -L y‖:=by
    have:S y*(Real.log y:ℂ)=L y+(S y*(Real.log y:ℂ) -L y):=by ring
    conv_lhs=> rw[this]
    exact norm_add_le _ _
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hlogy_pos.le,heq_int]at htri
   have h2:‖∫ t in Set.Icc (1:ℝ) y,S t/(t:ℂ)‖≤ ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=by
    calc ‖∫ t in Set.Icc (1:ℝ) y,S t/(t:ℂ)‖
        ≤ ∫ t in Set.Icc (1:ℝ) y,‖S t/(t:ℂ)‖:=norm_integral_le_integral_norm _
      _=∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht=> ?_
          rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[ht.1])]
   linarith
  calc ‖S y‖/y ^2=(‖S y‖*Real.log y)/(y ^2*Real.log y):=by field_simp[hy_pos.ne',hlogy_pos.ne']
    _≤ (‖L y‖+∫ t in Set.Icc (1:ℝ) y,‖S t‖/t)/(y ^2*Real.log y):=
        div_le_div_of_nonneg_right hnorm_id (by positivity)
    _=‖L y‖/(y ^2*Real.log y)+(1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=by ring
 have hint_S:IntegrableOn (fun y:ℝ=> ‖S y‖/y ^2) (Set.Icc (Real.exp 2) x):=by
  refine IntegrableOn.of_bound measure_Icc_lt_top (hS_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  rw[Real.norm_of_nonneg (by positivity)]
  calc ‖S y‖/y ^2≤ y/y ^2:=by gcongr;exact hS_le y hy_pos.le
    _=1/y:=by field_simp[hy_pos.ne']
    _≤ 1:=(div_le_one hy_pos).2 (by linarith[Real.add_one_le_exp 2,hy.1])
 have hint_L:IntegrableOn (fun y:ℝ=> ‖L y‖/(y ^2*Real.log y)) (Set.Icc (Real.exp 2) x):=by
  refine IntegrableOn.of_bound measure_Icc_lt_top
   (hL_meas.div ((measurable_id.pow_const 2).mul Real.measurable_log)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  have hy1:1≤ y:=by linarith[Real.add_one_le_exp 2,hy.1]
  have hlogy_pos:0< Real.log y:=by
   have:=Real.log_le_log he2_pos hy.1;rw[Real.log_exp]at this;linarith
  rw[Real.norm_of_nonneg (by positivity)]
  calc ‖L y‖/(y ^2*Real.log y)≤ (y*Real.log y)/(y ^2*Real.log y):=by gcongr;exact hL_le y hy1
    _=1/y:=by field_simp[hy_pos.ne',hlogy_pos.ne']
    _≤ 1:=(div_le_one hy_pos).2 hy1
 have hint_T:IntegrableOn (fun y:ℝ=> (1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t)
   (Set.Icc (Real.exp 2) x):=by
  have hm:Measurable (fun y:ℝ=> ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t):=by
   let G:ℝ → ℝ → ℝ:=fun y t=> Set.indicator {p:ℝ×ℝ | 1≤ p.2∧p.2≤ p.1} (fun p=> ‖S p.2‖/p.2) (y,t)
   have heq:(fun y:ℝ=> ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t)=fun y=> ∫ t:ℝ,G y t:=by
    funext y;rw[← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t=> ?_)
    simp[G,Set.indicator,Set.mem_Icc]
   rw[heq]
   have hmeas_set:MeasurableSet {p:ℝ×ℝ | 1≤ p.2∧p.2≤ p.1}:=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
   have hsm:StronglyMeasurable (Function.uncurry G):=
    ((hS_meas.comp measurable_snd).div measurable_snd |>.indicator hmeas_set).stronglyMeasurable
   exact hsm.integral_prod_right.measurable
  refine IntegrableOn.of_bound measure_Icc_lt_top
   (((measurable_const.div ((measurable_id.pow_const 2).mul Real.measurable_log)).mul hm)).aestronglyMeasurable x ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  have hlogy_ge2:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
  have hnn:0≤ ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t:=setIntegral_nonneg measurableSet_Icc fun t ht=> by
   have:0< t:=lt_of_lt_of_le zero_lt_one ht.1;positivity
  rw[Real.norm_of_nonneg (by positivity)]
  have hinner:∫ t in Set.Icc (1:ℝ) y,‖S t‖/t≤ y:=by
   calc ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t
       ≤ ∫ _t in Set.Icc (1:ℝ) y,(1:ℝ):=by
         refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun t ht=> ?_
         · refine IntegrableOn.of_bound measure_Icc_lt_top (hS_meas.div measurable_id).aestronglyMeasurable 1 ?_
           filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
           rw[Real.norm_of_nonneg (by have:0< t:=lt_of_lt_of_le zero_lt_one ht.1;positivity)]
           exact(div_le_one (lt_of_lt_of_le zero_lt_one ht.1)).2 (hS_le t (by linarith[ht.1]))
         · exact(div_le_one (lt_of_lt_of_le zero_lt_one ht.1)).2 (hS_le t (by linarith[ht.1]))
     _=y -1:=by rw[setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith[Real.add_one_le_exp 2,hy.1])];ring
     _≤ y:=by linarith
  calc(1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t
      ≤ (1/(y ^2*2))*y:=mul_le_mul (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hinner hnn (by positivity)
    _≤ x:=by
        have:1≤ y:=by linarith[Real.add_one_le_exp 2,hy.1]
        have:(1/(y ^2*2))*y≤ 1:=by
          rw[one_div_mul_eq_div,div_le_one (by positivity)];nlinarith
        linarith[Real.add_one_le_exp 4]
 have hJ_le:=setIntegral_mono_on hint_S (hint_L.add hint_T) measurableSet_Icc (fun y hy=> hpt_id y hy.1)
 simp only[Pi.add_apply]at hJ_le
 rw[integral_add hint_L hint_T]at hJ_le
 have hT_bound:∫ y in Set.Icc (Real.exp 2) x,(1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t≤
   8+(1/2:ℝ)*∫ y in Set.Icc (Real.exp 2) x,‖S y‖/y ^2:=by
  have hsplit_inner:∀y∈Set.Icc (Real.exp 2) x,
    (1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t≤
     8/y ^2+(1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t:=by
   intro y hy
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   have hlogy_ge2:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
   have hunion:Set.Icc (1:ℝ) y=Set.Ico (1:ℝ) (Real.exp 2)∪Set.Icc (Real.exp 2) y:=by
    ext t;simp only[Set.mem_Icc,Set.mem_union,Set.mem_Ico]
    constructor
    ·intro ⟨h1,h2⟩
     by_cases ht:t< Real.exp 2
     ·exact Or.inl ⟨h1,ht⟩
     ·exact Or.inr ⟨not_lt.1 ht,h2⟩
    ·rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
     ·exact⟨h1,h2.le.trans hy.1⟩
     ·exact⟨(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans h1,h2⟩
   have hdisj:Disjoint (Set.Ico (1:ℝ) (Real.exp 2)) (Set.Icc (Real.exp 2) y):=by
    rw[Set.disjoint_left];intro t h1 h2;linarith[h1.2,h2.1]
   have hint_St:∀a b:ℝ,1≤ a → IntegrableOn (fun t:ℝ=> ‖S t‖/t) (Set.Icc a b):=fun a b ha=> by
    refine IntegrableOn.of_bound measure_Icc_lt_top (hS_meas.div measurable_id).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_pos:0< t:=by linarith[ht.1]
    rw[Real.norm_of_nonneg (by positivity)]
    exact(div_le_one ht_pos).2 (hS_le t ht_pos.le)
   rw[hunion,setIntegral_union hdisj measurableSet_Icc
    ((hint_St 1 (Real.exp 2) le_rfl).mono_set Set.Ico_subset_Icc_self)
    (hint_St (Real.exp 2) y (by linarith[Real.add_one_le_exp 2])),mul_add]
   have hfirst:(1/(y ^2*Real.log y))*∫ t in Set.Ico (1:ℝ) (Real.exp 2),‖S t‖/t≤ 8/y ^2:=by
    have h1:∫ t in Set.Ico (1:ℝ) (Real.exp 2),‖S t‖/t≤ Real.exp 2:=by
     calc ∫ t in Set.Ico (1:ℝ) (Real.exp 2),‖S t‖/t
         ≤ ∫ _t in Set.Ico (1:ℝ) (Real.exp 2),(1:ℝ):=by
           refine setIntegral_mono_on ((hint_St 1 (Real.exp 2) le_rfl).mono_set Set.Ico_subset_Icc_self)
             (integrableOn_const (by simp)) measurableSet_Ico fun t ht=>
             (div_le_one (by linarith[ht.1])).2 (hS_le t (by linarith[ht.1]))
       _=Real.exp 2 -1:=by
           rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ico_of_le (by linarith[Real.add_one_le_exp 2])];ring
       _≤ Real.exp 2:=by linarith
    have hnn:0≤ ∫ t in Set.Ico (1:ℝ) (Real.exp 2),‖S t‖/t:=
     setIntegral_nonneg measurableSet_Ico fun t ht=> by
      have:0< t:=by linarith[ht.1]
      positivity
    calc(1/(y ^2*Real.log y))*∫ t in Set.Ico (1:ℝ) (Real.exp 2),‖S t‖/t
        ≤ (1/(y ^2*1))*8:=mul_le_mul (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (h1.trans he2_le8) hnn (by positivity)
      _=8/y ^2:=by ring
   linarith
  set K:=Set.Icc (Real.exp 2) x
  have hK_meas:MeasurableSet K:=measurableSet_Icc
  let F:ℝ×ℝ → ℝ:=fun yt=>
   if yt.2≤ yt.1 then (1/(yt.1 ^2*Real.log yt.1))*(‖S yt.2‖/yt.2) else 0
  have hF_int:Integrable F ((volume.restrict K).prod (volume.restrict K)):=by
   have hmeas_F:Measurable F:=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
     ((measurable_const.div ((measurable_fst.pow_const 2).mul (Real.measurable_log.comp measurable_fst))).mul
      ((hS_meas.comp measurable_snd).div measurable_snd)) measurable_const
   have hfin:(volume.prod volume) (K×ˢ K)< ⊤:=by
    rw[Measure.prod_prod];exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
   rw[Measure.prod_restrict]
   refine IntegrableOn.of_bound hfin hmeas_F.aestronglyMeasurable 1 ?_
   filter_upwards [ae_restrict_mem (hK_meas.prod hK_meas)] with yt hyt
   simp only[F]
   split_ifs
   ·have hy_pos:0< yt.1:=lt_of_lt_of_le he2_pos hyt.1.1
    have ht_pos:0< yt.2:=lt_of_lt_of_le he2_pos hyt.2.1
    have hlogy:2≤ Real.log yt.1:=by have:=Real.log_le_log he2_pos hyt.1.1;rwa[Real.log_exp]at this
    rw[Real.norm_of_nonneg (by positivity)]
    have h1:1/(yt.1 ^2*Real.log yt.1)≤ 1:=by
     rw[div_le_one (by positivity)];nlinarith[Real.add_one_le_exp 2,hyt.1.1]
    have h2:‖S yt.2‖/yt.2≤ 1:=(div_le_one ht_pos).2 (hS_le yt.2 ht_pos.le)
    nlinarith[div_nonneg (norm_nonneg (S yt.2)) ht_pos.le]
   ·simp
  have hswap:∫ y in K,(1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t=
    ∫ t in K,(‖S t‖/t)*∫ y in Set.Icc t x,1/(y ^2*Real.log y):=by
   have hlhs:∫ y in K,(1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t=
     ∫ y in K,∫ t in K,F (y,t):=by
    refine setIntegral_congr_fun hK_meas fun y hy=> ?_
    have hsub:Set.Icc (Real.exp 2) y⊆K:=fun t ht=> ⟨ht.1,ht.2.trans hy.2⟩
    rw[← integral_const_mul,← Set.inter_eq_right.2 hsub,← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun hK_meas fun t ht=> ?_
    simp only[F,Set.indicator,Set.mem_Icc,ht.1,true_and]
   have hrhs:∫ t in K,(‖S t‖/t)*∫ y in Set.Icc t x,1/(y ^2*Real.log y)=
     ∫ t in K,∫ y in K,F (y,t):=by
    refine setIntegral_congr_fun hK_meas fun t ht=> ?_
    have hsub:Set.Icc t x⊆K:=fun y hy=> ⟨ht.1.trans hy.1,hy.2⟩
    rw[← integral_const_mul,← Set.inter_eq_right.2 hsub,← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun hK_meas fun y hy=> ?_
    simp only[F,Set.indicator,Set.mem_Icc,hy.2,and_true]
    split_ifs<;> ring
   rw[hlhs,hrhs,integral_integral_swap hF_int]
  have htail_y:∀t∈K,∫ y in Set.Icc t x,1/(y ^2*Real.log y)≤ 1/(2*t):=by
   intro t ht
   have ht_pos:0< t:=lt_of_lt_of_le he2_pos ht.1
   have hlogt:2≤ Real.log t:=by have:=Real.log_le_log he2_pos ht.1;rwa[Real.log_exp]at this
   calc ∫ y in Set.Icc t x,1/(y ^2*Real.log y)
       ≤ ∫ y in Set.Icc t x,(1/2)*y ^(-2:ℝ):=by
         refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun y hy=> ?_
         · refine IntegrableOn.of_bound measure_Icc_lt_top
             (measurable_const.div ((measurable_id.pow_const 2).mul Real.measurable_log)).aestronglyMeasurable 1 ?_
           filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
           have hy_pos:0< y:=lt_of_lt_of_le ht_pos hy.1
           have hlogy:2≤ Real.log y:=hlogt.trans (Real.log_le_log ht_pos hy.1)
           rw[Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
           nlinarith[Real.add_one_le_exp 2,ht.1,hy.1]
         · exact ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_id.rpow_const fun y hy=> Or.inl (lt_of_lt_of_le ht_pos hy.1).ne'))
         · have hy_pos:0< y:=lt_of_lt_of_le ht_pos hy.1
           have hlogy:2≤ Real.log y:=hlogt.trans (Real.log_le_log ht_pos hy.1)
           rw[Real.rpow_neg hy_pos.le,Real.rpow_two,one_div_mul_eq_div,← one_div,div_div]
           exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
     _=(1/2)*(1/t -1/x):=by
         rw[integral_const_mul,MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.2,
             integral_rpow (Or.inr ⟨by norm_num,by rw[Set.uIcc_of_le ht.2];intro h;linarith[h.1]⟩)]
         norm_num;rw[Real.rpow_neg_one,Real.rpow_neg_one];ring
     _≤ 1/(2*t):=by
         have:0≤ 1/x:=div_nonneg zero_le_one (lt_of_lt_of_le he2_pos he2_le_x).le
         linarith[show(1/2)*(1/t)=1/(2*t) by ring]
  have h8_int:∫ y in K,8/y ^2≤ 8:=by
   calc ∫ y in K,8/y ^2
       =8*∫ y in K,y ^(-2:ℝ):=by
         rw[← integral_const_mul];refine setIntegral_congr_fun hK_meas fun y hy=> ?_
         have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
         rw[Real.rpow_neg hy_pos.le,Real.rpow_two,div_eq_mul_inv]
     _=8*(1/Real.exp 2 -1/x):=by
         rw[MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he2_le_x,
             integral_rpow (Or.inr ⟨by norm_num,by rw[Set.uIcc_of_le he2_le_x];intro h;linarith[h.1]⟩)]
         norm_num;rw[Real.rpow_neg_one,Real.rpow_neg_one];ring
     _≤ 8:=by
         have h1:1/Real.exp 2≤ 1:=(div_le_one he2_pos).2 (by linarith[Real.add_one_le_exp 2])
         have h2:0≤ 1/x:=div_nonneg zero_le_one (lt_of_lt_of_le he2_pos he2_le_x).le
         linarith
  have hint_8:IntegrableOn (fun y:ℝ=> 8/y ^2) K:=
   (ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_id.pow 2)
    (fun y hy=> (pow_pos (lt_of_lt_of_le he2_pos hy.1) 2).ne')))
  have hint_sec:IntegrableOn (fun y:ℝ=> (1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t) K:=by
   refine IntegrableOn.congr_fun hF_int.integral_prod_left (fun y hy=> ?_) hK_meas
   have hsub:Set.Icc (Real.exp 2) y⊆K:=fun t ht=> ⟨ht.1,ht.2.trans hy.2⟩
   symm
   rw[← integral_const_mul,← Set.inter_eq_right.2 hsub,← setIntegral_indicator measurableSet_Icc]
   refine setIntegral_congr_fun hK_meas fun t ht=> ?_
   simp only[F,Set.indicator,Set.mem_Icc,ht.1,true_and]
  calc ∫ y in K,(1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t
      ≤ ∫ y in K,(8/y ^2+(1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t):=
        setIntegral_mono_on hint_T (hint_8.add hint_sec) hK_meas hsplit_inner
    _=(∫ y in K,8/y ^2)+∫ t in K,(‖S t‖/t)*∫ y in Set.Icc t x,1/(y ^2*Real.log y):=by
        rw[integral_add hint_8 hint_sec,hswap]
    _≤ 8+∫ t in K,(1/2:ℝ)*(‖S t‖/t ^2):=by
        refine add_le_add h8_int (setIntegral_mono_on ?_ (hint_S.const_mul _) hK_meas fun t ht=> ?_)
        · refine IntegrableOn.congr_fun hF_int.integral_prod_right (fun t ht=> ?_) hK_meas
          have hsub:Set.Icc t x⊆K:=fun y hy=> ⟨ht.1.trans hy.1,hy.2⟩
          symm
          rw[← integral_const_mul,← Set.inter_eq_right.2 hsub,← setIntegral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun hK_meas fun y hy=> ?_
          simp only[F,Set.indicator,Set.mem_Icc,hy.2,and_true];split_ifs<;> ring
        · have ht_pos:0< t:=lt_of_lt_of_le he2_pos ht.1
          calc(‖S t‖/t)*∫ y in Set.Icc t x,1/(y ^2*Real.log y)
              ≤ (‖S t‖/t)*(1/(2*t)):=mul_le_mul_of_nonneg_left (htail_y t ht) (by positivity)
            _=(1/2:ℝ)*(‖S t‖/t ^2):=by ring
    _=8+(1/2:ℝ)*∫ y in K,‖S y‖/y ^2:=by rw[integral_const_mul]
 linarith
private lemma tsum_rpow_neg_one_add_le(α:ℝ) (hα:0< α) (hα1:α≤ 1):
  Summable (fun n:ℕ=> if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)∧
  (∑' n:ℕ,if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)≤ 2/α:=by
 have hsumm:Summable (fun n:ℕ=> (n:ℝ) ^(-(1+α))):=by
  have:=Real.summable_nat_rpow_inv.2 (by linarith:1< 1+α)
  simpa[Real.rpow_neg (Nat.cast_nonneg _)] using this
 have hsumm_ite:Summable (fun n:ℕ=> if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=
  hsumm.of_nonneg_of_le (fun _=> by split_ifs<;> positivity) (fun n=> by split_ifs<;> [exact le_rfl;positivity])
 refine⟨hsumm_ite,?_⟩
 have hpart:∀N:ℕ,1≤ N →
   ∑n∈Finset.Icc 1 N,(n:ℝ) ^(-(1+α))≤ 1+1/α:=by
  intro N hN
  have hsplit:∑n∈Finset.Icc 1 N,(n:ℝ) ^(-(1+α))=
    1+∑n∈Finset.Icc 2 N,(n:ℝ) ^(-(1+α)):=by
   have hI:Finset.Icc 1 N=insert 1 (Finset.Icc 2 N):=by
    ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
   rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)];simp
  rw[hsplit]
  have hstep:∀n:ℕ,2≤ n →
    (n:ℝ) ^(-(1+α))≤ (((n -1:ℕ):ℝ) ^(-α) -(n:ℝ) ^(-α))/α:=by
   intro n hn
   have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
   have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
   have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
   have hint:∫ t in ((n -1:ℕ):ℝ)..(n:ℝ),t ^(-(1+α))=
     (((n -1:ℕ):ℝ) ^(-α) -(n:ℝ) ^(-α))/α:=by
    rw[integral_rpow (Or.inr ⟨by linarith,fun h=> by
      rw[Set.uIcc_of_le (by rw[hcast];linarith)]at h
      linarith[h.1]⟩)]
    have heq:-(1+α)+1=-α:=by ring
    rw[heq];ring
   rw[← hint]
   have hmono:∫ _t in ((n -1:ℕ):ℝ)..(n:ℝ),(n:ℝ) ^(-(1+α))≤
     ∫ t in ((n -1:ℕ):ℝ)..(n:ℝ),t ^(-(1+α)):=by
    refine intervalIntegral.integral_mono_on (by rw[hcast];linarith) intervalIntegrable_const ?_ fun t ht=> ?_
    ·exact(continuousOn_id.rpow_const fun t ht=> Or.inl (by
      have:((n -1:ℕ):ℝ)≤ t:=by
       rw[Set.uIcc_of_le (by rw[hcast];linarith)]at ht;exact ht.1
      simp only[id_eq];linarith)).intervalIntegrable
    ·exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hnm1_pos ht.1) ht.2 (by linarith)
   rw[intervalIntegral.integral_const,smul_eq_mul]at hmono
   have hsub1:(n:ℝ) -((n -1:ℕ):ℝ)=1:=by rw[hcast];ring
   rw[hsub1,one_mul]at hmono
   exact hmono
  have hsum2:∑n∈Finset.Icc 2 N,(n:ℝ) ^(-(1+α))≤ 1/α:=by
   calc∑n∈Finset.Icc 2 N,(n:ℝ) ^(-(1+α))
       ≤∑n∈Finset.Icc 2 N,((((n -1:ℕ):ℝ) ^(-α) -(n:ℝ) ^(-α))/α):=
         Finset.sum_le_sum fun n hn=> hstep n (Finset.mem_Icc.mp hn).1
     _=(1/α)*∑n∈Finset.Icc 2 N,(((n -1:ℕ):ℝ) ^(-α) -(n:ℝ) ^(-α)):=by
         rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=> by ring
     _=(1/α)*(1 -(N:ℝ) ^(-α)):=by
         congr 1
         have htel:∀k:ℕ,1≤ k →
             ∑n∈Finset.Icc 2 k,(((n -1:ℕ):ℝ) ^(-α) -(n:ℝ) ^(-α))=1 -(k:ℝ) ^(-α):=by
           intro k hk
           induction k with
           | zero=> omega
           | succ j ih=>
             by_cases hj:j=0
             · subst hj;simp
             · have hI:Finset.Icc 2 (j+1)=insert (j+1) (Finset.Icc 2 j):=by
                 ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
               rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
               simp only[Nat.add_sub_cancel];ring
         exact htel N hN
     _≤ 1/α:=by
         have:0≤ (N:ℝ) ^(-α):=by positivity
         nlinarith[one_div_pos.2 hα]
  linarith
 have h1:(∑' n:ℕ,if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)≤ 1+1/α:=by
  refine hsumm_ite.tsum_le_of_sum_range_le fun M=> ?_
  calc∑n∈Finset.range M,(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)
      ≤∑n∈Finset.Icc 1 (max M 1),(n:ℝ) ^(-(1+α)):=by
        rw[← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> by positivity)
        intro n hn;simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]at hn ⊢;omega
    _≤ 1+1/α:=hpart (max M 1) (le_max_right M 1)
 have h1_le:1≤ 1/α:=(one_le_div hα).2 hα1
 linarith[show 1/α+1/α=2/α by ring]
set_option maxHeartbeats 1600000 in
private lemma smooth_Z_and_log_sq_bounds
  (x:ℝ) (hx:Real.exp 16≤ x):
  let P_x:=(Finset.Icc 5 ⌊x⌋₊).filter Nat.Prime
  (Summable (fun n:ℕ=> if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0)∧
   (∑' n:ℕ,if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0)≤ Real.exp 24*Real.log x)∧
  (∀α:ℝ,0< α → α≤ 1 →
   Summable (fun n:ℕ=> if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)∧
   (∑' n:ℕ,if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)≤
    64*Real.exp 24*(min (Real.log x) (1/α)) ^3):=by
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 16) hx
 have hlogx_ge:16≤ Real.log x:=by
  have:=Real.log_le_log (Real.exp_pos 16) hx;rwa[Real.log_exp]at this
 have hN3:3≤ ⌊x⌋₊:=Nat.le_floor (by norm_num;linarith[Real.add_one_le_exp 16])
 set P_x:=(Finset.Icc 5 ⌊x⌋₊).filter Nat.Prime
 have hP_pr:∀p∈P_x,Nat.Prime p:=fun p hp=> (Finset.mem_filter.mp hp).2
 have hP_ge5:∀p∈P_x,5≤ p:=fun p hp=> (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
 have hZ1_euler:=euler_prod_eq_tsum P_x hP_pr (fun n=> ((1/(n:ℝ):ℝ):ℂ)) (by simp)
  (fun m n _=> by push_cast;ring)
  (fun p hp=> by
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
   have h1:(fun k:ℕ=> ‖((1/((p ^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=> (1/(p:ℝ)) ^k:=by
    funext k;rw[Complex.norm_real,Real.norm_of_nonneg (by positivity),Nat.cast_pow,one_div_pow]
   rw[h1];exact summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];exact_mod_cast (hP_pr p hp).one_lt))
 have hZ1_summ:Summable (fun n:ℕ=> if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0):=by
  refine hZ1_euler.1.congr fun n=> ?_
  split_ifs<;> simp[Complex.norm_real,Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
 have hZ1_le:(∑' n:ℕ,if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0)≤ Real.exp 24*Real.log x:=by
  have hprod_eq:((∏p∈P_x,(1 -1/(p:ℝ))⁻¹:ℝ):ℂ)=
    ((∑' n:ℕ,if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0:ℝ):ℂ):=by
   rw[Complex.ofReal_prod,Complex.ofReal_tsum]
   have h1:∀p∈P_x,(((1 -1/(p:ℝ))⁻¹:ℝ):ℂ)=∑' k:ℕ,((1/((p ^k:ℕ):ℝ):ℝ):ℂ):=by
    intro p hp
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
    have hr_lt:1/(p:ℝ)< 1:=by rw[div_lt_one hp_pos];exact_mod_cast (hP_pr p hp).one_lt
    rw[← tsum_geometric_of_lt_one (by positivity) hr_lt,Complex.ofReal_tsum]
    refine tsum_congr fun k=> by simp[one_div_pow]
   rw[Finset.prod_congr rfl h1,hZ1_euler.2]
   refine tsum_congr fun n=> by split_ifs<;> simp
  have hreal_eq:∑' n:ℕ,(if isSmoothP P_x n then (1:ℝ)/(n:ℝ) else 0)=
    ∏p∈P_x,(1 -1/(p:ℝ))⁻¹:=(Complex.ofReal_injective hprod_eq).symm
  rw[hreal_eq]
  have hfac:∀p∈P_x,(1 -1/(p:ℝ))⁻¹≤ Real.exp (1/(p:ℝ)+2/(p:ℝ) ^2):=by
   intro p hp
   have hp5:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hP_ge5 p hp
   have hrew:(1 -1/(p:ℝ))⁻¹=1+1/((p:ℝ) -1):=by
    field_simp[(by linarith:(p:ℝ)≠0),(by linarith:(p:ℝ) -1≠0)];ring
   rw[hrew]
   have hle:1/((p:ℝ) -1)≤ 1/(p:ℝ)+2/(p:ℝ) ^2:=by
    rw[div_add_div _ _ (by linarith) (by positivity),div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
   linarith[Real.add_one_le_exp (1/(p:ℝ)+2/(p:ℝ) ^2)]
  calc∏p∈P_x,(1 -1/(p:ℝ))⁻¹
      ≤∏p∈P_x,Real.exp (1/(p:ℝ)+2/(p:ℝ) ^2):=
        Finset.prod_le_prod (fun p hp=> by
          have hp5:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hP_ge5 p hp
          have:1/(p:ℝ)< 1:=by rw[div_lt_one (by linarith)];linarith
          exact inv_nonneg.2 (by linarith)) hfac
    _=Real.exp (∑p∈P_x,(1/(p:ℝ)+2/(p:ℝ) ^2)):=(Real.exp_sum _ _).symm
    _≤ Real.exp (Real.log (Real.log x)+24):=by
        refine Real.exp_le_exp.2 ?_
        rw[Finset.sum_add_distrib]
        have h1:∑p∈P_x,(1:ℝ)/(p:ℝ)≤ Real.log (Real.log x)+20:=by
          have hsub:P_x⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime:=fun p hp=> by
            simp only[P_x,Finset.mem_filter,Finset.mem_Icc]at hp ⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
          have ha:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ)) hsub (fun _ _ _=> by positivity)
          have hb:=mertens_second_upper ⌊x⌋₊ hN3
          have hc:Real.log (Real.log (⌊x⌋₊:ℝ))≤ Real.log (Real.log x):=
            Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega:1< ⌊x⌋₊)))
              (Real.log_le_log (by exact_mod_cast (by omega:0< ⌊x⌋₊)) (Nat.floor_le hx_pos.le))
          linarith
        have h2:∑p∈P_x,2/(p:ℝ) ^2≤ 4:=by
          have hsub:P_x⊆Finset.Icc 2 ⌊x⌋₊:=fun p hp=> by
            simp only[P_x,Finset.mem_filter,Finset.mem_Icc]at hp ⊢;omega
          have hle_n:∑p∈P_x,2/(p:ℝ) ^2≤ 2*∑n∈Finset.Icc 2 ⌊x⌋₊,(1/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
            rw[Finset.mul_sum]
            refine(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)).trans
              (Finset.sum_le_sum fun n hn=> ?_)
            have hn2:2≤ n:=(Finset.mem_Icc.mp hn).1
            have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
            have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
            have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
            have hdiff:1/((n -1:ℕ):ℝ) -1/(n:ℝ)=1/(((n -1:ℕ):ℝ)*(n:ℝ)):=by
              field_simp[hn_pos.ne',hnm1_pos.ne'];linarith[hcast]
            rw[hdiff,mul_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hnm1_pos hn_pos) (by rw[hcast];nlinarith)
          have htel:∑n∈Finset.Icc 2 ⌊x⌋₊,(1/((n -1:ℕ):ℝ) -1/(n:ℝ))≤ 1:=by
            have h:∀k:ℕ,1≤ k →
                ∑n∈Finset.Icc 2 k,(1/((n -1:ℕ):ℝ) -1/(n:ℝ))=1 -1/(k:ℝ):=by
              intro k hk;induction k with
              | zero=> omega
              | succ j ih=>
                by_cases hj:j=0
                · subst hj;simp
                · have hI:Finset.Icc 2 (j+1)=insert (j+1) (Finset.Icc 2 j):=by
                    ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
                  rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
                  simp only[Nat.add_sub_cancel];ring
            rw[h ⌊x⌋₊ (by omega)];linarith[show(0:ℝ)≤ 1/(⌊x⌋₊:ℝ) by positivity]
          linarith
        linarith
    _=Real.exp 24*Real.log x:=by
        rw[Real.exp_add,Real.exp_log (by linarith)];ring
 refine⟨⟨hZ1_summ,hZ1_le⟩,fun α hα hα1=> ?_⟩
 by_cases hcase:1/Real.log x≤ α
 ·have hmin:min (Real.log x) (1/α)=1/α:=min_eq_right (by rw[div_le_iff₀ hα];have:=(div_le_iff₀ (by linarith)).1 hcase;linarith)
  rw[hmin]
  rcases tsum_rpow_neg_one_add_le α hα hα1 with⟨hs_rpow,hle_rpow⟩
  have hpt:∀n:ℕ,(if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)≤
    (4/α ^2)*(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=fun n=> by
   split_ifs with hn1 hn2
   ·have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hn1.1
    have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1.1)
    have h1:(α/2)*Real.log (n:ℝ)≤ Real.exp ((α/2)*Real.log (n:ℝ)):=by
     linarith[Real.add_one_le_exp ((α/2)*Real.log (n:ℝ))]
    have hsq:(α ^2/4)*(Real.log (n:ℝ)) ^2≤ (n:ℝ) ^α:=by
     have hexp2:(Real.exp ((α/2)*Real.log (n:ℝ))) ^2=(n:ℝ) ^α:=by
      rw[sq,← Real.exp_add,Real.rpow_def_of_pos hn_pos];congr 1;ring
     calc(α ^2/4)*(Real.log (n:ℝ)) ^2=((α/2)*Real.log (n:ℝ)) ^2:=by ring
       _≤ (Real.exp ((α/2)*Real.log (n:ℝ))) ^2:=sq_le_sq' (by nlinarith[Real.exp_pos ((α/2)*Real.log (n:ℝ))]) h1
       _=(n:ℝ) ^α:=hexp2
    have hsplit:(n:ℝ) ^(1+2*α)=(n:ℝ) ^α*(n:ℝ) ^(1+α):=by
     rw[← Real.rpow_add hn_pos];congr 1;ring
    rw[hsplit,Real.rpow_neg hn_pos.le,div_le_iff₀ (by positivity)]
    have hcancel:(n:ℝ) ^(1+α)*((n:ℝ) ^(1+α))⁻¹=1:=mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrew:(4/α ^2)*((n:ℝ) ^(1+α))⁻¹*((n:ℝ) ^α*(n:ℝ) ^(1+α))=(4/α ^2)*(n:ℝ) ^α:=by
     calc(4/α ^2)*((n:ℝ) ^(1+α))⁻¹*((n:ℝ) ^α*(n:ℝ) ^(1+α))
         =(4/α ^2)*(n:ℝ) ^α*((n:ℝ) ^(1+α)*((n:ℝ) ^(1+α))⁻¹):=by ring
       _=(4/α ^2)*(n:ℝ) ^α:=by rw[hcancel,mul_one]
    rw[hrew]
    have hmul:=mul_le_mul_of_nonneg_left hsq (by positivity:0≤ 4/α ^2)
    have hrew2:(4/α ^2)*((α ^2/4)*(Real.log (n:ℝ)) ^2)=(Real.log (n:ℝ)) ^2:=by
     field_simp[hα.ne']
    linarith
   ·exact absurd hn1.1 hn2
   ·positivity
   ·positivity
  have hs_sm:Summable (fun n:ℕ=> if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0):=
   (hs_rpow.mul_left (4/α ^2)).of_nonneg_of_le (fun _=> by split_ifs<;> positivity) hpt
  refine⟨hs_sm,?_⟩
  calc∑' n:ℕ,(if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)
      ≤∑' n:ℕ,(4/α ^2)*(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=
        hs_sm.tsum_le_tsum hpt (hs_rpow.mul_left _)
    _=(4/α ^2)*∑' n:ℕ,(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=tsum_mul_left
    _≤ (4/α ^2)*(2/α):=mul_le_mul_of_nonneg_left hle_rpow (by positivity)
    _=8*(1/α) ^3:=by rw[one_div_pow];ring
    _≤ 64*Real.exp 24*(1/α) ^3:=by
        have:(1:ℝ)≤ Real.exp 24:=Real.one_le_exp (by norm_num)
        have:0≤ (1/α) ^3:=by positivity
        nlinarith
 ·push_neg at hcase
  have hmin:min (Real.log x) (1/α)=Real.log x:=
   min_eq_left (by rw[le_div_iff₀ hα];have:=(lt_div_iff₀ (by linarith)).1 hcase;linarith)
  rw[hmin]
  have hlog_summ_C:=euler_prod_log_deriv_eq_tsum P_x hP_pr (fun n=> ((1/(n:ℝ):ℝ):ℂ)) (by simp)
   (fun m n _=> by push_cast;ring)
   (fun p hp=> by
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
    have h1:(fun k:ℕ=> ‖((1/((p ^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=> (1/(p:ℝ)) ^k:=by
     funext k;rw[Complex.norm_real,Real.norm_of_nonneg (by positivity),Nat.cast_pow,one_div_pow]
    rw[h1];exact summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];exact_mod_cast (hP_pr p hp).one_lt))
   (fun p hp=> by
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
    have hp5:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hP_ge5 p hp
    have h2p:Summable (fun k:ℕ=> (2*Real.log (p:ℝ))*(2/(p:ℝ)) ^k):=
     (summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)).mul_left _
    refine h2p.of_nonneg_of_le (fun _=> by
     have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith);positivity) fun k=> ?_
    rw[Complex.norm_real,Real.norm_of_nonneg (by positivity),Nat.cast_pow]
    have hk_le:(k:ℝ)≤ 2*(2:ℝ) ^k:=by exact_mod_cast (show k≤ 2*2 ^k by linarith[Nat.lt_two_pow_self (n:=k)])
    have hlog_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
    calc(k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ) ^k)
        ≤ (2*(2:ℝ) ^k)*Real.log (p:ℝ)*(1/(p:ℝ) ^k):=by gcongr
      _=(2*Real.log (p:ℝ))*(2/(p:ℝ)) ^k:=by rw[div_pow];ring)
   (fun p hp=> by
    have h:=(euler_factor_bounds p (hP_pr p hp) (hP_ge5 p hp) (fun _=> 1) rfl (fun _=> by simp) 1 (by simp)).1
    have heq:(∑' k:ℕ,((1/((p ^k:ℕ):ℝ):ℝ):ℂ))=
      ∑' k:ℕ,(1:ℂ)*((p:ℝ):ℂ) ^(-(k:ℂ)*1):=by
     refine tsum_congr fun k=> ?_
     rw[one_mul,mul_one,Complex.cpow_neg,Complex.cpow_natCast];push_cast;rw[one_div]
    rw[heq];exact norm_pos_iff.1 (by linarith))
  have hlog_sq_smooth:
    Summable (fun n:ℕ=> if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)∧
    (∑' n:ℕ,if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)≤
     64*Real.exp 24*(Real.log x) ^3:=by
   suffices∀Q:Finset ℕ,(∀p∈Q,Nat.Prime p∧5≤ p) →
     Summable (fun n:ℕ=> if isSmoothP Q n then (1:ℝ)/(n:ℝ) else 0)∧
     Summable (fun n:ℕ=> if isSmoothP Q n then Real.log (n:ℝ)/(n:ℝ) else 0)∧
     Summable (fun n:ℕ=> if isSmoothP Q n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)∧
     (∑' n:ℕ,if isSmoothP Q n then (1:ℝ)/(n:ℝ) else 0)=∏p∈Q,(1 -1/(p:ℝ))⁻¹∧
     (∑' n:ℕ,if isSmoothP Q n then Real.log (n:ℝ)/(n:ℝ) else 0)≤
      (∏p∈Q,(1 -1/(p:ℝ))⁻¹)*∑p∈Q,2*Real.log (p:ℝ)/(p:ℝ)∧
     (∑' n:ℕ,if isSmoothP Q n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)≤
      (∏p∈Q,(1 -1/(p:ℝ))⁻¹)*
       ((∑p∈Q,2*Real.log (p:ℝ)/(p:ℝ)) ^2+∑p∈Q,4*(Real.log (p:ℝ)) ^2/(p:ℝ)) by
    rcases this P_x (fun p hp=> ⟨hP_pr p hp,hP_ge5 p hp⟩) with⟨_,_,hs2,hZeq,_,hbd2⟩
    refine⟨hs2,hbd2.trans ?_⟩
    have hprod_le:∏p∈P_x,(1 -1/(p:ℝ))⁻¹≤ Real.exp 24*Real.log x:=by
     rw[← hZeq];exact hZ1_le
    have hS1:∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ)≤ 4*Real.log x:=by
     have hsub:P_x⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime:=fun p hp=> by
      simp only[P_x,Finset.mem_filter,Finset.mem_Icc]at hp ⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
     have h1:∑p∈P_x,Real.log (p:ℝ)/(p:ℝ)≤ Real.log x+4:=by
      refine(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=> by
       have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
       positivity)).trans ((sum_log_prime_div_le_exact ⌊x⌋₊ (by omega)).trans ?_)
      linarith[Real.log_le_log (by exact_mod_cast (by omega:0< ⌊x⌋₊)) (Nat.floor_le hx_pos.le)]
     have hrew:∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ)=2*∑p∈P_x,Real.log (p:ℝ)/(p:ℝ):=by
      rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=> by ring
     rw[hrew];linarith
    have hS2:∑p∈P_x,4*(Real.log (p:ℝ)) ^2/(p:ℝ)≤ 8*(Real.log x) ^2:=by
     calc∑p∈P_x,4*(Real.log (p:ℝ)) ^2/(p:ℝ)
         ≤∑p∈P_x,(2*Real.log x)*(2*Real.log (p:ℝ)/(p:ℝ)):=by
           refine Finset.sum_le_sum fun p hp=> ?_
           have hp_pr:=hP_pr p hp
           have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
           have hlogp_le:Real.log (p:ℝ)≤ Real.log x:=
             Real.log_le_log (by exact_mod_cast hp_pr.pos)
               ((Nat.cast_le.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hx_pos.le))
           have hrew:(2*Real.log x)*(2*Real.log (p:ℝ)/(p:ℝ))=4*Real.log x*Real.log (p:ℝ)/(p:ℝ):=by ring
           have hrew2:4*(Real.log (p:ℝ)) ^2/(p:ℝ)=4*Real.log (p:ℝ)*Real.log (p:ℝ)/(p:ℝ):=by ring
           rw[hrew,hrew2];gcongr
       _=(2*Real.log x)*∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ):=by rw[← Finset.mul_sum]
       _≤ (2*Real.log x)*(4*Real.log x):=mul_le_mul_of_nonneg_left hS1 (by linarith)
       _=8*(Real.log x) ^2:=by ring
    have hsum_nn:0≤ (∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ)) ^2+∑p∈P_x,4*(Real.log (p:ℝ)) ^2/(p:ℝ):=
     add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p hp=> by
      have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast (hP_pr p hp).one_le);positivity)
    have hsum1_nn:0≤∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ):=
     Finset.sum_nonneg fun p hp=> by
      have:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast (hP_pr p hp).one_le);positivity
    have hsq1:(∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ)) ^2≤ (4*Real.log x) ^2:=
     sq_le_sq' (by linarith) hS1
    calc(∏p∈P_x,(1 -1/(p:ℝ))⁻¹)*
            ((∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ)) ^2+∑p∈P_x,4*(Real.log (p:ℝ)) ^2/(p:ℝ))
        ≤ (Real.exp 24*Real.log x)*(24*(Real.log x) ^2):=
          mul_le_mul hprod_le (by linarith) hsum_nn (by positivity)
      _=24*Real.exp 24*(Real.log x) ^3:=by ring
      _≤ 64*Real.exp 24*(Real.log x) ^3:=by
          have:0≤ Real.exp 24*(Real.log x) ^3:=by positivity
          nlinarith
   intro Q hQ
   induction Q using Finset.induction_on with
   | empty=>
    have h0:(fun n:ℕ=> if isSmoothP ∅ n then (1:ℝ)/(n:ℝ) else 0)=fun n=> if n=1 then 1 else 0:=by
     funext n;by_cases hn:isSmoothP ∅ n
     ·rw[isSmoothP_empty_iff]at hn;subst hn;simp[isSmoothP_empty_iff]
     ·simp[hn,(isSmoothP_empty_iff n).not.1 hn]
    have h1:(fun n:ℕ=> if isSmoothP ∅ n then Real.log (n:ℝ)/(n:ℝ) else 0)=fun _=> 0:=by
     funext n;by_cases hn:isSmoothP ∅ n
     ·rw[isSmoothP_empty_iff]at hn;subst hn;simp[isSmoothP_empty_iff]
     ·simp[hn]
    have h2:(fun n:ℕ=> if isSmoothP ∅ n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)=fun _=> 0:=by
     funext n;by_cases hn:isSmoothP ∅ n
     ·rw[isSmoothP_empty_iff]at hn;subst hn;simp[isSmoothP_empty_iff]
     ·simp[hn]
    rw[h0,h1,h2]
    refine⟨summable_of_ne_finset_zero (s:={1}) (fun n hn=> by simp[Finset.mem_singleton.not.1 hn]),
     summable_zero,summable_zero,by simp,by simp,by simp⟩
   | insert p Q hp_not ih=>
    rcases hQ p (Finset.mem_insert_self p Q) with⟨hp_pr,hp5⟩
    have hp5_r:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hp5
    have hp_pos:(0:ℝ)< (p:ℝ):=by linarith
    have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
    rcases ih (fun q hq=> hQ q (Finset.mem_insert_of_mem hq)) with⟨hs0,hs1,hs2,hZeq,hbd1,hbd2⟩
    have hsum_p0:Summable (fun k:ℕ=> (1/(p:ℝ)) ^k):=
     summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)
    have hval_p0:∑' k:ℕ,(1/(p:ℝ)) ^k=(1 -1/(p:ℝ))⁻¹:=
     tsum_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)
    have hsum_p2:Summable (fun k:ℕ=> ((k:ℝ) ^2)*(1/(p:ℝ)) ^k):=by
     have hdom:Summable (fun k:ℕ=> (4:ℝ)*(2/(p:ℝ)) ^k):=
      (summable_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)).mul_left _
     refine hdom.of_nonneg_of_le (fun _=> by positivity) fun k=> ?_
     have hk2:(k:ℝ) ^2≤ 4*(2:ℝ) ^k:=by
      have hnat:k ^2≤ 4*2 ^k:=by
       induction k with
       | zero=> norm_num
       | succ m ih=>
        by_cases hm:m≤ 2
        ·interval_cases m<;> norm_num
        ·rw[pow_succ 2 m];nlinarith[Nat.lt_two_pow_self (n:=m)]
      exact_mod_cast hnat
     calc(k:ℝ) ^2*(1/(p:ℝ)) ^k≤ (4*(2:ℝ) ^k)*(1/(p:ℝ)) ^k:=by gcongr
       _=4*((2:ℝ)*(1/(p:ℝ))) ^k:=by rw[mul_pow];ring
       _=4*(2/(p:ℝ)) ^k:=by congr 2;ring
    have hsum_p1:Summable (fun k:ℕ=> (k:ℝ)*(1/(p:ℝ)) ^k):=
     hsum_p2.of_nonneg_of_le (fun _=> by positivity) fun k=> by
      by_cases hk:k=0
      ·subst hk;simp
      ·have:(1:ℝ)≤ (k:ℝ):=by exact_mod_cast (by omega:1≤ k)
       exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hval_p1:∑' k:ℕ,(k:ℝ)*(1/(p:ℝ)) ^k≤ (1 -1/(p:ℝ))⁻¹*(2/(p:ℝ)):=by
     have hsum_p1':Summable (fun b:ℕ=> ((b+1:ℕ):ℝ)*(1/(p:ℝ)) ^(b+1)):=
      hsum_p1.comp_injective (add_left_injective 1)
     rw[hsum_p1.tsum_eq_zero_add,hsum_p1'.tsum_eq_zero_add]
     simp only[Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul,pow_one]
     have htail:=(tsum_inv_pow_ge2 (p:ℝ) hp5_r).2
     have hshift:(∑' k:ℕ,((k+1+1:ℕ):ℝ)*(1/(p:ℝ)) ^(k+1+1))≤ 4/(p:ℝ) ^2:=by
      simpa only[add_assoc] using htail
     have hinv_ge1:(1:ℝ)≤ (1 -1/(p:ℝ))⁻¹:=
      (one_le_inv₀ (by rw[sub_pos,div_lt_one hp_pos];linarith)).2 (by linarith[show(0:ℝ)≤ 1/(p:ℝ) by positivity])
     have h4p:4/(p:ℝ) ^2≤ 1/(p:ℝ):=by
      rw[div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos];nlinarith
     have:1/(p:ℝ)+4/(p:ℝ) ^2≤ 2/(p:ℝ):=by linarith[show 2/(p:ℝ)=1/(p:ℝ)+1/(p:ℝ) by ring]
     nlinarith[show(0:ℝ)≤ 2/(p:ℝ) by positivity]
    have hval_p2:∑' k:ℕ,(k:ℝ) ^2*(1/(p:ℝ)) ^k≤ (1 -1/(p:ℝ))⁻¹*(4/(p:ℝ)):=by
     have hsum_p2':Summable (fun b:ℕ=> ((b+1:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(b+1)):=
      hsum_p2.comp_injective (add_left_injective 1)
     rw[hsum_p2.tsum_eq_zero_add,hsum_p2'.tsum_eq_zero_add]
     simp only[Nat.cast_zero,zero_pow (by norm_num:2≠0),zero_mul,zero_add,Nat.cast_one,one_pow,one_mul,pow_one]
     have htail2:∑' k:ℕ,((k+2:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(k+2)≤ 3/(p:ℝ):=by
      have h2p_lt1:2/(p:ℝ)< 1:=by rw[div_lt_one hp_pos];linarith
      have hdom:Summable (fun k:ℕ=> (5/(p:ℝ) ^2)*(2/(p:ℝ)) ^k):=
       (summable_geometric_of_lt_one (by positivity) h2p_lt1).mul_left _
      have hle:∀k:ℕ,((k+2:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(k+2)≤ (5/(p:ℝ) ^2)*(2/(p:ℝ)) ^k:=fun k=> by
       have hnat:(k+2) ^2≤ 5*2 ^k:=by
        induction k with
        | zero=> norm_num
        | succ m ih=>
         by_cases hm:m=0
         ·subst hm;norm_num
         ·by_cases hm1:m=1
          ·subst hm1;norm_num
          ·have h2m:2*m+5≤ 5*2 ^m:=by nlinarith[Nat.lt_two_pow_self (n:=m)]
           rw[pow_succ 2 m];nlinarith
       have hk2:((k+2:ℕ):ℝ) ^2≤ 5*(2:ℝ) ^k:=by exact_mod_cast hnat
       have hpow:(1/(p:ℝ)) ^(k+2)=(1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k:=by rw[pow_add,one_div_pow];ring
       rw[hpow]
       calc((k+2:ℕ):ℝ) ^2*((1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k)
           ≤ (5*(2:ℝ) ^k)*((1/(p:ℝ) ^2)*(1/(p:ℝ)) ^k):=by gcongr
         _=(5/(p:ℝ) ^2)*((2:ℝ)*(1/(p:ℝ))) ^k:=by rw[mul_pow];ring
         _=(5/(p:ℝ) ^2)*(2/(p:ℝ)) ^k:=by congr 2;ring
      have hsum_l:Summable (fun k:ℕ=> ((k+2:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(k+2)):=
       hdom.of_nonneg_of_le (fun _=> by positivity) hle
      calc∑' k:ℕ,((k+2:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(k+2)
          ≤∑' k:ℕ,(5/(p:ℝ) ^2)*(2/(p:ℝ)) ^k:=hsum_l.tsum_le_tsum hle hdom
        _=(5/(p:ℝ) ^2)*(1 -2/(p:ℝ))⁻¹:=by rw[tsum_mul_left,tsum_geometric_of_lt_one (by positivity) h2p_lt1]
        _≤ (5/(p:ℝ) ^2)*2:=by
            have hinv:(1 -2/(p:ℝ))⁻¹≤ 2:=by
              have:2/(p:ℝ)≤ 2/5:=by rw[div_le_div_iff₀ hp_pos (by norm_num)];linarith
              rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith
            exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _=10/(p:ℝ) ^2:=by ring
        _≤ 3/(p:ℝ):=by rw[div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos];nlinarith
     have hinv_ge1:(1:ℝ)≤ (1 -1/(p:ℝ))⁻¹:=
      (one_le_inv₀ (by rw[sub_pos,div_lt_one hp_pos];linarith)).2 (by linarith[show(0:ℝ)≤ 1/(p:ℝ) by positivity])
     have hshift:(∑' k:ℕ,((k+1+1:ℕ):ℝ) ^2*(1/(p:ℝ)) ^(k+1+1))≤ 3/(p:ℝ):=by
      simpa only[add_assoc] using htail2
     nlinarith[show 1/(p:ℝ)+3/(p:ℝ)=4/(p:ℝ) by ring,show(0:ℝ)≤ 4/(p:ℝ) by positivity]
    let e:ℕ → ℕ×ℕ:=fun n=> (n.factorization p,n/p ^(n.factorization p))
    have he_inj:Function.Injective e:=by
     intro n₁ n₂ heq;simp only[e,Prod.mk.injEq]at heq
     rw[← Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p),← Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p),heq.2,heq.1]
    have hbij_n:∀n:ℕ,isSmoothP (insert p Q) n →
      isSmoothP Q (n/p ^(n.factorization p))∧p ^(n.factorization p)*(n/p ^(n.factorization p))=n:=by
     intro n hn
     have hn_ne:n≠0:=Nat.one_le_iff_ne_zero.1 hn.1
     have hdvd:p ^(n.factorization p)∣n:=Nat.ordProj_dvd n p
     have hmul:p ^(n.factorization p)*(n/p ^(n.factorization p))=n:=Nat.mul_div_cancel' hdvd
     have hm1:1≤ n/p ^(n.factorization p):=Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (pow_pos hp_pr.pos _)
     have hndvd:¬p∣n/p ^(n.factorization p):=Nat.not_dvd_ordCompl hp_pr hn_ne
     refine⟨⟨hm1,fun q hq=> ?_⟩,hmul⟩
     have hq_pr:=Nat.prime_of_mem_primeFactors hq
     have hq_mem:=hn.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,(Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd),hn_ne⟩)
     rcases Finset.mem_insert.1 hq_mem with rfl|hqQ
     ·exact absurd (Nat.dvd_of_mem_primeFactors hq) hndvd
     ·exact hqQ
    have hlift:∀(f:ℕ → ℝ) (g:ℕ → ℝ),
      (∀k,0≤ f k) → (∀m,0≤ g m) → Summable f → Summable (fun m=> if isSmoothP Q m then g m else 0) →
      Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then f (n.factorization p)*g (n/p ^(n.factorization p)) else 0)∧
      (∑' n:ℕ,if isSmoothP (insert p Q) n then f (n.factorization p)*g (n/p ^(n.factorization p)) else 0)=
       (∑' k:ℕ,f k)*(∑' m:ℕ,if isSmoothP Q m then g m else 0):=by
     intro f g hf_nn hg_nn hf_s hg_s
     have hprod_s:Summable (fun km:ℕ×ℕ=> f km.1*(if isSmoothP Q km.2 then g km.2 else 0)):=
      hf_s.mul_of_nonneg hg_s hf_nn (fun m=> by
       dsimp only;split_ifs
       ·exact hg_nn m
       ·exact le_rfl)
     have hs_ins:Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then f (n.factorization p)*g (n/p ^(n.factorization p)) else 0):=by
      refine(hprod_s.comp_injective he_inj).of_nonneg_of_le (fun n=> by
       split_ifs
       ·exact mul_nonneg (hf_nn _) (hg_nn _)
       ·exact le_rfl) fun n=> ?_
      by_cases hn:isSmoothP (insert p Q) n
      ·rcases hbij_n n hn with⟨hm_sm,_⟩
       simp[e,hn,hm_sm]
      ·simp only[Function.comp_apply,e,if_neg hn]
       split_ifs
       ·exact mul_nonneg (hf_nn _) (hg_nn _)
       ·simp
     refine⟨hs_ins,?_⟩
     rw[Summable.tsum_mul_tsum hf_s hg_s hprod_s]
     refine tsum_eq_tsum_of_ne_zero_bij (fun km=> p ^km.1.1*km.1.2) ?_ ?_ ?_
     ·rintro⟨⟨k₁,m₁⟩,h₁⟩ ⟨⟨k₂,m₂⟩,h₂⟩ heq
      have hm₁_sm:isSmoothP Q m₁:=by by_contra h;simp[h]at h₁
      have hm₂_sm:isSmoothP Q m₂:=by by_contra h;simp[h]at h₂
      have hndvd₁:¬p∣m₁:=fun h=> hp_not (hm₁_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₁_sm.1⟩))
      have hndvd₂:¬p∣m₂:=fun h=> hp_not (hm₂_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm₂_sm.1⟩))
      dsimp only at heq
      have hk_eq:k₁=k₂:=by
       have hf1:(p ^k₁*m₁).factorization p=k₁:=by
        rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₁_sm.1),Finsupp.add_apply,
          hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₁,add_zero]
       have hf2:(p ^k₂*m₂).factorization p=k₂:=by
        rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm₂_sm.1),Finsupp.add_apply,
          hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd₂,add_zero]
       rw[← hf1,← hf2,heq]
      exact Subtype.ext (Prod.ext hk_eq (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos k₁) (hk_eq▸heq)))
     ·intro n hn
      simp only[Function.mem_support,ne_eq,ite_eq_right_iff]at hn
      have hn_sm:isSmoothP (insert p Q) n:=by by_contra h;exact hn (fun h'=> absurd h' h)
      rcases hbij_n n hn_sm with⟨hm_sm,hmul⟩
      refine⟨⟨(n.factorization p,n/p ^(n.factorization p)),?_⟩,hmul⟩
      simp only[Function.mem_support,ne_eq,if_pos hm_sm]
      intro hzero;exact hn (fun _=> hzero)
     ·rintro⟨⟨k,m⟩,hkm⟩
      have hm_sm:isSmoothP Q m:=by by_contra h;simp[h]at hkm
      have hndvd:¬p∣m:=fun h=> hp_not (hm_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,h,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
      have hpm_sm:isSmoothP (insert p Q) (p ^k*m):=by
       refine⟨Nat.mul_pos (pow_pos hp_pr.pos k) hm_sm.1,fun q hq=> ?_⟩
       have hq_pr:=Nat.prime_of_mem_primeFactors hq
       rcases hq_pr.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hq) with h1|h2
       ·exact Finset.mem_insert_self p Q |> fun h=> by
         rwa[(Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).1 (hq_pr.dvd_of_dvd_pow h1)]
       ·exact Finset.mem_insert_of_mem (hm_sm.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,h2,Nat.one_le_iff_ne_zero.1 hm_sm.1⟩))
      have hfac:(p ^k*m).factorization p=k:=by
       rw[Nat.factorization_mul (pow_pos hp_pr.pos _).ne' (Nat.one_le_iff_ne_zero.1 hm_sm.1),Finsupp.add_apply,
         hp_pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hndvd,add_zero]
      have hdiv:p ^k*m/p ^k=m:=Nat.mul_div_cancel_left m (pow_pos hp_pr.pos k)
      simp only[if_pos hm_sm,if_pos hpm_sm,hfac,hdiv]
    have h00:=hlift (fun k=> (1/(p:ℝ)) ^k) (fun m=> (1:ℝ)/(m:ℝ))
     (fun _=> by positivity) (fun _=> by positivity) hsum_p0 hs0
    have h10:=hlift (fun k=> (k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k) (fun m=> (1:ℝ)/(m:ℝ))
     (fun _=> by positivity) (fun _=> by positivity)
     (by simpa[mul_assoc] using hsum_p1.mul_left (Real.log (p:ℝ)) |>.congr fun k=> by ring) hs0
    have h01:=hlift (fun k=> (1/(p:ℝ)) ^k) (fun m=> Real.log (m:ℝ)/(m:ℝ))
     (fun _=> by positivity) (fun m=> by
      by_cases hm:m=0
      ·subst hm;simp
      ·have:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ m));positivity) hsum_p0 hs1
    have h20:=hlift (fun k=> ((k:ℝ)*Real.log (p:ℝ)) ^2*(1/(p:ℝ)) ^k) (fun m=> (1:ℝ)/(m:ℝ))
     (fun _=> by positivity) (fun _=> by positivity)
     (by simpa[mul_pow,mul_assoc] using hsum_p2.mul_left ((Real.log (p:ℝ)) ^2) |>.congr fun k=> by ring) hs0
    have h11:=hlift (fun k=> 2*(k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k) (fun m=> Real.log (m:ℝ)/(m:ℝ))
     (fun _=> by positivity) (fun m=> by
      by_cases hm:m=0
      ·subst hm;simp
      ·have:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ m));positivity)
     (by simpa[mul_assoc] using hsum_p1.mul_left (2*Real.log (p:ℝ)) |>.congr fun k=> by ring) hs1
    have h02:=hlift (fun k=> (1/(p:ℝ)) ^k) (fun m=> (Real.log (m:ℝ)) ^2/(m:ℝ))
     (fun _=> by positivity) (fun _=> by positivity) hsum_p0 hs2
    have hfn0:(fun n:ℕ=> if isSmoothP (insert p Q) n then (1:ℝ)/(n:ℝ) else 0)=
      fun n=> if isSmoothP (insert p Q) n then (1/(p:ℝ)) ^(n.factorization p)*((1:ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0:=by
     funext n;split_ifs with hn
     ·rcases hbij_n n hn with⟨_,hmul⟩
      conv_lhs=> rw[← hmul]
      rw[Nat.cast_mul,Nat.cast_pow,one_div_pow];ring
     ·rfl
    have hfn1:(fun n:ℕ=> if isSmoothP (insert p Q) n then Real.log (n:ℝ)/(n:ℝ) else 0)=
      fun n=> (if isSmoothP (insert p Q) n then (n.factorization p:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^(n.factorization p)*((1:ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0)+
       (if isSmoothP (insert p Q) n then (1/(p:ℝ)) ^(n.factorization p)*(Real.log ((n/p ^(n.factorization p):ℕ):ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0):=by
     funext n;split_ifs with hn
     ·rcases hbij_n n hn with⟨hm_sm,hmul⟩
      conv_lhs=> rw[← hmul]
      rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),Nat.cast_pow,Real.log_pow,one_div_pow];ring
     ·simp
    have hfn2:(fun n:ℕ=> if isSmoothP (insert p Q) n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)=
      fun n=> (if isSmoothP (insert p Q) n then ((n.factorization p:ℝ)*Real.log (p:ℝ)) ^2*(1/(p:ℝ)) ^(n.factorization p)*((1:ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0)+
       (if isSmoothP (insert p Q) n then 2*(n.factorization p:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^(n.factorization p)*(Real.log ((n/p ^(n.factorization p):ℕ):ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0)+
       (if isSmoothP (insert p Q) n then (1/(p:ℝ)) ^(n.factorization p)*((Real.log ((n/p ^(n.factorization p):ℕ):ℝ)) ^2/((n/p ^(n.factorization p):ℕ):ℝ)) else 0):=by
     funext n;split_ifs with hn
     ·rcases hbij_n n hn with⟨hm_sm,hmul⟩
      conv_lhs=> rw[← hmul]
      rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),Nat.cast_pow,Real.log_pow,one_div_pow];ring
     ·simp
    have hs0_ins:Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then (1:ℝ)/(n:ℝ) else 0):=hfn0▸h00.1
    have hs1_ins:Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then Real.log (n:ℝ)/(n:ℝ) else 0):=hfn1▸(h10.1.add h01.1)
    have hs2_ins:Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0):=hfn2▸((h20.1.add h11.1).add h02.1)
    have hprod_nn:0≤∏q∈Q,(1 -1/(q:ℝ))⁻¹:=Finset.prod_nonneg fun q hq=> by
     have hq5:(5:ℝ)≤ (q:ℝ):=by exact_mod_cast (hQ q (Finset.mem_insert_of_mem hq)).2
     have:1/(q:ℝ)< 1:=by rw[div_lt_one (by linarith)];linarith
     exact inv_nonneg.2 (by linarith)
    have hinvp_nn:0≤ (1 -1/(p:ℝ))⁻¹:=inv_nonneg.2 (by linarith[show 1/(p:ℝ)< 1 by rw[div_lt_one hp_pos];linarith])
    have hSQ_nn:0≤∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ):=Finset.sum_nonneg fun q hq=> by
     have:0≤ Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (hQ q (Finset.mem_insert_of_mem hq)).1.one_le);positivity
    refine⟨hs0_ins,hs1_ins,hs2_ins,?_,?_,?_⟩
    ·rw[hfn0,h00.2,hval_p0,hZeq,Finset.prod_insert hp_not]
    ·rw[hfn1,Summable.tsum_add h10.1 h01.1,h10.2,h01.2,hval_p0,hZeq,Finset.prod_insert hp_not,Finset.sum_insert hp_not]
     have h10_le:(∑' k:ℕ,(k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k)≤ (1 -1/(p:ℝ))⁻¹*(2*Real.log (p:ℝ)/(p:ℝ)):=by
      have hrew:(fun k:ℕ=> (k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k)=
        fun k:ℕ=> Real.log (p:ℝ)*((k:ℝ)*(1/(p:ℝ)) ^k):=by funext k;ring
      rw[hrew,tsum_mul_left]
      calc Real.log (p:ℝ)*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ)) ^k
          ≤ Real.log (p:ℝ)*((1 -1/(p:ℝ))⁻¹*(2/(p:ℝ))):=mul_le_mul_of_nonneg_left hval_p1 hlogp_nn
        _=(1 -1/(p:ℝ))⁻¹*(2*Real.log (p:ℝ)/(p:ℝ)):=by ring
     nlinarith[mul_le_mul_of_nonneg_right h10_le hprod_nn,mul_le_mul_of_nonneg_left hbd1 hinvp_nn]
    ·rw[hfn2,Summable.tsum_add (h20.1.add h11.1) h02.1,Summable.tsum_add h20.1 h11.1,
       h20.2,h11.2,h02.2,hval_p0,hZeq,Finset.prod_insert hp_not,
       Finset.sum_insert hp_not,Finset.sum_insert hp_not]
     have h20_le:(∑' k:ℕ,((k:ℝ)*Real.log (p:ℝ)) ^2*(1/(p:ℝ)) ^k)≤
       (1 -1/(p:ℝ))⁻¹*(4*(Real.log (p:ℝ)) ^2/(p:ℝ)):=by
      have hrew:(fun k:ℕ=> ((k:ℝ)*Real.log (p:ℝ)) ^2*(1/(p:ℝ)) ^k)=
        fun k:ℕ=> (Real.log (p:ℝ)) ^2*((k:ℝ) ^2*(1/(p:ℝ)) ^k):=by funext k;ring
      rw[hrew,tsum_mul_left]
      calc(Real.log (p:ℝ)) ^2*∑' k:ℕ,(k:ℝ) ^2*(1/(p:ℝ)) ^k
          ≤ (Real.log (p:ℝ)) ^2*((1 -1/(p:ℝ))⁻¹*(4/(p:ℝ))):=mul_le_mul_of_nonneg_left hval_p2 (sq_nonneg _)
        _=(1 -1/(p:ℝ))⁻¹*(4*(Real.log (p:ℝ)) ^2/(p:ℝ)):=by ring
     have h11_le:(∑' k:ℕ,2*(k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k)≤
       (1 -1/(p:ℝ))⁻¹*(2*(2*Real.log (p:ℝ)/(p:ℝ))):=by
      have hrew:(fun k:ℕ=> 2*(k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k)=
        fun k:ℕ=> (2*Real.log (p:ℝ))*((k:ℝ)*(1/(p:ℝ)) ^k):=by funext k;ring
      rw[hrew,tsum_mul_left]
      calc(2*Real.log (p:ℝ))*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ)) ^k
          ≤ (2*Real.log (p:ℝ))*((1 -1/(p:ℝ))⁻¹*(2/(p:ℝ))):=mul_le_mul_of_nonneg_left hval_p1 (by positivity)
        _=(1 -1/(p:ℝ))⁻¹*(2*(2*Real.log (p:ℝ)/(p:ℝ))):=by ring
     have hterm20:=mul_le_mul_of_nonneg_right h20_le hprod_nn
     have hterm11:=mul_le_mul h11_le hbd1 (tsum_nonneg fun m=> by
      split_ifs with hm
      ·have:0≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast hm.1);positivity
      ·exact le_rfl) (by positivity)
     have hterm02:=mul_le_mul_of_nonneg_left hbd2 hinvp_nn
     have hexp_sq:(2*Real.log (p:ℝ)/(p:ℝ)+∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ)) ^2=
       (2*Real.log (p:ℝ)/(p:ℝ)) ^2+
       2*(2*Real.log (p:ℝ)/(p:ℝ))*(∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ))+
       (∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ)) ^2:=by ring
     rw[hexp_sq]
     have hsq_nn:0≤ (1 -1/(p:ℝ))⁻¹*(∏q∈Q,(1 -1/(q:ℝ))⁻¹)*(2*Real.log (p:ℝ)/(p:ℝ)) ^2:=by
      positivity
     have hring:(1 -1/(p:ℝ))⁻¹*(4*(Real.log (p:ℝ)) ^2/(p:ℝ))*(∏q∈Q,(1 -1/(q:ℝ))⁻¹)+
       (1 -1/(p:ℝ))⁻¹*(2*(2*Real.log (p:ℝ)/(p:ℝ)))*((∏q∈Q,(1 -1/(q:ℝ))⁻¹)*∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ))+
       (1 -1/(p:ℝ))⁻¹*((∏q∈Q,(1 -1/(q:ℝ))⁻¹)*((∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ)) ^2+∑q∈Q,4*(Real.log (q:ℝ)) ^2/(q:ℝ)))+
       (1 -1/(p:ℝ))⁻¹*(∏q∈Q,(1 -1/(q:ℝ))⁻¹)*(2*Real.log (p:ℝ)/(p:ℝ)) ^2=
       (1 -1/(p:ℝ))⁻¹*(∏q∈Q,(1 -1/(q:ℝ))⁻¹)*
        (((2*Real.log (p:ℝ)/(p:ℝ)) ^2+
         2*(2*Real.log (p:ℝ)/(p:ℝ))*(∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ))+
         (∑q∈Q,2*Real.log (q:ℝ)/(q:ℝ)) ^2)+
        (4*(Real.log (p:ℝ)) ^2/(p:ℝ)+∑q∈Q,4*(Real.log (q:ℝ)) ^2/(q:ℝ))):=by ring
     linarith
  have hpt:∀n:ℕ,(if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)≤
    if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0:=fun n=> by
   split_ifs with hn
   ·have hn1:(1:ℝ)≤ (n:ℝ):=by exact_mod_cast hn.1
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    calc(n:ℝ)=(n:ℝ) ^(1:ℝ):=(Real.rpow_one _).symm
      _≤ (n:ℝ) ^(1+2*α):=Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
   ·exact le_rfl
  have hs_sm:Summable (fun n:ℕ=> if isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0):=
   hlog_sq_smooth.1.of_nonneg_of_le (fun _=> by split_ifs<;> positivity) hpt
  exact⟨hs_sm,(hs_sm.tsum_le_tsum hpt hlog_sq_smooth.1).trans hlog_sq_smooth.2⟩
private lemma tsum_log_sq_div_sq_le:
  Summable (fun n:ℕ=> if 1≤ n then (Real.log (n:ℝ)) ^2/((n:ℝ) ^2) else 0)∧
  (∑' n:ℕ,if 1≤ n then (Real.log (n:ℝ)) ^2/((n:ℝ) ^2) else 0)≤ 64:=by
 rcases tsum_rpow_neg_one_add_le (1/2) (by norm_num) (by norm_num) with⟨hs,hle⟩
 have hpt:∀n:ℕ,(if 1≤ n then (Real.log (n:ℝ)) ^2/((n:ℝ) ^2) else 0)≤
   16*(if 1≤ n then (n:ℝ) ^(-(1+(1/2:ℝ))) else 0):=fun n=> by
  split_ifs with hn
  ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
   have h1:(1/4:ℝ)*Real.log (n:ℝ)≤ (n:ℝ) ^(1/4:ℝ):=by
    rw[Real.rpow_def_of_pos hn_pos]
    linarith[Real.add_one_le_exp (Real.log (n:ℝ)*(1/4))]
   have hsq:(Real.log (n:ℝ)) ^2≤ 16*(n:ℝ) ^(1/2:ℝ):=by
    have hrp:((n:ℝ) ^(1/4:ℝ)) ^2=(n:ℝ) ^(1/2:ℝ):=by
     rw[sq,← Real.rpow_add hn_pos];norm_num
    have h2:((1/4:ℝ)*Real.log (n:ℝ)) ^2≤ ((n:ℝ) ^(1/4:ℝ)) ^2:=
     sq_le_sq' (by linarith[Real.rpow_pos_of_pos hn_pos (1/4:ℝ),Real.log_nonneg (by exact_mod_cast hn:(1:ℝ)≤ n)]) h1
    rw[hrp]at h2;nlinarith
   have hdiv:(n:ℝ) ^(1/2:ℝ)/((n:ℝ) ^2)=(n:ℝ) ^(-(1+(1/2:ℝ))):=by
    rw[show((n:ℝ) ^2)=(n:ℝ) ^(2:ℝ) by norm_num,← Real.rpow_sub hn_pos]
    congr 1;norm_num
   calc(Real.log (n:ℝ)) ^2/((n:ℝ) ^2)≤ (16*(n:ℝ) ^(1/2:ℝ))/((n:ℝ) ^2):=by gcongr
     _=16*((n:ℝ) ^(1/2:ℝ)/((n:ℝ) ^2)):=by ring
     _=16*(n:ℝ) ^(-(1+(1/2:ℝ))):=by rw[hdiv]
  ·simp
 have hs_l:Summable (fun n:ℕ=> if 1≤ n then (Real.log (n:ℝ)) ^2/((n:ℝ) ^2) else 0):=
  (hs.mul_left 16).of_nonneg_of_le (fun _=> by split_ifs<;> positivity) hpt
 refine⟨hs_l,(hs_l.tsum_le_tsum hpt (hs.mul_left 16)).trans ?_⟩
 rw[tsum_mul_left];linarith
private lemma g_vonMangoldt_L2_bound(x α:ℝ) (hx:Real.exp 16≤ x) (hα:0< α) (hα1:α≤ 1)
  (g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1)
  (hg_sm:∀n,¬isSmoothP ((Finset.Icc 5 ⌊x⌋₊).filter Nat.Prime) n → g n=0):
  ∫ u in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2*Real.exp (-2*(1+α)*u)≤
   4200*min (Real.log x) (1/α):=by
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 16) hx
 have hlogx_ge:16≤ Real.log x:=by have:=Real.log_le_log (Real.exp_pos 16) hx;rwa[Real.log_exp]at this
 have hm_ge1:1≤ min (Real.log x) (1/α):=le_min (by linarith) ((one_le_div hα).2 hα1)
 set P_x:=(Finset.Icc 5 ⌊x⌋₊).filter Nat.Prime
 have hpt:∀u:ℝ,0< u →
   ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖≤ 4*min x (Real.exp u)+8*u*Real.exp (u/2):=by
  intro u hu
  set N:=⌊Real.exp u⌋₊
  have hsum_le:‖∑n∈Finset.Icc 1 N,g n*(Λ n:ℂ)‖≤
    (∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ))+
    (∑d∈(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d),Λ d):=by
   have h1:‖∑n∈Finset.Icc 1 N,g n*(Λ n:ℂ)‖≤
     ∑n∈(Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n),Λ n:=by
    have hfilt:∑n∈Finset.Icc 1 N,g n*(Λ n:ℂ)=
      ∑n∈(Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n),g n*(Λ n:ℂ):=by
     rw[Finset.sum_filter];refine Finset.sum_congr rfl fun n _=> ?_
     split_ifs with hs
     ·rfl
     ·simp[hg_sm n hs]
    rw[hfilt]
    refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_)
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖g n‖*Λ n≤ 1*Λ n:=mul_le_mul_of_nonneg_right (hg_bd n) ArithmeticFunction.vonMangoldt_nonneg
      _=Λ n:=one_mul _
   refine h1.trans ?_
   rw[← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)) Nat.Prime]
   refine add_le_add ?_ ?_
   ·have hsub:((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)).filter Nat.Prime⊆
      (Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime:=by
     intro p hp
     simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
     have hp_mem:p∈P_x:=hp.1.2.2 p (Nat.mem_primeFactors.2 ⟨hp.2,dvd_rfl,hp.2.ne_zero⟩)
     have hp_lex:p≤ ⌊x⌋₊:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
     exact⟨⟨hp.1.1.1,le_min hp_lex hp.1.1.2⟩,hp.2⟩
    calc∑p∈((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)).filter Nat.Prime,Λ p
        =∑p∈((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)).filter Nat.Prime,Real.log (p:ℝ):=
          Finset.sum_congr rfl fun p hp=> ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      _≤∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ):=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
   ·have hfilt2:∑d∈((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)).filter (fun n=>¬Nat.Prime n),Λ d=
      ∑d∈(((Finset.Icc 1 N).filter (fun n=> isSmoothP P_x n)).filter (fun n=>¬Nat.Prime n)).filter IsPrimePow,Λ d:=by
     conv_rhs=> rw[Finset.sum_filter]
     refine Finset.sum_congr rfl fun d _=> ?_
     split_ifs with hpp
     ·rfl
     ·exact ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
    rw[hfilt2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd;simp only[Finset.mem_filter]at hd ⊢;exact⟨hd.1.1.1,hd.2,hd.1.2⟩
  have hpr_le:∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ)≤ 4*min x (Real.exp u):=by
   calc∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ)
       ≤ 4*((min ⌊x⌋₊ N:ℕ):ℝ):=
         OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.chebyshev_theta_le _
     _≤ 4*min x (Real.exp u):=by
         gcongr;rw[Nat.cast_min]
         exact le_min ((min_le_left _ _).trans (Nat.floor_le hx_pos.le))
           ((min_le_right _ _).trans (Nat.floor_le (Real.exp_pos u).le))
  have hpp_le:∑d∈(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d),Λ d≤ 8*u*Real.exp (u/2):=by
   set M:=⌊Real.exp (u/2)⌋₊
   have hminFac_pow:∀{q k:ℕ},Nat.Prime q → 0< k → (q ^k).minFac=q:=fun {q k} hq hk=> by
    have hne1:q ^k≠1:=fun h=> hq.ne_one ((Nat.pow_eq_one.1 h).resolve_right hk.ne')
    have hmf:=Nat.minFac_prime hne1
    exact(Nat.prime_dvd_prime_iff_eq hmf hq).1 (hmf.dvd_of_dvd_pow (Nat.minFac_dvd _))
   have hfiber:=Finset.sum_fiberwise_of_maps_to
    (s:=(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d))
    (t:=(Finset.Icc 1 M).filter Nat.Prime)
    (g:=Nat.minFac)
    (fun d hd=> by
     simp only[Finset.mem_filter,Finset.mem_Icc]at hd ⊢
     rcases (isPrimePow_nat_iff d).1 hd.2.1 with⟨q,k,hq,hk_pos,rfl⟩
     have hmf:(q ^k).minFac=q:=hminFac_pow hq hk_pos
     rw[hmf]
     have hk2:2≤ k:=by
      by_contra hlt
      have hk1:k=1:=by omega
      subst hk1
      rw[pow_one]at hd
      exact hd.2.2 hq
     have hqsq:(q:ℝ) ^2≤ Real.exp u:=by
      have h1:q ^2≤ q ^k:=Nat.pow_le_pow_right hq.pos hk2
      have h2:((q ^2:ℕ):ℝ)≤ (N:ℝ):=by exact_mod_cast (h1.trans hd.1.2)
      push_cast at h2;exact h2.trans (Nat.floor_le (Real.exp_pos u).le)
     have hq_le:(q:ℝ)≤ Real.exp (u/2):=by
      have hsq:(Real.exp (u/2)) ^2=Real.exp u:=by rw[sq,← Real.exp_add];congr 1;ring
      nlinarith[Real.exp_pos (u/2)]
     exact⟨⟨hq.pos,Nat.le_floor hq_le⟩,hq⟩) Λ
   rw[← hfiber]
   have hfib_le:∀p∈(Finset.Icc 1 M).filter Nat.Prime,
     ∑d∈((Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d)).filter (fun d=> d.minFac=p),Λ d≤
      (2*u)*Real.log (p:ℝ):=by
    intro p hp
    have hp_pr:=(Finset.mem_filter.mp hp).2
    set Fp:=((Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d)).filter (fun d=> d.minFac=p)
    have hcard:(Fp.card:ℝ)≤ 2*u:=by
     have hinj:Set.InjOn (fun d=> d.factorization p) (Fp:Set ℕ):=by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only[Fp,Finset.mem_coe,Finset.mem_filter]at hd₁ hd₂
      rcases (isPrimePow_nat_iff d₁).1 hd₁.1.2.1 with⟨q₁,k₁,hq₁,hk₁,rfl⟩
      rcases (isPrimePow_nat_iff d₂).1 hd₂.1.2.1 with⟨q₂,k₂,hq₂,hk₂,rfl⟩
      have h1:q₁=p:=by rw[← hd₁.2,hminFac_pow hq₁ hk₁]
      have h2:q₂=p:=by rw[← hd₂.2,hminFac_pow hq₂ hk₂]
      subst h1;subst h2
      simp only[hp_pr.factorization_pow,Finsupp.single_eq_same]at heq;rw[heq]
     have hmaps:Fp.image (fun d=> d.factorization p)⊆Finset.Icc 1 ⌊2*u⌋₊:=by
      intro k hk
      rcases Finset.mem_image.1 hk with⟨d,hd,rfl⟩
      simp only[Fp,Finset.mem_filter,Finset.mem_Icc]at hd ⊢
      rcases (isPrimePow_nat_iff d).1 hd.1.2.1 with⟨q,k',hq,hk',rfl⟩
      have h1:q=p:=by rw[← hd.2,hminFac_pow hq hk']
      subst q
      simp only[hp_pr.factorization_pow,Finsupp.single_eq_same]
      refine⟨hk',Nat.le_floor ?_⟩
      have h2k:(2:ℝ) ^k'≤ Real.exp u:=by
       have ha:2 ^k'≤ p ^k':=Nat.pow_le_pow_left hp_pr.two_le k'
       exact(by exact_mod_cast (ha.trans hd.1.1.2):(2:ℝ) ^k'≤ (N:ℝ)).trans (Nat.floor_le (Real.exp_pos u).le)
      have hlog:=Real.log_le_log (by positivity) h2k
      rw[Real.log_pow,Real.log_exp]at hlog
      have hlog2:(1/2:ℝ)≤ Real.log 2:=by
       have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 1/2)
       rw[Real.log_div (by norm_num) (by norm_num),Real.log_one]at this;linarith
      nlinarith
     have hle_c:Fp.card≤ ⌊2*u⌋₊:=by
      rw[← Finset.card_image_of_injOn hinj]
      simpa using Finset.card_le_card hmaps
     exact(Nat.cast_le.2 hle_c).trans (Nat.floor_le (by linarith))
    calc∑d∈Fp,Λ d=∑_d∈Fp,Real.log (p:ℝ):=by
          refine Finset.sum_congr rfl fun d hd=> ?_
          simp only[Fp,Finset.mem_filter]at hd
          rcases (isPrimePow_nat_iff d).1 hd.1.2.1 with⟨q,k,hq,hk,rfl⟩
          have h1:q=p:=by rw[← hd.2,hminFac_pow hq hk]
          subst h1
          rw[ArithmeticFunction.vonMangoldt_apply_pow hk.ne',ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
      _=(Fp.card:ℝ)*Real.log (p:ℝ):=by rw[Finset.sum_const,nsmul_eq_mul]
      _≤ (2*u)*Real.log (p:ℝ):=mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
   calc∑p∈(Finset.Icc 1 M).filter Nat.Prime,_
       ≤∑p∈(Finset.Icc 1 M).filter Nat.Prime,(2*u)*Real.log (p:ℝ):=Finset.sum_le_sum hfib_le
     _=(2*u)*∑p∈(Finset.Icc 1 M).filter Nat.Prime,Real.log (p:ℝ):=by rw[← Finset.mul_sum]
     _≤ (2*u)*(4*(M:ℝ)):=mul_le_mul_of_nonneg_left
         (OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.chebyshev_theta_le M) (by linarith)
     _≤ (2*u)*(4*Real.exp (u/2)):=by gcongr;exact Nat.floor_le (Real.exp_pos _).le
     _=8*u*Real.exp (u/2):=by ring
  linarith
 have hsq_pt:∀u∈Ioi (0:ℝ),
   ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2*Real.exp (-2*(1+α)*u)≤
    (if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))+
     2048*Real.exp (-(1/2)*u):=by
  intro u hu
  have h1:=hpt u hu
  have hsq:‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2≤
    32*(min x (Real.exp u)) ^2+128*u ^2*Real.exp u:=by
   have ha:(4*min x (Real.exp u)+8*u*Real.exp (u/2)) ^2≤
     2*(4*min x (Real.exp u)) ^2+2*(8*u*Real.exp (u/2)) ^2:=by
    nlinarith[sq_nonneg (4*min x (Real.exp u) -8*u*Real.exp (u/2))]
   have hb:(Real.exp (u/2)) ^2=Real.exp u:=by rw[sq,← Real.exp_add];congr 1;ring
   have hc:‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2≤
     (4*min x (Real.exp u)+8*u*Real.exp (u/2)) ^2:=
    sq_le_sq' (by nlinarith[norm_nonneg (∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)),
      Real.exp_pos (u/2),le_min hx_pos.le (Real.exp_pos u).le]) h1
   nlinarith
  have hterm1:32*(min x (Real.exp u)) ^2*Real.exp (-2*(1+α)*u)≤
    if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u):=by
   split_ifs with hle
   ·have hmin_eq:min x (Real.exp u)=Real.exp u:=min_eq_right ((Real.exp_le_exp.2 hle).trans (by rw[Real.exp_log hx_pos]))
    rw[hmin_eq,sq,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    have:u+(u+-2*(1+α)*u)=-2*α*u:=by ring
    rw[this]
   ·have hmin_eq:min x (Real.exp u)=x:=min_eq_left (by
     have:=Real.exp_le_exp.2 (not_le.1 hle).le;rwa[Real.exp_log hx_pos]at this)
    rw[hmin_eq]
  have hterm2:128*u ^2*Real.exp u*Real.exp (-2*(1+α)*u)≤ 2048*Real.exp (-(1/2)*u):=by
   have hu4:u/4≤ Real.exp (u/4):=by linarith[Real.add_one_le_exp (u/4)]
   have husq:u ^2≤ 16*Real.exp (u/2):=by
    have h1':(u/4) ^2≤ (Real.exp (u/4)) ^2:=sq_le_sq' (by linarith[Real.exp_pos (u/4),Set.mem_Ioi.1 hu]) hu4
    have h2':(Real.exp (u/4)) ^2=Real.exp (u/2):=by rw[sq,← Real.exp_add];congr 1;ring
    rw[h2']at h1';nlinarith
   calc 128*u ^2*Real.exp u*Real.exp (-2*(1+α)*u)
       ≤ 128*(16*Real.exp (u/2))*Real.exp u*Real.exp (-2*(1+α)*u):=by gcongr
     _=2048*(Real.exp (u/2)*Real.exp u*Real.exp (-2*(1+α)*u)):=by ring
     _=2048*Real.exp (-(1/2+2*α)*u):=by
         rw[← Real.exp_add,← Real.exp_add];congr 2;ring
     _≤ 2048*Real.exp (-(1/2)*u):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith[(Set.mem_Ioi.1 hu).le])) (by norm_num)
  nlinarith[mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2*(1+α)*u)).le]
 have hint_rhs1:IntegrableOn (fun u:ℝ=> if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u)) (Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=> 32*Real.exp (-2*α*u)) (Ioc 0 (Real.log x)):=
   (Continuous.integrableOn_Ioc (by fun_prop))
  have h2:IntegrableOn (fun u:ℝ=> 32*x ^2*Real.exp (-2*(1+α)*u)) (Ioi (Real.log x)):=
   (integrableOn_exp_mul_Ioi (a:=-2*(1+α)) (by linarith) (Real.log x)).const_mul _
  have hunion:Ioi (0:ℝ)=Ioc 0 (Real.log x)∪Ioi (Real.log x):=(Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw[hunion]
  exact(h1.congr_fun (fun u hu=> by simp[hu.2]) measurableSet_Ioc).union
   (h2.congr_fun (fun u hu=> by simp[not_le.2 (Set.mem_Ioi.1 hu)]) measurableSet_Ioi)
 have hint_rhs2:IntegrableOn (fun u:ℝ=> 2048*Real.exp (-(1/2)*u)) (Ioi 0):=
  (integrableOn_exp_mul_Ioi (a:=-(1/2)) (by norm_num) 0).const_mul _
 have hint_lhs:IntegrableOn (fun u:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2*Real.exp (-2*(1+α)*u)) (Ioi 0):=by
  have hm:Measurable (fun u:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2*Real.exp (-2*(1+α)*u)):=
   ((((measurable_of_countable (fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,g n*(Λ n:ℂ)‖ ^2)).comp Nat.measurable_floor).comp Real.measurable_exp).mul
    (by fun_prop))
  refine(hint_rhs1.add hint_rhs2).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw[Real.norm_of_nonneg (by positivity)]
  exact hsq_pt u hu
 have hval1:∫ u in Ioi (0:ℝ),(if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))≤
   48*min (Real.log x) (1/α):=by
  have hunion:Ioi (0:ℝ)=Ioc 0 (Real.log x)∪Ioi (Real.log x):=(Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hdisj:Disjoint (Ioc 0 (Real.log x)) (Ioi (Real.log x)):=by
   rw[Set.disjoint_left];intro u h1 h2;linarith[h1.2,mem_Ioi.1 h2]
  rw[hunion,setIntegral_union hdisj measurableSet_Ioi (hint_rhs1.mono_set (by rw[hunion];exact Set.subset_union_left))
    (hint_rhs1.mono_set (by rw[hunion];exact Set.subset_union_right))]
  have ha:∫ u in Ioc 0 (Real.log x),(if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))≤
    32*min (Real.log x) (1/α):=by
   rw[setIntegral_congr_fun measurableSet_Ioc (g:=fun u=> 32*Real.exp (-2*α*u)) (fun u hu=> by simp[hu.2]),integral_const_mul]
   have h1:∫ u in Ioc 0 (Real.log x),Real.exp (-2*α*u)≤ Real.log x:=by
    calc ∫ u in Ioc 0 (Real.log x),Real.exp (-2*α*u)
        ≤ ∫ _u in Ioc 0 (Real.log x),(1:ℝ):=
          setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop)) (integrableOn_const (by simp)) measurableSet_Ioc
            fun u hu=> Real.exp_le_one_iff.2 (by nlinarith[hu.1])
      _=Real.log x:=by rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith)];ring
   have h2:∫ u in Ioc 0 (Real.log x),Real.exp (-2*α*u)≤ 1/α:=by
    calc ∫ u in Ioc 0 (Real.log x),Real.exp (-2*α*u)
        ≤ ∫ u in Ioi (0:ℝ),Real.exp (-2*α*u):=
          setIntegral_mono_set (integrableOn_exp_mul_Ioi (a:=-2*α) (by linarith) 0)
            (Filter.Eventually.of_forall fun _=> (Real.exp_pos _).le)
            (Filter.Eventually.of_forall fun u hu=> Set.mem_Ioi.2 hu.1)
      _=1/(2*α):=by
          rw[integral_exp_mul_Ioi (a:=-2*α) (by linarith) 0];simp[div_eq_mul_inv]
      _≤ 1/α:=by gcongr;linarith
   exact mul_le_mul_of_nonneg_left (le_min h1 h2) (by norm_num)
  have hb:∫ u in Ioi (Real.log x),(if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))≤ 16:=by
   rw[setIntegral_congr_fun measurableSet_Ioi (g:=fun u=> 32*x ^2*Real.exp (-2*(1+α)*u))
      (fun u hu=> by simp[not_le.2 (Set.mem_Ioi.1 hu)]),
     integral_const_mul,integral_exp_mul_Ioi (a:=-2*(1+α)) (by linarith) (Real.log x)]
   have hexp_eq:x ^2*Real.exp (-2*(1+α)*Real.log x)=Real.exp (-2*α*Real.log x):=by
    have hx2:x ^2=Real.exp (2*Real.log x):=by
     conv_lhs=> rw[sq,← Real.exp_log hx_pos,← Real.exp_add]
     congr 1;ring
    rw[hx2,← Real.exp_add];congr 1;ring
   have hrew:32*x ^2*(-Real.exp (-2*(1+α)*Real.log x)/(-2*(1+α)))=
     (16/(1+α))*(x ^2*Real.exp (-2*(1+α)*Real.log x)):=by
    field_simp[(by linarith:(1+α)≠0)];ring
   rw[hrew,hexp_eq]
   have h1:16/(1+α)≤ 16:=div_le_self (by norm_num) (by linarith)
   have h2:Real.exp (-2*α*Real.log x)≤ 1:=Real.exp_le_one_iff.2 (by nlinarith)
   nlinarith[Real.exp_pos (-2*α*Real.log x)]
  linarith
 have hval2:∫ u in Ioi (0:ℝ),2048*Real.exp (-(1/2)*u)=4096:=by
  rw[integral_const_mul,integral_exp_mul_Ioi (a:=-(1/2)) (by norm_num) 0]
  norm_num
 have htot:=setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2) measurableSet_Ioi hsq_pt
 simp only[Pi.add_apply]at htot
 rw[integral_add hint_rhs1 hint_rhs2,hval2]at htot
 linarith
private lemma integral_cauchy_schwarz_Icc{a b:ℝ} {f g:ℝ → ℝ}
  (hf:IntegrableOn (fun y=> f y ^2) (Set.Icc a b))
  (hg:IntegrableOn (fun y=> g y ^2) (Set.Icc a b))
  (hfg:IntegrableOn (fun y=> f y*g y) (Set.Icc a b)):
  ∫ y in Set.Icc a b,f y*g y≤
   Real.sqrt (∫ y in Set.Icc a b,f y ^2)*Real.sqrt (∫ y in Set.Icc a b,g y ^2):=by
 set A:=∫ y in Set.Icc a b,f y ^2
 set B:=∫ y in Set.Icc a b,g y ^2
 set C:=∫ y in Set.Icc a b,f y*g y
 have hA:0≤ A:=setIntegral_nonneg measurableSet_Icc fun _ _=> sq_nonneg _
 have hB:0≤ B:=setIntegral_nonneg measurableSet_Icc fun _ _=> sq_nonneg _
 have hquad:∀t:ℝ,0≤ A*t ^2 -2*C*t+B:=by
  intro t
  have hnn:0≤ ∫ y in Set.Icc a b,(f y*t -g y) ^2:=
   setIntegral_nonneg measurableSet_Icc fun _ _=> sq_nonneg _
  have hexp:∫ y in Set.Icc a b,(f y*t -g y) ^2=A*t ^2 -2*C*t+B:=by
   have h1:(fun y:ℝ=> (f y*t -g y) ^2)=fun y=> (t ^2*f y ^2 -2*t*(f y*g y))+g y ^2:=by
    funext y;ring
   have hsub_int:IntegrableOn (fun y:ℝ=> t ^2*f y ^2 -2*t*(f y*g y)) (Set.Icc a b):=
    (hf.const_mul (t ^2)).sub (hfg.const_mul (2*t))
   rw[h1,integral_add hsub_int hg,
     integral_sub (hf.const_mul (t ^2)) (hfg.const_mul (2*t)),integral_const_mul,integral_const_mul]
   ring
  linarith
 have hdisc:C ^2≤ A*B:=by
  by_cases hA0:A=0
  ·have:∀t:ℝ,0≤-2*C*t+B:=fun t=> by have:=hquad t;rw[hA0]at this;linarith
   have hC0:C=0:=by
    by_contra hne
    have:=this ((B+1)/(2*C))
    have hrew:-2*C*((B+1)/(2*C))+B=-1:=by field_simp[hne];ring
    linarith
   rw[hC0,hA0];norm_num
  ·have hA_pos:0< A:=lt_of_le_of_ne hA (Ne.symm hA0)
   have h:=hquad (C/A)
   have hrew:A*(C/A) ^2 -2*C*(C/A)+B=(A*B -C ^2)/A:=by
    field_simp[hA_pos.ne'];ring
   rw[hrew,div_nonneg_iff]at h
   rcases h with⟨h1,_⟩|⟨_,h2⟩<;> linarith
 have hsq:(Real.sqrt A*Real.sqrt B) ^2=A*B:=by
  rw[mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
 nlinarith[mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
private lemma mvt_l2_tsum(t₀ T:ℝ) (hT:1≤ T) (a:ℕ → ℂ) (ha0:a 0=0)
  (hsum1:Summable (fun n:ℕ=> ‖a n‖))
  (hsum2:Summable (fun n:ℕ=> (T+(n:ℝ))*‖a n‖ ^2)):
  ∫ y in Set.Icc (t₀ -T) (t₀+T),
   ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2≤
   80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖ ^2:=by
 have hT_pos:0< T:=by linarith
 set S1:=∑' n:ℕ,‖a n‖
 set F:ℕ → ℝ → ℝ:=fun N y=>
  ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2
 set G:ℝ → ℝ:=fun y=>
  ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2
 have hF_meas:∀N,AEStronglyMeasurable (F N) (volume.restrict (Set.Icc (t₀ -T) (t₀+T))):=fun N=> by
  have hcont:Continuous (F N):=by unfold F;fun_prop
  exact hcont.aestronglyMeasurable
 have hF_bd:∀N,∀ᵐ y ∂(volume.restrict (Set.Icc (t₀ -T) (t₀+T))),‖F N y‖≤ S1 ^2:=fun N=>
  Filter.Eventually.of_forall fun y=> by
   rw[Real.norm_of_nonneg (sq_nonneg _)]
   have h1:‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖≤ S1:=by
    calc ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖
        ≤∑n∈Finset.Icc 1 N,‖a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖:=norm_sum_le _ _
      _=∑n∈Finset.Icc 1 N,‖a n‖:=by
          refine Finset.sum_congr rfl fun n _=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      _≤ S1:=hsum1.sum_le_tsum _ (fun _ _=> norm_nonneg _)
   have hS1_nn:0≤ S1:=tsum_nonneg fun n=> norm_nonneg (a n)
   exact sq_le_sq' (by linarith[norm_nonneg (∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))]) h1
 have hF_lim:∀ᵐ y ∂(volume.restrict (Set.Icc (t₀ -T) (t₀+T))),Filter.Tendsto (fun N=> F N y) Filter.atTop (nhds (G y)):=
  Filter.Eventually.of_forall fun y=> by
   have hs:Summable (fun n:ℕ=> a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)):=
    hsum1.of_norm_bounded fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
   have h1:=hs.hasSum.tendsto_sum_nat
   have h2:Filter.Tendsto (fun N=>∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))
     Filter.atTop (nhds (∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))):=by
    have heq:∀N:ℕ,∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)=
      ∑n∈Finset.range (N+1),a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I):=by
     intro N
     rw[Finset.sum_range_succ',ha0,zero_mul,add_zero]
     refine Finset.sum_bij (fun n _=> n -1) (fun n hn=> by simp only[Finset.mem_Icc,Finset.mem_range]at hn ⊢;omega)
      (fun n1 hn1 n2 hn2 he=> by simp only[Finset.mem_Icc]at hn1 hn2;omega)
      (fun k hk=> ⟨k+1,by simp only[Finset.mem_range,Finset.mem_Icc]at hk ⊢;omega,by omega⟩)
      (fun n hn=> by simp only[Finset.mem_Icc]at hn;have hne:n=n -1+1:=(Nat.sub_add_cancel hn.1).symm;conv_lhs=> rw[hne])
    simp_rw[heq]
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
   exact(h2.norm.pow 2)
 have hlim_int:=MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=> S1 ^2)
  hF_meas (integrableOn_const (hs:=measure_Icc_lt_top.ne)) hF_bd hF_lim
 refine le_of_tendsto hlim_int (Filter.Eventually.of_forall fun N=> ?_)
 calc ∫ y in Set.Icc (t₀ -T) (t₀+T),F N y
     ≤ 80*∑n∈Finset.Icc 1 N,(T+(n:ℝ))*‖a n‖ ^2:=mvt_l2_all t₀ T hT N a
   _≤ 80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖ ^2:=by
       gcongr
       exact hsum2.sum_le_tsum _ (fun n _=> by positivity)
set_option maxHeartbeats 1200000 in
private lemma outer_dirichlet_L2_bound(α T:ℝ) (hα:0< α) (hT:1≤ T)
  (a:ℕ → ℂ) (ha0:a 0=0)
  (hsum1:Summable (fun n:ℕ=> ‖a n‖))
  (hsum2:Summable (fun n:ℕ=> (T+(n:ℝ))*‖a n‖ ^2))
  (hint:Integrable (fun y:ℝ=>
   ‖(∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*y)‖ ^2)):
  (∫ y in Set.Iio (-(T/2)),
   ‖(∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*y)‖ ^2)+
  (∫ y in Set.Ioi (T/2),
   ‖(∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*y)‖ ^2)≤
   (800/T ^2)*∑' n:ℕ,(T+(n:ℝ))*‖a n‖ ^2:=by
 have hT_pos:0< T:=by linarith
 set f:ℝ → ℝ:=fun y=>
  ‖(∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*y)‖ ^2
 set S:=∑' n:ℕ,(T+(n:ℝ))*‖a n‖ ^2
 have hS_nn:0≤ S:=tsum_nonneg fun n=> by positivity
 have hinv_sum:∀K:ℕ,∑k∈Finset.range K,(1:ℝ)/(2*(k:ℝ)+1/2) ^2≤ 5:=by
  intro K
  have h1:∀k:ℕ,1≤ k → (1:ℝ)/(2*(k:ℝ)+1/2) ^2≤ 1/(k:ℝ) -1/((k:ℝ)+1):=by
   intro k hk
   have hk_pos:(0:ℝ)< (k:ℝ):=by positivity
   have hdiff:1/(k:ℝ) -1/((k:ℝ)+1)=1/((k:ℝ)*((k:ℝ)+1)):=by
    field_simp[hk_pos.ne',(by linarith:(k:ℝ)+1≠0)];ring
   rw[hdiff]
   exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have htel:∀m:ℕ,∑k∈Finset.Icc 1 m,((1:ℝ)/(k:ℝ) -1/((k:ℝ)+1))≤ 1:=by
   intro m;induction m with
   | zero=> simp
   | succ j ih=>
    have hI:Finset.Icc 1 (j+1)=insert (j+1) (Finset.Icc 1 j):=by
     ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)]
    by_cases hj:j=0
    ·subst hj;simp
    ·have hrec:∀n:ℕ,1≤ n →
       ∑k∈Finset.Icc 1 n,((1:ℝ)/(k:ℝ) -1/((k:ℝ)+1))=1 -1/((n:ℝ)+1):=by
      intro n hn;induction n with
      | zero=> omega
      | succ r ihr=>
       by_cases hr:r=0
       ·subst hr;simp
       ·have hIr:Finset.Icc 1 (r+1)=insert (r+1) (Finset.Icc 1 r):=by
         ext z;simp only[Finset.mem_Icc,Finset.mem_insert];omega
        rw[hIr,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ihr (by omega)]
        push_cast;ring
     rw[hrec j (by omega)];push_cast
     linarith[show(0:ℝ)≤ 1/((j:ℝ)+1+1) by positivity]
  cases K with
  | zero=> simp
  | succ M=>
   rw[Finset.sum_range_succ']
   have h0:(1:ℝ)/(2*(0:ℕ)+1/2) ^2=4:=by norm_num
   rw[h0]
   have h2:∑k∈Finset.range M,(1:ℝ)/(2*((k+1:ℕ):ℝ)+1/2) ^2=
     ∑k∈Finset.Icc 1 M,(1:ℝ)/(2*(k:ℝ)+1/2) ^2:=by
    refine Finset.sum_bij (fun k _=> k+1) (fun k hk=> by simp only[Finset.mem_range,Finset.mem_Icc]at hk ⊢;omega)
     (fun _ _ _ _ h=> by omega) (fun r hr=> by simp only[Finset.mem_Icc]at hr;exact⟨r -1,by simp only[Finset.mem_range];omega,by omega⟩)
     (fun _ _=> rfl)
   rw[h2]
   have h3:=(Finset.sum_le_sum fun k hk=> h1 k (Finset.mem_Icc.mp hk).1).trans (htel M)
   linarith
 have hden_ge:∀y:ℝ,y ^2≤ ‖((1+α:ℝ):ℂ)+Complex.I*y‖ ^2:=fun y=> by
  have him:(((1+α:ℝ):ℂ)+Complex.I*y).im=y:=by simp
  calc y ^2=|(((1+α:ℝ):ℂ)+Complex.I*y).im| ^2:=by rw[him,sq_abs]
    _≤ ‖((1+α:ℝ):ℂ)+Complex.I*y‖ ^2:=
        sq_le_sq' (by linarith[abs_nonneg (((1+α:ℝ):ℂ)+Complex.I*y).im,norm_nonneg (((1+α:ℝ):ℂ)+Complex.I*y)])
          (Complex.abs_im_le_norm _)
 have hcont_num_any:∀a0 b0:ℝ,IntegrableOn
   (fun y:ℝ=> ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
   (Set.Icc a0 b0):=fun a0 b0=> by
  refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=(∑' n:ℕ,‖a n‖) ^2)).mono' ?_ ?_
  ·have hlim:∀y:ℝ,Filter.Tendsto (fun N=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
     Filter.atTop (nhds (‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)):=by
    intro y
    have hs:Summable (fun n:ℕ=> a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)):=
     hsum1.of_norm_bounded fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    have heq:∀N:ℕ,∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)=
      ∑n∈Finset.range (N+1),a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I):=by
     intro N;rw[Finset.sum_range_succ',ha0,zero_mul,add_zero]
     refine Finset.sum_bij (fun n _=> n -1) (fun n hn=> by simp only[Finset.mem_Icc,Finset.mem_range]at hn ⊢;omega)
      (fun n1 hn1 n2 hn2 he=> by simp only[Finset.mem_Icc]at hn1 hn2;omega)
      (fun r hr=> ⟨r+1,by simp only[Finset.mem_range,Finset.mem_Icc]at hr ⊢;omega,by omega⟩)
      (fun n hn=> by simp only[Finset.mem_Icc]at hn;have hne:n=n -1+1:=(Nat.sub_add_cancel hn.1).symm;conv_lhs=> rw[hne])
    simp_rw[heq];exact((hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm.pow 2)
   exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N=> (by fun_prop:Continuous fun y:ℝ=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2).aestronglyMeasurable)
    (Filter.Eventually.of_forall hlim)
  ·refine Filter.Eventually.of_forall fun y=> ?_
   rw[Real.norm_of_nonneg (sq_nonneg _)]
   have hnorm_eq:∀n:ℕ,‖a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖=‖a n‖:=fun n=> by
    rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
   have hs_norm:Summable (fun n:ℕ=> ‖a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖):=
    hsum1.congr fun n=> (hnorm_eq n).symm
   have hle:‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖≤∑' n:ℕ,‖a n‖:=
    (norm_tsum_le_tsum_norm hs_norm).trans (le_of_eq (tsum_congr hnorm_eq))
   have hS1_nn:(0:ℝ)≤∑' n:ℕ,‖a n‖:=tsum_nonneg fun n=> norm_nonneg (a n)
   exact sq_le_sq' (by linarith[norm_nonneg (∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))]) hle
 have hpos:∫ y in Set.Ioi (T/2),f y≤ (400/T ^2)*S:=by
  have hK_bd:∀K:ℕ,∫ y in Set.Ioc (T/2) (T/2+2*(K:ℝ)*T),f y≤ (400/T ^2)*S:=by
   intro K
   have hsplit:∫ y in Set.Ioc (T/2) (T/2+2*(K:ℝ)*T),f y=
     ∑k∈Finset.range K,∫ y in Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y:=by
    induction K with
    | zero=> simp
    | succ m ih=>
     rw[Finset.sum_range_succ,← ih]
     have hun:Set.Ioc (T/2) (T/2+2*((m+1:ℕ):ℝ)*T)=
       Set.Ioc (T/2) (T/2+2*(m:ℝ)*T)∪
       Set.Ioc (T/2+2*(m:ℝ)*T) (T/2+2*((m+1:ℕ):ℝ)*T):=by
      rw[Set.Ioc_union_Ioc_eq_Ioc (by nlinarith) (by push_cast;nlinarith)]
     rw[hun,setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn]
   rw[hsplit]
   have hterm:∀k∈Finset.range K,
     ∫ y in Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤
      (80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2):=by
    intro k _
    set t_k:=T/2+(2*(k:ℝ)+1)*T
    have hIcc:Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T)⊆Set.Icc (t_k -T) (t_k+T):=by
     intro y hy;simp only[Set.mem_Ioc,Set.mem_Icc,t_k]at hy ⊢;push_cast at hy;constructor<;> linarith
    have h1:∫ y in Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤
      ∫ y in Set.Icc (t_k -T) (t_k+T),f y:=
     setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall fun y=> sq_nonneg _) hIcc.eventuallyLE
    have h2:∫ y in Set.Icc (t_k -T) (t_k+T),f y≤
      (1/((2*(k:ℝ)+1/2)*T) ^2)*
       ∫ y in Set.Icc (t_k -T) (t_k+T),‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2:=by
     rw[← integral_const_mul]
     refine setIntegral_mono_on hint.integrableOn ((hcont_num_any (t_k -T) (t_k+T)).const_mul _) measurableSet_Icc fun y hy=> ?_
     dsimp only[t_k]at hy
     have hy_ge:(2*(k:ℝ)+1/2)*T≤ y:=by linarith[hy.1]
     have hy_pos:0< (2*(k:ℝ)+1/2)*T:=by positivity
     have hden:((2*(k:ℝ)+1/2)*T) ^2≤ ‖((1+α:ℝ):ℂ)+Complex.I*y‖ ^2:=
      (sq_le_sq' (by linarith) hy_ge).trans (hden_ge y)
     simp only[f,norm_div,div_pow]
     rw[one_div_mul_eq_div]
     exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have h3:=mvt_l2_tsum t_k T hT a ha0 hsum1 hsum2
    calc ∫ y in Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y
        ≤ (1/((2*(k:ℝ)+1/2)*T) ^2)*(80*S):=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _=(80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2):=by
          field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),hT_pos.ne']
   calc∑k∈Finset.range K,∫ y in Set.Ioc (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y
       ≤∑k∈Finset.range K,((80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2)):=Finset.sum_le_sum hterm
     _=(80/T ^2)*S*∑k∈Finset.range K,(1:ℝ)/(2*(k:ℝ)+1/2) ^2:=by rw[← Finset.mul_sum]
     _≤ (80/T ^2)*S*5:=by gcongr;exact hinv_sum K
     _=(400/T ^2)*S:=by ring
  have hlim:Filter.Tendsto (fun K:ℕ=> ∫ y:ℝ,(Set.Ioc (T/2) (T/2+2*(K:ℝ)*T)).indicator f y)
    Filter.atTop (nhds (∫ y:ℝ,(Set.Ioi (T/2)).indicator f y)):=by
   refine MeasureTheory.tendsto_integral_of_dominated_convergence f
    (fun K=> hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint
    (fun K=> Filter.Eventually.of_forall fun y=> by
     rw[Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _=> sq_nonneg _) _)]
     by_cases hy:y∈Set.Ioc (T/2) (T/2+2*(K:ℝ)*T)
     ·simp only[Set.indicator_of_mem hy];exact le_rfl
     ·simp only[Set.indicator_of_notMem hy];exact sq_nonneg _)
    (Filter.Eventually.of_forall fun y=> ?_)
   by_cases hy:T/2< y
   ·obtain⟨K0,hK0⟩:=exists_nat_gt ((y -T/2)/(2*T))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨K0,fun K hK=> ?_⟩)
    have hle:y≤ T/2+2*(K:ℝ)*T:=by
     have h1:(y -T/2)/(2*T)< (K:ℝ):=lt_of_lt_of_le hK0 (Nat.cast_le.2 hK)
     rw[div_lt_iff₀ (by positivity)]at h1;linarith
    simp[Set.mem_Ioc.2 ⟨hy,hle⟩,Set.mem_Ioi.2 hy]
   ·refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun K=> ?_)
    have h1:y∉Set.Ioc (T/2) (T/2+2*(K:ℝ)*T):=fun h=> hy h.1
    have h2:y∉Set.Ioi (T/2):=hy
    simp[h1,h2]
  simp_rw[integral_indicator measurableSet_Ioc]at hlim
  rw[integral_indicator measurableSet_Ioi]at hlim
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hK_bd)
 have hneg:∫ y in Set.Iio (-(T/2)),f y≤ (400/T ^2)*S:=by
  have hK_bd:∀K:ℕ,∫ y in Set.Ico (-(T/2) -2*(K:ℝ)*T) (-(T/2)),f y≤ (400/T ^2)*S:=by
   intro K
   have hsplit:∫ y in Set.Ico (-(T/2) -2*(K:ℝ)*T) (-(T/2)),f y=
     ∑k∈Finset.range K,∫ y in Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T),f y:=by
    induction K with
    | zero=> simp
    | succ m ih=>
     rw[Finset.sum_range_succ,← ih]
     have hun:Set.Ico (-(T/2) -2*((m+1:ℕ):ℝ)*T) (-(T/2))=
       Set.Ico (-(T/2) -2*((m+1:ℕ):ℝ)*T) (-(T/2) -2*(m:ℝ)*T)∪
       Set.Ico (-(T/2) -2*(m:ℝ)*T) (-(T/2)):=by
      rw[Set.Ico_union_Ico_eq_Ico (by push_cast;nlinarith) (by nlinarith)]
     rw[hun,setIntegral_union (Set.disjoint_left.2 fun y h1 h2=> by linarith[h1.2,h2.1]) measurableSet_Ico hint.integrableOn hint.integrableOn,add_comm]
   rw[hsplit]
   have hterm:∀k∈Finset.range K,
     ∫ y in Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T),f y≤
      (80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2):=by
    intro k _
    set t_k:=-(T/2) -(2*(k:ℝ)+1)*T
    have hIcc:Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T)⊆Set.Icc (t_k -T) (t_k+T):=by
     intro y hy;simp only[Set.mem_Ico,Set.mem_Icc,t_k]at hy ⊢;push_cast at hy;constructor<;> linarith
    have h1:∫ y in Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T),f y≤
      ∫ y in Set.Icc (t_k -T) (t_k+T),f y:=
     setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall fun y=> sq_nonneg _) hIcc.eventuallyLE
    have h2:∫ y in Set.Icc (t_k -T) (t_k+T),f y≤
      (1/((2*(k:ℝ)+1/2)*T) ^2)*
       ∫ y in Set.Icc (t_k -T) (t_k+T),‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2:=by
     rw[← integral_const_mul]
     refine setIntegral_mono_on hint.integrableOn ((hcont_num_any (t_k -T) (t_k+T)).const_mul _) measurableSet_Icc fun y hy=> ?_
     dsimp only[t_k]at hy
     have hy_le:y≤-((2*(k:ℝ)+1/2)*T):=by linarith[hy.2]
     have hy_pos:0< (2*(k:ℝ)+1/2)*T:=by positivity
     have hden:((2*(k:ℝ)+1/2)*T) ^2≤ ‖((1+α:ℝ):ℂ)+Complex.I*y‖ ^2:=
      (by nlinarith:((2*(k:ℝ)+1/2)*T) ^2≤ y ^2).trans (hden_ge y)
     simp only[f,norm_div,div_pow]
     rw[one_div_mul_eq_div]
     exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have h3:=mvt_l2_tsum t_k T hT a ha0 hsum1 hsum2
    calc ∫ y in Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T),f y
        ≤ (1/((2*(k:ℝ)+1/2)*T) ^2)*(80*S):=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _=(80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2):=by
          field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),hT_pos.ne']
   calc∑k∈Finset.range K,∫ y in Set.Ico (-(T/2) -2*((k+1:ℕ):ℝ)*T) (-(T/2) -2*(k:ℝ)*T),f y
       ≤∑k∈Finset.range K,((80/T ^2)*S*(1/(2*(k:ℝ)+1/2) ^2)):=Finset.sum_le_sum hterm
     _=(80/T ^2)*S*∑k∈Finset.range K,(1:ℝ)/(2*(k:ℝ)+1/2) ^2:=by rw[← Finset.mul_sum]
     _≤ (80/T ^2)*S*5:=by gcongr;exact hinv_sum K
     _=(400/T ^2)*S:=by ring
  have hlim:Filter.Tendsto (fun K:ℕ=> ∫ y:ℝ,(Set.Ico (-(T/2) -2*(K:ℝ)*T) (-(T/2))).indicator f y)
    Filter.atTop (nhds (∫ y:ℝ,(Set.Iio (-(T/2))).indicator f y)):=by
   refine MeasureTheory.tendsto_integral_of_dominated_convergence f
    (fun K=> hint.aestronglyMeasurable.indicator measurableSet_Ico) hint
    (fun K=> Filter.Eventually.of_forall fun y=> by
     rw[Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _=> sq_nonneg _) _)]
     by_cases hy:y∈Set.Ico (-(T/2) -2*(K:ℝ)*T) (-(T/2))
     ·simp only[Set.indicator_of_mem hy];exact le_rfl
     ·simp only[Set.indicator_of_notMem hy];exact sq_nonneg _)
    (Filter.Eventually.of_forall fun y=> ?_)
   by_cases hy:y< -(T/2)
   ·obtain⟨K0,hK0⟩:=exists_nat_gt ((-(T/2) -y)/(2*T))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨K0,fun K hK=> ?_⟩)
    have hle:-(T/2) -2*(K:ℝ)*T≤ y:=by
     have h1:(-(T/2) -y)/(2*T)< (K:ℝ):=lt_of_lt_of_le hK0 (Nat.cast_le.2 hK)
     rw[div_lt_iff₀ (by positivity)]at h1;linarith
    simp[Set.mem_Ico.2 ⟨hle,hy⟩,Set.mem_Iio.2 hy]
   ·refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun K=> ?_)
    have h1:y∉Set.Ico (-(T/2) -2*(K:ℝ)*T) (-(T/2)):=fun h=> hy h.2
    have h2:y∉Set.Iio (-(T/2)):=hy
    simp[h1,h2]
  simp_rw[integral_indicator measurableSet_Ico]at hlim
  rw[integral_indicator measurableSet_Iio]at hlim
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hK_bd)
 linarith[show(400/T ^2)*S+(400/T ^2)*S=(800/T ^2)*S by ring]
private lemma g_vonMangoldt_dirichlet_eq(P:Finset ℕ) (hP:∀p∈P,Nat.Prime p)
  (h:ℕ → ℂ) (hh_bd:∀n,‖h n‖≤ 1) (s:ℂ) (hs:1< s.re):
  let g:ℕ → ℂ:=fun n=> if isSmoothP P n then∏p∈n.primeFactors,(h p) ^(n.factorization p) else 0
  (∑' n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ) ^(-s))=
   ∑p∈P,(h p*((p:ℝ):ℂ) ^(-s)*(Real.log (p:ℝ):ℂ))/(1 -h p*((p:ℝ):ℂ) ^(-s)):=by
 intro g
 let b:ℕ → ℕ → ℂ:=fun p n=>
  if∃k:ℕ,1≤ k∧n=p ^k then (g n*(Λ n:ℂ))*((n:ℝ):ℂ) ^(-s) else 0
 have hb_sum:∀p∈P,Summable (b p)∧
   (∑' n:ℕ,b p n)=(h p*((p:ℝ):ℂ) ^(-s)*(Real.log (p:ℝ):ℂ))/(1 -h p*((p:ℝ):ℂ) ^(-s)):=by
  intro p hp
  have hp_pr:=hP p hp
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
  have hp_gt1:(1:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.one_lt
  set z:=h p*((p:ℝ):ℂ) ^(-s)
  have hz_norm:‖z‖< 1:=by
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,Complex.neg_re,Real.rpow_neg hp_pos.le]
   have h1:(p:ℝ) ^s.re> 1:=Real.one_lt_rpow hp_gt1 (by linarith)
   calc ‖h p‖*((p:ℝ) ^s.re)⁻¹≤ 1*((p:ℝ) ^s.re)⁻¹:=mul_le_mul_of_nonneg_right (hh_bd p) (by positivity)
     _=((p:ℝ) ^s.re)⁻¹:=one_mul _
     _< 1:=inv_lt_one_of_one_lt₀ h1
  have hpow_inj:Function.Injective (fun k:ℕ=> p ^(k+1)):=fun k1 k2 he=> by
   have:=Nat.pow_right_injective hp_pr.two_le he;omega
  have hb_val:∀k:ℕ,b p (p ^(k+1))=z ^(k+1)*(Real.log (p:ℝ):ℂ):=by
   intro k
   have hex:∃j:ℕ,1≤ j∧p ^(k+1)=p ^j:=⟨k+1,by omega,rfl⟩
   simp only[b,if_pos hex]
   have hsm:isSmoothP P (p ^(k+1)):=by
    refine⟨Nat.pos_of_ne_zero (pow_ne_zero _ hp_pr.ne_zero),fun q hq=> ?_⟩
    have hq_pr:=Nat.prime_of_mem_primeFactors hq
    have hq_dvd:=Nat.dvd_of_mem_primeFactors hq
    have:=(hq_pr.dvd_of_dvd_pow hq_dvd)
    rw[(Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp this];exact hp
   have hg_val:g (p ^(k+1))=(h p) ^(k+1):=by
    simp only[g,if_pos hsm,Nat.primeFactors_pow _ (Nat.succ_ne_zero k),hp_pr.primeFactors,
     Finset.prod_singleton,hp_pr.factorization_pow,Finsupp.single_eq_same]
   have hΛ_val:Λ (p ^(k+1))=Real.log (p:ℝ):=by
    rw[ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
   have hcp:((p ^(k+1):ℕ):ℂ) ^(-s)=(((p:ℝ):ℂ) ^(-s)) ^(k+1):=by
    rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (pow_ne_zero _ (by exact_mod_cast hp_pos.ne')),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),← Complex.exp_nat_mul]
    rw[← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log hp_pos.le,Real.log_pow]
    congr 1;push_cast;ring
   rw[hg_val,hΛ_val,show(((p ^(k+1):ℕ):ℝ):ℂ)=((p ^(k+1):ℕ):ℂ) by push_cast;rfl,hcp,mul_pow]
   ring
  have hgeom:HasSum (fun k:ℕ=> z ^(k+1)*(Real.log (p:ℝ):ℂ))
    ((z*(Real.log (p:ℝ):ℂ))/(1 -z)):=by
   have h1:=(hasSum_geometric_of_norm_lt_one hz_norm).mul_left (z*(Real.log (p:ℝ):ℂ))
   rw[div_eq_mul_inv]
   exact h1.congr_fun fun k=> by rw[pow_succ];ring
  have hcomp:HasSum (b p) ((z*(Real.log (p:ℝ):ℂ))/(1 -z)):=by
   rw[← hpow_inj.hasSum_iff]
   ·exact hgeom.congr_fun hb_val
   ·intro n hn
    simp only[b];split_ifs with hex
    ·rcases hex with⟨j,hj,rfl⟩
     exfalso;exact hn ⟨j -1,by simp[Nat.sub_add_cancel hj]⟩
    ·rfl
  exact⟨hcomp.summable,hcomp.tsum_eq⟩
 have hpt:∀n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ) ^(-s)=∑p∈P,b p n:=by
  intro n
  by_cases hsm:isSmoothP P n
  ·by_cases hpp:IsPrimePow n
   ·rcases hpp with⟨p,k,hp_pr,hk_pos,rfl⟩
    have hp_nat:Nat.Prime p:=Nat.prime_iff.mpr hp_pr
    have hp_mem:p∈P:=hsm.2 p (Nat.mem_primeFactors.2 ⟨hp_nat,dvd_pow_self p (by omega),Nat.one_le_iff_ne_zero.1 hsm.1⟩)
    rw[Finset.sum_eq_single p]
    ·simp only[b,if_pos (⟨k,hk_pos,rfl⟩:∃j,1≤ j∧p ^k=p ^j)]
    ·intro q hq hqp
     simp only[b];split_ifs with hex
     ·rcases hex with⟨j,hj,heq⟩
      have hq_pr:=hP q hq
      have hq_dvd:q∣p ^k:=by rw[heq];exact dvd_pow_self q (by omega)
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq_pr hp_nat).mp (hq_pr.dvd_of_dvd_pow hq_dvd)) hqp
     ·rfl
    ·intro hnot;exact absurd hp_mem hnot
   ·have hΛ0:Λ n=0:=by rw[ArithmeticFunction.vonMangoldt_apply,if_neg hpp]
    rw[hΛ0];simp only[Complex.ofReal_zero,mul_zero,zero_mul]
    symm;refine Finset.sum_eq_zero fun p hp=> ?_
    simp only[b];split_ifs with hex
    ·rcases hex with⟨k,hk,rfl⟩
     exact absurd ((hP p hp).isPrimePow.pow (by omega)) hpp
    ·rfl
  ·have hg0:g n=0:=by simp[g,hsm]
   rw[hg0];simp only[zero_mul]
   symm;refine Finset.sum_eq_zero fun p _=> ?_
   simp only[b,hg0,zero_mul,ite_self]
 simp_rw[hpt]
 rw[Summable.tsum_finsetSum (fun p hp=> (hb_sum p hp).1)]
 exact Finset.sum_congr rfl fun p hp=> (hb_sum p hp).2
set_option maxHeartbeats 1600000 in
private lemma alpha_integral_bound(x T M:ℝ) (hx:Real.exp 16≤ x) (hT1:1≤ T) (hTlog:T≤ Real.log x)
  (hM0:0≤ M):
  let L:=Real.log x
  let A:=Real.exp 30*L*Real.exp (-M)
  let D:=2*Real.exp 24*L
  let m:ℝ → ℝ:=fun α=> min L (1/α)
  (∫ α in Set.Ioc (0:ℝ) 1,min A (2/α)*m α)≤ 64*Real.exp 30*L*Real.exp (-M)*(M+1)∧
  (∫ α in Set.Ioc (0:ℝ) 1,(D*α/T)*m α)≤ 2*Real.exp 24*L/T∧
  (∫ α in Set.Ioc (0:ℝ) 1,Real.sqrt (m α/T))≤ 2*L/T∧
  (∫ α in Set.Ioc (0:ℝ) 1,m α ^2/T)≤ 2*L/T:=by
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 16) hx
 set L:=Real.log x
 have hL_ge:16≤ L:=by have:=Real.log_le_log (Real.exp_pos 16) hx;rwa[Real.log_exp]at this
 have hL_pos:0< L:=by linarith
 have hT_pos:0< T:=by linarith
 set A:=Real.exp 30*L*Real.exp (-M)
 set D:=2*Real.exp 24*L
 set m:ℝ → ℝ:=fun α=> min L (1/α)
 have hA_pos:0< A:=by positivity
 have hinv_L_lt1:1/L< 1:=by rw[div_lt_one hL_pos];linarith
 have hpart4:∫ α in Set.Ioc (0:ℝ) 1,m α ^2/T≤ 2*L/T:=by
  have hsplit:Set.Ioc (0:ℝ) 1=Set.Ioc 0 (1/L)∪Set.Ioc (1/L) 1:=
   (Set.Ioc_union_Ioc_eq_Ioc (by positivity) hinv_L_lt1.le).symm
  have hint1:IntegrableOn (fun α:ℝ=> m α ^2/T) (Set.Ioc 0 (1/L)):=by
   have heq:Set.EqOn (fun α:ℝ=> m α ^2/T) (fun _=> L ^2/T) (Set.Ioc 0 (1/L)):=fun α hα=> by
    have h1:L≤ 1/α:=(le_div_iff₀ hα.1).2 (by have:=(le_div_iff₀ hL_pos).1 hα.2;linarith)
    dsimp only[m];rw[min_eq_left h1]
   exact(integrableOn_const (hs:=measure_Ioc_lt_top.ne)).congr_fun heq.symm measurableSet_Ioc
  have hint2:IntegrableOn (fun α:ℝ=> m α ^2/T) (Set.Ioc (1/L) 1):=by
   have heq:Set.EqOn (fun α:ℝ=> m α ^2/T) (fun α=> (1/α) ^2/T) (Set.Ioc (1/L) 1):=fun α hα=> by
    have hα_pos:0< α:=lt_trans (by positivity) hα.1
    have h1:1/α≤ L:=(div_le_iff₀ hα_pos).2 (by have:=(div_lt_iff₀ hL_pos).1 hα.1;linarith)
    dsimp only[m];rw[min_eq_right h1]
   have hcont:ContinuousOn (fun α:ℝ=> (1/α) ^2/T) (Set.Icc (1/L) 1):=by
    refine ContinuousOn.div (ContinuousOn.pow (ContinuousOn.div continuousOn_const continuousOn_id fun α hα=> (lt_of_lt_of_le (by positivity) hα.1).ne') 2) continuousOn_const (fun _ _=> hT_pos.ne')
   exact(hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
  rw[hsplit,setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]
  have hI1:∫ α in Set.Ioc (0:ℝ) (1/L),m α ^2/T=L/T:=by
   have heq:Set.EqOn (fun α:ℝ=> m α ^2/T) (fun _=> L ^2/T) (Set.Ioc 0 (1/L)):=fun α hα=> by
    have h1:L≤ 1/α:=(le_div_iff₀ hα.1).2 (by have:=(le_div_iff₀ hL_pos).1 hα.2;linarith)
    dsimp only[m];rw[min_eq_left h1]
   rw[setIntegral_congr_fun measurableSet_Ioc heq,setIntegral_const,smul_eq_mul,
     Real.volume_real_Ioc_of_le (by positivity),sub_zero]
   field_simp[hL_pos.ne',hT_pos.ne']
  have hI2:∫ α in Set.Ioc (1/L) 1,m α ^2/T≤ L/T:=by
   have heq:Set.EqOn (fun α:ℝ=> m α ^2/T) (fun α=> (1/T)*α ^(-2:ℝ)) (Set.Ioc (1/L) 1):=fun α hα=> by
    have hα_pos:0< α:=lt_trans (by positivity) hα.1
    have h1:1/α≤ L:=(div_le_iff₀ hα_pos).2 (by have:=(div_lt_iff₀ hL_pos).1 hα.1;linarith)
    dsimp only[m];rw[min_eq_right h1,Real.rpow_neg hα_pos.le,Real.rpow_two,one_div_pow];ring
   rw[setIntegral_congr_fun measurableSet_Ioc heq,integral_const_mul,
     ← intervalIntegral.integral_of_le hinv_L_lt1.le,
     integral_rpow (Or.inr ⟨by norm_num,by intro h;rw[Set.uIcc_of_le hinv_L_lt1.le]at h;linarith[h.1,show(0:ℝ)< 1/L by positivity]⟩)]
   have hpow:(1/L) ^((-2:ℝ)+1)=L:=by
    rw[show(-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one,one_div,inv_inv]
   rw[Real.one_rpow,hpow]
   have:(1/T)*((1 -L)/(-2+1))=(L -1)/T:=by ring
   rw[this];exact div_le_div_of_nonneg_right (by linarith) hT_pos.le
  linarith[show L/T+L/T=2*L/T by ring]
 have hpart3:∫ α in Set.Ioc (0:ℝ) 1,Real.sqrt (m α/T)≤ 2*L/T:=by
  have hdom:IntegrableOn (fun α:ℝ=> (1/Real.sqrt T)*α ^(-(1/2:ℝ))) (Set.Ioc 0 1):=by
   have h1:IntervalIntegrable (fun α:ℝ=> α ^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
   exact(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (h1.const_mul _)
  have hmeas:IntegrableOn (fun α:ℝ=> Real.sqrt (m α/T)) (Set.Ioc 0 1):=by
   refine hdom.mono' ?_ ?_
   ·exact(((measurable_const.min (measurable_const.div measurable_id)).div_const T).sqrt).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    rw[Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle:m α/T≤ (1/α)/T:=div_le_div_of_nonneg_right (min_le_right _ _) hT_pos.le
    calc Real.sqrt (m α/T)≤ Real.sqrt ((1/α)/T):=Real.sqrt_le_sqrt hle
      _=(1/Real.sqrt T)*α ^(-(1/2:ℝ)):=by
          rw[div_div,mul_comm α T,Real.sqrt_div zero_le_one,Real.sqrt_one,
              Real.sqrt_mul hT_pos.le,← one_div_mul_one_div,Real.rpow_neg hα.1.le,← Real.sqrt_eq_rpow,← one_div (Real.sqrt α)]
  have hle1:∫ α in Set.Ioc (0:ℝ) 1,Real.sqrt (m α/T)≤
    ∫ α in Set.Ioc (0:ℝ) 1,(1/Real.sqrt T)*α ^(-(1/2:ℝ)):=by
   refine setIntegral_mono_on hmeas hdom measurableSet_Ioc fun α hα=> ?_
   have hle:m α/T≤ (1/α)/T:=div_le_div_of_nonneg_right (min_le_right _ _) hT_pos.le
   calc Real.sqrt (m α/T)≤ Real.sqrt ((1/α)/T):=Real.sqrt_le_sqrt hle
     _=(1/Real.sqrt T)*α ^(-(1/2:ℝ)):=by
         rw[div_div,mul_comm α T,Real.sqrt_div zero_le_one,Real.sqrt_one,
             Real.sqrt_mul hT_pos.le,← one_div_mul_one_div,Real.rpow_neg hα.1.le,← Real.sqrt_eq_rpow,← one_div (Real.sqrt α)]
  have heval:∫ α in Set.Ioc (0:ℝ) 1,(1/Real.sqrt T)*α ^(-(1/2:ℝ))=2/Real.sqrt T:=by
   rw[integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
   rw[Real.one_rpow,Real.zero_rpow (by norm_num)];ring
  have hsqrt_le:2/Real.sqrt T≤ 2*L/T:=by
   rw[div_le_div_iff₀ (Real.sqrt_pos.2 hT_pos) hT_pos]
   have h1:T≤ L*Real.sqrt T:=by
    have hsq:Real.sqrt T≥ 1:=Real.one_le_sqrt.2 hT1
    nlinarith[hTlog]
   linarith
  exact hle1.trans (heval.le.trans hsqrt_le)
 have hpart2:∫ α in Set.Ioc (0:ℝ) 1,(D*α/T)*m α≤ 2*Real.exp 24*L/T:=by
  have hmeas:IntegrableOn (fun α:ℝ=> (D*α/T)*m α) (Set.Ioc 0 1):=by
   refine(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=D/T)).mono' ?_ ?_
   ·exact(((measurable_const.mul measurable_id).div_const T).mul
     (measurable_const.min (measurable_const.div measurable_id))).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    have hm_nn:0≤ m α:=le_min hL_pos.le (div_nonneg zero_le_one hα.1.le)
    have hD_nn:0≤ D:=by positivity
    rw[Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hD_nn hα.1.le) hT_pos.le) hm_nn)]
    have h1:α*m α≤ 1:=by
     calc α*m α≤ α*(1/α):=mul_le_mul_of_nonneg_left (min_le_right _ _) hα.1.le
       _=1:=mul_one_div_cancel hα.1.ne'
    calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
      _≤ (D/T)*1:=mul_le_mul_of_nonneg_left h1 (by positivity)
      _=D/T:=mul_one _
  calc ∫ α in Set.Ioc (0:ℝ) 1,(D*α/T)*m α
      ≤ ∫ _α in Set.Ioc (0:ℝ) 1,(D/T):=by
        refine setIntegral_mono_on hmeas (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) measurableSet_Ioc fun α hα=> ?_
        have h1:α*m α≤ 1:=by
          calc α*m α≤ α*(1/α):=mul_le_mul_of_nonneg_left (min_le_right _ _) hα.1.le
            _=1:=mul_one_div_cancel hα.1.ne'
        calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
          _≤ (D/T)*1:=mul_le_mul_of_nonneg_left h1 (by positivity)
          _=D/T:=mul_one _
    _=D/T:=by rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one];ring
 have hpart1:∫ α in Set.Ioc (0:ℝ) 1,min A (2/α)*m α≤ 64*Real.exp 30*L*Real.exp (-M)*(M+1):=by
  have hmeas_f:Measurable (fun α:ℝ=> min A (2/α)*m α):=
   (measurable_const.min (measurable_const.div measurable_id)).mul
    (measurable_const.min (measurable_const.div measurable_id))
  have hbd_f:∀α∈Set.Ioc (0:ℝ) 1,min A (2/α)*m α≤ A*L:=fun α hα=>
   mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hL_pos.le (div_nonneg zero_le_one hα.1.le)) hA_pos.le
  have hint_f:∀a b:ℝ,0≤ a → a≤ b → b≤ 1 → IntegrableOn (fun α:ℝ=> min A (2/α)*m α) (Set.Ioc a b):=by
   intro a b ha hab hb
   have hsub:Set.Ioc a b⊆Set.Ioc 0 1:=fun α hα=> ⟨lt_of_le_of_lt ha hα.1,hα.2.trans hb⟩
   refine(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=A*L)).mono'
    hmeas_f.aestronglyMeasurable ?_
   refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
   have hα1:=hsub hα
   rw[Real.norm_of_nonneg (mul_nonneg (le_min hA_pos.le (div_nonneg (by norm_num) hα1.1.le)) (le_min hL_pos.le (div_nonneg zero_le_one hα1.1.le)))]
   exact hbd_f α hα1
  set α₀:=1/L
  set α₁:=min 1 (2/A)
  have hα₀_pos:0< α₀:=by positivity
  have hα₁_pos:0< α₁:=lt_min zero_lt_one (by positivity)
  have hα₁_le1:α₁≤ 1:=min_le_left _ _
  by_cases hcmp:α₁≤ α₀
  ·
   have hα₁_eq:α₁=2/A:=by
    have hlt:2/A≤ 1:=by
     by_contra h;push_neg at h
     have:α₁=1:=min_eq_left h.le
     linarith
    exact min_eq_right hlt
   have h2L_le_A:2*L≤ A:=by
    have h1:2/A≤ 1/L:=by linarith
    rw[div_le_div_iff₀ hA_pos hL_pos]at h1;linarith
   have hun1:Set.Ioc (0:ℝ) 1=Set.Ioc 0 α₁∪(Set.Ioc α₁ α₀∪Set.Ioc α₀ 1):=by
    rw[Set.Ioc_union_Ioc_eq_Ioc hcmp hinv_L_lt1.le,Set.Ioc_union_Ioc_eq_Ioc hα₁_pos.le (hcmp.trans hinv_L_lt1.le)]
   rw[hun1,
     setIntegral_union (Set.disjoint_union_right.2 ⟨Set.Ioc_disjoint_Ioc_of_le le_rfl,Set.Ioc_disjoint_Ioc_of_le hcmp⟩)
      (measurableSet_Ioc.union measurableSet_Ioc) (hint_f 0 α₁ le_rfl hα₁_pos.le hα₁_le1)
      ((hint_f α₁ α₀ hα₁_pos.le hcmp hinv_L_lt1.le).union (hint_f α₀ 1 hα₀_pos.le hinv_L_lt1.le le_rfl)),
     setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_f α₁ α₀ hα₁_pos.le hcmp hinv_L_lt1.le) (hint_f α₀ 1 hα₀_pos.le hinv_L_lt1.le le_rfl)]
   have hI1:∫ α in Set.Ioc (0:ℝ) α₁,min A (2/α)*m α≤ 2*L:=by
    calc ∫ α in Set.Ioc (0:ℝ) α₁,min A (2/α)*m α
        ≤ ∫ _α in Set.Ioc (0:ℝ) α₁,A*L:=
          setIntegral_mono_on (hint_f 0 α₁ le_rfl hα₁_pos.le hα₁_le1) (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun α hα=> hbd_f α ⟨hα.1,hα.2.trans hα₁_le1⟩
      _=A*L*α₁:=by rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hα₁_pos.le];ring
      _≤ A*L*(2/A):=by gcongr;exact min_le_right _ _
      _=2*L:=by field_simp[hA_pos.ne']
   have hI2:∫ α in Set.Ioc α₁ α₀,min A (2/α)*m α≤ 60*L:=by
    have hcont_g:ContinuousOn (fun α:ℝ=> 2*L*α⁻¹) (Set.Icc α₁ α₀):=
     continuousOn_const.mul (continuousOn_inv₀.mono fun α hα=> (lt_of_lt_of_le hα₁_pos hα.1).ne')
    calc ∫ α in Set.Ioc α₁ α₀,min A (2/α)*m α
        ≤ ∫ α in Set.Ioc α₁ α₀,2*L*α⁻¹:=by
          refine setIntegral_mono_on (hint_f α₁ α₀ hα₁_pos.le hcmp hinv_L_lt1.le)
            (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun α hα=> ?_
          have hα_pos:0< α:=lt_trans hα₁_pos hα.1
          have h1:=mul_le_mul (min_le_right A (2/α)) (min_le_left L (1/α)) (le_min hL_pos.le (by positivity)) (by positivity)
          linarith[show(2/α)*L=2*L*α⁻¹ by ring]
      _=2*L*Real.log (α₀/α₁):=by
          rw[integral_const_mul,← intervalIntegral.integral_of_le hcmp,
              integral_inv_of_pos hα₁_pos hα₀_pos]
      _≤ 2*L*30:=by
          have hratio:α₀/α₁≤ Real.exp 30:=by
            rw[hα₁_eq]
            have h1:α₀/(2/A)=Real.exp 30*Real.exp (-M)/2:=by
              simp only[α₀,A];field_simp[hL_pos.ne',(Real.exp_pos 30).ne',(Real.exp_pos (-M)).ne']
            rw[h1]
            have h2:Real.exp (-M)≤ 1:=Real.exp_le_one_iff.2 (by linarith)
            nlinarith[Real.exp_pos 30]
          have hlog:Real.log (α₀/α₁)≤ 30:=by
            have:=Real.log_le_log (by positivity) hratio
            rwa[Real.log_exp]at this
          nlinarith
      _=60*L:=by ring
   have hI3:∫ α in Set.Ioc α₀ 1,min A (2/α)*m α≤ 2*L:=by
    have hcont_g:ContinuousOn (fun α:ℝ=> 2*α ^(-2:ℝ)) (Set.Icc α₀ 1):=
     continuousOn_const.mul (continuousOn_id.rpow_const fun α hα=> Or.inl (lt_of_lt_of_le hα₀_pos hα.1).ne')
    calc ∫ α in Set.Ioc α₀ 1,min A (2/α)*m α
        ≤ ∫ α in Set.Ioc α₀ 1,2*α ^(-2:ℝ):=by
          refine setIntegral_mono_on (hint_f α₀ 1 hα₀_pos.le hinv_L_lt1.le le_rfl)
            (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun α hα=> ?_
          have hα_pos:0< α:=lt_trans hα₀_pos hα.1
          have h1:=mul_le_mul (min_le_right A (2/α)) (min_le_right L (1/α)) (by positivity) (by positivity)
          have h2:(2/α)*(1/α)=2*α ^(-2:ℝ):=by
            rw[Real.rpow_neg hα_pos.le,Real.rpow_two];ring
          linarith
      _=2*(L -1):=by
          rw[integral_const_mul,← intervalIntegral.integral_of_le hinv_L_lt1.le,
              integral_rpow (Or.inr ⟨by norm_num,by intro h;rw[Set.uIcc_of_le hinv_L_lt1.le]at h;linarith[h.1]⟩)]
          have hpow:α₀ ^((-2:ℝ)+1)=L:=by
            simp only[α₀];rw[show(-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one,one_div,inv_inv]
          rw[Real.one_rpow,hpow];ring
      _≤ 2*L:=by linarith
   have hfinal:64*L≤ 64*Real.exp 30*L*Real.exp (-M)*(M+1):=by
    have:64*L≤ 32*A:=by linarith[h2L_le_A]
    have:A≤ A*(M+1):=le_mul_of_one_le_right hA_pos.le (by linarith)
    nlinarith[show 64*Real.exp 30*L*Real.exp (-M)*(M+1)=64*A*(M+1) by simp only[A];ring]
   linarith
  ·
   push_neg at hcmp
   have hun1:Set.Ioc (0:ℝ) 1=Set.Ioc 0 α₀∪(Set.Ioc α₀ α₁∪Set.Ioc α₁ 1):=by
    rw[Set.Ioc_union_Ioc_eq_Ioc hcmp.le hα₁_le1,Set.Ioc_union_Ioc_eq_Ioc hα₀_pos.le (hcmp.le.trans hα₁_le1)]
   rw[hun1,
     setIntegral_union (Set.disjoint_union_right.2 ⟨Set.Ioc_disjoint_Ioc_of_le le_rfl,Set.Ioc_disjoint_Ioc_of_le hcmp.le⟩)
      (measurableSet_Ioc.union measurableSet_Ioc) (hint_f 0 α₀ le_rfl hα₀_pos.le hinv_L_lt1.le)
      ((hint_f α₀ α₁ hα₀_pos.le hcmp.le hα₁_le1).union (hint_f α₁ 1 hα₁_pos.le hα₁_le1 le_rfl)),
     setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_f α₀ α₁ hα₀_pos.le hcmp.le hα₁_le1) (hint_f α₁ 1 hα₁_pos.le hα₁_le1 le_rfl)]
   have hI1:∫ α in Set.Ioc (0:ℝ) α₀,min A (2/α)*m α≤ A:=by
    calc ∫ α in Set.Ioc (0:ℝ) α₀,min A (2/α)*m α
        ≤ ∫ _α in Set.Ioc (0:ℝ) α₀,A*L:=
          setIntegral_mono_on (hint_f 0 α₀ le_rfl hα₀_pos.le hinv_L_lt1.le) (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun α hα=> hbd_f α ⟨hα.1,hα.2.trans hinv_L_lt1.le⟩
      _=A*L*α₀:=by rw[setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hα₀_pos.le];ring
      _=A:=by simp only[α₀];field_simp[hL_pos.ne']
   have hI2:∫ α in Set.Ioc α₀ α₁,min A (2/α)*m α≤ A*M:=by
    have hcont_g:ContinuousOn (fun α:ℝ=> A*α⁻¹) (Set.Icc α₀ α₁):=
     continuousOn_const.mul (continuousOn_inv₀.mono fun α hα=> (lt_of_lt_of_le hα₀_pos hα.1).ne')
    calc ∫ α in Set.Ioc α₀ α₁,min A (2/α)*m α
        ≤ ∫ α in Set.Ioc α₀ α₁,A*α⁻¹:=by
          refine setIntegral_mono_on (hint_f α₀ α₁ hα₀_pos.le hcmp.le hα₁_le1)
            (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun α hα=> ?_
          have hα_pos:0< α:=lt_trans hα₀_pos hα.1
          have h1:=mul_le_mul (min_le_left A (2/α)) (min_le_right L (1/α)) (by positivity) hA_pos.le
          linarith[show A*(1/α)=A*α⁻¹ by ring]
      _=A*Real.log (α₁/α₀):=by
          rw[integral_const_mul,← intervalIntegral.integral_of_le hcmp.le,
              integral_inv_of_pos hα₀_pos hα₁_pos]
      _≤ A*M:=by
          have hratio:α₁/α₀≤ Real.exp M:=by
            calc α₁/α₀≤ (2/A)/(1/L):=div_le_div_of_nonneg_right (min_le_right _ _) hα₀_pos.le
              _=2*Real.exp (-30)*Real.exp M:=by
                  simp only[A];rw[Real.exp_neg,Real.exp_neg];field_simp[hL_pos.ne',(Real.exp_pos 30).ne',(Real.exp_pos M).ne']
              _≤ 1*Real.exp M:=by
                  have h30:2*Real.exp (-30)≤ 1:=by
                    rw[Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos 30)];linarith[Real.add_one_le_exp 30]
                  exact mul_le_mul_of_nonneg_right h30 (Real.exp_pos M).le
              _=Real.exp M:=one_mul _
          have hlog:Real.log (α₁/α₀)≤ M:=by
            have:=Real.log_le_log (by positivity) hratio
            rwa[Real.log_exp]at this
          exact mul_le_mul_of_nonneg_left hlog hA_pos.le
   have hI3:∫ α in Set.Ioc α₁ 1,min A (2/α)*m α≤ A:=by
    by_cases h1:1≤ 2/A
    ·have hα₁_eq:α₁=1:=min_eq_left h1
     rw[hα₁_eq,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure];exact hA_pos.le
    ·push_neg at h1
     have hα₁_eq:α₁=2/A:=min_eq_right h1.le
     have hcont_g:ContinuousOn (fun α:ℝ=> 2*α ^(-2:ℝ)) (Set.Icc α₁ 1):=
      continuousOn_const.mul (continuousOn_id.rpow_const fun α hα=> Or.inl (lt_of_lt_of_le hα₁_pos hα.1).ne')
     calc ∫ α in Set.Ioc α₁ 1,min A (2/α)*m α
         ≤ ∫ α in Set.Ioc α₁ 1,2*α ^(-2:ℝ):=by
           refine setIntegral_mono_on (hint_f α₁ 1 hα₁_pos.le hα₁_le1 le_rfl)
             (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun α hα=> ?_
           have hα_pos:0< α:=lt_trans hα₁_pos hα.1
           have h2:=mul_le_mul (min_le_right A (2/α)) (min_le_right L (1/α)) (by positivity) (by positivity)
           have h3:(2/α)*(1/α)=2*α ^(-2:ℝ):=by
             rw[Real.rpow_neg hα_pos.le,Real.rpow_two];ring
           linarith
       _=2*(α₁⁻¹ -1):=by
           rw[integral_const_mul,← intervalIntegral.integral_of_le hα₁_le1,
               integral_rpow (Or.inr ⟨by norm_num,by intro h;rw[Set.uIcc_of_le hα₁_le1]at h;linarith[h.1]⟩)]
           rw[Real.one_rpow,show(-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one];ring
       _≤ 2*α₁⁻¹:=by linarith
       _=A:=by rw[hα₁_eq];field_simp[hA_pos.ne']
   have hfinal:A+A*M+A≤ 64*Real.exp 30*L*Real.exp (-M)*(M+1):=by
    nlinarith[show 64*Real.exp 30*L*Real.exp (-M)*(M+1)=64*A*(M+1) by simp only[A];ring]
   linarith
 exact⟨hpart1,hpart2,hpart3,hpart4⟩
end IntegralHalasz
set_option maxHeartbeats 1600000 in
theorem sub_H2:
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2:=by
 refine⟨10 ^21,Real.exp 16,by positivity,?_⟩
 intro x T M hx hT1 hTlog hM0 h hh1 hh_mul hh_bd hh6 hM
 have hx_pos:0< x:=lt_of_lt_of_le (Real.exp_pos 16) hx
 have hlogx_ge16:16≤ Real.log x:=by have:=Real.log_le_log (Real.exp_pos 16) hx;rwa[Real.log_exp]at this
 have hT_pos:0< T:=by linarith
 have he2_pos:0< Real.exp 2:=Real.exp_pos 2
 have he2_le_x:Real.exp 2≤ x:=(Real.exp_le_exp.2 (by norm_num:(2:ℝ)≤ 16)).trans hx
 set P_x:=(Finset.Icc 5 ⌊x⌋₊).filter Nat.Prime with hPx_def
 have hP_pr:∀p∈P_x,Nat.Prime p:=fun p hp=> (Finset.mem_filter.mp hp).2
 have hP_ge5:∀p∈P_x,5≤ p:=fun p hp=> (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
 let ft:ℕ → ℂ:=fun n=> if IntegralHalasz.isSmoothP P_x n then h n else 0
 let g:ℕ → ℂ:=fun n=> if IntegralHalasz.isSmoothP P_x n then∏p∈n.primeFactors,(h p) ^(n.factorization p) else 0
 have hft_eq_h:∀n∈Finset.Icc 1 ⌊x⌋₊,ft n=h n:=by
  intro n hn
  by_cases h23:2∣n∨3∣n
  ·simp only[ft,hh6 n h23,ite_eq_right_iff]
   intro hsm;exfalso
   rcases h23 with h2|h3
   ·have:=hP_ge5 2 (hsm.2 2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two,h2,Nat.one_le_iff_ne_zero.1 hsm.1⟩));omega
   ·have:=hP_ge5 3 (hsm.2 3 (Nat.mem_primeFactors.2 ⟨Nat.prime_three,h3,Nat.one_le_iff_ne_zero.1 hsm.1⟩));omega
  ·have hsm:IntegralHalasz.isSmoothP P_x n:=by
    refine⟨(Finset.mem_Icc.mp hn).1,fun p hp=> ?_⟩
    have hp_pr:=Nat.prime_of_mem_primeFactors hp
    have hp_dvd:=Nat.dvd_of_mem_primeFactors hp
    have hp_le:p≤ ⌊x⌋₊:=(Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hp_dvd).trans (Finset.mem_Icc.mp hn).2
    have hp5:5≤ p:=by
     have:=hp_pr.two_le
     by_contra hlt
     have hcase:p=2∨p=3∨p=4:=by omega
     rcases hcase with rfl|rfl|rfl
     ·exact h23 (Or.inl hp_dvd)
     ·exact h23 (Or.inr hp_dvd)
     ·exact absurd hp_pr (by norm_num)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp5,hp_le⟩,hp_pr⟩
   simp[ft,hsm]
 have hft_bd:∀n,‖ft n‖≤ 1:=fun n=> by
  simp only[ft];split_ifs
  ·exact hh_bd n
  ·simp
 have hg_bd:∀n,‖g n‖≤ 1:=fun n=> by
  simp only[g];split_ifs
  ·rw[norm_prod]
   exact Finset.prod_le_one (fun _ _=> by positivity) fun p _=> by
    rw[norm_pow];exact pow_le_one₀ (norm_nonneg _) (hh_bd p)
  ·simp
 have habs:=IntegralHalasz.fubini_absorption h hh_bd x ((Real.exp_le_exp.2 (by norm_num:(4:ℝ)≤ 16)).trans hx)
 set Lfn:ℝ → ℂ:=fun y=>∑n∈Finset.Icc 1 ⌊y⌋₊,h n*(Real.log (n:ℝ):ℂ)
 have hLfn_eq:∀y:ℝ,y≤ x → Lfn y=∑n∈Finset.Icc 1 ⌊y⌋₊,ft n*(Real.log (n:ℝ):ℂ):=by
  intro y hy
  refine Finset.sum_congr rfl fun n hn=> ?_
  have hn_x:n∈Finset.Icc 1 ⌊x⌋₊:=Finset.mem_Icc.2 ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hy)⟩
  rw[hft_eq_h n hn_x]
 have h1log_le:∀y∈Set.Icc (Real.exp 2) x,
   ‖Lfn y‖/(y ^2*Real.log y)≤ 4*∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α):=by
  intro y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  have hlogy_ge2:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
  have hint_α:∫ α in Set.Ioc (0:ℝ) 1,y ^(-(2*α))=(1 -y ^(-2:ℝ))/(2*Real.log y):=by
   have heq:(fun α:ℝ=> y ^(-(2*α)))=fun α=> Real.exp (-(2*Real.log y)*α):=by
    funext α;rw[Real.rpow_def_of_pos hy_pos];congr 1;ring
   rw[heq,← intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤ 1),
     intervalIntegral.integral_comp_mul_left (f:=Real.exp) (show-(2*Real.log y)≠0 by linarith),
     integral_exp,smul_eq_mul]
   have h1:Real.exp (-(2*Real.log y)*1)=y ^(-2:ℝ):=by
    rw[Real.rpow_def_of_pos hy_pos];congr 1;ring
   have h0:Real.exp (-(2*Real.log y)*0)=1:=by simp
   rw[h1,h0,inv_neg];ring
  have hy2_le:y ^(-2:ℝ)≤ 1/2:=by
   have h1:y ^(-2:ℝ)≤ (Real.exp 2) ^(-2:ℝ):=
    Real.rpow_le_rpow_of_nonpos he2_pos hy.1 (by norm_num)
   have h2:(Real.exp 2) ^(-2:ℝ)=Real.exp (-4):=by
    rw[Real.rpow_def_of_pos he2_pos,Real.log_exp];ring_nf
   have h3:Real.exp (-4)≤ 1/2:=by
    rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
    linarith[Real.add_one_le_exp 4]
   linarith
  have h4int:1/Real.log y≤ 4*∫ α in Set.Ioc (0:ℝ) 1,y ^(-(2*α)):=by
   rw[hint_α]
   have hlogy_pos:0< Real.log y:=by linarith
   rw[div_le_iff₀ hlogy_pos]
   have hrew:4*((1 -y ^(-2:ℝ))/(2*Real.log y))*Real.log y=2*(1 -y ^(-2:ℝ)):=by
    field_simp[hlogy_pos.ne'];ring
   rw[hrew];linarith
  have heq_int:∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α)=
    (‖Lfn y‖/y ^2)*∫ α in Set.Ioc (0:ℝ) 1,y ^(-(2*α)):=by
   rw[← integral_const_mul]
   refine setIntegral_congr_fun measurableSet_Ioc fun α _=> ?_
   rw[Real.rpow_add hy_pos,Real.rpow_two,Real.rpow_neg hy_pos.le]
   field_simp[hy_pos.ne',(Real.rpow_pos_of_pos hy_pos (2*α)).ne']
  rw[heq_int]
  have h1:‖Lfn y‖/(y ^2*Real.log y)=(‖Lfn y‖/y ^2)*(1/Real.log y):=by ring
  rw[h1,← mul_assoc,mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left h4int (by positivity)
 rcases IntegralHalasz.smooth_Z_and_log_sq_bounds x hx with⟨⟨hZ1_summ,hZ1_le⟩,hlogsq_bd⟩
 have hF_bd_T:∀u:ℝ,|u| ≤ T →
   ‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))‖≤ Real.exp 30*Real.log x*Real.exp (-M):=by
  intro u hu
  have ha_mul:∀m n:ℕ,Nat.Coprime m n →
    (h (m*n)*(((m*n:ℕ):ℝ):ℂ) ^(-(1+Complex.I*u)))=
    (h m*((m:ℝ):ℂ) ^(-(1+Complex.I*u)))*(h n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))):=by
   intro m n hcop
   have hh0:h 0=0:=hh6 0 (Or.inl (dvd_zero 2))
   by_cases hm:m=0
   ·subst hm;simp[hh0]
   ·by_cases hn:n=0
    ·subst hn;simp[hh0]
    ·rw[hh_mul m n hcop,Nat.cast_mul,Complex.ofReal_mul,
       Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)];ring
  have heul:=IntegralHalasz.euler_prod_eq_tsum P_x hP_pr
   (fun n=> h n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))) (by simp[hh1]) ha_mul
   (fun p hp=> by
    have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
    have hgeom:=summable_geometric_of_lt_one (by positivity:0≤ 1/(p:ℝ))
     (by rw[div_lt_one hp_pos];exact_mod_cast (hP_pr p hp).one_lt)
    refine hgeom.of_nonneg_of_le (fun _=> norm_nonneg _) fun k=> ?_
    rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos (hP_pr p hp).pos k)]
    simp only[Complex.neg_re,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,
     zero_mul,Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,add_zero,Real.rpow_neg_one,
     Nat.cast_pow,one_div_pow]
    calc ‖h (p ^k)‖*((p:ℝ) ^k)⁻¹≤ 1*((p:ℝ) ^k)⁻¹:=by gcongr;exact hh_bd _
      _=1/(p:ℝ) ^k:=by rw[one_mul,one_div])
  have htsum_eq:(∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-(1+Complex.I*u)))=
    ∏p∈P_x,∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*(1+Complex.I*u)):=by
   have h1:(fun n:ℕ=> ft n*((n:ℝ):ℂ) ^(-(1+Complex.I*u)))=
     fun n=> if IntegralHalasz.isSmoothP P_x n then h n*((n:ℝ):ℂ) ^(-(1+Complex.I*u)) else 0:=by
    funext n;simp only[ft];split_ifs<;> simp
   rw[h1,← heul.2]
   refine Finset.prod_congr rfl fun p hp=> tsum_congr fun k=> ?_
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
   congr 1
   rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos (hP_pr p hp).pos k).ne'),
     Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
     ← Complex.ofReal_log (pow_nonneg hp_pos.le k),
     ← Complex.ofReal_log hp_pos.le,Real.log_pow]
   congr 1;push_cast;ring
  rw[htsum_eq,norm_prod]
  have hfac_le:∀p∈P_x,
    ‖∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*(1+Complex.I*u))‖≤
     Real.exp ((h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re/(p:ℝ)+4/(p:ℝ) ^2):=by
   intro p hp
   have hp_pr:=hP_pr p hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
   have hb:=(IntegralHalasz.euler_factor_bounds p hp_pr (hP_ge5 p hp) h hh1 hh_bd (1+Complex.I*u) (by simp)).2.2 (by simp)
   have hz_re:(h p*((p:ℝ):ℂ) ^(-(1+Complex.I*u))).re=
     (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re/(p:ℝ):=by
    have hcp:((p:ℝ):ℂ) ^(-(1+Complex.I*u))=
      ((1/(p:ℝ):ℝ):ℂ)*Complex.exp (-Complex.I*u*Real.log (p:ℝ)):=by
     rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),← Complex.ofReal_log hp_pos.le]
     have heq:(Real.log (p:ℝ):ℂ)*-(1+Complex.I*u)=
       (-(Real.log (p:ℝ):ℝ):ℂ)+(-Complex.I*u*Real.log (p:ℝ)):=by push_cast;ring
     rw[heq,Complex.exp_add,← Complex.ofReal_neg,← Complex.ofReal_exp,Real.exp_neg,Real.exp_log hp_pos,one_div]
    rw[hcp,← mul_assoc,mul_comm (h p),mul_assoc,Complex.re_ofReal_mul,one_div,inv_mul_eq_div]
   rwa[hz_re]at hb
  calc∏p∈P_x,‖∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*(1+Complex.I*u))‖
      ≤∏p∈P_x,Real.exp ((h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re/(p:ℝ)+4/(p:ℝ) ^2):=
        Finset.prod_le_prod (fun _ _=> norm_nonneg _) hfac_le
    _=Real.exp (∑p∈P_x,((h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re/(p:ℝ)+4/(p:ℝ) ^2)):=
        (Real.exp_sum _ _).symm
    _≤ Real.exp (Real.log (Real.log x)+30 -M):=by
        refine Real.exp_le_exp.2 ?_
        rw[Finset.sum_add_distrib]
        have hM_u:=hM u hu
        have hsub_Px:P_x⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime:=fun p hp=> by
          simp only[P_x,Finset.mem_filter,Finset.mem_Icc]at hp ⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
        have hM_Px:M -2≤∑p∈P_x,(1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ):=by
          rw[← Finset.sum_sdiff hsub_Px]at hM_u
          have h23:∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ P_x,
              (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ)≤ 2:=by
            have hsub23:(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ P_x⊆{2,3}:=by
              intro p hp
              simp only[P_x,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]at hp ⊢
              have:=hp.1.2.two_le
              have hlt5:p< 5:=by by_contra hge;exact hp.2 ⟨⟨by omega,hp.1.1.2⟩,hp.1.2⟩
              have hne4:p≠4:=fun h=> absurd (h▸hp.1.2) (by norm_num)
              omega
            calc∑p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ P_x,
                    (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ)
                ≤∑_p∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ P_x,(1:ℝ):=by
                  refine Finset.sum_le_sum fun p hp=> ?_
                  have hp_pr:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
                  have hp_ge2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
                  have hre:-1≤ (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re:=by
                    have h1:|(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re| ≤ 1:=by
                      calc |(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re|
                          ≤ ‖h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))‖:=Complex.abs_re_le_norm _
                        _=‖h p‖*‖Complex.exp ((-u*Real.log (p:ℝ):ℝ)*Complex.I)‖:=by rw[norm_mul];congr 3;push_cast;ring
                        _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
                        _≤ 1:=by linarith[hh_bd p]
                    linarith[(abs_le.1 h1).1]
                  rw[div_le_one (by linarith)];linarith
              _≤∑_p∈({2,3}:Finset ℕ),(1:ℝ):=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub23 (fun _ _ _=> by norm_num)
              _=2:=by norm_num
          linarith
        have h1p:∑p∈P_x,(1:ℝ)/(p:ℝ)≤ Real.log (Real.log x)+20:=by
          have hN3:3≤ ⌊x⌋₊:=Nat.le_floor (by norm_num;linarith[Real.add_one_le_exp 16])
          have ha:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ)) hsub_Px (fun _ _ _=> by positivity)
          have hb:=IntegralHalasz.mertens_second_upper ⌊x⌋₊ hN3
          have hc:Real.log (Real.log (⌊x⌋₊:ℝ))≤ Real.log (Real.log x):=
            Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega:1< ⌊x⌋₊)))
              (Real.log_le_log (by exact_mod_cast (by omega:0< ⌊x⌋₊)) (Nat.floor_le hx_pos.le))
          linarith
        have hsq4:∑p∈P_x,4/(p:ℝ) ^2≤ 8:=by
          have hsub:P_x⊆Finset.Icc 2 ⌊x⌋₊:=fun p hp=> by
            simp only[P_x,Finset.mem_filter,Finset.mem_Icc]at hp ⊢;omega
          have h1:∑p∈P_x,4/(p:ℝ) ^2≤ 4*∑n∈Finset.Icc 2 ⌊x⌋₊,(1/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
            rw[Finset.mul_sum]
            refine(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)).trans
              (Finset.sum_le_sum fun n hn=> ?_)
            have hn2:2≤ n:=(Finset.mem_Icc.mp hn).1
            have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
            have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
            have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega:1≤ n),Nat.cast_one]
            have hdiff:1/((n -1:ℕ):ℝ) -1/(n:ℝ)=1/(((n -1:ℕ):ℝ)*(n:ℝ)):=by
              field_simp[hn_pos.ne',hnm1_pos.ne'];linarith[hcast]
            rw[hdiff,mul_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hnm1_pos hn_pos) (by rw[hcast];nlinarith)
          have htel:∑n∈Finset.Icc 2 ⌊x⌋₊,(1/((n -1:ℕ):ℝ) -1/(n:ℝ))≤ 1:=by
            have h:∀k:ℕ,1≤ k →
                ∑n∈Finset.Icc 2 k,(1/((n -1:ℕ):ℝ) -1/(n:ℝ))=1 -1/(k:ℝ):=by
              intro k hk;induction k with
              | zero=> omega
              | succ j ih=>
                by_cases hj:j=0
                · subst hj;simp
                · have hI:Finset.Icc 2 (j+1)=insert (j+1) (Finset.Icc 2 j):=by
                    ext r;simp only[Finset.mem_Icc,Finset.mem_insert];omega
                  rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih (by omega)]
                  simp only[Nat.add_sub_cancel];ring
            rw[h ⌊x⌋₊ (Nat.le_floor (by norm_num;linarith[Real.add_one_le_exp 16]))]
            linarith[show(0:ℝ)≤ 1/(⌊x⌋₊:ℝ) by positivity]
          linarith
        have hrew:∑p∈P_x,(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re/(p:ℝ)=
            (∑p∈P_x,(1:ℝ)/(p:ℝ)) -
            ∑p∈P_x,(1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ):=by
          rw[← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun p _=> by ring
        linarith
    _=Real.exp 30*Real.log x*Real.exp (-M):=by
        rw[sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (by linarith)];ring
 set L:=Real.log x
 set A:=Real.exp 30*L*Real.exp (-M)
 set D:=2*Real.exp 24*L
 set m:ℝ → ℝ:=fun α=> min L (1/α)
 have hL_pos:0< L:=by linarith
 have hft0:ft 0=0:=by simp[ft,IntegralHalasz.isSmoothP]
 have hft_sum:Summable (fun n:ℕ=> ‖ft n‖/(n:ℝ)):=by
  refine hZ1_summ.of_nonneg_of_le (fun _=> by positivity) fun n=> ?_
  simp only[ft];split_ifs
  ·exact div_le_div_of_nonneg_right (hh_bd n) (Nat.cast_nonneg n)
  ·simp
 have hft_tsum_le:(∑' n:ℕ,‖ft n‖/(n:ℝ))≤ Real.exp 24*L:=by
  refine(Summable.tsum_le_tsum (fun n=> ?_) hft_sum hZ1_summ).trans hZ1_le
  simp only[ft];split_ifs
  ·exact div_le_div_of_nonneg_right (hh_bd n) (Nat.cast_nonneg n)
  ·simp
 have hLfn_meas:Measurable (fun y:ℝ=> ‖Lfn y‖):=by
  have h1:(fun y:ℝ=> ‖Lfn y‖)=(fun n:ℕ=> ‖∑k∈Finset.Icc 1 n,h k*(Real.log (k:ℝ):ℂ)‖) ∘ Nat.floor:=rfl
  rw[h1]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
 have hLfn_bd_x:∀y∈Set.Icc (Real.exp 2) x,‖Lfn y‖≤ x*L:=by
  intro y hy
  calc ‖Lfn y‖≤∑n∈Finset.Icc 1 ⌊y⌋₊,‖h n*(Real.log (n:ℝ):ℂ)‖:=norm_sum_le _ _
    _≤∑_n∈Finset.Icc 1 ⌊y⌋₊,L:=by
        refine Finset.sum_le_sum fun n hn=> ?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
        have hn_le:(n:ℝ)≤ x:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans ((Nat.floor_le (lt_of_lt_of_le he2_pos hy.1).le).trans hy.2)
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
        calc ‖h n‖*Real.log (n:ℝ)≤ 1*L:=
              mul_le_mul (hh_bd n) (Real.log_le_log (by positivity) hn_le) (Real.log_nonneg (by exact_mod_cast hn1)) zero_le_one
          _=L:=one_mul _
    _=(⌊y⌋₊:ℝ)*L:=by simp[Nat.card_Icc]
    _≤ x*L:=mul_le_mul_of_nonneg_right ((Nat.floor_le (lt_of_lt_of_le he2_pos hy.1).le).trans hy.2) hL_pos.le
 have hper_alpha:∀α∈Set.Ioc (0:ℝ) 1,
   ∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α)≤
    3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+
    300*Real.sqrt (m α/T)+300*Real.exp 12*(m α ^2/T):=by
  intro α hα
  have hα_pos:0< α:=hα.1
  have hα_le1:α≤ 1:=hα.2
  have hm_ge1:1≤ m α:=le_min (by linarith) ((one_le_div hα_pos).2 hα_le1)
  have hm_pos:0< m α:=by linarith
  set B_α:=min (A+D*α/T) (2/α)
  have hB_nn:0≤ B_α:=le_min (by positivity) (by positivity)
  have hF_α_bd:∀y:ℝ,|y| ≤ T/2 →
    ‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖≤ B_α:=by
   intro y hy
   refine le_min ?_ ?_
   ·have hp:=IntegralHalasz.poisson_dirichlet_bound α T A hα_pos hT1 (by positivity) ft hft0 hft_sum hF_bd_T y hy
    calc ‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖
        ≤ A+(2*α/T)*(∑' n:ℕ,‖ft n‖/(n:ℝ)):=hp
      _≤ A+(2*α/T)*(Real.exp 24*L):=by gcongr
      _=A+D*α/T:=by simp only[D];ring
   ·have hts:=IntegralHalasz.tsum_rpow_neg_one_add_le α hα_pos hα_le1
    have hpt_f:∀n:ℕ,‖ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖≤
      if 1≤ n then (n:ℝ) ^(-(1+α)) else 0:=fun n=> by
     by_cases hn:n=0
     ·subst hn;simp[hft0]
     ·have hn1:1≤ n:=Nat.pos_of_ne_zero hn
      have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hn1
      rw[if_pos hn1,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre:(-(1+(α:ℂ)+Complex.I*y)).re=-(1+α):=by simp
      rw[hre]
      calc ‖ft n‖*(n:ℝ) ^(-(1+α))≤ 1*(n:ℝ) ^(-(1+α)):=
            mul_le_mul_of_nonneg_right (hft_bd n) (by positivity)
        _=(n:ℝ) ^(-(1+α)):=one_mul _
    have hsm_f:Summable (fun n:ℕ=> ‖ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖):=
     hts.1.of_nonneg_of_le (fun _=> norm_nonneg _) hpt_f
    calc ‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖
        ≤∑' n:ℕ,‖ft n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖:=norm_tsum_le_tsum_norm hsm_f
      _≤∑' n:ℕ,(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=
          Summable.tsum_le_tsum hpt_f hsm_f hts.1
      _≤ 2/α:=hts.2
  let aL:ℕ → ℂ:=fun n=> ft n*(Real.log (n:ℝ):ℂ)
  have haL0:aL 0=0:=by simp[aL,hft0]
  have haL_bd:∀n:ℕ,1≤ n → ‖aL n‖≤ 1*(1+Real.log (n:ℝ)):=fun n hn=> by
   have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn:(1:ℝ)≤ (n:ℝ))
   simp only[aL,norm_mul,Complex.norm_real,Real.norm_of_nonneg hlog_nn]
   calc ‖ft n‖*Real.log (n:ℝ)≤ 1*Real.log (n:ℝ):=mul_le_mul_of_nonneg_right (hft_bd n) hlog_nn
     _≤ 1*(1+Real.log (n:ℝ)):=by linarith
  have hpl:=IntegralHalasz.dirichlet_plancherel (1+α) 1 (by linarith) zero_le_one aL haL0 haL_bd
  set Φ:ℝ → ℝ:=fun y=>
   ‖(∑' n:ℕ,aL n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2
  have hΦ_int:Integrable Φ:=hpl.1
  have hΦ_split:∫ y:ℝ,Φ y=
    (∫ y in Set.Icc (-(T/2)) (T/2),Φ y)+
    ((∫ y in Set.Iio (-(T/2)),Φ y)+(∫ y in Set.Ioi (T/2),Φ y)):=by
   have huniv:(Set.univ:Set ℝ)=Set.Icc (-(T/2)) (T/2)∪(Set.Iio (-(T/2))∪Set.Ioi (T/2)):=by
    ext y;simp only[Set.mem_univ,Set.mem_union,Set.mem_Icc,Set.mem_Iio,Set.mem_Ioi,true_iff]
    by_cases h1:y< -(T/2)
    ·exact Or.inr (Or.inl h1)
    ·by_cases h2:T/2< y
     ·exact Or.inr (Or.inr h2)
     ·exact Or.inl ⟨by linarith,by linarith⟩
   rw[← setIntegral_univ,huniv,
     setIntegral_union (Set.disjoint_union_right.2 ⟨Set.disjoint_left.2 fun y h1 h2=> by linarith[h1.1,Set.mem_Iio.1 h2],
      Set.disjoint_left.2 fun y h1 h2=> by linarith[h1.2,Set.mem_Ioi.1 h2]⟩)
      (measurableSet_Iio.union measurableSet_Ioi) hΦ_int.integrableOn
      (hΦ_int.integrableOn.union hΦ_int.integrableOn),
     setIntegral_union (Set.disjoint_left.2 fun y h1 h2=> by linarith[Set.mem_Iio.1 h1,Set.mem_Ioi.1 h2])
      measurableSet_Ioi hΦ_int.integrableOn hΦ_int.integrableOn]
  have hinner:∫ y in Set.Icc (-(T/2)) (T/2),Φ y≤ 9000000*B_α ^2*m α:=by
   let aG:ℕ → ℂ:=fun n=> g n*(Λ n:ℂ)
   have haG0:aG 0=0:=by simp[aG]
   have haG_bd:∀n:ℕ,1≤ n → ‖aG n‖≤ 1*(1+Real.log (n:ℝ)):=fun n hn=> by
    simp only[aG,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖g n‖*Λ n≤ 1*Real.log (n:ℝ):=
          mul_le_mul (hg_bd n) ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      _≤ 1*(1+Real.log (n:ℝ)):=by linarith
   have hplG:=IntegralHalasz.dirichlet_plancherel (1+α) 1 (by linarith) zero_le_one aG haG0 haG_bd
   have hG_int_le:∫ y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2≤
     2*Real.pi*(4200*m α):=by
    have h1:=IntegralHalasz.g_vonMangoldt_L2_bound x α hx hα_pos hα_le1 g hg_bd (fun n hn=> by simp[g,hPx_def,hn])
    have h2:=hplG.2
    have hpi_pos:0< 2*Real.pi:=by positivity
    have hmul:∫ y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2=
      2*Real.pi*∫ u in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aG n‖ ^2*Real.exp (-2*(1+α)*u):=by
     rw[h2];field_simp[hpi_pos.ne']
    rw[hmul];exact mul_le_mul_of_nonneg_left h1 hpi_pos.le
   have hE_int:Integrable (fun y:ℝ=> 1/(1+y ^2)):=by
    simpa[one_div] using integrable_inv_one_add_sq
   have hpt_inner:∀y∈Set.Icc (-(T/2)) (T/2),
     Φ y≤ B_α ^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2+
      2*(900:ℝ) ^2*(1/(1+y ^2))):=by
    intro y hy
    set s:ℂ:=((1+α:ℝ):ℂ)+Complex.I*y
    have hs_re:s.re=1+α:=by simp[s]
    have hs_gt1:1< s.re:=by linarith
    have ha_mul:∀m n:ℕ,Nat.Coprime m n →
      (h (m*n)*(((m*n:ℕ):ℝ):ℂ) ^(-s))=(h m*((m:ℝ):ℂ) ^(-s))*(h n*((n:ℝ):ℂ) ^(-s)):=by
     intro m n hcop
     have hh0:h 0=0:=hh6 0 (Or.inl (dvd_zero 2))
     by_cases hm:m=0
     ·subst hm;simp[hh0]
     ·by_cases hn:n=0
      ·subst hn;simp[hh0]
      ·rw[hh_mul m n hcop,Nat.cast_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)];ring
    have hp_sum:∀p∈P_x,Summable (fun k:ℕ=> ‖h (p ^k)*(((p ^k:ℕ):ℝ):ℂ) ^(-s)‖):=by
     intro p hp
     have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
     refine(summable_geometric_of_lt_one (by positivity:0≤ 1/(p:ℝ))
      (by rw[div_lt_one hp_pos];exact_mod_cast (hP_pr p hp).one_lt)).of_nonneg_of_le (fun _=> norm_nonneg _) fun k=> ?_
     rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos (hP_pr p hp).pos k),Complex.neg_re,hs_re]
     have h1:(((p ^k:ℕ):ℝ)) ^(-(1+α))≤ (1/(p:ℝ)) ^k:=by
      rw[Nat.cast_pow,one_div_pow,one_div,← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,← Real.rpow_neg hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hP_pr p hp).one_lt.le) (by nlinarith)
     calc ‖h (p ^k)‖*((p ^k:ℕ):ℝ) ^(-(1+α))≤ 1*(1/(p:ℝ)) ^k:=mul_le_mul (hh_bd _) h1 (by positivity) zero_le_one
       _=(1/(p:ℝ)) ^k:=one_mul _
    have hp_dsum:∀p∈P_x,Summable (fun k:ℕ=> (k:ℝ)*Real.log (p:ℝ)*‖h (p ^k)*(((p ^k:ℕ):ℝ):ℂ) ^(-s)‖):=by
     intro p hp
     have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
     have hp5_r:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hP_ge5 p hp
     have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
     refine((summable_geometric_of_lt_one (by positivity:0≤ 2/(p:ℝ))
      (by rw[div_lt_one hp_pos];linarith)).mul_left (Real.log (p:ℝ))).of_nonneg_of_le (fun _=> by positivity) fun k=> ?_
     have hk_le:(k:ℝ)≤ (2:ℝ) ^k:=by exact_mod_cast Nat.lt_two_pow_self.le
     rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos (hP_pr p hp).pos k),Complex.neg_re,hs_re]
     have h1:(((p ^k:ℕ):ℝ)) ^(-(1+α))≤ (1/(p:ℝ)) ^k:=by
      rw[Nat.cast_pow,one_div_pow,one_div,← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,← Real.rpow_neg hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
     have h2:(k:ℝ)*(1/(p:ℝ)) ^k≤ (2/(p:ℝ)) ^k:=by
      calc(k:ℝ)*(1/(p:ℝ)) ^k≤ (2:ℝ) ^k*(1/(p:ℝ)) ^k:=by gcongr
        _=((2:ℝ)*(1/(p:ℝ))) ^k:=(mul_pow _ _ _).symm
        _=(2/(p:ℝ)) ^k:=by congr 1;ring
     have h3:‖h (p ^k)‖*((p ^k:ℕ):ℝ) ^(-(1+α))≤ (1/(p:ℝ)) ^k:=by
      calc ‖h (p ^k)‖*((p ^k:ℕ):ℝ) ^(-(1+α))≤ 1*(1/(p:ℝ)) ^k:=mul_le_mul (hh_bd _) h1 (by positivity) zero_le_one
        _=(1/(p:ℝ)) ^k:=one_mul _
     calc(k:ℝ)*Real.log (p:ℝ)*(‖h (p ^k)‖*((p ^k:ℕ):ℝ) ^(-(1+α)))
         ≤ (k:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^k:=mul_le_mul_of_nonneg_left h3 (by positivity)
       _=Real.log (p:ℝ)*((k:ℝ)*(1/(p:ℝ)) ^k):=by ring
       _≤ Real.log (p:ℝ)*(2/(p:ℝ)) ^k:=mul_le_mul_of_nonneg_left h2 hlogp_nn
    have hp_ne:∀p∈P_x,∑' k:ℕ,h (p ^k)*(((p ^k:ℕ):ℝ):ℂ) ^(-s)≠0:=by
     intro p hp
     have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
     have hb:=(IntegralHalasz.euler_factor_bounds p (hP_pr p hp) (hP_ge5 p hp) h hh1 hh_bd s (by linarith)).1
     have hrew:(∑' k:ℕ,h (p ^k)*(((p ^k:ℕ):ℝ):ℂ) ^(-s))=
       ∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s):=by
      refine tsum_congr fun k=> ?_;congr 1
      rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos (hP_pr p hp).pos k).ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
        ← Complex.ofReal_log (pow_nonneg hp_pos.le k),
        ← Complex.ofReal_log hp_pos.le,Real.log_pow]
      congr 1;push_cast;ring
     rw[hrew];intro hz;rw[hz,norm_zero]at hb;linarith
    have heul:=IntegralHalasz.euler_prod_eq_tsum P_x hP_pr (fun n=> h n*((n:ℝ):ℂ) ^(-s)) (by simp[hh1]) ha_mul hp_sum
    have heuld:=IntegralHalasz.euler_prod_log_deriv_eq_tsum P_x hP_pr (fun n=> h n*((n:ℝ):ℂ) ^(-s))
     (by simp[hh1]) ha_mul hp_sum hp_dsum hp_ne
    have hF'_eq:(∑' n:ℕ,aL n*((n:ℝ):ℂ) ^(-s))=
      (∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s))*
       ∑p∈P_x,(∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/
        (∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)):=by
     have hlhs:(fun n:ℕ=> aL n*((n:ℝ):ℂ) ^(-s))=
       fun n=> if IntegralHalasz.isSmoothP P_x n then h n*((n:ℝ):ℂ) ^(-s)*(Real.log (n:ℝ):ℂ) else 0:=by
      funext n;simp only[aL,ft];split_ifs<;> ring
     have hrhs1:(fun n:ℕ=> ft n*((n:ℝ):ℂ) ^(-s))=
       fun n=> if IntegralHalasz.isSmoothP P_x n then h n*((n:ℝ):ℂ) ^(-s) else 0:=by
      funext n;simp only[ft];split_ifs<;> simp
     rw[hlhs,hrhs1,heuld.2,heul.2]
     congr 1
     refine Finset.sum_congr rfl fun p hp=> ?_
     have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
     have hcp:∀k:ℕ,(((p ^k:ℕ):ℝ):ℂ) ^(-s)=((p:ℝ):ℂ) ^(-(k:ℂ)*s):=fun k=> by
      rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos (hP_pr p hp).pos k).ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
        ← Complex.ofReal_log (pow_nonneg hp_pos.le k),
        ← Complex.ofReal_log hp_pos.le,Real.log_pow]
      congr 1;push_cast;ring
     simp_rw[hcp]
    have hG_eq:=IntegralHalasz.g_vonMangoldt_dirichlet_eq P_x hP_pr h hh_bd s hs_gt1
    set E:=(∑p∈P_x,(∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/
      (∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s))) -
     (∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))
    have hE_norm:‖E‖≤ 900:=by
     have hE_rew:E=∑p∈P_x,
       ((∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))/
        (∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)) -
        (h p*((p:ℝ):ℂ) ^(-s)*(Real.log (p:ℝ):ℂ))/(1 -h p*((p:ℝ):ℂ) ^(-s))):=by
      simp only[E,aG];rw[hG_eq,← Finset.sum_sub_distrib]
     rw[hE_rew]
     have hts:=IntegralHalasz.tsum_log_sq_div_sq_le
     calc ‖∑p∈P_x,_‖
         ≤∑p∈P_x,14*Real.log (p:ℝ)/((p:ℝ) ^2):=
           (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp=>
             (IntegralHalasz.euler_factor_bounds p (hP_pr p hp) (hP_ge5 p hp) h hh1 hh_bd s (by linarith)).2.1)
       _≤ 14*∑p∈P_x,(Real.log (p:ℝ)) ^2/((p:ℝ) ^2):=by
           rw[Finset.mul_sum];refine Finset.sum_le_sum fun p hp=> ?_
           have hp5:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hP_ge5 p hp
           have hlog1:1≤ Real.log (p:ℝ):=by
             have:=Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.le.trans (by norm_num:(2.7182818286:ℝ)≤ 5)).trans hp5)
             rwa[Real.log_exp]at this
           rw[← mul_div_assoc]
           exact div_le_div_of_nonneg_right (by nlinarith[hlog1]:14*Real.log (p:ℝ)≤ 14*(Real.log (p:ℝ)) ^2) (by positivity)
       _=14*∑p∈P_x,(if 1≤ p then (Real.log (p:ℝ)) ^2/((p:ℝ) ^2) else 0):=by
           congr 1;refine Finset.sum_congr rfl fun p hp=> by rw[if_pos (hP_pr p hp).one_le]
       _≤ 14*∑' n:ℕ,(if 1≤ n then (Real.log (n:ℝ)) ^2/((n:ℝ) ^2) else 0):=by
           gcongr;exact hts.1.sum_le_tsum P_x (fun _ _=> by split_ifs<;> positivity)
       _≤ 14*64:=by gcongr;exact hts.2
       _≤ 900:=by norm_num
    have hF_norm:‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s)‖≤ B_α:=by
     have hs_eq:s=1+(α:ℂ)+Complex.I*y:=by simp[s]
     rw[hs_eq];exact hF_α_bd y (abs_le.2 hy)
    have hden_ge:1+y ^2≤ ‖s‖ ^2:=by
     rw[Complex.sq_norm,Complex.normSq_apply];simp only[s,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,zero_mul,Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,add_zero,
      Complex.add_im,Complex.mul_im,one_mul,zero_add]
     nlinarith
    have hsum_eq:(∑' n:ℕ,aL n*((n:ℝ):ℂ) ^(-s))/s=
      (∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s))*((∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s+E/s):=by
     rw[hF'_eq];simp only[E];ring
    simp only[Φ]
    change ‖(∑' n:ℕ,aL n*((n:ℝ):ℂ) ^(-s))/s‖ ^2≤ _
    rw[hsum_eq,norm_mul,mul_pow]
    have h1:‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s)‖ ^2≤ B_α ^2:=
     sq_le_sq' (by linarith[norm_nonneg (∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s))]) hF_norm
    have h2:‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s+E/s‖ ^2≤
      2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s‖ ^2+2*‖E/s‖ ^2:=by
     have htri:=norm_add_le ((∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s) (E/s)
     nlinarith[sq_nonneg (‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s‖ -‖E/s‖),norm_nonneg ((∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s+E/s)]
    have h3:‖E/s‖ ^2≤ (900:ℝ) ^2*(1/(1+y ^2)):=by
     rw[norm_div,div_pow,mul_one_div]
     calc ‖E‖ ^2/‖s‖ ^2≤ (900:ℝ) ^2/‖s‖ ^2:=
           div_le_div_of_nonneg_right (sq_le_sq' (by linarith[norm_nonneg E]) hE_norm) (sq_nonneg _)
       _≤ (900:ℝ) ^2/(1+y ^2):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    calc ‖∑' n:ℕ,ft n*((n:ℝ):ℂ) ^(-s)‖ ^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s+E/s‖ ^2
        ≤ B_α ^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s‖ ^2+2*((900:ℝ) ^2*(1/(1+y ^2)))):=
          mul_le_mul h1 (by linarith) (sq_nonneg _) (sq_nonneg _)
      _=B_α ^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-s))/s‖ ^2+2*(900:ℝ) ^2*(1/(1+y ^2))):=by ring
   have hrhs_int:Integrable (fun y:ℝ=> B_α ^2*
     (2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2+
      2*(900:ℝ) ^2*(1/(1+y ^2)))):=
    ((hplG.1.const_mul 2).add (hE_int.const_mul (2*(900:ℝ) ^2))).const_mul (B_α ^2)
   calc ∫ y in Set.Icc (-(T/2)) (T/2),Φ y
       ≤ ∫ y in Set.Icc (-(T/2)) (T/2),B_α ^2*
           (2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2+
             2*(900:ℝ) ^2*(1/(1+y ^2))):=
         setIntegral_mono_on hΦ_int.integrableOn hrhs_int.integrableOn measurableSet_Icc hpt_inner
     _≤ ∫ y:ℝ,B_α ^2*
           (2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2+
             2*(900:ℝ) ^2*(1/(1+y ^2))):=
         setIntegral_le_integral hrhs_int (Filter.Eventually.of_forall fun y=> by positivity)
     _=B_α ^2*(2*(∫ y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))/((1+α:ℝ)+Complex.I*y)‖ ^2)+
           2*(900:ℝ) ^2*(∫ y:ℝ,1/(1+y ^2))):=by
         rw[integral_const_mul,integral_add (hplG.1.const_mul 2) (hE_int.const_mul _),
             integral_const_mul,integral_const_mul]
     _≤ B_α ^2*(2*(2*Real.pi*(4200*m α))+2*(900:ℝ) ^2*Real.pi):=by
         have hpi_eval:∫ y:ℝ,(1:ℝ)/(1+y ^2)=Real.pi:=by
           simp[one_div,integral_univ_inv_one_add_sq]
         rw[hpi_eval];gcongr
     _≤ 9000000*B_α ^2*m α:=by
         have h1:2*(2*Real.pi*(4200*m α))+2*(900:ℝ) ^2*Real.pi≤ 9000000*m α:=by
           nlinarith[Real.pi_lt_four,Real.pi_pos,hm_ge1]
         calc B_α ^2*(2*(2*Real.pi*(4200*m α))+2*(900:ℝ) ^2*Real.pi)
             ≤ B_α ^2*(9000000*m α):=mul_le_mul_of_nonneg_left h1 (sq_nonneg B_α)
           _=9000000*B_α ^2*m α:=by ring
  have houter:(∫ y in Set.Iio (-(T/2)),Φ y)+(∫ y in Set.Ioi (T/2),Φ y)≤
    60000/T+60000*Real.exp 24*m α ^3/T ^2:=by
   let a_out:ℕ → ℂ:=fun n=> aL n*((n:ℝ):ℂ) ^(-((1+α:ℝ):ℂ))
   have ha_out0:a_out 0=0:=by simp[a_out,haL0]
   have hterm_eq:∀y:ℝ,
     (∑' n:ℕ,aL n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*y)))=
     (∑' n:ℕ,a_out n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)):=by
    intro y;refine tsum_congr fun n=> ?_
    by_cases hn:n=0
    ·subst hn;simp[a_out,haL0]
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
     simp only[a_out,mul_assoc];congr 1
     rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
       Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),← Complex.exp_add,
       ← Complex.ofReal_log hn_pos.le]
     congr 1;push_cast;ring
   have ha_out_norm:∀n:ℕ,‖a_out n‖≤ if IntegralHalasz.isSmoothP P_x n then Real.log (n:ℝ)/(n:ℝ) ^(1+α) else 0:=by
    intro n
    by_cases hsm:IntegralHalasz.isSmoothP P_x n
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hsm.1
     have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hsm.1:(1:ℝ)≤ (n:ℝ))
     simp only[a_out,aL,ft,if_pos hsm,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,Complex.neg_re,Complex.ofReal_re,Real.rpow_neg hn_pos.le]
     rw[div_eq_mul_inv]
     calc ‖h n‖*Real.log (n:ℝ)*((n:ℝ) ^(1+α))⁻¹
         ≤ 1*Real.log (n:ℝ)*((n:ℝ) ^(1+α))⁻¹:=by gcongr;exact hh_bd n
       _=Real.log (n:ℝ)*((n:ℝ) ^(1+α))⁻¹:=by ring
    ·simp[a_out,aL,ft,hsm]
   have hlogsq:=hlogsq_bd α hα_pos hα_le1
   have hts2:=IntegralHalasz.tsum_log_sq_div_sq_le
   have ha_out_sq:∀n:ℕ,‖a_out n‖ ^2≤ if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0:=by
    intro n
    by_cases hsm:IntegralHalasz.isSmoothP P_x n
    ·rw[if_pos hsm.1]
     have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hsm.1
     have hn1:(1:ℝ)≤ (n:ℝ):=by exact_mod_cast hsm.1
     have h1:=ha_out_norm n;simp only[if_pos hsm]at h1
     have hsq:‖a_out n‖ ^2≤ (Real.log (n:ℝ)/(n:ℝ) ^(1+α)) ^2:=
      sq_le_sq' (by linarith[norm_nonneg (a_out n),Real.log_nonneg hn1]) h1
     have hpow:(n:ℝ) ^2≤ ((n:ℝ) ^(1+α)) ^2:=by
      rw[← Real.rpow_natCast,← Real.rpow_natCast ((n:ℝ) ^(1+α)),← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast;linarith)
     exact hsq.trans (by rw[div_pow];exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow)
    ·have h1:=ha_out_norm n;simp only[if_neg hsm]at h1
     have h0:‖a_out n‖=0:=le_antisymm h1 (norm_nonneg _)
     rw[h0,zero_pow (by norm_num)];split_ifs<;> positivity
   have ha_out_nsq:∀n:ℕ,(n:ℝ)*‖a_out n‖ ^2≤ if IntegralHalasz.isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0:=by
    intro n
    by_cases hsm:IntegralHalasz.isSmoothP P_x n
    ·simp only[if_pos hsm]
     have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hsm.1
     have h1:=ha_out_norm n;simp only[if_pos hsm]at h1
     have hsq:‖a_out n‖ ^2≤ (Real.log (n:ℝ)/(n:ℝ) ^(1+α)) ^2:=
      sq_le_sq' (by linarith[norm_nonneg (a_out n),Real.log_nonneg (by exact_mod_cast hsm.1:(1:ℝ)≤ (n:ℝ))]) h1
     calc(n:ℝ)*‖a_out n‖ ^2≤ (n:ℝ)*(Real.log (n:ℝ)/(n:ℝ) ^(1+α)) ^2:=
           mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
       _=(Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α):=by
           rw[div_pow,← Real.rpow_natCast ((n:ℝ) ^(1+α)),← Real.rpow_mul hn_pos.le,
               show(1+α)*((2:ℕ):ℝ)=1+(1+2*α) by push_cast;ring,
               Real.rpow_add hn_pos,Real.rpow_one]
           field_simp[hn_pos.ne',(Real.rpow_pos_of_pos hn_pos (1+2*α)).ne']
    ·simp only[if_neg hsm]
     have h1:=ha_out_norm n;simp only[if_neg hsm]at h1
     have h0:‖a_out n‖=0:=le_antisymm h1 (norm_nonneg _)
     rw[h0];simp
   have hsum1_out:Summable (fun n:ℕ=> ‖a_out n‖):=by
    have hts_half:=IntegralHalasz.tsum_rpow_neg_one_add_le (α/2) (by linarith) (by linarith)
    refine(hts_half.1.mul_left (2/α)).of_nonneg_of_le (fun _=> norm_nonneg _) fun n=> ?_
    by_cases hsm:IntegralHalasz.isSmoothP P_x n
    ·rw[if_pos hsm.1]
     have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast hsm.1
     have h1:=ha_out_norm n;simp only[if_pos hsm]at h1
     have hlog_le:Real.log (n:ℝ)≤ (2/α)*(n:ℝ) ^(α/2):=by
      have hle:=Real.add_one_le_exp ((α/2)*Real.log (n:ℝ))
      have hexp:Real.exp ((α/2)*Real.log (n:ℝ))=(n:ℝ) ^(α/2):=by
       rw[Real.rpow_def_of_pos hn_pos,mul_comm]
      rw[hexp]at hle
      rw[div_mul_eq_mul_div,le_div_iff₀ hα_pos];linarith
     calc ‖a_out n‖≤ Real.log (n:ℝ)/(n:ℝ) ^(1+α):=h1
       _≤ ((2/α)*(n:ℝ) ^(α/2))/(n:ℝ) ^(1+α):=div_le_div_of_nonneg_right hlog_le (by positivity)
       _=(2/α)*(n:ℝ) ^(-(1+α/2)):=by
           rw[Real.rpow_neg hn_pos.le,show 1+α=(α/2)+(1+α/2) by ring,Real.rpow_add hn_pos]
           field_simp[(Real.rpow_pos_of_pos hn_pos (α/2)).ne',(Real.rpow_pos_of_pos hn_pos (1+α/2)).ne']
    ·have h1:=ha_out_norm n;simp only[if_neg hsm]at h1
     exact h1.trans (by split_ifs<;> positivity)
   have hsum2_out:Summable (fun n:ℕ=> (T+(n:ℝ))*‖a_out n‖ ^2):=by
    have hdom:Summable (fun n:ℕ=> T*(if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0)+
      (if IntegralHalasz.isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)):=
     (hts2.1.mul_left T).add hlogsq.1
    refine hdom.of_nonneg_of_le (fun _=> by positivity) fun n=> ?_
    rw[add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha_out_sq n) hT_pos.le) (ha_out_nsq n)
   have hout:=IntegralHalasz.outer_dirichlet_L2_bound α T hα_pos hT1 a_out ha_out0 hsum1_out hsum2_out
    (hΦ_int.congr (Filter.Eventually.of_forall fun y=> by simp only[Φ];rw[hterm_eq y]))
   have hΦ_eq_out:∀y:ℝ,Φ y=
     ‖(∑' n:ℕ,a_out n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*y)‖ ^2:=fun y=> by
    simp only[Φ];rw[hterm_eq y]
   simp_rw[← hΦ_eq_out]at hout
   have hS_le:∑' n:ℕ,(T+(n:ℝ))*‖a_out n‖ ^2≤ 64*T+64*Real.exp 24*m α ^3:=by
    have hdom:Summable (fun n:ℕ=> T*(if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0)+
      (if IntegralHalasz.isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)):=
     (hts2.1.mul_left T).add hlogsq.1
    calc∑' n:ℕ,(T+(n:ℝ))*‖a_out n‖ ^2
        ≤∑' n:ℕ,(T*(if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0)+
            (if IntegralHalasz.isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0)):=by
          refine Summable.tsum_le_tsum (fun n=> ?_) hsum2_out hdom
          rw[add_mul];exact add_le_add (mul_le_mul_of_nonneg_left (ha_out_sq n) hT_pos.le) (ha_out_nsq n)
      _=T*(∑' n:ℕ,if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0)+
          ∑' n:ℕ,(if IntegralHalasz.isSmoothP P_x n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^(1+2*α) else 0):=by
          rw[Summable.tsum_add (hts2.1.mul_left T) hlogsq.1,tsum_mul_left]
      _≤ T*64+64*Real.exp 24*m α ^3:=add_le_add (mul_le_mul_of_nonneg_left hts2.2 hT_pos.le) hlogsq.2
      _=64*T+64*Real.exp 24*m α ^3:=by ring
   calc(∫ y in Set.Iio (-(T/2)),Φ y)+(∫ y in Set.Ioi (T/2),Φ y)
       ≤ (800/T ^2)*(64*T+64*Real.exp 24*m α ^3):=
         hout.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
     _=51200/T+51200*Real.exp 24*m α ^3/T ^2:=by field_simp[hT_pos.ne'];ring
     _≤ 60000/T+60000*Real.exp 24*m α ^3/T ^2:=by
         gcongr<;> norm_num
  have hL2_y:∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖ ^2/y ^(3+2*α)≤
    9000000*B_α ^2*m α+60000/T+60000*Real.exp 24*m α ^3/T ^2:=by
   have hchg:∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖ ^2/y ^(3+2*α)=
     ∫ u in Set.Icc (2:ℝ) L,‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u):=by
    have himg:Real.exp '' Set.Icc (2:ℝ) L=Set.Icc (Real.exp 2) x:=by
     ext y;simp only[Set.mem_image,Set.mem_Icc]
     constructor
     ·rintro⟨u,⟨hu2,huL⟩,rfl⟩
      exact⟨Real.exp_le_exp.2 hu2,(Real.exp_le_exp.2 huL).trans (le_of_eq (Real.exp_log hx_pos))⟩
     ·intro ⟨hy1,hy2⟩
      have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy1
      refine⟨Real.log y,⟨?_,Real.log_le_log hy_pos hy2⟩,Real.exp_log hy_pos⟩
      have:=Real.log_le_log he2_pos hy1;rwa[Real.log_exp]at this
    rw[← himg,MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun u _=> (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu=> ?_
    have heu_le:Real.exp u≤ x:=(Real.exp_le_exp.2 hu.2).trans (le_of_eq (Real.exp_log hx_pos))
    rw[smul_eq_mul,abs_of_pos (Real.exp_pos u),hLfn_eq (Real.exp u) heu_le,
      Real.rpow_def_of_pos (Real.exp_pos u),Real.log_exp]
    have heq:Real.exp u*(‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2/Real.exp (u*(3+2*α)))=
      ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u):=by
     rw[show Real.exp (u*(3+2*α))=Real.exp u*Real.exp (2*(1+α)*u) by
        rw[← Real.exp_add];congr 1;ring,
       show Real.exp (-2*(1+α)*u)=(Real.exp (2*(1+α)*u))⁻¹ by
        rw[← Real.exp_neg];congr 1;ring]
     field_simp[(Real.exp_pos u).ne',(Real.exp_pos (2*(1+α)*u)).ne']
    exact heq
   have hle_Ioi:∫ u in Set.Icc (2:ℝ) L,‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u)≤
     ∫ u in Set.Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u):=by
    have hint_u:IntegrableOn (fun u:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u)) (Set.Ioi 0):=by
     have hdom:IntegrableOn (fun u:ℝ=> (1+u) ^2*Real.exp (-(2*α)*u)) (Set.Ioi 0):=by
      have h1:IntegrableOn (fun u:ℝ=> Real.exp (-(α)*u)) (Set.Ioi 0):=
       integrableOn_exp_mul_Ioi (by linarith) 0
      refine(h1.const_mul ((2/α+1) ^2)).mono' ?_ ?_
      ·exact(by fun_prop:Continuous fun u:ℝ=> (1+u) ^2*Real.exp (-(2*α)*u)).aestronglyMeasurable
      ·refine(ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu=> ?_)
       have hu_pos:0< u:=hu
       rw[Real.norm_of_nonneg (by positivity)]
       have hle:1+u≤ (2/α+1)*Real.exp ((α/2)*u):=by
        have h2:=Real.add_one_le_exp ((α/2)*u)
        have h3:u≤ (2/α)*Real.exp ((α/2)*u):=by
         rw[div_mul_eq_mul_div,le_div_iff₀ hα_pos];linarith
        have h4:1≤ Real.exp ((α/2)*u):=Real.one_le_exp (by positivity)
        nlinarith
       have hsq:(1+u) ^2≤ (2/α+1) ^2*Real.exp (α*u):=by
        have:=sq_le_sq' (by linarith[show(0:ℝ)≤ (2/α+1)*Real.exp ((α/2)*u) by positivity]) hle
        rw[mul_pow,← Real.exp_nat_mul]at this
        simpa[show(2:ℝ)*((α/2)*u)=α*u by ring] using this
       calc(1+u) ^2*Real.exp (-(2*α)*u)
           ≤ ((2/α+1) ^2*Real.exp (α*u))*Real.exp (-(2*α)*u):=mul_le_mul_of_nonneg_right hsq (by positivity)
         _=(2/α+1) ^2*Real.exp (-α*u):=by rw[mul_assoc,← Real.exp_add];congr 2;ring
     refine hdom.mono' ?_ ?_
     ·have hmeas_sum:Measurable (fun u:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2):=by
       have h1:(fun u:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2)=
         (fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,aL n‖ ^2) ∘ Nat.floor ∘ Real.exp:=rfl
       rw[h1];exact(measurable_of_countable _).comp (Nat.measurable_floor.comp Real.measurable_exp)
      exact(hmeas_sum.mul (by fun_prop:Measurable fun u:ℝ=> Real.exp (-2*(1+α)*u))).aestronglyMeasurable
     ·refine(ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu=> ?_)
      have hu_pos:0< u:=hu
      rw[Real.norm_of_nonneg (by positivity)]
      have hsum_le:‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖≤ (1+u)*Real.exp u:=by
       calc ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖
           ≤∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,‖aL n‖:=norm_sum_le _ _
         _≤∑_n∈Finset.Icc 1 ⌊Real.exp u⌋₊,(1+u):=by
             refine Finset.sum_le_sum fun n hn=> ?_
             have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
             have hn_le:(n:ℝ)≤ Real.exp u:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos u).le)
             have hlog:Real.log (n:ℝ)≤ u:=by have:=Real.log_le_log (by positivity) hn_le;rwa[Real.log_exp]at this
             linarith[haL_bd n hn1]
         _=(⌊Real.exp u⌋₊:ℝ)*(1+u):=by simp[Nat.card_Icc];ring
         _≤ Real.exp u*(1+u):=mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos u).le) (by linarith[hu_pos])
         _=(1+u)*Real.exp u:=mul_comm _ _
      have hsq:=sq_le_sq' (by linarith[norm_nonneg (∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n),show(0:ℝ)≤ (1+u)*Real.exp u by positivity]) hsum_le
      calc ‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u)
          ≤ ((1+u)*Real.exp u) ^2*Real.exp (-2*(1+α)*u):=mul_le_mul_of_nonneg_right hsq (by positivity)
        _=(1+u) ^2*Real.exp (-(2*α)*u):=by
            rw[mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add];congr 2;push_cast;ring
    have hsub:Set.Icc (2:ℝ) L⊆Set.Ioi (0:ℝ):=fun u hu=> lt_of_lt_of_le (by norm_num:(0:ℝ)< 2) hu.1
    exact setIntegral_mono_set hint_u (Filter.Eventually.of_forall fun _=> by positivity) hsub.eventuallyLE
   have h12pi:1/(2*Real.pi)≤ 1:=by
    rw[div_le_one (by positivity)];linarith[Real.pi_gt_three]
   calc ∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖ ^2/y ^(3+2*α)
       =∫ u in Set.Icc (2:ℝ) L,‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u):=hchg
     _≤ ∫ u in Set.Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,aL n‖ ^2*Real.exp (-2*(1+α)*u):=hle_Ioi
     _=(1/(2*Real.pi))*∫ y:ℝ,Φ y:=hpl.2
     _≤ 1*∫ y:ℝ,Φ y:=mul_le_mul_of_nonneg_right h12pi (integral_nonneg fun _=> sq_nonneg _)
     _≤ 9000000*B_α ^2*m α+60000/T+60000*Real.exp 24*m α ^3/T ^2:=by
         rw[one_mul,hΦ_split];linarith
  have hfac2:∫ y in Set.Icc (Real.exp 2) x,1/y ^(1+2*α)≤ m α:=by
   have heq_f:Set.EqOn (fun y:ℝ=> 1/y ^(1+2*α)) (fun y=> y ^(-(1+2*α))) (Set.Icc (Real.exp 2) x):=fun y hy=> by
    dsimp only;rw[Real.rpow_neg (lt_of_lt_of_le he2_pos hy.1).le,one_div]
   rw[setIntegral_congr_fun measurableSet_Icc heq_f,MeasureTheory.integral_Icc_eq_integral_Ioc,
     ← intervalIntegral.integral_of_le he2_le_x]
   refine le_min ?_ ?_
   ·
    have hcont1:ContinuousOn (fun y:ℝ=> y ^(-(1+2*α))) (Set.Icc (Real.exp 2) x):=
     continuousOn_id.rpow_const fun y hy=> Or.inl (lt_of_lt_of_le he2_pos hy.1).ne'
    have hcont2:ContinuousOn (fun y:ℝ=> y⁻¹) (Set.Icc (Real.exp 2) x):=
     continuousOn_inv₀.mono fun y hy=> (lt_of_lt_of_le he2_pos hy.1).ne'
    calc ∫ y in Real.exp 2..x,y ^(-(1+2*α))
        ≤ ∫ y in Real.exp 2..x,y⁻¹:=by
          refine intervalIntegral.integral_mono_on he2_le_x (hcont1.intervalIntegrable_of_Icc he2_le_x)
            (hcont2.intervalIntegrable_of_Icc he2_le_x) fun y hy=> ?_
          have hy1:1≤ y:=(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans hy.1
          rw[← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      _=Real.log (x/Real.exp 2):=integral_inv_of_pos he2_pos hx_pos
      _=L -2:=by rw[Real.log_div hx_pos.ne' he2_pos.ne',Real.log_exp]
      _≤ L:=by linarith
   ·
    rw[integral_rpow (Or.inr ⟨by linarith,by intro h;rcases Set.mem_uIcc.1 h with⟨h1,_⟩|⟨h1,_⟩<;> linarith[he2_pos,hx_pos]⟩)]
    have hpow_nn:0≤ x ^(-(1+2*α)+1):=by positivity
    have he2_le1:(Real.exp 2) ^(-(1+2*α)+1)≤ 1:=by
     rw[show-(1+2*α)+1=-(2*α) by ring]
     exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith[Real.add_one_le_exp 2]) (by linarith)
    have hrew:(x ^(-(1+2*α)+1) -(Real.exp 2) ^(-(1+2*α)+1))/(-(1+2*α)+1)=
      ((Real.exp 2) ^(-(1+2*α)+1) -x ^(-(1+2*α)+1))/(2*α):=by
     field_simp[hα_pos.ne'];ring
    rw[hrew]
    calc((Real.exp 2) ^(-(1+2*α)+1) -x ^(-(1+2*α)+1))/(2*α)
        ≤ 1/(2*α):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _≤ 1/α:=div_le_div_of_nonneg_left zero_le_one hα_pos (by linarith)
  have hCS:∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α)≤
    Real.sqrt (∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖ ^2/y ^(3+2*α))*
    Real.sqrt (∫ y in Set.Icc (Real.exp 2) x,1/y ^(1+2*α)):=by
   let f_cs:ℝ → ℝ:=fun y=> ‖Lfn y‖/y ^((3+2*α)/2)
   let g_cs:ℝ → ℝ:=fun y=> 1/y ^((1+2*α)/2)
   have hfg:Set.EqOn (fun y=> ‖Lfn y‖/y ^(2+2*α)) (fun y=> f_cs y*g_cs y) (Set.Icc (Real.exp 2) x):=fun y hy=> by
    have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
    simp only[f_cs,g_cs,div_mul_div_comm,mul_one,← Real.rpow_add hy_pos]
    congr 2;ring
   have hf2:Set.EqOn (fun y=> f_cs y ^2) (fun y=> ‖Lfn y‖ ^2/y ^(3+2*α)) (Set.Icc (Real.exp 2) x):=fun y hy=> by
    have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
    dsimp only[f_cs];rw[div_pow,← Real.rpow_natCast (y ^_),← Real.rpow_mul hy_pos.le]
    congr 2;push_cast;ring
   have hg2:Set.EqOn (fun y=> g_cs y ^2) (fun y=> 1/y ^(1+2*α)) (Set.Icc (Real.exp 2) x):=fun y hy=> by
    have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
    dsimp only[g_cs];rw[div_pow,one_pow,← Real.rpow_natCast (y ^_),← Real.rpow_mul hy_pos.le]
    congr 2;push_cast;ring
   have hint_f2:IntegrableOn (fun y=> f_cs y ^2) (Set.Icc (Real.exp 2) x):=by
    refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=(x*L) ^2)).mono' ?_ ?_
    ·exact(hLfn_meas.div (by fun_prop:Measurable fun y:ℝ=> y ^((3+2*α)/2))).pow_const 2 |>.aestronglyMeasurable
    ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
     have hfeq:=hf2 hy;dsimp only at hfeq
     rw[Real.norm_of_nonneg (sq_nonneg _),hfeq]
     have hy1:1≤ y:=(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans hy.1
     have hpow1:1≤ y ^(3+2*α):=Real.one_le_rpow hy1 (by linarith)
     exact div_le_self (sq_nonneg _) hpow1 |>.trans (sq_le_sq' (by linarith[norm_nonneg (Lfn y),hLfn_bd_x y hy]) (hLfn_bd_x y hy))
   have hint_g2:IntegrableOn (fun y=> g_cs y ^2) (Set.Icc (Real.exp 2) x):=by
    have hcont:ContinuousOn (fun y=> 1/y ^(1+2*α)) (Set.Icc (Real.exp 2) x):=
     continuousOn_const.div (continuousOn_id.rpow_const fun y hy=> Or.inl (lt_of_lt_of_le he2_pos hy.1).ne')
      (fun y hy=> (Real.rpow_pos_of_pos (lt_of_lt_of_le he2_pos hy.1) _).ne')
    exact hcont.integrableOn_Icc.congr_fun hg2.symm measurableSet_Icc
   have hint_fg:IntegrableOn (fun y=> f_cs y*g_cs y) (Set.Icc (Real.exp 2) x):=by
    refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=x*L)).mono' ?_ ?_
    ·exact((hLfn_meas.div (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
     have hy1:1≤ y:=(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans hy.1
     have hfgeq:=hfg hy;dsimp only at hfgeq
     rw[← hfgeq,Real.norm_of_nonneg (by positivity)]
     exact(div_le_self (norm_nonneg _) (Real.one_le_rpow hy1 (by linarith))).trans (hLfn_bd_x y hy)
   rw[setIntegral_congr_fun measurableSet_Icc hfg,← setIntegral_congr_fun measurableSet_Icc hf2,
     ← setIntegral_congr_fun measurableSet_Icc hg2]
   exact IntegralHalasz.integral_cauchy_schwarz_Icc hint_f2 hint_g2 hint_fg
  have hsqrt_sub:∀a b c:ℝ,0≤ a → 0≤ b → 0≤ c → Real.sqrt (a+b+c)≤ Real.sqrt a+Real.sqrt b+Real.sqrt c:=by
   intro a b c ha hb hc
   have h1:Real.sqrt (a+b+c) ^2≤ (Real.sqrt a+Real.sqrt b+Real.sqrt c) ^2:=by
    rw[Real.sq_sqrt (by linarith)]
    nlinarith[Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sqrt_nonneg a,Real.sqrt_nonneg b,Real.sqrt_nonneg c]
   nlinarith[Real.sqrt_nonneg (a+b+c),Real.sqrt_nonneg a,Real.sqrt_nonneg b,Real.sqrt_nonneg c]
  have hB_split:B_α≤ min A (2/α)+D*α/T:=by
   by_cases h1:A≤ 2/α
   ·rw[min_eq_left h1];exact min_le_left _ _
   ·push Not at h1;rw[min_eq_right h1.le];linarith[min_le_right (A+D*α/T) (2/α),show(0:ℝ)≤ D*α/T by positivity]
  calc ∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α)
      ≤ Real.sqrt (9000000*B_α ^2*m α+60000/T+60000*Real.exp 24*m α ^3/T ^2)*Real.sqrt (m α):=
        hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hL2_y) (Real.sqrt_le_sqrt hfac2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _≤ (Real.sqrt (9000000*B_α ^2*m α)+Real.sqrt (60000/T)+Real.sqrt (60000*Real.exp 24*m α ^3/T ^2))*Real.sqrt (m α):=
        mul_le_mul_of_nonneg_right (hsqrt_sub _ _ _ (by positivity) (by positivity) (by positivity)) (Real.sqrt_nonneg _)
    _≤ 3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+
          300*Real.sqrt (m α/T)+300*Real.exp 12*(m α ^2/T):=by
        have ht1:Real.sqrt (9000000*B_α ^2*m α)*Real.sqrt (m α)=3000*B_α*m α:=by
          rw[← Real.sqrt_mul (by positivity)]
          have heq:9000000*B_α ^2*m α*m α=(3000*B_α*m α) ^2:=by ring
          rw[heq,Real.sqrt_sq (by positivity)]
        have ht2:Real.sqrt (60000/T)*Real.sqrt (m α)≤ 300*Real.sqrt (m α/T):=by
          rw[← Real.sqrt_mul (by positivity),show 60000/T*m α=60000*(m α/T) by ring,
              Real.sqrt_mul (by norm_num)]
          have h60000:Real.sqrt 60000≤ 300:=by
            rw[Real.sqrt_le_left (by norm_num)];norm_num
          exact mul_le_mul_of_nonneg_right h60000 (Real.sqrt_nonneg _)
        have ht3:Real.sqrt (60000*Real.exp 24*m α ^3/T ^2)*Real.sqrt (m α)≤ 300*Real.exp 12*(m α ^2/T):=by
          rw[← Real.sqrt_mul (by positivity)]
          have hle:60000*Real.exp 24*m α ^3/T ^2*m α≤ (300*Real.exp 12*(m α ^2/T)) ^2:=by
            have hexp:(Real.exp 12) ^2=Real.exp 24:=by rw[← Real.exp_nat_mul];norm_num
            have hrew:(300*Real.exp 12*(m α ^2/T)) ^2=90000*Real.exp 24*m α ^4/T ^2:=by
              rw[mul_pow,mul_pow,hexp,div_pow];ring
            rw[hrew,show 60000*Real.exp 24*m α ^3/T ^2*m α=60000*Real.exp 24*m α ^4/T ^2 by ring]
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg T)
            have hnn:(0:ℝ)≤ Real.exp 24*m α ^4:=by positivity
            rw[mul_assoc,mul_assoc];linarith
          exact(Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq (by positivity)))
        have ht1_le:3000*B_α*m α≤ 3000*(min A (2/α)*m α)+3000*((D*α/T)*m α):=by
          nlinarith[hB_split]
        linarith
 have hprod_int:Integrable (fun p:ℝ×ℝ=> ‖Lfn p.1‖/p.1 ^(2+2*p.2))
   ((volume.restrict (Set.Icc (Real.exp 2) x)).prod (volume.restrict (Set.Ioc (0:ℝ) 1))):=by
  have:IsFiniteMeasure (volume.restrict (Set.Icc (Real.exp 2) x)):=⟨by simp⟩
  have:IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)):=⟨by simp⟩
  refine(integrable_const (x*L)).mono' ?_ ?_
  ·have hmeas1:Measurable (fun p:ℝ×ℝ=> ‖Lfn p.1‖):=hLfn_meas.comp measurable_fst
   have hmeas2:Measurable (fun p:ℝ×ℝ=> p.1 ^(2+2*p.2)):=
    measurable_fst.pow (measurable_const.add (measurable_const.mul measurable_snd))
   exact(hmeas1.div hmeas2).aestronglyMeasurable
  ·rw[Measure.prod_restrict]
   refine(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall fun p hp=> ?_)
   have hy1:1≤ p.1:=(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans hp.1.1
   rw[Real.norm_of_nonneg (by positivity)]
   exact(div_le_self (norm_nonneg _) (Real.one_le_rpow hy1 (by linarith[hp.2.1]))).trans (hLfn_bd_x p.1 hp.1)
 have hswap:∫ y in Set.Icc (Real.exp 2) x,∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α)=
   ∫ α in Set.Ioc (0:ℝ) 1,∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α):=
  MeasureTheory.integral_integral_swap hprod_int
 have hLfn_int_logy:IntegrableOn (fun y:ℝ=> ‖Lfn y‖/(y ^2*Real.log y)) (Set.Icc (Real.exp 2) x):=by
  refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=x*L)).mono' ?_ ?_
  ·exact(hLfn_meas.div ((by fun_prop:Measurable fun y:ℝ=> y ^2).mul Real.measurable_log)).aestronglyMeasurable
  ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   have hy1:1≤ y:=(by linarith[Real.add_one_le_exp 2]:(1:ℝ)≤ Real.exp 2).trans hy.1
   have hlogy2:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
   have hy2:1≤ y ^2:=by nlinarith
   rw[Real.norm_of_nonneg (by positivity)]
   exact(div_le_self (norm_nonneg _) (by nlinarith)).trans (hLfn_bd_x y hy)
 have hLfn_int_swap:IntegrableOn (fun y:ℝ=> 4*∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α)) (Set.Icc (Real.exp 2) x):=
  hprod_int.integral_prod_left.const_mul 4
 have halphab:=IntegralHalasz.alpha_integral_bound x T M hx hT1 hTlog hM0
 have hbound_int:∫ α in Set.Ioc (0:ℝ) 1,∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α)≤
   3000*(64*Real.exp 30*L*Real.exp (-M)*(M+1))+
   3000*(2*Real.exp 24*L/T)+300*(2*L/T)+300*Real.exp 12*(2*L/T):=by
  have h1:IntegrableOn (fun α:ℝ=> min A (2/α)*m α) (Set.Ioc 0 1):=by
   refine(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=A*L)).mono' ?_ ?_
   ·exact((measurable_const.min (measurable_const.div measurable_id)).mul
     (measurable_const.min (measurable_const.div measurable_id))).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    have hα_pos:0< α:=hα.1
    rw[Real.norm_of_nonneg (mul_nonneg (le_min (by positivity) (by positivity)) (le_min hL_pos.le (by positivity)))]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hL_pos.le (by positivity)) (by positivity)
  have h2:IntegrableOn (fun α:ℝ=> (D*α/T)*m α) (Set.Ioc 0 1):=by
   refine(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=D/T)).mono' ?_ ?_
   ·exact(((measurable_const.mul measurable_id).div_const T).mul
     (measurable_const.min (measurable_const.div measurable_id))).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    have hα_pos:0< α:=hα.1
    rw[Real.norm_of_nonneg (mul_nonneg (by positivity) (le_min hL_pos.le (by positivity)))]
    have hαm:α*m α≤ 1:=by
     calc α*m α≤ α*(1/α):=mul_le_mul_of_nonneg_left (min_le_right _ _) hα_pos.le
       _=1:=mul_one_div_cancel hα_pos.ne'
    calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
      _≤ (D/T)*1:=mul_le_mul_of_nonneg_left hαm (by positivity)
      _=D/T:=mul_one _
  have h3:IntegrableOn (fun α:ℝ=> Real.sqrt (m α/T)) (Set.Ioc 0 1):=by
   have hdom:IntegrableOn (fun α:ℝ=> (1/Real.sqrt T)*α ^(-(1/2:ℝ))) (Set.Ioc 0 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
     ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
   refine hdom.mono' ?_ ?_
   ·exact(((measurable_const.min (measurable_const.div measurable_id)).div_const T).sqrt).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    have hα_pos:0< α:=hα.1
    rw[Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (m α/T)≤ Real.sqrt ((1/α)/T):=Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_right _ _) hT_pos.le)
      _=(1/Real.sqrt T)*α ^(-(1/2:ℝ)):=by
          rw[div_div,mul_comm α T,Real.sqrt_div zero_le_one,Real.sqrt_one,
              Real.sqrt_mul hT_pos.le,← one_div_mul_one_div,Real.rpow_neg hα_pos.le,
              ← Real.sqrt_eq_rpow,one_div (Real.sqrt α)]
  have h4:IntegrableOn (fun α:ℝ=> m α ^2/T) (Set.Ioc 0 1):=by
   refine(integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=L ^2/T)).mono' ?_ ?_
   ·exact(((measurable_const.min (measurable_const.div measurable_id)).pow_const 2).div_const T).aestronglyMeasurable
   ·refine(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun α hα=> ?_)
    have hα_pos:0< α:=hα.1
    rw[Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith[le_min hL_pos.le (by positivity:0≤ 1/α)]) (min_le_left _ _)) hT_pos.le
  have hrhs_int:IntegrableOn (fun α:ℝ=>
    3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+
    300*Real.sqrt (m α/T)+300*Real.exp 12*(m α ^2/T)) (Set.Ioc 0 1):=
   (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
  calc ∫ α in Set.Ioc (0:ℝ) 1,∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α)
      ≤ ∫ α in Set.Ioc (0:ℝ) 1,(3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+
          300*Real.sqrt (m α/T)+300*Real.exp 12*(m α ^2/T)):=
        setIntegral_mono_on hprod_int.integral_prod_right hrhs_int measurableSet_Ioc hper_alpha
    _=3000*(∫ α in Set.Ioc (0:ℝ) 1,min A (2/α)*m α)+
        3000*(∫ α in Set.Ioc (0:ℝ) 1,(D*α/T)*m α)+
        300*(∫ α in Set.Ioc (0:ℝ) 1,Real.sqrt (m α/T))+
        300*Real.exp 12*(∫ α in Set.Ioc (0:ℝ) 1,m α ^2/T):=by
        have h12:IntegrableOn (fun α:ℝ=> 3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)) (Set.Ioc 0 1):=
          (h1.const_mul 3000).add (h2.const_mul 3000)
        have h123:IntegrableOn (fun α:ℝ=> 3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Real.sqrt (m α/T)) (Set.Ioc 0 1):=
          h12.add (h3.const_mul 300)
        rw[integral_add h123 (h4.const_mul (300*Real.exp 12)),
            integral_add h12 (h3.const_mul 300),
            integral_add (h1.const_mul 3000) (h2.const_mul 3000),
            integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
    _≤ 3000*(64*Real.exp 30*L*Real.exp (-M)*(M+1))+
        3000*(2*Real.exp 24*L/T)+300*(2*L/T)+300*Real.exp 12*(2*L/T):=by
        gcongr
        · exact halphab.1
        · exact halphab.2.1
        · exact halphab.2.2.1
        · exact halphab.2.2.2
 have hmain_int:∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/(y ^2*Real.log y)≤
   4*(3000*(64*Real.exp 30*L*Real.exp (-M)*(M+1))+
      3000*(2*Real.exp 24*L/T)+300*(2*L/T)+300*Real.exp 12*(2*L/T)):=by
  calc ∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/(y ^2*Real.log y)
      ≤ ∫ y in Set.Icc (Real.exp 2) x,4*∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α):=
        setIntegral_mono_on hLfn_int_logy hLfn_int_swap measurableSet_Icc h1log_le
    _=4*∫ y in Set.Icc (Real.exp 2) x,∫ α in Set.Ioc (0:ℝ) 1,‖Lfn y‖/y ^(2+2*α):=
        integral_const_mul 4 _
    _=4*∫ α in Set.Ioc (0:ℝ) 1,∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/y ^(2+2*α):=by rw[hswap]
    _≤ _:=mul_le_mul_of_nonneg_left hbound_int (by norm_num)
 have hexp30_le:Real.exp 30≤ 10 ^14:=by
  have h1:Real.exp 1≤ 2.8:=Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2:Real.exp 30=(Real.exp 1) ^30:=by rw[← Real.exp_nat_mul];norm_num
  rw[h2]
  calc(Real.exp 1) ^30≤ (2.8:ℝ) ^30:=pow_le_pow_left₀ (Real.exp_pos 1).le h1 30
    _≤ 10 ^14:=by norm_num
 have hexp24_le:Real.exp 24≤ 10 ^14:=(Real.exp_le_exp.2 (by norm_num:(24:ℝ)≤ 30)).trans hexp30_le
 have hexp12_le:Real.exp 12≤ 10 ^14:=(Real.exp_le_exp.2 (by norm_num:(12:ℝ)≤ 30)).trans hexp30_le
 have h16_le:(16:ℝ)≤ 16*(L/T):=by
  have:1≤ L/T:=(one_le_div hT_pos).2 hTlog
  linarith
 have hM_nn:0≤ L*Real.exp (-M)*(M+1):=by positivity
 have hLT_nn:0≤ L/T:=by positivity
 calc ∫ y in Set.Icc (Real.exp 2) x,‖∑n∈Finset.Icc 1 ⌊y⌋₊,h n‖/y ^2
     ≤ (2*∫ y in Set.Icc (Real.exp 2) x,‖Lfn y‖/(y ^2*Real.log y))+16:=habs
   _≤ 8*(3000*(64*Real.exp 30*L*Real.exp (-M)*(M+1))+
            3000*(2*Real.exp 24*L/T)+300*(2*L/T)+300*Real.exp 12*(2*L/T))+16*(L/T):=by
       linarith[hmain_int,h16_le]
   _=(1536000*Real.exp 30)*(L*Real.exp (-M)*(M+1))+
       (48000*Real.exp 24+4800*Real.exp 12+4816)*(L/T):=by ring
   _≤ (10 ^21:ℝ)*(L*Real.exp (-M)*(M+1))+(10 ^21:ℝ)*(L/T):=by
       gcongr
       · linarith
       · linarith
   _=(10 ^21:ℝ)*Real.log x*(Real.exp (-M)*(M+1)+1/T):=by simp only[L];ring
end
theorem OMA.solution:OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1:=
 OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.main sub_H1 sub_H2
