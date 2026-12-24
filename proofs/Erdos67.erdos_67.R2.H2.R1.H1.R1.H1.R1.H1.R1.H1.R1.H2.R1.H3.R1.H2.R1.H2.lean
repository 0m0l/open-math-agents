import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
section
open Finset Real MeasureTheory
open scoped Classical BigOperators
namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
def H1:Prop:=
 ∃C:ℝ,0< C∧∀u h:ℝ,2≤ u → 2≤ h →
  (((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
   C*h/Real.log h
def H2:Prop:=
 ∃C P₀ X₁:ℝ,0< C∧∀X P₁ Q₁ u:ℝ,X₁≤ X → P₀≤ P₁ → Real.log Q₁ ^(480:ℕ)≤ P₁ →
  P₁≤ Q₁ → Q₁≤ Real.exp (Real.sqrt (Real.log X)) → X/2≤ u → u≤ 2*X →
  let Y:ℝ:=Real.exp (Real.sqrt (Real.log X))
  let Scond:Set ℕ:={n | ∀j:ℕ,1≤ j →
   (if j=1 then Q₁ else Real.exp ((j:ℝ) ^(4*j+2)*Real.log Q₁ ^j))≤ Y →
   ∃p:ℕ,p.Prime∧p∣n∧
    (if j=1 then P₁ else Real.exp ((j:ℝ) ^(4*j)*Real.log Q₁ ^(j -1)*Real.log P₁))≤ (p:ℝ)∧
    (p:ℝ)≤ (if j=1 then Q₁ else Real.exp ((j:ℝ) ^(4*j+2)*Real.log Q₁ ^j))}
  ∀h:ℕ → ℂ,h 1=1 → (∀m n:ℕ,h (m*n)=h m*h n) → (∀n:ℕ,‖h n‖≤ 1) →
  ∀C₁:ℝ,1≤ C₁ →
  (∀σ τ:ℝ,1+1/(2*Real.log X)≤ σ → σ≤ 1+1/(10*Real.sqrt (Real.log X)) → |τ| ≤ X/4 →
   let D_le:ℝ:=∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
    (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)
   ‖∑' a:ℕ,if 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond
     then h a*(a:ℂ) ^(-((σ:ℂ)+Complex.I*(τ:ℂ))) else 0‖≤
    C₁*Real.log Y*Real.exp (-D_le/2)) →
  let M₀:ℝ:=∑p∈(Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,(1 -(h p).re)/(p:ℝ)
  M₀< (1/8:ℝ)*Real.log (Real.log X) →
  (∀τ:ℝ,|τ| ≤ X/4 →
   M₀≤∑p∈(Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)) →
  ∫ y in Set.Icc (Real.exp 2) u,
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,Scond.indicator h n‖/y ^2≤
    C*C₁*Real.log u*(Real.exp (-M₀/2)+1/Real.log X ^(1/16:ℝ))
section Helpers
private lemma prod_primes_Ioc_dvd_choose(m:ℕ):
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
  ·exfalso;rcases hp.2.dvd_mul.1 h with h'|h'<;> exact h2 h'
 exact Finset.prod_primes_dvd _ (fun p hp=> (Finset.mem_filter.mp hp).2.prime) hsq
private lemma sum_log_primes_Ioc_le(m:ℕ):
  ∑p∈(Finset.Ioc m (2*m)).filter Nat.Prime,Real.log (p:ℝ)≤ (2*m:ℝ)*Real.log 2:=by
 by_cases hm:m=0
 ·subst hm;simp
 ·have hpos:0< Nat.choose (2*m) m:=Nat.choose_pos (by omega)
  have hle_nat:∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p≤ Nat.choose (2*m) m:=
   Nat.le_of_dvd hpos (prod_primes_Ioc_dvd_choose m)
  have hchoose_le:Nat.choose (2*m) m≤ 2 ^(2*m):=by
   have h:=Nat.sum_range_choose (2*m)
   have hmem:m∈Finset.range (2*m+1):=Finset.mem_range.2 (by omega)
   exact(Finset.single_le_sum (fun _ _=> Nat.zero_le _) hmem).trans h.le
  have hprod_le:((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ)≤ (2:ℝ) ^(2*m):=by
   exact_mod_cast hle_nat.trans hchoose_le
  have hprod_pos:(0:ℝ)< ((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ):=by
   rw[Nat.cast_prod]
   exact Finset.prod_pos fun p hp=> by
    have:=(Finset.mem_filter.mp hp).2.pos;positivity
  have hlog:=Real.log_le_log hprod_pos hprod_le
  rw[Nat.cast_prod,Real.log_prod (fun p hp=> by
   have:=(Finset.mem_filter.mp hp).2.pos;positivity),Real.log_pow]at hlog
  simpa[Nat.cast_mul] using hlog
private lemma chebyshev_theta_le(N:ℕ):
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
private lemma harmonic_le_log_add_one(N:ℕ) (hN:1≤ N):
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
private lemma sum_log_prime_div_le(N:ℕ) (hN:1≤ N):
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
private lemma sum_log_div_sq_le(N:ℕ):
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
   have hdiff_eq:1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)=
     (Real.sqrt (n:ℝ) -Real.sqrt ((n -1:ℕ):ℝ))/
      (Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)):=by
    field_simp[hsq_pos.ne',hsqm1_pos.ne']
   rw[hdiff_eq,hnum,div_div]
   refine one_div_le_one_div_of_le (by positivity) ?_
   have hsq_le:Real.sqrt ((n -1:ℕ):ℝ)≤ Real.sqrt (n:ℝ):=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega:n -1≤ n))
   have hsq_sq:Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)=(n:ℝ):=Real.mul_self_sqrt hn_pos.le
   have h1:Real.sqrt (n:ℝ)+Real.sqrt ((n -1:ℕ):ℝ)≤ 2*Real.sqrt (n:ℝ):=by linarith
   have h2:Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)≤ (n:ℝ):=by
    calc Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ)
        ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=by gcongr
      _=(n:ℝ):=hsq_sq
   calc(Real.sqrt (n:ℝ)+Real.sqrt ((n -1:ℕ):ℝ))*(Real.sqrt ((n -1:ℕ):ℝ)*Real.sqrt (n:ℝ))
       ≤ (2*Real.sqrt (n:ℝ))*(n:ℝ):=
         mul_le_mul h1 h2 (by positivity) (by positivity)
     _=2*(n:ℝ)*Real.sqrt (n:ℝ):=by ring
  calc Real.log (n:ℝ)/((n:ℝ) ^2)
      ≤ (2*Real.sqrt (n:ℝ))/((n:ℝ) ^2):=by gcongr
    _=4*(1/(2*(n:ℝ)*Real.sqrt (n:ℝ))):=by
        have hsq_sq:Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)=(n:ℝ):=Real.mul_self_sqrt hn_pos.le
        field_simp[hn_pos.ne',hsq_pos.ne']
        nlinarith
    _≤ 4*(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=by gcongr
 calc∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/((n:ℝ) ^2)
     ≤∑n∈Finset.Icc 2 N,4*(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=
       Finset.sum_le_sum fun n hn=> hterm n (Finset.mem_Icc.mp hn).1
   _=4*∑n∈Finset.Icc 2 N,(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ)):=by
       rw[← Finset.mul_sum]
   _≤ 4*1:=by
       gcongr
       clear hterm
       induction N with
       | zero=> simp
       | succ m ih=>
         by_cases hm:m< 1
         · have:m=0:=by omega
           subst this;simp
         · by_cases hm1:m=1
           · subst hm1;norm_num
           · have hm2:2≤ m:=by omega
             have hIcc:Finset.Icc 2 (m+1)=insert (m+1) (Finset.Icc 2 m):=by
               ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
             have htelesc:∀M:ℕ,1≤ M →
                 ∑n∈Finset.Icc 2 M,(1/Real.sqrt ((n -1:ℕ):ℝ) -1/Real.sqrt (n:ℝ))=
                   1 -1/Real.sqrt (M:ℝ):=by
               intro M hM
               induction M with
               | zero=> omega
               | succ k ihk=>
                 by_cases hk:k=0
                 · subst hk;simp
                 · have hk1:1≤ k:=by omega
                   have hI:Finset.Icc 2 (k+1)=insert (k+1) (Finset.Icc 2 k):=by
                     ext j;simp only[Finset.mem_Icc,Finset.mem_insert];omega
                   rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ihk hk1]
                   simp only[Nat.add_sub_cancel];ring
             rw[htelesc (m+1) (by omega)]
             have:0≤ 1/Real.sqrt ((m+1:ℕ):ℝ):=by positivity
             linarith
   _=4:=by ring
private lemma norm_Ssum_le(g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1) (v:ℝ) (hv:0≤ v):
  ‖∑n∈Finset.Icc 1 ⌊v⌋₊,g n‖≤ v:=by
 calc ‖∑n∈Finset.Icc 1 ⌊v⌋₊,g n‖
     ≤∑n∈Finset.Icc 1 ⌊v⌋₊,‖g n‖:=norm_sum_le _ _
   _≤∑_n∈Finset.Icc 1 ⌊v⌋₊,(1:ℝ):=Finset.sum_le_sum fun n _=> hg_bd n
   _=(⌊v⌋₊:ℝ):=by simp
   _≤ v:=Nat.floor_le hv
private lemma norm_Ssum_sub_le(g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1) {w v:ℝ} (hw:0≤ w) (hwv:w≤ v):
  ‖∑n∈Finset.Icc 1 ⌊w⌋₊,g n‖ -‖∑n∈Finset.Icc 1 ⌊v⌋₊,g n‖≤ v -w+1:=by
 have hsub:Finset.Icc 1 ⌊w⌋₊⊆Finset.Icc 1 ⌊v⌋₊:=
  Finset.Icc_subset_Icc_right (Nat.floor_mono hwv)
 have hdiff:(∑n∈Finset.Icc 1 ⌊v⌋₊,g n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)=
   ∑n∈Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊,g n:=by
  rw[← Finset.sum_sdiff hsub];ring
 have h1:‖∑n∈Finset.Icc 1 ⌊w⌋₊,g n‖ -‖∑n∈Finset.Icc 1 ⌊v⌋₊,g n‖≤
   ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n) -(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖:=by
  rw[norm_sub_rev];exact norm_sub_norm_le _ _
 have hcard:(Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊).card=⌊v⌋₊ -⌊w⌋₊:=by
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Nat.card_Icc,Nat.card_Icc];omega
 have h2:‖∑n∈Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊,g n‖≤ ((⌊v⌋₊ -⌊w⌋₊:ℕ):ℝ):=by
  calc ‖∑n∈Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊,g n‖
      ≤∑n∈Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊,‖g n‖:=norm_sum_le _ _
    _≤∑_n∈Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊,(1:ℝ):=Finset.sum_le_sum fun n _=> hg_bd n
    _=((⌊v⌋₊ -⌊w⌋₊:ℕ):ℝ):=by rw[Finset.sum_const,hcard,nsmul_eq_mul,mul_one]
 have h3:((⌊v⌋₊ -⌊w⌋₊:ℕ):ℝ)≤ v -w+1:=by
  rw[Nat.cast_sub (Nat.floor_mono hwv)]
  have:=Nat.floor_le (hw.trans hwv)
  have:=Nat.lt_floor_add_one w
  linarith
 rw[hdiff]at h1
 linarith
private lemma measurable_norm_Ssum(g:ℕ → ℂ):
  Measurable (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖):=by
 have hf:(fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖)=(fun k:ℕ=> ‖∑n∈Finset.Icc 1 k,g n‖) ∘ Nat.floor:=rfl
 rw[hf]
 exact(measurable_of_countable _).comp Nat.measurable_floor
private lemma integrableOn_norm_Ssum(g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1) (a b:ℝ) (ha:0≤ a):
  IntegrableOn (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) (Set.Icc a b):=by
 refine IntegrableOn.of_bound (measure_Icc_lt_top) (measurable_norm_Ssum g).aestronglyMeasurable (max 0 b) ?_
 filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
 rw[Real.norm_of_nonneg (norm_nonneg _)]
 exact(norm_Ssum_le g hg_bd v (ha.trans hv.1)).trans (hv.2.trans (le_max_right 0 b))
private lemma integrableOn_norm_Ssum_div_sq(g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1) (a b:ℝ) (ha:0< a):
  IntegrableOn (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2) (Set.Icc a b):=by
 have hm:Measurable (fun v:ℝ=> ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2):=
  (measurable_norm_Ssum g).div (measurable_id.pow_const 2)
 refine IntegrableOn.of_bound (measure_Icc_lt_top) hm.aestronglyMeasurable (1/a) ?_
 filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
 have hv_pos:0< v:=lt_of_lt_of_le ha hv.1
 rw[Real.norm_of_nonneg (by positivity)]
 calc ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2≤ v/v ^2:=by gcongr;exact norm_Ssum_le g hg_bd v hv_pos.le
   _=1/v:=by field_simp[hv_pos.ne']
   _≤ 1/a:=one_div_le_one_div_of_le ha hv.1
set_option maxHeartbeats 800000 in
private lemma sum_primes_gt_p0_le
  {C_BT:ℝ} (hC_BT:0< C_BT)
  (hBT:∀u h:ℝ,2≤ u → 2≤ h →
   (((Finset.Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u< (p:ℝ))).card:ℝ)≤
    C_BT*h/Real.log h)
  (g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1)
  {y δ:ℝ} (hy:Real.exp 4≤ y) (hδ_pos:0< δ) (hδ_le:δ≤ 1/2)
  (hp0_le:(2/δ) ^2≤ y/Real.exp 2):
  ∑p∈(Finset.Icc 1 ⌊y⌋₊).filter (fun p=> Nat.Prime p∧(2/δ) ^2< (p:ℝ)),
   Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤
   (24*C_BT)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2)+
    (24*C_BT+8)*δ*y*Real.log y+36*y:=by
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
    Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖=
   (∑p∈S_mid,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖)+
   (∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖):=by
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
 have hhi_le:∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤ 32*y:=by
  calc∑p∈S_hi,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖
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
        exact(norm_Ssum_le g hg_bd (y/(p:ℝ)) (by positivity)).trans (hdiv_lt.trans he2_le)
    _=8*∑p∈S_hi,Real.log (p:ℝ):=by rw[Finset.mul_sum];refine Finset.sum_congr rfl fun _ _=> by ring
    _≤ 8*∑p∈(Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,Real.log (p:ℝ):=by
        gcongr
        intro p hp;simp only[S_hi,Finset.mem_filter]at hp ⊢;exact⟨hp.1,hp.2.1⟩
    _≤ 8*(4*(⌊y⌋₊:ℝ)):=by gcongr;exact chebyshev_theta_le ⌊y⌋₊
    _≤ 32*y:=by linarith[Nat.floor_le hy_pos.le]
 have hmid_pt:∀p∈S_mid,
   Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤
    (∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
     Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
      (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v)+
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
  have hint_le:(δ*w)*‖(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖≤
    (∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖)+(δ*w)*(δ*w+1):=by
   have hconst:∫ _v in Set.Icc w ((1+δ)*w),(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖ -(δ*w+1))=
     (δ*w)*(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖ -(δ*w+1)):=by
    rw[setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by nlinarith)]
    ring
   have hmono:∫ _v in Set.Icc w ((1+δ)*w),(‖(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖ -(δ*w+1))≤
     ∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
    refine setIntegral_mono_on (integrableOn_const (by simp))
     (integrableOn_norm_Ssum g hg_bd w ((1+δ)*w) hw_pos.le) measurableSet_Icc ?_
    intro v hv
    have:=norm_Ssum_sub_le g hg_bd hw_pos.le hv.1
    linarith[hv.2]
   rw[hconst]at hmono
   linarith
  have havg:‖(∑n∈Finset.Icc 1 ⌊w⌋₊,g n)‖≤ (1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖)+δ*w+1:=by
   have hdw:0< δ*w:=mul_pos hδ_pos hw_pos
   have h1:=(le_div_iff₀' hdw).2 hint_le
   rw[add_div,mul_div_cancel_left₀ _ hdw.ne']at h1
   linarith[show(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖)/(δ*w)=
    (1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) by ring]
  have hind_eq:(Real.log (p:ℝ)/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖)=
    ∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
     Set.indicator (Set.Icc w ((1+δ)*w))
      (fun v=> (Real.log (p:ℝ)/(δ*w))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v:=by
   rw[setIntegral_indicator measurableSet_Icc,Set.inter_eq_right.2 hsub_Icc,
     integral_const_mul]
  have hmul:=mul_le_mul_of_nonneg_left havg hlog_nn
  have hrew1:Real.log (p:ℝ)*((1/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖))=
    (Real.log (p:ℝ)/(δ*w))*(∫ v in Set.Icc w ((1+δ)*w),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖):=by ring
  have hrew2:Real.log (p:ℝ)*(δ*w)=δ*y*(Real.log (p:ℝ)/(p:ℝ)):=by
   rw[hw_def];ring
  linarith[hind_eq,hrew1,hrew2]
 have hmid_sum:=Finset.sum_le_sum hmid_pt
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib]at hmid_sum
 have hint_ind:∀p∈S_mid,
   IntegrableOn (fun v=> Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
    (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v)
    (Set.Icc (Real.exp 2) ((1+δ)*y)):=by
  intro p hp
  rw[integrableOn_indicator_iff measurableSet_Icc]
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
  exact IntegrableOn.mono_set
   ((integrableOn_norm_Ssum g hg_bd (Real.exp 2) ((1+δ)*y) he2_pos.le).const_mul _)
   Set.inter_subset_right
 rw[← integral_finset_sum S_mid hint_ind]at hmid_sum
 have hBT_sum:∀v∈Set.Icc (Real.exp 2) ((1+δ)*y),
   (∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
     (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v)≤
    (24*C_BT)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2):=by
  intro v hv
  have hv_pos:0< v:=lt_of_lt_of_le he2_pos hv.1
  set Av:Finset ℕ:=S_mid.filter (fun p:ℕ=> v∈Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
  have hsum_eq:(∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
     (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v)=
    ∑p∈Av,(Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
   conv_rhs=> rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun p _=> ?_
   simp only[Set.indicator]
  rw[hsum_eq]
  by_cases hAv_empty:Av=∅
  ·rw[hAv_empty,Finset.sum_empty];positivity
  ·set Mv:=max p₀ (y/v) with hMv_def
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
   rcases Finset.nonempty_iff_ne_empty.2 hAv_empty with⟨p_wit,hp_wit⟩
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
   have hcard_le:(Av.card:ℝ)≤ C_BT*h₁/Real.log h₁:=by
    have h1:(Av.card:ℝ)≤
      (((Finset.Icc 1 ⌊u₁+h₁⌋₊).filter (fun p=> Nat.Prime p∧u₁< (p:ℝ))).card:ℝ):=by
     exact_mod_cast Finset.card_le_card hAv_sub
    exact h1.trans (hBT u₁ h₁ hu1_ge2 hh1_ge2)
   calc∑p∈Av,(Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖
       ≤∑_p∈Av,(Real.log (u₁+h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
         refine Finset.sum_le_sum fun p hp=> ?_
         have hp_sub:=hAv_sub hp
         simp only[Finset.mem_filter,Finset.mem_Icc]at hp_sub
         have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_sub.2.1.pos
         have hlogp_le:Real.log (p:ℝ)≤ Real.log (u₁+h₁):=
           Real.log_le_log hp_pos ((Nat.floor_le (by linarith)).trans' (by exact_mod_cast hp_sub.1.2))
         have hp_mem:=(Finset.mem_filter.mp hp).2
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
     _=(Av.card:ℝ)*(Real.log (u₁+h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
         rw[Finset.sum_const,nsmul_eq_mul];ring
     _≤ (C_BT*h₁/Real.log h₁)*((2*Real.log h₁)*((1+δ)/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
         have hlog_nn:0≤ Real.log (u₁+h₁):=Real.log_nonneg (by linarith)
         gcongr
     _=(2*C_BT*(1+δ)*(h₁/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=by
         field_simp[hlogh1_pos.ne',hδ_pos.ne',hv_pos.ne']
     _≤ (24*C_BT)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2):=by
         have hh1_div:h₁/(δ*v)≤ 2*(1+δ)*y/v ^2:=by
           rw[hh1_def,div_le_div_iff₀ (mul_pos hδ_pos hv_pos) (sq_pos_of_pos hv_pos)]
           have hMv_v:Mv*v≤ (1+δ)*y:=(le_div_iff₀ hv_pos).1 (by rwa[← mul_div_assoc]at hMv_le_yv)
           calc 2*δ*Mv*v ^2=(2*δ*v)*(Mv*v):=by ring
             _≤ (2*δ*v)*((1+δ)*y):=mul_le_mul_of_nonneg_left hMv_v (by positivity)
             _=2*(1+δ)*y*(δ*v):=by ring
         have hcoeff:2*C_BT*(1+δ)*(h₁/(δ*v))≤ (24*C_BT)*y/v ^2:=by
           calc 2*C_BT*(1+δ)*(h₁/(δ*v))
               ≤ 2*C_BT*(1+δ)*(2*(1+δ)*y/v ^2):=by gcongr
             _=4*(1+δ) ^2*C_BT*y/v ^2:=by ring
             _≤ (24*C_BT)*y/v ^2:=by
                 gcongr
                 have:(1+δ) ^2≤ 9/4:=by nlinarith
                 nlinarith
         calc(2*C_BT*(1+δ)*(h₁/(δ*v)))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖
             ≤ ((24*C_BT)*y/v ^2)*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖:=
               mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
           _=(24*C_BT)*y*(‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2):=by ring
 have hint_bound:(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),
   ∑p∈S_mid,Set.indicator (Set.Icc (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))))
    (fun v=> (Real.log (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖) v)≤
   (24*C_BT)*y*(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2):=by
  rw[← integral_const_mul]
  refine setIntegral_mono_on (integrable_finset_sum S_mid hint_ind)
   ((integrableOn_norm_Ssum_div_sq g hg_bd (Real.exp 2) ((1+δ)*y) he2_pos).const_mul _)
   measurableSet_Icc hBT_sum
 have hint_split:(∫ v in Set.Icc (Real.exp 2) ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2)≤
   (∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2)+δ:=by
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
   (integrableOn_norm_Ssum_div_sq g hg_bd (Real.exp 2) y he2_pos)
   ((integrableOn_norm_Ssum_div_sq g hg_bd y ((1+δ)*y) hy_pos).mono_set Set.Ioc_subset_Icc_self)]
  have htail:∫ v in Set.Ioc y ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2≤ δ:=by
   calc ∫ v in Set.Ioc y ((1+δ)*y),‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2
       ≤ ∫ _v in Set.Ioc y ((1+δ)*y),(1/y):=by
         refine setIntegral_mono_on
           ((integrableOn_norm_Ssum_div_sq g hg_bd y ((1+δ)*y) hy_pos).mono_set Set.Ioc_subset_Icc_self)
           (integrableOn_const (by simp)) measurableSet_Ioc fun v hv=> ?_
         have hv_pos:0< v:=lt_trans hy_pos hv.1
         calc ‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2≤ v/v ^2:=by gcongr;exact norm_Ssum_le g hg_bd v hv_pos.le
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
 have hδy_le:(24*C_BT)*y*δ≤ (24*C_BT)*δ*y*Real.log y:=by
  have:0≤ (24*C_BT)*δ*y:=by positivity
  nlinarith
 have hmid_final:∑p∈S_mid,Real.log (p:ℝ)*‖(∑n∈Finset.Icc 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤
   (24*C_BT)*y*(∫ v in Set.Icc (Real.exp 2) y,‖(∑n∈Finset.Icc 1 ⌊v⌋₊,g n)‖/v ^2)+
    (24*C_BT+8)*δ*y*Real.log y+4*y:=by
  have h1:=hint_bound.trans (mul_le_mul_of_nonneg_left hint_split (by positivity))
  linarith
 linarith
private lemma floor_div_eq_nat_div(u:ℝ) (hu:0≤ u) (d:ℕ) (hd:0< d):
  ⌊u/(d:ℝ)⌋₊=⌊u⌋₊/d:=by
 have hd_pos:(0:ℝ)< (d:ℝ):=by positivity
 rw[Nat.floor_eq_iff (by positivity)]
 constructor
 ·rw[le_div_iff₀ hd_pos]
  have h1:((⌊u⌋₊/d:ℕ):ℝ)*(d:ℝ)≤ (⌊u⌋₊:ℝ):=by exact_mod_cast Nat.div_mul_le_self ⌊u⌋₊ d
  exact h1.trans (Nat.floor_le hu)
 ·rw[div_lt_iff₀ hd_pos]
  have h1:⌊u⌋₊< (⌊u⌋₊/d+1)*d:=by
   have:=Nat.lt_div_mul_add (a:=⌊u⌋₊) hd;linarith
  have h2:(⌊u⌋₊:ℝ)+1≤ (((⌊u⌋₊/d+1)*d:ℕ):ℝ):=by exact_mod_cast h1
  push_cast at h2
  linarith[Nat.lt_floor_add_one u]
private lemma sum_logRough_decomp
  (u Y:ℝ) (hu:2≤ u) (hY:0≤ Y)
  (h:ℕ → ℂ) (hhmul:∀m n:ℕ,h (m*n)=h m*h n) (hhbnd:∀n:ℕ,‖h n‖≤ 1)
  (Scond:Set ℕ)
  (hScond_mul:∀p m:ℕ,p.Prime → Y< (p:ℝ) → (p*m∈Scond ↔ m∈Scond)):
  ‖∑n∈Finset.Icc 1 ⌊u⌋₊,
   Scond.indicator h n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤
  (∑p∈(Finset.Icc 1 ⌊u⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ)),
   Real.log (p:ℝ)*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,Scond.indicator h m‖)+8*u:=by
 set N:=⌊u⌋₊
 set g:ℕ → ℂ:=Scond.indicator h
 have hg_bd:∀n,‖g n‖≤ 1:=fun n=> by
  by_cases hn:n∈Scond
  ·simp only[g,Set.indicator_of_mem hn];exact hhbnd n
  ·simp only[g,Set.indicator_of_notMem hn,norm_zero];norm_num
 have hg_mul:∀p m:ℕ,p.Prime → Y< (p:ℝ) → g (p*m)=h p*g m:=by
  intro p m hp hpY
  by_cases hm:m∈Scond
  ·have hpm:p*m∈Scond:=(hScond_mul p m hp hpY).2 hm
   simp only[g,Set.indicator_of_mem hm,Set.indicator_of_mem hpm,hhmul]
  ·have hpm:p*m∉Scond:=fun h1=> hm ((hScond_mul p m hp hpY).1 h1)
   simp only[g,Set.indicator_of_notMem hm,Set.indicator_of_notMem hpm,mul_zero]
 have hsplit_n:∀n∈Finset.Icc 1 N,
   (∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
    (n.factorization p:ℝ)*Real.log (p:ℝ))=
   (∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),Real.log (p:ℝ))+
   (∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
    ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ)):=by
  intro n _
  rw[← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp=> ?_
  have hmem:p∈n.primeFactors:=(Finset.mem_filter.mp hp).1
  have hpos:1≤ n.factorization p:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  rw[Nat.cast_sub hpos,Nat.cast_one];ring
 have hsum_split:
   (∑n∈Finset.Icc 1 N,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ))=
   (∑n∈Finset.Icc 1 N,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),Real.log (p:ℝ):ℝ):ℂ))+
   (∑n∈Finset.Icc 1 N,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
     ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=by
  rw[← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn=> ?_
  rw[hsplit_n n hn,Complex.ofReal_add,mul_add]
 rw[hsum_split]
 refine(norm_add_le _ _).trans (add_le_add ?_ ?_)
 ·
  have hswap:
    (∑n∈Finset.Icc 1 N,g n*
     ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),Real.log (p:ℝ):ℝ):ℂ))=
    ∑p∈(Finset.Icc 1 N).filter (fun p=> Nat.Prime p∧Y< (p:ℝ)),
     (Real.log (p:ℝ):ℂ)*h p*(∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m):=by
   have h1:∀n∈Finset.Icc 1 N,
     g n*((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),Real.log (p:ℝ):ℝ):ℂ)=
     ∑p∈(Finset.Icc 1 N).filter (fun p=> Nat.Prime p∧Y< (p:ℝ)),
      if p∣n then g n*(Real.log (p:ℝ):ℂ) else 0:=by
    intro n hn
    have hn_pos:0< n:=(Finset.mem_Icc.mp hn).1
    have hn_le:n≤ N:=(Finset.mem_Icc.mp hn).2
    rw[Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _=> rfl)
    ext p
    simp only[Finset.mem_filter,Nat.mem_primeFactors,Finset.mem_Icc]
    constructor
    ·rintro⟨⟨hp,hpn,_⟩,hpY⟩
     exact⟨⟨⟨hp.pos,(Nat.le_of_dvd hn_pos hpn).trans hn_le⟩,hp,hpY⟩,hpn⟩
    ·rintro⟨⟨_,hp,hpY⟩,hpn⟩
     exact⟨⟨hp,hpn,hn_pos.ne'⟩,hpY⟩
   rw[Finset.sum_congr rfl h1,Finset.sum_comm]
   refine Finset.sum_congr rfl fun p hp=> ?_
   have hp_pr:p.Prime:=(Finset.mem_filter.mp hp).2.1
   have hpY:Y< (p:ℝ):=(Finset.mem_filter.mp hp).2.2
   rw[← Finset.sum_filter,floor_div_eq_nat_div u (by linarith) p hp_pr.pos,Finset.mul_sum]
   refine Finset.sum_bij (fun n _=> n/p) ?_ ?_ ?_ ?_
   ·intro n hn
    simp only[Finset.mem_filter,Finset.mem_Icc]at hn ⊢
    exact⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hp_pr.pos,Nat.div_le_div_right hn.1.2⟩
   ·intro n₁ hn₁ n₂ hn₂ heq
    simp only[Finset.mem_filter]at hn₁ hn₂
    rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq]
   ·intro m hm
    simp only[Finset.mem_Icc]at hm
    refine⟨p*m,?_,Nat.mul_div_cancel_left m hp_pr.pos⟩
    simp only[Finset.mem_filter,Finset.mem_Icc]
    exact⟨⟨Nat.mul_pos hp_pr.pos hm.1,(Nat.mul_le_mul_left p hm.2).trans (Nat.mul_div_le N p)⟩,dvd_mul_right p m⟩
   ·intro n hn
    simp only[Finset.mem_filter]at hn
    conv_lhs=> rw[← Nat.mul_div_cancel' hn.2]
    rw[hg_mul p (n/p) hp_pr hpY];ring
  rw[hswap]
  refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp=> ?_)
  have hp_pr:p.Prime:=(Finset.mem_filter.mp hp).2.1
  rw[norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))]
  calc Real.log (p:ℝ)*‖h p‖*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m‖
      ≤ Real.log (p:ℝ)*1*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by gcongr;exact hhbnd p
    _=Real.log (p:ℝ)*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by ring
 ·
  set K:=Nat.log 2 N+2
  have hpt:∀n∈Finset.Icc 1 N,
    ‖g n*((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
     ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤
    ∑p∈(Finset.Icc 2 N).filter Nat.Prime,
     Real.log (p:ℝ)*(∑k∈Finset.Icc 2 K,if p ^k∣n then (1:ℝ) else 0):=by
   intro n hn
   have hn_pos:0< n:=(Finset.mem_Icc.mp hn).1
   have hn_le:n≤ N:=(Finset.mem_Icc.mp hn).2
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun p hp=>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
     exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))]
   calc ‖g n‖*∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
           ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ)
       ≤ 1*∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
           ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):=by
         gcongr;exact hg_bd n
     _=∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
           ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):=one_mul _
     _≤∑p∈(Finset.Icc 2 N).filter Nat.Prime,
           ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):=by
         refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _=>
           mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
         intro p hp
         have hmem:=(Finset.mem_filter.mp hp).1
         have hp_pr:=Nat.prime_of_mem_primeFactors hmem
         have hpn:=Nat.dvd_of_mem_primeFactors hmem
         exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le,(Nat.le_of_dvd hn_pos hpn).trans hn_le⟩,hp_pr⟩
     _≤∑p∈(Finset.Icc 2 N).filter Nat.Prime,
           Real.log (p:ℝ)*(∑k∈Finset.Icc 2 K,if p ^k∣n then (1:ℝ) else 0):=by
         refine Finset.sum_le_sum fun p hp=> ?_
         have hp_pr:=(Finset.mem_filter.mp hp).2
         rw[mul_comm]
         refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
         have hfac_le_K:n.factorization p≤ K:=by
           have h2pow:2 ^(n.factorization p)≤ N:=by
             calc 2 ^(n.factorization p)≤ p ^(n.factorization p):=Nat.pow_le_pow_left hp_pr.two_le _
               _≤ n:=Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
               _≤ N:=hn_le
           have hlog:=Nat.le_log_of_pow_le (by norm_num:1< 2) h2pow
           omega
         have hsub_k:Finset.Icc 2 (n.factorization p)⊆(Finset.Icc 2 K).filter (fun k=> p ^k∣n):=by
           intro k hk
           simp only[Finset.mem_Icc,Finset.mem_filter]at hk ⊢
           exact⟨⟨hk.1,hk.2.trans hfac_le_K⟩,(hp_pr.pow_dvd_iff_le_factorization hn_pos.ne').2 hk.2⟩
         rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
         have hcard_le:n.factorization p -1≤ ((Finset.Icc 2 K).filter (fun k=> p ^k∣n)).card:=by
           calc n.factorization p -1=(Finset.Icc 2 (n.factorization p)).card:=by rw[Nat.card_Icc];omega
             _≤ ((Finset.Icc 2 K).filter (fun k=> p ^k∣n)).card:=Finset.card_le_card hsub_k
         exact_mod_cast hcard_le
  calc ‖∑n∈Finset.Icc 1 N,g n*
          ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
            ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖
      ≤∑n∈Finset.Icc 1 N,‖g n*
          ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
            ((n.factorization p -1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖:=norm_sum_le _ _
    _≤∑n∈Finset.Icc 1 N,∑p∈(Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p:ℝ)*(∑k∈Finset.Icc 2 K,if p ^k∣n then (1:ℝ) else 0):=
        Finset.sum_le_sum hpt
    _=∑p∈(Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p:ℝ)*(∑k∈Finset.Icc 2 K,∑n∈Finset.Icc 1 N,if p ^k∣n then (1:ℝ) else 0):=by
        rw[Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _=> ?_
        rw[← Finset.mul_sum,Finset.sum_comm]
    _≤∑p∈(Finset.Icc 2 N).filter Nat.Prime,Real.log (p:ℝ)*(2*u/(p:ℝ) ^2):=by
        refine Finset.sum_le_sum fun p hp=> ?_
        have hp_pr:=(Finset.mem_filter.mp hp).2
        have hp2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
        have hcount:∀k∈Finset.Icc 2 K,
            (∑n∈Finset.Icc 1 N,if p ^k∣n then (1:ℝ) else 0)≤ u/(p:ℝ) ^k:=by
          intro k _
          rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
          have hcard:((Finset.Icc 1 N).filter (fun n=> p ^k∣n)).card≤ N/p ^k:=by
            have hpk_pos:0< p ^k:=pow_pos hp_pr.pos k
            have hbij:((Finset.Icc 1 N).filter (fun n=> p ^k∣n)).card≤ (Finset.Icc 1 (N/p ^k)).card:=by
              refine Finset.card_le_card_of_injOn (fun n=> n/p ^k) ?_ ?_
              · intro n hn
                simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_Icc]at hn ⊢
                exact⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hpk_pos,Nat.div_le_div_right hn.1.2⟩
              · intro n₁ hn₁ n₂ hn₂ heq
                simp only[Finset.mem_coe,Finset.mem_filter]at hn₁ hn₂
                dsimp only at heq
                rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq]
            simpa using hbij
          have hle1:(((Finset.Icc 1 N).filter (fun n=> p ^k∣n)).card:ℝ)≤ ((N/p ^k:ℕ):ℝ):=by
            exact_mod_cast hcard
          have hle2:((N/p ^k:ℕ):ℝ)≤ u/(p:ℝ) ^k:=by
            rw[le_div_iff₀ (by positivity)]
            have h1:((N/p ^k:ℕ):ℝ)*((p ^k:ℕ):ℝ)≤ (N:ℝ):=by
              exact_mod_cast Nat.div_mul_le_self N (p ^k)
            push_cast at h1
            exact h1.trans (Nat.floor_le (by linarith))
          exact hle1.trans hle2
        calc∑k∈Finset.Icc 2 K,∑n∈Finset.Icc 1 N,(if p ^k∣n then (1:ℝ) else 0)
            ≤∑k∈Finset.Icc 2 K,u/(p:ℝ) ^k:=Finset.sum_le_sum hcount
          _=u*∑k∈Finset.Icc 2 K,((1:ℝ)/(p:ℝ)) ^k:=by
              rw[Finset.mul_sum];refine Finset.sum_congr rfl fun k _=> by rw[one_div_pow];ring
          _≤ u*(2/(p:ℝ) ^2):=by
              gcongr
              have hgeom:∑k∈Finset.Icc 2 K,((1:ℝ)/(p:ℝ)) ^k≤ 2/(p:ℝ) ^2:=by
                have hsub:Finset.Icc 2 K⊆(Finset.range (K+1)).image (fun j=> j+2):=by
                  intro k hk
                  simp only[Finset.mem_Icc,Finset.mem_image,Finset.mem_range]at hk ⊢
                  exact⟨k -2,by omega,by omega⟩
                have h1:∑k∈Finset.Icc 2 K,((1:ℝ)/(p:ℝ)) ^k≤
                    ∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^(j+2):=by
                  calc∑k∈Finset.Icc 2 K,((1:ℝ)/(p:ℝ)) ^k
                      ≤∑k∈(Finset.range (K+1)).image (fun j=> j+2),((1:ℝ)/(p:ℝ)) ^k:=
                        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)
                    _=∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^(j+2):=
                        Finset.sum_image (fun _ _ _ _ h=> by omega)
                have h2:∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^(j+2)=
                    ((1:ℝ)/(p:ℝ)) ^2*∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^j:=by
                  rw[Finset.mul_sum];refine Finset.sum_congr rfl fun j _=> by rw[pow_add];ring
                have h3:∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^j≤ 2:=by
                  rw[geom_sum_eq (by
                    intro heq
                    have:(1:ℝ)=(p:ℝ):=by field_simp[(by linarith:(p:ℝ)≠0)]at heq;linarith
                    linarith)]
                  have hpos1:(0:ℝ)< 1 -1/(p:ℝ):=by
                    have:1/(p:ℝ)≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
                    linarith
                  have hnum:((1:ℝ)/(p:ℝ)) ^(K+1) -1=-(1 -((1:ℝ)/(p:ℝ)) ^(K+1)):=by ring
                  have hden:(1:ℝ)/(p:ℝ) -1=-(1 -1/(p:ℝ)):=by ring
                  rw[hnum,hden,neg_div_neg_eq,div_le_iff₀ hpos1]
                  have:0≤ ((1:ℝ)/(p:ℝ)) ^(K+1):=by positivity
                  have:1/(p:ℝ)≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
                  linarith
                calc∑k∈Finset.Icc 2 K,((1:ℝ)/(p:ℝ)) ^k
                    ≤ ((1:ℝ)/(p:ℝ)) ^2*∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^j:=h1.trans h2.le
                  _≤ ((1:ℝ)/(p:ℝ)) ^2*2:=by gcongr
                  _=2/(p:ℝ) ^2:=by rw[one_div_pow];ring
              exact hgeom
          _=2*u/(p:ℝ) ^2:=by ring
    _=2*u*∑p∈(Finset.Icc 2 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) ^2:=by
        rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=> by ring
    _≤ 2*u*∑n∈Finset.Icc 2 N,Real.log (n:ℝ)/(n:ℝ) ^2:=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n:ℕ=> Real.log (n:ℝ)/(n:ℝ) ^2)
            (Finset.filter_subset Nat.Prime (Finset.Icc 2 N)) (fun n hn _=> by
              have:(1:ℝ)≤ (n:ℝ):=by exact_mod_cast (by have:=(Finset.mem_Icc.mp hn).1;omega:1≤ n)
              exact div_nonneg (Real.log_nonneg this) (by positivity)))
          (by positivity)
    _≤ 2*u*4:=by gcongr;exact sum_log_div_sq_le N
    _=8*u:=by ring
end Helpers
set_option maxHeartbeats 800000 in
theorem main:H1 → H2 →
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2:=by
 intro h1 h2
 rcases h1 with⟨C_BT,hC_BT,hBT⟩
 rcases h2 with⟨C_Int,P₀,X₂,hC_Int,hInt⟩
 refine⟨24*C_BT*C_Int+24*C_BT+100,P₀,max X₂ (Real.exp 10000),by positivity,?_⟩
 intro X P₁ Q₁ u hX hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi Y Scond h hh1 hhmul hhbnd C₁ hC₁ hSmooth M₀ hM₀_lt hM₀_min
 have hX_ge_X₂:X₂≤ X:=(le_max_left _ _).trans hX
 have hX_ge_e10000:Real.exp 10000≤ X:=(le_max_right _ _).trans hX
 have hX_pos:0< X:=lt_of_lt_of_le (Real.exp_pos 10000) hX_ge_e10000
 have hlogX_ge:10000≤ Real.log X:=by
  rw[← Real.log_exp 10000];exact Real.log_le_log (Real.exp_pos 10000) hX_ge_e10000
 have hlogX_pos:0< Real.log X:=by linarith
 have hsq_ge:100≤ Real.sqrt (Real.log X):=by
  rw[show(100:ℝ)=Real.sqrt 10000 by norm_num];exact Real.sqrt_le_sqrt hlogX_ge
 have hu_pos:0< u:=by linarith
 have hlogu_ge:5000≤ Real.log u:=by
  have h1:Real.log (X/2)≤ Real.log u:=Real.log_le_log (by linarith) hu_lo
  rw[Real.log_div hX_pos.ne' (by norm_num)]at h1
  have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  linarith
 have hlogu_ge_half:(1/2:ℝ)*Real.log X≤ Real.log u:=by
  have h1:Real.log (X/2)≤ Real.log u:=Real.log_le_log (by linarith) hu_lo
  rw[Real.log_div hX_pos.ne' (by norm_num)]at h1
  have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  linarith
 have hu_ge_e4:Real.exp 4≤ u:=by
  have:=Real.exp_le_exp.2 (show(4:ℝ)≤ Real.log u by linarith)
  rwa[Real.exp_log hu_pos]at this
 have hu_ge2:2≤ u:=by linarith[Real.add_one_le_exp (4:ℝ)]
 set δ:ℝ:=Real.exp (-M₀/2)+1/Real.log X ^(1/16:ℝ) with hδ_def
 have hδ_pos:0< δ:=by positivity
 by_cases hδ_large:1/2≤ δ
 ·
  have htriv:‖∑n∈Finset.Icc 1 ⌊u⌋₊,
    Scond.indicator h n*
     ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
      (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤ u*Real.log u:=by
   calc ‖∑n∈Finset.Icc 1 ⌊u⌋₊,
           Scond.indicator h n*
             ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
               (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖
       ≤∑n∈Finset.Icc 1 ⌊u⌋₊,Real.log u:=by
         refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn=> ?_)
         have hn_pos:0< n:=(Finset.mem_Icc.mp hn).1
         have hn_le:(n:ℝ)≤ u:=(Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hu_pos.le)
         rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun p hp=>
           mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
             exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))]
         have hg1:‖Scond.indicator h n‖≤ 1:=by
           by_cases hmem:n∈Scond
           · rw[Set.indicator_of_mem hmem];exact hhbnd n
           · rw[Set.indicator_of_notMem hmem,norm_zero];norm_num
         have hlog_le:∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
             (n.factorization p:ℝ)*Real.log (p:ℝ)≤ Real.log (n:ℝ):=by
           calc∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
                   (n.factorization p:ℝ)*Real.log (p:ℝ)
               ≤∑p∈n.primeFactors,(n.factorization p:ℝ)*Real.log (p:ℝ):=
                 Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _=>
                   mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                     exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
             _=Real.log (n:ℝ):=by
                 have hprod:(n:ℝ)=∏p∈n.primeFactors,(p:ℝ) ^(n.factorization p):=by
                   conv_lhs=> rw[← Nat.factorization_prod_pow_eq_self hn_pos.ne']
                   rw[Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
                   exact Finset.prod_congr rfl fun p _=> by simp
                 conv_rhs=> rw[hprod]
                 rw[Real.log_prod fun p hp=> by
                   have:=(Nat.prime_of_mem_primeFactors hp).pos;positivity]
                 exact Finset.sum_congr rfl fun p _=> by rw[Real.log_pow]
         have hlog_u:Real.log (n:ℝ)≤ Real.log u:=
           Real.log_le_log (by exact_mod_cast hn_pos) hn_le
         calc ‖Scond.indicator h n‖*∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
                 (n.factorization p:ℝ)*Real.log (p:ℝ)
             ≤ 1*Real.log u:=mul_le_mul hg1 (hlog_le.trans hlog_u)
               (Finset.sum_nonneg fun p hp=> mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                 exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))
               zero_le_one
           _=Real.log u:=one_mul _
     _=(⌊u⌋₊:ℝ)*Real.log u:=by simp
     _≤ u*Real.log u:=mul_le_mul_of_nonneg_right (Nat.floor_le hu_pos.le) (by linarith)
  have hcoeff:1≤ (24*C_BT*C_Int+24*C_BT+100)*C₁*δ:=by
   have h1:2≤ 24*C_BT*C_Int+24*C_BT+100:=by
    linarith[show 0≤ 24*C_BT*C_Int+24*C_BT by positivity]
   have h2:2*1*(1/2:ℝ)≤ (24*C_BT*C_Int+24*C_BT+100)*C₁*δ:=by gcongr
   linarith
  calc ‖∑n∈Finset.Icc 1 ⌊u⌋₊,
          Scond.indicator h n*
            ((∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),
              (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖
      ≤ 1*(u*Real.log u):=by linarith
    _≤ ((24*C_BT*C_Int+24*C_BT+100)*C₁*δ)*(u*Real.log u):=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _=(24*C_BT*C_Int+24*C_BT+100)*C₁*u*Real.log u*δ:=by ring
 ·push_neg at hδ_large
  have hδ_le:δ≤ 1/2:=hδ_large.le
  have hScond_mul:∀p m:ℕ,p.Prime → Y< (p:ℝ) → (p*m∈Scond ↔ m∈Scond):=by
   intro p m hp hpY
   constructor
   ·intro hpm j hj hQjY
    obtain⟨q,hq,hqdvd,hlo,hhi⟩:=hpm j hj hQjY
    have hqp:q≠p:=fun heq=> by subst heq;linarith
    have hqm:q∣m:=(hq.dvd_mul.1 hqdvd).resolve_left fun hqp_dvd=>
     hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqp_dvd)
    exact⟨q,hq,hqm,hlo,hhi⟩
   ·intro hm j hj hQjY
    obtain⟨q,hq,hqm,hlo,hhi⟩:=hm j hj hQjY
    exact⟨q,hq,dvd_mul_of_dvd_right hqm p,hlo,hhi⟩
  have hdecomp:=sum_logRough_decomp u Y hu_ge2 (Real.exp_pos _).le h hhmul hhbnd Scond hScond_mul
  have hp0_le_Y:(2/δ) ^2≤ Y:=by
   have hδ_ge:1/Real.log X ^(1/16:ℝ)≤ δ:=by
    have:0≤ Real.exp (-M₀/2):=(Real.exp_pos _).le
    linarith
   have hinv_le:2/δ≤ 2*Real.log X ^(1/16:ℝ):=by
    rw[div_le_iff₀ hδ_pos]
    have h1:=(div_le_iff₀ (Real.rpow_pos_of_pos hlogX_pos (1/16:ℝ))).1 hδ_ge
    nlinarith
   have hsq_le:(2/δ) ^2≤ 4*Real.log X ^(1/8:ℝ):=by
    have h1:(2/δ) ^2≤ (2*Real.log X ^(1/16:ℝ)) ^2:=
     sq_le_sq' (by linarith[show 0< 2/δ by positivity]) hinv_le
    have h2:(2*Real.log X ^(1/16:ℝ)) ^2=4*Real.log X ^(1/8:ℝ):=by
     have hr:(Real.log X ^(1/16:ℝ)) ^2=Real.log X ^(1/8:ℝ):=by
      rw[sq,← Real.rpow_add hlogX_pos];norm_num
     rw[mul_pow,hr];norm_num
    linarith
   have hrpow_le:Real.log X ^(1/8:ℝ)≤ Real.sqrt (Real.log X):=by
    rw[Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
   have h4sq_le_Y:4*Real.sqrt (Real.log X)≤ Y:=by
    set t:=Real.sqrt (Real.log X)
    have ht_ge:100≤ t:=hsq_ge
    have h1:1+t/2≤ Real.exp (t/2):=by linarith[Real.add_one_le_exp (t/2)]
    have h2:Real.exp t=Real.exp (t/2)*Real.exp (t/2):=by
     rw[← Real.exp_add];congr 1;ring
    have h3:(1+t/2)*(1+t/2)≤ Real.exp t:=by
     rw[h2];exact mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
    nlinarith
   linarith
  have hY_le_ue2:Y≤ u/Real.exp 2:=by
   rw[le_div_iff₀ (Real.exp_pos 2)]
   have hsq_le_logX:Real.sqrt (Real.log X)+2≤ Real.log u:=by
    have hsq_le:Real.sqrt (Real.log X)≤ (1/100:ℝ)*Real.log X:=by
     have h1:Real.sqrt (Real.log X)*Real.sqrt (Real.log X)=Real.log X:=
      Real.mul_self_sqrt hlogX_pos.le
     nlinarith
    linarith
   have hexp:=Real.exp_le_exp.2 hsq_le_logX
   rw[Real.exp_add,Real.exp_log hu_pos]at hexp
   exact hexp
  have hp0_le_ue2:(2/δ) ^2≤ u/Real.exp 2:=hp0_le_Y.trans hY_le_ue2
  set g:ℕ → ℂ:=Scond.indicator h
  have hg_bd:∀n,‖g n‖≤ 1:=fun n=> by
   by_cases hn:n∈Scond
   ·simp only[g,Set.indicator_of_mem hn];exact hhbnd n
   ·simp only[g,Set.indicator_of_notMem hn,norm_zero];norm_num
  have hsub_p:∑p∈(Finset.Icc 1 ⌊u⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ)),
    Real.log (p:ℝ)*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m‖≤
    ∑p∈(Finset.Icc 1 ⌊u⌋₊).filter (fun p=> Nat.Prime p∧(2/δ) ^2< (p:ℝ)),
    Real.log (p:ℝ)*‖∑m∈Finset.Icc 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by
   refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _=>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)) (norm_nonneg _))
   intro p hp
   simp only[Finset.mem_filter]at hp ⊢
   exact⟨hp.1,hp.2.1,lt_of_le_of_lt hp0_le_Y hp.2.2⟩
  have hsm:=sum_primes_gt_p0_le hC_BT hBT g hg_bd hu_ge_e4 hδ_pos hδ_le hp0_le_ue2
  have hInt_u:=hInt X P₁ Q₁ u hX_ge_X₂ hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi h hh1 hhmul hhbnd C₁ hC₁ hSmooth hM₀_lt hM₀_min
  have h1_le_δlogu:1≤ δ*Real.log u:=by
   have hδ_ge:1/Real.log X ^(1/16:ℝ)≤ δ:=by
    have:0≤ Real.exp (-M₀/2):=(Real.exp_pos _).le
    linarith
   have hpow_le:Real.log X ^(1/16:ℝ)≤ Real.log u:=by
    have h1:Real.log X ^(1/16:ℝ)≤ Real.sqrt (Real.log X):=by
     rw[Real.sqrt_eq_rpow]
     exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2:Real.sqrt (Real.log X)≤ (1/100:ℝ)*Real.log X:=by
     have:Real.sqrt (Real.log X)*Real.sqrt (Real.log X)=Real.log X:=Real.mul_self_sqrt hlogX_pos.le
     nlinarith
    linarith
   have hinv:1/Real.log u≤ 1/Real.log X ^(1/16:ℝ):=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) hpow_le
   exact(div_le_iff₀ (by linarith)).1 (hinv.trans hδ_ge)
  have h44u:44*u≤ 44*C₁*u*Real.log u*δ:=by
   have h1:u≤ u*(δ*Real.log u):=by nlinarith
   have h2:u*(δ*Real.log u)≤ C₁*(u*(δ*Real.log u)):=by nlinarith
   nlinarith
  have hterm1:(24*C_BT)*u*(∫ v in Set.Icc (Real.exp 2) u,‖∑n∈Finset.Icc 1 ⌊v⌋₊,g n‖/v ^2)≤
    (24*C_BT*C_Int)*C₁*u*Real.log u*δ:=by
   have:=mul_le_mul_of_nonneg_left hInt_u (by positivity:0≤ (24*C_BT)*u)
   linarith[show(24*C_BT)*u*(C_Int*C₁*Real.log u*δ)=
    (24*C_BT*C_Int)*C₁*u*Real.log u*δ by ring]
  have hterm2:(24*C_BT+8)*δ*u*Real.log u≤ (24*C_BT+8)*C₁*u*Real.log u*δ:=by
   have hpos:0≤ (24*C_BT+8)*u*Real.log u*δ:=by positivity
   have:=mul_le_mul_of_nonneg_right hC₁ hpos
   linarith[show(24*C_BT+8)*δ*u*Real.log u=1*((24*C_BT+8)*u*Real.log u*δ) by ring,
        show C₁*((24*C_BT+8)*u*Real.log u*δ)=(24*C_BT+8)*C₁*u*Real.log u*δ by ring]
  have hrest:0≤ 48*C₁*u*Real.log u*δ:=by positivity
  linarith[hdecomp,hsub_p,hsm,hterm1,hterm2,h44u,hrest]
end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
  rw[show(m:ℝ)+1+1=(m:ℝ)+2 by ring]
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
   ·exact⟨hp,dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) k',(Nat.mul_pos (pow_pos hp.pos _) hk').ne'⟩
   ·exact⟨hq,dvd_mul_of_dvd_right hqdvd _,(Nat.mul_pos (pow_pos hp.pos _) hk').ne'⟩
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
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hm_sf p hpsq))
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
      rw[← neg_div_neg_eq];congr 1<;> ring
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
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hd_sf p (by rw[hd_eq];exact mul_dvd_mul_left p hpd')))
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
    rw[Nat.totient_mul hcop_pa,Nat.totient_prime hp_pr]
    push_cast [Nat.cast_sub hp_pr.one_le];rw[one_div_mul_one_div]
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
   exact_mod_cast this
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
   exact_mod_cast this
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
    have hg1:Nat.gcd (am₁.1*am₁.2) d=am₁.1:=by
     have hcop:Nat.Coprime am₁.2 d:=ham₁.2.2.2
     rw[hcop.gcd_mul_right_cancel,Nat.gcd_eq_left ham₁.1.1]
    have hg2:Nat.gcd (am₂.1*am₂.2) d=am₂.1:=by
     have hcop:Nat.Coprime am₂.2 d:=ham₂.2.2.2
     rw[hcop.gcd_mul_right_cancel,Nat.gcd_eq_left ham₂.1.1]
    have ha_eq:am₁.1=am₂.1:=by rw[← hg1,← hg2];exact congrArg (fun t=> Nat.gcd t d) heq
    have ha_pos:0< am₁.1:=Nat.pos_of_dvd_of_pos ham₁.1.1 hd.1.1
    have hm_eq:am₁.2=am₂.2:=by
     dsimp only[f]at heq
     exact Nat.eq_of_mul_eq_mul_left ha_pos (ha_eq▸heq)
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
  rw[mul_assoc,abs_div,abs_mul,abs_of_nonneg hnn,abs_of_pos hG_pos,div_le_one hG_pos]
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
      hle_zr,hkm.1.2.2.mul_left hcop_mr⟩,dvd_mul_right km.1 km.2,
      (Nat.mul_pos hkm.1.1.1.1 hkm.2.1.1.1).ne'⟩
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
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1:=by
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
 rw[f0_fourier];push_cast;ring
private lemma cauchy_integral(x:ℝ):
  ∫ t:ℝ,Complex.exp (↑(t*x)*I)*((1+t ^2:ℝ):ℂ)⁻¹=Real.pi*Real.exp (-|x|):=by
 have hinv:=congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
 rw[Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]at hinv
 simp only[f0_fourier,smul_eq_mul]at hinv
 set G:ℝ → ℂ:=fun t=> Complex.exp (↑(t*x)*I)*((1+t ^2:ℝ):ℂ)⁻¹ with hG
 have hsub:(fun v:ℝ=> Complex.exp (↑(-2*Real.pi*v*-x)*I)*
   ((2/(1+(2*Real.pi*v) ^2):ℝ):ℂ))=fun v=> 2*G (2*Real.pi*v):=by
  funext v;simp only[hG];push_cast;ring_nf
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
  have h1:((∫ t:ℝ,Real.exp (-|t|):ℝ):ℂ)=2:=by
   exact(integral_ofReal (𝕜:=ℂ)).symm.trans h
  exact_mod_cast h1
 have hsub:=Measure.integral_comp_mul_left (fun u:ℝ=> Real.exp (-|u|)) (2*Real.pi*R)
 have hsimp:(fun t:ℝ=> Real.exp (-|(2*Real.pi*R)*t|))=
   fun t:ℝ=> Real.exp (-(2*Real.pi*R*|t|)):=by
  funext t;rw[abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R)]
 rw[hsimp,h0,smul_eq_mul,abs_of_pos (inv_pos.2 (by positivity:(0:ℝ)< 2*Real.pi*R))]at hsub
 rw[integral_const_mul,hsub]
 field_simp[hR.ne',Real.pi_pos.ne']
set_option maxHeartbeats 800000 in
private lemma plancherel_upper(φ:ℝ → ℂ) (hφ1:Integrable φ)
  (hφ2:Integrable (fun u:ℝ=> ‖φ u‖ ^2)):
  Integrable (fun w:ℝ=> ‖𝓕 φ w‖ ^2)∧∫ w:ℝ,‖𝓕 φ w‖ ^2≤ ∫ u:ℝ,‖φ u‖ ^2:=by
 have hF_cont:Continuous (𝓕 φ):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hφ1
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
    hφ1.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ1)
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
   have hco:((∫ w:ℝ,(1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ)=
     ∫ w:ℝ,(((1+(w/R) ^2)⁻¹*‖𝓕 φ w‖ ^2:ℝ):ℂ):=(integral_ofReal (𝕜:=ℂ)).symm
   rw[hco]
   refine integral_congr_ae (Filter.Eventually.of_forall fun w=> ?_)
   have hsq:((‖𝓕 φ w‖ ^2:ℝ):ℂ)=𝓕 φ w*starRingEnd ℂ (𝓕 φ w):=by
    rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
   dsimp only
   rw[Complex.ofReal_mul,hsq,integral_const_mul]
   congr 1
   rw[Real.fourier_real_eq_integral_exp_smul]
   have hconj:starRingEnd ℂ (∫ v:ℝ,Complex.exp (↑(-2*Real.pi*v*w)*I)• φ v)=
     ∫ v:ℝ,Complex.exp (↑(2*Real.pi*v*w)*I)*starRingEnd ℂ (φ v):=by
    rw[← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v=> ?_)
    dsimp only
    rw[smul_eq_mul,map_mul,← Complex.exp_conj]
    congr 1;congr 1;push_cast;simp[Complex.conj_ofReal,map_ofNat]
   rw[hconj,← integral_prod_mul]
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
   have hpull:(fun w:ℝ=> (((1+(w/R) ^2)⁻¹:ℝ):ℂ)*
     (Complex.exp (↑(2*Real.pi*w*(uv.2 -uv.1))*I)*(φ uv.1*starRingEnd ℂ (φ uv.2))))=
     fun w=> (Complex.exp (↑(w*(2*Real.pi*(uv.2 -uv.1)))*I)*((1+(w/R) ^2:ℝ):ℂ)⁻¹)*
      (φ uv.1*starRingEnd ℂ (φ uv.2)):=by
    funext w
    have heq:(↑(2*Real.pi*w*(uv.2 -uv.1)):ℂ)*I=↑(w*(2*Real.pi*(uv.2 -uv.1)))*I:=by
     push_cast;ring
    rw[heq];push_cast;ring
   dsimp only
   rw[hpull,integral_mul_const,cauchy_integral_scaled R (2*Real.pi*(uv.2 -uv.1)) hR]
   rw[abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi)]
   push_cast;ring_nf
  rw[hrhs_eval]at hlhs_eq
  have hK_shift:∀u:ℝ,∫ v:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|))=1:=fun u=> by
   rw[integral_sub_right_eq_self (fun t=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) u]
   exact integral_exp_neg_abs_kernel R hR
  have hpart1_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2)):=by
   have hm_prod:AEStronglyMeasurable (fun uv:ℝ×ℝ=>
     (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2))
     ((volume:Measure ℝ).prod (volume:Measure ℝ)):=
    Measure.volume_eq_prod (α:=ℝ) (β:=ℝ)▸
     ((by fun_prop:Continuous fun uv:ℝ×ℝ=>
      R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|))).aestronglyMeasurable.mul
      (hφ2.div_const 2).aestronglyMeasurable.comp_fst)
   rw[Measure.volume_eq_prod,integrable_prod_iff hm_prod]
   refine⟨Filter.Eventually.of_forall fun u=> ?_,?_⟩
   ·dsimp only;exact(hKexp_int.comp_sub_right u).mul_const _
   ·have heq:(fun u:ℝ=> ∫ v:ℝ,‖(R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2)‖)=
      fun u=> ‖φ u‖ ^2/2:=by
     funext u
     have hnn:∀v,‖(R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2)‖=
       (R*Real.pi*Real.exp (-(2*Real.pi*R*|v -u|)))*(‖φ u‖ ^2/2):=fun v=>
      Real.norm_of_nonneg (by positivity)
     simp_rw[hnn,integral_mul_const,hK_shift u,one_mul]
    rw[heq];exact hφ2.div_const 2
  have hpart2_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.2‖ ^2/2)):=by
   have h:=(Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.2 hpart1_int
   refine h.congr (Filter.Eventually.of_forall fun uv=> ?_)
   simp[abs_sub_comm]
  have hdom_int:Integrable (fun uv:ℝ×ℝ=>
    (R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*((‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2)):=by
   refine(hpart1_int.add hpart2_int).congr (Filter.Eventually.of_forall fun uv=> ?_)
   simp only[Pi.add_apply];ring
  have hprod_int:Integrable (fun uv:ℝ×ℝ=>
    ‖((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)*
     (φ uv.1*starRingEnd ℂ (φ uv.2))‖):=by
   refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun uv=> ?_)
   ·exact(((by fun_prop:Continuous fun uv:ℝ×ℝ=>
     ((R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)):ℝ):ℂ)).aestronglyMeasurable.mul
     (hφ1.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ1)).aestronglyMeasurable).norm)
   ·rw[Real.norm_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_conj]
    have hamgm:‖φ uv.1‖*‖φ uv.2‖≤ (‖φ uv.1‖ ^2+‖φ uv.2‖ ^2)/2:=by
     nlinarith[sq_nonneg (‖φ uv.1‖ -‖φ uv.2‖)]
    exact mul_le_mul_of_nonneg_left hamgm (by positivity)
  have hpart1_val:∫ uv:ℝ×ℝ,(R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.1‖ ^2/2)=
    (∫ u:ℝ,‖φ u‖ ^2)/2:=by
   rw[Measure.volume_eq_prod,integral_prod _ (Measure.volume_eq_prod (α:=ℝ) (β:=ℝ)▸hpart1_int)]
   simp_rw[integral_mul_const,hK_shift,one_mul,integral_div]
  have hpart2_val:∫ uv:ℝ×ℝ,(R*Real.pi*Real.exp (-(2*Real.pi*R*|uv.2 -uv.1|)))*(‖φ uv.2‖ ^2/2)=
    (∫ u:ℝ,‖φ u‖ ^2)/2:=by
   rw[Measure.volume_eq_prod,integral_prod_symm _ (Measure.volume_eq_prod (α:=ℝ) (β:=ℝ)▸hpart2_int)]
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
   ENNReal.measurable_ofReal.comp ((Continuous.inv₀ (by fun_prop) (fun w=> by positivity)).measurable.mul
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
   have h1:∫⁻ w:ℝ,Filter.liminf (fun n=> g n w) Filter.atTop≤ Filter.liminf (fun n=> ∫⁻ w:ℝ,g n w) Filter.atTop:=
    lintegral_liminf_le hmeas
   have heq:(fun w=> Filter.liminf (fun n=> g n w) Filter.atTop)=fun w=> ENNReal.ofReal (‖𝓕 φ w‖ ^2):=by
    funext w;exact(hlim w).liminf_eq
   rwa[heq]at h1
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
   ·exact((Continuous.inv₀ (by fun_prop) (fun w=> by positivity)).mul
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
 have hF_cont:Continuous (𝓕 φ):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hφ1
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
   have hK_cont_p:Continuous (fun p:ℝ×ℝ=>
     Complex.exp (↑(2*Real.pi*p.1*(u -p.2))*I)*(((1+(p.1/R) ^2)⁻¹:ℝ):ℂ)):=
    Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) (fun p=> by positivity)))
   refine(hK_int.ofReal.mul_prod hφ1).norm.mono' ?_ (Filter.Eventually.of_forall fun p=> ?_)
   ·exact hK_cont_p.aestronglyMeasurable.mul hφ1.aestronglyMeasurable.comp_snd
   ·exact le_of_eq (by rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← norm_mul];rfl)
  have h1:∫ w:ℝ,Complex.exp (↑(-2*Real.pi*w*-u)*I)• ψ n w=
    ∫ w:ℝ,∫ v:ℝ,Complex.exp (↑(2*Real.pi*w*(u -v))*I)*(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v:=by
   refine integral_congr_ae (Filter.Eventually.of_forall fun w=> ?_)
   simp only[ψ,smul_eq_mul,Real.fourier_real_eq_integral_exp_smul]
   rw[← integral_const_mul,← integral_const_mul]
   refine integral_congr_ae (Filter.Eventually.of_forall fun v=> ?_)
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
  have hpull:(fun w:ℝ=> Complex.exp (↑(2*Real.pi*w*(u -v))*I)*(((1+(w/R) ^2)⁻¹:ℝ):ℂ)*φ v)=
    fun w=> (Complex.exp (↑(w*(2*Real.pi*(u -v)))*I)*((1+(w/R) ^2:ℝ):ℂ)⁻¹)*φ v:=by
   funext w;push_cast;ring_nf
  dsimp only
  rw[hpull,integral_mul_const,cauchy_integral_scaled R (2*Real.pi*(u -v)) hR,
    abs_mul,abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi)]
  simp only[R];push_cast;ring_nf
 have hconv_lim:∀u:ℝ,ContinuousAt φ u → Filter.Tendsto (fun n:ℕ=> conv n u) Filter.atTop (nhds (φ u)):=by
  intro u hu
  rw[Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.continuousAt_iff.1 hu (ε/2) (by linarith) with⟨δ,hδ_pos,hδ⟩
  obtain⟨N,hN⟩:=exists_nat_gt (Real.log (4*(M+1)/ε)/(2*Real.pi*δ))
  refine⟨N,fun n hn=> ?_⟩
  set R:ℝ:=(n:ℝ)+1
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
    have hco:(∫ v:ℝ,((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ))=
      ((∫ v:ℝ,R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ):=integral_ofReal (𝕜:=ℂ)
    rw[integral_const_mul,hco,hK_one,Complex.ofReal_one,mul_one]
   have hint1:Integrable (fun v:ℝ=> φ v*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)):=by
    refine(hK_int.const_mul M).mono' ?_ (Filter.Eventually.of_forall fun v=> ?_)
    ·exact hφ1.aestronglyMeasurable.mul hK_int.ofReal.aestronglyMeasurable
    ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
     exact mul_le_mul_of_nonneg_right (hM v) (by positivity)
   have hint2:Integrable (fun v:ℝ=> φ u*((R*Real.pi*Real.exp (-(2*Real.pi*R*|u -v|)):ℝ):ℂ)):=
    hK_int.ofReal.const_mul (φ u)
   conv_lhs=> rw[h1]
   simp only[conv]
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
              have hsub_eq:=hmeas.setIntegral_preimage_emb (measurableEmbedding_subRight u)
                (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) {t:ℝ | δ≤ |t|}
              rw[hset]at hsub_eq
              rw[← hsub_eq]
              exact setIntegral_congr_fun hSin_meas.compl fun v _=> by rw[abs_sub_comm]
            rw[hcomp]
            have hunion:{t:ℝ | δ≤ |t|}=Iic (-δ)∪Ici δ:=by
              ext t;simp only[Set.mem_setOf_eq,Set.mem_union,Set.mem_Iic,Set.mem_Ici,le_abs,le_neg];tauto
            have hdisj:Disjoint (Iic (-δ)) (Ici δ):=by
              rw[Set.disjoint_left];intro t h1 h2;linarith[mem_Iic.1 h1,mem_Ici.1 h2]
            have hK0_int:Integrable (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))):=by
              have h:=f0_integrable.norm.comp_mul_left' (by positivity:(2*Real.pi*R)≠0)
              refine(h.const_mul (R*Real.pi)).congr (Filter.Eventually.of_forall fun t=> ?_)
              simp only[f0,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,abs_mul,
                abs_of_pos (by positivity:(0:ℝ)< 2*Real.pi*R)]
            rw[hunion,setIntegral_union hdisj measurableSet_Ici hK0_int.integrableOn hK0_int.integrableOn]
            have hIci:∫ t in Ici δ,R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                (1/2)*Real.exp (-(2*Real.pi*R*δ)):=by
              rw[setIntegral_congr_fun measurableSet_Ici (fun t ht=> by
                rw[abs_of_pos (lt_of_lt_of_le hδ_pos ht)]),
                integral_const_mul,integral_Ici_eq_integral_Ioi]
              have h1:=integral_exp_mul_Ioi (a:=-(2*Real.pi*R)) (neg_lt_zero.2 (by positivity)) δ
              have hrew:(fun t:ℝ=> Real.exp (-(2*Real.pi*R*t)))=fun t=> Real.exp (-(2*Real.pi*R)*t):=by
                funext t;ring_nf
              rw[hrew,h1]
              field_simp[hR.ne',Real.pi_pos.ne']
            have hIic:∫ t in Iic (-δ),R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                (1/2)*Real.exp (-(2*Real.pi*R*δ)):=by
              have hneg:∫ t in Iic (-δ),R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))=
                  ∫ t in Ici δ,R*Real.pi*Real.exp (-(2*Real.pi*R*|t|)):=by
                have hmp:=Measure.measurePreserving_neg (volume:Measure ℝ)
                have hpre:Neg.neg ⁻¹' (Ici δ)=Iic (-δ):=by ext t;simp[le_neg]
                have hsub_eq:=hmp.setIntegral_preimage_emb measurableEmbedding_neg
                  (fun t:ℝ=> R*Real.pi*Real.exp (-(2*Real.pi*R*|t|))) (Ici δ)
                rw[hpre]at hsub_eq
                rw[← hsub_eq]
                exact setIntegral_congr_fun measurableSet_Iic fun t _=> by simp[abs_neg]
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
          have hN_le:(N:ℝ)≤ R:=by
            have:(N:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
            linarith
          have h2:=(div_lt_iff₀ (by positivity:0< 2*Real.pi*δ)).1 hN
          have h3:(N:ℝ)*(2*Real.pi*δ)≤ R*(2*Real.pi*δ):=
            mul_le_mul_of_nonneg_right hN_le (by positivity)
          linarith[show R*(2*Real.pi*δ)=2*Real.pi*R*δ by ring]
        have h2:4*(M+1)/ε< Real.exp (2*Real.pi*R*δ):=by
          have:=Real.exp_lt_exp.2 h1
          rwa[Real.exp_log (by positivity)]at this
        have h3:(2*(M+1))*Real.exp (-(2*Real.pi*R*δ))< ε/2:=by
          rw[Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
          have h4:=(div_lt_iff₀ hε).1 h2
          linarith
        linarith
 have hlint:∫⁻ u:ℝ,ENNReal.ofReal (‖φ u‖ ^2)≤ ENNReal.ofReal (∫ w:ℝ,‖𝓕 φ w‖ ^2):=by
  have hfatou:∫⁻ u:ℝ,ENNReal.ofReal (‖φ u‖ ^2)≤
    Filter.liminf (fun n:ℕ=> ∫⁻ u:ℝ,ENNReal.ofReal (‖conv n u‖ ^2)) Filter.atTop:=by
   have hmeas:∀n:ℕ,Measurable (fun u:ℝ=> ENNReal.ofReal (‖conv n u‖ ^2)):=fun n=> by
    have hψ1:Integrable (ψ n):=by
     set R:ℝ:=(n:ℝ)+1
     have hK:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
      have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (by positivity:R≠0))
      exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
     have hK_cont:Continuous fun w:ℝ=> (((1+(w/R) ^2)⁻¹:ℝ):ℂ):=
      Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) (fun w=> by positivity))
     refine(hK.mul_const (∫ u:ℝ,‖φ u‖)).mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
     ·exact(hK_cont.mul hF_cont).aestronglyMeasurable
     ·simp only[ψ,R,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/((n:ℝ)+1)) ^2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hF_bd w) (by positivity)
    have hcont:Continuous (conv n):=by
     have:conv n=fun u=> 𝓕 (ψ n) (-u):=funext (hconv_eq n)
     rw[this]
     exact(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hψ1).comp continuous_neg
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
  set R:ℝ:=(n:ℝ)+1
  have hR:0< R:=by positivity
  have hK:Integrable (fun w:ℝ=> (1+(w/R) ^2)⁻¹):=by
   have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hR.ne')
   exact h.congr (Filter.Eventually.of_forall fun w=> by simp[div_eq_inv_mul])
  have hK_cont:Continuous fun w:ℝ=> (((1+(w/R) ^2)⁻¹:ℝ):ℂ):=
   Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) (fun w=> by positivity))
  have hψ1:Integrable (ψ n):=by
   refine(hK.mul_const (∫ u:ℝ,‖φ u‖)).mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
   ·exact(hK_cont.mul hF_cont).aestronglyMeasurable
   ·simp only[ψ,R,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/((n:ℝ)+1)) ^2)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hF_bd w) (by positivity)
  have hψ2:Integrable (fun w:ℝ=> ‖ψ n w‖ ^2):=by
   refine hF_int.mono' ?_ (Filter.Eventually.of_forall fun w=> ?_)
   ·exact((hK_cont.mul hF_cont).norm.pow 2).aestronglyMeasurable
   ·rw[Real.norm_of_nonneg (sq_nonneg _)]
    simp only[ψ,R,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/((n:ℝ)+1)) ^2)⁻¹)]
    have h1:(1+(w/((n:ℝ)+1)) ^2)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith[sq_nonneg (w/((n:ℝ)+1))])
    calc((1+(w/((n:ℝ)+1)) ^2)⁻¹*‖𝓕 φ w‖) ^2≤ (1*‖𝓕 φ w‖) ^2:=by gcongr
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
   rw[heq,integral_neg_eq_self (fun u:ℝ=> ‖𝓕 (ψ n) u‖ ^2)]
  rw[hneg]
  refine hup.2.trans (integral_mono hψ2 hF_int fun w=> ?_)
  simp only[ψ,R,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤ (1+(w/((n:ℝ)+1)) ^2)⁻¹)]
  have h1:(1+(w/((n:ℝ)+1)) ^2)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith[sq_nonneg (w/((n:ℝ)+1))])
  calc((1+(w/((n:ℝ)+1)) ^2)⁻¹*‖𝓕 φ w‖) ^2≤ (1*‖𝓕 φ w‖) ^2:=by gcongr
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
  have:1 -1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1 -Real.exp (-α))≤ 1/(α/(1+α)):=one_div_le_one_div_of_le (by positivity) h1sub
   _=1+1/α:=by field_simp;ring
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
  congr 1;ext n;simp only[S_lo,S_mid,S_hi,Finset.mem_union,Finset.mem_filter]
  constructor
  ·intro h
   by_cases h1:2*n< m
   ·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·by_cases h2:n≤ 2*m
    ·exact Or.inl (Or.inr ⟨h,by omega,h2⟩)
    ·exact Or.inr ⟨h,by omega⟩
  ·rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩)<;> exact h
 rw[hsplit]
 have hmid:∑n∈S_mid,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))≤
   2*(1+(m:ℝ)/T):=by
  calc∑n∈S_mid,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑n∈S_mid,Real.exp (-((T/(m:ℝ))*|(n:ℝ) -(m:ℝ)|)):=by
        refine Finset.sum_le_sum fun n hn=> Real.exp_le_exp.2 ?_
        simp only[S_mid,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast (by omega:0< n)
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
   have h1:1+2*T*Real.log 2≤ Real.exp (2*T*Real.log 2):=by
    linarith[Real.add_one_le_exp (2*T*Real.log 2)]
   have h2:1+T/2≤ Real.exp (T*Real.log 2):=by
    have:=Real.add_one_le_exp (T*Real.log 2);nlinarith
   have hsq:Real.exp (2*T*Real.log 2)=(Real.exp (T*Real.log 2)) ^2:=by
    rw[sq,← Real.exp_add];congr 1;ring
   have hsq_le:(1+T/2) ^2≤ (Real.exp (T*Real.log 2)) ^2:=
    pow_le_pow_left₀ (by linarith) h2 2
   rw[hsq];nlinarith[sq_nonneg (T -2)]
  calc∑n∈S_lo,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑_n∈S_lo,(1/(2*T)):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        simp only[S_lo,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast (by omega:0< n)
        have h2n_le:2*(n:ℝ)≤ (m:ℝ):=by exact_mod_cast hn.2.le
        have hlog_ge:Real.log 2≤ |Real.log (n:ℝ) -Real.log (m:ℝ)|:=by
          have hn_le_m:(n:ℝ)≤ (m:ℝ):=by linarith
          rw[abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hn_pos hn_le_m)),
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
   have h1:1+2*(T -1)*Real.log 2≤ Real.exp (2*(T -1)*Real.log 2):=by
    linarith[Real.add_one_le_exp (2*(T -1)*Real.log 2)]
   nlinarith
  calc∑n∈S_hi,Real.exp (-(2*T*|Real.log (n:ℝ) -Real.log (m:ℝ)|))
      ≤∑n∈S_hi,(1/T)*((m:ℝ) ^2*(1/((n -1:ℕ):ℝ) -1/(n:ℝ))):=by
        refine Finset.sum_le_sum fun n hn=> ?_
        simp only[S_hi,Finset.mem_filter,Finset.mem_Icc]at hn
        have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast (by omega:0< n)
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
              rw[Real.log_pow];ring,Real.exp_log (by positivity),div_pow,inv_div]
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
        have h2m:((2*m:ℕ):ℝ)=2*(m:ℝ):=by push_cast;rfl
        have hnn_max:0≤ 1/((max N (2*m+1):ℕ):ℝ):=by positivity
        rw[h2m];linarith
    _=(m:ℝ)/(2*T):=by field_simp[hm_pos.ne',(by linarith:T≠0)]
    _≤ (m:ℝ)/T:=by
        have:0≤ (m:ℝ)/T:=by positivity
        linarith[show(m:ℝ)/(2*T)=((m:ℝ)/T)/2 by ring]
 have hsum_id:2*(1+(m:ℝ)/T)+(m:ℝ)/T+(m:ℝ)/T=2+4*(m:ℝ)/T:=by ring
 linarith[hmid,hlo,hhi,hsum_id]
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
  rw[← hpre,← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft t₀),hpre]
  refine setIntegral_congr_fun measurableSet_Icc fun t _=> ?_
  congr 2;refine Finset.sum_congr rfl fun n _=> ?_
  simp only[a',mul_assoc,← Complex.exp_add]
  congr 2;push_cast;ring
 rw[hshift]
 set P:ℝ → ℂ:=fun t=>∑n∈Finset.Icc 1 N,a' n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I)
 have hP_cont:Continuous P:=
  continuous_finset_sum (Finset.Icc 1 N) fun n _=> continuous_const.mul (by fun_prop)
 have hP_bd:∃M:ℝ,∀t:ℝ,‖P t‖ ^2≤ M:=by
  refine⟨(∑n∈Finset.Icc 1 N,‖a' n‖) ^2,fun t=> ?_⟩
  have h1:‖P t‖≤∑n∈Finset.Icc 1 N,‖a' n‖:=by
   refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_)
   rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact sq_le_sq' (by linarith[norm_nonneg (P t),Finset.sum_nonneg (s:=Finset.Icc 1 N) (fun n _=> norm_nonneg (a' n))]) h1
 have hK_int:Integrable (fun t:ℝ=> (1+(t/(2*T)) ^2)⁻¹):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (by positivity:2*T≠0))
  exact h.congr (Filter.Eventually.of_forall fun t=> by simp[div_eq_inv_mul])
 have hKP_int:Integrable (fun t:ℝ=> (1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2):=by
  rcases hP_bd with⟨M,hM⟩
  refine(hK_int.mul_const M).mono' ?_ (Filter.Eventually.of_forall fun t=> ?_)
  ·exact((Continuous.inv₀ (by fun_prop) (fun t=> by positivity)).mul (hP_cont.norm.pow 2)).aestronglyMeasurable
  ·rw[Real.norm_of_nonneg (by positivity)]
   exact mul_le_mul_of_nonneg_left (hM t) (by positivity)
 have hmaj:∫ t in Set.Icc (-T) T,‖P t‖ ^2≤ (5/4:ℝ)*∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:=by
  rw[← integral_const_mul]
  calc ∫ t in Set.Icc (-T) T,‖P t‖ ^2
      ≤ ∫ t in Set.Icc (-T) T,(5/4:ℝ)*((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2):=by
        refine setIntegral_mono_on (hP_cont.norm.pow 2).integrableOn_Icc (hKP_int.const_mul _).integrableOn measurableSet_Icc fun t ht=> ?_
        have htsq:(t/(2*T)) ^2≤ 1/4:=by
          have hab:|t| ≤ T:=abs_le.2 ht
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
  have hco:((∫ t:ℝ,(1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ)=
    ∫ t:ℝ,(((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ):=(integral_ofReal (𝕜:=ℂ)).symm
  rw[hco]
  have hrew:(fun t:ℝ=> (((1+(t/(2*T)) ^2)⁻¹*‖P t‖ ^2:ℝ):ℂ))=
    fun t=>∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
     (a' m*starRingEnd ℂ (a' n))*
      (Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)*((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹):=by
   funext t
   have hsq:((‖P t‖ ^2:ℝ):ℂ)=P t*starRingEnd ℂ (P t):=by
    rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
   rw[Complex.ofReal_mul,hsq]
   simp only[P,map_sum]
   rw[Finset.sum_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun m _=> ?_
   rw[Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun n _=> ?_
   rw[map_mul,← Complex.exp_conj]
   have hconj:starRingEnd ℂ (↑(-(t*Real.log (n:ℝ)))*I)=↑(t*Real.log (n:ℝ))*I:=by
    simp only[map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg,map_neg,neg_neg]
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
   ·exact(Continuous.mul continuous_const (Continuous.mul (by fun_prop)
     (Continuous.inv₀ (Complex.continuous_ofReal.comp (by fun_prop))
      (fun t=> Complex.ofReal_ne_zero.2 (by positivity:(0:ℝ)< 1+(t/(2*T)) ^2).ne')))).aestronglyMeasurable
   ·have h1:‖Complex.exp (↑(t*(Real.log (n:ℝ) -Real.log (m:ℝ)))*I)*((1+(t/(2*T)) ^2:ℝ):ℂ)⁻¹‖=
      (1+(t/(2*T)) ^2)⁻¹:=by
     rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_inv,
       Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw[norm_mul,h1]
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
        simp only[norm_mul,Complex.norm_conj,Complex.norm_real,
          Real.norm_of_nonneg (by positivity:0≤ 2*T),
          Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_rfl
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
       rw[ha'_norm m];field_simp[hT_pos.ne'];ring
   _≤ 80*∑m∈Finset.Icc 1 N,(T+(m:ℝ))*‖a m‖ ^2:=by
       rw[Finset.mul_sum,Finset.mul_sum]
       refine Finset.sum_le_sum fun m _=> ?_
       have h1:(5/2*Real.pi)*(2*T+4*(m:ℝ))≤ 80*(T+(m:ℝ)):=by
         have:0≤ (m:ℝ):=Nat.cast_nonneg m
         nlinarith[Real.pi_pos,hpi_le]
       rw[← mul_assoc,← mul_assoc]
       exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a m‖)
private lemma poisson_dirichlet_bound
  (α T B:ℝ) (hα:0< α) (hT_pos:0< T) (hB:0≤ B)
  (a:ℕ → ℂ) (ha0:a 0=0)
  (hsum:Summable (fun n:ℕ=> ‖a n‖/(n:ℝ)))
  (y:ℝ)
  (hbd:∀u:ℝ,|u -y| ≤ T/2 →
   ‖∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*u))‖≤ B):
  ‖∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+α+Complex.I*y))‖≤
   B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
 have hpi_pos:0< Real.pi:=Real.pi_pos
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
     field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)]
    rw[h1'];push_cast;ring
   dsimp only
   rw[hcp,hker];ring
  rw[hlhs,hrhs_eq,h1]
  have hpi_ne:(Real.pi:ℂ)≠0:=by exact_mod_cast hpi_pos.ne'
  have hα_ne:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
  field_simp[hpi_ne,hα_ne]
 have hK_int:Integrable (fun ξ:ℝ=> α/(α ^2+ξ ^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  refine(h.const_mul (α⁻¹)).congr (Filter.Eventually.of_forall fun ξ=> ?_)
  have:α⁻¹*(1+(α⁻¹*ξ) ^2)⁻¹=α/(α ^2+ξ ^2):=by
   field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)]
  exact this
 have hK_val:∫ ξ:ℝ,α/(α ^2+ξ ^2)=Real.pi:=by
  have h1:=cauchy_integral_scaled α 0 hα
  simp only[mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,abs_zero,
   Real.exp_zero,Complex.ofReal_one,mul_one]at h1
  have h2:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=(α:ℂ)⁻¹*∫ ξ:ℝ,((1+(ξ/α) ^2:ℝ):ℂ)⁻¹:=by
   have hco:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=
     ∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ):=(integral_ofReal (𝕜:=ℂ)).symm
   rw[hco,← integral_const_mul]
   refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
   have:α/(α ^2+ξ ^2)=α⁻¹*(1+(ξ/α) ^2)⁻¹:=by
    field_simp[hα.ne',(by positivity:α ^2+ξ ^2≠0)]
   dsimp only
   rw[this];push_cast;ring
  rw[h1]at h2
  have hα_ne:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
  have h3:((∫ ξ:ℝ,α/(α ^2+ξ ^2):ℝ):ℂ)=(Real.pi:ℂ):=by
   rw[h2];simp only[neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one];field_simp[hα_ne]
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
     rw[← mul_assoc (a n),← mul_assoc,mul_comm (a n*_) (Real.pi:ℂ)⁻¹,mul_assoc,← integral_const_mul]
     congr 1;refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=> ?_)
     dsimp only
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
   exact tsum_mul_left
  ·intro n
   by_cases hn:n=0
   ·subst hn;simp[ha0];exact aestronglyMeasurable_const
   ·have hn1:1≤ n:=by omega
    have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast (by omega:0< n)
    have hcont:Continuous (fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*
      (a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))):=by
     have hc2:Continuous (fun ξ:ℝ=> ((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))):=by
      have heq:(fun ξ:ℝ=> ((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ))))=
        fun ξ:ℝ=> Complex.exp (Complex.log ((n:ℝ):ℂ)*(-(1+Complex.I*((y:ℂ)+(ξ:ℂ))))):=by
       funext ξ;exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne') _
      rw[heq];fun_prop
     exact((Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun ξ=> by positivity))).mul (continuous_const.mul hc2))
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
        ← Complex.ofReal_add,hcpow_norm n hn1 (y+ξ)]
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
   ·rw[norm_mul,hcpow_norm n (by omega),mul_one_div]
  ·by_cases hn:n=0
   ·subst hn;simp[ha0]
   ·rw[norm_mul,hcpow_norm n (by omega),mul_one_div]
 have hF1_int:Integrable (fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)):=by
  have hcont_F1:Continuous F1:=by
   refine continuous_tsum (fun n=> ?_) hsum fun n u=> ?_
   ·by_cases hn:n=0
    ·subst hn;simp[ha0];exact continuous_const
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by exact_mod_cast (by omega:0< n)
     have heq:(fun u:ℝ=> a n*((n:ℝ):ℂ) ^(-(1+Complex.I*u)))=
       fun u:ℝ=> a n*Complex.exp (Complex.log ((n:ℝ):ℂ)*(-(1+Complex.I*(u:ℂ)))):=by
      funext u;rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne')]
     rw[heq];fun_prop
   ·by_cases hn:n=0
    ·subst hn;simp[ha0]
    ·rw[norm_mul,hcpow_norm n (by omega),mul_one_div]
  refine(hK_int.mul_const (∑' n:ℕ,‖a n‖/(n:ℝ))).mono' ?_ (Filter.Eventually.of_forall fun ξ=> ?_)
  ·exact((Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun ξ=> by positivity))).mul
    (hcont_F1.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   exact mul_le_mul_of_nonneg_left (hF1_bd_all (y+ξ)) (by positivity)
 set S_in:=Set.Icc (-(T/2)) (T/2)
 have hSin_meas:MeasurableSet S_in:=measurableSet_Icc
 have hsplit_int:∫ ξ:ℝ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)=
   (∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ))+
   (∫ ξ in S_inᶜ,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)):=
  (integral_add_compl hSin_meas hF1_int).symm
 have hF1_eq:(fun ξ:ℝ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*
    (∑' n:ℕ,a n*((n:ℝ):ℂ) ^(-(1+Complex.I*(y+ξ)))))=
   fun ξ=> ((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ):=by
  funext ξ;simp only[F1,Complex.ofReal_add]
 rw[hF1_eq,hsplit_int]
 have hin_le:‖∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖≤ Real.pi*B:=by
  calc ‖∫ ξ in S_in,((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖
      ≤ ∫ ξ in S_in,‖((α/(α ^2+ξ ^2):ℝ):ℂ)*F1 (y+ξ)‖:=norm_integral_le_integral_norm _
    _≤ ∫ ξ in S_in,(α/(α ^2+ξ ^2))*B:=by
        refine setIntegral_mono_on hF1_int.norm.integrableOn (hK_int.mul_const B).integrableOn hSin_meas fun ξ hξ=> ?_
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        have hsum_abs:|(y+ξ) -y| ≤ T/2:=by rw[add_sub_cancel_left];exact abs_le.2 hξ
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
    ·intro h
     by_cases h1:ξ< -(T/2)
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
          have hξ_pos:0< ξ:=lt_trans (by positivity) hξ
          rw[show ξ ^(-2:ℝ)=(ξ ^2)⁻¹ by rw[Real.rpow_neg hξ_pos.le,Real.rpow_two],
              ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hα.le (sq_pos_of_pos hξ_pos) (by linarith[sq_nonneg α])
      _=2*α/T:=by
          rw[integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)< T/2)]
          norm_num;rw[Real.rpow_neg_one];field_simp[hT_pos.ne']
   have hIio:∫ ξ in Iio (-(T/2)),α/(α ^2+ξ ^2)=∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2):=by
    have hmp:=Measure.measurePreserving_neg (volume:Measure ℝ)
    have hpre:Neg.neg ⁻¹' Ioi (T/2)=Iio (-(T/2)):=by ext ξ;simp[lt_neg]
    have hsub_eq:=hmp.setIntegral_preimage_emb measurableEmbedding_neg
     (fun ξ:ℝ=> α/(α ^2+ξ ^2)) (Ioi (T/2))
    rw[hpre]at hsub_eq
    rw[← hsub_eq]
    exact setIntegral_congr_fun measurableSet_Iio fun ξ _=> by simp
   have h2:(∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2))+(∫ ξ in Ioi (T/2),α/(α ^2+ξ ^2))≤ 4*α/T:=by
    linarith[hIoi,show 2*α/T+2*α/T=4*α/T by ring]
   rw[hIio];exact h2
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
   _=B+(4/Real.pi)*(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by field_simp[hpi_pos.ne']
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
   calc u=(2/δ)*((δ/2)*u):=by field_simp[hδ.ne']
     _≤ (2/δ)*Real.exp ((δ/2)*u):=mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3:(1+u)*Real.exp (-(δ/2)*u)≤ 1+2/δ:=by
   have hexp1:Real.exp (-(δ/2)*u)≤ 1:=Real.exp_le_one_iff.2 (by nlinarith)
   rw[add_mul,one_mul];linarith
  have hsplit:Real.exp (-δ*u)=Real.exp (-(δ/2)*u)*Real.exp (-(δ/2)*u):=by
   rw[← Real.exp_add];congr 1;ring
  rw[hsplit,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
 have hφ_meas:Measurable φ:=by
  have h1:Measurable (fun u:ℝ=>∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,a n):=
   ((measurable_of_countable (fun N:ℕ=>∑n∈Finset.Icc 1 N,a n)).comp Nat.measurable_floor).comp Real.measurable_exp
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
  ·simp[φ,hu,Set.indicator_of_notMem (show u∉Ici (0:ℝ) from hu)]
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
    simp[φ,not_le.2 (Set.mem_Iio.1 hv)]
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
      ·exact(Real.log_lt_iff_lt_exp (by positivity)).2 hk_lt
     ·exact(Real.lt_log_iff_exp_lt (by positivity)).2 hk1_gt
    filter_upwards [hopen] with v ⟨⟨hv1,hv2⟩,hv0⟩
    have hfl_v:⌊Real.exp v⌋₊=k:=by
     rw[Nat.floor_eq_iff (Real.exp_pos v).le]
     constructor
     ·by_cases hk0:k=0
      ·rw[hk0];simp[(Real.exp_pos v).le]
      ·exact((Real.log_lt_iff_lt_exp (by positivity)).1 hv1).le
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
    have hzero:(fun n:ℕ=> term n u)=fun _=> 0:=funext fun n=> by
     by_cases hn1:1≤ n
     ·have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1)
      simp[term,show¬Real.log (n:ℝ)≤ u by linarith]
     ·simp[term,hn1]
    rw[hzero,tsum_zero]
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
   have hsumm_p:Summable (fun n:ℕ=> (n:ℝ) ^(-(1+(σ -1)/2))):=
    Real.summable_nat_rpow_inv.2 (show 1< 1+(σ -1)/2 by linarith) |> fun h=> by
     simpa[Real.rpow_neg (Nat.cast_nonneg _)] using h
   refine(hsumm_p.mul_left (C*(1+2/(σ -1))/σ)).of_nonneg_of_le (fun _=> by positivity) fun n=> ?_
   by_cases hn1:1≤ n
   ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
    have hlog_nn:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1)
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
     linarith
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
       congr 2;simp[hs_def]
      ·simp[term,hn1,hle',Set.indicator_of_notMem (show u∉Ici (Real.log (n:ℝ)) from hle')]
     simp_rw[← ofReal_norm_eq_enorm,heq]
     have hint_n:Integrable (Set.indicator (Ici (Real.log (n:ℝ))) (fun u=> ‖a n‖*Real.exp (-σ*u))):=by
      rw[integrable_indicator_iff measurableSet_Ici]
      exact((integrableOn_exp_mul_Ioi (a:=-σ) (by linarith) (Real.log (n:ℝ))).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _
     rw[← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall fun u=> by
        by_cases h:u∈Ici (Real.log (n:ℝ))<;> simp[Set.indicator,h];positivity),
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
   simp[φ,not_le.2 (Set.mem_Iio.1 hu)]
  rw[hsplit,hzero,add_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu=> ?_
  simp only[φ,if_pos (Set.mem_Ioi.1 hu).le,norm_mul,mul_pow,Complex.norm_exp]
  have hre:(-(σ:ℂ)*u).re=-σ*u:=by simp
  rw[hre,← Real.exp_nat_mul];congr 2;ring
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
private lemma prod_primes_Ioc_dvd_choose(m:ℕ):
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
  ·exfalso;rcases hp.2.dvd_mul.1 h with h'|h'<;> exact h2 h'
 exact Finset.prod_primes_dvd _ (fun p hp=> (Finset.mem_filter.mp hp).2.prime) hsq
private lemma sum_log_primes_Ioc_le(m:ℕ):
  ∑p∈(Finset.Ioc m (2*m)).filter Nat.Prime,Real.log (p:ℝ)≤ (2*m:ℝ)*Real.log 2:=by
 by_cases hm:m=0
 ·subst hm;simp
 ·have hpos:0< Nat.choose (2*m) m:=Nat.choose_pos (by omega)
  have hle_nat:∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p≤ Nat.choose (2*m) m:=
   Nat.le_of_dvd hpos (prod_primes_Ioc_dvd_choose m)
  have hchoose_le:Nat.choose (2*m) m≤ 2 ^(2*m):=by
   have h:=Nat.sum_range_choose (2*m)
   have hmem:m∈Finset.range (2*m+1):=Finset.mem_range.2 (by omega)
   exact(Finset.single_le_sum (fun _ _=> Nat.zero_le _) hmem).trans h.le
  have hprod_le:((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ)≤ (2:ℝ) ^(2*m):=by
   exact_mod_cast hle_nat.trans hchoose_le
  have hprod_pos:(0:ℝ)< ((∏p∈(Finset.Ioc m (2*m)).filter Nat.Prime,p:ℕ):ℝ):=by
   rw[Nat.cast_prod]
   exact Finset.prod_pos fun p hp=> by
    have:=(Finset.mem_filter.mp hp).2.pos;positivity
  have hlog:=Real.log_le_log hprod_pos hprod_le
  rw[Nat.cast_prod,Real.log_prod (fun p hp=> by
   have:=(Finset.mem_filter.mp hp).2.pos;positivity),Real.log_pow]at hlog
  simpa[Nat.cast_mul] using hlog
private lemma chebyshev_theta_le(N:ℕ):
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
 have htheta:=chebyshev_theta_le N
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
    set kn:=n.factorization p
    set mn:=n/p ^kn
    have hlog_mul:(Real.log (n:ℝ):ℂ)=(((kn:ℝ)*Real.log (p:ℝ):ℝ):ℂ)+
      (Real.log (mn:ℝ):ℂ):=by
     conv_lhs=> rw[← hmul]
     rw[Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_pos hp_pr.pos _).ne') (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm_sm.1),
       Nat.cast_pow,Real.log_pow];push_cast;ring
    rw[hlog_mul,← hmul,ha_mul _ _ hcop]
    have hring:a (p ^kn)*a mn*((((kn:ℝ)*Real.log (p:ℝ):ℝ):ℂ)+(Real.log (mn:ℝ):ℂ))=
      (a (p ^kn)*(((kn:ℝ)*Real.log (p:ℝ):ℝ):ℂ))*a mn+
      a (p ^kn)*(a mn*(Real.log (mn:ℝ):ℂ)):=by ring
    rw[hring];exact hzero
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
  field_simp[hp_ne]
  have hcomm:(∑' k:ℕ,a (p ^k)*((Real.log (p:ℝ)*(k:ℝ):ℝ):ℂ))=
    ∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ):=
   tsum_congr fun k=> by rw[mul_comm (Real.log (p:ℝ)) (k:ℝ)]
  rw[hcomm]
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
  (1≤ s.re → ‖Fp‖≤ Real.exp (z.re+4/((p:ℝ) ^2))):=by
 have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.pos
 have hp5_r:(5:ℝ)≤ (p:ℝ):=by exact_mod_cast hp5
 have hlogp_nn:0≤ Real.log (p:ℝ):=Real.log_nonneg (by linarith)
 have hcp_norm:∀k:ℕ,‖((p:ℝ):ℂ) ^(-(k:ℂ)*s)‖≤ (1/(p:ℝ)) ^k:=fun k=> by
  rw[Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hre:(-(k:ℂ)*s).re=-(k:ℝ)*s.re:=by simp
  rw[hre,one_div_pow,← Real.rpow_natCast (p:ℝ) k,one_div,← Real.rpow_neg hp_pos.le]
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
  have hsum_F1:Summable (fun k:ℕ=> h (p ^(k+1))*((p:ℝ):ℂ) ^(-((k+1:ℕ):ℂ)*s)):=
   hsum_F.comp_injective (fun _ _ h=> Nat.succ.inj h)
  rw[hsum_F.tsum_eq_zero_add,hsum_F1.tsum_eq_zero_add]
  simp[hh1,hz_def,RF,add_assoc]
 have hFp'_split:(∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))=
   z*(Real.log (p:ℝ):ℂ)+RF':=by
  have hsum_F'1:Summable (fun k:ℕ=> h (p ^(k+1))*((p:ℝ):ℂ) ^(-((k+1:ℕ):ℂ)*s)*((((k+1:ℕ):ℝ)*Real.log (p:ℝ):ℝ):ℂ)):=
   hsum_F'.comp_injective (fun _ _ h=> Nat.succ.inj h)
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
  have hRF_20:‖RF‖≤ 1/20:=by
   have hgeom:(∑' k:ℕ,(1/(p:ℝ)) ^(k+2))=(1/(p:ℝ)) ^2*(1 -1/(p:ℝ))⁻¹:=by
    have hrew:(fun k:ℕ=> (1/(p:ℝ)) ^(k+2))=fun k=> (1/(p:ℝ)) ^2*(1/(p:ℝ)) ^k:=by
     funext k;rw[pow_add];ring
    rw[hrew,tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (by rw[div_lt_one hp_pos];linarith)]
   have hs1:Summable (fun k:ℕ=> (1/(p:ℝ)) ^(k+2)):=
    (summable_nat_add_iff 2).2 hsum_geom
   have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ)) ^(k+2):=
    (norm_tsum_le_tsum_norm (hs1.of_nonneg_of_le (fun _=> norm_nonneg _) (fun k=> hterm_norm (k+2)))).trans
     ((hs1.of_nonneg_of_le (fun _=> norm_nonneg _) (fun k=> hterm_norm (k+2))).tsum_le_tsum
      (fun k=> hterm_norm (k+2)) hs1)
   rw[hgeom]at h1
   have hp1:(1/(p:ℝ)) ^2≤ (1/5:ℝ) ^2:=by gcongr
   have hp2:(1 -1/(p:ℝ))⁻¹≤ (4/5:ℝ)⁻¹:=by
    refine inv_anti₀ (by norm_num) ?_
    have:1/(p:ℝ)≤ 1/5:=by gcongr
    linarith
   have hp2_nn:0≤ (1 -1/(p:ℝ))⁻¹:=
    inv_nonneg.2 (by
     have:1/(p:ℝ)≤ 1/5:=by gcongr
     linarith)
   calc ‖RF‖≤ (1/5:ℝ) ^2*(4/5:ℝ)⁻¹:=h1.trans (mul_le_mul hp1 hp2 hp2_nn (by positivity))
     _=1/20:=by norm_num
  have h1:‖z+RF‖≤ 1/5+1/20:=(norm_add_le z RF).trans (by linarith)
  have h2:(1:ℝ) -‖z+RF‖≤ ‖(1:ℂ)+(z+RF)‖:=by
   have:=norm_sub_norm_le (1:ℂ) (-(z+RF))
   rw[norm_one,sub_neg_eq_add,norm_neg]at this;linarith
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
    calc 2*‖z‖ ^2*Real.log (p:ℝ)
        ≤ 2*(1/(p:ℝ) ^2)*Real.log (p:ℝ):=by gcongr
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
   have hsum8:2*Real.log (p:ℝ)/(p:ℝ) ^2+5*Real.log (p:ℝ)/(p:ℝ) ^2+Real.log (p:ℝ)/(p:ℝ) ^2=
     8*Real.log (p:ℝ)/(p:ℝ) ^2:=by ring
   linarith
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
    have hdiv_eq:(fun t:ℝ=> h n/(t:ℂ))=fun t=> h n*(((t⁻¹:ℝ):ℂ)):=by
     funext t;rw[div_eq_mul_inv,Complex.ofReal_inv]
    rw[hdiv_eq,integral_const_mul]
    congr 1
    have hofR:(∫ a in Set.Icc (n:ℝ) y,((a⁻¹:ℝ):ℂ))=((∫ a in Set.Icc (n:ℝ) y,a⁻¹:ℝ):ℂ):=
     integral_ofReal
    rw[hofR]
    congr 1
    rw[MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hn_le_y,
      integral_inv_of_pos hn_pos hy_pos]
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
    refine Finset.sum_congr ?_ (fun _ _=> rfl)
    ext n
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
  have hdiv:=div_le_div_of_nonneg_right hnorm_id (by positivity:0≤ y ^2*Real.log y)
  have hlhs_r:‖S y‖*Real.log y/(y ^2*Real.log y)=‖S y‖/y ^2:=by
   field_simp[hy_pos.ne',hlogy_pos.ne']
  rw[hlhs_r,add_div]at hdiv
  linarith[show(∫ t in Set.Icc (1:ℝ) y,‖S t‖/t)/(y ^2*Real.log y)=
   (1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t by ring]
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
   have heq:(fun y:ℝ=> ∫ t in Set.Icc (1:ℝ) y,‖S t‖/t)=
     fun y=> ∫ t:ℝ,Set.indicator {p:ℝ×ℝ | 1≤ p.2∧p.2≤ p.1} (fun p=> ‖S p.2‖/p.2) (y,t):=by
    funext y;rw[← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t=> ?_)
    simp[Set.indicator,Set.mem_Icc]
   rw[heq]
   have hmeas_set:MeasurableSet {p:ℝ×ℝ | 1≤ p.2∧p.2≤ p.1}:=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
   have hsm:StronglyMeasurable (Function.uncurry fun y t:ℝ=>
     Set.indicator {p:ℝ×ℝ | 1≤ p.2∧p.2≤ p.1} (fun p=> ‖S p.2‖/p.2) (y,t)):=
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
 have hJ_le:∫ y in Set.Icc (Real.exp 2) x,‖S y‖/y ^2≤
   (∫ y in Set.Icc (Real.exp 2) x,‖L y‖/(y ^2*Real.log y))+
   (∫ y in Set.Icc (Real.exp 2) x,(1/(y ^2*Real.log y))*∫ t in Set.Icc (1:ℝ) y,‖S t‖/t):=by
  rw[← integral_add hint_L hint_T]
  exact setIntegral_mono_on hint_S (hint_L.add hint_T) measurableSet_Icc fun y hy=> hpt_id y hy.1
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
     setIntegral_nonneg measurableSet_Ico fun t ht=> div_nonneg (norm_nonneg _) (by linarith[ht.1])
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
   refine Integrable.of_bound hmeas_F.aestronglyMeasurable 1 ?_
   rw[MeasureTheory.Measure.prod_restrict]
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
           rw[Real.rpow_neg hy_pos.le,Real.rpow_two,show(1/2:ℝ)*(y ^2)⁻¹=1/(y ^2*2) by ring]
           exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
     _=(1/2)*(1/t -1/x):=by
         rw[integral_const_mul,MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.2,
             integral_rpow (Or.inr ⟨by norm_num,fun h=> by rw[Set.uIcc_of_le ht.2]at h;linarith[h.1]⟩)]
         norm_num;rw[Real.rpow_neg_one,Real.rpow_neg_one];ring
     _≤ 1/(2*t):=by
         have hx_pos:0< x:=he2_pos.trans_le he2_le_x
         have:0≤ 1/x:=by positivity
         linarith[show(1/2)*(1/t)=1/(2*t) by ring]
  have h8_int:∫ y in K,8/y ^2≤ 8:=by
   calc ∫ y in K,8/y ^2
       =8*∫ y in K,y ^(-2:ℝ):=by
         rw[← integral_const_mul];refine setIntegral_congr_fun hK_meas fun y hy=> ?_
         have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
         rw[Real.rpow_neg hy_pos.le,Real.rpow_two,div_eq_mul_inv]
     _=8*(1/Real.exp 2 -1/x):=by
         rw[MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he2_le_x,
             integral_rpow (Or.inr ⟨by norm_num,fun h=> by rw[Set.uIcc_of_le he2_le_x]at h;linarith[h.1]⟩)]
         norm_num;rw[Real.rpow_neg_one,Real.rpow_neg_one];ring
     _≤ 8:=by
         have hx_pos:0< x:=he2_pos.trans_le he2_le_x
         have h1:1/Real.exp 2≤ 1:=(div_le_one he2_pos).2 (by linarith[Real.add_one_le_exp 2])
         have h2:0≤ 1/x:=by positivity
         linarith
  have hint_8:IntegrableOn (fun y:ℝ=> 8/y ^2) K:=
   (ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_id.pow 2)
    (fun y hy=> (pow_pos (lt_of_lt_of_le he2_pos hy.1) 2).ne')))
  have hint_sec:IntegrableOn (fun y:ℝ=> (1/(y ^2*Real.log y))*∫ t in Set.Icc (Real.exp 2) y,‖S t‖/t) K:=by
   refine(hF_int.integral_prod_left).congr ?_
   filter_upwards [ae_restrict_mem hK_meas] with y hy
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
        · refine(hF_int.integral_prod_right).congr ?_
          filter_upwards [ae_restrict_mem hK_meas] with t ht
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
      change t≠0;linarith)).intervalIntegrable
    ·exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hnm1_pos ht.1) ht.2 (by linarith)
   rw[intervalIntegral.integral_const,smul_eq_mul,show(n:ℝ) -((n -1:ℕ):ℝ)=1 by rw[hcast];ring,one_mul]at hmono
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
 linarith[show(2:ℝ)/α=1/α+1/α by ring]
set_option maxHeartbeats 800000 in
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
   have hexp:=Real.add_one_le_exp (1/(p:ℝ)+2/(p:ℝ) ^2)
   linarith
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
     have hnn:0≤ (α/2)*Real.log (n:ℝ):=by positivity
     calc(α ^2/4)*(Real.log (n:ℝ)) ^2=((α/2)*Real.log (n:ℝ)) ^2:=by ring
       _≤ (Real.exp ((α/2)*Real.log (n:ℝ))) ^2:=sq_le_sq' (by linarith[Real.exp_pos ((α/2)*Real.log (n:ℝ))]) h1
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
    have hS1_nn:0≤∑p∈P_x,2*Real.log (p:ℝ)/(p:ℝ):=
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
        ·rw[pow_succ 2 m]
         have hlt:=Nat.lt_two_pow_self (n:=m)
         have hsq:(m+1) ^2=m ^2+2*m+1:=by ring
         omega
      exact_mod_cast hnat
     calc(k:ℝ) ^2*(1/(p:ℝ)) ^k≤ (4*(2:ℝ) ^k)*(1/(p:ℝ)) ^k:=by gcongr
       _=4*((2:ℝ)*(1/(p:ℝ))) ^k:=by rw[mul_pow];ring
       _=4*(2/(p:ℝ)) ^k:=by congr 2;ring
    have hsum_p1:Summable (fun k:ℕ=> (k:ℝ)*(1/(p:ℝ)) ^k):=
     hsum_p2.of_nonneg_of_le (fun _=> by positivity) fun k=> by
      by_cases hk:k=0
      ·subst hk;simp
      ·have hk1:(1:ℝ)≤ (k:ℝ):=by exact_mod_cast (by omega:1≤ k)
       have hle:(k:ℝ)≤ (k:ℝ) ^2:=by nlinarith
       exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hval_p1:∑' k:ℕ,(k:ℝ)*(1/(p:ℝ)) ^k≤ (1 -1/(p:ℝ))⁻¹*(2/(p:ℝ)):=by
     rw[hsum_p1.tsum_eq_zero_add,((summable_nat_add_iff 1).2 hsum_p1).tsum_eq_zero_add]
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
     rw[hsum_p2.tsum_eq_zero_add,((summable_nat_add_iff 1).2 hsum_p2).tsum_eq_zero_add]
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
         by_cases hm:m≤ 2
         ·interval_cases m<;> norm_num
         ·rw[pow_succ 2 m]
          have hlt:=Nat.lt_two_pow_self (n:=m)
          have hsq:(m+1+2) ^2=(m+2) ^2+2*m+5:=by ring
          omega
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
     have hdvd_m:n/p ^n.factorization p∣n:=⟨p ^n.factorization p,by rw[mul_comm];exact hmul.symm⟩
     have hdvd_n:q∣n:=(Nat.dvd_of_mem_primeFactors hq).trans hdvd_m
     have hq_mem:=hn.2 q (Nat.mem_primeFactors.2 ⟨hq_pr,hdvd_n,hn_ne⟩)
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
      hf_s.mul_of_nonneg hg_s (fun k=> hf_nn k) (fun m=> by dsimp only;split_ifs<;> [exact hg_nn m;exact le_rfl])
     have hs_ins:Summable (fun n:ℕ=> if isSmoothP (insert p Q) n then f (n.factorization p)*g (n/p ^(n.factorization p)) else 0):=by
      refine(hprod_s.comp_injective he_inj).of_nonneg_of_le (fun n=> by split_ifs<;> [exact mul_nonneg (hf_nn _) (hg_nn _);exact le_rfl]) fun n=> ?_
      by_cases hn:isSmoothP (insert p Q) n
      ·rcases hbij_n n hn with⟨hm_sm,_⟩
       simp[e,hn,hm_sm]
      ·simp only[Function.comp_apply,e,if_neg hn]
       split_ifs<;> [exact mul_nonneg (hf_nn _) (hg_nn _);simp]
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
      rw[Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hm_sm.1)),Nat.cast_pow,Real.log_pow,one_div_pow];ring
     ·simp
    have hfn2:(fun n:ℕ=> if isSmoothP (insert p Q) n then (Real.log (n:ℝ)) ^2/(n:ℝ) else 0)=
      fun n=> (if isSmoothP (insert p Q) n then ((n.factorization p:ℝ)*Real.log (p:ℝ)) ^2*(1/(p:ℝ)) ^(n.factorization p)*((1:ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0)+
       (if isSmoothP (insert p Q) n then 2*(n.factorization p:ℝ)*Real.log (p:ℝ)*(1/(p:ℝ)) ^(n.factorization p)*(Real.log ((n/p ^(n.factorization p):ℕ):ℝ)/((n/p ^(n.factorization p):ℕ):ℝ)) else 0)+
       (if isSmoothP (insert p Q) n then (1/(p:ℝ)) ^(n.factorization p)*((Real.log ((n/p ^(n.factorization p):ℕ):ℝ)) ^2/((n/p ^(n.factorization p):ℕ):ℝ)) else 0):=by
     funext n;split_ifs with hn
     ·rcases hbij_n n hn with⟨hm_sm,hmul⟩
      conv_lhs=> rw[← hmul]
      rw[Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hm_sm.1)),Nat.cast_pow,Real.log_pow,one_div_pow];ring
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
     nlinarith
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
     symm
     rw[Finset.sum_filter];refine Finset.sum_congr rfl fun d _=> ?_
     split_ifs with hpp
     ·rfl
     ·exact(ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp).symm
    rw[hfilt2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=> ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd;simp only[Finset.mem_filter]at hd ⊢;exact⟨hd.1.1.1,hd.2,hd.1.2⟩
  have hpr_le:∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ)≤ 4*min x (Real.exp u):=by
   calc∑p∈(Finset.Icc 1 (min ⌊x⌋₊ N)).filter Nat.Prime,Real.log (p:ℝ)
       ≤ 4*((min ⌊x⌋₊ N:ℕ):ℝ):=
         chebyshev_theta_le _
     _≤ 4*min x (Real.exp u):=by
         gcongr;rw[Nat.cast_min]
         exact le_min ((min_le_left _ _).trans (Nat.floor_le hx_pos.le))
           ((min_le_right _ _).trans (Nat.floor_le (Real.exp_pos u).le))
  have hpp_le:∑d∈(Finset.Icc 1 N).filter (fun d=> IsPrimePow d∧¬Nat.Prime d),Λ d≤ 8*u*Real.exp (u/2):=by
   set M:=⌊Real.exp (u/2)⌋₊
   have hminFac_pow:∀{q k:ℕ},Nat.Prime q → 0< k → (q ^k).minFac=q:=fun {q k} hq hk=> by
    have hgt1:q ^k≠1:=(Nat.one_lt_pow hk.ne' hq.one_lt).ne'
    have hmp:=Nat.minFac_prime hgt1
    exact(Nat.prime_dvd_prime_iff_eq hmp hq).1 (hmp.dvd_of_dvd_pow (Nat.minFac_dvd _))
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
      subst hk1;simp only[pow_one]at hd;exact hd.2.2 hq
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
      rw[Finset.mem_coe]at hd₁ hd₂
      simp only[Fp,Finset.mem_filter]at hd₁ hd₂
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
      subst h1
      simp only[hp_pr.factorization_pow,Finsupp.single_eq_same]
      refine⟨hk',Nat.le_floor ?_⟩
      have h2k:(2:ℝ) ^k'≤ Real.exp u:=by
       have ha:2 ^k'≤ q ^k':=Nat.pow_le_pow_left hq.two_le k'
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
         (chebyshev_theta_le M) (by linarith)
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
    sq_le_sq' (by linarith[norm_nonneg (∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ))]) h1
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
   have hu0:0< u:=Set.mem_Ioi.1 hu
   have hu4:u/4≤ Real.exp (u/4):=by linarith[Real.add_one_le_exp (u/4)]
   have husq:u ^2≤ 16*Real.exp (u/2):=by
    have h1':(u/4) ^2≤ (Real.exp (u/4)) ^2:=sq_le_sq' (by linarith[Real.exp_pos (u/4)]) hu4
    have h2':(Real.exp (u/4)) ^2=Real.exp (u/2):=by rw[sq,← Real.exp_add];congr 1;ring
    rw[h2']at h1';nlinarith
   calc 128*u ^2*Real.exp u*Real.exp (-2*(1+α)*u)
       ≤ 128*(16*Real.exp (u/2))*Real.exp u*Real.exp (-2*(1+α)*u):=by gcongr
     _=2048*(Real.exp (u/2)*Real.exp u*Real.exp (-2*(1+α)*u)):=by ring
     _=2048*Real.exp (-(1/2+2*α)*u):=by
         rw[← Real.exp_add,← Real.exp_add];congr 2;ring
     _≤ 2048*Real.exp (-(1/2)*u):=by gcongr;nlinarith[hu0.le]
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
  have hint_rhs1':IntegrableOn (fun u:ℝ=> if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))
    (Ioc 0 (Real.log x)∪Ioi (Real.log x)):=by rwa[← hunion]
  rw[hunion,setIntegral_union hdisj measurableSet_Ioi (hint_rhs1'.mono_set Set.subset_union_left)
   (hint_rhs1'.mono_set Set.subset_union_right)]
  have ha:∫ u in Ioc 0 (Real.log x),(if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))≤
    32*min (Real.log x) (1/α):=by
   rw[setIntegral_congr_fun measurableSet_Ioc (fun u hu=> if_pos hu.2),integral_const_mul]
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
            (Filter.Eventually.of_forall fun u hu=> hu.1)
      _=1/(2*α):=by
          rw[integral_exp_mul_Ioi (a:=-2*α) (by linarith) 0];simp[div_eq_mul_inv]
      _≤ 1/α:=by gcongr;linarith
   exact mul_le_mul_of_nonneg_left (le_min h1 h2) (by norm_num)
  have hb:∫ u in Ioi (Real.log x),(if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))≤ 16:=by
   rw[setIntegral_congr_fun measurableSet_Ioi (fun u hu=> if_neg (not_le.2 (Set.mem_Ioi.1 hu))),
     integral_const_mul,integral_exp_mul_Ioi (a:=-2*(1+α)) (by linarith) (Real.log x)]
   have hexp_eq:x ^2*Real.exp (-2*(1+α)*Real.log x)=Real.exp (-2*α*Real.log x):=by
    have hx2:x ^2=Real.exp (2*Real.log x):=by
     conv_lhs=> rw[← Real.exp_log hx_pos]
     rw[sq,← Real.exp_add];congr 1;ring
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
 have htot:∫ u in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp u⌋₊,g n*(Λ n:ℂ)‖ ^2*Real.exp (-2*(1+α)*u)≤
   (∫ u in Ioi (0:ℝ),if u≤ Real.log x then 32*Real.exp (-2*α*u) else 32*x ^2*Real.exp (-2*(1+α)*u))+
   (∫ u in Ioi (0:ℝ),2048*Real.exp (-(1/2)*u)):=by
  rw[← integral_add hint_rhs1 hint_rhs2]
  exact setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2) measurableSet_Ioi hsq_pt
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
   have hsub:IntegrableOn (fun y=> t ^2*f y ^2 -2*t*(f y*g y)) (Set.Icc a b):=
    (hf.const_mul (t ^2)).sub (hfg.const_mul (2*t))
   rw[h1,integral_add hsub hg,integral_sub (hf.const_mul (t ^2)) (hfg.const_mul (2*t)),
     integral_const_mul,integral_const_mul]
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
 have hnn_rt:0≤ Real.sqrt A*Real.sqrt B:=mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
 nlinarith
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
      (fun n hn=> by
       simp only[Finset.mem_Icc]at hn
       have hne:n -1+1=n:=by omega
       rw[hne])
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
     (fun _ _ _ _ h=> by omega) (fun r hr=> ⟨r -1,by simp only[Finset.mem_Icc,Finset.mem_range]at hr ⊢;omega,by have:=(Finset.mem_Icc.1 hr).1;omega⟩)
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
     have hcont_num:IntegrableOn (fun y:ℝ=> ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
       (Set.Icc (t_k -T) (t_k+T)):=by
      refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=(∑' n:ℕ,‖a n‖) ^2)).mono' ?_ ?_
      ·have hmeas:AEStronglyMeasurable (fun y:ℝ=> ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
         (volume.restrict (Set.Icc (t_k -T) (t_k+T))):=by
        have hlim:∀y:ℝ,Filter.Tendsto (fun N=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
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
           (fun n hn=> by
       simp only[Finset.mem_Icc]at hn
       have hne:n -1+1=n:=by omega
       rw[hne])
         simp_rw[heq];exact((hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm.pow 2)
        exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
         (fun N=> (by fun_prop:Continuous fun y:ℝ=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2).aestronglyMeasurable)
         (Filter.Eventually.of_forall hlim)
       exact hmeas
      ·refine Filter.Eventually.of_forall fun y=> ?_
       rw[Real.norm_of_nonneg (sq_nonneg _)]
       have hle:‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖≤∑' n:ℕ,‖a n‖:=by
        have hsn:Summable (fun n:ℕ=> ‖a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖):=
         hsum1.congr fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
        refine(norm_tsum_le_tsum_norm hsn).trans ?_
        exact le_of_eq (tsum_congr fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one])
       have hS1_nn:0≤∑' n:ℕ,‖a n‖:=tsum_nonneg fun n=> norm_nonneg (a n)
       exact sq_le_sq' (by linarith[norm_nonneg (∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))]) hle
     refine setIntegral_mono_on hint.integrableOn (hcont_num.const_mul _) measurableSet_Icc fun y hy=> ?_
     have hy_ge:(2*(k:ℝ)+1/2)*T≤ y:=by dsimp only[t_k]at hy;linarith[hy.1]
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
     ·rw[Set.indicator_of_mem hy]
     ·rw[Set.indicator_of_notMem hy];exact sq_nonneg _)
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
     have hcont_num:IntegrableOn (fun y:ℝ=> ‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2)
       (Set.Icc (t_k -T) (t_k+T)):=by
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
          (fun n hn=> by
       simp only[Finset.mem_Icc]at hn
       have hne:n -1+1=n:=by omega
       rw[hne])
        simp_rw[heq];exact((hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm.pow 2)
       exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun N=> (by fun_prop:Continuous fun y:ℝ=> ‖∑n∈Finset.Icc 1 N,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖ ^2).aestronglyMeasurable)
        (Filter.Eventually.of_forall hlim)
      ·refine Filter.Eventually.of_forall fun y=> ?_
       rw[Real.norm_of_nonneg (sq_nonneg _)]
       have hle:‖∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖≤∑' n:ℕ,‖a n‖:=by
        have hsn:Summable (fun n:ℕ=> ‖a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I)‖):=
         hsum1.congr fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
        refine(norm_tsum_le_tsum_norm hsn).trans ?_
        exact le_of_eq (tsum_congr fun n=> by rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one])
       have hS1_nn:0≤∑' n:ℕ,‖a n‖:=tsum_nonneg fun n=> norm_nonneg (a n)
       exact sq_le_sq' (by linarith[norm_nonneg (∑' n:ℕ,a n*Complex.exp (↑(-(y*Real.log (n:ℝ)))*I))]) hle
     refine setIntegral_mono_on hint.integrableOn (hcont_num.const_mul _) measurableSet_Icc fun y hy=> ?_
     have hy_le:y≤-((2*(k:ℝ)+1/2)*T):=by dsimp only[t_k]at hy;linarith[hy.2]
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
     ·rw[Set.indicator_of_mem hy]
     ·rw[Set.indicator_of_notMem hy];exact sq_nonneg _)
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
 linarith[show 800/T ^2*S=400/T ^2*S+400/T ^2*S by ring]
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
   ·exact hgeom.congr_fun fun k=> hb_val k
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
    ·simp only[b];rw[if_pos (show∃k_1,1≤ k_1∧p ^k=p ^k_1 from ⟨k,hk_pos,rfl⟩)]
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
 rw[(hasSum_sum fun p hp=> (hb_sum p hp).1.hasSum).tsum_eq]
 exact Finset.sum_congr rfl fun p hp=> (hb_sum p hp).2
private lemma mertens_lower_Icc(Y:ℝ) (hY:Real.exp 100≤ Y):
  Real.log (Real.log Y) -4≤
   ∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ):=by
 have hY_pos:0< Y:=lt_of_lt_of_le (Real.exp_pos 100) hY
 have hlogY_ge:100≤ Real.log Y:=by
  have:=Real.log_le_log (Real.exp_pos 100) hY;rwa[Real.log_exp]at this
 set N:=⌊Y⌋₊
 set P:=(Finset.Icc 1 N).filter Nat.Prime
 have hP_pr:∀p∈P,Nat.Prime p:=fun p hp=> (Finset.mem_filter.mp hp).2
 have hharm:Real.log Y≤∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by
  have h1:∀M:ℕ,Real.log ((M:ℝ)+1)≤∑n∈Finset.Icc 1 M,(1:ℝ)/(n:ℝ):=by
   intro M;induction M with
   | zero=> simp
   | succ m ih=>
    have hI:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
     ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega
    rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega)]
    have hm1:(0:ℝ)< (m:ℝ)+1:=by positivity
    have hm2:(0:ℝ)< (m:ℝ)+2:=by positivity
    have hlog:=Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
    rw[Real.log_div hm2.ne' hm1.ne']at hlog
    have hd:((m:ℝ)+2)/((m:ℝ)+1) -1=1/((m:ℝ)+1):=by
     field_simp[hm1.ne'];ring
    push_cast;rw[show(m:ℝ)+1+1=(m:ℝ)+2 by ring];linarith
  exact(Real.log_le_log hY_pos (Nat.lt_floor_add_one Y).le).trans (h1 N)
 let a:ℕ → ℂ:=fun n=> if n=0 then 0 else ((1/(n:ℝ):ℝ):ℂ)
 have ha1:a 1=1:=by simp[a]
 have ha_mul:∀m n:ℕ,Nat.Coprime m n → a (m*n)=a m*a n:=by
  intro m n _
  by_cases hm:m=0
  ·subst hm;simp[a]
  ·by_cases hn:n=0
   ·subst hn;simp[a]
   ·have hmn:m*n≠0:=mul_ne_zero hm hn
    simp only[a,if_neg hm,if_neg hn,if_neg hmn,Nat.cast_mul,one_div_mul_one_div_rev]
    push_cast;ring
 have ha_sum:∀p∈P,Summable (fun k:ℕ=> ‖a (p ^k)‖):=by
  intro p hp
  have hp_pr:=hP_pr p hp
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
  have hgeom:=summable_geometric_of_lt_one (by positivity:(0:ℝ)≤ 1/(p:ℝ))
   (by rw[div_lt_one hp_pos];exact_mod_cast hp_pr.one_lt)
  refine hgeom.congr fun k=> ?_
  have hne:p ^k≠0:=pow_ne_zero k hp_pr.ne_zero
  simp only[a,if_neg hne,Complex.norm_real,Nat.cast_pow,one_div_pow]
  exact(Real.norm_of_nonneg (by positivity)).symm
 rcases euler_prod_eq_tsum P hP_pr a ha1 ha_mul ha_sum with⟨hsum_sm,hprod_eq⟩
 have htsum_ge:∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤
   ∑' n:ℕ,if isSmoothP P n then ‖a n‖ else 0:=by
  have hfin:∑n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)=
    ∑n∈Finset.Icc 1 N,(if isSmoothP P n then ‖a n‖ else 0):=by
   refine Finset.sum_congr rfl fun n hn=> ?_
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
   have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2
   have hsm:isSmoothP P n:=⟨hn1,fun p hp=>
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).pos,
     (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩,Nat.prime_of_mem_primeFactors hp⟩⟩
   simp only[if_pos hsm,a,if_neg (by omega:n≠0),Complex.norm_real,
     Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
  rw[hfin]
  exact Summable.sum_le_tsum (Finset.Icc 1 N) (fun _ _=> by split_ifs<;> positivity) hsum_sm
 have htsum_le_prod:(∑' n:ℕ,if isSmoothP P n then ‖a n‖ else 0)≤
   ∏p∈P,(1 -1/(p:ℝ))⁻¹:=by
  have hre_eq:(∑' n:ℕ,if isSmoothP P n then ‖a n‖ else 0)=
    (∑' n:ℕ,if isSmoothP P n then a n else 0).re:=by
   rw[Complex.re_tsum (by
    refine Summable.of_norm ?_
    exact hsum_sm.congr fun n=> by split_ifs<;> simp)]
   refine tsum_congr fun n=> ?_
   by_cases hsm:isSmoothP P n
   ·have hn0:n≠0:=Nat.one_le_iff_ne_zero.1 hsm.1
    simp only[if_pos hsm,a,if_neg hn0,Complex.ofReal_re,Complex.norm_real,
     Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
   ·simp[hsm]
  rw[hre_eq,← hprod_eq]
  have hre_le:(∏p∈P,∑' k:ℕ,a (p ^k)).re≤ ‖∏p∈P,∑' k:ℕ,a (p ^k)‖:=
   Complex.re_le_norm _
  refine hre_le.trans ?_
  rw[norm_prod]
  refine Finset.prod_le_prod (fun _ _=> norm_nonneg _) fun p hp=> ?_
  have hp_pr:=hP_pr p hp
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
  have hlt1:1/(p:ℝ)< 1:=(div_lt_one hp_pos).2 (by exact_mod_cast hp_pr.one_lt)
  have hgeom:=tsum_geometric_of_lt_one (by positivity:(0:ℝ)≤ 1/(p:ℝ)) hlt1
  calc ‖∑' k:ℕ,a (p ^k)‖≤∑' k:ℕ,‖a (p ^k)‖:=norm_tsum_le_tsum_norm (ha_sum p hp)
    _=∑' k:ℕ,((1:ℝ)/(p:ℝ)) ^k:=tsum_congr fun k=> by
        have hne:p ^k≠0:=pow_ne_zero k hp_pr.ne_zero
        simp only[a,if_neg hne,Complex.norm_real,Nat.cast_pow,one_div_pow]
        exact Real.norm_of_nonneg (by positivity)
    _=(1 -1/(p:ℝ))⁻¹:=hgeom
 have hprod_le_exp:∏p∈P,(1 -1/(p:ℝ))⁻¹≤
   Real.exp (∑p∈P,((1:ℝ)/(p:ℝ)+2/(p:ℝ) ^2)):=by
  rw[Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp=> by
   have hp_pr:=hP_pr p hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
   have:1/(p:ℝ)< 1:=(div_lt_one hp_pos).2 (by exact_mod_cast hp_pr.one_lt)
   positivity) fun p hp=> ?_
  have hp_pr:=hP_pr p hp
  have hp2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
  have hpos1:0< 1 -1/(p:ℝ):=by
   have:1/(p:ℝ)≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
   linarith
  rw[inv_le_iff_one_le_mul₀' hpos1]
  have hexp_ge:1+1/(p:ℝ)+2/(p:ℝ) ^2≤ Real.exp (1/(p:ℝ)+2/(p:ℝ) ^2):=by
   linarith[Real.add_one_le_exp (1/(p:ℝ)+2/(p:ℝ) ^2)]
  have hmul_ge:1≤ (1 -1/(p:ℝ))*(1+1/(p:ℝ)+2/(p:ℝ) ^2):=by
   have hrew:(1 -1/(p:ℝ))*(1+1/(p:ℝ)+2/(p:ℝ) ^2)=
     1+((p:ℝ) -2)/(p:ℝ) ^3:=by
    field_simp[(by linarith:(p:ℝ)≠0)];ring
   rw[hrew];have:0≤ ((p:ℝ) -2)/(p:ℝ) ^3:=div_nonneg (by linarith) (by positivity)
   linarith
  exact hmul_ge.trans (mul_le_mul_of_nonneg_left hexp_ge hpos1.le)
 have hlog_le:Real.log (Real.log Y)≤∑p∈P,((1:ℝ)/(p:ℝ)+2/(p:ℝ) ^2):=by
  have h1:=Real.log_le_log (by linarith:0< Real.log Y)
   (hharm.trans (htsum_ge.trans (htsum_le_prod.trans hprod_le_exp)))
  rwa[Real.log_exp]at h1
 rw[Finset.sum_add_distrib]at hlog_le
 have hsq_le:∑p∈P,(2:ℝ)/(p:ℝ) ^2≤ 4:=by
  have h1:∑p∈P,(2:ℝ)/(p:ℝ) ^2=2*∑p∈P,(1:ℝ)/(p:ℝ) ^2:=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun _ _=> by ring
  rw[h1]
  have h2:∑p∈P,(1:ℝ)/(p:ℝ) ^2≤ 2:=by
   calc∑p∈P,(1:ℝ)/(p:ℝ) ^2
       ≤∑n∈Finset.Icc 2 N,(1:ℝ)/(n:ℝ) ^2:=
         Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>
           Finset.mem_Icc.2 ⟨(hP_pr p hp).two_le,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
           (fun _ _ _=> by positivity)
     _≤∑n∈Finset.Icc 2 N,((1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
         refine Finset.sum_le_sum fun n hn=> ?_
         have hn2:2≤ n:=(Finset.mem_Icc.mp hn).1
         have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
         have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
         have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega),Nat.cast_one]
         rw[show(1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ)=1/(((n -1:ℕ):ℝ)*(n:ℝ)) by
           field_simp[hnm1_pos.ne',hn_pos.ne'];linarith]
         exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
     _≤ 1:=by
         clear h1 hlog_le hprod_le_exp htsum_le_prod htsum_ge hharm hprod_eq hsum_sm ha_sum ha_mul ha1
         induction N with
         | zero=> simp
         | succ m _=>
           by_cases hm:m< 1
           · have:m=0:=by omega
             subst this;simp
           · have htelesc:∀M:ℕ,1≤ M →
                 ∑n∈Finset.Icc 2 M,((1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ))=1 -1/(M:ℝ):=by
               intro M hM;induction M with
               | zero=> omega
               | succ k ihk=>
                 by_cases hk:k=0
                 · subst hk;simp
                 · have hI:Finset.Icc 2 (k+1)=insert (k+1) (Finset.Icc 2 k):=by
                     ext j;simp only[Finset.mem_Icc,Finset.mem_insert];omega
                   rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ihk (by omega)]
                   simp only[Nat.add_sub_cancel];ring
             rw[htelesc (m+1) (by omega)]
             have:0≤ (1:ℝ)/((m+1:ℕ):ℝ):=by positivity
             linarith
     _≤ 2:=by norm_num
  linarith
 linarith
private lemma sum_prime_rpow_tail_le(X α:ℝ) (hX:Real.exp 100≤ X)
  (hα:0< α) (hα1:α≤ 1):
  ∑p∈(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Real.exp (1/α)< (p:ℝ)),
   (p:ℝ) ^(-(1+α))≤ 32:=by
 have hX_pos:0< X:=lt_of_lt_of_le (Real.exp_pos 100) hX
 set K:=⌊α*Real.log (2*X)⌋₊+1
 let B:ℕ → Finset ℕ:=fun k=>
  (Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=>
   Nat.Prime p∧Real.exp ((k:ℝ)/α)≤ (p:ℝ)∧(p:ℝ)< Real.exp (((k:ℝ)+1)/α))
 have hsub:(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Real.exp (1/α)< (p:ℝ))⊆
   (Finset.Icc 1 K).biUnion B:=by
  intro p hp
  simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_biUnion,B]at hp ⊢
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.1.pos
  have hlogp_gt:1/α< Real.log (p:ℝ):=by
   have:=Real.log_lt_log (Real.exp_pos _) hp.2.2;rwa[Real.log_exp]at this
  have hαlogp_ge1:1≤ α*Real.log (p:ℝ):=by
   have:=(div_lt_iff₀ hα).1 hlogp_gt;linarith
  have hαlogp_le:α*Real.log (p:ℝ)≤ α*Real.log (2*X):=by
   have hp_le:(p:ℝ)≤ 2*X:=(Nat.cast_le.2 hp.1.2).trans (Nat.floor_le (by linarith))
   exact mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_le) hα.le
  set k:=⌊α*Real.log (p:ℝ)⌋₊
  have hk_ge1:1≤ k:=Nat.le_floor (by exact_mod_cast hαlogp_ge1)
  have hk_leK:k≤ K:=by
   have:k≤ ⌊α*Real.log (2*X)⌋₊:=Nat.floor_mono hαlogp_le
   omega
  refine⟨k,⟨hk_ge1,hk_leK⟩,hp.1,hp.2.1,?_,?_⟩
  ·have h1:(k:ℝ)/α≤ Real.log (p:ℝ):=by
    rw[div_le_iff₀ hα]
    have:=Nat.floor_le (show 0≤ α*Real.log (p:ℝ) by linarith)
    linarith
   have h2:=Real.exp_le_exp.2 h1
   rwa[Real.exp_log hp_pos]at h2
  ·have h1:Real.log (p:ℝ)< ((k:ℝ)+1)/α:=by
    rw[lt_div_iff₀ hα]
    have:=Nat.lt_floor_add_one (α*Real.log (p:ℝ))
    linarith
   have h2:=Real.exp_lt_exp.2 h1
   rwa[Real.exp_log hp_pos]at h2
 have hblk_le:∀k∈Finset.Icc 1 K,∑p∈B k,(p:ℝ) ^(-(1+α))≤ 16*Real.exp (-(k:ℝ)):=by
  intro k hk
  have hk1:1≤ k:=(Finset.mem_Icc.mp hk).1
  have hk_pos:(0:ℝ)< (k:ℝ):=by positivity
  set M:=⌊Real.exp (((k:ℝ)+1)/α)⌋₊
  have hM1:1≤ M:=Nat.le_floor (by
   have:(1:ℝ)≤ Real.exp (((k:ℝ)+1)/α):=Real.one_le_exp (by positivity)
   exact_mod_cast this)
  have hpt:∀p∈B k,(p:ℝ) ^(-(1+α))≤
    Real.exp (-(k:ℝ))*(α/(k:ℝ))*(Real.log (p:ℝ)/(p:ℝ)):=by
   intro p hp
   simp only[B,Finset.mem_filter]at hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.2.1.pos
   have hlogp_ge:(k:ℝ)/α≤ Real.log (p:ℝ):=by
    have:=Real.log_le_log (Real.exp_pos _) hp.2.2.1;rwa[Real.log_exp]at this
   have hα_pow:(p:ℝ) ^(-(1+α))=Real.exp (-(α*Real.log (p:ℝ)))*(1/(p:ℝ)):=by
    rw[Real.rpow_def_of_pos hp_pos,show Real.log (p:ℝ)*-(1+α)=-(α*Real.log (p:ℝ))+(-Real.log (p:ℝ)) by ring,
      Real.exp_add,Real.exp_neg (Real.log (p:ℝ)),Real.exp_log hp_pos,one_div]
   have hexp_le:Real.exp (-(α*Real.log (p:ℝ)))≤ Real.exp (-(k:ℝ)):=by
    refine Real.exp_le_exp.2 ?_
    have:=(div_le_iff₀ hα).1 hlogp_ge;linarith
   have h1_le:1≤ (α/(k:ℝ))*Real.log (p:ℝ):=by
    have h1:=(div_le_iff₀ hα).1 hlogp_ge
    rw[div_mul_eq_mul_div,one_le_div hk_pos];linarith
   rw[hα_pow]
   calc Real.exp (-(α*Real.log (p:ℝ)))*(1/(p:ℝ))
       ≤ Real.exp (-(k:ℝ))*(1/(p:ℝ)):=mul_le_mul_of_nonneg_right hexp_le (by positivity)
     _≤ Real.exp (-(k:ℝ))*((α/(k:ℝ))*Real.log (p:ℝ)/(p:ℝ)):=by
         gcongr
     _=Real.exp (-(k:ℝ))*(α/(k:ℝ))*(Real.log (p:ℝ)/(p:ℝ)):=by ring
  have hB_sub:B k⊆(Finset.Icc 1 M).filter Nat.Prime:=by
   intro p hp
   simp only[B,Finset.mem_filter,Finset.mem_Icc]at hp ⊢
   exact⟨⟨hp.2.1.pos,Nat.le_floor hp.2.2.2.le⟩,hp.2.1⟩
  calc∑p∈B k,(p:ℝ) ^(-(1+α))
      ≤∑p∈B k,Real.exp (-(k:ℝ))*(α/(k:ℝ))*(Real.log (p:ℝ)/(p:ℝ)):=Finset.sum_le_sum hpt
    _=Real.exp (-(k:ℝ))*(α/(k:ℝ))*∑p∈B k,Real.log (p:ℝ)/(p:ℝ):=by rw[← Finset.mul_sum]
    _≤ Real.exp (-(k:ℝ))*(α/(k:ℝ))*∑p∈(Finset.Icc 1 M).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ):=by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun p hp _=>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)) (by positivity)
    _≤ Real.exp (-(k:ℝ))*(α/(k:ℝ))*(4*(Real.log (M:ℝ)+2)):=by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlogM_nn:0≤ Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast hM1)
        linarith[sum_log_prime_div_le_exact M hM1]
    _≤ Real.exp (-(k:ℝ))*(α/(k:ℝ))*(16*(k:ℝ)/α):=by
        gcongr
        have hlogM:Real.log (M:ℝ)≤ ((k:ℝ)+1)/α:=by
          have:=Real.log_le_log (by exact_mod_cast (by omega:0< M)) (Nat.floor_le (Real.exp_pos _).le)
          rwa[Real.log_exp]at this
        have h1:(k:ℝ)+1≤ 2*(k:ℝ):=by
          have:(1:ℝ)≤ (k:ℝ):=by exact_mod_cast hk1
          linarith
        have h2:(2:ℝ)≤ 2*(k:ℝ)/α:=by
          rw[le_div_iff₀ hα]
          have:(1:ℝ)≤ (k:ℝ):=by exact_mod_cast hk1
          nlinarith
        have h3:((k:ℝ)+1)/α≤ 2*(k:ℝ)/α:=div_le_div_of_nonneg_right h1 hα.le
        have h16:16*(k:ℝ)/α=4*(2*(k:ℝ)/α+2*(k:ℝ)/α):=by ring
        linarith
    _=16*Real.exp (-(k:ℝ)):=by field_simp[hk_pos.ne',hα.ne']
 have hB_disj:Set.PairwiseDisjoint ((Finset.Icc 1 K:Finset ℕ):Set ℕ) B:=by
  intro k₁ _ k₂ _ hne
  refine Finset.disjoint_left.2 fun p hp₁ hp₂=> ?_
  have h1:=(Finset.mem_filter.mp hp₁).2.2
  have h2:=(Finset.mem_filter.mp hp₂).2.2
  rcases lt_or_gt_of_ne hne with hlt|hgt
  ·have hle:((k₁:ℝ)+1)/α≤ (k₂:ℝ)/α:=
    div_le_div_of_nonneg_right (by exact_mod_cast hlt) hα.le
   linarith[Real.exp_le_exp.2 hle]
  ·have hle:((k₂:ℝ)+1)/α≤ (k₁:ℝ)/α:=
    div_le_div_of_nonneg_right (by exact_mod_cast hgt) hα.le
   linarith[Real.exp_le_exp.2 hle]
 calc∑p∈(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Real.exp (1/α)< (p:ℝ)),(p:ℝ) ^(-(1+α))
     ≤∑p∈(Finset.Icc 1 K).biUnion B,(p:ℝ) ^(-(1+α)):=
       Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=> by positivity
   _=∑k∈Finset.Icc 1 K,∑p∈B k,(p:ℝ) ^(-(1+α)):=Finset.sum_biUnion hB_disj
   _≤∑k∈Finset.Icc 1 K,16*Real.exp (-(k:ℝ)):=Finset.sum_le_sum hblk_le
   _=16*∑k∈Finset.Icc 1 K,(Real.exp (-1)) ^k:=by
       rw[← Finset.mul_sum];congr 1
       refine Finset.sum_congr rfl fun k _=> by rw[← Real.exp_nat_mul];congr 1;ring
   _≤ 16*2:=by
       gcongr
       have he1_le:Real.exp (-1)≤ 1/2:=by
         rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
         linarith[Real.add_one_le_exp (1:ℝ)]
       calc∑k∈Finset.Icc 1 K,(Real.exp (-1)) ^k
           ≤∑k∈Finset.Icc 1 K,((1:ℝ)/2) ^k:=
             Finset.sum_le_sum fun k _=> pow_le_pow_left₀ (Real.exp_pos _).le he1_le k
         _≤∑k∈Finset.range (K+1),((1:ℝ)/2) ^k:=
             Finset.sum_le_sum_of_subset_of_nonneg (fun k hk=> Finset.mem_range.2 (by have:=(Finset.mem_Icc.mp hk).2;omega))
               (fun _ _ _=> by positivity)
         _≤ 2:=by
             rw[geom_sum_eq (by norm_num)]
             have:0≤ ((1:ℝ)/2) ^(K+1):=by positivity
             rw[show(((1:ℝ)/2) ^(K+1) -1)/((1:ℝ)/2 -1)=2*(1 -((1:ℝ)/2) ^(K+1)) by ring]
             linarith
   _=32:=by ring
private lemma L_smooth_int_bound(X u:ℝ) (hX:Real.exp 10000≤ X) (hu_lo:X/2≤ u) (hu_hi:u≤ 2*X)
  (g:ℕ → ℂ) (hg_bd:∀n,‖g n‖≤ 1):
  let Y:=Real.exp (Real.sqrt (Real.log X))
  ∫ y in Set.Icc (Real.exp 2) u,
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖/(y ^2*Real.log y)≤
   128*Real.log X*(1/Real.log X ^(1/16:ℝ)):=by
 intro Y
 have hX_pos:0< X:=lt_of_lt_of_le (Real.exp_pos 10000) hX
 have hlogX_ge:10000≤ Real.log X:=by
  have:=Real.log_le_log (Real.exp_pos 10000) hX;rwa[Real.log_exp]at this
 have hlogX_pos:0< Real.log X:=by linarith
 have hsq_ge:100≤ Real.sqrt (Real.log X):=by
  rw[show(100:ℝ)=Real.sqrt 10000 by norm_num];exact Real.sqrt_le_sqrt hlogX_ge
 have hu_pos:0< u:=by linarith
 have he2_pos:0< Real.exp 2:=Real.exp_pos 2
 have hlogu_le:Real.log u≤ 2*Real.log X:=by
  have h1:=Real.log_le_log hu_pos hu_hi
  rw[Real.log_mul (by norm_num) hX_pos.ne']at h1
  have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  linarith
 have he2_le_u:Real.exp 2≤ u:=by
  have h1:Real.log (Real.exp 2)≤ Real.log u:=by
   rw[Real.log_exp]
   have h2:=Real.log_le_log (by linarith) hu_lo
   rw[Real.log_div hX_pos.ne' (by norm_num)]at h2
   have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
   linarith
  exact(Real.log_le_log_iff he2_pos hu_pos).1 h1
 have hpt:∀y∈Set.Icc (Real.exp 2) u,
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤ 16*y*Real.sqrt (Real.log X):=by
  intro y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  set N:=⌊y⌋₊
  set PY:=(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  set K:=Nat.log 2 N+2
  have h1:‖∑n∈Finset.Icc 1 N,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖≤
    ∑n∈Finset.Icc 1 N,∑p∈PY,Real.log (p:ℝ)*(∑k∈Finset.Icc 1 K,if p ^k∣n then (1:ℝ) else 0):=by
   refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn=> ?_)
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
   have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun p hp=>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
     exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))]
   calc ‖g n‖*∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),(n.factorization p:ℝ)*Real.log (p:ℝ)
       ≤ 1*∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),(n.factorization p:ℝ)*Real.log (p:ℝ):=by
         gcongr;exact hg_bd n
     _=∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),(n.factorization p:ℝ)*Real.log (p:ℝ):=one_mul _
     _≤∑p∈PY,(n.factorization p:ℝ)*Real.log (p:ℝ):=by
         refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _=>
           mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
         intro p hp
         have hmem:=(Finset.mem_filter.mp hp).1
         have hp_pr:=Nat.prime_of_mem_primeFactors hmem
         exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_pr.pos,Nat.le_floor (Finset.mem_filter.mp hp).2⟩,hp_pr⟩
     _≤∑p∈PY,Real.log (p:ℝ)*(∑k∈Finset.Icc 1 K,if p ^k∣n then (1:ℝ) else 0):=by
         refine Finset.sum_le_sum fun p hp=> ?_
         have hp_pr:=(Finset.mem_filter.mp hp).2
         rw[mul_comm]
         refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
         have hfac_le:n.factorization p≤ K:=by
           have h2p:2 ^n.factorization p≤ N:=
             (Nat.pow_le_pow_left hp_pr.two_le _).trans ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)).trans hnN)
           have:=Nat.le_log_of_pow_le (by norm_num:1< 2) h2p;omega
         have hsub_k:Finset.Icc 1 (n.factorization p)⊆(Finset.Icc 1 K).filter (fun k=> p ^k∣n):=by
           intro k hk;simp only[Finset.mem_Icc,Finset.mem_filter]at hk ⊢
           exact⟨⟨hk.1,hk.2.trans hfac_le⟩,(hp_pr.pow_dvd_iff_le_factorization (Nat.one_le_iff_ne_zero.1 hn1)).2 hk.2⟩
         rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
         have hcard:n.factorization p≤ ((Finset.Icc 1 K).filter (fun k=> p ^k∣n)).card:=by
           calc n.factorization p=(Finset.Icc 1 (n.factorization p)).card:=by simp
             _≤ _:=Finset.card_le_card hsub_k
         exact_mod_cast hcard
  refine h1.trans ?_
  have hswap:∑n∈Finset.Icc 1 N,∑p∈PY,Real.log (p:ℝ)*(∑k∈Finset.Icc 1 K,if p ^k∣n then (1:ℝ) else 0)=
    ∑p∈PY,Real.log (p:ℝ)*(∑k∈Finset.Icc 1 K,∑n∈Finset.Icc 1 N,if p ^k∣n then (1:ℝ) else 0):=by
   rw[Finset.sum_comm];refine Finset.sum_congr rfl fun p _=> by rw[← Finset.mul_sum,Finset.sum_comm]
  rw[hswap]
  have hY1:1≤ ⌊Y⌋₊:=Nat.le_floor (by
   have:(1:ℝ)≤ Y:=Real.one_le_exp (by positivity)
   exact_mod_cast this)
  calc∑p∈PY,Real.log (p:ℝ)*(∑k∈Finset.Icc 1 K,∑n∈Finset.Icc 1 N,if p ^k∣n then (1:ℝ) else 0)
      ≤∑p∈PY,Real.log (p:ℝ)*(2*y/(p:ℝ)):=by
        refine Finset.sum_le_sum fun p hp=> ?_
        have hp_pr:=(Finset.mem_filter.mp hp).2
        have hp2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
        have hcnt:∀k∈Finset.Icc 1 K,(∑n∈Finset.Icc 1 N,if p ^k∣n then (1:ℝ) else 0)≤ y/(p:ℝ) ^k:=by
          intro k _
          rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
          have hcard:((Finset.Icc 1 N).filter (fun n=> p ^k∣n)).card≤ N/p ^k:=by
            have hpk:0< p ^k:=pow_pos hp_pr.pos k
            have hle:=Finset.card_le_card_of_injOn
              (s:=(Finset.Icc 1 N).filter (fun n=> p ^k∣n))
              (t:=Finset.Icc 1 (N/p ^k))
              (fun n=> n/p ^k)
              (fun n hn=> by
                simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_Icc]at hn ⊢
                exact⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hpk,Nat.div_le_div_right hn.1.2⟩)
              (fun n₁ hn₁ n₂ hn₂ heq=> by
                simp only[Finset.mem_coe,Finset.mem_filter]at hn₁ hn₂;dsimp only at heq
                rw[← Nat.mul_div_cancel' hn₁.2,← Nat.mul_div_cancel' hn₂.2,heq])
            simpa[Nat.card_Icc] using hle
          have hle1:(((Finset.Icc 1 N).filter (fun n=> p ^k∣n)).card:ℝ)≤ ((N/p ^k:ℕ):ℝ):=by exact_mod_cast hcard
          have hle2:((N/p ^k:ℕ):ℝ)≤ y/(p:ℝ) ^k:=by
            rw[le_div_iff₀ (by positivity)]
            have h2:((N/p ^k:ℕ):ℝ)*((p ^k:ℕ):ℝ)≤ (N:ℝ):=by exact_mod_cast Nat.div_mul_le_self N (p ^k)
            push_cast at h2;exact h2.trans (Nat.floor_le hy_pos.le)
          exact hle1.trans hle2
        calc∑k∈Finset.Icc 1 K,∑n∈Finset.Icc 1 N,(if p ^k∣n then (1:ℝ) else 0)
            ≤∑k∈Finset.Icc 1 K,y/(p:ℝ) ^k:=Finset.sum_le_sum hcnt
          _=y*(1/(p:ℝ))*∑k∈Finset.Icc 1 K,((1:ℝ)/(p:ℝ)) ^(k -1):=by
              rw[Finset.mul_sum];refine Finset.sum_congr rfl fun k hk=> ?_
              have hk1:1≤ k:=(Finset.mem_Icc.mp hk).1
              rw[one_div_pow,mul_assoc,show(1/(p:ℝ))*(1/(p:ℝ) ^(k -1))=1/(p:ℝ) ^k by
                rw[mul_comm,one_div_mul_one_div,← pow_succ,Nat.sub_add_cancel hk1]]
              ring
          _≤ y*(1/(p:ℝ))*2:=by
              gcongr
              have hsub:Finset.Icc 1 K⊆(Finset.range (K+1)).image (fun j=> j+1):=by
                intro k hk;simp only[Finset.mem_Icc,Finset.mem_image,Finset.mem_range]at hk ⊢
                exact⟨k -1,by omega,by omega⟩
              calc∑k∈Finset.Icc 1 K,((1:ℝ)/(p:ℝ)) ^(k -1)
                  ≤∑k∈(Finset.range (K+1)).image (fun j=> j+1),((1:ℝ)/(p:ℝ)) ^(k -1):=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)
                _=∑j∈Finset.range (K+1),((1:ℝ)/(p:ℝ)) ^j:=by
                    rw[Finset.sum_image (fun _ _ _ _ h=> by omega)]
                    refine Finset.sum_congr rfl fun j _=> by simp
                _≤∑j∈Finset.range (K+1),((1:ℝ)/2) ^j:=
                    Finset.sum_le_sum fun j _=> pow_le_pow_left₀ (by positivity)
                      (one_div_le_one_div_of_le (by norm_num) hp2) j
                _≤ 2:=by
                    rw[geom_sum_eq (by norm_num)]
                    have:0≤ ((1:ℝ)/2) ^(K+1):=by positivity
                    rw[show(((1:ℝ)/2) ^(K+1) -1)/((1:ℝ)/2 -1)=2*(1 -((1:ℝ)/2) ^(K+1)) by ring]
                    linarith
          _=2*y/(p:ℝ):=by ring
    _=2*y*∑p∈PY,Real.log (p:ℝ)/(p:ℝ):=by
        rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=> by ring
    _≤ 2*y*(4*(Real.log (⌊Y⌋₊:ℝ)+2)):=by
        gcongr
        have hlogY_nn:0≤ Real.log (⌊Y⌋₊:ℝ):=Real.log_nonneg (by exact_mod_cast hY1)
        linarith[sum_log_prime_div_le_exact ⌊Y⌋₊ hY1]
    _≤ 16*y*Real.sqrt (Real.log X):=by
        have hlogY:Real.log (⌊Y⌋₊:ℝ)≤ Real.sqrt (Real.log X):=by
          have:=Real.log_le_log (by exact_mod_cast (by omega:0< ⌊Y⌋₊)) (Nat.floor_le (Real.exp_pos _).le)
          rwa[Real.log_exp]at this
        nlinarith
 have hint_dom:IntegrableOn (fun y:ℝ=> 16*Real.sqrt (Real.log X)/(y*Real.log y)) (Set.Icc (Real.exp 2) u):=by
  have hcont:ContinuousOn (fun y:ℝ=> 16*Real.sqrt (Real.log X)/(y*Real.log y)) (Set.Icc (Real.exp 2) u):=by
   refine ContinuousOn.div continuousOn_const (continuousOn_id.mul (Real.continuousOn_log.mono fun y hy=> (lt_of_lt_of_le he2_pos hy.1).ne')) fun y hy=> ?_
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
   exact(mul_pos hy_pos (by linarith)).ne'
  exact hcont.integrableOn_Icc
 have hint_lhs:IntegrableOn (fun y:ℝ=>
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*
    ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
     (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖/(y ^2*Real.log y)) (Set.Icc (Real.exp 2) u):=by
  refine hint_dom.mono' ?_ ?_
  ·have hm:Measurable (fun y:ℝ=>
     ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*
      ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
       (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖):=
    (measurable_of_countable (fun N:ℕ=>
     ‖∑n∈Finset.Icc 1 N,g n*
      ((∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),
       (n.factorization p:ℝ)*Real.log (p:ℝ):ℝ):ℂ)‖)).comp Nat.measurable_floor
   exact(hm.div ((measurable_id.pow_const 2).mul Real.measurable_log)).aestronglyMeasurable
  ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
   rw[Real.norm_of_nonneg (by positivity)]
   calc ‖∑n∈Finset.Icc 1 ⌊y⌋₊,_‖/(y ^2*Real.log y)
       ≤ (16*y*Real.sqrt (Real.log X))/(y ^2*Real.log y):=
         div_le_div_of_nonneg_right (hpt y hy) (by positivity)
     _=16*Real.sqrt (Real.log X)/(y*Real.log y):=by field_simp[hy_pos.ne',(by linarith:Real.log y≠0)]
 calc ∫ y in Set.Icc (Real.exp 2) u,‖∑n∈Finset.Icc 1 ⌊y⌋₊,_‖/(y ^2*Real.log y)
     ≤ ∫ y in Set.Icc (Real.exp 2) u,16*Real.sqrt (Real.log X)/(y*Real.log y):=by
       refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Icc fun y hy=> ?_
       have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
       have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
       calc ‖∑n∈Finset.Icc 1 ⌊y⌋₊,_‖/(y ^2*Real.log y)
           ≤ (16*y*Real.sqrt (Real.log X))/(y ^2*Real.log y):=
             div_le_div_of_nonneg_right (hpt y hy) (by positivity)
         _=16*Real.sqrt (Real.log X)/(y*Real.log y):=by field_simp[hy_pos.ne',(by linarith:Real.log y≠0)]
   _=16*Real.sqrt (Real.log X)*∫ y in Set.Icc (Real.exp 2) u,(y*Real.log y)⁻¹:=by
       rw[← integral_const_mul];refine setIntegral_congr_fun measurableSet_Icc fun y _=> by ring
   _=16*Real.sqrt (Real.log X)*(Real.log (Real.log u) -Real.log 2):=by
       congr 1
       rw[MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he2_le_u]
       have hderiv:∀y∈Set.uIcc (Real.exp 2) u,
           HasDerivAt (fun t=> Real.log (Real.log t)) (y*Real.log y)⁻¹ y:=by
         intro y hy
         rw[Set.uIcc_of_le he2_le_u]at hy
         have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
         have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
         have h1:=(Real.hasDerivAt_log (by linarith:Real.log y≠0)).comp y (Real.hasDerivAt_log hy_pos.ne')
         simpa only[Function.comp_def,mul_inv,mul_comm] using h1
       have hint:IntervalIntegrable (fun y:ℝ=> (y*Real.log y)⁻¹) volume (Real.exp 2) u:=by
         have hcont:ContinuousOn (fun y:ℝ=> (y*Real.log y)⁻¹) (Set.Icc (Real.exp 2) u):=by
           refine ContinuousOn.inv₀ (continuousOn_id.mul (Real.continuousOn_log.mono fun y hy=> (lt_of_lt_of_le he2_pos hy.1).ne')) fun y hy=> ?_
           have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
           have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
           exact(mul_pos hy_pos (by linarith)).ne'
         exact hcont.intervalIntegrable_of_Icc he2_le_u
       rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,Real.log_exp]
   _≤ 16*Real.sqrt (Real.log X)*Real.log (2*Real.log X):=by
       gcongr
       have hlog2_pos:0< Real.log 2:=Real.log_pos (by norm_num)
       have hlogu_pos:0< Real.log u:=by
         have:=Real.log_le_log he2_pos he2_le_u;rw[Real.log_exp]at this;linarith
       linarith[Real.log_le_log hlogu_pos hlogu_le]
   _≤ 128*Real.log X*(1/Real.log X ^(1/16:ℝ)):=by
       have hlog2L:Real.log (2*Real.log X)≤ 8*Real.log X ^(1/4:ℝ):=by
         have h1:Real.log (Real.log X ^(1/4:ℝ))≤ Real.log X ^(1/4:ℝ):=by
           linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogX_pos (1/4:ℝ))]
         rw[Real.log_rpow hlogX_pos]at h1
         rw[Real.log_mul (by norm_num) hlogX_pos.ne']
         have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
         have hr1:(1:ℝ)≤ Real.log X ^(1/4:ℝ):=Real.one_le_rpow (by linarith) (by norm_num)
         linarith
       have hmul_pow:Real.sqrt (Real.log X)*Real.log X ^(1/4:ℝ)≤
           Real.log X*(1/Real.log X ^(1/16:ℝ)):=by
         rw[Real.sqrt_eq_rpow,← Real.rpow_add hlogX_pos,mul_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _),
             ← Real.rpow_add hlogX_pos]
         calc Real.log X ^((1/2:ℝ)+1/4+1/16)≤ Real.log X ^(1:ℝ):=
               Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
           _=Real.log X:=Real.rpow_one _
       calc 16*Real.sqrt (Real.log X)*Real.log (2*Real.log X)
           ≤ 16*Real.sqrt (Real.log X)*(8*Real.log X ^(1/4:ℝ)):=by gcongr
         _=128*(Real.sqrt (Real.log X)*Real.log X ^(1/4:ℝ)):=by ring
         _≤ 128*(Real.log X*(1/Real.log X ^(1/16:ℝ))):=by gcongr
         _=128*Real.log X*(1/Real.log X ^(1/16:ℝ)):=by ring
private lemma prod_h_primeFactors_eq(h:ℕ → ℂ) (hh1:h 1=1)
  (hhmul:∀m n:ℕ,h (m*n)=h m*h n) (n:ℕ) (hn:1≤ n):
  ∏p∈n.primeFactors,(h p) ^(n.factorization p)=h n:=by
 have hpow:∀(a:ℕ) (k:ℕ),h (a ^k)=(h a) ^k:=by
  intro a k;induction k with
  | zero=> simp[hh1]
  | succ m ih=> rw[pow_succ,hhmul,ih,pow_succ]
 have hprod:∀(S:Finset ℕ) (f:ℕ → ℕ),h (∏p∈S,f p)=∏p∈S,h (f p):=by
  intro S f;induction S using Finset.induction_on with
  | empty=> simp[hh1]
  | insert a s ha ih=> rw[Finset.prod_insert ha,Finset.prod_insert ha,hhmul,ih]
 conv_rhs=> rw[← Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.1 hn)]
 rw[Finsupp.prod,Nat.support_factorization,hprod]
 exact Finset.prod_congr rfl fun p _=> (hpow p (n.factorization p)).symm
private lemma F_gt_bounds
  (X:ℝ) (hX:Real.exp 10000≤ X)
  (h:ℕ → ℂ) (hh1:h 1=1) (hhmul:∀m n:ℕ,h (m*n)=h m*h n) (hhbnd:∀n:ℕ,‖h n‖≤ 1)
  (M₀:ℝ)
  (hM₀_min:∀τ:ℝ,|τ| ≤ X/4 →
   M₀≤∑p∈(Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 -(h p*Complex.exp (-Complex.I*τ*Real.log (p:ℝ))).re)/(p:ℝ)):
  let L:=Real.log X
  let Y:=Real.exp (Real.sqrt L)
  let P_gt:=(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ))
  let f_gt:ℕ → ℂ:=fun n=> if isSmoothP P_gt n then h n else 0
  (Summable (fun n:ℕ=> ‖f_gt n‖/(n:ℝ))∧
   (∑' n:ℕ,‖f_gt n‖/(n:ℝ))≤ Real.exp 30*(L/Real.log Y))∧
  (∀α t:ℝ,1/(2*L)≤ α → α≤ 1/(10*L ^(3/4:ℝ)) → |t| ≤ L/2 →
   let D_le:ℝ:=∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
    (1 -(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re)/(p:ℝ)
   ‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
    Real.exp 50*(L/Real.log Y)*(Real.exp (-(M₀ -D_le -1))+L ^(-(1/4:ℝ)))∧
   ‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
    Real.exp 70*(1/α)/Real.log Y):=by
 intro L Y P_gt f_gt
 have hX_pos:0< X:=lt_of_lt_of_le (Real.exp_pos 10000) hX
 have hL_ge:10000≤ L:=by have:=Real.log_le_log (Real.exp_pos 10000) hX;rwa[Real.log_exp]at this
 have hL_pos:0< L:=by linarith
 have hsq_ge:100≤ Real.sqrt L:=by rw[show(100:ℝ)=Real.sqrt 10000 by norm_num];exact Real.sqrt_le_sqrt hL_ge
 have hlogY:Real.log Y=Real.sqrt L:=Real.log_exp _
 have hlogY_pos:0< Real.log Y:=by linarith
 have hY_ge:Real.exp 100≤ Y:=Real.exp_le_exp.2 hsq_ge
 have hP_pr:∀p∈P_gt,Nat.Prime p:=fun p hp=> (Finset.mem_filter.mp hp).2.1
 have hP_ge5:∀p∈P_gt,5≤ p:=fun p hp=> by
  have hgt:Y< (p:ℝ):=(Finset.mem_filter.mp hp).2.2
  have h100:(100:ℝ)≤ Y:=(by linarith[Real.add_one_le_exp (100:ℝ)]:(100:ℝ)≤ Real.exp 100).trans hY_ge
  have:(5:ℝ)< (p:ℝ):=by linarith
  exact_mod_cast this.le
 have hsum_Pgt_le:∑p∈P_gt,(1:ℝ)/(p:ℝ)≤ Real.log (L/Real.log Y)+25:=by
  have hsub1:P_gt⊆(Finset.Icc 1 ⌊2*X⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime:=by
   intro p hp
   simp only[P_gt,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc]at hp ⊢
   refine⟨⟨hp.1,hp.2.1⟩,fun hle=> ?_⟩
   have h1:(p:ℝ)≤ Y:=(Nat.cast_le.2 hle.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
   linarith[hp.2.2]
  have hY_le_2X:Y≤ 2*X:=by
   have h1:Real.sqrt L≤ L:=by
    have hsq:Real.sqrt L*Real.sqrt L=L:=Real.mul_self_sqrt hL_pos.le
    nlinarith
   exact(Real.exp_le_exp.2 h1).trans (by rw[Real.exp_log hX_pos];linarith)
  have hsub2:(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime⊆(Finset.Icc 1 ⌊2*X⌋₊).filter Nat.Prime:=by
   intro p hp;simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
   exact⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono hY_le_2X)⟩,hp.2⟩
  have h1:∑p∈P_gt,(1:ℝ)/(p:ℝ)≤
    (∑p∈(Finset.Icc 1 ⌊2*X⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) -
    (∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)):=by
   have hle:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ)) hsub1 (fun _ _ _=> by positivity)
   linarith[Finset.sum_sdiff hsub2 (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ))]
  have hN2X:3≤ ⌊2*X⌋₊:=Nat.le_floor (by
   have:(10000:ℝ)≤ X:=(by linarith[Real.add_one_le_exp (10000:ℝ)]:(10000:ℝ)≤ Real.exp 10000).trans hX
   norm_num;linarith)
  have hup:=mertens_second_upper ⌊2*X⌋₊ hN2X
  have hlo:=mertens_lower_Icc Y hY_ge
  have hlog2X:Real.log (Real.log (⌊2*X⌋₊:ℝ))≤ Real.log L+1:=by
   have h1':Real.log (⌊2*X⌋₊:ℝ)≤ 2*L:=by
    have h2:Real.log (⌊2*X⌋₊:ℝ)≤ Real.log (2*X):=
     Real.log_le_log (by exact_mod_cast (by omega:0< ⌊2*X⌋₊)) (Nat.floor_le (by linarith))
    rw[Real.log_mul (by norm_num) hX_pos.ne']at h2
    have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
    linarith
   have h2':Real.log (Real.log (⌊2*X⌋₊:ℝ))≤ Real.log (2*L):=
    Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega:1< ⌊2*X⌋₊))) h1'
   rw[Real.log_mul (by norm_num) hL_pos.ne']at h2'
   have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
   linarith
  rw[Real.log_div hL_pos.ne' (by linarith[hlogY,hsq_ge])]
  linarith
 have hsum_inv_sq_Pgt:∑p∈P_gt,(4:ℝ)/(p:ℝ) ^2≤ 4:=by
  have h1:∑p∈P_gt,(4:ℝ)/(p:ℝ) ^2=4*∑p∈P_gt,(1:ℝ)/(p:ℝ) ^2:=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun _ _=> by ring
  rw[h1]
  have h2:∑p∈P_gt,(1:ℝ)/(p:ℝ) ^2≤ 1:=by
   calc∑p∈P_gt,(1:ℝ)/(p:ℝ) ^2
       ≤∑n∈Finset.Icc 2 ⌊2*X⌋₊,(1:ℝ)/(n:ℝ) ^2:=
         Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>
           Finset.mem_Icc.2 ⟨(hP_pr p hp).two_le,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
           (fun _ _ _=> by positivity)
     _≤∑n∈Finset.Icc 2 ⌊2*X⌋₊,((1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ)):=by
         refine Finset.sum_le_sum fun n hn=> ?_
         have hn2:2≤ n:=(Finset.mem_Icc.mp hn).1
         have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
         have hnm1_pos:(0:ℝ)< ((n -1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n -1)
         have hcast:((n -1:ℕ):ℝ)=(n:ℝ) -1:=by rw[Nat.cast_sub (by omega),Nat.cast_one]
         rw[show(1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ)=1/(((n -1:ℕ):ℝ)*(n:ℝ)) by
           field_simp[hnm1_pos.ne',hn_pos.ne'];linarith]
         exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
     _≤ 1:=by
         clear h1 hsum_Pgt_le
         set M:=⌊2*X⌋₊
         induction M with
         | zero=> simp
         | succ m _=>
           by_cases hm:m< 1
           · have:m=0:=by omega
             subst this;simp
           · have htelesc:∀K:ℕ,1≤ K →
                 ∑n∈Finset.Icc 2 K,((1:ℝ)/((n -1:ℕ):ℝ) -1/(n:ℝ))=1 -1/(K:ℝ):=by
               intro K hK;induction K with
               | zero=> omega
               | succ k ihk=>
                 by_cases hk:k=0
                 · subst hk;simp
                 · have hI:Finset.Icc 2 (k+1)=insert (k+1) (Finset.Icc 2 k):=by
                     ext j;simp only[Finset.mem_Icc,Finset.mem_insert];omega
                   rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ihk (by omega)]
                   simp only[Nat.add_sub_cancel];ring
             rw[htelesc (m+1) (by omega)]
             have:0≤ (1:ℝ)/((m+1:ℕ):ℝ):=by positivity
             linarith
  linarith
 have hfgt_part1:Summable (fun n:ℕ=> ‖f_gt n‖/(n:ℝ))∧
   (∑' n:ℕ,‖f_gt n‖/(n:ℝ))≤ Real.exp 30*(L/Real.log Y):=by
  let a1:ℕ → ℂ:=fun n=> if n=0 then 0 else ((1/(n:ℝ):ℝ):ℂ)
  have ha1_sum:∀p∈P_gt,Summable (fun k:ℕ=> ‖a1 (p ^k)‖):=fun p hp=> by
   have hp_pr:=hP_pr p hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
   have hgeom:=summable_geometric_of_lt_one (by positivity:(0:ℝ)≤ 1/(p:ℝ))
    (by rw[div_lt_one hp_pos];exact_mod_cast hp_pr.one_lt)
   refine hgeom.congr fun k=> ?_
   have hne:p ^k≠0:=pow_ne_zero k hp_pr.ne_zero
   simp only[a1,if_neg hne,Complex.norm_real,Nat.cast_pow,one_div_pow]
   exact(Real.norm_of_nonneg (by positivity)).symm
  rcases euler_prod_eq_tsum P_gt hP_pr a1 (by simp[a1]) (fun m n _=> by
   by_cases hm:m=0
   ·subst hm;simp[a1]
   ·by_cases hn:n=0
    ·subst hn;simp[a1]
    ·simp only[a1,if_neg hm,if_neg hn,if_neg (mul_ne_zero hm hn),Nat.cast_mul,one_div_mul_one_div_rev]
     push_cast;ring) ha1_sum with⟨hsum_a1,hprod_a1⟩
  have hsum_f:Summable (fun n:ℕ=> ‖f_gt n‖/(n:ℝ)):=by
   refine hsum_a1.of_nonneg_of_le (fun _=> by positivity) fun n=> ?_
   by_cases hsm:isSmoothP P_gt n
   ·have hn0:n≠0:=Nat.one_le_iff_ne_zero.1 hsm.1
    simp only[f_gt,if_pos hsm,a1,if_neg hn0,Complex.norm_real,
     Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
    exact div_le_div_of_nonneg_right (hhbnd n) (Nat.cast_nonneg n)
   ·simp[f_gt,hsm]
  refine⟨hsum_f,?_⟩
  have hle_a1:(∑' n:ℕ,‖f_gt n‖/(n:ℝ))≤∑' n:ℕ,if isSmoothP P_gt n then ‖a1 n‖ else 0:=by
   refine Summable.tsum_le_tsum (fun n=> ?_) hsum_f hsum_a1
   by_cases hsm:isSmoothP P_gt n
   ·have hn0:n≠0:=Nat.one_le_iff_ne_zero.1 hsm.1
    simp only[f_gt,if_pos hsm,a1,if_neg hn0,Complex.norm_real,
     Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
    exact div_le_div_of_nonneg_right (hhbnd n) (Nat.cast_nonneg n)
   ·simp[f_gt,hsm]
  have hre_eq:(∑' n:ℕ,if isSmoothP P_gt n then ‖a1 n‖ else 0)=
    (∏p∈P_gt,∑' k:ℕ,a1 (p ^k)).re:=by
   rw[hprod_a1,Complex.re_tsum (Summable.of_norm (hsum_a1.congr fun n=> by split_ifs<;> simp))]
   refine tsum_congr fun n=> ?_
   by_cases hsm:isSmoothP P_gt n
   ·simp only[if_pos hsm,a1,if_neg (Nat.one_le_iff_ne_zero.1 hsm.1),Complex.ofReal_re,Complex.norm_real,
     Real.norm_of_nonneg (by positivity:(0:ℝ)≤ 1/(n:ℝ))]
   ·simp[hsm]
  have hprod_le:‖∏p∈P_gt,∑' k:ℕ,a1 (p ^k)‖≤ Real.exp 30*(L/Real.log Y):=by
   rw[norm_prod]
   calc∏p∈P_gt,‖∑' k:ℕ,a1 (p ^k)‖
       ≤∏p∈P_gt,Real.exp ((1:ℝ)/(p:ℝ)+4/(p:ℝ) ^2):=by
         refine Finset.prod_le_prod (fun _ _=> norm_nonneg _) fun p hp=> ?_
         have hp_pr:=hP_pr p hp
         have hp2:(2:ℝ)≤ (p:ℝ):=by exact_mod_cast hp_pr.two_le
         have hpos1:0< 1 -1/(p:ℝ):=by
           have:1/(p:ℝ)≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
           linarith
         have hnorm_le:‖∑' k:ℕ,a1 (p ^k)‖≤ (1 -1/(p:ℝ))⁻¹:=by
           calc ‖∑' k:ℕ,a1 (p ^k)‖≤∑' k:ℕ,‖a1 (p ^k)‖:=norm_tsum_le_tsum_norm (ha1_sum p hp)
             _=∑' k:ℕ,((1:ℝ)/(p:ℝ)) ^k:=tsum_congr fun k=> by
                 have hne:p ^k≠0:=pow_ne_zero k hp_pr.ne_zero
                 simp only[a1,if_neg hne,Complex.norm_real,Nat.cast_pow,one_div_pow]
                 exact Real.norm_of_nonneg (by positivity)
             _=(1 -1/(p:ℝ))⁻¹:=tsum_geometric_of_lt_one (by positivity) (by linarith)
         refine hnorm_le.trans ?_
         rw[inv_le_iff_one_le_mul₀' hpos1]
         have hexp:=Real.add_one_le_exp ((1:ℝ)/(p:ℝ)+4/(p:ℝ) ^2)
         have hmul:1≤ (1 -1/(p:ℝ))*(1+1/(p:ℝ)+4/(p:ℝ) ^2):=by
           have hrew:(1 -1/(p:ℝ))*(1+1/(p:ℝ)+4/(p:ℝ) ^2)=
               1+(3*(p:ℝ) -4)/(p:ℝ) ^3:=by field_simp[(by linarith:(p:ℝ)≠0)];ring
           rw[hrew];have:0≤ (3*(p:ℝ) -4)/(p:ℝ) ^3:=div_nonneg (by linarith) (by positivity);linarith
         exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith) hpos1.le)
     _=Real.exp (∑p∈P_gt,((1:ℝ)/(p:ℝ)+4/(p:ℝ) ^2)):=(Real.exp_sum _ _).symm
     _≤ Real.exp (Real.log (L/Real.log Y)+30):=by
         rw[Finset.sum_add_distrib];exact Real.exp_le_exp.2 (by linarith)
     _=Real.exp 30*(L/Real.log Y):=by
         rw[Real.exp_add,Real.exp_log (div_pos hL_pos (by linarith[hlogY,hsq_ge]))];ring
  exact hle_a1.trans (hre_eq▸(Complex.re_le_norm _).trans hprod_le)
 refine⟨hfgt_part1,?_⟩
 intro α t hα_lo hα_hi ht D_le
 have hα_pos:0< α:=lt_of_lt_of_le (by positivity) hα_lo
 have hα_le1:α≤ 1:=hα_hi.trans (by
  rw[div_le_one (by positivity)]
  have:(1:ℝ)≤ L ^(3/4:ℝ):=Real.one_le_rpow (by linarith) (by norm_num)
  linarith)
 have hfgt0:f_gt 0=0:=by simp[f_gt,isSmoothP]
 have hFgt_euler:∀σ u:ℝ,1≤ σ →
   ‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-((σ:ℂ)+Complex.I*u))‖≤
    Real.exp (∑p∈P_gt,((h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re*(p:ℝ) ^(-σ)+
     4/(p:ℝ) ^2)):=by
  intro σ u hσ
  set s:ℂ:=(σ:ℂ)+Complex.I*u
  have hs_re:1≤ s.re:=by simp[s,hσ]
  have hs_ne:-s≠0:=by intro h0;have:=congrArg Complex.re h0;simp[s]at this;linarith
  have ha_mul:∀m n:ℕ,Nat.Coprime m n →
    (h (m*n)*((m*n:ℕ):ℂ) ^(-s))=(h m*((m:ℝ):ℂ) ^(-s))*(h n*((n:ℝ):ℂ) ^(-s)):=by
   intro m n _
   by_cases hm:m=0
   ·subst hm;simp[Complex.zero_cpow hs_ne]
   ·by_cases hn:n=0
    ·subst hn;simp[Complex.zero_cpow hs_ne]
    ·rw[hhmul m n,Nat.cast_mul,← Complex.ofReal_natCast m,← Complex.ofReal_natCast n,
       Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)];ring
  have ha_sum:∀p∈P_gt,Summable (fun k:ℕ=> ‖h (p ^k)*(((p ^k:ℕ):ℝ):ℂ) ^(-s)‖):=fun p hp=> by
   have hp_pr:=hP_pr p hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
   have hgeom:=summable_geometric_of_lt_one (by positivity:(0:ℝ)≤ 1/(p:ℝ))
    (by rw[div_lt_one hp_pos];exact_mod_cast hp_pr.one_lt)
   refine hgeom.of_nonneg_of_le (fun _=> norm_nonneg _) fun k=> ?_
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos hp_pr.pos k:(0:ℝ)< ((p ^k:ℕ):ℝ))]
   have hre:(-s).re=-σ:=by simp[s]
   rw[hre,Nat.cast_pow,one_div_pow]
   have hpow_le:((p:ℝ) ^k) ^(-σ)≤ ((p:ℝ)⁻¹) ^k:=by
    rw[← Real.rpow_natCast ((p:ℝ)) k,← Real.rpow_mul hp_pos.le,← Real.rpow_neg_one (p:ℝ),
      ← Real.rpow_natCast _ k,← Real.rpow_mul hp_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pr.one_lt.le) (by nlinarith[Nat.cast_nonneg (α:=ℝ) k])
   calc ‖h (p ^k)‖*((p:ℝ) ^k) ^(-σ)≤ 1*((p:ℝ)⁻¹) ^k:=
         mul_le_mul (hhbnd _) hpow_le (by positivity) zero_le_one
     _=1/(p:ℝ) ^k:=by rw[one_mul,inv_pow,one_div]
  have heul:=euler_prod_eq_tsum P_gt hP_pr (fun n=> h n*((n:ℝ):ℂ) ^(-s)) (by simp[hh1]) ha_mul ha_sum
  have htsum_eq:(∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-s))=
    ∏p∈P_gt,∑' k:ℕ,h (p ^k)*((p:ℝ):ℂ) ^(-(k:ℂ)*s):=by
   have h1:(fun b:ℕ=> f_gt b*((b:ℝ):ℂ) ^(-s))=
     fun b=> if isSmoothP P_gt b then h b*((b:ℝ):ℂ) ^(-s) else 0:=by
    funext b;simp only[f_gt];split_ifs<;> simp
   rw[h1,← heul.2]
   refine Finset.prod_congr rfl fun p hp=> tsum_congr fun k=> ?_
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast (hP_pr p hp).pos
   congr 1
   rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp_pos k).ne'),
     Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
     ← Complex.ofReal_log (pow_pos hp_pos k).le,← Complex.ofReal_log hp_pos.le,Real.log_pow]
   congr 1;push_cast;ring
  rw[htsum_eq,norm_prod,Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _=> norm_nonneg _) fun p hp=> ?_
  have hp_pr:=hP_pr p hp
  have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
  have hb:=(euler_factor_bounds p hp_pr (hP_ge5 p hp) h hh1 hhbnd s hs_re).2.2 hs_re
  have hre_eq:(h p*((p:ℝ):ℂ) ^(-s)).re=
    (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re*(p:ℝ) ^(-σ):=by
   have hcp:((p:ℝ):ℂ) ^(-s)=(((p:ℝ) ^(-σ):ℝ):ℂ)*Complex.exp (-Complex.I*u*Real.log (p:ℝ)):=by
    rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),← Complex.ofReal_log hp_pos.le,
      Real.rpow_def_of_pos hp_pos (-σ)]
    have heq:(Real.log (p:ℝ):ℂ)*-s=
      ((Real.log (p:ℝ)*-σ:ℝ):ℂ)+(-Complex.I*u*Real.log (p:ℝ)):=by simp[s];push_cast;ring
    rw[heq,Complex.exp_add,Complex.ofReal_exp]
   rw[hcp,← mul_assoc,mul_comm (h p),mul_assoc,Complex.re_ofReal_mul,mul_comm]
  rwa[hre_eq]at hb
 constructor
 ·
  set T_loc:ℝ:=1/(4*Real.sqrt L)
  have hTloc_pos:0< T_loc:=by positivity
  have hbd_loc:∀u:ℝ,|u -t| ≤ T_loc/2 →
    ‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+Complex.I*u))‖≤
     Real.exp 50*(L/Real.log Y)*Real.exp (-(M₀ -D_le -1)):=by
   intro u hu
   have hu_abs:|u| ≤ X/4:=by
    have h1:|u| ≤ |t| +|u -t|:=by simpa[sub_add_cancel] using abs_add_le t (u -t)
    have hL_le:L≤ X/4:=by
     have h4:=Real.sum_le_exp_of_nonneg hL_pos.le 3
     simp[Finset.sum_range_succ,Nat.factorial]at h4
     rw[Real.exp_log hX_pos]at h4;nlinarith
    have hT_le:T_loc/2≤ 1:=by
     have:T_loc≤ 1:=div_le_one_of_le₀ (by linarith) (by positivity)
     linarith
    linarith
   have hDle_diff:
     (∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ)) -D_le≤ 1:=by
    rw[show(∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ)) -D_le=
      ∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
       ((h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re -
        (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ) by
     simp only[D_le,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun _ _=> by ring]
    have hpt:∀p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      ((h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re -
       (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ)≤
      |u -t| *(Real.log (p:ℝ)/(p:ℝ)):=by
     intro p hp
     have hp_pr:=(Finset.mem_filter.mp hp).2
     have h1:(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re -
       (h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re≤
       ‖h p*(Complex.exp (-Complex.I*t*Real.log (p:ℝ)) -
        Complex.exp (-Complex.I*u*Real.log (p:ℝ)))‖:=by
      rw[← Complex.sub_re,← mul_sub];exact Complex.re_le_norm _
     have h2:‖Complex.exp (-Complex.I*t*Real.log (p:ℝ)) -
       Complex.exp (-Complex.I*u*Real.log (p:ℝ))‖≤ |u -t| *Real.log (p:ℝ):=by
      set θ₁:=-t*Real.log (p:ℝ)
      set θ₂:=-u*Real.log (p:ℝ)
      have h3:Complex.exp (-Complex.I*t*Real.log (p:ℝ)) -
        Complex.exp (-Complex.I*u*Real.log (p:ℝ))=
        Complex.exp ((θ₂:ℂ)*I)*(Complex.exp (((θ₁ -θ₂:ℝ):ℂ)*I) -1):=by
       rw[mul_sub,mul_one,← Complex.exp_add]
       congr 1<;> congr 1<;> simp only[θ₁,θ₂]<;> push_cast<;> ring
      rw[h3,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
      have h4:Complex.exp (((θ₁ -θ₂:ℝ):ℂ)*I) -1=
        Complex.exp ((((θ₁ -θ₂)/2:ℝ):ℂ)*I)*(2*I*(Real.sin ((θ₁ -θ₂)/2):ℂ)):=by
       have hsin:Complex.exp ((((θ₁ -θ₂)/2:ℝ):ℂ)*I) -
         Complex.exp (((-((θ₁ -θ₂)/2):ℝ):ℂ)*I)=2*I*(Real.sin ((θ₁ -θ₂)/2):ℂ):=by
        rw[Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
          ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
        push_cast;ring
       rw[← hsin,mul_sub,← Complex.exp_add,← Complex.exp_add]
       have ha:(((θ₁ -θ₂)/2:ℝ):ℂ)*I+(((θ₁ -θ₂)/2:ℝ):ℂ)*I=((θ₁ -θ₂:ℝ):ℂ)*I:=by
        push_cast;ring
       have hb:(((θ₁ -θ₂)/2:ℝ):ℂ)*I+(((-((θ₁ -θ₂)/2):ℝ):ℂ)*I)=0:=by
        push_cast;ring
       rw[ha,hb,Complex.exp_zero]
      rw[h4,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_mul,
        Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have h7:|Real.sin ((θ₁ -θ₂)/2)| ≤ |(θ₁ -θ₂)/2|:=Real.abs_sin_le_abs
      rw[abs_div,abs_of_pos (by norm_num:(0:ℝ)< 2)]at h7
      have h8:|θ₁ -θ₂| =|u -t| *Real.log (p:ℝ):=by
       simp only[θ₁,θ₂]
       rw[show-t*Real.log (p:ℝ) - -u*Real.log (p:ℝ)=(u -t)*Real.log (p:ℝ) by ring,
         abs_mul,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))]
      linarith
     have h3:‖h p*(Complex.exp (-Complex.I*t*Real.log (p:ℝ)) -
       Complex.exp (-Complex.I*u*Real.log (p:ℝ)))‖≤ |u -t| *Real.log (p:ℝ):=by
      rw[norm_mul]
      calc ‖h p‖*‖_‖≤ 1*(|u -t| *Real.log (p:ℝ)):=
            mul_le_mul (hhbnd p) h2 (norm_nonneg _) zero_le_one
        _=|u -t| *Real.log (p:ℝ):=one_mul _
     calc _≤ (|u -t| *Real.log (p:ℝ))/(p:ℝ):=div_le_div_of_nonneg_right (h1.trans h3) (Nat.cast_nonneg p)
       _=|u -t| *(Real.log (p:ℝ)/(p:ℝ)):=by ring
    have hY1:1≤ ⌊Y⌋₊:=Nat.le_floor (by
     have:(1:ℝ)≤ Y:=Real.one_le_exp (by positivity)
     exact_mod_cast this)
    calc∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,_
        ≤∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,|u -t| *(Real.log (p:ℝ)/(p:ℝ)):=Finset.sum_le_sum hpt
      _=|u -t| *∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ):=by rw[← Finset.mul_sum]
      _≤ (T_loc/2)*(4*(Real.log (⌊Y⌋₊:ℝ)+2)):=
          mul_le_mul hu (by
            have hlogY_nn:0≤ Real.log (⌊Y⌋₊:ℝ):=Real.log_nonneg (by exact_mod_cast hY1)
            linarith[sum_log_prime_div_le_exact ⌊Y⌋₊ hY1])
            (Finset.sum_nonneg fun p hp=> div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p))
            (by positivity)
      _≤ (1/(8*Real.sqrt L))*(8*Real.sqrt L):=by
          have hlogY_le:Real.log (⌊Y⌋₊:ℝ)≤ Real.sqrt L:=by
            have:=Real.log_le_log (by exact_mod_cast (by omega:0< ⌊Y⌋₊)) (Nat.floor_le (Real.exp_pos _).le)
            rwa[Real.log_exp]at this
          have hT:T_loc/2=1/(8*Real.sqrt L):=by simp only[T_loc];ring
          rw[hT];exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=1:=by field_simp[(by linarith:Real.sqrt L≠0)]
   have hD_Pgt:M₀ -D_le -1≤∑p∈P_gt,
     (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ):=by
    have hM_u:=hM₀_min u hu_abs
    have hsub_u:(Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime⊆(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime∪P_gt:=by
     intro p hp
     simp only[Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,P_gt]at hp ⊢
     by_cases hpY:(p:ℝ)≤ Y
     ·left;exact⟨⟨hp.1.1,Nat.le_floor hpY⟩,hp.2⟩
     ·right;exact⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono (by linarith))⟩,hp.2,lt_of_not_ge hpY⟩
    have hnn:∀p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime∪P_gt,
      0≤ (1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ):=fun p _=> by
     have hre:(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re≤ 1:=by
      calc _≤ ‖h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))‖:=Complex.re_le_norm _
        _=‖h p‖*‖Complex.exp (((-u*Real.log (p:ℝ):ℝ):ℂ)*I)‖:=by rw[norm_mul];congr 3;push_cast;ring
        _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
        _≤ 1:=by linarith[hhbnd p]
     exact div_nonneg (by linarith) (Nat.cast_nonneg p)
    have hdisj:Disjoint ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime) P_gt:=by
     rw[Finset.disjoint_left];intro p h1 h2
     simp only[Finset.mem_filter,Finset.mem_Icc,P_gt]at h1 h2
     have:(p:ℝ)≤ Y:=(Nat.cast_le.2 h1.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
     linarith[h2.2.2]
    have hsum_le:=Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun p hp _=> hnn p hp)
    rw[Finset.sum_union hdisj]at hsum_le
    linarith
   have he1:=hFgt_euler 1 u le_rfl
   have he1':‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+Complex.I*u))‖≤
     Real.exp (∑p∈P_gt,((h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re*(p:ℝ) ^(-1:ℝ)+
      4/(p:ℝ) ^2)):=by simpa using he1
   refine he1'.trans ?_
   rw[Finset.sum_add_distrib]
   have hre_sum:∑p∈P_gt,(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re*(p:ℝ) ^(-1:ℝ)=
     (∑p∈P_gt,(1:ℝ)/(p:ℝ)) -
     ∑p∈P_gt,(1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ):=by
    rw[← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _=> ?_
    rw[Real.rpow_neg_one];ring
   rw[hre_sum]
   calc Real.exp ((∑p∈P_gt,(1:ℝ)/(p:ℝ)) -
           (∑p∈P_gt,(1 -(h p*Complex.exp (-Complex.I*u*Real.log (p:ℝ))).re)/(p:ℝ))+
           ∑p∈P_gt,(4:ℝ)/(p:ℝ) ^2)
       ≤ Real.exp (Real.log (L/Real.log Y)+50 -(M₀ -D_le -1)):=Real.exp_le_exp.2 (by linarith)
     _=Real.exp 50*(L/Real.log Y)*Real.exp (-(M₀ -D_le -1)):=by
         rw[sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (div_pos hL_pos (by linarith[hlogY,hsq_ge]))];ring
  have hpoiss:=poisson_dirichlet_bound α T_loc (Real.exp 50*(L/Real.log Y)*Real.exp (-(M₀ -D_le -1)))
   hα_pos hTloc_pos (by positivity) f_gt hfgt0 hfgt_part1.1 t hbd_loc
  have htail_le:(2*α/T_loc)*(∑' n:ℕ,‖f_gt n‖/(n:ℝ))≤
    Real.exp 50*(L/Real.log Y)*L ^(-(1/4:ℝ)):=by
   have h2α:2*α/T_loc≤ L ^(-(1/4:ℝ)):=by
    have h1:2*α/T_loc=8*α*Real.sqrt L:=by simp only[T_loc];field_simp[(by linarith:Real.sqrt L≠0)];ring
    rw[h1]
    have h2:Real.sqrt L/L ^(3/4:ℝ)=L ^(-(1/4:ℝ)):=by
     rw[Real.sqrt_eq_rpow,← Real.rpow_sub hL_pos];norm_num
    calc 8*α*Real.sqrt L≤ 8*(1/(10*L ^(3/4:ℝ)))*Real.sqrt L:=by gcongr
      _=(8/10:ℝ)*(Real.sqrt L/L ^(3/4:ℝ)):=by ring
      _≤ 1*L ^(-(1/4:ℝ)):=by rw[h2];gcongr;norm_num
      _=L ^(-(1/4:ℝ)):=one_mul _
   calc(2*α/T_loc)*(∑' n:ℕ,‖f_gt n‖/(n:ℝ))
       ≤ L ^(-(1/4:ℝ))*(Real.exp 30*(L/Real.log Y)):=
         mul_le_mul h2α hfgt_part1.2 (tsum_nonneg fun n=> div_nonneg (norm_nonneg _) (Nat.cast_nonneg n)) (by positivity)
     _≤ L ^(-(1/4:ℝ))*(Real.exp 50*(L/Real.log Y)):=by
         refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (by positivity)) (by positivity)
     _=Real.exp 50*(L/Real.log Y)*L ^(-(1/4:ℝ)):=by ring
  linarith
 ·
  have he2:=hFgt_euler (1+α) t (by linarith)
  have he2':‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
    Real.exp (∑p∈P_gt,((h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re*(p:ℝ) ^(-(1+α))+
     4/(p:ℝ) ^2)):=by simpa[add_assoc] using he2
  refine he2'.trans ?_
  rw[Finset.sum_add_distrib]
  have hre_le:∑p∈P_gt,(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re*(p:ℝ) ^(-(1+α))≤
    ∑p∈P_gt,(p:ℝ) ^(-(1+α)):=by
   refine Finset.sum_le_sum fun p _=> ?_
   have hre:(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re≤ 1:=by
    calc _≤ ‖h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))‖:=Complex.re_le_norm _
      _=‖h p‖*‖Complex.exp (((-t*Real.log (p:ℝ):ℝ):ℂ)*I)‖:=by rw[norm_mul];congr 3;push_cast;ring
      _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
      _≤ 1:=by linarith[hhbnd p]
   exact(mul_le_mul_of_nonneg_right hre (by positivity)).trans (by rw[one_mul])
  set Z:=Real.exp (1/α)
  have hsplit:∑p∈P_gt,(p:ℝ) ^(-(1+α))=
    (∑p∈P_gt.filter (fun p:ℕ=> (p:ℝ)≤ Z),(p:ℝ) ^(-(1+α)))+
    (∑p∈P_gt.filter (fun p:ℕ=> Z< (p:ℝ)),(p:ℝ) ^(-(1+α))):=by
   rw[← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2=> by linarith)]
   congr 1;ext p;simp only[Finset.mem_union,Finset.mem_filter]
   constructor
   ·intro hp;by_cases hle:(p:ℝ)≤ Z
    ·exact Or.inl ⟨hp,hle⟩
    ·exact Or.inr ⟨hp,lt_of_not_ge hle⟩
   ·rintro (⟨hp,_⟩ | ⟨hp,_⟩)<;> exact hp
  have hpart_hi:∑p∈P_gt.filter (fun p:ℕ=> Z< (p:ℝ)),(p:ℝ) ^(-(1+α))≤ 32:=by
   have hsub:P_gt.filter (fun p:ℕ=> Z< (p:ℝ))⊆
     (Finset.Icc 1 ⌊2*X⌋₊).filter (fun p:ℕ=> Nat.Prime p∧Z< (p:ℝ)):=by
    intro p hp;simp only[P_gt,Finset.mem_filter]at hp ⊢;exact⟨hp.1.1,hp.1.2.1,hp.2⟩
   exact(Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=> by positivity).trans
    (sum_prime_rpow_tail_le X α ((Real.exp_le_exp.2 (by norm_num:(100:ℝ)≤ 10000)).trans hX) hα_pos hα_le1)
  have hpart_lo:∑p∈P_gt.filter (fun p:ℕ=> (p:ℝ)≤ Z),(p:ℝ) ^(-(1+α))≤
    Real.log ((1/α)/Real.log Y)+30:=by
   have hY_le_Z:Y≤ Z:=by
    refine Real.exp_le_exp.2 ?_
    rw[le_div_iff₀ hα_pos]
    have hsq_le:Real.sqrt L≤ L ^(3/4:ℝ):=by
     rw[Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1:=(le_div_iff₀ (by positivity:(0:ℝ)< 10*L ^(3/4:ℝ))).1 hα_hi
    nlinarith
   have hsub1:P_gt.filter (fun p:ℕ=> (p:ℝ)≤ Z)⊆
     (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime:=by
    intro p hp;simp only[P_gt,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc]at hp ⊢
    refine⟨⟨⟨hp.1.2.1.pos,Nat.le_floor hp.2⟩,hp.1.2.1⟩,fun hle=> ?_⟩
    have:(p:ℝ)≤ Y:=(Nat.cast_le.2 hle.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    linarith[hp.1.2.2]
   have hsub2:(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime⊆(Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime:=by
    intro p hp;simp only[Finset.mem_filter,Finset.mem_Icc]at hp ⊢
    exact⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono hY_le_Z)⟩,hp.2⟩
   have hle_inv:∑p∈P_gt.filter (fun p:ℕ=> (p:ℝ)≤ Z),(p:ℝ) ^(-(1+α))≤
     ∑p∈P_gt.filter (fun p:ℕ=> (p:ℝ)≤ Z),(1:ℝ)/(p:ℝ):=by
    refine Finset.sum_le_sum fun p hp=> ?_
    have hp_pr:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    rw[one_div,← Real.rpow_neg_one (p:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pr.one_lt.le) (by linarith)
   have hNZ:3≤ ⌊Z⌋₊:=Nat.le_floor (by
    have:(100:ℝ)≤ Z:=((by linarith[Real.add_one_le_exp (100:ℝ)]:(100:ℝ)≤ Real.exp 100).trans hY_ge).trans hY_le_Z
    norm_num;linarith)
   have hup:=mertens_second_upper ⌊Z⌋₊ hNZ
   have hlo:=mertens_lower_Icc Y hY_ge
   have hlogZ:Real.log (Real.log (⌊Z⌋₊:ℝ))≤ Real.log (1/α):=by
    have h1:Real.log (⌊Z⌋₊:ℝ)≤ 1/α:=by
     have:=Real.log_le_log (by exact_mod_cast (by omega:0< ⌊Z⌋₊)) (Nat.floor_le (Real.exp_pos _).le)
     rwa[Real.log_exp]at this
    exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega:1< ⌊Z⌋₊))) h1
   have hdiff:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ)) hsub1 (fun _ _ _=> by positivity)
   rw[Real.log_div (by positivity) (by linarith[hlogY,hsq_ge])]
   linarith[Finset.sum_sdiff hsub2 (f:=fun p:ℕ=> (1:ℝ)/(p:ℝ))]
  calc Real.exp ((∑p∈P_gt,(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re*(p:ℝ) ^(-(1+α)))+
          ∑p∈P_gt,(4:ℝ)/(p:ℝ) ^2)
      ≤ Real.exp (Real.log ((1/α)/Real.log Y)+70):=Real.exp_le_exp.2 (by linarith)
    _=Real.exp 70*(1/α)/Real.log Y:=by
        rw[Real.exp_add,Real.exp_log (div_pos (by positivity) (by linarith[hlogY,hsq_ge]))];ring
private lemma dirichlet_rough_factor
  (X Y:ℝ) (hX:Real.exp 10000≤ X) (hY_pos:0< Y)
  (Scond:Set ℕ)
  (hScond_cop:∀a b:ℕ,(∀p:ℕ,p.Prime → p∣b → Y< (p:ℝ)) → (a*b∈Scond ↔ a∈Scond))
  (h:ℕ → ℂ) (hh1:h 1=1) (hhmul:∀m n:ℕ,h (m*n)=h m*h n) (hhbnd:∀n:ℕ,‖h n‖≤ 1)
  (s:ℂ) (hs:1< s.re):
  let P_le:=(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let P_gt:=(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ))
  let f_le:ℕ → ℂ:=fun a=> if 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond then h a else 0
  let f_gt:ℕ → ℂ:=fun b=> if isSmoothP P_gt b then h b else 0
  let f_all:ℕ → ℂ:=fun n=> if isSmoothP (P_le∪P_gt) n∧n∈Scond then h n else 0
  let logR:ℕ → ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),(n.factorization p:ℝ)*Real.log (p:ℝ)
  (∑' n:ℕ,(f_all n*(logR n:ℂ))*((n:ℝ):ℂ) ^(-s))=
   (∑' a:ℕ,f_le a*((a:ℝ):ℂ) ^(-s))*
   (∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-s))*
   (∑' m:ℕ,(f_gt m*(Λ m:ℂ))*((m:ℝ):ℂ) ^(-s)):=by
 intro P_le P_gt f_le f_gt f_all logR
 have hPgt_pr:∀p∈P_gt,Nat.Prime p:=fun p hp=> (Finset.mem_filter.mp hp).2.1
 have hPle_iff:∀a:ℕ,isSmoothP P_le a ↔ 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y):=by
  intro a;constructor
  ·rintro⟨ha1,hsm⟩
   refine⟨ha1,fun p hp hpa=> ?_⟩
   have hmem:=hsm p (Nat.mem_primeFactors.2 ⟨hp,hpa,Nat.one_le_iff_ne_zero.1 ha1⟩)
   exact(Nat.cast_le.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2).trans (Nat.floor_le hY_pos.le)
  ·rintro⟨ha1,hsm⟩
   refine⟨ha1,fun p hp=> ?_⟩
   have hp_pr:=Nat.prime_of_mem_primeFactors hp
   exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_pr.pos,Nat.le_floor (hsm p hp_pr (Nat.dvd_of_mem_primeFactors hp))⟩,hp_pr⟩
 have hstep1:(∑' b:ℕ,(f_gt b*(Real.log (b:ℝ):ℂ))*((b:ℝ):ℂ) ^(-s))=
   (∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-s))*
   (∑' m:ℕ,(f_gt m*(Λ m:ℂ))*((m:ℝ):ℂ) ^(-s)):=by
  let a:ℕ → ℂ:=fun n=> h n*((n:ℝ):ℂ) ^(-s)
  have ha1:a 1=1:=by simp[a,hh1]
  have hs_ne:-s≠0:=by intro h0;have:=congrArg Complex.re h0;simp at this;linarith
  have ha_mul:∀m n:ℕ,Nat.Coprime m n → a (m*n)=a m*a n:=fun m n _=> by
   by_cases hm:m=0
   ·subst hm;simp[a,Complex.zero_cpow hs_ne]
   ·by_cases hn:n=0
    ·subst hn;simp[a,Complex.zero_cpow hs_ne]
    ·simp only[a,hhmul m n]
     rw[show(((m*n:ℕ):ℝ):ℂ)=((m:ℝ):ℂ)*((n:ℝ):ℂ) by push_cast;ring,
       Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)];ring
  have ha_pow:∀(p:ℕ),p.Prime →∀k:ℕ,a (p ^k)=(h p*((p:ℝ):ℂ) ^(-s)) ^k:=by
   intro p hp k
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp.pos
   have hhp:h (p ^k)=(h p) ^k:=by
    induction k with
    | zero=> simp[hh1]
    | succ j ih=> rw[pow_succ,hhmul,ih,pow_succ]
   have hcp:(((p ^k:ℕ):ℝ):ℂ) ^(-s)=(((p:ℝ):ℂ) ^(-s)) ^k:=by
    rw[Nat.cast_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp_pos k).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),← Complex.exp_nat_mul,
      ← Complex.ofReal_log (pow_pos hp_pos k).le,← Complex.ofReal_log hp_pos.le,Real.log_pow]
    congr 1;push_cast;ring
   simp only[a,hhp,hcp,mul_pow]
  have hz_lt1:∀p∈P_gt,‖h p*((p:ℝ):ℂ) ^(-s)‖< 1:=fun p hp=> by
   have hp_pr:=hPgt_pr p hp
   have hp_pos:(0:ℝ)< (p:ℝ):=by exact_mod_cast hp_pr.pos
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,Complex.neg_re,Real.rpow_neg hp_pos.le]
   have h1:(1:ℝ)< (p:ℝ) ^s.re:=Real.one_lt_rpow (by exact_mod_cast hp_pr.one_lt) (by linarith)
   calc ‖h p‖*((p:ℝ) ^s.re)⁻¹≤ 1*((p:ℝ) ^s.re)⁻¹:=mul_le_mul_of_nonneg_right (hhbnd p) (by positivity)
     _=((p:ℝ) ^s.re)⁻¹:=one_mul _
     _< 1:=inv_lt_one_of_one_lt₀ h1
  have ha_sum:∀p∈P_gt,Summable (fun k:ℕ=> ‖a (p ^k)‖):=fun p hp=> by
   have h1:=summable_geometric_of_lt_one (norm_nonneg _) (hz_lt1 p hp)
   exact h1.congr fun k=> by rw[ha_pow p (hPgt_pr p hp) k,norm_pow]
  have ha_dsum:∀p∈P_gt,Summable (fun k:ℕ=> (k:ℝ)*Real.log (p:ℝ)*‖a (p ^k)‖):=fun p hp=> by
   have h1:=(hasSum_coe_mul_geometric_of_norm_lt_one (r:=‖h p*((p:ℝ):ℂ) ^(-s)‖)
    (by rw[Real.norm_of_nonneg (norm_nonneg _)];exact hz_lt1 p hp)).summable.mul_right (Real.log (p:ℝ))
   exact h1.congr fun k=> by rw[ha_pow p (hPgt_pr p hp) k,norm_pow];ring
  have ha_tsum:∀p∈P_gt,∑' k:ℕ,a (p ^k)=(1 -h p*((p:ℝ):ℂ) ^(-s))⁻¹:=fun p hp=> by
   simp_rw[ha_pow p (hPgt_pr p hp)]
   exact tsum_geometric_of_norm_lt_one (hz_lt1 p hp)
  have ha_ne:∀p∈P_gt,∑' k:ℕ,a (p ^k)≠0:=fun p hp=> by
   rw[ha_tsum p hp]
   refine inv_ne_zero (sub_ne_zero.2 fun h1=> ?_)
   have:=hz_lt1 p hp;rw[← h1,norm_one]at this;exact lt_irrefl 1 this
  have heul:=euler_prod_eq_tsum P_gt hPgt_pr a ha1 ha_mul ha_sum
  have hld:=euler_prod_log_deriv_eq_tsum P_gt hPgt_pr a ha1 ha_mul ha_sum ha_dsum ha_ne
  have hvg:=g_vonMangoldt_dirichlet_eq P_gt hPgt_pr h hhbnd s hs
  have hfgt_eq_g:f_gt=fun n=> if isSmoothP P_gt n then∏p∈n.primeFactors,(h p) ^(n.factorization p) else 0:=by
   funext n;simp only[f_gt];split_ifs with hsm
   ·exact(prod_h_primeFactors_eq h hh1 hhmul n hsm.1).symm
   ·rfl
  have hlhs_eq:(∑' b:ℕ,(f_gt b*(Real.log (b:ℝ):ℂ))*((b:ℝ):ℂ) ^(-s))=
    ∑' n:ℕ,if isSmoothP P_gt n then a n*(Real.log (n:ℝ):ℂ) else 0:=by
   refine tsum_congr fun n=> ?_
   simp only[f_gt,a];split_ifs<;> ring
  have hrhs1_eq:(∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-s))=∏p∈P_gt,∑' k:ℕ,a (p ^k):=by
   rw[heul.2];refine tsum_congr fun n=> ?_;simp only[f_gt,a];split_ifs<;> simp
  rw[hlhs_eq,hld.2,← hrhs1_eq,hfgt_eq_g,hvg]
  congr 1
  refine Finset.sum_congr rfl fun p hp=> ?_
  set z:=h p*((p:ℝ):ℂ) ^(-s)
  have h1mz_ne:1 -z≠0:=sub_ne_zero.2 fun h1=> by
   have:=hz_lt1 p hp;change ‖z‖< 1 at this;rw[← h1,norm_one]at this;exact lt_irrefl 1 this
  have hnum:(∑' k:ℕ,a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))=
    (z*(Real.log (p:ℝ):ℂ))/(1 -z) ^2:=by
   have h1:=(hasSum_coe_mul_geometric_of_norm_lt_one (hz_lt1 p hp)).mul_right (Real.log (p:ℝ):ℂ)
   have heq:(fun k:ℕ=> a (p ^k)*(((k:ℝ)*Real.log (p:ℝ):ℝ):ℂ))=
     fun k:ℕ=> ((k:ℂ)*z ^k)*(Real.log (p:ℝ):ℂ):=by
    funext k;rw[ha_pow p (hPgt_pr p hp) k]
    simp only[z,Complex.ofReal_mul,Complex.ofReal_natCast];ring
   rw[heq,h1.tsum_eq];ring
  rw[hnum,ha_tsum p hp,div_inv_eq_mul]
  simp only[z]
  field_simp[h1mz_ne]
 rw[mul_assoc,← hstep1]
 have hsum_le:Summable (fun a:ℕ=> ‖f_le a*((a:ℝ):ℂ) ^(-s)‖):=by
  have hzeta:=Real.summable_nat_rpow_inv.2 hs
  refine hzeta.of_nonneg_of_le (fun _=> norm_nonneg _) fun a=> ?_
  by_cases ha:a=0
  ·subst ha;simp[f_le];positivity
  ·have ha_pos:(0:ℝ)< (a:ℝ):=by exact_mod_cast (by omega:0< a)
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,Complex.neg_re,Real.rpow_neg ha_pos.le]
   have hf1:‖f_le a‖≤ 1:=by simp only[f_le];split_ifs;exact hhbnd a;simp
   calc ‖f_le a‖*((a:ℝ) ^s.re)⁻¹≤ 1*((a:ℝ) ^s.re)⁻¹:=mul_le_mul_of_nonneg_right hf1 (by positivity)
     _=((a:ℝ) ^s.re)⁻¹:=one_mul _
 have hsum_gt:Summable (fun b:ℕ=> ‖(f_gt b*(Real.log (b:ℝ):ℂ))*((b:ℝ):ℂ) ^(-s)‖):=by
  set ε:=(s.re -1)/2
  have hε:0< ε:=by simp only[ε];linarith
  have hzeta:=(Real.summable_nat_rpow_inv.2 (show 1< 1+ε by linarith)).mul_left (1/ε)
  refine hzeta.of_nonneg_of_le (fun _=> norm_nonneg _) fun b=> ?_
  by_cases hb:b=0
  ·subst hb;simp[f_gt,isSmoothP];positivity
  ·have hb_pos:(0:ℝ)< (b:ℝ):=by positivity
   have hb1:1≤ b:=by omega
   rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hb1)),
     Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,Complex.neg_re,Real.rpow_neg hb_pos.le]
   have hf1:‖f_gt b‖≤ 1:=by simp only[f_gt];split_ifs;exact hhbnd b;simp
   have hlog_le:Real.log (b:ℝ)≤ (1/ε)*(b:ℝ) ^ε:=by
    have h1:Real.log ((b:ℝ) ^ε)≤ (b:ℝ) ^ε:=by linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hb_pos ε)]
    rw[Real.log_rpow hb_pos]at h1
    rw[one_div,inv_mul_eq_div,le_div_iff₀ hε];linarith
   have hpow_eq:(b:ℝ) ^ε*((b:ℝ) ^s.re)⁻¹=((b:ℝ) ^(1+ε))⁻¹:=by
    rw[show s.re=(1+ε)+ε by simp only[ε];ring,Real.rpow_add hb_pos,mul_inv]
    field_simp[(Real.rpow_pos_of_pos hb_pos ε).ne',(Real.rpow_pos_of_pos hb_pos (1+ε)).ne']
   calc ‖f_gt b‖*Real.log (b:ℝ)*((b:ℝ) ^s.re)⁻¹
       ≤ 1*((1/ε)*(b:ℝ) ^ε)*((b:ℝ) ^s.re)⁻¹:=by gcongr
     _=(1/ε)*((b:ℝ) ^ε*((b:ℝ) ^s.re)⁻¹):=by ring
     _=(1/ε)*((b:ℝ) ^(1+ε))⁻¹:=by rw[hpow_eq]
 rw[tsum_mul_tsum_of_summable_norm hsum_le hsum_gt]
 refine tsum_eq_tsum_of_ne_zero_bij (fun p=> p.1.1*p.1.2) ?_ ?_ ?_
 ·rintro⟨⟨a₁,b₁⟩,h₁⟩ ⟨⟨a₂,b₂⟩,h₂⟩ heq
  dsimp only at heq
  simp only[Function.mem_support,ne_eq,mul_eq_zero,not_or]at h₁ h₂
  have ha₁:isSmoothP P_le a₁:=(hPle_iff a₁).2 ⟨by by_contra h;exact h₁.1.1 (by simp[f_le,h]),
   by by_contra h;exact h₁.1.1 (by simp[f_le,h])⟩
  have ha₂:isSmoothP P_le a₂:=(hPle_iff a₂).2 ⟨by by_contra h;exact h₂.1.1 (by simp[f_le,h]),
   by by_contra h;exact h₂.1.1 (by simp[f_le,h])⟩
  have hb₁:isSmoothP P_gt b₁:=by by_contra h;exact h₁.2.1.1 (by simp[f_gt,h])
  have hb₂:isSmoothP P_gt b₂:=by by_contra h;exact h₂.2.1.1 (by simp[f_gt,h])
  have hcop12:Nat.Coprime a₁ b₂:=Nat.coprime_iff_gcd_eq_one.2 (by
   by_contra hne
   have hp:=Nat.minFac_prime hne
   have hpa1:(Nat.minFac (Nat.gcd a₁ b₂):ℝ)≤ Y:=
    ((hPle_iff a₁).1 ha₁).2 _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
   have hpb2:Y< (Nat.minFac (Nat.gcd a₁ b₂):ℝ):=
    (Finset.mem_filter.mp (hb₂.2 _ (Nat.mem_primeFactors.2 ⟨hp,(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),Nat.one_le_iff_ne_zero.1 hb₂.1⟩))).2.2
   linarith)
  have hcop21:Nat.Coprime a₂ b₁:=Nat.coprime_iff_gcd_eq_one.2 (by
   by_contra hne
   have hp:=Nat.minFac_prime hne
   have hpa2:(Nat.minFac (Nat.gcd a₂ b₁):ℝ)≤ Y:=
    ((hPle_iff a₂).1 ha₂).2 _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
   have hpb1:Y< (Nat.minFac (Nat.gcd a₂ b₁):ℝ):=
    (Finset.mem_filter.mp (hb₁.2 _ (Nat.mem_primeFactors.2 ⟨hp,(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),Nat.one_le_iff_ne_zero.1 hb₁.1⟩))).2.2
   linarith)
  have ha_eq:a₁=a₂:=Nat.dvd_antisymm
   (hcop12.dvd_of_dvd_mul_right (by rw[← heq];exact dvd_mul_right a₁ b₁))
   (hcop21.dvd_of_dvd_mul_right (by rw[heq];exact dvd_mul_right a₂ b₂))
  have hb_eq:b₁=b₂:=Nat.eq_of_mul_eq_mul_left ha₁.1 (by rw[← ha_eq]at heq;exact heq)
  exact Subtype.ext (Prod.ext ha_eq hb_eq)
 ·intro n hn
  simp only[Function.mem_support,ne_eq]at hn
  have hsm_all:isSmoothP (P_le∪P_gt) n∧n∈Scond:=by
   by_contra hnot;exact hn (by simp[f_all,hnot])
  set a:=∏p∈n.primeFactors.filter (fun p=> p∈P_le),p ^(n.factorization p)
  set b:=∏p∈n.primeFactors.filter (fun p=> p∈P_gt),p ^(n.factorization p)
  have hdisj:Disjoint (n.primeFactors.filter (fun p=> p∈P_le)) (n.primeFactors.filter (fun p=> p∈P_gt)):=by
   rw[Finset.disjoint_left];intro p h1 h2
   have hle:(p:ℝ)≤ Y:=(Nat.cast_le.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).1).2).trans (Nat.floor_le hY_pos.le)
   have hgt:Y< (p:ℝ):=(Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.2
   linarith
  have hunion:n.primeFactors.filter (fun p=> p∈P_le)∪n.primeFactors.filter (fun p=> p∈P_gt)=n.primeFactors:=by
   ext p;simp only[Finset.mem_union,Finset.mem_filter]
   constructor
   ·rintro (⟨hp,_⟩ | ⟨hp,_⟩)<;> exact hp
   ·intro hp;rcases Finset.mem_union.1 (hsm_all.1.2 p hp) with h1|h2
    ·exact Or.inl ⟨hp,h1⟩
    ·exact Or.inr ⟨hp,h2⟩
  have hab:a*b=n:=by
   rw[← Finset.prod_union hdisj,hunion]
   exact Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.1 hsm_all.1.1)
  have ha_pos:1≤ a:=Finset.prod_pos fun p hp=> pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hb_pos:1≤ b:=Finset.prod_pos fun p hp=> pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have ha_sm:isSmoothP P_le a:=⟨ha_pos,fun q hq=> by
   have hq_pr:=Nat.prime_of_mem_primeFactors hq
   rcases (Prime.dvd_finset_prod_iff hq_pr.prime _).1 (Nat.dvd_of_mem_primeFactors hq) with⟨p,hp,hqp⟩
   have hq_eq:q=p:=(Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).1 (hq_pr.dvd_of_dvd_pow hqp)
   exact hq_eq▸(Finset.mem_filter.mp hp).2⟩
  have hb_sm:isSmoothP P_gt b:=⟨hb_pos,fun q hq=> by
   have hq_pr:=Nat.prime_of_mem_primeFactors hq
   rcases (Prime.dvd_finset_prod_iff hq_pr.prime _).1 (Nat.dvd_of_mem_primeFactors hq) with⟨p,hp,hqp⟩
   have hq_eq:q=p:=(Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).1 (hq_pr.dvd_of_dvd_pow hqp)
   exact hq_eq▸(Finset.mem_filter.mp hp).2⟩
  have hb_gtY:∀p:ℕ,p.Prime → p∣b → Y< (p:ℝ):=fun p hp hpb=>
   (Finset.mem_filter.mp (hb_sm.2 p (Nat.mem_primeFactors.2 ⟨hp,hpb,Nat.one_le_iff_ne_zero.1 hb_pos⟩))).2.2
  have ha_S:a∈Scond:=(hScond_cop a b hb_gtY).1 (hab.symm▸hsm_all.2)
  have hlogR_eq:logR n=Real.log (b:ℝ):=by
   have hb_cast:(b:ℝ)=∏p∈n.primeFactors.filter (fun p=> p∈P_gt),(p:ℝ) ^(n.factorization p):=by
    simp only[b,Nat.cast_prod,Nat.cast_pow]
   rw[hb_cast,Real.log_prod (fun p hp=> pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos.ne'))]
   simp only[logR]
   refine Finset.sum_congr ?_ (fun p _=> by rw[Real.log_pow])
   ext p;simp only[Finset.mem_filter]
   constructor
   ·rintro⟨hp,hpY⟩
    refine⟨hp,?_⟩
    rcases Finset.mem_union.1 (hsm_all.1.2 p hp) with h1|h2
    ·exfalso
     have:(p:ℝ)≤ Y:=(Nat.cast_le.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2).trans (Nat.floor_le hY_pos.le)
     linarith
    ·exact h2
   ·rintro⟨hp,hp2⟩;exact⟨hp,(Finset.mem_filter.mp hp2).2.2⟩
  have hval:(f_le a*((a:ℝ):ℂ) ^(-s))*((f_gt b*(Real.log (b:ℝ):ℂ))*((b:ℝ):ℂ) ^(-s))=
    (f_all n*(logR n:ℂ))*((n:ℝ):ℂ) ^(-s):=by
   have ha_ok:=(hPle_iff a).1 ha_sm
   have ha_cond:1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond:=⟨ha_ok.1,ha_ok.2,ha_S⟩
   simp only[f_le,if_pos ha_cond,f_gt,if_pos hb_sm,f_all,if_pos hsm_all,hlogR_eq]
   rw[← hab,hhmul a b,Nat.cast_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)];ring
  exact⟨⟨(a,b),by simp only[Function.mem_support,ne_eq,hval];exact hn⟩,hab⟩
 ·rintro⟨⟨a,b⟩,hab_supp⟩
  simp only[Function.mem_support,ne_eq,mul_eq_zero,not_or]at hab_supp
  have ha_ok:1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond:=by
   by_contra hnot;exact hab_supp.1.1 (by simp[f_le,hnot])
  have ha_sm:isSmoothP P_le a:=(hPle_iff a).2 ⟨ha_ok.1,ha_ok.2.1⟩
  have hb_sm:isSmoothP P_gt b:=by by_contra hnot;exact hab_supp.2.1.1 (by simp[f_gt,hnot])
  have hb_gtY:∀p:ℕ,p.Prime → p∣b → Y< (p:ℝ):=fun p hp hpb=>
   (Finset.mem_filter.mp (hb_sm.2 p (Nat.mem_primeFactors.2 ⟨hp,hpb,Nat.one_le_iff_ne_zero.1 hb_sm.1⟩))).2.2
  have hab_sm:isSmoothP (P_le∪P_gt) (a*b):=⟨Nat.mul_pos ha_sm.1 hb_sm.1,fun p hp=> by
   have hp_pr:=Nat.prime_of_mem_primeFactors hp
   rcases hp_pr.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp) with hpa|hpb
   ·exact Finset.mem_union_left _ (ha_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,hpa,Nat.one_le_iff_ne_zero.1 ha_sm.1⟩))
   ·exact Finset.mem_union_right _ (hb_sm.2 p (Nat.mem_primeFactors.2 ⟨hp_pr,hpb,Nat.one_le_iff_ne_zero.1 hb_sm.1⟩))⟩
  have hab_S:a*b∈Scond:=(hScond_cop a b hb_gtY).2 ha_ok.2.2
  have hlogR_eq:logR (a*b)=Real.log (b:ℝ):=by
   have hcop:Nat.Coprime a b:=Nat.coprime_iff_gcd_eq_one.2 (by
    by_contra hne
    have hp:=Nat.minFac_prime hne
    have h1:(Nat.minFac (Nat.gcd a b):ℝ)≤ Y:=ha_ok.2.1 _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
    have h2:Y< (Nat.minFac (Nat.gcd a b):ℝ):=hb_gtY _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _))
    linarith)
   have hb_cast:(b:ℝ)=∏p∈b.primeFactors,(p:ℝ) ^(b.factorization p):=by
    conv_lhs=> rw[← Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.1 hb_sm.1)]
    rw[Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _=> by simp
   rw[hb_cast,Real.log_prod (fun p hp=> pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'))]
   simp only[logR]
   have hpf:(a*b).primeFactors.filter (fun p:ℕ=> Y< (p:ℝ))=b.primeFactors:=by
    ext p;simp only[Finset.mem_filter,Nat.mem_primeFactors]
    constructor
    ·rintro⟨⟨hp,hpab,_⟩,hpY⟩
     refine⟨hp,(hp.dvd_mul.1 hpab).resolve_left fun hpa=> by linarith[ha_ok.2.1 p hp hpa],Nat.one_le_iff_ne_zero.1 hb_sm.1⟩
    ·rintro⟨hp,hpb,_⟩
     exact⟨⟨hp,dvd_mul_of_dvd_right hpb a,(Nat.mul_pos ha_sm.1 hb_sm.1).ne'⟩,hb_gtY p hp hpb⟩
   rw[hpf]
   refine Finset.sum_congr rfl fun p hp=> ?_
   rw[Real.log_pow,Nat.factorization_mul (Nat.one_le_iff_ne_zero.1 ha_sm.1) (Nat.one_le_iff_ne_zero.1 hb_sm.1),Finsupp.add_apply,
     Nat.factorization_eq_zero_of_not_dvd (fun hpa=> by
      have hp_pr:=Nat.prime_of_mem_primeFactors hp
      linarith[ha_ok.2.1 p hp_pr hpa,hb_gtY p hp_pr (Nat.dvd_of_mem_primeFactors hp)]),zero_add]
  have hab_both:isSmoothP (P_le∪P_gt) (a*b)∧a*b∈Scond:=⟨hab_sm,hab_S⟩
  simp only[f_le,if_pos ha_ok,f_gt,if_pos hb_sm,f_all,if_pos hab_both,hlogR_eq]
  rw[hhmul a b,Nat.cast_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)];ring
private lemma F_prod_norm_le_two_div
  (X Y:ℝ) (hY_pos:0< Y)
  (Scond:Set ℕ)
  (h:ℕ → ℂ) (hhmul:∀m n:ℕ,h (m*n)=h m*h n) (hhbnd:∀n:ℕ,‖h n‖≤ 1)
  (α t:ℝ) (hα:0< α) (hα1:α≤ 1):
  let P_gt:=(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ))
  let f_le:ℕ → ℂ:=fun a=> if 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond then h a else 0
  let f_gt:ℕ → ℂ:=fun b=> if isSmoothP P_gt b then h b else 0
  ‖(∑' a:ℕ,f_le a*((a:ℝ):ℂ) ^(-(1+α+Complex.I*t)))*
   (∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t)))‖≤ 2/α:=by
 intro P_gt f_le f_gt
 set s:ℂ:=((1+α:ℝ):ℂ)+Complex.I*t
 have hs_re:1< s.re:=by simp[s];linarith
 have hts:=tsum_rpow_neg_one_add_le α hα hα1
 have hsum_le:Summable (fun a:ℕ=> ‖f_le a*((a:ℝ):ℂ) ^(-s)‖):=by
  refine hts.1.of_nonneg_of_le (fun _=> norm_nonneg _) fun a=> ?_
  by_cases ha:a=0
  ·subst ha;simp[f_le]
  ·have ha1:1≤ a:=Nat.one_le_iff_ne_zero.2 ha
   have ha_pos:(0:ℝ)< (a:ℝ):=by positivity
   simp only[if_pos ha1]
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,show(-s).re=-(1+α) by simp[s]]
   have hf1:‖f_le a‖≤ 1:=by simp only[f_le];split_ifs;exact hhbnd a;simp
   calc ‖f_le a‖*(a:ℝ) ^(-(1+α))≤ 1*(a:ℝ) ^(-(1+α)):=mul_le_mul_of_nonneg_right hf1 (by positivity)
     _=(a:ℝ) ^(-(1+α)):=one_mul _
 have hsum_gt:Summable (fun b:ℕ=> ‖f_gt b*((b:ℝ):ℂ) ^(-s)‖):=by
  refine hts.1.of_nonneg_of_le (fun _=> norm_nonneg _) fun b=> ?_
  by_cases hb:b=0
  ·subst hb;simp[f_gt,isSmoothP]
  ·have hb1:1≤ b:=Nat.one_le_iff_ne_zero.2 hb
   have hb_pos:(0:ℝ)< (b:ℝ):=by positivity
   simp only[if_pos hb1]
   rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,show(-s).re=-(1+α) by simp[s]]
   have hf1:‖f_gt b‖≤ 1:=by simp only[f_gt];split_ifs;exact hhbnd b;simp
   calc ‖f_gt b‖*(b:ℝ) ^(-(1+α))≤ 1*(b:ℝ) ^(-(1+α)):=mul_le_mul_of_nonneg_right hf1 (by positivity)
     _=(b:ℝ) ^(-(1+α)):=one_mul _
 have hs_eq:-((1:ℂ)+(α:ℂ)+Complex.I*t)=-s:=by simp[s]
 simp_rw[hs_eq]
 rw[tsum_mul_tsum_of_summable_norm hsum_le hsum_gt]
 have hprod_sum:Summable (fun p:ℕ×ℕ=> ‖(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖):=by
  simpa only[norm_mul] using hsum_le.mul_of_nonneg hsum_gt (fun _=> norm_nonneg _) (fun _=> norm_nonneg _)
 have hnorm_le:‖∑' p:ℕ×ℕ,(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖≤
   ∑' n:ℕ,if 1≤ n then (n:ℝ) ^(-(1+α)) else 0:=by
  refine(norm_tsum_le_tsum_norm hprod_sum).trans ?_
  have hfin:∀F:Finset (ℕ×ℕ),
    ∑p∈F,‖(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖≤
     ∑' n:ℕ,if 1≤ n then (n:ℝ) ^(-(1+α)) else 0:=by
   intro F
   let F':=F.filter (fun p=> (f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))≠0)
   have heqF:∑p∈F,‖(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖=
     ∑p∈F',‖(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖:=by
    rw[Finset.sum_filter];refine Finset.sum_congr rfl fun p _=> by
     split_ifs with h
     ·rfl
     ·push_neg at h;rw[h,norm_zero]
   rw[heqF]
   have hinj:Set.InjOn (fun p:ℕ×ℕ=> p.1*p.2) (F':Set (ℕ×ℕ)):=by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only[Finset.mem_coe,F',Finset.mem_filter,ne_eq,mul_eq_zero,not_or]at hp₁ hp₂
    have ha₁:1≤ p₁.1∧∀q,q.Prime → q∣p₁.1 → (q:ℝ)≤ Y:=by
     have h1:1≤ p₁.1∧(∀q,q.Prime → q∣p₁.1 → (q:ℝ)≤ Y)∧p₁.1∈Scond:=by
      by_contra h;exact hp₁.2.1.1 (by simp[f_le,h])
     exact⟨h1.1,h1.2.1⟩
    have ha₂:1≤ p₂.1∧∀q,q.Prime → q∣p₂.1 → (q:ℝ)≤ Y:=by
     have h1:1≤ p₂.1∧(∀q,q.Prime → q∣p₂.1 → (q:ℝ)≤ Y)∧p₂.1∈Scond:=by
      by_contra h;exact hp₂.2.1.1 (by simp[f_le,h])
     exact⟨h1.1,h1.2.1⟩
    have hb₁:isSmoothP P_gt p₁.2:=by by_contra h;exact hp₁.2.2.1 (by simp[f_gt,h])
    have hb₂:isSmoothP P_gt p₂.2:=by by_contra h;exact hp₂.2.2.1 (by simp[f_gt,h])
    have hcop12:Nat.Coprime p₁.1 p₂.2:=Nat.coprime_iff_gcd_eq_one.2 (by
     by_contra hne
     have hq:=Nat.minFac_prime hne
     have h1:=ha₁.2 _ hq ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
     have h2:=(Finset.mem_filter.mp (hb₂.2 _ (Nat.mem_primeFactors.2 ⟨hq,(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),Nat.one_le_iff_ne_zero.1 hb₂.1⟩))).2.2
     linarith)
    have hcop21:Nat.Coprime p₂.1 p₁.2:=Nat.coprime_iff_gcd_eq_one.2 (by
     by_contra hne
     have hq:=Nat.minFac_prime hne
     have h1:=ha₂.2 _ hq ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
     have h2:=(Finset.mem_filter.mp (hb₁.2 _ (Nat.mem_primeFactors.2 ⟨hq,(Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),Nat.one_le_iff_ne_zero.1 hb₁.1⟩))).2.2
     linarith)
    have h1:p₁.1=p₂.1:=Nat.dvd_antisymm
     (hcop12.dvd_of_dvd_mul_right (by rw[← heq];exact dvd_mul_right p₁.1 p₁.2))
     (hcop21.dvd_of_dvd_mul_right (by rw[heq];exact dvd_mul_right p₂.1 p₂.2))
    have h2:p₁.2=p₂.2:=Nat.eq_of_mul_eq_mul_left ha₁.1 (by rw[← h1]at heq;exact heq)
    exact Prod.ext h1 h2
   calc∑p∈F',‖(f_le p.1*((p.1:ℝ):ℂ) ^(-s))*(f_gt p.2*((p.2:ℝ):ℂ) ^(-s))‖
       ≤∑p∈F',if 1≤ p.1*p.2 then ((p.1*p.2:ℕ):ℝ) ^(-(1+α)) else 0:=by
         refine Finset.sum_le_sum fun p hp=> ?_
         simp only[F',Finset.mem_filter,ne_eq,mul_eq_zero,not_or]at hp
         have hp1_1:1≤ p.1:=by by_contra h;exact hp.2.1.1 (by simp[f_le,h])
         have hp2_1:1≤ p.2:=by
           have:isSmoothP P_gt p.2:=by by_contra h;exact hp.2.2.1 (by simp[f_gt,h])
           exact this.1
         have hp1_pos:(0:ℝ)< (p.1:ℝ):=by positivity
         have hp2_pos:(0:ℝ)< (p.2:ℝ):=by positivity
         have hmul1:1≤ p.1*p.2:=Nat.mul_pos hp1_1 hp2_1
         simp only[if_pos hmul1]
         have hf1:‖f_le p.1‖≤ 1:=by simp only[f_le];split_ifs;exact hhbnd _;simp
         have hf2:‖f_gt p.2‖≤ 1:=by simp only[f_gt];split_ifs;exact hhbnd _;simp
         rw[norm_mul,norm_mul,norm_mul,
             Complex.norm_cpow_eq_rpow_re_of_pos hp1_pos,Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos,
             show(-s).re=-(1+α) by simp[s],Nat.cast_mul,Real.mul_rpow hp1_pos.le hp2_pos.le]
         calc ‖f_le p.1‖*(p.1:ℝ) ^(-(1+α))*(‖f_gt p.2‖*(p.2:ℝ) ^(-(1+α)))
             ≤ 1*(p.1:ℝ) ^(-(1+α))*(1*(p.2:ℝ) ^(-(1+α))):=by gcongr
           _=(p.1:ℝ) ^(-(1+α))*(p.2:ℝ) ^(-(1+α)):=by ring
     _=∑n∈F'.image (fun p:ℕ×ℕ=> p.1*p.2),(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=
         (Finset.sum_image (f:=fun n:ℕ=> if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)
           (fun a ha b hb h=> hinj ha hb h)).symm
     _≤∑' n:ℕ,if 1≤ n then (n:ℝ) ^(-(1+α)) else 0:=
         Summable.sum_le_tsum (f:=fun n:ℕ=> if 1≤ n then (n:ℝ) ^(-(1+α)) else 0)
           (F'.image (fun p:ℕ×ℕ=> p.1*p.2)) (fun _ _=> by split_ifs<;> positivity) hts.1
  exact Summable.tsum_le_of_sum_le hprod_sum hfin
 exact hnorm_le.trans hts.2
private lemma alpha_integral_scond(L M₀:ℝ) (hL:10000≤ L):
  let a₀:=1/(2*L)
  let a₁:=1/(10*L ^(3/4:ℝ))
  (∫ α in Set.Ioc a₀ a₁,(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))/α)≤
   4*L*Real.exp (-M₀/2)+8*L*(1/L ^(1/16:ℝ))∧
  (∫ α in Set.Ioc a₁ 1,(2/α)/α)≤ 20*L*(1/L ^(1/16:ℝ))∧
  (∫ α in Set.Ioc a₀ 1,1/(α ^2*L))≤ 2∧
  (∫ α in Set.Ioc a₀ 1,Real.sqrt (1/(α*L)))≤ 2:=by
 intro a₀ a₁
 have hL_pos:0< L:=by linarith
 have ha₀_pos:0< a₀:=by positivity
 have ha₁_pos:0< a₁:=by positivity
 have ha₀_le_a₁:a₀≤ a₁:=by
  simp only[a₀,a₁]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1:(5:ℝ)≤ L ^(1/4:ℝ):=by
   have h5:(5:ℝ) ^(4:ℝ)≤ L:=by norm_num;linarith
   calc(5:ℝ)=((5:ℝ) ^(4:ℝ)) ^(1/4:ℝ):=by rw[← Real.rpow_mul (by norm_num)];norm_num
     _≤ L ^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have h2:L ^(3/4:ℝ)*L ^(1/4:ℝ)=L:=by rw[← Real.rpow_add hL_pos];norm_num
  nlinarith[Real.rpow_pos_of_pos hL_pos (3/4:ℝ)]
 have ha₁_le_1:a₁≤ 1:=by
  simp only[a₁];rw[div_le_one (by positivity)]
  have:(1:ℝ)≤ L ^(3/4:ℝ):=Real.one_le_rpow (by linarith) (by norm_num)
  linarith
 have ha₀_le_1:a₀≤ 1:=ha₀_le_a₁.trans ha₁_le_1
 refine⟨?_,?_,?_,?_⟩
 ·
  have heq:Set.EqOn (fun α:ℝ=> (Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))/α)
    (fun α=> Real.exp (-M₀/2)*Real.sqrt L*α ^(-(3/2:ℝ))+L ^(3/4:ℝ)*α ^(-1:ℝ)) (Set.Ioc a₀ a₁):=by
   intro α hα
   have hα_pos:0< α:=lt_trans ha₀_pos hα.1
   dsimp only
   rw[add_div,Real.sqrt_div hL_pos.le,Real.rpow_neg hα_pos.le,Real.rpow_neg_one,
     show α ^(3/2:ℝ)=α*Real.sqrt α by
      rw[show(3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hα_pos,Real.rpow_one,Real.sqrt_eq_rpow]]
   field_simp[hα_pos.ne',(Real.sqrt_pos.2 hα_pos).ne']
  rw[setIntegral_congr_fun measurableSet_Ioc heq,← intervalIntegral.integral_of_le ha₀_le_a₁]
  have hi1:IntervalIntegrable (fun α:ℝ=> Real.exp (-M₀/2)*Real.sqrt L*α ^(-(3/2:ℝ))) volume a₀ a₁:=by
   refine(intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0=> ?_)).const_mul _
   rw[Set.uIcc_of_le ha₀_le_a₁]at h0;linarith[h0.1]
  have hi2:IntervalIntegrable (fun α:ℝ=> L ^(3/4:ℝ)*α ^(-1:ℝ)) volume a₀ a₁:=by
   refine(intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0=> ?_)).const_mul _
   rw[Set.uIcc_of_le ha₀_le_a₁]at h0;linarith[h0.1]
  rw[intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hI1:∫ α in a₀..a₁,α ^(-(3/2:ℝ))≤ 4*Real.sqrt L:=by
   rw[integral_rpow (Or.inr ⟨by norm_num,fun h0=> by rw[Set.uIcc_of_le ha₀_le_a₁]at h0;linarith[h0.1]⟩)]
   have hpow:a₀ ^(-(3/2:ℝ)+1)=Real.sqrt (2*L):=by
    rw[show-(3/2:ℝ)+1=-(1/2:ℝ) by norm_num,Real.rpow_neg ha₀_pos.le,← Real.sqrt_eq_rpow,
      show a₀=(2*L)⁻¹ by simp[a₀],Real.sqrt_inv,inv_inv]
   have hpos1:0≤ a₁ ^(-(3/2:ℝ)+1):=by positivity
   rw[hpow,show-(3/2:ℝ)+1=-(1/2:ℝ) by norm_num]
   have hsq2:Real.sqrt (2*L)≤ 2*Real.sqrt L:=by
    rw[Real.sqrt_mul (by norm_num)];have:Real.sqrt 2≤ 2:=by rw[Real.sqrt_le_left (by norm_num)];norm_num
    nlinarith[Real.sqrt_nonneg L]
   linarith
  have hI2:∫ α in a₀..a₁,α ^(-1:ℝ)≤ Real.log (2*L):=by
   have heq_inv:(fun α:ℝ=> α ^(-1:ℝ))=fun α=> α⁻¹:=by funext α;exact Real.rpow_neg_one α
   rw[heq_inv,integral_inv (fun h0=> by rw[Set.uIcc_of_le ha₀_le_a₁]at h0;linarith[h0.1])]
   have hle:a₁/a₀≤ 2*L:=by
    rw[div_le_iff₀ ha₀_pos];simp only[a₀];field_simp[hL_pos.ne'];linarith
   exact Real.log_le_log (div_pos ha₁_pos ha₀_pos) hle
  have hterm1:Real.exp (-M₀/2)*Real.sqrt L*(∫ α in a₀..a₁,α ^(-(3/2:ℝ)))≤ 4*L*Real.exp (-M₀/2):=by
   calc _≤ Real.exp (-M₀/2)*Real.sqrt L*(4*Real.sqrt L):=by gcongr
     _=4*(Real.sqrt L*Real.sqrt L)*Real.exp (-M₀/2):=by ring
     _=4*L*Real.exp (-M₀/2):=by rw[Real.mul_self_sqrt hL_pos.le]
  have hterm2:L ^(3/4:ℝ)*(∫ α in a₀..a₁,α ^(-1:ℝ))≤ 8*L*(1/L ^(1/16:ℝ)):=by
   have hlog2L:Real.log (2*L)≤ 8*L ^(1/8:ℝ):=by
    have h1:Real.log (L ^(1/8:ℝ))≤ L ^(1/8:ℝ):=by
     linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1/8:ℝ))]
    rw[Real.log_rpow hL_pos]at h1
    rw[Real.log_mul (by norm_num) hL_pos.ne']
    have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
    have h1_strict:Real.log (L ^(1/8:ℝ))≤ L ^(1/8:ℝ) -1:=
     Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1/8:ℝ))
    rw[Real.log_rpow hL_pos]at h1_strict
    linarith
   have hpow:L ^(3/4:ℝ)*L ^(1/8:ℝ)≤ L*(1/L ^(1/16:ℝ)):=by
    rw[← Real.rpow_add hL_pos,mul_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _),← Real.rpow_add hL_pos]
    calc L ^((3/4:ℝ)+1/8+1/16)≤ L ^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _=L:=Real.rpow_one _
   calc L ^(3/4:ℝ)*(∫ α in a₀..a₁,α ^(-1:ℝ))
       ≤ L ^(3/4:ℝ)*(8*L ^(1/8:ℝ)):=by gcongr;exact hI2.trans hlog2L
     _=8*(L ^(3/4:ℝ)*L ^(1/8:ℝ)):=by ring
     _≤ 8*(L*(1/L ^(1/16:ℝ))):=by gcongr
     _=8*L*(1/L ^(1/16:ℝ)):=by ring
  linarith
 ·
  have heq:Set.EqOn (fun α:ℝ=> (2/α)/α) (fun α=> 2*α ^(-2:ℝ)) (Set.Ioc a₁ 1):=fun α hα=> by
   have hα_pos:0< α:=lt_trans ha₁_pos hα.1
   dsimp only
   rw[Real.rpow_neg hα_pos.le,Real.rpow_two];field_simp[hα_pos.ne']
  rw[setIntegral_congr_fun measurableSet_Ioc heq,integral_const_mul,← intervalIntegral.integral_of_le ha₁_le_1,
    integral_rpow (Or.inr ⟨by norm_num,fun h0=> by rw[Set.uIcc_of_le ha₁_le_1]at h0;linarith[h0.1]⟩)]
  have hpow:a₁ ^((-2:ℝ)+1)=10*L ^(3/4:ℝ):=by
   rw[show(-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one];simp[a₁]
  rw[Real.one_rpow,hpow]
  have hval:2*((1 -10*L ^(3/4:ℝ))/(-2+1))=20*L ^(3/4:ℝ) -2:=by ring
  rw[hval]
  have hle:L ^(3/4:ℝ)≤ L*(1/L ^(1/16:ℝ)):=by
   rw[mul_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _),← Real.rpow_add hL_pos]
   calc L ^((3/4:ℝ)+1/16)≤ L ^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
     _=L:=Real.rpow_one _
  linarith
 ·
  have heq:Set.EqOn (fun α:ℝ=> 1/(α ^2*L)) (fun α=> (1/L)*α ^(-2:ℝ)) (Set.Ioc a₀ 1):=fun α hα=> by
   have hα_pos:0< α:=lt_trans ha₀_pos hα.1
   dsimp only
   rw[Real.rpow_neg hα_pos.le,Real.rpow_two];field_simp[hα_pos.ne',hL_pos.ne']
  rw[setIntegral_congr_fun measurableSet_Ioc heq,integral_const_mul,← intervalIntegral.integral_of_le ha₀_le_1,
    integral_rpow (Or.inr ⟨by norm_num,fun h0=> by rw[Set.uIcc_of_le ha₀_le_1]at h0;linarith[h0.1]⟩)]
  have hpow:a₀ ^((-2:ℝ)+1)=2*L:=by
   rw[show(-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one];simp[a₀]
  rw[Real.one_rpow,hpow]
  have hval:(1/L)*((1 -2*L)/(-2+1))=2 -1/L:=by field_simp[hL_pos.ne'];ring
  rw[hval];have:0≤ 1/L:=by positivity
  linarith
 ·
  have heq:Set.EqOn (fun α:ℝ=> Real.sqrt (1/(α*L))) (fun α=> (1/Real.sqrt L)*α ^(-(1/2:ℝ))) (Set.Ioc a₀ 1):=fun α hα=> by
   have hα_pos:0< α:=lt_trans ha₀_pos hα.1
   dsimp only
   rw[Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_mul hα_pos.le,Real.rpow_neg hα_pos.le,← Real.sqrt_eq_rpow]
   field_simp[(Real.sqrt_pos.2 hα_pos).ne',(Real.sqrt_pos.2 hL_pos).ne']
  rw[setIntegral_congr_fun measurableSet_Ioc heq,integral_const_mul,← intervalIntegral.integral_of_le ha₀_le_1,
    integral_rpow (Or.inl (by norm_num))]
  have hnn:0≤ a₀ ^(-(1/2:ℝ)+1):=by positivity
  have hle1:a₀ ^(-(1/2:ℝ)+1)≤ 1:=Real.rpow_le_one ha₀_pos.le ha₀_le_1 (by norm_num)
  have h1:(1 -a₀ ^(-(1/2:ℝ)+1))/(-(1/2:ℝ)+1)≤ 2:=by
   rw[show-(1/2:ℝ)+1=1/2 by norm_num];linarith
  have h1_nn:0≤ (1 -a₀ ^(-(1/2:ℝ)+1))/(-(1/2:ℝ)+1):=by
   rw[show-(1/2:ℝ)+1=1/2 by norm_num];linarith
  have hsq1:1≤ Real.sqrt L:=Real.one_le_sqrt.2 (by linarith)
  have hinv1:1/Real.sqrt L≤ 1:=div_le_one_of_le₀ hsq1 (by positivity)
  rw[Real.one_rpow]
  nlinarith
end IntegralHalasz
set_option maxHeartbeats 4000000 in
theorem sub_H2:
  OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2:=by
 refine⟨10 ^40,Real.exp 100,Real.exp 10000,by positivity,?_⟩
 intro X P₁ Q₁ u hX hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi Y Scond h hh1 hhmul hhbnd C₁ hC₁ hSmooth M₀ hM₀_lt hM₀_min
 set L:=Real.log X
 have hX_pos:0< X:=lt_of_lt_of_le (Real.exp_pos 10000) hX
 have hL_ge:10000≤ L:=by have:=Real.log_le_log (Real.exp_pos 10000) hX;rwa[Real.log_exp]at this
 have hL_pos:0< L:=by linarith
 have hsq_ge:100≤ Real.sqrt L:=by rw[show(100:ℝ)=Real.sqrt 10000 by norm_num];exact Real.sqrt_le_sqrt hL_ge
 have hlogY:Real.log Y=Real.sqrt L:=Real.log_exp _
 have hlogY_pos:0< Real.log Y:=by linarith
 have hY_pos:0< Y:=Real.exp_pos _
 have hu_pos:0< u:=by linarith
 have he2_pos:0< Real.exp 2:=Real.exp_pos 2
 have hlogu_ge_half:(1/2:ℝ)*L≤ Real.log u:=by
  have h1:=Real.log_le_log (by linarith) hu_lo
  rw[Real.log_div hX_pos.ne' (by norm_num)]at h1
  have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  linarith
 have hlogu_le:Real.log u≤ 2*L:=by
  have h1:=Real.log_le_log hu_pos hu_hi
  rw[Real.log_mul (by norm_num) hX_pos.ne']at h1
  have hlog2:Real.log 2≤ 1:=by linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2)]
  linarith
 have hu_ge_e4:Real.exp 4≤ u:=by
  have:=Real.exp_le_exp.2 (show(4:ℝ)≤ Real.log u by linarith)
  rwa[Real.exp_log hu_pos]at this
 have he2_le_u:Real.exp 2≤ u:=(Real.exp_le_exp.2 (by norm_num:(2:ℝ)≤ 4)).trans hu_ge_e4
 set g:ℕ → ℂ:=Scond.indicator h
 have hg_bd:∀n,‖g n‖≤ 1:=fun n=> by
  by_cases hn:n∈Scond
  ·simp only[g,Set.indicator_of_mem hn];exact hhbnd n
  ·simp only[g,Set.indicator_of_notMem hn,norm_zero];norm_num
 have habs:=IntegralHalasz.fubini_absorption g hg_bd u hu_ge_e4
 let logS:ℕ → ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=> (p:ℝ)≤ Y),(n.factorization p:ℝ)*Real.log (p:ℝ)
 let logR:ℕ → ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ)),(n.factorization p:ℝ)*Real.log (p:ℝ)
 have hlog_split:∀n:ℕ,1≤ n → Real.log (n:ℝ)=logS n+logR n:=by
  intro n hn
  have hprod:(n:ℝ)=∏p∈n.primeFactors,(p:ℝ) ^(n.factorization p):=by
   conv_lhs=> rw[← Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.1 hn)]
   rw[Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
   exact Finset.prod_congr rfl fun p _=> by simp
  conv_lhs=> rw[hprod]
  rw[Real.log_prod fun p hp=> pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne')]
  have hsum:∑p∈n.primeFactors,Real.log ((p:ℝ) ^(n.factorization p))=
    ∑p∈n.primeFactors,(n.factorization p:ℝ)*Real.log (p:ℝ):=
   Finset.sum_congr rfl fun p _=> Real.log_pow _ _
  rw[hsum]
  simp only[logS,logR]
  rw[← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2=> by linarith)]
  congr 1;ext p;simp only[Finset.mem_union,Finset.mem_filter]
  constructor
  ·intro hp;by_cases hle:(p:ℝ)≤ Y
   ·exact Or.inl ⟨hp,hle⟩
   ·exact Or.inr ⟨hp,lt_of_not_ge hle⟩
  ·rintro (⟨hp,_⟩ | ⟨hp,_⟩)<;> exact hp
 set LR:ℝ → ℂ:=fun y=>∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(logR n:ℂ)
 set LS:ℝ → ℂ:=fun y=>∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(logS n:ℂ)
 have hL_tri:∀y∈Set.Icc (Real.exp 2) u,
   ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(Real.log (n:ℝ):ℂ)‖/(y ^2*Real.log y)≤
   ‖LS y‖/(y ^2*Real.log y)+‖LR y‖/(y ^2*Real.log y):=by
  intro y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
  have heq:(∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(Real.log (n:ℝ):ℂ))=LS y+LR y:=by
   simp only[LS,LR,← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun n hn=> by rw[hlog_split n (Finset.mem_Icc.mp hn).1,Complex.ofReal_add,mul_add]
  rw[heq,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
 have hLS_int_bd:=IntegralHalasz.L_smooth_int_bound X u hX hu_lo hu_hi g hg_bd
 have hmeas_sum:∀(w:ℕ → ℝ),Measurable (fun y:ℝ=> ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(w n:ℂ)‖):=fun w=>
  (measurable_of_countable (fun N:ℕ=> ‖∑n∈Finset.Icc 1 N,g n*(w n:ℂ)‖)).comp Nat.measurable_floor
 have hint_w:∀(w:ℕ → ℝ),(∀n,1≤ n → 0≤ w n∧w n≤ Real.log (n:ℝ)) →
   IntegrableOn (fun y:ℝ=> ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(w n:ℂ)‖/(y ^2*Real.log y)) (Set.Icc (Real.exp 2) u):=by
  intro w hw
  refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=1)).mono' ?_ ?_
  ·exact((hmeas_sum w).div ((measurable_id.pow_const 2).mul Real.measurable_log)).aestronglyMeasurable
  ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   have hlogy:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
   rw[Real.norm_of_nonneg (by positivity)]
   have h1:‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(w n:ℂ)‖≤ y*Real.log y:=by
    calc _≤∑n∈Finset.Icc 1 ⌊y⌋₊,‖g n*(w n:ℂ)‖:=norm_sum_le _ _
      _≤∑_n∈Finset.Icc 1 ⌊y⌋₊,Real.log y:=by
          refine Finset.sum_le_sum fun n hn=> ?_
          have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
          rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw n hn1).1]
          calc ‖g n‖*w n≤ 1*Real.log (n:ℝ):=mul_le_mul (hg_bd n) (hw n hn1).2 (hw n hn1).1 zero_le_one
            _≤ Real.log y:=by rw[one_mul];exact Real.log_le_log (by positivity) ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy_pos.le))
      _=(⌊y⌋₊:ℝ)*Real.log y:=by simp
      _≤ y*Real.log y:=mul_le_mul_of_nonneg_right (Nat.floor_le hy_pos.le) (by linarith)
   calc ‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(w n:ℂ)‖/(y ^2*Real.log y)
       ≤ (y*Real.log y)/(y ^2*Real.log y):=div_le_div_of_nonneg_right h1 (by positivity)
     _=1/y:=by field_simp[hy_pos.ne',(by linarith:Real.log y≠0)]
     _≤ 1:=div_le_one_of_le₀ (by linarith[Real.add_one_le_exp (2:ℝ),hy.1]) hy_pos.le
 have hwS:∀n,1≤ n → 0≤ logS n∧logS n≤ Real.log (n:ℝ):=fun n hn=>
  ⟨Finset.sum_nonneg fun p hp=> mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)),
   by rw[hlog_split n hn];linarith[Finset.sum_nonneg (s:=n.primeFactors.filter (fun p:ℕ=> Y< (p:ℝ))) (f:=fun p=> (n.factorization p:ℝ)*Real.log (p:ℝ)) fun p hp=> mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))]⟩
 have hwR:∀n,1≤ n → 0≤ logR n∧logR n≤ Real.log (n:ℝ):=fun n hn=>
  ⟨Finset.sum_nonneg fun p hp=> mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)),
   by rw[hlog_split n hn];linarith[(hwS n hn).1]⟩
 have hsplit_int:∫ y in Set.Icc (Real.exp 2) u,‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n*(Real.log (n:ℝ):ℂ)‖/(y ^2*Real.log y)≤
   (∫ y in Set.Icc (Real.exp 2) u,‖LS y‖/(y ^2*Real.log y))+
   (∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/(y ^2*Real.log y)):=by
  rw[← integral_add (hint_w logS hwS) (hint_w logR hwR)]
  exact setIntegral_mono_on (hint_w (fun n=> Real.log (n:ℝ)) fun n hn=> ⟨Real.log_nonneg (by exact_mod_cast hn),le_rfl⟩)
   ((hint_w logS hwS).add (hint_w logR hwR)) measurableSet_Icc hL_tri
 set a₀:=1/(2*L)
 set a₁:=1/(10*L ^(3/4:ℝ))
 have ha₀_pos:0< a₀:=by positivity
 have ha₁_pos:0< a₁:=by positivity
 have ha₀_le_a₁:a₀≤ a₁:=by
  simp only[a₀,a₁];refine one_div_le_one_div_of_le (by positivity) ?_
  have h1:(5:ℝ)≤ L ^(1/4:ℝ):=by
   have h5:(5:ℝ) ^(4:ℝ)≤ L:=by norm_num;linarith
   calc(5:ℝ)=((5:ℝ) ^(4:ℝ)) ^(1/4:ℝ):=by rw[← Real.rpow_mul (by norm_num)];norm_num
     _≤ L ^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have h2:L ^(3/4:ℝ)*L ^(1/4:ℝ)=L:=by rw[← Real.rpow_add hL_pos];norm_num
  nlinarith[Real.rpow_pos_of_pos hL_pos (3/4:ℝ)]
 have ha₁_le_1:a₁≤ 1:=by
  simp only[a₁];rw[div_le_one (by positivity)]
  have:(1:ℝ)≤ L ^(3/4:ℝ):=Real.one_le_rpow (by linarith) (by norm_num)
  linarith
 have ha₀_le_1:a₀≤ 1:=ha₀_le_a₁.trans ha₁_le_1
 have h1log_le:∀y∈Set.Icc (Real.exp 2) u,
   ‖LR y‖/(y ^2*Real.log y)≤ 20*∫ α in Set.Ioc a₀ 1,‖LR y‖/y ^(2+2*α):=by
  intro y hy
  have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
  have hlogy_ge2:2≤ Real.log y:=by have:=Real.log_le_log he2_pos hy.1;rwa[Real.log_exp]at this
  have hlogy_le2L:Real.log y≤ 2*L:=(Real.log_le_log hy_pos hy.2).trans hlogu_le
  have hint_α:∫ α in Set.Ioc a₀ 1,y ^(-(2*α))=(y ^(-2*a₀) -y ^(-2:ℝ))/(2*Real.log y):=by
   have heq:(fun α:ℝ=> y ^(-(2*α)))=fun α=> Real.exp (-(2*Real.log y)*α):=by
    funext α;rw[Real.rpow_def_of_pos hy_pos];congr 1;ring
   rw[heq,← intervalIntegral.integral_of_le ha₀_le_1]
   have hderiv:∀α∈Set.uIcc a₀ 1,
     HasDerivAt (fun t:ℝ=> Real.exp (-(2*Real.log y)*t)/(-(2*Real.log y)))
      (Real.exp (-(2*Real.log y)*α)) α:=fun α _=> by
    have h1:HasDerivAt (fun t:ℝ=> Real.exp (-(2*Real.log y)*t))
      (Real.exp (-(2*Real.log y)*α)*(-(2*Real.log y))) α:=by
     have:=((hasDerivAt_id α).const_mul (-(2*Real.log y))).exp
     simpa using this
    have h2:=h1.div_const (-(2*Real.log y))
    rwa[mul_div_cancel_right₀ _ (by linarith:-(2*Real.log y)≠0)]at h2
   have hcont:Continuous (fun α:ℝ=> Real.exp (-(2*Real.log y)*α)):=by fun_prop
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
   have h1:Real.exp (-(2*Real.log y)*1)=y ^(-2:ℝ):=by rw[Real.rpow_def_of_pos hy_pos];congr 1;ring
   have h0:Real.exp (-(2*Real.log y)*a₀)=y ^(-2*a₀):=by rw[Real.rpow_def_of_pos hy_pos];congr 1;ring
   rw[h1,h0];ring
  have hy_a0:1/8≤ y ^(-2*a₀):=by
   rw[Real.rpow_def_of_pos hy_pos]
   have h1:-2≤ Real.log y*(-2*a₀):=by
    have:Real.log y*(2*a₀)≤ 2:=by
     have h2a0:2*a₀=1/L:=by simp only[a₀];field_simp[hL_pos.ne']
     rw[h2a0,mul_one_div,div_le_iff₀ hL_pos];linarith
    linarith
   have h2:Real.exp (-2)≤ Real.exp (Real.log y*(-2*a₀)):=Real.exp_le_exp.2 h1
   have h3:(1/8:ℝ)≤ Real.exp (-2):=by
    rw[Real.exp_neg,one_div,inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
    have he1:Real.exp 1≤ 2.72:=Real.exp_one_lt_d9.le.trans (by norm_num)
    have he2:Real.exp 2=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];norm_num
    nlinarith[Real.exp_pos 1]
   linarith
  have hy_2:y ^(-2:ℝ)≤ 1/40:=by
   have h1:y ^(-2:ℝ)≤ (Real.exp 2) ^(-2:ℝ):=Real.rpow_le_rpow_of_nonpos he2_pos hy.1 (by norm_num)
   have h2:(Real.exp 2) ^(-2:ℝ)=Real.exp (-4):=by rw[Real.rpow_def_of_pos he2_pos,Real.log_exp];ring_nf
   have h3:Real.exp (-4)≤ 1/40:=by
    rw[Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos 4) (by norm_num)]
    have h4:(2:ℝ)≤ Real.exp 1:=by linarith[Real.add_one_le_exp (1:ℝ)]
    have h5:Real.exp 4=Real.exp 1*Real.exp 1*Real.exp 1*Real.exp 1:=by
     rw[← Real.exp_add,← Real.exp_add,← Real.exp_add];norm_num
    have he1:(8/3:ℝ)≤ Real.exp 1:=by
     have:=Real.sum_le_exp_of_nonneg zero_le_one 4
     simp[Finset.sum_range_succ,Nat.factorial]at this;linarith
    have he4:(8/3:ℝ) ^4≤ Real.exp 4:=by
     rw[h5];have:(8/3:ℝ) ^4=(8/3)*(8/3)*(8/3)*(8/3):=by ring
     rw[this];gcongr
    norm_num at he4;linarith
   linarith
  have h20:1/Real.log y≤ 20*∫ α in Set.Ioc a₀ 1,y ^(-(2*α)):=by
   rw[hint_α,div_le_iff₀ (by linarith:0< Real.log y)]
   have hrew:20*((y ^(-2*a₀) -y ^(-2:ℝ))/(2*Real.log y))*Real.log y=
     10*(y ^(-2*a₀) -y ^(-2:ℝ)):=by field_simp[(by linarith:Real.log y≠0)];ring
   rw[hrew];linarith
  have heq_int:∫ α in Set.Ioc a₀ 1,‖LR y‖/y ^(2+2*α)=
    (‖LR y‖/y ^2)*∫ α in Set.Ioc a₀ 1,y ^(-(2*α)):=by
   rw[← integral_const_mul];refine setIntegral_congr_fun measurableSet_Ioc fun α _=> ?_
   rw[Real.rpow_add hy_pos,Real.rpow_two,Real.rpow_neg hy_pos.le]
   field_simp[hy_pos.ne',(Real.rpow_pos_of_pos hy_pos (2*α)).ne']
  rw[heq_int,show ‖LR y‖/(y ^2*Real.log y)=(‖LR y‖/y ^2)*(1/Real.log y) by ring,
    ← mul_assoc,mul_comm 20,mul_assoc]
  exact mul_le_mul_of_nonneg_left h20 (by positivity)
 set P_le:=(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
 set P_gt:=(Finset.Icc 1 ⌊2*X⌋₊).filter (fun p=> Nat.Prime p∧Y< (p:ℝ))
 let f_le:ℕ → ℂ:=fun a=> if 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond then h a else 0
 let f_gt:ℕ → ℂ:=fun b=> if IntegralHalasz.isSmoothP P_gt b then h b else 0
 let f_all:ℕ → ℂ:=fun n=> if IntegralHalasz.isSmoothP (P_le∪P_gt) n∧n∈Scond then h n else 0
 have hf_all_eq:∀n∈Finset.Icc 1 ⌊u⌋₊,f_all n=g n:=by
  intro n hn
  have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
  have hn_le:n≤ ⌊2*X⌋₊:=(Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hu_hi)
  have hsm:IntegralHalasz.isSmoothP (P_le∪P_gt) n:=⟨hn1,fun p hp=> by
   have hp_pr:=Nat.prime_of_mem_primeFactors hp
   have hp_le:p≤ ⌊2*X⌋₊:=(Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hn_le
   by_cases hpY:(p:ℝ)≤ Y
   ·exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_pr.pos,Nat.le_floor hpY⟩,hp_pr⟩)
   ·exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_pr.pos,hp_le⟩,hp_pr,lt_of_not_ge hpY⟩)⟩
  by_cases hS:n∈Scond
  ·simp[f_all,g,hsm,hS]
  ·simp[f_all,g,hS]
 have hScond_cop:∀a b:ℕ,(∀p:ℕ,p.Prime → p∣b → Y< (p:ℝ)) → (a*b∈Scond ↔ a∈Scond):=by
  intro a b hb;constructor
  ·intro hab j hj hQjY
   obtain⟨q,hq,hqdvd,hlo,hhi⟩:=hab j hj hQjY
   have hqa:q∣a:=(hq.dvd_mul.1 hqdvd).resolve_right fun hqb=> by linarith[hb q hq hqb]
   exact⟨q,hq,hqa,hlo,hhi⟩
  ·intro ha j hj hQjY
   obtain⟨q,hq,hqa,hlo,hhi⟩:=ha j hj hQjY
   exact⟨q,hq,dvd_mul_of_dvd_left hqa b,hlo,hhi⟩
 have hFgt:=IntegralHalasz.F_gt_bounds X hX h hh1 hhmul hhbnd M₀ hM₀_min
 have h2X_e16:Real.exp 16≤ 2*X:=
  (Real.exp_le_exp.2 (by norm_num:(16:ℝ)≤ 10000)).trans (by linarith)
 rcases IntegralHalasz.smooth_Z_and_log_sq_bounds (2*X) h2X_e16 with⟨_,hlogsq_bd⟩
 set Bfun:ℝ → ℝ:=fun α=>
  if α≤ a₁ then C₁*Real.exp 72*(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))
  else 2/α
 have hper_alpha:∀α∈Set.Ioc a₀ 1,
   ∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/y ^(2+2*α)≤
    500*(Bfun α/α)+300*Real.sqrt (1/(α*L))+300*Real.exp 12*(1/(α ^2*L)):=by
  intro α hα
  have hα_pos:0< α:=lt_trans ha₀_pos hα.1
  have hα_le1:α≤ 1:=hα.2
  have hB_nn:0≤ Bfun α:=by simp only[Bfun];split_ifs<;> positivity
  have hF_bd:∀t:ℝ,|t| ≤ L/2 →
    ‖(∑' a:ℕ,f_le a*((a:ℝ):ℂ) ^(-(1+α+Complex.I*t)))*
     (∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t)))‖≤ Bfun α:=by
   intro t ht
   simp only[Bfun]
   split_ifs with hα_a1
   ·have hσ_lo:1+1/(2*L)≤ 1+α:=by linarith[hα.1]
    have hσ_hi:1+α≤ 1+1/(10*Real.sqrt L):=by
     have h1:Real.sqrt L≤ L ^(3/4:ℝ):=by
      rw[Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
     have h2:1/(10*L ^(3/4:ℝ))≤ 1/(10*Real.sqrt L):=
      one_div_le_one_div_of_le (by positivity) (by linarith)
     simp only[a₁]at hα_a1
     linarith
    have ht_X4:|t| ≤ X/4:=by
     have h4:=Real.sum_le_exp_of_nonneg hL_pos.le 3
     simp[Finset.sum_range_succ,Nat.factorial]at h4
     rw[Real.exp_log hX_pos]at h4;nlinarith[hL_ge]
    have hSm:=hSmooth (1+α) t hσ_lo hσ_hi ht_X4
    set D_le:ℝ:=∑p∈(Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
     (1 -(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re)/(p:ℝ)
    have hle_eq:(∑' a:ℕ,f_le a*((a:ℝ):ℂ) ^(-(1+α+Complex.I*t)))=
      ∑' a:ℕ,if 1≤ a∧(∀p:ℕ,p.Prime → p∣a → (p:ℝ)≤ Y)∧a∈Scond
       then h a*(a:ℂ) ^(-(((1+α:ℝ):ℂ)+Complex.I*(t:ℂ))) else 0:=by
     refine tsum_congr fun a=> ?_
     simp only[f_le];split_ifs
     ·push_cast;rfl
     ·simp
    rw[norm_mul,hle_eq]
    have ⟨hgt1,hgt2⟩:=hFgt.2 α t hα.1.le hα_a1 ht
    have hgt_min:‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
      Real.exp 70/Real.log Y*(Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2)+L ^(3/4:ℝ)):=by
     have h50_70:Real.exp 50≤ Real.exp 70:=Real.exp_le_exp.2 (by norm_num)
     have h1:‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
       Real.exp 70/Real.log Y*(L*Real.exp (-(M₀ -D_le -1))+L ^(3/4:ℝ)):=by
      refine hgt1.trans ?_
      have hL34:L*L ^(-(1/4:ℝ))=L ^(3/4:ℝ):=by
       rw[mul_comm L,← Real.rpow_add_one hL_pos.ne'];congr 1;norm_num
      have hrew:Real.exp 50*(L/Real.log Y)*(Real.exp (-(M₀ -D_le -1))+L ^(-(1/4:ℝ)))=
        Real.exp 50/Real.log Y*(L*Real.exp (-(M₀ -D_le -1))+L*L ^(-(1/4:ℝ))):=by ring
      rw[hrew,hL34]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h50_70 (by linarith[hlogY,hsq_ge])) (by positivity)
     have h2:‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
       Real.exp 70/Real.log Y*(1/α):=by
      convert hgt2 using 1;ring
     have hmin:min (L*Real.exp (-(M₀ -D_le -1))) (1/α)≤
       Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2):=by
      have hsq:(min (L*Real.exp (-(M₀ -D_le -1))) (1/α)) ^2≤
        (Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2)) ^2:=by
       have hle1:min (L*Real.exp (-(M₀ -D_le -1))) (1/α)≤ L*Real.exp (-(M₀ -D_le -1)):=min_le_left _ _
       have hle2:min (L*Real.exp (-(M₀ -D_le -1))) (1/α)≤ 1/α:=min_le_right _ _
       have hnn:0≤ min (L*Real.exp (-(M₀ -D_le -1))) (1/α):=le_min (by positivity) (by positivity)
       calc(min (L*Real.exp (-(M₀ -D_le -1))) (1/α)) ^2
           =min _ _*min _ _:=sq _
         _≤ (L*Real.exp (-(M₀ -D_le -1)))*(1/α):=mul_le_mul hle1 hle2 hnn (by positivity)
         _=(L/α)*Real.exp (-(M₀ -D_le -1)):=by ring
         _=(Real.sqrt (L/α)) ^2*(Real.exp (-(M₀ -D_le -1)/2)) ^2:=by
             rw[Real.sq_sqrt (by positivity),sq,← Real.exp_add];congr 2;ring
         _=(Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2)) ^2:=by ring
      nlinarith[le_min (show 0≤ L*Real.exp (-(M₀ -D_le -1)) by positivity) (show 0≤ 1/α by positivity),
        show 0≤ Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2) by positivity]
     have hmin2:min (L*Real.exp (-(M₀ -D_le -1))+L ^(3/4:ℝ)) (1/α)≤
       min (L*Real.exp (-(M₀ -D_le -1))) (1/α)+L ^(3/4:ℝ):=by
      rcases le_total (L*Real.exp (-(M₀ -D_le -1))) (1/α) with hlt|hge
      ·rw[min_eq_left hlt];exact min_le_left _ _
      ·rw[min_eq_right hge];exact(min_le_right _ _).trans (by linarith[show 0≤ L ^(3/4:ℝ) by positivity])
     have hboth:‖∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-(1+α+Complex.I*t))‖≤
       Real.exp 70/Real.log Y*min (L*Real.exp (-(M₀ -D_le -1))+L ^(3/4:ℝ)) (1/α):=by
      rw[mul_min_of_nonneg _ _ (by positivity)];exact le_min h1 h2
     exact hboth.trans (mul_le_mul_of_nonneg_left (hmin2.trans (add_le_add hmin le_rfl)) (by positivity))
    have hDle_nn:0≤ D_le:=Finset.sum_nonneg fun p _=> by
     have hre:(h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))).re≤ 1:=by
      calc _≤ ‖h p*Complex.exp (-Complex.I*t*Real.log (p:ℝ))‖:=Complex.re_le_norm _
        _=‖h p‖*‖Complex.exp (((-t*Real.log (p:ℝ):ℝ):ℂ)*I)‖:=by rw[norm_mul];congr 3;push_cast;ring
        _=‖h p‖*1:=by rw[Complex.norm_exp_ofReal_mul_I]
        _≤ 1:=by linarith[hhbnd p]
     exact div_nonneg (by linarith) (Nat.cast_nonneg p)
    have hexp_le1:Real.exp (-D_le/2)≤ 1:=Real.exp_le_one_iff.2 (by linarith)
    calc ‖_‖*‖_‖
        ≤ (C₁*Real.log Y*Real.exp (-D_le/2))*
          (Real.exp 70/Real.log Y*(Real.sqrt (L/α)*Real.exp (-(M₀ -D_le -1)/2)+L ^(3/4:ℝ))):=
          mul_le_mul hSm hgt_min (norm_nonneg _) (by positivity)
      _=C₁*Real.exp 70*(Real.sqrt (L/α)*(Real.exp (-D_le/2)*Real.exp (-(M₀ -D_le -1)/2))+
            Real.exp (-D_le/2)*L ^(3/4:ℝ)):=by
          field_simp[(by linarith[hlogY,hsq_ge]:Real.log Y≠0)]
      _≤ C₁*Real.exp 70*(Real.sqrt (L/α)*(Real.exp 2*Real.exp (-M₀/2))+1*L ^(3/4:ℝ)):=by
          have hexp_comb:Real.exp (-D_le/2)*Real.exp (-(M₀ -D_le -1)/2)≤ Real.exp 2*Real.exp (-M₀/2):=by
            rw[← Real.exp_add,← Real.exp_add];exact Real.exp_le_exp.2 (by linarith)
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hexp_comb (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hexp_le1 (by positivity))) (by positivity)
      _≤ C₁*Real.exp 72*(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ)):=by
          have h1:Real.exp 72=Real.exp 70*Real.exp 2:=by rw[← Real.exp_add];norm_num
          have he2:(1:ℝ)≤ Real.exp 2:=Real.one_le_exp (by norm_num)
          have h3:Real.sqrt (L/α)*(Real.exp 2*Real.exp (-M₀/2))+1*L ^(3/4:ℝ)≤
              Real.exp 2*(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ)):=by
            nlinarith[he2,show 0≤ L ^(3/4:ℝ) by positivity]
          calc C₁*Real.exp 70*(Real.sqrt (L/α)*(Real.exp 2*Real.exp (-M₀/2))+1*L ^(3/4:ℝ))
              ≤ C₁*Real.exp 70*(Real.exp 2*(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))):=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _=C₁*Real.exp 72*(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ)):=by rw[h1];ring
   ·exact IntegralHalasz.F_prod_norm_le_two_div X Y hY_pos Scond h hhmul hhbnd α t hα_pos hα_le1
  let aR:ℕ → ℂ:=fun n=> f_all n*(logR n:ℂ)
  have haR0:aR 0=0:=by simp[aR,f_all,IntegralHalasz.isSmoothP]
  have haR_bd:∀n:ℕ,1≤ n → ‖aR n‖≤ 1*(1+Real.log (n:ℝ)):=fun n hn=> by
   simp only[aR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn).1]
   have hf1:‖f_all n‖≤ 1:=by simp only[f_all];split_ifs;exact hhbnd n;simp
   calc ‖f_all n‖*logR n≤ 1*Real.log (n:ℝ):=mul_le_mul hf1 (hwR n hn).2 (hwR n hn).1 zero_le_one
     _≤ 1*(1+Real.log (n:ℝ)):=by linarith
  have hpl:=IntegralHalasz.dirichlet_plancherel (1+α) 1 (by linarith) zero_le_one aR haR0 haR_bd
  set Φ:ℝ → ℝ:=fun t=>
   ‖(∑' n:ℕ,aR n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2
  have hΦ_int:Integrable Φ:=hpl.1
  have hΦ_split:∫ t:ℝ,Φ t=
    (∫ t in Set.Icc (-(L/2)) (L/2),Φ t)+
    ((∫ t in Set.Iio (-(L/2)),Φ t)+(∫ t in Set.Ioi (L/2),Φ t)):=by
   have huniv:(Set.univ:Set ℝ)=Set.Icc (-(L/2)) (L/2)∪(Set.Iio (-(L/2))∪Set.Ioi (L/2)):=by
    ext t;simp only[Set.mem_univ,Set.mem_union,Set.mem_Icc,Set.mem_Iio,Set.mem_Ioi,true_iff]
    by_cases h1:t< -(L/2)
    ·exact Or.inr (Or.inl h1)
    ·by_cases h2:L/2< t
     ·exact Or.inr (Or.inr h2)
     ·exact Or.inl ⟨by linarith,by linarith⟩
   rw[← setIntegral_univ,huniv,
     setIntegral_union (Set.disjoint_union_right.2 ⟨Set.disjoint_left.2 fun t ht1 ht2=> by linarith[ht1.1,Set.mem_Iio.1 ht2],
      Set.disjoint_left.2 fun t ht1 ht2=> by linarith[ht1.2,Set.mem_Ioi.1 ht2]⟩)
      (measurableSet_Iio.union measurableSet_Ioi) hΦ_int.integrableOn (hΦ_int.integrableOn.union hΦ_int.integrableOn),
     setIntegral_union (Set.disjoint_left.2 fun t ht1 ht2=> by linarith[Set.mem_Iio.1 ht1,Set.mem_Ioi.1 ht2]) measurableSet_Ioi hΦ_int.integrableOn hΦ_int.integrableOn]
  have hinner:∫ t in Set.Icc (-(L/2)) (L/2),Φ t≤ 250000*(Bfun α) ^2*(1/α):=by
   let aG:ℕ → ℂ:=fun n=> f_gt n*(Λ n:ℂ)
   have haG0:aG 0=0:=by simp[aG]
   have haG_bd:∀n:ℕ,1≤ n → ‖aG n‖≤ 1*(1+Real.log (n:ℝ)):=fun n hn=> by
    simp only[aG,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hf1:‖f_gt n‖≤ 1:=by simp only[f_gt];split_ifs;exact hhbnd n;simp
    calc ‖f_gt n‖*Λ n≤ 1*Real.log (n:ℝ):=mul_le_mul hf1 ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      _≤ 1*(1+Real.log (n:ℝ)):=by linarith
   have hplG:=IntegralHalasz.dirichlet_plancherel (1+α) 1 (by linarith) zero_le_one aG haG0 haG_bd
   have hG_int_le:∫ t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2≤
     2*Real.pi*(4200*(1/α)):=by
    have hfgt_sm:∀n,¬IntegralHalasz.isSmoothP ((Finset.Icc 5 ⌊2*X⌋₊).filter Nat.Prime) n → f_gt n=0:=by
     intro n hn;simp only[f_gt,ite_eq_right_iff];intro hsm;exfalso;apply hn
     refine⟨hsm.1,fun p hp=> ?_⟩
     have hmem:=hsm.2 p hp
     simp only[P_gt,Finset.mem_filter,Finset.mem_Icc]at hmem ⊢
     have hp5:5≤ p:=by
      have h100:(100:ℝ)≤ Y:=(by linarith[Real.add_one_le_exp (100:ℝ)]:(100:ℝ)≤ Real.exp 100).trans (Real.exp_le_exp.2 hsq_ge)
      have:(5:ℝ)< (p:ℝ):=by linarith[hmem.2.2]
      exact_mod_cast this.le
     exact⟨⟨hp5,hmem.1.2⟩,hmem.2.1⟩
    have h1:=IntegralHalasz.g_vonMangoldt_L2_bound (2*X) α h2X_e16 hα_pos hα_le1 f_gt
     (fun n=> by simp only[f_gt];split_ifs;exact hhbnd n;simp) hfgt_sm
    have h2:=hplG.2
    have hpi_pos:0< 2*Real.pi:=by positivity
    have hmul:∫ t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2=
      2*Real.pi*∫ v in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aG n‖ ^2*Real.exp (-2*(1+α)*v):=by
     rw[h2];field_simp[hpi_pos.ne']
    rw[hmul]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) hpi_pos.le
   have hpt:∀t∈Set.Icc (-(L/2)) (L/2),
     Φ t≤ (Bfun α) ^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2:=by
    intro t ht
    set s:ℂ:=((1+α:ℝ):ℂ)+Complex.I*t
    have hfac:=IntegralHalasz.dirichlet_rough_factor X Y hX hY_pos Scond hScond_cop h hh1 hhmul hhbnd s (by simp[s];linarith)
    have hbd:=hF_bd t (abs_le.2 ht)
    simp only[Φ,aR,aG]
    have hs_eq:-(((1+α:ℝ):ℂ)+Complex.I*t)=-s:=rfl
    have hs_eq2:-((1:ℂ)+(α:ℂ)+Complex.I*t)=-s:=by simp[s]
    have hfac':(∑' n:ℕ,f_all n*(logR n:ℂ)*((n:ℝ):ℂ) ^(-s))=
      ((∑' a:ℕ,f_le a*((a:ℝ):ℂ) ^(-s))*(∑' b:ℕ,f_gt b*((b:ℝ):ℂ) ^(-s)))*
       (∑' m:ℕ,f_gt m*(Λ m:ℂ)*((m:ℝ):ℂ) ^(-s)):=hfac
    simp_rw[hs_eq]
    rw[hfac',mul_div_assoc,norm_mul,mul_pow]
    simp_rw[← hs_eq2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _)
   calc ∫ t in Set.Icc (-(L/2)) (L/2),Φ t
       ≤ ∫ t in Set.Icc (-(L/2)) (L/2),(Bfun α) ^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2:=
         setIntegral_mono_on hΦ_int.integrableOn (hplG.1.const_mul _).integrableOn measurableSet_Icc hpt
     _≤ ∫ t:ℝ,(Bfun α) ^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2:=
         setIntegral_le_integral (hplG.1.const_mul _) (Filter.Eventually.of_forall fun _=> by positivity)
     _=(Bfun α) ^2*∫ t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))/((1+α:ℝ)+Complex.I*t)‖ ^2:=
         integral_const_mul _ _
     _≤ (Bfun α) ^2*(2*Real.pi*(4200*(1/α))):=by gcongr
     _≤ 250000*(Bfun α) ^2*(1/α):=by
         have hpi:Real.pi≤ 4:=Real.pi_lt_four.le
         have:0≤ (Bfun α) ^2*(1/α):=by positivity
         nlinarith
  have houter:(∫ t in Set.Iio (-(L/2)),Φ t)+(∫ t in Set.Ioi (L/2),Φ t)≤
    51200/L+6400/(α ^3*L ^2):=by
   let b:ℕ → ℂ:=fun n=> if n=0 then 0 else aR n*(((n:ℝ) ^(-(1+α)):ℝ):ℂ)
   have hb0:b 0=0:=by simp[b]
   have hterm_eq:∀t:ℝ,(∑' n:ℕ,aR n*((n:ℝ):ℂ) ^(-((1+α:ℝ)+Complex.I*t)))=
     ∑' n:ℕ,b n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I):=fun t=> tsum_congr fun n=> by
    by_cases hn:n=0
    ·subst hn;simp[aR,b,haR0]
    ·have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
     simp only[b,if_neg hn]
     rw[Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),← Complex.ofReal_log hn_pos.le,
       Real.rpow_def_of_pos hn_pos (-(1+α))]
     have heq:(Real.log (n:ℝ):ℂ)*-(((1+α:ℝ):ℂ)+Complex.I*t)=
       ((Real.log (n:ℝ)*-(1+α):ℝ):ℂ)+(↑(-(t*Real.log (n:ℝ)))*I):=by push_cast;ring
     rw[heq,Complex.exp_add,Complex.ofReal_exp];ring
   have hb_norm:∀n:ℕ,1≤ n → ‖b n‖≤ Real.log (n:ℝ)*(n:ℝ) ^(-(1+α)):=fun n hn=> by
    have hn0:n≠0:=by omega
    simp only[b,if_neg hn0,aR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn).1,
     Real.norm_of_nonneg (by positivity:0≤ (n:ℝ) ^(-(1+α)))]
    have hf1:‖f_all n‖≤ 1:=by simp only[f_all];split_ifs;exact hhbnd n;simp
    calc ‖f_all n‖*logR n*(n:ℝ) ^(-(1+α))≤ 1*Real.log (n:ℝ)*(n:ℝ) ^(-(1+α)):=by gcongr;exact(hwR n hn).2
      _=Real.log (n:ℝ)*(n:ℝ) ^(-(1+α)):=by ring
   have hts:=IntegralHalasz.tsum_rpow_neg_one_add_le α hα_pos hα_le1
   have hts_half:=IntegralHalasz.tsum_rpow_neg_one_add_le (α/2) (by linarith) (by linarith)
   have hsum_b1:Summable (fun n:ℕ=> ‖b n‖):=by
    refine(hts_half.1.mul_left (2/α)).of_nonneg_of_le (fun _=> norm_nonneg _) fun n=> ?_
    by_cases hn:n=0
    ·subst hn;simp[hb0]
    ·have hn1:1≤ n:=by omega
     have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
     simp only[if_pos hn1]
     have hlog_le:Real.log (n:ℝ)≤ (2/α)*(n:ℝ) ^(α/2):=by
      have h1:Real.log ((n:ℝ) ^(α/2))≤ (n:ℝ) ^(α/2):=by
       linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (α/2))]
      rw[Real.log_rpow hn_pos]at h1
      rw[div_mul_eq_mul_div,le_div_iff₀ hα_pos];linarith
     calc ‖b n‖≤ Real.log (n:ℝ)*(n:ℝ) ^(-(1+α)):=hb_norm n hn1
       _≤ ((2/α)*(n:ℝ) ^(α/2))*(n:ℝ) ^(-(1+α)):=by gcongr
       _=(2/α)*(n:ℝ) ^(-(1+α/2)):=by
           rw[mul_assoc,← Real.rpow_add hn_pos];congr 2;ring
   have hsum_b2:Summable (fun n:ℕ=> ‖b n‖ ^2)∧(∑' n:ℕ,‖b n‖ ^2)≤ 64:=by
    have hts_ls:=IntegralHalasz.tsum_log_sq_div_sq_le
    have hpt:∀n:ℕ,‖b n‖ ^2≤ if 1≤ n then (Real.log (n:ℝ)) ^2/(n:ℝ) ^2 else 0:=fun n=> by
     by_cases hn:n=0
     ·subst hn;simp[hb0]
     ·have hn1:1≤ n:=by omega
      have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
      simp only[if_pos hn1]
      have h1:=pow_le_pow_left₀ (norm_nonneg _) (hb_norm n hn1) 2
      rw[mul_pow]at h1
      have h2:((n:ℝ) ^(-(1+α))) ^2≤ 1/(n:ℝ) ^2:=by
       rw[sq,← Real.rpow_add hn_pos,one_div,← Real.rpow_two (n:ℝ),← Real.rpow_neg hn_pos.le]
       exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      calc ‖b n‖ ^2≤ (Real.log (n:ℝ)) ^2*((n:ℝ) ^(-(1+α))) ^2:=h1
        _≤ (Real.log (n:ℝ)) ^2*(1/(n:ℝ) ^2):=mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _=(Real.log (n:ℝ)) ^2/(n:ℝ) ^2:=by ring
    have hsm:=hts_ls.1.of_nonneg_of_le (fun _=> sq_nonneg _) hpt
    exact⟨hsm,(Summable.tsum_le_tsum hpt hsm hts_ls.1).trans hts_ls.2⟩
   have hsum_nb2:Summable (fun n:ℕ=> (n:ℝ)*‖b n‖ ^2)∧(∑' n:ℕ,(n:ℝ)*‖b n‖ ^2)≤ 8/α ^3:=by
    have hpt:∀n:ℕ,(n:ℝ)*‖b n‖ ^2≤ (4/α ^2)*(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=fun n=> by
     by_cases hn:n=0
     ·subst hn;simp[hb0]
     ·have hn1:1≤ n:=by omega
      have hn_pos:(0:ℝ)< (n:ℝ):=by positivity
      simp only[if_pos hn1]
      have hlog_le:Real.log (n:ℝ)≤ (2/α)*(n:ℝ) ^(α/2):=by
       have h1:Real.log ((n:ℝ) ^(α/2))≤ (n:ℝ) ^(α/2):=by
        linarith[Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (α/2))]
       rw[Real.log_rpow hn_pos]at h1
       rw[div_mul_eq_mul_div,le_div_iff₀ hα_pos];linarith
      have hlog_sq:(Real.log (n:ℝ)) ^2≤ (4/α ^2)*(n:ℝ) ^α:=by
       have h1:(Real.log (n:ℝ)) ^2≤ ((2/α)*(n:ℝ) ^(α/2)) ^2:=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn1)) hlog_le 2
       have h2:((2/α)*(n:ℝ) ^(α/2)) ^2=(4/α ^2)*(n:ℝ) ^α:=by
        rw[mul_pow,div_pow,sq ((n:ℝ) ^(α/2)),← Real.rpow_add hn_pos];norm_num
       linarith
      have h1:=pow_le_pow_left₀ (norm_nonneg _) (hb_norm n hn1) 2
      rw[mul_pow]at h1
      have hpow:(n:ℝ)*((n:ℝ) ^α*((n:ℝ) ^(-(1+α))) ^2)=(n:ℝ) ^(-(1+α)):=by
       rw[sq,← Real.rpow_add hn_pos,← Real.rpow_add hn_pos,mul_comm (n:ℝ),← Real.rpow_add_one hn_pos.ne']
       congr 1;ring
      calc(n:ℝ)*‖b n‖ ^2≤ (n:ℝ)*((Real.log (n:ℝ)) ^2*((n:ℝ) ^(-(1+α))) ^2):=by gcongr
        _≤ (n:ℝ)*(((4/α ^2)*(n:ℝ) ^α)*((n:ℝ) ^(-(1+α))) ^2):=by gcongr
        _=(4/α ^2)*((n:ℝ)*((n:ℝ) ^α*((n:ℝ) ^(-(1+α))) ^2)):=by ring
        _=(4/α ^2)*(n:ℝ) ^(-(1+α)):=by rw[hpow]
    have hsm:=(hts.1.mul_left (4/α ^2)).of_nonneg_of_le (fun _=> by positivity) hpt
    refine⟨hsm,?_⟩
    calc∑' n:ℕ,(n:ℝ)*‖b n‖ ^2
        ≤∑' n:ℕ,(4/α ^2)*(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=Summable.tsum_le_tsum hpt hsm (hts.1.mul_left _)
      _=(4/α ^2)*∑' n:ℕ,(if 1≤ n then (n:ℝ) ^(-(1+α)) else 0):=tsum_mul_left
      _≤ (4/α ^2)*(2/α):=mul_le_mul_of_nonneg_left hts.2 (by positivity)
      _=8/α ^3:=by ring
   have hsum_tot:Summable (fun n:ℕ=> (L+(n:ℝ))*‖b n‖ ^2):=by
    have heq:(fun n:ℕ=> (L+(n:ℝ))*‖b n‖ ^2)=fun n=> L*‖b n‖ ^2+(n:ℝ)*‖b n‖ ^2:=by
     funext n;ring
    rw[heq];exact(hsum_b2.1.mul_left L).add hsum_nb2.1
   have hΦ_eq:Φ=fun t=>
     ‖(∑' n:ℕ,b n*Complex.exp (↑(-(t*Real.log (n:ℝ)))*I))/((1+α:ℝ)+Complex.I*t)‖ ^2:=by
    funext t;simp only[Φ,hterm_eq t]
   have hout:=IntegralHalasz.outer_dirichlet_L2_bound α L hα_pos (by linarith) b hb0 hsum_b1 hsum_tot (hΦ_eq▸hΦ_int)
   rw[← hΦ_eq]at hout
   have htsum_tot:(∑' n:ℕ,(L+(n:ℝ))*‖b n‖ ^2)≤ L*64+8/α ^3:=by
    have heq:(fun n:ℕ=> (L+(n:ℝ))*‖b n‖ ^2)=fun n=> L*‖b n‖ ^2+(n:ℝ)*‖b n‖ ^2:=by
     funext n;ring
    rw[heq,Summable.tsum_add (hsum_b2.1.mul_left L) hsum_nb2.1,tsum_mul_left]
    linarith[mul_le_mul_of_nonneg_left hsum_b2.2 hL_pos.le,hsum_nb2.2]
   calc(∫ t in Set.Iio (-(L/2)),Φ t)+(∫ t in Set.Ioi (L/2),Φ t)
       ≤ (800/L ^2)*(L*64+8/α ^3):=hout.trans (mul_le_mul_of_nonneg_left htsum_tot (by positivity))
     _=51200/L+6400/(α ^3*L ^2):=by field_simp[hL_pos.ne',hα_pos.ne'];ring
  have hL2_u:∫ v in Ioi (0:ℝ),‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖ ^2*Real.exp (-2*(1+α)*v)≤
    250000*(Bfun α) ^2*(1/α)+51200/L+6400/(α ^3*L ^2):=by
   have h1:1/(2*Real.pi)≤ 1:=by
    rw[div_le_one (by positivity)];linarith[Real.pi_gt_three]
   rw[hpl.2,hΦ_split]
   have hnn:0≤ (∫ t in Set.Icc (-(L/2)) (L/2),Φ t)+((∫ t in Set.Iio (-(L/2)),Φ t)+(∫ t in Set.Ioi (L/2),Φ t)):=
    add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _=> sq_nonneg _)
     (add_nonneg (setIntegral_nonneg measurableSet_Iio fun _ _=> sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _=> sq_nonneg _))
   calc(1/(2*Real.pi))*_≤ 1*_:=mul_le_mul_of_nonneg_right h1 hnn
     _≤ _:=by rw[one_mul];linarith
  have hL2_y:∫ y in Set.Icc (Real.exp 2) u,‖LR y‖ ^2/y ^(3+2*α)≤
    250000*(Bfun α) ^2*(1/α)+51200/L+6400/(α ^3*L ^2):=by
   have hcov:∫ y in Set.Icc (Real.exp 2) u,‖LR y‖ ^2/y ^(3+2*α)=
     ∫ v in Set.Icc (2:ℝ) (Real.log u),‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖ ^2*Real.exp (-2*(1+α)*v):=by
    have himg:Real.exp '' Set.Icc (2:ℝ) (Real.log u)=Set.Icc (Real.exp 2) u:=by
     ext y;simp only[Set.mem_image,Set.mem_Icc]
     constructor
     ·rintro⟨v,⟨h1,h2⟩,rfl⟩
      refine⟨Real.exp_le_exp.2 h1,?_⟩
      have:=Real.exp_le_exp.2 h2;rwa[Real.exp_log hu_pos]at this
     ·rintro⟨h1,h2⟩
      have hy:0< y:=lt_of_lt_of_le he2_pos h1
      refine⟨Real.log y,⟨?_,Real.log_le_log hy h2⟩,Real.exp_log hy⟩
      have:=Real.log_le_log he2_pos h1;rwa[Real.log_exp]at this
    rw[← himg,MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun v _=> (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv=> ?_
    have hexp_le:Real.exp v≤ u:=by
     have:=Real.exp_le_exp.2 hv.2;rwa[Real.exp_log hu_pos]at this
    have hLR_eq:LR (Real.exp v)=∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n:=by
     refine Finset.sum_congr rfl fun n hn=> ?_
     have hnu:n∈Finset.Icc 1 ⌊u⌋₊:=Finset.mem_Icc.2 ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hexp_le)⟩
     simp only[aR,hf_all_eq n hnu]
    rw[abs_of_pos (Real.exp_pos v),smul_eq_mul,hLR_eq,Real.rpow_def_of_pos (Real.exp_pos v),Real.log_exp]
    have hpow_eq:Real.exp v/Real.exp (v*(3+2*α))=Real.exp (-2*(1+α)*v):=by
     rw[← Real.exp_sub];congr 1;ring
    rw[mul_div_assoc',mul_comm (Real.exp v),mul_div_assoc,hpow_eq]
   rw[hcov]
   have hsub_set:Set.Icc (2:ℝ) (Real.log u)⊆Ioi (0:ℝ):=fun v hv=> Set.mem_Ioi.2 (by linarith[hv.1])
   have hint_Ioi:IntegrableOn (fun v:ℝ=> ‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖ ^2*Real.exp (-2*(1+α)*v)) (Ioi 0):=by
    refine(integrableOn_exp_mul_Ioi (show-α< 0 by linarith) 0).const_mul ((2/α) ^2) |>.mono' ?_ ?_
    ·exact(((measurable_of_countable (fun N:ℕ=> ‖∑n∈Finset.Icc 1 N,aR n‖)).comp (Nat.measurable_floor.comp Real.measurable_exp)).pow_const 2 |>.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    ·refine(ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv=> ?_)
     rw[Real.norm_of_nonneg (by positivity)]
     have hsum_bd:‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖≤ (2/α)*Real.exp ((1+α/2)*v):=by
      have h1:‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖≤ Real.exp v*v:=by
       calc _≤∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,‖aR n‖:=norm_sum_le _ _
         _≤∑_n∈Finset.Icc 1 ⌊Real.exp v⌋₊,v:=by
             refine Finset.sum_le_sum fun n hn=> ?_
             have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
             simp only[aR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn1).1]
             have hf1:‖f_all n‖≤ 1:=by simp only[f_all];split_ifs;exact hhbnd n;simp
             have hlogn:Real.log (n:ℝ)≤ v:=by
               have:=Real.log_le_log (by positivity) ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos v).le))
               rwa[Real.log_exp]at this
             calc ‖f_all n‖*logR n≤ 1*Real.log (n:ℝ):=mul_le_mul hf1 (hwR n hn1).2 (hwR n hn1).1 zero_le_one
               _≤ v:=by rw[one_mul];exact hlogn
         _=(⌊Real.exp v⌋₊:ℝ)*v:=by simp
         _≤ Real.exp v*v:=mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos v).le) (Set.mem_Ioi.1 hv).le
      have hv_le:v≤ (2/α)*Real.exp (α/2*v):=by
       have h2:α/2*v≤ Real.exp (α/2*v):=by linarith[Real.add_one_le_exp (α/2*v)]
       rw[div_mul_eq_mul_div,le_div_iff₀ hα_pos];linarith
      calc ‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖≤ Real.exp v*((2/α)*Real.exp (α/2*v)):=
            h1.trans (mul_le_mul_of_nonneg_left hv_le (Real.exp_pos v).le)
        _=(2/α)*Real.exp ((1+α/2)*v):=by rw[← mul_assoc,mul_comm (Real.exp v),mul_assoc,← Real.exp_add];congr 2;ring
     have hsq:=pow_le_pow_left₀ (norm_nonneg _) hsum_bd 2
     rw[mul_pow,sq (Real.exp _),← Real.exp_add]at hsq
     calc ‖∑n∈Finset.Icc 1 ⌊Real.exp v⌋₊,aR n‖ ^2*Real.exp (-2*(1+α)*v)
         ≤ ((2/α) ^2*Real.exp ((1+α/2)*v+(1+α/2)*v))*Real.exp (-2*(1+α)*v):=
           mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
       _=(2/α) ^2*Real.exp (-α*v):=by
           rw[mul_assoc,← Real.exp_add];congr 2;ring
   exact(setIntegral_mono_set hint_Ioi (Filter.Eventually.of_forall fun _=> by positivity) (Filter.Eventually.of_forall hsub_set)).trans hL2_u
  have hcs_rhs:∫ y in Set.Icc (Real.exp 2) u,1/y ^(1+2*α)≤ 1/(2*α):=by
   have heq:Set.EqOn (fun y:ℝ=> 1/y ^(1+2*α)) (fun y=> y ^(-(1+2*α))) (Set.Icc (Real.exp 2) u):=fun y hy=> by
    dsimp only
    rw[one_div,Real.rpow_neg (lt_of_lt_of_le he2_pos hy.1).le]
   rw[setIntegral_congr_fun measurableSet_Icc heq,MeasureTheory.integral_Icc_eq_integral_Ioc,
     ← intervalIntegral.integral_of_le he2_le_u,
     integral_rpow (Or.inr ⟨by linarith,fun h0=> by rw[Set.uIcc_of_le he2_le_u]at h0;linarith[h0.1,he2_pos]⟩)]
   have hpow1:(Real.exp 2) ^(-(2*α))≤ 1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith[Real.add_one_le_exp (2:ℝ)]) (by linarith)
   have hpow2:0≤ u ^(-(2*α)):=by positivity
   rw[show-(1+2*α)+1=-(2*α) by ring]
   have h1:(u ^(-(2*α)) -(Real.exp 2) ^(-(2*α)))/ -(2*α)=((Real.exp 2) ^(-(2*α)) -u ^(-(2*α)))/(2*α):=by ring
   rw[h1];exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcs:=IntegralHalasz.integral_cauchy_schwarz_Icc (a:=Real.exp 2) (b:=u)
   (f:=fun y=> ‖LR y‖/y ^((3+2*α)/2))
   (g:=fun y=> 1/y ^((1+2*α)/2))
   (by
    have hsq:Set.EqOn (fun y:ℝ=> (‖LR y‖/y ^((3+2*α)/2)) ^2) (fun y=> ‖LR y‖ ^2/y ^(3+2*α)) (Set.Icc (Real.exp 2) u):=fun y hy=> by
     dsimp only
     rw[div_pow,← Real.rpow_natCast (y ^_) 2,← Real.rpow_mul (lt_of_lt_of_le he2_pos hy.1).le]
     congr 2;ring
    refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=(u*Real.log u) ^2)).mono' ?_ ?_
    ·exact(((hmeas_sum logR).div (measurable_id.pow_const _)).pow_const 2).aestronglyMeasurable
    ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
     rw[Real.norm_of_nonneg (sq_nonneg _),show(‖LR y‖/y ^((3+2*α)/2)) ^2=‖LR y‖ ^2/y ^(3+2*α) from hsq hy]
     have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
     have hpow1:1≤ y ^(3+2*α):=Real.one_le_rpow (by linarith[Real.add_one_le_exp (2:ℝ),hy.1]) (by linarith)
     have hLR:‖LR y‖≤ u*Real.log u:=by
      calc ‖LR y‖≤∑n∈Finset.Icc 1 ⌊y⌋₊,‖g n*(logR n:ℂ)‖:=norm_sum_le _ _
        _≤∑_n∈Finset.Icc 1 ⌊y⌋₊,Real.log u:=by
            refine Finset.sum_le_sum fun n hn=> ?_
            have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
            rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn1).1]
            calc ‖g n‖*logR n≤ 1*Real.log (n:ℝ):=mul_le_mul (hg_bd n) (hwR n hn1).2 (hwR n hn1).1 zero_le_one
              _≤ Real.log u:=by rw[one_mul];exact Real.log_le_log (by positivity) ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans ((Nat.floor_le hy_pos.le).trans hy.2))
        _=(⌊y⌋₊:ℝ)*Real.log u:=by simp
        _≤ u*Real.log u:=mul_le_mul_of_nonneg_right ((Nat.floor_le hy_pos.le).trans hy.2) (by linarith)
     exact(div_le_self (sq_nonneg _) hpow1).trans (pow_le_pow_left₀ (norm_nonneg _) hLR 2))
   (by
    have hcont:ContinuousOn (fun y:ℝ=> (1/y ^((1+2*α)/2)) ^2) (Set.Icc (Real.exp 2) u):=by
     refine ContinuousOn.pow (ContinuousOn.div continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun y hy=> Or.inl (lt_of_lt_of_le he2_pos hy.1).ne')
      fun y hy=> (Real.rpow_pos_of_pos (lt_of_lt_of_le he2_pos hy.1) _).ne') 2
    exact hcont.integrableOn_Icc)
   (by
    refine(integrableOn_const (hs:=measure_Icc_lt_top.ne) (C:=u*Real.log u)).mono' ?_ ?_
    ·exact(((hmeas_sum logR).div (measurable_id.pow_const _)).mul (measurable_const.div (measurable_id.pow_const _))).aestronglyMeasurable
    ·refine(ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy=> ?_)
     have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
     rw[Real.norm_of_nonneg (by positivity)]
     have hpow1:1≤ y ^((3+2*α)/2):=Real.one_le_rpow (by linarith[Real.add_one_le_exp (2:ℝ),hy.1]) (by linarith)
     have hpow2:1≤ y ^((1+2*α)/2):=Real.one_le_rpow (by linarith[Real.add_one_le_exp (2:ℝ),hy.1]) (by linarith)
     have hLR:‖LR y‖≤ u*Real.log u:=by
      calc ‖LR y‖≤∑n∈Finset.Icc 1 ⌊y⌋₊,‖g n*(logR n:ℂ)‖:=norm_sum_le _ _
        _≤∑_n∈Finset.Icc 1 ⌊y⌋₊,Real.log u:=by
            refine Finset.sum_le_sum fun n hn=> ?_
            have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
            rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn1).1]
            calc ‖g n‖*logR n≤ 1*Real.log (n:ℝ):=mul_le_mul (hg_bd n) (hwR n hn1).2 (hwR n hn1).1 zero_le_one
              _≤ Real.log u:=by rw[one_mul];exact Real.log_le_log (by positivity) ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans ((Nat.floor_le hy_pos.le).trans hy.2))
        _=(⌊y⌋₊:ℝ)*Real.log u:=by simp
        _≤ u*Real.log u:=mul_le_mul_of_nonneg_right ((Nat.floor_le hy_pos.le).trans hy.2) (by linarith)
     calc(‖LR y‖/y ^((3+2*α)/2))*(1/y ^((1+2*α)/2))
         ≤ ‖LR y‖*1:=mul_le_mul (div_le_self (norm_nonneg _) hpow1) (div_le_one_of_le₀ hpow2 (by positivity)) (by positivity) (norm_nonneg _)
       _≤ u*Real.log u:=by rw[mul_one];exact hLR)
  have hprod_eq:Set.EqOn (fun y:ℝ=> ‖LR y‖/y ^(2+2*α))
    (fun y=> (‖LR y‖/y ^((3+2*α)/2))*(1/y ^((1+2*α)/2))) (Set.Icc (Real.exp 2) u):=fun y hy=> by
   have hy_pos:0< y:=lt_of_lt_of_le he2_pos hy.1
   dsimp only
   rw[mul_one_div,div_div,← Real.rpow_add hy_pos];congr 2;ring
  have hf2_eq:Set.EqOn (fun y:ℝ=> (‖LR y‖/y ^((3+2*α)/2)) ^2)
    (fun y=> ‖LR y‖ ^2/y ^(3+2*α)) (Set.Icc (Real.exp 2) u):=fun y hy=> by
   dsimp only
   rw[div_pow,← Real.rpow_natCast (y ^_) 2,← Real.rpow_mul (lt_of_lt_of_le he2_pos hy.1).le]
   congr 2;ring
  have hg2_eq:Set.EqOn (fun y:ℝ=> (1/y ^((1+2*α)/2)) ^2)
    (fun y=> 1/y ^(1+2*α)) (Set.Icc (Real.exp 2) u):=fun y hy=> by
   dsimp only
   rw[div_pow,one_pow,← Real.rpow_natCast (y ^_) 2,← Real.rpow_mul (lt_of_lt_of_le he2_pos hy.1).le]
   congr 2;ring
  rw[setIntegral_congr_fun measurableSet_Icc hprod_eq]
  rw[setIntegral_congr_fun measurableSet_Icc hf2_eq,setIntegral_congr_fun measurableSet_Icc hg2_eq]at hcs
  have hsqrt_add:∀a b c:ℝ,0≤ a → 0≤ b → 0≤ c → Real.sqrt (a+b+c)≤ Real.sqrt a+Real.sqrt b+Real.sqrt c:=by
   intro a b c ha hb hc
   rw[Real.sqrt_le_iff]
   refine⟨by positivity,?_⟩
   have h1:(Real.sqrt a+Real.sqrt b+Real.sqrt c) ^2=
     a+b+c+2*Real.sqrt a*Real.sqrt b+2*Real.sqrt a*Real.sqrt c+2*Real.sqrt b*Real.sqrt c:=by
    nlinarith[Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc]
   rw[h1];nlinarith[Real.sqrt_nonneg a,Real.sqrt_nonneg b,Real.sqrt_nonneg c]
  calc ∫ y in Set.Icc (Real.exp 2) u,(‖LR y‖/y ^((3+2*α)/2))*(1/y ^((1+2*α)/2))
      ≤ Real.sqrt (250000*(Bfun α) ^2*(1/α)+51200/L+6400/(α ^3*L ^2))*Real.sqrt (1/(2*α)):=
        hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hL2_y) (Real.sqrt_le_sqrt hcs_rhs) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _≤ (Real.sqrt (250000*(Bfun α) ^2*(1/α))+Real.sqrt (51200/L)+Real.sqrt (6400/(α ^3*L ^2)))*
          Real.sqrt (1/α):=by
        refine mul_le_mul (hsqrt_add _ _ _ (by positivity) (by positivity) (by positivity))
          (Real.sqrt_le_sqrt (one_div_le_one_div_of_le hα_pos (by linarith))) (Real.sqrt_nonneg _) (by positivity)
    _≤ 500*(Bfun α/α)+300*Real.sqrt (1/(α*L))+300*Real.exp 12*(1/(α ^2*L)):=by
        have ht1:Real.sqrt (250000*(Bfun α) ^2*(1/α))*Real.sqrt (1/α)=500*(Bfun α/α):=by
          rw[← Real.sqrt_mul (by positivity)]
          have h1:250000*(Bfun α) ^2*(1/α)*(1/α)=(500*(Bfun α/α)) ^2:=by ring
          rw[h1,Real.sqrt_sq (by positivity)]
        have ht2:Real.sqrt (51200/L)*Real.sqrt (1/α)≤ 300*Real.sqrt (1/(α*L)):=by
          rw[← Real.sqrt_mul (by positivity),show(51200/L)*(1/α)=51200*(1/(α*L)) by ring,
              Real.sqrt_mul (by norm_num)]
          have:Real.sqrt 51200≤ 300:=by rw[Real.sqrt_le_left (by norm_num)];norm_num
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        have ht3:Real.sqrt (6400/(α ^3*L ^2))*Real.sqrt (1/α)≤ 300*Real.exp 12*(1/(α ^2*L)):=by
          rw[← Real.sqrt_mul (by positivity)]
          have h1:(6400/(α ^3*L ^2))*(1/α)=(80*(1/(α ^2*L))) ^2:=by ring
          rw[h1,Real.sqrt_sq (by positivity)]
          have he12:(1:ℝ)≤ Real.exp 12:=Real.one_le_exp (by norm_num)
          have:0≤ 1/(α ^2*L):=by positivity
          nlinarith
        linarith
 have hF_prod:Integrable (fun p:ℝ×ℝ=> ‖LR p.1‖/p.1 ^(2+2*p.2))
   ((volume.restrict (Set.Icc (Real.exp 2) u)).prod (volume.restrict (Set.Ioc a₀ 1))):=by
  rw[MeasureTheory.Measure.prod_restrict]
  have hmeas_lt:((volume:Measure ℝ).prod (volume:Measure ℝ)) (Set.Icc (Real.exp 2) u×ˢ Set.Ioc a₀ 1)< ⊤:=by
   rw[MeasureTheory.Measure.prod_prod]
   exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Ioc_lt_top
  refine(integrableOn_const (hs:=hmeas_lt.ne) (C:=u*Real.log u)).mono' ?_ ?_
  ·exact(((hmeas_sum logR).comp measurable_fst).div
    (measurable_fst.pow (measurable_const.add (measurable_const.mul measurable_snd)))).aestronglyMeasurable
  ·refine(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall fun p hp=> ?_)
   have hy_pos:0< p.1:=lt_of_lt_of_le he2_pos hp.1.1
   rw[Real.norm_of_nonneg (by positivity)]
   have hpow1:1≤ p.1 ^(2+2*p.2):=Real.one_le_rpow (by linarith[Real.add_one_le_exp (2:ℝ),hp.1.1]) (by linarith[hp.2.1,ha₀_pos])
   have hLR:‖LR p.1‖≤ u*Real.log u:=by
    calc ‖LR p.1‖≤∑n∈Finset.Icc 1 ⌊p.1⌋₊,‖g n*(logR n:ℂ)‖:=norm_sum_le _ _
      _≤∑_n∈Finset.Icc 1 ⌊p.1⌋₊,Real.log u:=by
          refine Finset.sum_le_sum fun n hn=> ?_
          have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
          rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwR n hn1).1]
          calc ‖g n‖*logR n≤ 1*Real.log (n:ℝ):=mul_le_mul (hg_bd n) (hwR n hn1).2 (hwR n hn1).1 zero_le_one
            _≤ Real.log u:=by rw[one_mul];exact Real.log_le_log (by positivity) ((Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans ((Nat.floor_le hy_pos.le).trans hp.1.2))
      _=(⌊p.1⌋₊:ℝ)*Real.log u:=by simp
      _≤ u*Real.log u:=mul_le_mul_of_nonneg_right ((Nat.floor_le hy_pos.le).trans hp.1.2) (by linarith)
   exact(div_le_self (norm_nonneg _) hpow1).trans hLR
 have htonelli:∫ y in Set.Icc (Real.exp 2) u,∫ α in Set.Ioc a₀ 1,‖LR y‖/y ^(2+2*α)=
   ∫ α in Set.Ioc a₀ 1,∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/y ^(2+2*α):=
  MeasureTheory.integral_integral_swap hF_prod
 have hint_Bfun:IntegrableOn (fun α:ℝ=> Bfun α/α) (Set.Ioc a₀ 1):=by
  have hsplit:Set.Ioc a₀ 1=Set.Ioc a₀ a₁∪Set.Ioc a₁ 1:=(Set.Ioc_union_Ioc_eq_Ioc ha₀_le_a₁ ha₁_le_1).symm
  rw[hsplit,integrableOn_union]
  constructor
  ·have heq:Set.EqOn (fun α:ℝ=> Bfun α/α)
     (fun α=> C₁*Real.exp 72*((Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))/α)) (Set.Ioc a₀ a₁):=by
    intro α hα;simp only[Bfun,if_pos hα.2];ring
   have hcont:ContinuousOn (fun α:ℝ=> C₁*Real.exp 72*((Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))/α)) (Set.Icc a₀ a₁):=by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div
     ((continuousOn_const.mul (ContinuousOn.sqrt (ContinuousOn.div continuousOn_const continuousOn_id fun α hα=> (lt_of_lt_of_le ha₀_pos hα.1).ne'))).add continuousOn_const)
     continuousOn_id fun α hα=> (lt_of_lt_of_le ha₀_pos hα.1).ne')
   exact(hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
  ·have heq:Set.EqOn (fun α:ℝ=> Bfun α/α) (fun α=> (2/α)/α) (Set.Ioc a₁ 1):=by
    intro α hα;simp only[Bfun,if_neg (not_le.2 hα.1)]
   have hcont:ContinuousOn (fun α:ℝ=> (2/α)/α) (Set.Icc a₁ 1):=by
    refine ContinuousOn.div (ContinuousOn.div continuousOn_const continuousOn_id fun α hα=> (lt_of_lt_of_le ha₁_pos hα.1).ne')
     continuousOn_id fun α hα=> (lt_of_lt_of_le ha₁_pos hα.1).ne'
   exact(hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
 have hint_sq:IntegrableOn (fun α:ℝ=> Real.sqrt (1/(α*L))) (Set.Ioc a₀ 1):=by
  have hcont:ContinuousOn (fun α:ℝ=> Real.sqrt (1/(α*L))) (Set.Icc a₀ 1):=by
   refine ContinuousOn.sqrt (ContinuousOn.div continuousOn_const (continuousOn_id.mul continuousOn_const)
    fun α hα=> (mul_pos (lt_of_lt_of_le ha₀_pos hα.1) hL_pos).ne')
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 have hint_inv2:IntegrableOn (fun α:ℝ=> 1/(α ^2*L)) (Set.Ioc a₀ 1):=by
  have hcont:ContinuousOn (fun α:ℝ=> 1/(α ^2*L)) (Set.Icc a₀ 1):=by
   refine ContinuousOn.div continuousOn_const ((continuousOn_id.pow 2).mul continuousOn_const)
    fun α hα=> (mul_pos (sq_pos_of_pos (lt_of_lt_of_le ha₀_pos hα.1)) hL_pos).ne'
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 have hint_lhs_α:IntegrableOn (fun α:ℝ=> ∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/y ^(2+2*α)) (Set.Ioc a₀ 1):=
  hF_prod.integral_prod_right
 have hint_LR_outer:IntegrableOn (fun y:ℝ=> ∫ α in Set.Ioc a₀ 1,‖LR y‖/y ^(2+2*α)) (Set.Icc (Real.exp 2) u):=
  hF_prod.integral_prod_left
 rcases IntegralHalasz.alpha_integral_scond L M₀ hL_ge with⟨hI1,hI2,hI3,hI4⟩
 have hBfun_int:∫ α in Set.Ioc a₀ 1,Bfun α/α≤
   C₁*Real.exp 72*(4*L*Real.exp (-M₀/2)+8*L*(1/L ^(1/16:ℝ)))+20*L*(1/L ^(1/16:ℝ)):=by
  have hsplit:Set.Ioc a₀ 1=Set.Ioc a₀ a₁∪Set.Ioc a₁ 1:=(Set.Ioc_union_Ioc_eq_Ioc ha₀_le_a₁ ha₁_le_1).symm
  rw[hsplit,setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
   (hint_Bfun.mono_set (Set.Ioc_subset_Ioc_right ha₁_le_1))
   (hint_Bfun.mono_set (Set.Ioc_subset_Ioc_left ha₀_le_a₁))]
  have h1:∫ α in Set.Ioc a₀ a₁,Bfun α/α=
    C₁*Real.exp 72*∫ α in Set.Ioc a₀ a₁,(Real.exp (-M₀/2)*Real.sqrt (L/α)+L ^(3/4:ℝ))/α:=by
   rw[← integral_const_mul];refine setIntegral_congr_fun measurableSet_Ioc fun α hα=> by simp only[Bfun,if_pos hα.2];ring
  have h2:∫ α in Set.Ioc a₁ 1,Bfun α/α=∫ α in Set.Ioc a₁ 1,(2/α)/α:=
   setIntegral_congr_fun measurableSet_Ioc fun α hα=> by simp only[Bfun,if_neg (not_le.2 hα.1)]
  rw[h1,h2]
  exact add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity)) hI2
 have hLR_int:∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/(y ^2*Real.log y)≤
   20*(500*(C₁*Real.exp 72*(4*L*Real.exp (-M₀/2)+8*L*(1/L ^(1/16:ℝ)))+
    20*L*(1/L ^(1/16:ℝ)))+300*2+300*Real.exp 12*2):=by
  have h1:∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/(y ^2*Real.log y)≤
    20*∫ y in Set.Icc (Real.exp 2) u,∫ α in Set.Ioc a₀ 1,‖LR y‖/y ^(2+2*α):=by
   rw[← integral_const_mul]
   exact setIntegral_mono_on (hint_w logR hwR) (hint_LR_outer.const_mul 20) measurableSet_Icc h1log_le
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw[htonelli]
  have h2:∫ α in Set.Ioc a₀ 1,∫ y in Set.Icc (Real.exp 2) u,‖LR y‖/y ^(2+2*α)≤
    ∫ α in Set.Ioc a₀ 1,(500*(Bfun α/α)+300*Real.sqrt (1/(α*L))+300*Real.exp 12*(1/(α ^2*L))):=
   setIntegral_mono_on hint_lhs_α (((hint_Bfun.const_mul 500).add (hint_sq.const_mul 300)).add (hint_inv2.const_mul _))
    measurableSet_Ioc hper_alpha
  refine h2.trans ?_
  have hadd1:=integral_add ((hint_Bfun.const_mul 500).add (hint_sq.const_mul 300)) (hint_inv2.const_mul (300*Real.exp 12))
  have hadd2:=integral_add (hint_Bfun.const_mul 500) (hint_sq.const_mul 300)
  simp only[Pi.add_apply]at hadd1 hadd2
  rw[hadd1,hadd2,integral_const_mul,integral_const_mul,integral_const_mul]
  linarith[mul_le_mul_of_nonneg_left hBfun_int (by norm_num:(0:ℝ)≤ 500),
    mul_le_mul_of_nonneg_left hI4 (by norm_num:(0:ℝ)≤ 300),
    mul_le_mul_of_nonneg_left hI3 (by positivity:(0:ℝ)≤ 300*Real.exp 12)]
 have h1_le_L15:1≤ L*(1/L ^(1/16:ℝ)):=by
  rw[mul_one_div,one_le_div (Real.rpow_pos_of_pos hL_pos _)]
  calc L ^(1/16:ℝ)≤ L ^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _=L:=Real.rpow_one _
 have he72:Real.exp 72≤ 10 ^32:=by
  have he1:Real.exp 1≤ 2.72:=Real.exp_one_lt_d9.le.trans (by norm_num)
  have h72:Real.exp 72=(Real.exp 1) ^72:=by rw[← Real.exp_nat_mul];norm_num
  rw[h72]
  calc(Real.exp 1) ^72≤ (2.72:ℝ) ^72:=pow_le_pow_left₀ (Real.exp_pos 1).le he1 72
    _≤ 10 ^32:=by norm_num
 have he12:Real.exp 12≤ 10 ^6:=by
  have he1:Real.exp 1≤ 2.72:=Real.exp_one_lt_d9.le.trans (by norm_num)
  have h12:Real.exp 12=(Real.exp 1) ^12:=by rw[← Real.exp_nat_mul];norm_num
  rw[h12]
  calc(Real.exp 1) ^12≤ (2.72:ℝ) ^12:=pow_le_pow_left₀ (Real.exp_pos 1).le he1 12
    _≤ 10 ^6:=by norm_num
 have hnn_exp:0≤ L*Real.exp (-M₀/2):=by positivity
 have hnn_pow:0≤ L*(1/L ^(1/16:ℝ)):=by positivity
 have hC1_nn:0≤ C₁:=by linarith
 have hL_le_2logu:L≤ 2*Real.log u:=by linarith
 calc ∫ y in Set.Icc (Real.exp 2) u,‖∑n∈Finset.Icc 1 ⌊y⌋₊,g n‖/y ^2
     ≤ 2*(128*L*(1/L ^(1/16:ℝ))+
         20*(500*(C₁*Real.exp 72*(4*L*Real.exp (-M₀/2)+8*L*(1/L ^(1/16:ℝ)))+
           20*L*(1/L ^(1/16:ℝ)))+600+600*Real.exp 12))+16:=by linarith
   _≤ (10 ^40/2:ℝ)*C₁*L*(Real.exp (-M₀/2)+1/L ^(1/16:ℝ)):=by
       set E:=L*Real.exp (-M₀/2)
       set P:=L*(1/L ^(1/16:ℝ))
       have hEP:(10 ^40/2:ℝ)*C₁*L*(Real.exp (-M₀/2)+1/L ^(1/16:ℝ))=
           (10 ^40/2:ℝ)*C₁*(E+P):=by simp only[E,P];ring
       have hterm_e72:C₁*Real.exp 72*(4*E+8*P)≤ C₁*(10 ^32:ℝ)*(4*E+8*P):=by
         gcongr
       have h1_CP:1≤ C₁*P:=by nlinarith[hC₁,h1_le_L15]
       have hP_CP:P≤ C₁*P:=by nlinarith[hC₁,hnn_pow]
       have hrew:2*(128*L*(1/L ^(1/16:ℝ))+
           20*(500*(C₁*Real.exp 72*(4*L*Real.exp (-M₀/2)+8*L*(1/L ^(1/16:ℝ)))+
             20*L*(1/L ^(1/16:ℝ)))+600+600*Real.exp 12))+16=
           256*P+20000*(C₁*Real.exp 72*(4*E+8*P))+400000*P+24016+24000*Real.exp 12:=by
         simp only[E,P];ring
       rw[hrew,hEP]
       have hC1E:0≤ C₁*E:=by positivity
       nlinarith[hterm_e72,he12,h1_CP,hP_CP]
   _≤ 10 ^40*C₁*Real.log u*(Real.exp (-M₀/2)+1/L ^(1/16:ℝ)):=by
       have hnn:0≤ C₁*(Real.exp (-M₀/2)+1/L ^(1/16:ℝ)):=by positivity
       nlinarith
end
theorem OMA.solution:OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2:=
 OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.main sub_H1 sub_H2
