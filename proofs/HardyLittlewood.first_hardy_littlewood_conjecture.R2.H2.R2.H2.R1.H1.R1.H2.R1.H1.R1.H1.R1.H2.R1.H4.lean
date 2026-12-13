import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Quantitative Prime Number Theorem for Chebyshev's `ψ` and logarithmic saving for `∑ μ(n)/n`.
Zero-free region and analytic PNT machinery in `section Erdos1100Kit` is adapted from
`open-math-agents` (`proofs/Erdos1100.erdos_1100.R2.H1.lean`, Apache-2.0).
-/

section Erdos1100Kit
/-! Proof of Erdos1100.erdos_1100.variants.normal_order.R1.H1. -/namespace Erdos1100H1Proof
private abbrev mL:=@mul_le_mul_of_nonneg_left
private abbrev mR:=@mul_le_mul_of_nonneg_right
private abbrev dL:=@div_le_div_of_nonneg_left
private abbrev dR:=@div_le_div_of_nonneg_right
private abbrev pL:=@pow_le_pow_left₀
private noncomputable abbrev vM:=ArithmeticFunction.vonMangoldt
private abbrev pM:=@Nat.prime_of_mem_primeFactors
private abbrev nP:=@Nat.pos_of_ne_zero
private abbrev nL:=Nat.primesLE
private abbrev eP:=Real.exp_pos
private abbrev lL:=@Real.log_le_log
private abbrev aE:=Real.add_one_le_exp
section P1
open Real Finset Filter
open scoped BigOperators
lemma qR (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))≤1:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 ·
  have ho:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))=1-1/(m:ℝ):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ j hj ihj =>
    have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
    rw[hs,sum_insert hnm,ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:(j:ℝ)+1≠0:=by positivity
    push_cast;field_simp[hj0,hj1];ring
  rw[ho N (by omega)]
  have:(0:ℝ)≤1/(N:ℝ):=by positivity
  linarith
lemma vF (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1:=by
 refine le_trans (sum_le_sum fun n hn=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
 apply one_div_le_one_div_of_le (by nlinarith);nlinarith
lemma ja (N:ℕ) :
  ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))≤8:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 have h1:∀ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1)) ≤ 8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by
  intro n hn;have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
  have hG:(0:ℝ)<(n:ℝ)-1:=by linarith
  have ho:(0:ℝ)<(n:ℝ):=by linarith
  have hW:log (n:ℝ)≤2*sqrt (n:ℝ):=(by have h:=log_le_rpow_div ho.le (show (0:ℝ)<1/2 by norm_num);rw[← sqrt_eq_rpow] at h;linarith);have hs1:0< sqrt (n:ℝ):=sqrt_pos.mpr ho;have hs2:0< sqrt ((n:ℝ)-1):=sqrt_pos.mpr hG;have hV:sqrt (n:ℝ)*sqrt (n:ℝ)=n:=mul_self_sqrt ho.le;have hX:sqrt ((n:ℝ)-1)*sqrt ((n:ℝ)-1)=(n:ℝ)-1:=
   mul_self_sqrt hG.le
  have hH:0< sqrt (n:ℝ)+sqrt ((n:ℝ)-1):=by linarith
  have hK:1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ) =1/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
   have h00:(sqrt (n:ℝ)-sqrt ((n:ℝ)-1)) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))=1:=(by nlinarith[hV,hX]);field_simp[hs1.ne',hs2.ne',hH.ne'];linarith
  rw[hK,mul_one_div];have hO:0< sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)):=by positivity
  have hZ:sqrt ((n:ℝ)-1)≤ sqrt (n:ℝ):=
   sqrt_le_sqrt (by linarith)
  calc log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
      ≤ (2*sqrt (n:ℝ))/((n:ℝ)*((n:ℝ)-1)):=
        dR hW (by nlinarith)
    _≤8/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
        rw[div_le_div_iff₀ (by nlinarith) hO];have hA:sqrt ((n:ℝ)-1)*sqrt (n:ℝ)≤ n:=by nlinarith[hV]
        have hB:sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))≤2*n:=(by nlinarith[hV]);have hC:sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)))≤2*n*n:=by
          have:=mul_le_mul hA hB (by positivity) (by positivity)
          nlinarith
        have hD:(n:ℝ)≤2*((n:ℝ)-1):=by linarith
        nlinarith
 have hY:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)) =1-1/sqrt (m:ℝ):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
   rw[hs,sum_insert hnm,ihj];push_cast;ring
 calc ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
     ≤ ∑ n∈Icc 2 N,8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=
       sum_le_sum h1
   _=8 * ∑ n∈Icc 2 N,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by rw[← mul_sum]
   _=8*(1-1/sqrt (N:ℝ)):=by rw[hY N (by omega)]
   _≤8:=by
       have:(0:ℝ)≤1/sqrt (N:ℝ):=by positivity
       linarith
lemma qO (N:ℕ) :
  log (N.factorial:ℝ) =∑ p∈nL N,((N.factorial.factorization p:ℕ):ℝ)*log (p:ℝ):=by
 rw[log_nat_eq_sum_factorization];apply Finsupp.sum_of_support_subset
 ·
  intro p hp
  rw[Nat.support_factorization,Nat.mem_primeFactors] at hp;rw[Nat.mem_primesLE];exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1,hp.1⟩
 ·
  intro p _
  simp
lemma vg (N:ℕ):log (N.factorial:ℝ)≤(N:ℝ)*log (N:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 rw[← log_pow];apply lL (by exact_mod_cast Nat.factorial_pos N);exact_mod_cast Nat.factorial_le_pow N
lemma vf (N:ℕ):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤ log (N.factorial:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 have h:=pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N;have hf:(0:ℝ)<(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos N
 have hNp:(0:ℝ)<(N:ℝ)^N:=by positivity
 have h2:=lL (by positivity) h;rw[log_exp,log_div hNp.ne' hf.ne',log_pow] at h2;linarith
lemma j8 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  (N:ℝ)/(p:ℝ)-1≤((N.factorial.factorization p:ℕ):ℝ):=by
 have ho:N/p≤ N.factorial.factorization p:=by
  rcases lt_or_ge N p with h | h
  · simp[Nat.div_eq_of_lt h]
  rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];have h1:1∈Ico 1 (Nat.log p N+1):=by
   simp only[mem_Ico,le_refl,true_and]
   have:=Nat.log_pos hp.one_lt h
   omega
  simpa using single_le_sum (f:=fun i=>N/p^i) (fun _ _=>Nat.zero_le _) h1
 have hlt:N<(N/p)*p+p:=Nat.lt_div_mul_add hp.pos;have hpR:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have hG:(N:ℝ)<((N/p:ℕ):ℝ)*(p:ℝ)+(p:ℝ):=by exact_mod_cast hlt
 have h1:(N:ℝ)/(p:ℝ)-1≤((N/p:ℕ):ℝ):=(by rw[div_sub_one hpR.ne',div_le_iff₀ hpR];linarith);exact h1.trans (by exact_mod_cast ho)
lemma j4 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  ((N.factorial.factorization p:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
 rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];set L:=Nat.log p N;have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hV:((∑ i∈Ico 1 (L+1),N/p^i:ℕ):ℝ) ≤ ∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i:=by
  rw[Nat.cast_sum];apply sum_le_sum;intro i _;have hK:(0:ℝ)<(p:ℝ)^i:=by positivity
  rw[le_div_iff₀ hK];exact_mod_cast Nat.div_mul_le_self N (p^i)
 have hW:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i ≤ (N:ℝ)/((p:ℝ)-1):=by
  have hG:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i =((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k:=by
   rw[mul_sum];refine sum_bij (fun i _=>i-1) ?_ ?_ ?_ ?_
   · intro i hi;simp only[mem_Ico] at hi;simp only[mem_range];omega
   · intro i₁ hi₁ i₂ hi₂ h;simp only[mem_Ico] at hi₁ hi₂;omega
   ·
    intro k hk;simp only[mem_range] at hk
    exact ⟨k+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro i hi
    simp only[mem_Ico] at hi;obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩;simp only[Nat.add_sub_cancel,pow_succ',inv_pow,div_eq_mul_inv];ring
  rw[hG];have ho:(p:ℝ)⁻¹ < 1:=by rw[inv_lt_one_iff₀];right;linarith
  have hgs:∑ k∈range L,((p:ℝ)⁻¹)^k≤(1-(p:ℝ)⁻¹)⁻¹:=by
   rw[geom_sum_eq ho.ne];have hO:0<1-(p:ℝ)⁻¹:=by linarith
   rw[div_eq_mul_inv,show ((p:ℝ)⁻¹ - 1)⁻¹ = -(1-(p:ℝ)⁻¹)⁻¹ by
    rw[show (p:ℝ)⁻¹ - 1=-(1-(p:ℝ)⁻¹) by ring,inv_neg]]
   have hH:0≤((p:ℝ)⁻¹)^L:=by positivity
   have:(1-((p:ℝ)⁻¹)^L)*(1-(p:ℝ)⁻¹)⁻¹≤1*(1-(p:ℝ)⁻¹)⁻¹:=
    mR (by linarith) (inv_nonneg.mpr hO.le)
   linarith
  calc ((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k
      ≤ ((N:ℝ)/(p:ℝ))*(1-(p:ℝ)⁻¹)⁻¹:=
        mL hgs (by positivity)
    _=(N:ℝ)/((p:ℝ)-1):=by
        have hp0:(p:ℝ)≠0:=by linarith
        have hp1:(p:ℝ)-1≠0:=by linarith
        field_simp[hp0,hp1]
 have heq:(N:ℝ)/((p:ℝ)-1)=(N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
  have hp0:(p:ℝ)≠0:=by linarith
  have hp1:(p:ℝ)-1≠0:=by linarith
  field_simp[hp0,hp1];ring
 linarith
lemma jZ (N:ℕ) (hN:1≤ N) :
  |∑ p∈nL N,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤9:=by
 have hG:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have hH:∑ p∈nL N,log (p:ℝ)/(p:ℝ)≤ log (N:ℝ)+log 4:=by
  have hK:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) ≤ log (N.factorial:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);rw[mul_comm];exact mR (j8 hpp N) hl);have ho:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ)-Chebyshev.theta (N:ℝ):=(by rw[Chebyshev.theta_eq_sum_primesLE_log,mul_sum,← sum_sub_distrib];apply sum_congr rfl;intro p _;ring);have hth:Chebyshev.theta (N:ℝ)≤ log 4*(N:ℝ):=
   Chebyshev.theta_le_log4_mul_x hG.le
  have hO:=vg N;nlinarith
 have hV:log (N:ℝ)-9≤∑ p∈nL N,log (p:ℝ)/(p:ℝ):=by
  have hK:log (N.factorial:ℝ) ≤ ∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);exact mR (j4 hpp N) hl);have ho:∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ) +(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)):=(by rw[mul_sum,mul_sum,← sum_add_distrib];apply sum_congr rfl;intro p _;ring);have hW:nL N⊆Icc 2 N:=(by intro p hp;have ⟨hle,hpp⟩:=Nat.mem_primesLE.mp hp;exact mem_Icc.mpr ⟨hpp.two_le,hle⟩);have hY:∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))≤8:=by
   refine le_trans (sum_le_sum_of_subset_of_nonneg hW fun n hn _=>?_) (ja N);have hn2:(2:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Icc.mp hn).1
   apply div_nonneg (log_nonneg (by linarith)) (by nlinarith)
  have hO:=vf N;nlinarith
 have hX:log 4≤9:=by
  have h4:(4:ℝ)≤ exp 9:=(by have:=aE (9:ℝ);linarith)
  have:=lL (by norm_num) h4
  rwa[log_exp] at this
 rw[abs_le];constructor <;> linarith
lemma vA (f g:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))*g n =f b*g b-f a*g a + ∑ n∈Ico a b,f n*(g n-g (n+1)):=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);have hG:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),hG,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma v0 (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))=f b-f a:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma vw (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ico a b,(f n-f (n+1))=f a-f b:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];ring
lemma zf {a b:ℕ} (ha:2≤ a) (hab:a≤ b) :
  |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
   log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ):=by
 let M:ℕ→ ℝ:=fun n=>∑ p∈nL n,log (p:ℝ)/(p:ℝ);let E:ℕ→ ℝ:=fun n=>M n-log (n:ℝ);have hE:∀ n,1≤ n→|E n|≤9:=fun n hn=>jZ n hn;have h07:∀ n:ℕ,2≤ n → M n-M (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ) else 0:=by
  intro n hn;have h08:nL n=if n.Prime then insert n (nL (n-1)) else nL (n-1):=by
   ext p
   by_cases hnp:n.Prime
   ·
    simp only[if_pos hnp,mem_insert,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     rcases eq_or_lt_of_le hle with rfl | hlt
     · exact Or.inl rfl
     · exact Or.inr ⟨by omega,hp⟩
    ·
     rintro (rfl | ⟨hle,hp⟩)
     · exact ⟨le_rfl,hnp⟩
     · exact ⟨by omega,hp⟩
   ·
    simp only[if_neg hnp,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     have hne:p≠n:=fun h=>hnp (h ▸ hp);exact ⟨by omega,hp⟩
    · rintro ⟨hle,hp⟩;exact ⟨by omega,hp⟩
  dsimp only[M];rw[h08]
  split_ifs with hnp
  ·
   have hnm:n∉nL (n-1):=by
    simp only[Nat.mem_primesLE,not_and];intro h;omega
   rw[sum_insert hnm];ring
  · ring
 have hX:∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) =∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ):=by
  have h1:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(n:ℝ):=by
   rw[sum_filter];apply sum_congr rfl;intro n hn;have hn2:2≤ n:=by have:=(mem_Ioc.mp hn).1;omega
   rw[h07 n hn2]
   split_ifs with hnp
   ·
    have hY:log (n:ℝ)≠0:=
     (log_pos (by exact_mod_cast hnp.one_lt)).ne'
    field_simp[hY]
   · simp
  rw[h1];apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_filter,Nat.mem_primesLE,mem_Ioc]
  tauto
 have h09:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +E b/log (b:ℝ)-E a/log (a:ℝ) +∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hZ:∀ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +(E n-E (n-1))*(1/log (n:ℝ)):=(by intro n _;dsimp only[E];ring);rw[sum_congr rfl hZ,sum_add_distrib,vA E (fun n=>1/log (n:ℝ)) hab];ring
 rw[hX,h09];have ho:0< log (a:ℝ):=log_pos (by exact_mod_cast (by omega:1< a));have hG:0< log (b:ℝ):=log_pos (by exact_mod_cast (by omega:1< b));have hK:∀ n∈Ioc a b,log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) ≤ (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) ∧(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)):=by
  intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
  have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have h05:log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) =log (log (n:ℝ)/log ((n-1:ℕ):ℝ)):=(by rw[log_div hl2.ne' hl1.ne']);rw[h05];constructor
  ·
   have h1:=log_le_sub_one_of_pos (div_pos hl2 hl1)
   have h2:log (n:ℝ)/log ((n-1:ℕ):ℝ)-1 =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by field_simp[hl1.ne']);linarith
  ·
   have h1:=one_sub_inv_le_log_of_pos (div_pos hl2 hl1)
   have h2:1-(log (n:ℝ)/log ((n-1:ℕ):ℝ))⁻¹ =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=(by field_simp[hl1.ne',hl2.ne']);linarith
 have hH:∑ n∈Ioc a b,(log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ))) =log (log (b:ℝ)/log (a:ℝ)):=(by rw[log_div hG.ne' ho.ne'];exact v0 (fun n=>log (log (n:ℝ))) hab);have h02 :
   ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (b:ℝ)/log (a:ℝ)):=by
  rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).2
 have h03 :
   log (log (b:ℝ)/log (a:ℝ))-2/log (a:ℝ) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=by
  have h0i:∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ)) ≤ 2/log (a:ℝ):=by
   have h0a:∀ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ 2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by
    intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
    have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log ((n-1:ℕ):ℝ)≤ log (n:ℝ):=
     lL (by exact_mod_cast (by omega:0< n-1)) (by exact_mod_cast (by omega:n-1≤ n))
    have h0b:log (n:ℝ)-log ((n-1:ℕ):ℝ)≤2:=by
     have hr:(n:ℝ)/((n-1:ℕ):ℝ)≤2:=by
      rw[div_le_iff₀ (by exact_mod_cast (by omega:0< n-1))]
      have:n≤2*(n-1):=by omega
      exact_mod_cast this
     have h0c:log (n:ℝ)-log ((n-1:ℕ):ℝ) =log ((n:ℝ)/((n-1:ℕ):ℝ)):=
      (log_div (by exact_mod_cast (by omega:n≠0))
       (by exact_mod_cast (by omega:n-1≠0))).symm
     rw[h0c];have h00:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
     have hO:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n-1)
     have h1:=log_le_sub_one_of_pos (div_pos h00 hO);linarith
    have h0j:(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
      (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ)) *(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by ring
    rw[h0j];have hV:0≤1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ):=by
     have:=one_div_le_one_div_of_le hl1 hle
     linarith
    exact mR h0b hV
   have hW:∑ n∈Ioc a b,(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=by
    have h:=v0 (fun n=>-(1/log (n:ℝ))) hab;have h1:∀ n∈Ioc a b,1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ) =-(1/log (n:ℝ)) - -(1/log ((n-1:ℕ):ℝ)):=fun _ _=>by ring
    rw[sum_congr rfl h1,h];ring
   calc ∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
          (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ))
       ≤ ∑ n∈Ioc a b,2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=
         sum_le_sum h0a
     _=2*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,hW]
     _≤2/log (a:ℝ):=by
         have:(0:ℝ)≤2/log (b:ℝ):=by positivity
         have:2*(1/log (a:ℝ)-1/log (b:ℝ)) =2/log (a:ℝ)-2/log (b:ℝ):=by ring
         linarith
  have h0e:log (log (b:ℝ)/log (a:ℝ)) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).1);rw[sum_sub_distrib] at h0i;linarith
 have h06:|∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))| ≤ 9*(1/log (a:ℝ)-1/log (b:ℝ)):=by
  have h0d:∑ n∈Ico a b,(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=
   vw (fun n=>1/log (n:ℝ)) hab
  calc |∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|
      ≤ ∑ n∈Ico a b,|E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=
        abs_sum_le_sum_abs _ _
    _≤∑ n∈Ico a b,9*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
        apply sum_le_sum;intro n hn;have hna:a≤ n:=(mem_Ico.mp hn).1;have hl1:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log (n:ℝ)≤ log ((n+1:ℕ):ℝ):=
          lL (by exact_mod_cast (by omega:0< n)) (by exact_mod_cast (by omega:n≤ n+1))
        have h04:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=(by have:=one_div_le_one_div_of_le hl1 hle;linarith);rw[abs_mul,abs_of_nonneg h04];exact mR (hE n (by omega)) h04
    _=9*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,h0d]
 have hEb:|E b/log (b:ℝ)|≤9/log (b:ℝ):=(by rw[abs_div,abs_of_pos hG];exact dR (hE b (by omega)) hG.le);have hEa:|E a/log (a:ℝ)|≤9/log (a:ℝ):=(by rw[abs_div,abs_of_pos ho];exact dR (hE a (by omega)) ho.le);have h0f:=abs_le.mp h06;have h0k:=abs_le.mp hEb;have h0l:=abs_le.mp hEa;have h0g:9*(1/log (a:ℝ)-1/log (b:ℝ))+9/log (b:ℝ) +9/log (a:ℝ)+2/log (a:ℝ)=20/log (a:ℝ):=by ring
 rw[abs_le];constructor <;> linarith
lemma z5 (N:ℕ) (hN:2≤ N) :
  |∑ p∈nL N,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32:=by
 have hV:∑ p∈nL N,(1:ℝ)/(p:ℝ) =(1:ℝ)/2 + ∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ):=by
  have hW:2∈nL N:=Nat.mem_primesLE.mpr ⟨hN,Nat.prime_two⟩;rw[← add_sum_erase _ _ hW];have h1:(1:ℝ)/((2:ℕ):ℝ)=(1:ℝ)/2:=by push_cast;rfl
  rw[h1];congr 1;apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_erase,mem_filter,Nat.mem_primesLE];constructor
  · rintro ⟨hne,hle,hp⟩;exact ⟨⟨hle,hp⟩,by have:=hp.two_le;omega⟩
  · rintro ⟨⟨hle,hp⟩,hgt⟩;exact ⟨by omega,hle,hp⟩
 have hZ:=zf (le_refl 2) hN;have ho:0< log 2:=log_pos (by norm_num);have hX:(2/3:ℝ)≤ log 2:=by
  have h1:exp (2/3)≤(2:ℝ):=by
   have he1:exp 1<2.72:=by linarith[exp_one_lt_d9]
   have he2:exp 2<8:=by
    have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
    nlinarith[eP 1]
   have hc:exp (2/3)^3=exp 2:=(by rw[← exp_nat_mul];congr 1;norm_num)
   by_contra hlt
   push Not at hlt
   have:(2:ℝ)^3≤ exp (2/3)^3:=pL (by norm_num) hlt.le 3
   norm_num at this;linarith
  have:=lL (eP _) h1
  rwa[log_exp] at this
 have hK:log 2≤1:=(by have h:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);have hG:|log (log 2)|≤1:=by
  rw[abs_le];have h1:log (log 2)≤0:=log_nonpos ho.le hK;have h2 : -1≤ log (log 2):=by
   have:=one_sub_inv_le_log_of_pos ho
   have:(log 2)⁻¹≤3/2:=by rw[inv_le_iff_one_le_mul₀ ho];linarith
   linarith
  exact ⟨h2,by linarith⟩
 have h20:20/log 2≤30:=(by rw[div_le_iff₀ ho];linarith);have hH:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hO:log (log (N:ℝ)/log 2) =log (log (N:ℝ))-log (log 2):=
  log_div hH.ne' ho.ne'
 rw[hV];have hY:|∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ) -
   (log (log (N:ℝ))-log (log 2))|≤20/log 2:=by
  simpa only [Nat.cast_ofNat,hO] using hZ
 have h00:=abs_le.mp hY;have h02:=abs_le.mp hG;rw[abs_le];constructor <;> linarith
lemma j2 (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  (1/2:ℝ)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
 let M:=S.sup id+2;have hH:S⊆Icc 2 M:=(by intro p hp;exact mem_Icc.mpr ⟨(hS p hp).two_le,le_trans (le_sup (f:=id) hp) (by omega)⟩);have hK:∀ m:ℕ,1≤ m → ∏ k∈Icc 2 m,(1-1/(k:ℝ)^2)=((m:ℝ)+1)/(2*(m:ℝ)):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,prod_insert (by simp),ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:((j+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp[hj0,hj1];ring
 have ho:∏ k∈Icc 2 M,(1-1/(k:ℝ)^2)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
  rw[← prod_sdiff hH];have hG:∏ k∈Icc 2 M \ S,(1-1/(k:ℝ)^2)≤1:=by
   apply prod_le_one
   ·
    intro k hk
    have hk2:(2:ℝ)≤ k:=by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hk).1).1
    have:1/(k:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
    linarith
   ·
    intro k hk
    have:(0:ℝ)≤1/(k:ℝ)^2:=by positivity
    linarith
  have hO:0≤∏ p∈S,(1-1/(p:ℝ)^2):=by
   apply prod_nonneg;intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hS p hp).two_le
   have:1/(p:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
   linarith
  nlinarith
 have hM1:1≤ M:=by omega
 have hX:=hK M hM1;have hV:(0:ℝ)<(M:ℝ):=by exact_mod_cast hM1
 have hW:(1/2:ℝ)≤((M:ℝ)+1)/(2*(M:ℝ)):=(by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith);linarith
lemma vv (N:ℕ) (hN:2≤ N) :
  exp (-33)/log (N:ℝ)≤∏ p∈nL N,(1-1/(p:ℝ)) ∧∏ p∈nL N,(1-1/(p:ℝ))≤ exp 32/log (N:ℝ):=by
 have hG:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hm2:=abs_le.mp (z5 N hN);have ho:∀ p∈nL N,0<1-1/(p:ℝ):=by
  intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  linarith
 have hH:0<∏ p∈nL N,(1-1/(p:ℝ)):=prod_pos ho;have hK:log (∏ p∈nL N,(1-1/(p:ℝ))) =∑ p∈nL N,log (1-1/(p:ℝ)):=
  log_prod fun p hp=>(ho p hp).ne'
 constructor
 ·
  have hX : -(∑ p∈nL N,(1:ℝ)/(p:ℝ))-1 ≤ ∑ p∈nL N,log (1-1/(p:ℝ)):=by
   have hW:∀ p∈nL N,-(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1))≤ log (1-1/(p:ℝ)):=by
    intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have h1:=one_sub_inv_le_log_of_pos (ho p hp);have hid:1-(1-1/(p:ℝ))⁻¹ = -(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1)):=by
     have hp0:(p:ℝ)≠0:=by linarith
     have hp1:(p:ℝ)-1≠0:=by linarith
     field_simp[hp0,hp1];ring
    linarith
   have hZ:nL N⊆Icc 2 N:=fun p hp =>mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩;have h00:∑ p∈nL N,(1:ℝ)/((p:ℝ)*((p:ℝ)-1))≤1:=by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hZ fun n hn _=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
    apply div_nonneg (by norm_num) (by nlinarith)
   have hle:=sum_le_sum hW;rw[sum_sub_distrib,sum_neg_distrib] at hle;linarith
  have hO:log (exp (-33)/log (N:ℝ)) ≤ log (∏ p∈nL N,(1-1/(p:ℝ))):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff (by positivity) hH).mp hO
 ·
  have hY:∑ p∈nL N,log (1-1/(p:ℝ)) ≤ -(∑ p∈nL N,(1:ℝ)/(p:ℝ)):=by
   rw[← sum_neg_distrib];apply sum_le_sum;intro p hp;have h1:=log_le_sub_one_of_pos (ho p hp);linarith
  have hV:log (∏ p∈nL N,(1-1/(p:ℝ))) ≤ log (exp 32/log (N:ℝ)):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff hH (by positivity)).mp hV
lemma vz (N:ℕ) (hN:1≤ N) :
  ∑ k∈Icc 1 N,(1:ℝ)/(k:ℝ)≤ log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ m hm ihm =>
  have hs:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,sum_insert (by simp)];have hG:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
  have hH:(1:ℝ)/((m+1:ℕ):ℝ)≤ log ((m+1:ℕ):ℝ)-log (m:ℝ):=by
   have ho:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   rw[← log_div ho.ne' hG.ne'];have h1:=one_sub_inv_le_log_of_pos (div_pos ho hG);have hid:1-(((m+1:ℕ):ℝ)/(m:ℝ))⁻¹ = 1/((m+1:ℕ):ℝ):=by push_cast;field_simp[hG.ne',ho.ne'];ring
   linarith
  linarith
end P1
section P2
open Complex Real MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable def q4 (s:ℂ):ℂ:=
 - deriv riemannZeta₁ s/riemannZeta₁ s
lemma qz {s:ℂ} (hs1:s≠1) (hζ : riemannZeta₁ s≠0) :
  q4 s=- deriv riemannZeta s/riemannZeta s-(s-1)⁻¹:=by
 have ho:s-1≠0:=sub_ne_zero.mpr hs1;have hG:(s-1)⁻¹≠0:=inv_ne_zero ho;rw[q4,riemannZeta_eq_inv_sub_mul hs1,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1];field_simp[hG,hζ];ring
lemma qb {s:ℂ} (hs:1< s.re) :
  q4 s =LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹:=by
 have hs1:s≠1:=(by intro h;rw[h,one_re] at hs;exact lt_irrefl 1 hs);have hζne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le;have hζ1ne:riemannZeta₁ s≠0:=(by intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hζne;exact hζne rfl);rw[qz hs1 hζ1ne,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
lemma qi {s:ℂ} (hζ : riemannZeta₁ s≠0) :
  DifferentiableAt ℂ q4 s:=by
 unfold q4;have hd1:Differentiable ℂ riemannZeta₁:=differentiable_riemannZeta₁;have hd2:Differentiable ℂ (deriv riemannZeta₁):=hd1.deriv;exact (hd2.differentiableAt.neg).div hd1.differentiableAt hζ
noncomputable def qh (n:ℕ) (s:ℂ):ℂ:=
 (s-1)⁻¹ * ((n:ℂ)^(1-s)-((n+1:ℕ):ℂ)^(1-s)) -
 (n:ℂ)/s*((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s))
lemma qo {x:ℝ} (hx:0< x) (c:ℂ) :
  HasDerivAt (fun t:ℝ=>(t:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have ho:(x:ℂ)∈slitPlane:=Or.inl (by simp[hx]);have h1:HasDerivAt (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=(by simpa using HasDerivAt.cpow_const (hasDerivAt_id (x:ℂ)) ho (c:=c));simpa using h1.comp_ofReal
lemma v6 (n:ℕ) (hn:1≤ n) (s:ℂ) (hs0:s≠0) (hs1:s≠1) :
  qh n s = ∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
 have hH:1-s≠0:=sub_ne_zero.mpr hs1.symm;have hK : -s≠0:=neg_ne_zero.mpr hs0;let F:ℝ→ ℂ:=fun x =>(x:ℂ)^(1-s)/(1-s)-(n:ℂ)*((x:ℂ)^(-s)/(-s));have hG:∀ x∈Set.uIcc (n:ℝ) ((n+1:ℕ):ℝ),HasDerivAt F (((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) x:=by
  intro x hx;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;have hX:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have hA:HasDerivAt (fun t:ℝ=>(t:ℂ)^(1-s)/(1-s))
    (((1-s)*(x:ℂ)^((1-s)-1))/(1-s)) x:=
   (qo ho (1-s)).div_const (1-s)
  have hB:HasDerivAt (fun t:ℝ=>(n:ℂ)*((t:ℂ)^(-s)/(-s)))
    ((n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s))) x:=
   ((qo ho (-s)).div_const (-s)).const_mul (n:ℂ)
  have hAB:=hA.sub hB;have hY:((1-s)*(x:ℂ)^((1-s)-1))/(1-s) -
    (n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s)) =((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
   rw[mul_div_cancel_left₀ _ hH,mul_div_cancel_left₀ _ hK];have hO:(1-s)-1=-s:=by ring
   have hV : -s-1=-(s+1):=by ring
   rw[hO,hV];have hW:(x:ℂ)*(x:ℂ)^(-(s+1))=(x:ℂ)^(-s):=by
    calc (x:ℂ)*(x:ℂ)^(-(s+1))
        = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-(s+1)):=by rw[Complex.cpow_one]
      _=(x:ℂ)^((1:ℂ)+(-(s+1))):=(Complex.cpow_add _ _ hX).symm
      _=(x:ℂ)^(-s):=by congr 1;ring
   rw[sub_mul,hW]
  rwa[hY] at hAB
 have hZ:IntervalIntegrable
   (fun x:ℝ=>((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) volume (n:ℝ) ((n+1:ℕ):ℝ):=by
  apply ContinuousOn.intervalIntegrable;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;refine ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul ?_).continuousWithinAt;exact (qo ho (-(s+1))).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hG hZ];simp only[F,qh];have hc1:(((n:ℝ):ℂ))=(n:ℂ):=by norm_cast
 have hc2:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by norm_cast
 rw[hc1,hc2];have h1s:1-s=-(s-1):=by ring
 rw[h1s];field_simp[hs0,sub_ne_zero.mpr hs1];ring
lemma qL (n:ℕ) (hn:1≤ n) (s:ℂ) (hs:0< s.re) (hs1:s≠1) :
  ‖qh n s‖≤(n:ℝ)^(-s.re-1):=by
 have hs0:s≠0:=(by intro h;rw[h,zero_re] at hs;exact lt_irrefl 0 hs);rw[v6 n hn s hs0 hs1];have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
 have hG:∀ x∈Set.uIoc (n:ℝ) ((n+1:ℕ):ℝ),‖((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖≤(n:ℝ)^(-s.re-1):=by
  intro x hx;rw[Set.uIoc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1.le;rw[norm_mul,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos ho];have hO:|x-(n:ℝ)|≤1:=by
   rw[abs_of_nonneg (sub_nonneg.mpr hx.1.le)];have hx2:x≤(n:ℝ)+1:=by exact_mod_cast hx.2
   linarith
  have hre:(-(s+1)).re=-s.re-1:=by simp;ring
  rw[hre];have hH:x^(-s.re-1)≤(n:ℝ)^(-s.re-1):=by
   have hV : -s.re-1≤0:=by linarith
   exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hV
  calc |x-(n:ℝ)| * x^(-s.re-1)
      ≤ 1*(n:ℝ)^(-s.re-1):=
        mul_le_mul hO hH (Real.rpow_nonneg ho.le _) zero_le_one
    _=(n:ℝ)^(-s.re-1):=one_mul _
 have hK:|((n+1:ℕ):ℝ)-(n:ℝ)| = 1:=(by push_cast;simp)
 calc ‖∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖
     ≤ (n:ℝ)^(-s.re-1)*|((n+1:ℕ):ℝ)-(n:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const hG
   _=(n:ℝ)^(-s.re-1):=by rw[hK,mul_one]
lemma jw (n:ℕ) (hn:1≤ n) :
  DifferentiableOn ℂ (qh n) {s:ℂ | 0< s.re∧s≠1}:=by
 intro s hs;have hs0:s≠0:=by intro h;have h1:=hs.1;rw[h,zero_re] at h1;exact lt_irrefl 0 h1
 have hH:s-1≠0:=sub_ne_zero.mpr hs.2;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have ho:((n+1:ℕ):ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hd1:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hG
 have hd2:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) ho
 have hd3:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg hG
 have hd4:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg ho
 have hK:DifferentiableAt ℂ (fun z:ℂ=>(z-1)⁻¹) s:=
  (differentiableAt_id.sub (differentiableAt_const (1:ℂ))).inv hH
 have hA:DifferentiableAt ℂ
   (fun z:ℂ=>(z-1)⁻¹ * ((n:ℂ)^(1-z)-((n+1:ℕ):ℂ)^(1-z))) s:=
  hK.mul (hd1.sub hd2)
 have hB:DifferentiableAt ℂ
   (fun z:ℂ=>(n:ℂ)/z*((n:ℂ)^(-z)-((n+1:ℕ):ℂ)^(-z))) s:=
  ((differentiableAt_const _).div differentiableAt_id hs0).mul (hd3.sub hd4)
 exact (hA.sub hB).differentiableWithinAt
lemma zV (N:ℕ) {α : ℝ} (hα : 1< α) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-α)):=by
 have h1:Summable (fun m:ℕ=>((m:ℝ) ^ α)⁻¹):=Real.summable_nat_rpow_inv.mpr hα;have h2:Summable (fun k:ℕ=>(((k+N:ℕ):ℝ) ^ α)⁻¹):=
  (summable_nat_add_iff N).mpr h1
 refine h2.congr fun k=>?_
 rw[Nat.add_comm k N,Real.rpow_neg (Nat.cast_nonneg _)]
lemma qw (N:ℕ) {σ : ℝ} (hσ : 0< σ) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=by
 refine (zV N (α:=σ + 1) (by linarith)).congr fun k=>?_
 congr 1;ring
lemma zL (N:ℕ) (hN:1≤ N) {σ₀:ℝ} (hσ₀:0< σ₀) :
  DifferentiableOn ℂ (fun s:ℂ=>∑' k:ℕ,qh (N+k) s)
   {s:ℂ | σ₀< s.re∧s≠1}:=by
 have ho:IsOpen {s:ℂ | σ₀< s.re∧s≠1}:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 have hu:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-(σ₀+1))):=
  zV N (by linarith)
 refine differentiableOn_tsum_of_summable_norm hu (fun k=>?_) ho (fun k w hw=>?_)
 · exact (jw (N+k) (by omega)).mono (fun z hz=>⟨hσ₀.trans hz.1,hz.2⟩)
 ·
  calc ‖qh (N+k) w‖
      ≤ ((N+k:ℕ):ℝ)^(-w.re-1):=
        qL (N+k) (by omega) w (hσ₀.trans hw.1) hw.2
    _≤((N+k:ℕ):ℝ)^(-(σ₀+1)):=by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (by omega:1≤ N+k)
        · linarith[hw.1]
lemma vy (N M:ℕ) (s:ℂ) :
  ∑ k∈Finset.range M,qh (N+k) s =(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
 induction M with
 | zero =>
  simp
 | succ M ih =>
  rw[Finset.sum_range_succ,ih,Finset.sum_range_succ];simp only[qh];have hG:N+(M+1)=N+M+1:=by omega
  rw[hG];have ho:(((N+M+1:ℕ):ℂ)-1)=((N+M:ℕ):ℂ):=by push_cast;ring
  rw[ho];ring
lemma zv {N:ℕ} {w:ℂ} (hw:w.re<0) :
  Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^w) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have h1:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)^w.re) atTop (𝓝 0):=by
  have ht:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)) atTop atTop:=by
   have:(fun M:ℕ=>((N+M:ℕ):ℝ))=(fun M:ℕ=>(N:ℝ)+(M:ℝ)):=by ext M;push_cast;rfl
   rw[this];exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp ht |>.congr fun M=>by
   simp[neg_neg]
 refine h1.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with M hM
 have ho:(0:ℝ)<((N+M:ℕ):ℝ):=by positivity
 rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho]
lemma zj (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:1< s.re) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 have hs0:s≠0:=by intro h;rw[h,zero_re] at hs;linarith
 have hs1:s≠1:=by intro h;rw[h,one_re] at hs;linarith
 have h05:s-1≠0:=sub_ne_zero.mpr hs1;have h00:Summable (fun k:ℕ=>qh (N+k) s):=by
  refine Summable.of_norm_bounded (qw N (by linarith)) ?_
  intro k;exact qL (N+k) (by omega) s (by linarith) hs1
 have ho:Summable (fun n:ℕ=>(n:ℂ)^(-s)):=by
  have h1:Summable (fun n:ℕ=>1/(n:ℂ)^s):=
   (Complex.summable_one_div_nat_cpow).mpr hs
  refine h1.congr fun n=>?_
  rw[one_div,Complex.cpow_neg]
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℂ)^(-s)):=by
  have:=(summable_nat_add_iff N).mpr ho
  refine this.congr fun k=>by rw[Nat.add_comm]
 have hG:Tendsto (fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s)
   atTop (𝓝 (∑' k:ℕ,qh (N+k) s)):=h00.hasSum.tendsto_sum_nat
 have hV:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=
  zv (by simp;linarith)
 have h02:Tendsto (fun M:ℕ=>(((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s))
   atTop (𝓝 0):=by
  have hB:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(-s)) atTop (𝓝 0):=
   zv (by simp;linarith)
  have hY:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)-((N+M:ℕ):ℂ)^(-s))
    atTop (𝓝 (0-0)):=hV.sub hB
  rw[sub_zero] at hY;refine hY.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hne:((N+M:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[sub_mul,one_mul];congr 1
  calc ((N+M:ℕ):ℂ)^(1-s)
      = ((N+M:ℕ):ℂ)^((1:ℂ)+(-s)):=by rw[sub_eq_add_neg]
    _=((N+M:ℕ):ℂ)^(1:ℂ)*((N+M:ℕ):ℂ)^(-s):=Complex.cpow_add _ _ hne
    _=((N+M:ℕ):ℂ)*((N+M:ℕ):ℂ)^(-s):=by rw[Complex.cpow_one]
 have hX:Tendsto (fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)))
   atTop (𝓝 ((s-1)⁻¹ * ((N:ℂ)^(1-s)-0) -
    s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))-0))):=by
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hV)).sub ?_
  exact tendsto_const_nhds.mul
   ((tendsto_const_nhds.add hW.hasSum.tendsto_sum_nat).sub h02)
 have hZ:∑' k:ℕ,qh (N+k) s =(s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s)):=by
  have h03:(fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s) =fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
     s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
      (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
   ext M;exact vy N M s
  rw[h03] at hG;have h06:=tendsto_nhds_unique hG hX;simpa only [sub_zero] using h06
 have hH:riemannZeta s =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s)) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  rw[zeta_eq_tsum_one_div_nat_cpow hs];have hEq:(∑' n:ℕ,1/(n:ℂ)^s) = ∑' n:ℕ,(n:ℂ)^(-s):=by congr 1;ext n;rw[one_div,Complex.cpow_neg]
  rw[hEq,← ho.sum_add_tsum_nat_add N];have h0:((0:ℕ):ℂ)^(-s)=0:=by rw[Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  have h04:∑ n∈Finset.range N,(n:ℂ)^(-s) =∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s):=by
   have hK:Finset.range N=insert 0 (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega);rw[hK,Finset.sum_insert (by simp),h0,zero_add]
  rw[h04];congr 1;congr 1;ext k;rw[Nat.add_comm]
 have hO:∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s) =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s))+(N:ℂ)^(-s):=by
  have hK:Finset.Icc 1 N=insert N (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[hK,Finset.sum_insert (by simp;omega),add_comm]
 have h08:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h07:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  calc (N:ℂ)*(N:ℂ)^(-s)
      = (N:ℂ)^(1:ℂ)*(N:ℂ)^(-s):=by rw[Complex.cpow_one]
    _=(N:ℂ)^((1:ℂ)+(-s)):=(Complex.cpow_add _ _ h08).symm
    _=(N:ℂ)^(1-s):=by rw[sub_eq_add_neg]
 rw[hH,hO,hZ];have h1:s*((s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))) =s*(s-1)⁻¹ * (N:ℂ)^(1-s)-((N:ℂ)-1)*(N:ℂ)^(-s) -
    ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  field_simp[hs0,h05];ring
 rw[h1];have h2:(N:ℂ)^(1-s)/(s-1)-s*(s-1)⁻¹ * (N:ℂ)^(1-s) =-(N:ℂ)^(1-s):=by field_simp[h05];ring
 have h3:((N:ℂ)-1)*(N:ℂ)^(-s)=(N:ℂ)^(1-s)-(N:ℂ)^(-s):=(by rw[sub_mul,one_mul,h07]);rw[h3]
 linear_combination -h2
lemma ze {σ₀:ℝ} (hσ₀ : σ₀<1) :
  IsPreconnected {s:ℂ | σ₀< s.re∧s≠1}:=by
 let U:Set ℂ:={s:ℂ | σ₀< s.re∧s≠1}
 have hpc:IsPathConnected U:=by
  refine ⟨(2:ℂ),⟨by simp;linarith,by norm_num⟩,?_⟩;intro z hz;have ho:∀ a b:ℂ,a∈U→ b∈U → (∀ t:ℝ,0≤ t→ t≤1→(1-t) • a+t • b∈U)→ JoinedIn U a b:=by intro a b ha hb hseg;refine ⟨⟨⟨fun t=>(1-(t:ℝ)) • a+(t:ℝ) • b,by fun_prop⟩,by simp,by simp⟩,fun t=>hseg t t.2.1 t.2.2⟩
  by_cases hzim:z.im=0
  ·
   let w:ℂ:=z+I
   have hw:w∈U:=⟨by simp[w,hz.1],by
    intro h;have:=congr_arg Complex.im h;simp[w,hzim] at this⟩
   have h1:JoinedIn U z w:=by
    refine ho z w hz hw fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have:((1-t) • z+t • w).re=z.re:=by simp[w];ring
     rw[this];exact hz.1
    ·
     intro h
     have hre:z.re=1:=by
      have:=congr_arg Complex.re h
      simp[w] at this;linarith
     have him:t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;exact this
     exact hz.2 (Complex.ext hre hzim)
   have h2:JoinedIn U w (2:ℂ):=by
    refine ho w (2:ℂ) hw ⟨by simp;linarith,by norm_num⟩ fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have hre:((1-t) • w+t • (2:ℂ)).re=(1-t)*z.re+t*2:=by
      simp[w]
     rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht0 with rfl | htpos
     · linarith
     · nlinarith
    ·
     intro h
     have him:1-t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;linarith
     have hG:t=1:=by linarith
     have hre:=congr_arg Complex.re h;simp[w,hG] at hre
   exact h2.symm.trans h1.symm
  ·
   refine ho (2:ℂ) z ⟨by simp;linarith,by norm_num⟩ hz fun t ht0 ht1=>?_
   refine ⟨?_,?_⟩
   ·
    have hre:((1-t) • (2:ℂ)+t • z).re=(1-t)*2+t*z.re:=by simp
    rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht1 with rfl | htlt
    · linarith
    · nlinarith
   ·
    intro h
    have him:=congr_arg Complex.im h;simp only[add_im,real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,im_ofNat,mul_zero,add_zero,zero_add,one_im,mul_eq_zero] at him;have hH:t=0:=him.resolve_right hzim;have hre:=congr_arg Complex.re h;simp[hH] at hre
 exact hpc.isConnected.isPreconnected
lemma zG (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 let σ₀:ℝ:=min (s.re/2) (1/2);have hσ₀_pos:0< σ₀:=lt_min (half_pos hs) (by norm_num);have hσ₀_lt1 : σ₀<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num);have hK:s∈{z:ℂ | σ₀< z.re∧z≠1}:=
  ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs),hs1⟩
 let U:Set ℂ:={z:ℂ | σ₀< z.re∧z≠1}
 have ho:IsOpen U:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 let rhs:ℂ→ ℂ:=fun z =>(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) +(N:ℂ)^(1-z)/(z-1) -
  z * ∑' k:ℕ,qh (N+k) z
 have hO:AnalyticOnNhd ℂ riemannZeta U:=
  (differentiableOn_riemannZeta.mono (fun z hz=>hz.2)).analyticOnNhd ho
 have hV:AnalyticOnNhd ℂ rhs U:=by
  refine DifferentiableOn.analyticOnNhd ?_ ho;have h1:DifferentiableOn ℂ (fun z:ℂ=>∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) U:=by
   refine DifferentiableOn.fun_sum fun n hn=>?_
   intro z _;have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);exact ((differentiableAt_const _).cpow differentiableAt_id.neg hG).differentiableWithinAt
  have h2:DifferentiableOn ℂ (fun z:ℂ=>(N:ℂ)^(1-z)/(z-1)) U:=by
   intro z hz;have hH:(N:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hdN:DifferentiableAt ℂ (fun w:ℂ=>(N:ℂ)^(1-w)) z:=
    (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hH
   exact (hdN.div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have h3:DifferentiableOn ℂ (fun z:ℂ=>z * ∑' k:ℕ,qh (N+k) z) U:=
   differentiableOn_id.mul (zL N hN hσ₀_pos)
  exact (h1.add h2).sub h3
 have heq:EqOn riemannZeta rhs U:=by
  refine hO.eqOn_of_preconnected_of_eventuallyEq hV
   (ze hσ₀_lt1)
   (show (2:ℂ)∈U from ⟨by simp;linarith,by norm_num⟩) ?_
  refine eventuallyEq_of_mem
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp:(1:ℝ)<(2:ℂ).re))
   fun z hz=>zj N hN hz
 exact heq hK
lemma jg (N:ℕ) (hN:1≤ N) {σ : ℝ} (hσ : 0< σ) :
  ∑' k:ℕ,((N+k:ℕ):ℝ)^(-σ - 1)≤(1+1 / σ)*(N:ℝ)^(-σ):=by
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=
  qw N hσ
 have hO:∀ k:ℕ,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
  intro k;have hG:(0:ℝ)<((N+k:ℕ):ℝ):=by positivity
  have hle:((N+k:ℕ):ℝ)≤((N+(k+1):ℕ):ℝ):=by push_cast;linarith
  have hX:∫ x:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),x^(-σ - 1) =(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
   let F:ℝ→ ℝ:=fun x=>-(1 / σ)*x^(-σ);have hd:∀ x∈Set.uIcc ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ),HasDerivAt F (x^(-σ - 1)) x:=by
    intro x hx;rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;have h1:=(Real.hasDerivAt_rpow_const (Or.inl ho.ne') (p:=-σ)).const_mul (-(1 / σ));have hY : -(1 / σ)*(-σ * x^(-σ - 1))=x^(-σ - 1):=by field_simp[hσ.ne']
    rwa[hY] at h1
   have hi:IntervalIntegrable (fun x:ℝ=>x^(-σ - 1)) volume
     ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ):=by
    apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi];simp only[F];ring
  rw[← hX];have hH:((N+(k+1):ℕ):ℝ)^(-σ - 1) =∫ _:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),((N+(k+1):ℕ):ℝ)^(-σ - 1):=by
   rw[intervalIntegral.integral_const];have hZ:((N+(k+1):ℕ):ℝ)-((N+k:ℕ):ℝ)=1:=by push_cast;ring
   rw[hZ,one_smul]
  rw[hH];refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
  ·
   apply ContinuousOn.intervalIntegrable
   rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
  ·
   intro x hx
   have ho:0< x:=lt_of_lt_of_le hG hx.1;exact Real.rpow_le_rpow_of_nonpos ho hx.2 (by linarith)
 have hV:∀ M:ℕ,∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) ≤ (1+1 / σ)*(N:ℝ)^(-σ):=by
  intro M;have h00:∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)) =(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=by
   induction M with
   | zero=>simp
   | succ m ih =>
    rw[Finset.sum_range_succ,ih];ring
  have hK:∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) =(N:ℝ)^(-σ - 1) + ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1):=(by rw[Finset.sum_range_succ'];simp[add_comm]);rw[hK];have h2:∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(N:ℝ)^(-σ):=by
   calc ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1)
       ≤ ∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=
         Finset.sum_le_sum fun k _=>hO k
     _=(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=h00
     _≤(1 / σ)*(N:ℝ)^(-σ):=by
         have hnn:0≤((N+M:ℕ):ℝ)^(-σ):=Real.rpow_nonneg (Nat.cast_nonneg _) _;have h1σ : 0≤1 / σ:=by positivity
         nlinarith
  have h02:(N:ℝ)^(-σ - 1)≤(N:ℝ)^(-σ):=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  linarith
 exact le_of_tendsto (hW.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  (Eventually.of_forall hV)
lemma jR {x:ℝ} (hx0:0< x) (hx1:x≤1) :
  ‖riemannZeta (1+(x:ℂ))‖≤6/x:=by
 have hre:(1+(x:ℂ)).re=1+x:=by simp
 have hG:0<(1+(x:ℂ)).re:=by rw[hre];linarith
 have hs1:(1+(x:ℂ))≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);rw[zG 1 le_rfl hG hs1];have hW:Summable (fun k:ℕ=>((1+k:ℕ):ℝ)^(-(1+x)-1)):=
  qw 1 (by linarith)
 have hH : ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
  have ho:Summable (fun k:ℕ=>‖qh (1+k) (1+(x:ℂ))‖):=by
   refine hW.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_)
   have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
   rwa[hre] at this
  calc ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖
      ≤ ∑' k:ℕ,‖qh (1+k) (1+(x:ℂ))‖:=norm_tsum_le_tsum_norm ho
    _≤∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
        refine Summable.tsum_le_tsum (fun k=>?_) ho hW
        have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
        rwa[hre] at this
 have hX:∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1)≤2:=by
  have h1:=jg 1 le_rfl (show 0<1+x by linarith);simp only[Nat.cast_one,Real.one_rpow,mul_one] at h1;have h2:1/(1+x)≤1:=(by rw[div_le_one (by linarith)];linarith);linarith
 have hK : ‖(1:ℂ)+(x:ℂ)‖≤2:=(by rw[← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith);have hO:(∑ n∈Finset.Icc (1:ℕ) 1,(n:ℂ)^(-(1+(x:ℂ))))=1:=by simp
 have hV : ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ = 1/x:=(by simp only[Nat.cast_one,Complex.one_cpow,add_sub_cancel_left,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]);rw[hO];have hY : ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1) -
   (1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by
  calc _≤ ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖(1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=norm_sub_le _ _
    _≤(‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖) +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 rw[norm_one,hV] at hY;have hZ : ‖(1:ℂ)+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖≤4:=by
  calc _≤2*2:=mul_le_mul hK (hH.trans hX) (norm_nonneg _) (by norm_num)
    _=4:=by norm_num
 have h5:(5:ℝ)≤5/x:=(by rw[le_div_iff₀ hx0];linarith);linarith[show 1/x+5/x=6/x by ring]
lemma zZ (N:ℕ) (hN:1≤ N) :
  ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 induction N with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero=>simp
  | succ k =>
   have hkm:1≤ k+1:=by omega
   have ho:Finset.Icc 1 (k+2)=insert (k+2) (Finset.Icc 1 (k+1)):=(by ext x;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[ho,Finset.sum_insert (by simp)];have hG:(1:ℝ)/((k+2:ℕ):ℝ) ≤ Real.log ((k+2:ℕ):ℝ)-Real.log ((k+1:ℕ):ℝ):=by
    have hp1:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
    have hp2:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
    rw[← Real.log_div hp2.ne' hp1.ne'];have h1:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)) ≤ Real.log (((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)):=by
     have:=Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
     rwa[inv_div] at this
    have h2:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ))=1/((k+2:ℕ):ℝ):=(by push_cast;field_simp;ring);linarith
   linarith[ih hkm]
lemma qK:(3:ℝ)/2≤ Real.log 6:=by
 rw[Real.le_log_iff_exp_le (by norm_num)];have he:Real.exp 1≤(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp ((3:ℝ)/2)^2=Real.exp 1^3:=(by rw[← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;norm_num);have hle:Real.exp ((3:ℝ)/2)^2≤6^2:=by
  rw[hsq];have he0:0≤ Real.exp 1:=(eP 1).le
  calc Real.exp 1^3≤((272:ℝ)/100)^3:=by gcongr
    _≤6^2:=by norm_num
 nlinarith[eP ((3:ℝ)/2)]
lemma zB:(2:ℝ)< Real.log 8:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)];have he:Real.exp 1<(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=(by rw[← Real.exp_add];congr 1;norm_num);rw[hsq];nlinarith[eP 1]
lemma jm {s:ℂ} (ht:3≤|s.im|)
  (hre_lo:1-1/Real.log (|s.im| + 3)≤ s.re) (hre_hi:s.re≤2) :
  ‖riemannZeta s‖≤60*Real.log (|s.im| + 3):=by
 have h08:(3:ℝ)/2≤ Real.log (|s.im| + 3):=
  qK.trans (lL (by norm_num) (by linarith))
 have hV:0< Real.log (|s.im| + 3):=by linarith
 have h09:(1:ℝ)/3≤ s.re:=by
  have:1/Real.log (|s.im| + 3)≤2/3:=by rw[div_le_div_iff₀ hV (by norm_num)];linarith
  linarith
 have hG:0< s.re:=by linarith
 have hs1:s≠1:=(by intro h;rw[h,one_im,abs_zero] at ht;linarith);let N:ℕ:=Nat.floor |s.im|;have h03:3≤ N:=Nat.le_floor (by exact_mod_cast ht);have hK:1≤ N:=by omega
 have h0c:(N:ℝ)≤|s.im|:=Nat.floor_le (abs_nonneg _);have h0d:|s.im| < (N:ℝ)+1:=Nat.lt_floor_add_one |s.im|
 have ho:(0:ℝ)<(N:ℝ):=by positivity
 have hW:∀ n:ℕ,1≤ n→ n≤ N→(n:ℝ)^(1-s.re)≤3:=by
  intro n hn1 hnN;have hH:(0:ℝ)<(n:ℝ):=by positivity
  rw[Real.rpow_def_of_pos hH];have h04:Real.log (n:ℝ)≤ Real.log (|s.im| + 3):=
   lL hH (by
    have:(n:ℝ)≤(N:ℝ):=by exact_mod_cast hnN
    linarith)
  have hY:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1);have hZ:Real.log (n:ℝ)*(1-s.re)≤1:=by
   have h1:1-s.re≤1/Real.log (|s.im| + 3):=by linarith
   calc Real.log (n:ℝ)*(1-s.re)
       ≤ Real.log (n:ℝ)*(1/Real.log (|s.im| + 3)):=
         mL h1 hY
     _≤ Real.log (|s.im| + 3)*(1/Real.log (|s.im| + 3)):=
         mR h04 (by positivity)
     _=1:=mul_one_div_cancel hV.ne'
  calc Real.exp (Real.log (n:ℝ)*(1-s.re))
      ≤ Real.exp 1:=Real.exp_le_exp.mpr hZ
    _≤3:=by linarith[Real.exp_one_lt_d9]
 rw[zG N hK hG hs1];have h0e : ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s‖ ≤ ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ +‖(N:ℂ)^(1-s)/(s-1)‖ +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by
  calc _≤ ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)‖ +‖s * ∑' k:ℕ,qh (N+k) s‖:=norm_sub_le _ _
    _≤(‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ + ‖(N:ℂ)^(1-s)/(s-1)‖) +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 have hT1 : ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖≤5*Real.log (|s.im| + 3):=by
  have h05:Real.log (N:ℝ)≤ Real.log (|s.im| + 3):=
   lL ho (by linarith)
  calc ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖
      ≤ ∑ n∈Finset.Icc 1 N,‖(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈Finset.Icc 1 N,3*((1:ℝ)/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=>?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2;have hH:(0:ℝ)<(n:ℝ):=by positivity
        rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hH,neg_re];have heq:(n:ℝ)^(-s.re)=(n:ℝ)^(1-s.re)*((1:ℝ)/(n:ℝ)):=by rw[Real.rpow_sub hH,Real.rpow_one,Real.rpow_neg hH.le];field_simp[hH.ne']
        rw[heq];exact mR (hW n hn1 hnN) (by positivity)
    _=3 * ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by rw[← Finset.mul_sum]
    _≤3*(Real.log (N:ℝ)+1):=by gcongr;exact zZ N hK
    _≤3*(Real.log (|s.im| + 3)+1):=by linarith
    _≤5*Real.log (|s.im| + 3):=by linarith
 have hT2 : ‖(N:ℂ)^(1-s)/(s-1)‖≤ Real.log (|s.im| + 3):=by
  rw[norm_div,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho];have h0a:(1-s).re=1-s.re:=by simp
  rw[h0a];have h0b:|s.im|≤ ‖s-1‖:=by
   have:=Complex.abs_im_le_norm (s-1)
   simpa using this
  calc (N:ℝ)^(1-s.re) / ‖s-1‖
      ≤ 3/|s.im|:=div_le_div₀ (by positivity) (hW N hK le_rfl) (by linarith) h0b
    _≤1:=by rw[div_le_one (by linarith)];linarith
    _≤ Real.log (|s.im| + 3):=by linarith
 have hT3 : ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖≤24*Real.log (|s.im| + 3):=by
  have h06:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-s.re-1)):=
   qw N hG
  have hO:Summable (fun k:ℕ=>‖qh (N+k) s‖):=
   h06.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>qL (N+k) (by omega) s hG hs1)
  have hX : ‖∑' k:ℕ,qh (N+k) s‖ ≤ ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=by
   calc ‖∑' k:ℕ,qh (N+k) s‖
       ≤ ∑' k:ℕ,‖qh (N+k) s‖:=norm_tsum_le_tsum_norm hO
     _≤∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=
         Summable.tsum_le_tsum (fun k=>qL (N+k) (by omega) s hG hs1)
           hO h06
  have h07:∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)≤12/(N:ℝ):=by
   have h1:=jg N hK hG;have h00:1+1/s.re≤4:=by
    have:1/s.re≤3:=by rw[div_le_iff₀ hG];linarith
    linarith
   have hNp:(N:ℝ)^(-s.re)≤3/(N:ℝ):=by
    have heq:(N:ℝ)^(-s.re)=(N:ℝ)^(1-s.re)/(N:ℝ):=(by rw[Real.rpow_sub ho,Real.rpow_one,Real.rpow_neg ho.le];field_simp[ho.ne']);rw[heq];exact dR (hW N hK le_rfl) ho.le
   calc ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)
       ≤ (1+1/s.re)*(N:ℝ)^(-s.re):=h1
     _≤4*(3/(N:ℝ)):=
         mul_le_mul h00 hNp (Real.rpow_nonneg ho.le _) (by norm_num)
     _=12/(N:ℝ):=by ring
  have h02 : ‖s‖≤3*(N:ℝ):=by
   have h1 : ‖s‖≤|s.re| + |s.im|:=Complex.norm_le_abs_re_add_abs_im s
   have h2:|s.re|≤2:=by rw[abs_of_pos hG];exact hre_hi
   have h3:(3:ℝ)≤(N:ℝ):=by exact_mod_cast h03
   linarith
  calc ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖
      ≤ (3*(N:ℝ))*(12/(N:ℝ)):=
        mul_le_mul h02 (hX.trans h07) (norm_nonneg _) (by positivity)
    _=36:=by field_simp[ho.ne'];ring
    _≤24*Real.log (|s.im| + 3):=by linarith
 linarith
lemma z7 {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/(2*Real.log (|s.im| + 4))≤ s.re) (hre_hi:s.re≤3/2) :
  ‖deriv riemannZeta s‖≤120*(Real.log (|s.im| + 4))^2:=by
 have h04:2< Real.log (|s.im| + 4):=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hK:0< Real.log (|s.im| + 4):=by linarith
 let R:ℝ:=1/(2*Real.log (|s.im| + 4))
 have hO:0< R:=by positivity
 have h0a:R≤1/4:=(by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have ho:∀ z∈Metric.closedBall s R,3≤|z.im|∧1-1/Real.log (|z.im| + 3)≤ z.re∧z.re≤2∧z≠1:=by
  intro z hz;rw[Metric.mem_closedBall,dist_eq_norm] at hz;have hG:|z.re-s.re|≤ R:=by
   have:=Complex.abs_re_le_norm (z-s)
   simpa using this.trans hz
  have h05:|z.im-s.im|≤ R:=by
   have:=Complex.abs_im_le_norm (z-s)
   simpa using this.trans hz
  have hZ:|s.im| - R≤|z.im|:=by
   have:=abs_sub_abs_le_abs_sub s.im z.im
   rw[abs_sub_comm] at this;linarith
  have h00:|z.im|≤|s.im| + R:=by
   have:=abs_sub_abs_le_abs_sub z.im s.im
   linarith
  have hV:3≤|z.im|:=by linarith
  have h02:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  have hH:0< Real.log (|z.im| + 3):=
   lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
    (qK.trans (lL (by norm_num) (by linarith)))
  have hW:1-1/Real.log (|z.im| + 3)≤ z.re:=by
   have h1:s.re-R≤ z.re:=by linarith[(abs_le.mp hG).1]
   have h2:1/Real.log (|s.im| + 4)≤1/Real.log (|z.im| + 3):=
    one_div_le_one_div_of_le hH h02
   have h3:1/(2*Real.log (|s.im| + 4))+R=1/Real.log (|s.im| + 4):=(by simp only[R];ring)
   linarith
  have hX:z.re≤2:=by
   have h1:z.re≤ s.re+R:=by linarith[(abs_le.mp hG).2]
   linarith
  have h03:z≠1:=(by intro h;rw[h,one_im,abs_zero] at hV;linarith);exact ⟨hV,hW,hX,h03⟩
 have h06:DiffContOnCl ℂ riemannZeta (Metric.ball s R):=by
  have hcl:DifferentiableOn ℂ riemannZeta (Metric.closedBall s R):=(by intro z hz;exact (differentiableAt_riemannZeta (ho z hz).2.2.2).differentiableWithinAt);refine ⟨hcl.mono Metric.ball_subset_closedBall,?_⟩;rw[closure_ball s hO.ne'];exact hcl.continuousOn
 have hC:∀ z∈Metric.sphere s R,‖riemannZeta z‖≤60*Real.log (|s.im| + 4):=by
  intro z hz;have h08:z∈Metric.closedBall s R:=Metric.sphere_subset_closedBall hz;obtain ⟨him3,hre1,hre2,_⟩:=ho z h08;have h09:|z.im|≤|s.im| + R:=by rw[Metric.mem_sphere,dist_eq_norm] at hz;have h1:=(Complex.abs_im_le_norm (z-s)).trans hz.le;simp only[sub_im] at h1;linarith[abs_sub_abs_le_abs_sub z.im s.im]
  have h07:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  calc ‖riemannZeta z‖
      ≤ 60*Real.log (|z.im| + 3):=jm him3 hre1 hre2
    _≤60*Real.log (|s.im| + 4):=by linarith
 have hY:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hO h06 hC
 calc ‖deriv riemannZeta s‖
     ≤ 60*Real.log (|s.im| + 4)/R:=hY
   _=120*(Real.log (|s.im| + 4))^2:=by simp only[R];field_simp[hK.ne'];ring
lemma jh {x:ℝ} (hx:0< x) (t:ℝ) :
  1≤ ‖riemannZeta (1+(x:ℂ))‖ ^ 3 *‖riemannZeta (1+(x:ℂ)+I*(t:ℂ))‖ ^ 4 *‖riemannZeta (1+(x:ℂ)+2*I*(t:ℂ))‖:=by
 have h:=DirichletCharacter.norm_LFunction_product_ge_one (N:=1)
  (χ:=(1:DirichletCharacter ℂ 1)) hx t
 have ho:∀ w:ℂ,DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) w=riemannZeta w:=
  fun w=>congr_fun (DirichletCharacter.LFunction_modOne_eq (χ:=1)) w
 have hG:∀ w:ℂ,DirichletCharacter.LFunctionTrivChar 1 w=riemannZeta w:=(by intro w;rw[DirichletCharacter.LFunctionTrivChar,ho]);have hH:((1:DirichletCharacter ℂ 1)^2)=1:=one_pow 2;rw[hG,ho,hH,ho] at h;simpa only [norm_mul,norm_pow,ge_iff_le] using h
lemma jd {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)≤ s.re)
  (hre_hi:s.re≤1+1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)) :
  riemannZeta s≠0 ∧‖- deriv riemannZeta s/riemannZeta s‖ ≤ 4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9:=by
 let L:ℝ:=Real.log (|s.im| + 4)
 have h0i:2< L:=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hH:0< L:=by linarith
 let K:ℝ:=(10:ℝ)^5;have h02:K^4=(10:ℝ)^20:=by simp only[K];norm_num
 let x:ℝ:=1/(K^4*L^9);have hV:0< x:=by positivity
 have h06:x≤1:=by
  rw[div_le_one (by positivity)];have hL9:(1:ℝ)≤ L^9:=one_le_pow₀ (by linarith);have hK4:(1:ℝ)≤ K^4:=by simp only[K];norm_num
  nlinarith
 have ho:x≤1/(2*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hL8:(1:ℝ)≤ L^8:=one_le_pow₀ (by linarith);have hK4:(2:ℝ)≤ K^4:=by simp only[K];norm_num
  have h1:2*L≤ K^4*L*L^8:=by nlinarith
  linarith[show K^4*L*L^8=K^4*L^9 by ring]
 have hO:x=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=(by simp only[x,L,h02])
 let s1:ℂ:=1+(x:ℂ)+I*(s.im:ℂ);let s2:ℂ:=1+(x:ℂ)+2*I*(s.im:ℂ);have h0a:=jh hV s.im;have hζ0 : ‖riemannZeta (1+(x:ℂ))‖≤6/x:=jR hV h06;have hζ2 : ‖riemannZeta s2‖≤120*L:=by
  have hK:|s2.im| = 2*|s.im|:=by simp[s2,abs_mul]
  have hW:s2.re=1+x:=by simp[s2]
  have h0m:Real.log (2*|s.im| + 3)≤2*L:=by
   have hsq:2*|s.im| + 3≤(|s.im| + 4)^2:=by nlinarith
   calc Real.log (2*|s.im| + 3)
       ≤ Real.log ((|s.im| + 4)^2):=lL (by linarith) hsq
     _=2*Real.log (|s.im| + 4):=by rw[Real.log_pow];ring
  have hb:=jm (s:=s2)
   (by rw[hK];linarith)
   (by
    rw[hW];have h0o:0< Real.log (|s2.im| + 3):=by
     rw[hK];exact lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
      (qK.trans (lL (by norm_num) (by linarith)))
    have:0≤1/Real.log (|s2.im| + 3):=by positivity
    linarith)
   (by rw[hW];linarith)
  rw[hK] at hb;linarith
 let m:ℝ:=1/(30*K^3*L^7);have h07:0< m:=by positivity
 have hζ1_ge:2*m≤ ‖riemannZeta s1‖:=by
  have h0b:(2*m)^4≤ ‖riemannZeta s1‖ ^ 4:=by
   have hX : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6/x)^3*(120*L):=by gcongr
   have h09:0<(6/x)^3*(120*L):=by positivity
   have h0j:1≤(6/x)^3*(120*L) * ‖riemannZeta s1‖ ^ 4:=by
    have h1 : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =(‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4:=by ring
    rw[h1] at h0a;exact h0a.trans (mR hX (by positivity))
   have h0c:(2*m)^4*((6/x)^3*(120*L))≤1:=by
    simp only[m,x];have hK0:K≠0:=by simp only[K];norm_num
    field_simp[hK0,hH.ne'];norm_num
   have h2:(2*m)^4*((6/x)^3*(120*L)) ≤ ((6/x)^3*(120*L)) * ‖riemannZeta s1‖ ^ 4:=h0c.trans h0j;nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (norm_nonneg _) h0b
 have h0p : ‖riemannZeta s1-riemannZeta s‖≤ m:=by
  let g:ℝ→ ℂ:=fun u=>riemannZeta ((u:ℂ)+I*(s.im:ℂ));have h0d:s=(s.re:ℂ)+I*(s.im:ℂ):=(by apply Complex.ext <;> simp);have h08:s1=((1+x:ℝ):ℂ)+I*(s.im:ℂ):=(by simp[s1]);have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have h04:∀ u∈Set.Icc s.re (1+x),HasDerivAt g (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) u:=by
   intro u _;have h0k:(u:ℂ)+I*(s.im:ℂ)≠1:=by
    intro h;have h0l:s.im=0:=by have:=congr_arg Complex.im h;simpa using this
    rw[h0l,abs_zero] at ht;linarith
   have h1:HasDerivAt riemannZeta (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ)))
     ((u:ℂ)+I*(s.im:ℂ)):=
    (differentiableAt_riemannZeta h0k).hasDerivAt
   have h0e:HasDerivAt (fun w:ℂ=>riemannZeta (w+I*(s.im:ℂ)))
     (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) (u:ℂ):=
    h1.comp_add_const (u:ℂ) (I*(s.im:ℂ))
   exact h0e.comp_ofReal
  have hY:∀ u∈Set.Icc s.re (1+x),‖deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))‖≤120*L^2:=by
   intro u hu;have hZ:((u:ℂ)+I*(s.im:ℂ)).im=s.im:=by simp
   have h05:((u:ℂ)+I*(s.im:ℂ)).re=u:=by simp
   have hb:=z7 (s:=(u:ℂ)+I*(s.im:ℂ))
    (by rw[hZ];exact ht)
    (by rw[hZ,h05];linarith[hu.1,ho])
    (by
     rw[h05]
     have:x≤1/2:=ho.trans (by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
     linarith[hu.2])
   rwa[hZ] at hb
  have h0f : ‖g (1+x)-g s.re‖≤(120*L^2) * ‖(1+x)-s.re‖:=by
   refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(h04 u hu).hasDerivWithinAt)
    hY (convex_Icc s.re (1+x))
    ⟨le_rfl,hG⟩ ⟨hG,le_rfl⟩
  have h0g:g (1+x)-g s.re=riemannZeta s1-riemannZeta s:=(by simp only[g,← h08,← h0d]);rw[h0g] at h0f;have h0n : ‖(1+x)-s.re‖≤2*x:=by rw[Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have h0h:(120*L^2)*(2*x)≤ m:=(by simp only[x,m,K];field_simp[hH.ne'];norm_num)
  calc ‖riemannZeta s1-riemannZeta s‖
      ≤ (120*L^2) * ‖(1+x)-s.re‖:=h0f
    _≤(120*L^2)*(2*x):=by gcongr
    _≤ m:=h0h
 have hζs_ge:m≤ ‖riemannZeta s‖:=(by have h1:=norm_sub_norm_le (riemannZeta s1) (riemannZeta s);linarith);have hζs_ne:riemannZeta s≠0:=(by intro h;rw[h,norm_zero] at hζs_ge;linarith);refine ⟨hζs_ne,?_⟩;have h00 : ‖deriv riemannZeta s‖≤120*L^2:=by
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  refine z7 ht ?_ ?_
  · change 1-1/(2*L)≤ s.re;linarith
  ·
   have:x≤1/2:=ho.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   linarith
 rw[norm_div,norm_neg]
 calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
     ≤ (120*L^2)/m:=div_le_div₀ (by positivity) h00 h07 hζs_ge
   _=3600*K^3*L^9:=by simp only[m];field_simp[hH.ne'];ring
   _≤4*(10:ℝ)^18*L^9:=by
       simp only[K];have hL9:0≤ L^9:=by positivity
       nlinarith
lemma qA {s:ℂ} (hs:1≤ s.re):riemannZeta₁ s≠0:=by
 by_cases hs1:s=1
 · rw[hs1,riemannZeta₁_one];exact one_ne_zero
 ·
  have hne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
  intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hne;exact hne rfl
lemma zn :
  ∃ (δ₀ C_loc:ℝ),0< δ₀∧δ₀≤1/2∧0< C_loc ∧∀ s:ℂ,1 - δ₀≤ s.re→ s.re≤2→|s.im|≤4 → riemannZeta₁ s≠0∧‖q4 s‖≤ C_loc:=by
 let K:Set ℂ:=Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-4:ℝ) 4;have ho:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc;let U:Set ℂ:={s:ℂ | riemannZeta₁ s≠0}
 have hH:IsOpen U:=
  isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
 have hKU:K⊆U:=fun s hs=>qA hs.1.1;obtain ⟨r,hr_pos,hr_sub⟩:=ho.exists_thickening_subset_open hH hKU;let δ₀:ℝ:=min (r/2) (1/2);have hδ₀_pos:0< δ₀:=lt_min (half_pos hr_pos) (by norm_num);have hδ₀_le : δ₀≤1/2:=min_le_right _ _;let R:Set ℂ:=Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4:ℝ) 4;have hG:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc;have hRU:R⊆U:=by
  intro s hs;apply hr_sub;rw[Metric.mem_thickening_iff];let w:ℂ:=((max 1 s.re:ℝ):ℂ)+I*(s.im:ℂ);have hK:w.re=max 1 s.re:=by simp[w]
  have hO:w.im=s.im:=by simp[w]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change w.re∈Set.Icc 1 2;rw[hK];exact ⟨le_max_left _ _,max_le (by norm_num) hs.1.2⟩
  · change w.im∈Set.Icc (-4) 4;rw[hO];exact hs.2
  ·
   rw[dist_eq_norm]
   have hsw:s-w=((s.re-max 1 s.re:ℝ):ℂ):=(by apply Complex.ext <;> simp[w]);rw[hsw,Complex.norm_real,Real.norm_eq_abs];have h1:|s.re-max 1 s.re|≤ δ₀:=by
    rcases le_total 1 s.re with h | h
    · rw[max_eq_right h,sub_self,abs_zero];exact hδ₀_pos.le
    · rw[max_eq_left h,abs_of_nonpos (by linarith)];linarith[hs.1.1]
   exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
 have hV:ContinuousOn (fun s:ℂ=>‖q4 s‖) R:=by
  refine ContinuousOn.norm ?_
  intro s hs;exact (qi (hRU hs)).continuousAt.continuousWithinAt
 have hW:BddAbove ((fun s:ℂ=>‖q4 s‖) '' R):=
  (hG.image_of_continuousOn hV).bddAbove
 obtain ⟨M,hM⟩:=hW;refine ⟨δ₀,max M 1,hδ₀_pos,hδ₀_le,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩;intro s hre1 hre2 him;have hsR:s∈R:=⟨⟨hre1,hre2⟩,abs_le.mp him⟩;refine ⟨hRU hsR,?_⟩;exact (hM ⟨s,hsR,rfl⟩).trans (le_max_left _ _)
lemma qp {s:ℂ} (hs:1< s.re) :
  ‖LSeries (fun n=>(vM n:ℂ)) s‖ ≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=by
 have ho:∀ n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖ =(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by
  intro n
  by_cases hn:n=0
  · simp[LSeries.term,hn]
  ·
   simp only[LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs]
   have hK:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;rw[abs_of_nonneg hΛ,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hK];rw[← Complex.ofReal_cpow hK.le,← Complex.ofReal_div,Complex.ofReal_re]
 have hH:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) s n‖):=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
 have hG:Summable (fun n:ℕ =>LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n):=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
 calc ‖LSeries (fun n=>(vM n:ℂ)) s‖
     ≤ ∑' n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖:=
       norm_tsum_le_tsum_norm hH
   _ = ∑' n:ℕ,(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by congr 1;ext n;exact ho n
   _=(LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)).re:=by rw[LSeries,Complex.re_tsum hG]
   _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=
       Complex.re_le_norm _
theorem zm :
  ∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9:=by
 obtain ⟨δ₀,C_loc,hδ₀_pos,hδ₀_le,hCloc_pos,hloc⟩:=zn;have hH:0< Real.log 4:=Real.log_pos (by norm_num);have hK:1≤ Real.log 4:=by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]
 let c_zf:ℝ:=min (1/(512*(10:ℝ)^20)) (min (1/4) (δ₀*(Real.log 4)^9));have hZ:0< c_zf:=lt_min (by positivity) (lt_min (by norm_num) (by positivity));have h06:c_zf≤1/4:=(min_le_right _ _).trans (min_le_left _ _);let C_ld:ℝ:=max C_loc (512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2);have hV:0< C_ld:=lt_of_lt_of_le hCloc_pos (le_max_left _ _);refine ⟨c_zf,C_ld,hZ,h06,hV,?_⟩;intro T hT s hre_lo hre_hi him_le;have hO:1≤ Real.log T:=hK.trans (lL (by norm_num) hT);have h04:0< Real.log T:=by linarith
 have ho:1≤(Real.log T)^9:=one_le_pow₀ hO
 by_cases him4:|s.im|≤4
 ·
  have hW:1 - δ₀≤ s.re:=by
   have h1:c_zf/(Real.log T)^9≤ δ₀:=by
    have hcz:c_zf≤ δ₀*(Real.log 4)^9:=(min_le_right _ _).trans (min_le_right _ _);have h07:(Real.log 4)^9≤(Real.log T)^9:=
     pL hH.le (lL (by norm_num) hT) 9
    rw[div_le_iff₀ (by positivity)]
    calc c_zf≤ δ₀*(Real.log 4)^9:=hcz
      _≤ δ₀*(Real.log T)^9:=by gcongr
   linarith
  obtain ⟨hne,hb⟩:=hloc s hW hre_hi him4;refine ⟨hne,?_⟩
  calc ‖q4 s‖
      ≤ C_loc:=hb
    _≤ C_ld:=le_max_left _ _
    _≤ C_ld*(Real.log T)^9:=le_mul_of_one_le_right hV.le ho
 ·
  push Not at him4
  have h08:Real.log (|s.im| + 4)≤2*Real.log T:=by
   have hsq:|s.im| + 4≤ T^2:=by nlinarith
   calc Real.log (|s.im| + 4)
       ≤ Real.log (T^2):=lL (by linarith) hsq
     _=2*Real.log T:=by rw[Real.log_pow];ring
  have h00:0< Real.log (|s.im| + 4):=by
   exact lt_of_lt_of_le (by norm_num:(0:ℝ)<2)
    (zB.le.trans (lL (by norm_num) (by linarith)))
  have h02:(Real.log (|s.im| + 4))^9≤512*(Real.log T)^9:=by
   calc (Real.log (|s.im| + 4))^9
       ≤ (2*Real.log T)^9:=pL h00.le h08 9
     _=512*(Real.log T)^9:=by ring
  let x:ℝ:=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)
  have h03:0< x:=by positivity
  have hG:s≠1:=(by intro h;rw[h,one_im,abs_zero] at him4;linarith);have h05 : ‖(s-1)⁻¹‖≤1:=by
   rw[norm_inv];have h1:4≤ ‖s-1‖:=by
    have:=Complex.abs_im_le_norm (s-1)
    simp only[sub_im,one_im,sub_zero] at this;linarith
   exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hsre_le:s.re≤1+x
  ·
   have hX:1-x≤ s.re:=by
    have h1:c_zf/(Real.log T)^9≤ x:=by
     have hcz:c_zf≤1/(512*(10:ℝ)^20):=min_le_left _ _
     calc c_zf/(Real.log T)^9
         ≤ (1/(512*(10:ℝ)^20))/(Real.log T)^9:=by gcongr
       _=1/((10:ℝ)^20*(512*(Real.log T)^9)):=by ring
       _≤1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=by gcongr
    linarith
   obtain ⟨hζne,hld⟩:=jd him4.le hX hsre_le;have hζ1ne:riemannZeta₁ s≠0:=by intro h;rw[riemannZeta_eq_inv_sub_mul hG,h,mul_zero] at hζne;exact hζne rfl
   refine ⟨hζ1ne,?_⟩;rw[qz hG hζ1ne]
   calc ‖-deriv riemannZeta s/riemannZeta s-(s-1)⁻¹‖
       ≤ ‖-deriv riemannZeta s/riemannZeta s‖ + ‖(s-1)⁻¹‖:=norm_sub_le _ _
     _≤4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9+1:=by gcongr
     _≤4*(10:ℝ)^18*(512*(Real.log T)^9)+1:=by gcongr
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
  ·
   push Not at hsre_le
   have hY:1< s.re:=by linarith
   have hζ1ne:riemannZeta₁ s≠0:=qA hY.le;refine ⟨hζ1ne,?_⟩;rw[qb hY];have h0c:=qp hY;have h09:LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ) =q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(s.re:ℂ)) (by simpa using hY)
    linear_combination -h
   have h0a : ‖q4 (s.re:ℂ)‖≤ C_loc:=
    (hloc (s.re:ℂ) (by simp;linarith) (by simp[hre_hi]) (by simp)).2
   have h0b : ‖((s.re:ℂ)-1)⁻¹‖≤1/x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),one_div];exact inv_anti₀ h03 (by linarith));have h0d:1/x≤512*(10:ℝ)^20*(Real.log T)^9:=(by simp only[x,one_div,inv_inv];nlinarith[h02])
   calc ‖LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) s‖ + ‖(s-1)⁻¹‖:=
         norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖ + 1:=by gcongr
     _ = ‖q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹‖ + 1:=by rw[h09]
     _≤(‖q4 (s.re:ℂ)‖ + ‖((s.re:ℂ)-1)⁻¹‖)+1:=by gcongr;exact norm_add_le _ _
     _≤ C_loc+512*(10:ℝ)^20*(Real.log T)^9+1:=by linarith
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
lemma qc {a:ℝ} (ha:0< a) (w:ℝ) :
  ∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =((a:ℂ)+(2 * π*w:ℝ)*I)⁻¹:=by
 let z:ℂ:=-((a:ℂ)+(2 * π*w:ℝ)*I);have ho:z.re<0:=by simp[z,ha]
 have heq:∀ u:ℝ,Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =Complex.exp (z*(u:ℂ)):=(by intro u;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[z];push_cast;ring);simp_rw[heq];rw[integral_exp_mul_complex_Ioi ho 0];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero,z,neg_div_neg_eq,one_div]
lemma qC {c:ℝ} (hc:0< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have ho:∀ t:ℝ,‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖ ≤ (c*(c^2+t^2))⁻¹:=by
  intro t;rw[norm_inv,norm_mul,norm_mul];have h0:c≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I)
   simpa[abs_of_pos hc] using this
  have h1:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+1+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,one_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,one_im,mul_im,mul_one,zero_add];nlinarith);have h2:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+2+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,re_ofNat,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,im_ofNat,mul_im,mul_one,zero_add];nlinarith);have hsq:c*(c^2+t^2) ≤ ‖(c:ℂ)+(t:ℂ)*I‖ * ‖(c:ℂ)+1+(t:ℂ)*I‖ *‖(c:ℂ)+2+(t:ℂ)*I‖:=by
   have hH:c^2+t^2 ≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=by
    calc c^2+t^2
        = Real.sqrt (c^2+t^2)*Real.sqrt (c^2+t^2):=
          (Real.mul_self_sqrt (by positivity)).symm
      _≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
   calc c*(c^2+t^2)
       ≤ ‖(c:ℂ)+(t:ℂ)*I‖ *(‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖):=
         mul_le_mul h0 hH (by positivity) (norm_nonneg _)
     _=_:=by ring
  exact inv_anti₀ (by positivity) hsq
 have hK:Integrable (fun t:ℝ=>(c*(c^2+t^2))⁻¹):=by
  have h1:Integrable (fun t:ℝ=>(1+(t/c)^2)⁻¹):=by
   simpa[div_eq_mul_inv,mul_comm] using
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2:Integrable (fun t:ℝ=>(c^3)⁻¹ * (1+(t/c)^2)⁻¹):=h1.const_mul _;refine h2.congr (Eventually.of_forall fun t=>?_);field_simp[hc.ne']
 refine hK.mono' ?_ (Eventually.of_forall ho);have hG:Continuous (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
  refine Continuous.inv₀ (by fun_prop) fun t=>?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
  · intro h;have:=congr_arg Complex.re h;simp at this;linarith
 exact hG.aestronglyMeasurable
lemma jO {c:ℝ} (hc:1< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have hc0:0< c:=by linarith
 have h3:=(qC hc0).norm.const_mul (c-1)⁻¹;refine h3.mono' ?_ (Eventually.of_forall fun t=>?_)
 ·
  have ho:Continuous (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
   refine Continuous.inv₀ (by fun_prop) fun t=>?_
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
   · intro h;have:=congr_arg Complex.re h;simp at this;linarith
  exact ho.aestronglyMeasurable
 ·
  have hG:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)-1+(t:ℂ)*I) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[hG,mul_inv,norm_mul,norm_inv];have hH:c-1≤ ‖(c:ℂ)-1+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)-1+(t:ℂ)*I)
   simpa[abs_of_pos (show 0< c-1 by linarith)] using this
  gcongr
noncomputable def qk (c u:ℝ):ℂ:=
 if 0≤ u then (((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ) else 0
lemma zU (c:ℝ):Continuous (qk c):=by
 unfold qk;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zY {c:ℝ} (hc:0< c):Integrable (qk c):=by
 have hG:IntegrableOn (qk c) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/2:ℝ):ℂ)*((Real.exp (-c*u):ℂ) -
     2*(Real.exp (-(c+1)*u):ℂ)+(Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=((h1.sub (h2.const_mul (2:ℂ))).add h3).const_mul ((1/2:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=by rw[← Real.exp_add];congr 1;ring
  have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have hK:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=(by rw[← he1,← he2];ring);exact_mod_cast hK.symm
 have hO:IntegrableOn (qk c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[qk]
  · simp[qk,not_le.mpr hlt]
 have ho:IntegrableOn (qk c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma ju {c:ℝ} (hc:0< c) (w:ℝ) :
  𝓕 (qk c) w =(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • qk c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*qk c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*qk c u):=by
   refine (zY hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zU c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*qk c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[qk]
   · simp[qk,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hO:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*qk c u)
   (fun u:ℝ=>((1/2:ℝ):ℂ)*((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
     2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) +Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have hH:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=by
   have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=(by rw[← Real.exp_add];congr 1;ring);have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← he1,← he2];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hO,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi1:=hi c hc;have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>2*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 2;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
   2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hi1.sub hK
 rw[integral_add hV hi3,integral_sub hi1 hK,integral_const_mul,qc hc w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have h1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have h2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have h3:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have h4:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[h1,h2,h3,h4];push_cast;field_simp[hs0,hs1,hs2];ring
lemma jU {c:ℝ} (hc:0< c) {x:ℝ} (hx:0< x) {n:ℕ} (hn:1≤ n) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =if (n:ℝ)≤ x then (((1/2:ℝ)*(x-(n:ℝ))^2:ℝ):ℂ) else 0:=by
 have hG:Integrable (𝓕 (qk c)):=by
  have h05 : 𝓕 (qk c)=fun w:ℝ =>(((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact ju hc w);rw[h05];exact (qC hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h06:=(zU c).fourierInv_fourier_eq (zY hc) hG;have ho:(0:ℝ)<(n:ℝ):=by positivity
 let u:ℝ:=Real.log (x/(n:ℝ));have hK:=congr_fun h06 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[ju hc] at hK;have h07:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = qk c u:=(by rw[← hK,h07,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2)*(n:ℝ)^(-c):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;rw[div_eq_mul_inv,← mul_assoc];congr 1;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx.ne';have hZ:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[Complex.cpow_def_of_ne_zero hY,Complex.cpow_def_of_ne_zero hZ,← Complex.exp_add];have h00:Complex.log (x:ℂ)=(Real.log x:ℂ):=(Complex.ofReal_log hx.le).symm;have h02:Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ):=by rw[← Complex.ofReal_natCast,Complex.ofReal_log ho.le]
  rw[h00,h02];have hA:A=Complex.exp ((Real.log x:ℂ)*((c:ℂ)+2)+(Real.log (n:ℝ):ℂ)*(-(c:ℂ))):=by simp only[A,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];rw[Complex.ofReal_exp];congr 1;push_cast;ring
  rw[hA,← Complex.exp_add];congr 1;have h03:u=Real.log x-Real.log (n:ℝ):=Real.log_div hx.ne' ho.ne';rw[h03];push_cast;ring
 simp_rw[hO] at hH;rw[hH]
 by_cases hnx:(n:ℝ)≤ x
 ·
  have h04:0≤ u:=Real.log_nonneg ((one_le_div ho).mpr hnx)
  simp only[qk,h04,hnx,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-c*u)=x^(-c)*(n:ℝ)^c:=by rw[show u=Real.log x-Real.log (n:ℝ) from Real.log_div hx.ne' ho.ne',Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];congr 1;ring
  have h2:Real.exp (-u)=(n:ℝ)/x:=(by rw[show u=Real.log (x/(n:ℝ)) from rfl,Real.exp_neg,Real.exp_log (div_pos hx ho),inv_div]);rw[h1,h2];have h3:x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)=x^2:=by
   have hx1:x^(c+2)*x^(-c)=x^(2:ℝ):=(by rw[← Real.rpow_add hx];congr 1;ring);have hn1:(n:ℝ)^(-c)*(n:ℝ)^c=1:=(by rw[← Real.rpow_add ho,neg_add_cancel,Real.rpow_zero])
   calc x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)
       = (x^(c+2)*x^(-c))*((n:ℝ)^(-c)*(n:ℝ)^c):=by ring
     _=x^(2:ℝ)*1:=by rw[hx1,hn1]
     _=x^2:=by rw[mul_one,Real.rpow_two]
  have h4:x^2*(1-(n:ℝ)/x)^2=(x-(n:ℝ))^2:=(by field_simp[hx.ne'])
  calc x^(c+2)*(n:ℝ)^(-c)*((1/2:ℝ)*(x^(-c)*(n:ℝ)^c)*(1-(n:ℝ)/x)^2)
      = (1/2:ℝ)*(x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c))*(1-(n:ℝ)/x)^2:=by ring
    _=(1/2:ℝ)*(x^2*(1-(n:ℝ)/x)^2):=by rw[h3];ring
    _=(1/2:ℝ)*(x-(n:ℝ))^2:=by rw[h4]
 ·
  have hW : ¬ 0≤ u:=by
   push Not at hnx ⊢;exact Real.log_neg (div_pos hx ho) ((div_lt_one ho).mpr hnx)
  simp[qk,hW,hnx]
noncomputable def ql (c u:ℝ):ℂ:=
 if 0≤ u then (((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ) else 0
lemma zT (c:ℝ):Continuous (ql c):=by
 unfold ql;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zW {c:ℝ} (hc:1< c):Integrable (ql c):=by
 have hG:IntegrableOn (ql c) (Set.Ioi 0):=by
  have h0:IntegrableOn (fun u:ℝ=>(Real.exp (-(c-1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c-1)) (by linarith) 0)
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Real.exp (-(c-1)*u):ℂ) -
     3*(Real.exp (-c*u):ℂ)+3*(Real.exp (-(c+1)*u):ℂ)) -
     (Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=
   (((h0.sub (h1.const_mul (3:ℂ))).add (h2.const_mul (3:ℂ))).sub h3).const_mul ((1/6:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hK:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  exact_mod_cast hK.symm
 have hO:IntegrableOn (ql c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[ql]
  · simp[ql,not_le.mpr hlt]
 have ho:IntegrableOn (ql c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma jt {c:ℝ} (hc:1< c) (w:ℝ) :
  𝓕 (ql c) w =(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • ql c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*ql c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*ql c u):=by
   refine (zW hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zT c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*ql c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[ql]
   · simp[ql,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hX:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*ql c u)
   (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
     3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) -
    Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hH:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hX,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi0:=hi (c-1) (by linarith);have hi1:=hi c (by linarith);have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-c*u):ℂ))) (Set.Ioi 0):=hi1.const_mul 3;have hO:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 3;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
   3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ)))
   (Set.Ioi 0):=hi0.sub hK
 have hW:IntegrableOn (fun u:ℝ =>(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
    3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hV.add hO
 rw[integral_sub hW hi3,integral_add hV hO,integral_sub hi0 hK,integral_const_mul,integral_const_mul,qc (by linarith:0< c-1) w,qc (by linarith:0< c) w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hY:s-1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have e0:((c-1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s-1:=(by simp only[s];push_cast;ring);have e1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have e2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have f0:(c:ℂ)-1+(2 * π*w:ℝ)*I=s-1:=by simp only[s];ring
 have f1:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have f2:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[e0,e1,e2,f0,f1,f2];push_cast;field_simp[hY,hs0,hs1,hs2];ring
lemma jX {c:ℝ} (hc:1< c) {x:ℝ} (hx:1≤ x) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =(((1/6:ℝ)*(x-1)^3:ℝ):ℂ):=by
 have hG:Integrable (𝓕 (ql c)):=by
  have hZ : 𝓕 (ql c)=fun w:ℝ =>(((c:ℂ)-1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact jt hc w);rw[hZ];exact (jO hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h00:=(zT c).fourierInv_fourier_eq (zW hc) hG;have ho:0< x:=by linarith
 let u:ℝ:=Real.log x;have hW:0≤ u:=Real.log_nonneg hx;have hK:=congr_fun h00 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[jt hc] at hK;have h02:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = ql c u:=(by rw[← hK,h02,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have h03:A*Complex.exp (↑(u*t)*I) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I):=by rw[Complex.cpow_def_of_ne_zero hY,← Complex.ofReal_log ho.le];simp only[A,Real.rpow_def_of_pos ho,Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[u];push_cast;ring
  have h04:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)+(t:ℂ)*I-1) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[h04,mul_inv,← mul_assoc,h03,div_eq_mul_inv];ring
 simp_rw[hO] at hH;rw[hH];simp only[ql,hW,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-(c-1)*u)=x^(1-c):=by rw[Real.rpow_def_of_pos ho];congr 1;simp only[u];ring
 have h2:Real.exp (-u)=x⁻¹:=(by rw[Real.exp_neg,Real.exp_log ho]);rw[h1,h2];have h3:x^(c+2)*x^(1-c)=x^3:=by
  rw[← Real.rpow_add ho,show (c+2)+(1-c)=(3:ℝ) by ring]
  norm_cast
 have h4:x^3*(1-x⁻¹)^3=(x-1)^3:=(by field_simp[ho.ne'])
 calc x^(c+2)*((1/6:ℝ)*x^(1-c)*(1-x⁻¹)^3)
     = (1/6:ℝ)*(x^(c+2)*x^(1-c))*(1-x⁻¹)^3:=by ring
   _=(1/6:ℝ)*(x^3*(1-x⁻¹)^3):=by rw[h3];ring
   _=(1/6:ℝ)*(x-1)^3:=by rw[h4]
noncomputable def z2 (x:ℝ):ℝ:=
 ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*(x-(n:ℝ))^2
noncomputable def q6 (x:ℝ) (s:ℂ):ℂ:=
 q4 s*(x:ℂ)^(s+2)/(s*(s+1)*(s+2))
lemma j5 {c x:ℝ} (hc:1< c) (hx:1≤ x) :
  (((z2 x-(1/6:ℝ)*(x-1)^3:ℝ):ℂ)) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I):=by
 have hG:0< x:=by linarith
 have hc0:0< c:=by linarith
 let K:ℂ→ ℂ:=fun s=>(x:ℂ)^(s+2)/(s*(s+1)*(s+2));let F:ℕ→ ℝ→ ℂ:=fun n t =>LSeries.term (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) n *K ((c:ℂ)+(t:ℂ)*I);have hX:∀ n:ℕ,AEStronglyMeasurable (F n) volume:=by
  intro n
  by_cases hn:n=0
  ·
   have h0:F n=fun _=>0:=by ext t;simp[F,LSeries.term,hn]
   rw[h0];exact aestronglyMeasurable_const
  ·
   have h00:Continuous (F n):=by
    simp only[F,LSeries.term,hn,↓reduceIte,K];have h1:Continuous (fun t:ℝ=>(n:ℂ)^((c:ℂ)+(t:ℂ)*I)):=by have h04:(n:ℂ)∈slitPlane:=Or.inl (by simp;exact nP hn);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>h04)
    have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=(by have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>hH));have h0d:∀ t:ℝ,(n:ℂ)^((c:ℂ)+(t:ℂ)*I)≠0:=(by intro t;rw[Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)];exact Complex.exp_ne_zero _);have h0e:∀ t:ℝ,((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)≠0:=by
     intro t;refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact (continuous_const.div h1 h0d).mul (h2.div (by fun_prop) h0e)
   exact h00.aestronglyMeasurable
 have hO:Integrable (fun t:ℝ=>‖K ((c:ℂ)+(t:ℂ)*I)‖):=by
  have h06:∀ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖ =x^(c+2) * ‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖:=by
   intro t;simp only[K,norm_div,norm_inv];rw[Complex.norm_cpow_eq_rpow_re_of_pos hG,div_eq_mul_inv];have hre:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
   have h0f:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
   rw[hre,h0f]
  simp_rw[h06];exact (qC hc0).norm.const_mul _
 have ho:(∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ)≠⊤:=by
  let M:ℝ:=∫ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖;have h0a:0≤ M:=integral_nonneg fun _=>norm_nonneg _;have h02:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ =ENNReal.ofReal (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=by
   intro n;have h07:∀ t:ℝ,‖F n t‖ =‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
    intro t;simp only[F,norm_mul];congr 1
    by_cases hn:n=0
    · simp[LSeries.term,hn]
    ·
     simp only[LSeries.term,hn,↓reduceIte,norm_div]
     have h05:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h05,Complex.norm_cpow_eq_rpow_re_of_pos h05];simp
   simp_rw[← ofReal_norm,h07];rw[ENNReal.ofReal_mul (norm_nonneg _)];have h1:∀ t:ℝ,ENNReal.ofReal
     (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖) =ENNReal.ofReal ‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *ENNReal.ofReal ‖K ((c:ℂ)+(t:ℂ)*I)‖:=fun t =>ENNReal.ofReal_mul (norm_nonneg _)
   simp_rw[h1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];congr 1;rw[← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw[h02];have h0b:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=
   (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(c:ℂ)) (by simpa using hc)).norm.mul_right M
  rw[← ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (norm_nonneg _) h0a) h0b];exact ENNReal.ofReal_ne_top
 have hY:=integral_tsum hX ho;have hV:∀ n:ℕ,(2 * π : ℂ)⁻¹ * ∫ t:ℝ,F n t =if 1≤ n∧(n:ℝ)≤ x then
    (((1/2:ℝ)*vM n*(x-(n:ℝ))^2:ℝ):ℂ)
   else 0:=by
  intro n
  by_cases hn:n=0
  · simp[F,LSeries.term,hn]
  ·
   have hn1:1≤ n:=nP hn
   have h08:∀ t:ℝ,F n t =(vM n:ℂ) *((x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) *(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))):=by
    intro t;simp only[F,LSeries.term,hn,↓reduceIte,K,Complex.cpow_neg];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
    have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
    rw[h1,h2];ring
   simp_rw[h08];rw[integral_const_mul,← mul_assoc,mul_comm (2 * π : ℂ)⁻¹ _,mul_assoc,jU hc0 hG hn1]
   by_cases hnx:(n:ℝ)≤ x
   ·
    simp only[hn1,hnx,and_self,↓reduceIte]
    push_cast;ring
   · simp[hnx]
 have h03:((z2 x:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by
  have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=(by ext t;simp only[F,LSeries,tsum_mul_right]);rw[← hK,hY,← tsum_mul_left];simp_rw[hV];rw[tsum_eq_sum (s:=Finset.Icc 1 (Nat.floor x))]
  ·
   simp only[z2,Complex.ofReal_sum]
   refine Finset.sum_congr rfl fun n hn=>?_
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;simp[hn1,hnx]
  ·
   intro n hn
   simp only[Finset.mem_Icc,not_and_or,not_le] at hn
   by_cases hn1:1≤ n
   ·
    have hgt:Nat.floor x< n:=hn.resolve_left (not_lt.mpr hn1)
    have h0c:x<(n:ℝ):=(Nat.floor_lt hG.le).mp hgt;simp[not_le.mpr h0c]
   · simp[hn1]
 have h4:=jX hc hx;have h09:Integrable (fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)‖ ≤ ‖LSeries (fun k=>(vM k:ℂ)) (c:ℂ)‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul];have hre:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   have hle:=qp (s:=(c:ℂ)+(t:ℂ)*I) (by rw[hre];exact hc);rw[hre] at hle;gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by ext t;simp only[F,LSeries,tsum_mul_right]
  rw[← hK];exact AEStronglyMeasurable.tsum hX
 have hZ:Integrable (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)‖ ≤ (c-1)⁻¹ * ‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul,norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
    have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
    simpa[abs_of_pos (show 0< c-1 by linarith)] using this
   gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have h00:Continuous (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
   have h1:Continuous (fun t:ℝ=>((c:ℂ)+(t:ℂ)*I-1)⁻¹):=by
    refine Continuous.inv₀ (by fun_prop) fun t=>?_
    intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h2:Continuous (fun t:ℝ=>K ((c:ℂ)+(t:ℂ)*I)):=by
    simp only[K];have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine (Continuous.cpow continuous_const (by fun_prop) (fun _=>hH)).div (by fun_prop) fun t=>?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    · intro h;have:=congr_arg Complex.re h;simp at this;linarith
   exact h1.mul h2
  exact h00.aestronglyMeasurable
 have h4':(((1/6:ℝ)*(x-1)^3:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I):=by
  rw[← h4];congr 1;congr 1;ext t;simp only[K];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
  have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
  rw[h1,h2];ring
 rw[Complex.ofReal_sub,h03,h4',← mul_sub,← integral_sub h09 hZ];congr 1;congr 1;ext t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[hc]
 rw[q6,qb hre];simp only[K];ring
lemma qU {u:ℝ} (hu:0< u) (m:ℕ) :
  Real.exp (-u)≤(m.factorial:ℝ)/u^m:=by
 have h1:u^m/(m.factorial:ℝ)≤ Real.exp u:=
  Real.pow_div_factorial_le_exp u hu.le m
 rw[Real.exp_neg,le_div_iff₀ (pow_pos hu m)];have h2:u^m≤(m.factorial:ℝ)*Real.exp u:=by
  have hf:(0:ℝ)<(m.factorial:ℝ):=by positivity
  rwa[div_le_iff₀ hf,mul_comm] at h1
 have h3:=mL h2 (inv_nonneg.mpr (eP u).le);rw[mul_left_comm,inv_mul_cancel₀ (eP u).ne',mul_one] at h3;simpa[mul_comm] using h3
private lemma qq (m:ℕ) :
  ∃ K:ℝ,0< K∧∀ {u:ℝ},0< u→ Real.exp (-u)≤ K/u^m:=
 ⟨(m.factorial:ℝ),Nat.cast_pos.mpr (Nat.factorial_pos m),fun hu=>qU hu m⟩
private lemma j1
  {c_zf C_ld:ℝ} (hc_pos:0< c_zf) (hc_le:c_zf≤1/4) (hC_pos:0< C_ld)
  (hzf:∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*(Real.log T)^9)
  {x:ℝ} (hxX0:Real.exp ((2:ℝ)^11)≤ x) :
  let u:ℝ:=(Real.log x)^((1:ℝ)/11)
  let T:ℝ:=Real.exp u
  let c:ℝ:=1+1/Real.log x
  ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 +2*(C_ld*u^9*Real.exp 1*x^3/T^3) +C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
  let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0i:2≤ X0:=by
   have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
   have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
   exact h2.trans (Real.exp_le_exp.mpr h1)
  have hx2:2≤ x:=h0i.trans hxX0;have hx1:1≤ x:=by linarith
  have hK:0< x:=by linarith
  have h09:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have hH:0< Real.log x:=by linarith
  intro u T c;have h0j:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) h09 (by positivity)
  have h0k:0< u:=by linarith
  have h0x:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul hH.le];norm_num);have h0l:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0j)
  have ho:0< T:=by linarith
  have h0h:Real.log T=u:=Real.log_exp u;have h0a:1< c:=by simp only[c];linarith[div_pos one_pos hH]
  have h0b:c≤2:=by
   simp only[c]
   have:1/Real.log x≤1:=by rw[div_le_one hH];linarith
   linarith
  let σ₁:ℝ:=1-c_zf/u^9;have hσ1_ge:3/4≤ σ₁:=by
   simp only[σ₁];have hu9:1≤ u^9:=one_le_pow₀ (by linarith);have h1g:c_zf/u^9≤1/4:=by
    calc c_zf/u^9≤ c_zf/1:=dL hc_pos.le one_pos hu9
      _=c_zf:=div_one _
      _≤1/4:=hc_le
   linarith
  have hσ1_lt_c : σ₁< c:=by
   have:0< c_zf/u^9:=by positivity
   linarith
  have hW:∀ s∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T,riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*u^9:=(by intro s hs;rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)] at hs;have h:=hzf T h0l s (by rw[h0h];exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2);rwa[h0h] at h);have hX:DifferentiableOn ℂ (q6 x) (Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T):=by
   intro s hs;have h0e:0< s.re:=by rw[Set.uIcc_of_le hσ1_lt_c.le] at hs;linarith[hs.1.1]
   have h0y:s≠0:=by intro h;rw[h,zero_re] at h0e;linarith
   have h0z:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h14:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have hd1:DifferentiableAt ℂ q4 s:=
    qi (hW s hs).1
   have hd2:DifferentiableAt ℂ (fun z:ℂ=>(x:ℂ)^(z+2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
     (Or.inl (by simp[hK]))
   have hd3:DifferentiableAt ℂ (fun z:ℂ=>z*(z+1)*(z+2)) s:=by fun_prop
   exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0:ℂ:=(σ₁:ℂ)+(-T:ℝ)*I;let w0:ℂ:=(c:ℂ)+(T:ℝ)*I;have h03:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (q6 x) z0 w0
   (by simpa[z0,w0] using hX)
  simp only[z0,w0,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h03;have h0s:∫ y:ℝ in (-T)..T,q6 x ((c:ℂ)+(y:ℂ)*I) =(∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)) +I*((∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I)) -
     (∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I))):=by
   have h1:=congr_arg (fun a:ℂ=>-I*a) h03;simp only[mul_zero,mul_sub,mul_add,neg_mul,← mul_assoc,Complex.I_mul_I] at h1
   linear_combination h1
  have h17 : ‖q4 (c:ℂ)‖≤ C_ld*(Real.log 4)^9:=by
   have h4:=hzf 4 le_rfl (c:ℂ) (by
    simp only[ofReal_re]
    have:0≤ c_zf/(Real.log 4)^9:=by positivity
    linarith) (by simpa using h0b) (by simp)
   exact h4.2
  have h0m : ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ ≤ C_ld*(Real.log 4)^9+Real.log x:=by
   have h18:LSeries (fun n=>(vM n:ℂ)) (c:ℂ) =q4 (c:ℂ)+((c:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(c:ℂ)) (by simpa using h0a)
    linear_combination -h
   have h1a : ‖((c:ℂ)-1)⁻¹‖ = Real.log x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,show c-1=1/Real.log x by simp only[c];ring,abs_of_pos (by positivity),one_div,inv_inv]);rw[h18]
   calc ‖q4 (c:ℂ)+((c:ℂ)-1)⁻¹‖
       ≤ ‖q4 (c:ℂ)‖ + ‖((c:ℂ)-1)⁻¹‖:=norm_add_le _ _
     _≤ C_ld*(Real.log 4)^9+Real.log x:=by linarith
  have hO:∀ t:ℝ,‖q4 ((c:ℂ)+(t:ℂ)*I)‖ ≤ C_ld*(Real.log 4)^9+2*Real.log x:=by
   intro t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[h0a]
   rw[qb hre];have hL:=qp hre;have h0n:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   rw[h0n] at hL;have h1b : ‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖≤ Real.log x:=by
    rw[norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
     have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
     simpa[abs_of_pos (show 0< c-1 by linarith)] using this
    have h2:(‖(c:ℂ)+(t:ℂ)*I-1‖)⁻¹≤(c-1)⁻¹:=
     inv_anti₀ (by linarith) h1
    rwa[show c-1=1/Real.log x by simp only[c];ring,one_div,inv_inv] at h2
   calc ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I) -
         ((c:ℂ)+(t:ℂ)*I-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I)‖ +‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖:=norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ + Real.log x:=by gcongr
     _≤ C_ld*(Real.log 4)^9+2*Real.log x:=by linarith
  have hG:Integrable (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   let Mline:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*x^(c+2);refine ((qC (by linarith:0< c)).norm.const_mul Mline).mono' ?_
    (Eventually.of_forall fun t=>?_)
   ·
    have h0t:Continuous (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
     unfold q6;have h1:Continuous (fun t:ℝ=>q4 ((c:ℂ)+(t:ℂ)*I)):=by
      rw[continuous_iff_continuousAt];intro t;have h1c:1≤((c:ℂ)+(t:ℂ)*I).re:=by simp;linarith
      have hne:riemannZeta₁ ((c:ℂ)+(t:ℂ)*I)≠0:=by
       have hs1:(c:ℂ)+(t:ℂ)*I≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);have hζ:=riemannZeta_ne_zero_of_one_le_re h1c;intro h0;rw[riemannZeta_eq_inv_sub_mul hs1,h0,mul_zero] at hζ;exact hζ rfl
      have h0o:Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I):=by fun_prop
      exact (qi hne).continuousAt.comp
       (f:=fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) h0o.continuousAt
     have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=
      Continuous.cpow continuous_const (by fun_prop) (fun _=>Or.inl (by simp[hK]))
     refine (h1.mul h2).div (by fun_prop) fun t=>?_
     refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact h0t.aestronglyMeasurable
   ·
    simp only[q6,norm_div,norm_inv]
    rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,div_eq_mul_inv];have h1d:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
    have h02:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
    rw[h1d,h02];have hbn:=hO t;have hxp:0≤ x^(c+2):=Real.rpow_nonneg hK.le _;have h0f:0≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I)‖⁻¹:=
     inv_nonneg.mpr (norm_nonneg _)
    exact mR (mR hbn hxp) h0f
  have h00:∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I) =(∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in (-T)..T,q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   have hu1:Set.Iic (-T)∪Set.Ioc (-T) T=Set.Iic T:=Set.Iic_union_Ioc_eq_Iic (by linarith);have hu2:Set.Iic T∪Set.Ioi T=Set.univ:=Set.Iic_union_Ioi;have hd1:Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge ht1 ht2.1
   have hd2:Disjoint (Set.Iic T) (Set.Ioi T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
   conv_lhs=>rw[← Measure.restrict_univ (μ:=volume),← hu2]
   rw[setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,← hu1,setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,intervalIntegral.integral_of_le (by linarith)]
  have h0p:x^(c+2)=Real.exp 1*x^3:=by
   have h1:x^(c+2)=x^(1/Real.log x)*x^(3:ℝ):=(by rw[← Real.rpow_add hK];congr 1;simp only[c];ring);have h2:x^(1/Real.log x)=Real.exp 1:=(by rw[Real.rpow_def_of_pos hK,mul_one_div_cancel hH.ne']);rw[h1,h2]
   norm_cast
  have h0g:∀ s:ℂ,T≤|s.im|→ T^3≤ ‖s*(s+1)*(s+2)‖:=by
   intro s hs;have h1:T≤ ‖s‖:=hs.trans (Complex.abs_im_le_norm s);have h2:T≤ ‖s+1‖:=by
    have:=Complex.abs_im_le_norm (s+1);simp only[add_im,one_im,add_zero] at this
    exact hs.trans this
   have h3:T≤ ‖s+2‖:=by
    have:=Complex.abs_im_le_norm (s+2);simp only[add_im,im_ofNat,add_zero] at this
    exact hs.trans this
   rw[norm_mul,norm_mul]
   calc T^3=T*T*T:=by ring
     _≤ ‖s‖ * ‖s+1‖ * ‖s+2‖:=by gcongr
  have h04 : ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail)
           measurableSet_Ioi fun t ht=>?_
         have hV:0< t:=ho.trans ht;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((c:ℂ)+(t:ℂ)*I+2).re=c+2 by simp,h0p]
         have h02:t^3≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)‖:=by
           have h1:t≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I)
             simpa[abs_of_pos hV] using this
           have h2:t≤ ‖(c:ℂ)+(t:ℂ)*I+1‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+1)
             simpa[abs_of_pos hV] using this
           have h3:t≤ ‖(c:ℂ)+(t:ℂ)*I+2‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+2)
             simpa[abs_of_pos hV] using this
           rw[norm_mul,norm_mul]
           calc t^3=t*t*t:=by ring
             _≤ _:=by gcongr
         have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
         calc ‖q4 ((c:ℂ)+(t:ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2)‖
             ≤ Mtail/t^3:=by
               refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO t;simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
               nlinarith
           _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h05 : ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have h1e:∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖ =∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=(by rw[← integral_comp_neg_Ioi]);have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _ = ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=h1e
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht=>?_
         ·
           have h1:Integrable (fun t:ℝ =>‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖):=by
             simpa using hG.norm.comp_neg
           exact h1.integrableOn
         ·
           have hV:0< t:=ho.trans ht
           simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
             show ((c:ℂ)+((-t:ℝ):ℂ)*I+2).re=c+2 by simp,h0p]
           have h02:t^3≤ ‖((c:ℂ)+((-t:ℝ):ℂ)*I) *((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖:=by
             have h1:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I)
               simpa[abs_neg,abs_of_pos hV] using this
             have h2:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+1‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+1)
               simpa[abs_neg,abs_of_pos hV] using this
             have h3:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+2‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+2)
               simpa[abs_neg,abs_of_pos hV] using this
             rw[norm_mul,norm_mul]
             calc t^3=t*t*t:=by ring
               _≤ _:=by gcongr
           have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
           calc ‖q4 ((c:ℂ)+((-t:ℝ):ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+((-t:ℝ):ℂ)*I)*((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖
               ≤ Mtail/t^3:=by
                 refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO (-t);simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
                 nlinarith
             _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h0d:∀ ε : ℝ,|ε| = T → ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
   intro ε hε;have h1h:|c - σ₁|≤1:=by
    rw[abs_of_pos (by linarith)]
    have:1/Real.log x≤1/4:=by rw[div_le_div_iff₀ hH (by norm_num)];linarith
    linarith
   have h0q:∀ σ∈Set.uIoc σ₁ c,‖q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
    intro σ hσ;rw[Set.uIoc_of_le hσ1_lt_c.le] at hσ;have h0r:(σ : ℂ)+(ε : ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp;exact ⟨hσ.1.le,hσ.2⟩,by simp;exact abs_le.mp hε.le⟩
    have hld:=(hW _ h0r).2;have h02:=h0g ((σ : ℂ)+(ε : ℂ)*I) (by simp[hε]);have h1f : ‖(x:ℂ)^((σ : ℂ)+(ε : ℂ)*I+2)‖≤ Real.exp 1*x^3:=by
     rw[Complex.norm_cpow_eq_rpow_re_of_pos hK,
      show ((σ : ℂ)+(ε : ℂ)*I+2).re = σ + 2 by simp,← h0p]
     exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith[hσ.2])
    simp only[q6,norm_div];rw[norm_mul,show C_ld*u^9*Real.exp 1*x^3 =(C_ld*u^9)*(Real.exp 1*x^3) by ring];exact div_le_div₀ (by positivity)
     (mul_le_mul hld h1f (norm_nonneg _) (by positivity))
     (by positivity) h02
   calc ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖
       ≤ (C_ld*u^9*Real.exp 1*x^3/T^3)*|c - σ₁|:=
         intervalIntegral.norm_integral_le_of_norm_le_const h0q
     _≤(C_ld*u^9*Real.exp 1*x^3/T^3)*1:=by gcongr
     _=C_ld*u^9*Real.exp 1*x^3/T^3:=mul_one _
  have h0u : ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖ ≤ C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
   have hxσ1:x^(σ₁+2)=x^3*Real.exp (-c_zf*u^2):=by
    have h1:x^(σ₁+2)=x^(3:ℝ)*x^(-c_zf/u^9):=(by rw[← Real.rpow_add hK];congr 1;simp only[σ₁];ring);have h2:x^(-c_zf/u^9)=Real.exp (-c_zf*u^2):=(by rw[Real.rpow_def_of_pos hK];congr 1;rw[← h0x];field_simp[h0k.ne']);rw[h1,h2];norm_cast
   have h06:∀ y:ℝ,(3/4:ℝ)*(1+y^2) ≤ ‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖:=by
    intro y;have h0:3/4≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖:=by
     have:=Complex.abs_re_le_norm ((σ₁:ℂ)+(y:ℂ)*I)
     exact hσ1_ge.trans (by simpa[abs_of_pos (show 0< σ₁ by linarith)] using this)
    have h1:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,one_re,add_im,mul_im,mul_one,zero_add,one_im];nlinarith only [hσ1_ge]);have h2:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,re_ofNat,add_im,mul_im,mul_one,zero_add,im_ofNat];nlinarith only [hσ1_ge]);rw[norm_mul,norm_mul];have hsq:1+y^2≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖ *‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=by
     calc 1+y^2=Real.sqrt (1+y^2)*Real.sqrt (1+y^2):=
           (Real.mul_self_sqrt (by positivity)).symm
       _≤ _:=mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    calc (3/4:ℝ)*(1+y^2)
        ≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖ *(‖(σ₁:ℂ)+(y:ℂ)*I+1‖ * ‖(σ₁:ℂ)+(y:ℂ)*I+2‖):=
          mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
      _=_:=by ring
   let Mleft:ℝ:=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2));have h07:IntervalIntegrable
     (fun y:ℝ=>‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖) volume (-T) T:=by
    apply ContinuousOn.intervalIntegrable;refine ContinuousOn.norm ?_
    have h0v:ContinuousOn (fun y:ℝ=>(σ₁:ℂ)+(y:ℂ)*I) (Set.uIcc (-T) T):=(by fun_prop);refine hX.continuousOn.comp h0v fun y hy=>?_
    rw[Set.uIcc_of_le hσ1_lt_c.le];exact ⟨by simp[hσ1_lt_c.le],by simpa using hy⟩
   have h08:IntervalIntegrable (fun y:ℝ=>Mleft*((4/3:ℝ)*(1+y^2)⁻¹)) volume (-T) T:=
    ((integrable_inv_one_add_sq.const_mul (4/3:ℝ)).const_mul Mleft).intervalIntegrable
   have h0w:∫ y:ℝ in (-T)..T,(1+y^2)⁻¹≤π:=by
    rw[intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y:ℝ in Set.Ioc (-T) T,(1+y^2)⁻¹
        ≤ ∫ y:ℝ,(1+y^2)⁻¹:=
          setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _=>by positivity)
      _ = π:=integral_univ_inv_one_add_sq
   calc ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖
       ≤ ∫ y:ℝ in (-T)..T,‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖:=
         intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _≤∫ y:ℝ in (-T)..T,Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
         refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy=>?_
         have h0r:(σ₁:ℂ)+(y:ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=(by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp[hσ1_lt_c.le],by simp;exact hy⟩);have hld:=(hW _ h0r).2;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((σ₁:ℂ)+(y:ℂ)*I+2).re = σ₁+2 by simp,hxσ1]
         calc ‖q4 ((σ₁:ℂ)+(y:ℂ)*I)‖ *(x^3*Real.exp (-c_zf*u^2)) /‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖
             ≤ Mleft/((3/4:ℝ)*(1+y^2)):=
               div_le_div₀ (by positivity)
                 (mR hld (by positivity))
                 (by positivity) (h06 y)
           _=Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
               have h1y:1+y^2≠0:=by positivity
               field_simp[h1y]
     _=Mleft*(4/3:ℝ) * ∫ y:ℝ in (-T)..T,(1+y^2)⁻¹:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring
     _≤ Mleft*(4/3:ℝ) * π:=by gcongr
     _=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by simp only[Mleft];ring
  rw[h00,h0s];have hA:=h0d (-T) (by simp[abs_of_pos ho]);have hB:=h0d T (by simp[abs_of_pos ho]);let v1:=∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I);let v2:=∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I);let v3:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I);let v4:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I);let v5:=∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I);have h1 : ‖v1+(v2+I*(v3-v4))+v5‖≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖:=by
   have hI : ‖I*(v3-v4)‖≤ ‖v3‖ + ‖v4‖:=(by rw[norm_mul,Complex.norm_I,one_mul];exact norm_sub_le _ _);have ha : ‖v1+(v2+I*(v3-v4))+v5‖ ≤ ‖v1+(v2+I*(v3-v4))‖ + ‖v5‖:=norm_add_le _ _;have hb : ‖v1+(v2+I*(v3-v4))‖≤ ‖v1‖ + ‖v2+I*(v3-v4)‖:=
    norm_add_le _ _
   have hc : ‖v2+I*(v3-v4)‖≤ ‖v2‖ + ‖I*(v3-v4)‖:=norm_add_le _ _;linarith only [hI,ha,hb,hc]
  have h2t:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) +(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) =(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2:=by ring
  change ‖v1+(v2+I*(v3-v4))+v5‖≤ _;linarith only [h1,h04,h05,hA,hB,h0u,h2t]
lemma zK
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ B:ℝ,0< B∧∀ x:ℝ,2≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B*x^3/(Real.log x)^33:=by
 obtain ⟨c_zf,C_ld,hc_pos,hc_le,hC_pos,hzf⟩:=hZF;obtain ⟨K363,hK363_pos,hK363⟩:=qq 363;obtain ⟨K186,hK186_pos,hK186⟩:=qq 186;obtain ⟨K33,hK33_pos,hK33⟩:=qq 33;obtain ⟨K11,hK11_pos,hK11⟩:=qq 11;obtain ⟨K9,hK9_pos,hK9⟩:=qq 9;let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0a:2≤ X0:=by
  have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
  have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
  exact h2.trans (Real.exp_le_exp.mpr h1)
 have hV:∃ B_big:ℝ,0< B_big∧∀ x:ℝ,X0≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B_big*x^3/(Real.log x)^33:=by
  let B1:ℝ:=(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363;let B2:ℝ:=2*C_ld*K9*Real.exp 1*K363;let B3:ℝ:=C_ld*(4 * π/3)*(K186/c_zf^186);let B4:ℝ:=K33;let B_big:ℝ:=B1+B2+B3+B4;refine ⟨B_big,by positivity,?_⟩;intro x hxX0;have hx2:2≤ x:=h0a.trans hxX0;have hx1:1≤ x:=by linarith
  have hG:0< x:=by linarith
  have hW:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have ho:0< Real.log x:=by linarith
  let u:ℝ:=(Real.log x)^((1:ℝ)/11);have h0b:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) hW (by positivity)
  have hH:0< u:=by linarith
  have h0k:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul ho.le];norm_num);have h0l:u^(363:ℕ)=(Real.log x)^33:=by
   have h1:(363:ℕ)=11*33:=by norm_num
   rw[h1,pow_mul,h0k]
  let T:ℝ:=Real.exp u;have h0s:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0b)
  have h0c:0< T:=by linarith
  let c:ℝ:=1+1/Real.log x;have h0d:1< c:=by simp only[c];linarith[div_pos one_pos ho]
  have hK:=j1 hc_pos hc_le hC_pos hzf hxX0;dsimp only at hK;have hX:Real.exp (-u)≤ K363/(Real.log x)^33:=(by rw[← h0l];exact hK363 hH);have h0e:Real.log x/T≤ K11:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h11:=hK11 hH;rw[h0k] at h11
   calc Real.log x*Real.exp (-u)≤ Real.log x*(K11/Real.log x):=by gcongr
     _=K11:=mul_div_cancel₀ _ ho.ne'
  have h0j:u^9/T≤ K9:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h9:=hK9 hH
   calc u^9*Real.exp (-u)≤ u^9*(K9/u^9):=by gcongr
     _=K9:=mul_div_cancel₀ _ (pow_pos hH 9).ne'
  have hO:|z2 x-(1/6:ℝ)*(x-1)^3| =‖(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[← j5 h0d hx1,Complex.norm_real,Real.norm_eq_abs])
  have hY : ‖(2 * π : ℂ)⁻¹‖≤1:=(by rw[norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];exact inv_le_one_of_one_le₀ (by linarith[Real.two_le_pi]));have h06:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 ≤ (C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h1:(C_ld*(Real.log 4)^9+2*Real.log x)/T ≤ C_ld*(Real.log 4)^9+2*K11:=by
    rw[add_div];have ha:C_ld*(Real.log 4)^9/T≤ C_ld*(Real.log 4)^9:=
     div_le_self (by positivity) (by linarith)
    have hb:2*Real.log x/T≤2*K11:=(by rw[mul_div_assoc];linarith);linarith
   calc (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2
       = ((C_ld*(Real.log 4)^9+2*Real.log x)/T)*(1/T)*(Real.exp 1*x^3):=by ring
     _≤(C_ld*(Real.log 4)^9+2*K11)*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h07:2*(C_ld*u^9*Real.exp 1*x^3/T^3) ≤ 2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h0o:1/T^2≤ K363/(Real.log x)^33:=by
    calc 1/T^2=(1/T)*(1/T):=by ring
      _≤(1/T)*1:=by gcongr;rw[div_le_one h0c];linarith
      _=1/T:=mul_one _
      _≤ K363/(Real.log x)^33:=hZ
   calc 2*(C_ld*u^9*Real.exp 1*x^3/T^3)
       = 2*C_ld*(u^9/T)*(1/T^2)*(Real.exp 1*x^3):=by ring
     _≤2*C_ld*K9*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h08:C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3) ≤ C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=by
   have h0t:=hK186 (show 0< c_zf*u^2 by positivity);rw[show -(c_zf*u^2)=-c_zf*u^2 by ring] at h0t;have h0f:u^9*(K186/(c_zf*u^2)^186) =(K186/c_zf^186)/(Real.log x)^33:=by
    rw[← h0l,mul_pow,← pow_mul];have h0u:2*186=363+9:=by norm_num
    rw[h0u,pow_add];have h0g:u^9≠0:=(pow_pos hH 9).ne';have h00:u^363≠0:=(pow_pos hH 363).ne';have h02:c_zf^186≠0:=(pow_pos hc_pos 186).ne';field_simp[h0g,h00,h02]
   calc C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3)
       ≤ C_ld*u^9*(x^3*(K186/(c_zf*u^2)^186)) *(4 * π/3):=by gcongr
     _=C_ld*(4 * π/3)*(u^9*(K186/(c_zf*u^2)^186)) *x^3:=by ring
     _=C_ld*(4 * π/3)*((K186/c_zf^186)/(Real.log x)^33) *x^3:=by rw[h0f]
     _=_:=by ring
  have h0h:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3| ≤ K33*x^3/(Real.log x)^33:=by
   have h1:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|≤ x^2:=(by rw[abs_le];constructor <;> nlinarith only [hx2]);have h2:1/x≤ K33/(Real.log x)^33:=(by have h33:=hK33 ho;rwa[Real.exp_neg,Real.exp_log hG,← one_div] at h33)
   calc |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|
       ≤ x^2:=h1
     _=x^3*(1/x):=by field_simp[hG.ne']
     _≤ x^3*(K33/(Real.log x)^33):=by gcongr
     _=K33*x^3/(Real.log x)^33:=by ring
  have h0v:|z2 x-(1/6:ℝ)*x^3| ≤
    |z2 x-(1/6:ℝ)*(x-1)^3| + |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|:=by
   have:=abs_add_le (z2 x-(1/6:ℝ)*(x-1)^3) ((1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3)
   simpa using this
  have h0i:|z2 x-(1/6:ℝ)*(x-1)^3| ≤ ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[hO,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hY)
  have h03:(B1*x^3/(Real.log x)^33)+(B2*x^3/(Real.log x)^33) +(B3*x^3/(Real.log x)^33)+(B4*x^3/(Real.log x)^33) =B_big*x^3/(Real.log x)^33:=(by simp only[B_big];ring);have h1:B1*x^3/(Real.log x)^33 =(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=rfl;have h2:B2*x^3/(Real.log x)^33 =2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=rfl;have h3:B3*x^3/(Real.log x)^33 =C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=rfl;have h4:B4*x^3/(Real.log x)^33 =K33*x^3/(Real.log x)^33:=rfl;linarith only [h0v,h0i,hK,h06,h07,h08,h0h,h03,h1,h2,h3,h4]
 obtain ⟨B_big,hB_big_pos,hbig⟩:=hV;let B_small:ℝ:=(3*(Real.log 4)+1)*((2:ℝ)^11)^33;refine ⟨max B_big B_small,lt_of_lt_of_le hB_big_pos (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxX0:X0≤ x
 ·
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ B_big*x^3/(Real.log x)^33:=hbig x hxX0
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_left B_big B_small) (by positivity))
          (by positivity)
 ·
  push Not at hxX0
  have h04:Real.log x≤(2:ℝ)^11:=by
   have:=lL hG hxX0.le
   simpa[X0] using this
  have h05:0≤ z2 x:=by
   refine Finset.sum_nonneg fun n _=>?_
   have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;positivity
  have h0m:z2 x≤(1/2:ℝ)*x^2*Chebyshev.psi x:=by
   calc z2 x
       ≤ ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*x^2:=by
         refine Finset.sum_le_sum fun n hn=>?_
         have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;have hsq:(x-(n:ℝ))^2≤ x^2:=by nlinarith
         have h0:0≤(1/2:ℝ)*vM n:=by positivity
         exact mL hsq h0
     _=(1/2:ℝ)*x^2 * ∑ n∈Finset.Icc 1 (Nat.floor x),vM n:=by
         rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=>by ring
     _=(1/2:ℝ)*x^2*Chebyshev.psi x:=by congr 1
  have h0p:Chebyshev.psi x≤6*Real.log 4*x:=by
   have h1:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h2:=Chebyshev.theta_le_log4_mul_x hG.le;have h3:Chebyshev.psi x≤ Chebyshev.theta x+2*Real.sqrt x*Real.log x:=(by linarith[(abs_le.mp h1).2]);have hsq:Real.sqrt x*Real.log x≤2*x:=by
    have hl:Real.log x≤2*Real.sqrt x:=by
     have h:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hG);have h0q:Real.log x=2*Real.log (Real.sqrt x):=(by rw[Real.log_sqrt hG.le];ring);linarith
    nlinarith[Real.mul_self_sqrt hG.le,Real.sqrt_nonneg x]
   have h0n:1≤ Real.log 4:=(by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]);nlinarith
  have h09:|z2 x-(1/6:ℝ)*x^3|≤(3*Real.log 4+1)*x^3:=by
   rw[abs_le];constructor
   · nlinarith[h05,Real.log_pos (by norm_num:(1:ℝ)<4)]
   · nlinarith
  have h0r:(Real.log x)^33≤((2:ℝ)^11)^33:=
   pL ho.le h04 33
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ (3*Real.log 4+1)*x^3:=h09
    _=(3*Real.log 4+1)*(Real.log x)^33*x^3/(Real.log x)^33:=by field_simp[ho.ne']
    _≤ B_small*x^3/(Real.log x)^33:=by simp only[B_small];gcongr
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_right B_big B_small) (by positivity))
          (by positivity)
lemma zg {x h:ℝ} (hx:0≤ x) (hh:0< h) :
  h^2*Chebyshev.psi x≤ z2 (x+2*h)-2*z2 (x+h)+z2 x ∧z2 (x+2*h)-2*z2 (x+h)+z2 x≤ h^2*Chebyshev.psi (x+2*h):=by
 let N:ℕ:=Nat.floor (x+2*h);have hV:Nat.floor x≤ N:=Nat.floor_mono (by linarith);have hW:Nat.floor (x+h)≤ N:=Nat.floor_mono (by linarith);have ho:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → z2 y = ∑ n∈Finset.Icc 1 N,vM n *(if (n:ℝ)≤ y then (1/2:ℝ)*(y-(n:ℝ))^2 else 0):=by
  intro y hy hfl;unfold z2;have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[ho (x+2*h) (by linarith) le_rfl,ho (x+h) (by linarith) hW,ho x hx hV,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib];have hG:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → h^2*Chebyshev.psi y = ∑ n∈Finset.Icc 1 N,vM n*(if (n:ℝ)≤ y then h^2 else 0):=by
  intro y hy hfl;unfold Chebyshev.psi;have hX:Finset.Ioc 0 (Nat.floor y)=Finset.Icc 1 (Nat.floor y):=by ext n;simp only[Finset.mem_Ioc,Finset.mem_Icc];omega
  rw[hX,Finset.mul_sum];have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[hG x hx hV,hG (x+2*h) (by linarith) le_rfl];constructor
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
lemma zR
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ C_pnt:ℝ,0< C_pnt∧∀ x:ℝ,2≤ x →
   |Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10:=by
 obtain ⟨B,hB_pos,hpsi2⟩:=zK hZF;have hV:∃ C_psi:ℝ,0< C_psi∧∀ x:ℝ,Real.exp 2≤ x →
   |Chebyshev.psi x-x|≤ C_psi*x/(Real.log x)^11:=by
  let C_psi:ℝ:=1+1000*B;refine ⟨C_psi,by positivity,?_⟩;intro x hx;have hG:0< x:=lt_of_lt_of_le (eP 2) hx;have hO:2≤ Real.log x:=(by have:=lL (eP 2) hx;simpa using this);have ho:0< Real.log x:=by linarith
  have hx2:2≤ x:=by
   have h1:(2:ℝ)≤ Real.exp 2:=by linarith[aE (2:ℝ)]
   exact h1.trans hx
  let h:ℝ:=x/(Real.log x)^11;have h03:0< h:=by positivity
  have h0h:(2:ℝ)^11≤(Real.log x)^11:=
   pL (by norm_num) hO 11
  have h0y:h≤ x/2048:=(by simp only[h];exact dL hG.le (by norm_num) (by linarith[show (2:ℝ)^11=2048 by norm_num]));have hH:∀ a b:ℝ,(1/6:ℝ)*(a+2*b)^3-2*((1/6:ℝ)*(a+b)^3)+(1/6:ℝ)*a^3 =b^2*(a+b):=(by intro a b;ring);have hup:Chebyshev.psi x≤ x+C_psi*x/(Real.log x)^11:=by
   have hd:=(zg hG.le h03).1;have he0:=hpsi2 x hx2;have he1:=hpsi2 (x+h) (by linarith);have he2:=hpsi2 (x+2*h) (by linarith);have h0c:(Real.log x)^33≤(Real.log (x+h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0d:(Real.log x)^33≤(Real.log (x+2*h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0s:x+h≤2*x:=by linarith
   have h0p:x+2*h≤2*x:=by linarith
   have hb0:z2 x-(1/6:ℝ)*x^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 x-(1/6:ℝ)*x^3≤|z2 x-(1/6:ℝ)*x^3|:=le_abs_self _
      _≤ B*x^3/(Real.log x)^33:=he0
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr;linarith
   have hb1 : -((z2 (x+h)-(1/6:ℝ)*(x+h)^3))≤ B*(2*x)^3/(Real.log x)^33:=by
    calc -(z2 (x+h)-(1/6:ℝ)*(x+h)^3)
        ≤ |z2 (x+h)-(1/6:ℝ)*(x+h)^3|:=neg_le_abs _
      _≤ B*(x+h)^3/(Real.log (x+h))^33:=he1
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have hb2:z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3
        ≤ |z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3|:=le_abs_self _
      _≤ B*(x+2*h)^3/(Real.log (x+2*h))^33:=he2
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have h04:h^2*Chebyshev.psi x≤ h^2*(x+h)+4*(B*(2*x)^3/(Real.log x)^33):=(by have hcd:=hH x h;linarith);have h0e:4*(B*(2*x)^3/(Real.log x)^33)=h^2*(32*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h04;have hK:Chebyshev.psi x≤(x+h)+32*B*x/(Real.log x)^11:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 32*B*x/(Real.log x)^11=32*(B*x/(Real.log x)^11) by ring]
  have hlo:x-C_psi*x/(Real.log x)^11≤ Chebyshev.psi x:=by
   let y:ℝ:=x-2*h;have hW:x/2≤ y:=by simp only[y];linarith
   have h0f:2≤ y:=by
    have h4:(4:ℝ)≤ Real.exp 2:=by
     have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
     have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
     rw[hsq];nlinarith
    linarith
   have hX:0< y:=by linarith
   have h0k:(1/2:ℝ)*Real.log x≤ Real.log y:=by
    have h0z:Real.log 2≤(1/2:ℝ)*Real.log x:=by
     have h1a:Real.log 2≤1:=(by rw[Real.log_le_iff_le_exp (by norm_num)];linarith[aE (1:ℝ)]);linarith
    calc (1/2:ℝ)*Real.log x≤ Real.log x-Real.log 2:=by linarith
      _=Real.log (x/2):=(Real.log_div hG.ne' (by norm_num)).symm
      _≤ Real.log y:=lL (by positivity) hW
   have hZ:0< Real.log y:=by linarith
   have h08:x/Real.exp (1/5)≤ y:=by
    have h05:(1:ℝ)/Real.exp (1/5)≤1-1/100:=by
     rw[div_le_iff₀ (eP _)];have h1:(1:ℝ)+1/5≤ Real.exp (1/5):=by linarith[aE ((1:ℝ)/5)]
     linarith
    have h14:x/Real.exp (1/5)≤(1-1/100)*x:=(by rw[div_eq_mul_inv,mul_comm];exact mR (by simpa[one_div] using h05) hG.le);simp only[y];linarith
   have h00:(9/10:ℝ)*Real.log x≤ Real.log y:=by
    have h1:Real.log (x/Real.exp (1/5))=Real.log x-1/5:=(by rw[Real.log_div hG.ne' (eP _).ne',Real.log_exp])
    calc (9/10:ℝ)*Real.log x≤ Real.log x-1/5:=by linarith
      _=Real.log (x/Real.exp (1/5)):=h1.symm
      _≤ Real.log y:=lL (by positivity) h08
   have h0t:((9/10:ℝ)^33)*(Real.log x)^33≤(Real.log y)^33:=(by rw[← mul_pow];exact pL (by positivity) h00 33);have h0q:(1/40:ℝ)≤(9/10:ℝ)^33:=by norm_num
   have hY:∀ z:ℝ,y≤ z→ z≤ x → B*z^3/(Real.log z)^33≤40*B*x^3/(Real.log x)^33:=by
    intro z hzy hzx;have h17:(Real.log y)^33≤(Real.log z)^33:=
     pL hZ.le (lL hX hzy) 33
    have h0u:(1/40:ℝ)*(Real.log x)^33≤(Real.log z)^33:=by
     have:(1/40:ℝ)*(Real.log x)^33≤((9/10:ℝ)^33)*(Real.log x)^33:=by gcongr
     linarith
    have hz0:0≤ z:=hX.le.trans hzy
    calc B*z^3/(Real.log z)^33
        ≤ B*x^3/((1/40:ℝ)*(Real.log x)^33):=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
      _=40*B*x^3/(Real.log x)^33:=by ring
   have hd:=(zg hX.le h03).2;have h0l:y+2*h=x:=by simp only[y];ring
   rw[h0l] at hd;have he0:=(hpsi2 y h0f).trans (hY y le_rfl (by simp only[y];linarith));have he1:=(hpsi2 (y+h) (by linarith)).trans (hY (y+h) (by linarith) (by simp only[y];linarith));have he2:=(hpsi2 x hx2).trans (hY x (by simp only[y];linarith) le_rfl);have hb0 : -(z2 y-(1/6:ℝ)*y^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he0
   have hb1:z2 (y+h)-(1/6:ℝ)*(y+h)^3≤40*B*x^3/(Real.log x)^33:=
    (le_abs_self _).trans he1
   have hb2 : -(z2 x-(1/6:ℝ)*x^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he2
   have hcd:=hH y h;rw[h0l] at hcd;have h06:h^2*(y+h)-4*(40*B*x^3/(Real.log x)^33) ≤ h^2*Chebyshev.psi x:=by linarith
   have h0e:4*(40*B*x^3/(Real.log x)^33)=h^2*(160*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h06;have hK:(y+h)-160*B*x/(Real.log x)^11≤ Chebyshev.psi x:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   have hyh:y+h=x-h:=by simp only[y];ring
   rw[hyh] at hK;simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 160*B*x/(Real.log x)^11=160*(B*x/(Real.log x)^11) by ring]
  rw[abs_le];exact ⟨by linarith,by linarith⟩
 obtain ⟨C_psi,hC_psi_pos,hpsi_big⟩:=hV;let K22:ℝ:=((22:ℕ).factorial:ℝ);let C_theta_big:ℝ:=C_psi+2*(2^22*K22);let C_theta_small:ℝ:=(Real.log 4+1)*2^10;refine ⟨max C_theta_big C_theta_small,lt_of_lt_of_le (by positivity:0< C_theta_big) (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxe2:Real.exp 2≤ x
 ·
  have hO:2≤ Real.log x:=by
   have:=lL (eP 2) hxe2;simpa using this
  have hp:=hpsi_big x hxe2;have h18:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h0b:2*Real.sqrt x*Real.log x ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
   have h22:=qU (show 0<(1/2:ℝ)*Real.log x by positivity) 22;have h09:Real.exp (-((1/2:ℝ)*Real.log x))=Real.sqrt x/x:=by
    have h0m:(0:ℝ)< x^((1/2:ℝ)):=Real.rpow_pos_of_pos hG _;have h07:x^((1/2:ℝ))*x^((1/2:ℝ))=x:=(by rw[← Real.rpow_add hG];norm_num);have h0a:x^((1/2:ℝ))/x=(x^((1/2:ℝ)))⁻¹:=(by field_simp[hG.ne',h0m.ne'];rw[sq];exact h07);rw[Real.sqrt_eq_rpow,show -((1/2:ℝ)*Real.log x)=Real.log x*(-(1/2:ℝ)) by ring,← Real.rpow_def_of_pos hG,Real.rpow_neg hG.le,h0a]
   rw[h09] at h22;have h0g:((1/2:ℝ)*Real.log x)^22=(Real.log x)^22/2^22:=by ring
   rw[h0g] at h22;have h0v:Real.sqrt x/x≤2^22*K22/(Real.log x)^22:=by
    calc Real.sqrt x/x≤ K22/((Real.log x)^22/2^22):=h22
      _=2^22*K22/(Real.log x)^22:=by ring
   have h1b:=mR h0v (show 0≤2*x*Real.log x by positivity);have h1c:Real.sqrt x/x*(2*x*Real.log x)=2*Real.sqrt x*Real.log x:=(by field_simp[hG.ne']);have h1d:2^22*K22/(Real.log x)^22*(2*x*Real.log x) ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
    have h1:2^22*K22/(Real.log x)^22*(2*x*Real.log x) =2*(2^22*K22)*x/(Real.log x)^21:=by
     have h0w:(Real.log x)^22=(Real.log x)^21*Real.log x:=by ring
     rw[h0w];field_simp[ho.ne']
    rw[h1];have h0n:(Real.log x)^10≤(Real.log x)^21:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0n
   linarith
  have h0r:C_psi*x/(Real.log x)^11≤ C_psi*x/(Real.log x)^10:=(by have h0o:(Real.log x)^10≤(Real.log x)^11:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0o);have h1e:|Chebyshev.theta x-x|≤|Chebyshev.psi x-x| + |Chebyshev.psi x-Chebyshev.theta x|:=by
   have h1:Chebyshev.theta x-x=(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x):=by ring
   rw[h1];exact abs_sub _ _
  calc |Chebyshev.theta x-x|
      ≤ C_psi*x/(Real.log x)^10+2*(2^22*K22)*x/(Real.log x)^10:=by linarith
    _=C_theta_big*x/(Real.log x)^10:=by simp only[C_theta_big];ring
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_left _ _
 ·
  push Not at hxe2
  have h02:Real.log x≤2:=(by have:=lL hG hxe2.le;simpa using this);have h0i:0≤ Chebyshev.theta x:=Chebyshev.theta_nonneg x;have h0j:Chebyshev.theta x≤ Real.log 4*x:=Chebyshev.theta_le_log4_mul_x hG.le;have h0x:|Chebyshev.theta x-x|≤(Real.log 4+1)*x:=by
   rw[abs_le];constructor
   · nlinarith[Real.log_pos (by norm_num:(1:ℝ)<4)]
   · linarith
  have h1f:(Real.log x)^10≤2^10:=pL ho.le h02 10
  calc |Chebyshev.theta x-x|
      ≤ (Real.log 4+1)*x:=h0x
    _=(Real.log 4+1)*(Real.log x)^10*x/(Real.log x)^10:=by field_simp[ho.ne']
    _≤ C_theta_small*x/(Real.log x)^10:=by simp only[C_theta_small];gcongr
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_right _ _
end P2
end Erdos1100H1Proof
end Erdos1100Kit


namespace HLMobius

open Complex Real MeasureTheory Filter Topology Set Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

noncomputable def invZeta (s : ℂ) : ℂ :=
  (s - 1) / riemannZeta₁ s

lemma invZeta_eq_inv_riemannZeta {s : ℂ} (hs1 : s ≠ 1) :
    invZeta s = (riemannZeta s)⁻¹ := by
  rw [invZeta, riemannZeta_eq_inv_sub_mul hs1, mul_inv, inv_inv, div_eq_mul_inv]

lemma invZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    invZeta s = LSeries (fun n => (μ n : ℂ)) s := by
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs; exact lt_irrefl 1 hs
  rw [invZeta_eq_inv_riemannZeta hs1]
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta : LSeries (fun n : ℕ => if n = 0 then (0 : ℂ) else 1) s = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]
    unfold LSeries
    congr 1; ext n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn]
  have heq : riemannZeta s * LSeries (fun n => (μ n : ℂ)) s = 1 := by
    rw [← hzeta]
    simpa [ArithmeticFunction.zeta_apply] using hmul
  exact (eq_inv_of_mul_eq_one_right heq).symm

lemma invZeta_differentiableAt {s : ℂ} (hζ : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ invZeta s := by
  unfold invZeta
  exact (differentiableAt_id.sub (differentiableAt_const _)).div
    (differentiable_riemannZeta₁.differentiableAt) hζ

lemma norm_invZeta_le_riemannZeta_re {s : ℂ} (hs : 1 < s.re) :
    ‖invZeta s‖ ≤ (riemannZeta (s.re : ℂ)).re := by
  rw [invZeta_eq_LSeries hs]
  have hs_re : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum_mu : LSeriesSummable (fun n => (μ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hsum_one : LSeriesSummable 1 (s.re : ℂ) :=
    LSeriesSummable_one_iff.mpr hs_re
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun k => (μ k : ℂ)) s n‖ ≤
      (LSeries.term 1 (s.re : ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Pi.one_apply]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmu_le : ‖(μ n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        by_cases hsf : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
          simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      have hcpow : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hrhs : ((1 : ℂ) / (n : ℂ) ^ ((s.re : ℝ) : ℂ)).re = (n : ℝ) ^ (-s.re) := by
        rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hn_pos.le, Complex.ofReal_re]
      rw [hcpow, hrhs, Real.rpow_neg hn_pos.le, ← one_div]
      exact div_le_div_of_nonneg_right hmu_le (Real.rpow_nonneg hn_pos.le _)
  calc ‖LSeries (fun n => (μ n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (μ k : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsum_mu.norm
    _ ≤ ∑' n : ℕ, (LSeries.term 1 (s.re : ℂ) n).re :=
        Summable.tsum_le_tsum hterm hsum_mu.norm (Complex.reCLM.summable hsum_one)
    _ = (LSeries 1 (s.re : ℂ)).re := by
        rw [LSeries, Complex.re_tsum hsum_one]
    _ = (riemannZeta (s.re : ℂ)).re := by rw [LSeries_one_eq_riemannZeta hs_re]

lemma norm_invZeta_le_six_div {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    ‖invZeta s‖ ≤ 6 / (s.re - 1) := by
  refine (norm_invZeta_le_riemannZeta_re hs).trans ?_
  have hle := Complex.re_le_norm (riemannZeta (s.re : ℂ))
  have hx0 : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hjR := Erdos1100H1Proof.jR hx0 hx1
  have heq : (1 : ℂ) + ((s.re - 1 : ℝ) : ℂ) = (s.re : ℂ) := by push_cast; ring
  rw [heq] at hjR
  exact hle.trans hjR

lemma invZeta_strip_large_im {s : ℂ} (ht : 4 ≤ |s.im|)
    (hre_lo : 1 - 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9) ≤ s.re)
    (hre_hi : s.re ≤ 1 + 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9)) :
    riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ 30 * (10 : ℝ) ^ 15 * (Real.log (|s.im| + 4)) ^ 7 := by
  let L : ℝ := Real.log (|s.im| + 4)
  have h0i : 2 < L :=
    Erdos1100H1Proof.zB.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hH : 0 < L := by linarith
  let K : ℝ := (10 : ℝ) ^ 5
  have h02 : K ^ 4 = (10 : ℝ) ^ 20 := by simp only [K]; norm_num
  let x : ℝ := 1 / (K ^ 4 * L ^ 9)
  have hV : 0 < x := by positivity
  have h06 : x ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hL9 : (1 : ℝ) ≤ L ^ 9 := one_le_pow₀ (by linarith)
    have hK4 : (1 : ℝ) ≤ K ^ 4 := by simp only [K]; norm_num
    nlinarith
  have ho : x ≤ 1 / (2 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ (by linarith)
    have hK4 : (2 : ℝ) ≤ K ^ 4 := by simp only [K]; norm_num
    have h1 : 2 * L ≤ K ^ 4 * L * L ^ 8 := by nlinarith
    linarith [show K ^ 4 * L * L ^ 8 = K ^ 4 * L ^ 9 by ring]
  have hO : x = 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9) := by simp only [x, L, h02]
  let s1 : ℂ := 1 + (x : ℂ) + I * (s.im : ℂ)
  let s2 : ℂ := 1 + (x : ℂ) + 2 * I * (s.im : ℂ)
  have h0a := Erdos1100H1Proof.jh hV s.im
  have hζ0 : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 6 / x := Erdos1100H1Proof.jR hV h06
  have hζ2 : ‖riemannZeta s2‖ ≤ 120 * L := by
    have hK : |s2.im| = 2 * |s.im| := by simp [s2, abs_mul]
    have hW : s2.re = 1 + x := by simp [s2]
    have h0m : Real.log (2 * |s.im| + 3) ≤ 2 * L := by
      have hsq : 2 * |s.im| + 3 ≤ (|s.im| + 4) ^ 2 := by nlinarith
      calc Real.log (2 * |s.im| + 3)
          ≤ Real.log ((|s.im| + 4) ^ 2) := Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (|s.im| + 4) := by rw [Real.log_pow]; ring
    have hb := Erdos1100H1Proof.jm (s := s2) (by rw [hK]; linarith)
      (by
        rw [hW]
        have h0o : 0 < Real.log (|s2.im| + 3) := by
          rw [hK]
          exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2)
            (Erdos1100H1Proof.qK.trans (Real.log_le_log (by norm_num) (by linarith)))
        have : 0 ≤ 1 / Real.log (|s2.im| + 3) := by positivity
        linarith)
      (by rw [hW]; linarith)
    rw [hK] at hb; linarith
  let m : ℝ := 1 / (30 * K ^ 3 * L ^ 7)
  have h07 : 0 < m := by positivity
  have hζ1_ge : 2 * m ≤ ‖riemannZeta s1‖ := by
    have h0b : (2 * m) ^ 4 ≤ ‖riemannZeta s1‖ ^ 4 := by
      have hX : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6 / x) ^ 3 * (120 * L) := by gcongr
      have h09 : 0 < (6 / x) ^ 3 * (120 * L) := by positivity
      have h0j : 1 ≤ (6 / x) ^ 3 * (120 * L) * ‖riemannZeta s1‖ ^ 4 := by
        have h1 : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =
            (‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4 := by ring
        rw [h1] at h0a
        exact h0a.trans (mul_le_mul_of_nonneg_right hX (by positivity))
      have h0c : (2 * m) ^ 4 * ((6 / x) ^ 3 * (120 * L)) ≤ 1 := by
        simp only [m, x]; have hK0 : K ≠ 0 := by simp only [K]; norm_num
        field_simp [hK0, hH.ne']; norm_num
      have h2 : (2 * m) ^ 4 * ((6 / x) ^ 3 * (120 * L)) ≤ ((6 / x) ^ 3 * (120 * L)) * ‖riemannZeta s1‖ ^ 4 :=
        h0c.trans h0j
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _) h0b
  have h0p : ‖riemannZeta s1 - riemannZeta s‖ ≤ m := by
    let g : ℝ → ℂ := fun u => riemannZeta ((u : ℂ) + I * (s.im : ℂ))
    have h0d : s = (s.re : ℂ) + I * (s.im : ℂ) := by apply Complex.ext <;> simp
    have h08 : s1 = ((1 + x : ℝ) : ℂ) + I * (s.im : ℂ) := by simp [s1]
    have hG : s.re ≤ 1 + x := by rw [hO]; exact hre_hi
    have h03 : 1 - x ≤ s.re := by rw [hO]; exact hre_lo
    have h04 : ∀ u ∈ Set.Icc s.re (1 + x),
        HasDerivAt g (deriv riemannZeta ((u : ℂ) + I * (s.im : ℂ))) u := by
      intro u _
      have h0k : (u : ℂ) + I * (s.im : ℂ) ≠ 1 := by
        intro h; have h0l : s.im = 0 := by have := congr_arg Complex.im h; simpa using this
        rw [h0l, abs_zero] at ht; linarith
      have h1 : HasDerivAt riemannZeta (deriv riemannZeta ((u : ℂ) + I * (s.im : ℂ)))
          ((u : ℂ) + I * (s.im : ℂ)) := (differentiableAt_riemannZeta h0k).hasDerivAt
      exact (h1.comp_add_const (u : ℂ) (I * (s.im : ℂ))).comp_ofReal
    have hY : ∀ u ∈ Set.Icc s.re (1 + x), ‖deriv riemannZeta ((u : ℂ) + I * (s.im : ℂ))‖ ≤ 120 * L ^ 2 := by
      intro u hu
      have hZ : ((u : ℂ) + I * (s.im : ℂ)).im = s.im := by simp
      have h05 : ((u : ℂ) + I * (s.im : ℂ)).re = u := by simp
      have hb := Erdos1100H1Proof.z7 (s := (u : ℂ) + I * (s.im : ℂ))
        (by rw [hZ]; exact ht) (by rw [hZ, h05]; linarith [hu.1, ho])
        (by
          rw [h05]
          have : x ≤ 1 / 2 := ho.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
          linarith [hu.2])
      rwa [hZ] at hb
    have h0f : ‖g (1 + x) - g s.re‖ ≤ (120 * L ^ 2) * ‖(1 + x) - s.re‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (h04 u hu).hasDerivWithinAt) hY (convex_Icc s.re (1 + x))
        ⟨le_rfl, hG⟩ ⟨hG, le_rfl⟩
    have h0g : g (1 + x) - g s.re = riemannZeta s1 - riemannZeta s := by simp only [g, ← h08, ← h0d]
    rw [h0g] at h0f
    have h0n : ‖(1 + x) - s.re‖ ≤ 2 * x := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have h0h : (120 * L ^ 2) * (2 * x) ≤ m := by simp only [x, m, K]; field_simp [hH.ne']; norm_num
    calc ‖riemannZeta s1 - riemannZeta s‖
        ≤ (120 * L ^ 2) * ‖(1 + x) - s.re‖ := h0f
      _ ≤ (120 * L ^ 2) * (2 * x) := by gcongr
      _ ≤ m := h0h
  have hζs_ge : m ≤ ‖riemannZeta s‖ := by
    have h1 := norm_sub_norm_le (riemannZeta s1) (riemannZeta s); linarith
  have hζs_ne : riemannZeta s ≠ 0 := by
    intro h; rw [h, norm_zero] at hζs_ge; linarith
  refine ⟨hζs_ne, ?_⟩
  rw [norm_inv]
  calc ‖riemannZeta s‖⁻¹ ≤ m⁻¹ := inv_anti₀ h07 hζs_ge
    _ = 30 * K ^ 3 * L ^ 7 := by simp only [m, one_div, inv_inv]
    _ = 30 * (10 : ℝ) ^ 15 * L ^ 7 := by simp only [K]; ring

lemma invZeta_zero_free :
    ∃ (c_zf C_inv : ℝ), 0 < c_zf ∧ c_zf ≤ 1 / 4 ∧ 0 < C_inv ∧
      ∀ (T : ℝ), 4 ≤ T → ∀ s : ℂ, 1 - c_zf / (Real.log T) ^ 9 ≤ s.re →
        s.re ≤ 2 → |s.im| ≤ T → riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C_inv * (Real.log T) ^ 9 := by
  let K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-4 : ℝ) 4
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let U : Set ℂ := {s : ℂ | riemannZeta₁ s ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hKU : K ⊆ U := fun s hs => Erdos1100H1Proof.qA hs.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hKU
  let δ₀ : ℝ := min (r / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_pos) (by norm_num)
  let R : Set ℂ := Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4 : ℝ) 4
  have hR_cpt : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRU : R ⊆ U := by
    intro s hs; apply hr_sub; rw [Metric.mem_thickening_iff]
    let w : ℂ := ((max 1 s.re : ℝ) : ℂ) + I * (s.im : ℂ)
    have hw_re : w.re = max 1 s.re := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · change w.re ∈ Set.Icc 1 2; rw [hw_re]; exact ⟨le_max_left _ _, max_le (by norm_num) hs.1.2⟩
    · change w.im ∈ Set.Icc (-4) 4; rw [hw_im]; exact hs.2
    · rw [dist_eq_norm]
      have hsw : s - w = ((s.re - max 1 s.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [w]
      rw [hsw, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |s.re - max 1 s.re| ≤ δ₀ := by
        rcases le_total 1 s.re with h | h
        · rw [max_eq_right h, sub_self, abs_zero]; exact hδ₀_pos.le
        · rw [max_eq_left h, abs_of_nonpos (by linarith)]; linarith [hs.1.1]
      have h2 : δ₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      linarith
  have hcont : ContinuousOn (fun s => ‖invZeta s‖) R := by
    refine ContinuousOn.norm (fun s hs => (invZeta_differentiableAt (hRU hs)).continuousAt.continuousWithinAt)
  obtain ⟨C_loc0, hCloc0⟩ := hR_cpt.exists_bound_of_continuousOn hcont
  let C_loc : ℝ := max C_loc0 1
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hloc : ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4 →
      riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C_loc := by
    intro s h1 h2 h3
    have hsR : s ∈ R := ⟨⟨h1, h2⟩, abs_le.mp h3⟩
    refine ⟨hRU hsR, ?_⟩
    have := hCloc0 s hsR
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_ge1 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  let c_zf : ℝ := min (1 / (512 * (10 : ℝ) ^ 20)) (min (1 / 4) (δ₀ * (Real.log 4) ^ 9))
  have hc_pos : 0 < c_zf := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hc_le : c_zf ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  let C_inv : ℝ := max C_loc (512 * (30 * (10 : ℝ) ^ 15 + 6 * (10 : ℝ) ^ 20))
  have hCinv_pos : 0 < C_inv := lt_of_lt_of_le hCloc_pos (le_max_left _ _)
  refine ⟨c_zf, C_inv, hc_pos, hc_le, hCinv_pos, ?_⟩
  intro T hT s hre_lo hre_hi him_le
  have hlogT_ge1 : 1 ≤ Real.log T := hlog4_ge1.trans (Real.log_le_log (by norm_num) hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT9_ge1 : 1 ≤ (Real.log T) ^ 9 := one_le_pow₀ hlogT_ge1
  by_cases him4 : |s.im| ≤ 4
  · have hW : 1 - δ₀ ≤ s.re := by
      have hcz : c_zf ≤ δ₀ * (Real.log 4) ^ 9 := (min_le_right _ _).trans (min_le_right _ _)
      have hpow : (Real.log 4) ^ 9 ≤ (Real.log T) ^ 9 := pow_le_pow_left₀ hlog4_pos.le (Real.log_le_log (by norm_num) hT) 9
      have : c_zf / (Real.log T) ^ 9 ≤ δ₀ := by
        rw [div_le_iff₀ (by positivity)]
        calc c_zf ≤ δ₀ * (Real.log 4) ^ 9 := hcz
          _ ≤ δ₀ * (Real.log T) ^ 9 := by gcongr
      linarith
    obtain ⟨hne, hb⟩ := hloc s hW hre_hi him4
    refine ⟨hne, ?_⟩
    calc ‖invZeta s‖ ≤ C_loc := hb
      _ ≤ C_inv := le_max_left _ _
      _ ≤ C_inv * (Real.log T) ^ 9 := le_mul_of_one_le_right hCinv_pos.le hlogT9_ge1
  · push Not at him4
    have hs1 : s ≠ 1 := by
      intro h; rw [h, one_im, abs_zero] at him4; linarith
    have hL_le : Real.log (|s.im| + 4) ≤ 2 * Real.log T := by
      have hle2 : |s.im| + 4 ≤ T ^ 2 := by nlinarith
      calc Real.log (|s.im| + 4) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hle2
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    have hL_ge2 : 2 < Real.log (|s.im| + 4) :=
      Erdos1100H1Proof.zB.trans_le (Real.log_le_log (by norm_num) (by linarith))
    have hL9 : (Real.log (|s.im| + 4)) ^ 9 ≤ 512 * (Real.log T) ^ 9 := by
      calc (Real.log (|s.im| + 4)) ^ 9 ≤ (2 * Real.log T) ^ 9 :=
            pow_le_pow_left₀ (by linarith) hL_le 9
        _ = 512 * (Real.log T) ^ 9 := by ring
    let δ : ℝ := 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9)
    have hδ_ge : c_zf / (Real.log T) ^ 9 ≤ δ := by
      have hcz : c_zf ≤ 1 / (512 * (10 : ℝ) ^ 20) := min_le_left _ _
      have hden : (10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9 ≤ 512 * (10 : ℝ) ^ 20 * (Real.log T) ^ 9 := by
        nlinarith
      calc c_zf / (Real.log T) ^ 9
          ≤ (1 / (512 * (10 : ℝ) ^ 20)) / (Real.log T) ^ 9 :=
            div_le_div_of_nonneg_right hcz (by positivity)
        _ = 1 / (512 * (10 : ℝ) ^ 20 * (Real.log T) ^ 9) := by ring
        _ ≤ 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9) :=
            one_div_le_one_div_of_le (by positivity) hden
    by_cases hre_mid : s.re ≤ 1 + δ
    · have hlo_strip : 1 - 1 / ((10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9) ≤ s.re := by
        dsimp only [δ] at hδ_ge; linarith
      obtain ⟨hζne, hinv_bd⟩ := invZeta_strip_large_im him4.le hlo_strip hre_mid
      have hζ1ne : riemannZeta₁ s ≠ 0 := by
        intro h0; rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero] at hζne; exact hζne rfl
      refine ⟨hζ1ne, ?_⟩
      rw [invZeta_eq_inv_riemannZeta hs1]
      have hL7_le9 : (Real.log (|s.im| + 4)) ^ 7 ≤ (Real.log (|s.im| + 4)) ^ 9 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      calc ‖(riemannZeta s)⁻¹‖
          ≤ 30 * (10 : ℝ) ^ 15 * (Real.log (|s.im| + 4)) ^ 7 := hinv_bd
        _ ≤ 30 * (10 : ℝ) ^ 15 * (Real.log (|s.im| + 4)) ^ 9 := by gcongr
        _ ≤ 30 * (10 : ℝ) ^ 15 * (512 * (Real.log T) ^ 9) := by gcongr
        _ ≤ (512 * (30 * (10 : ℝ) ^ 15 + 6 * (10 : ℝ) ^ 20)) * (Real.log T) ^ 9 := by nlinarith
        _ ≤ C_inv * (Real.log T) ^ 9 := by gcongr; exact le_max_right _ _
    · push Not at hre_mid
      have hδ_pos : 0 < δ := by positivity
      have hre1 : 1 < s.re := by linarith
      have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1.le
      have hζ1ne : riemannZeta₁ s ≠ 0 := by
        intro h0; rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero] at hζne; exact hζne rfl
      refine ⟨hζ1ne, ?_⟩
      have hbd := norm_invZeta_le_six_div hre1 hre_hi
      have hδ_lt : δ < s.re - 1 := by linarith
      calc ‖invZeta s‖ ≤ 6 / (s.re - 1) := hbd
        _ ≤ 6 / δ := div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_lt.le
        _ = 6 * (10 : ℝ) ^ 20 * (Real.log (|s.im| + 4)) ^ 9 := by simp only [δ]; field_simp
        _ ≤ 6 * (10 : ℝ) ^ 20 * (512 * (Real.log T) ^ 9) := by gcongr
        _ ≤ (512 * (30 * (10 : ℝ) ^ 15 + 6 * (10 : ℝ) ^ 20)) * (Real.log T) ^ 9 := by nlinarith
        _ ≤ C_inv * (Real.log T) ^ 9 := by gcongr; exact le_max_right _ _

noncomputable def M2 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (μ n : ℝ) * (x - (n : ℝ)) ^ 2

noncomputable def invZetaKernel (x : ℝ) (s : ℂ) : ℂ :=
  invZeta s * (x : ℂ) ^ (s + 2) / (s * (s + 1) * (s + 2))

lemma M2_perron {c x : ℝ} (hc : 1 < c) (hx : 1 ≤ x) :
    ((M2 x : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, invZetaKernel x ((c : ℂ) + (t : ℂ) * I) := by
  have hc0 : 0 < c := by linarith
  have hG : 0 < x := by linarith
  let K : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 2) / (s * (s + 1) * (s + 2))
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term (fun k => (μ k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n * K ((c : ℂ) + (t : ℂ) * I)
  have hO : Integrable (fun t : ℝ => ‖K ((c : ℂ) + (t : ℂ) * I)‖) := by
    have hK_eq : ∀ t : ℝ, ‖K ((c : ℂ) + (t : ℂ) * I)‖ =
        x ^ (c + 2) * ‖(((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))⁻¹‖ := by
      intro t
      simp only [K, norm_div, norm_inv]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hG, show ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 by simp,
        div_eq_mul_inv]
      congr 2
      ring
    simp_rw [hK_eq]
    exact (Erdos1100H1Proof.qC hc0).norm.const_mul _
  have hX : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hcont : Continuous (F n) := by
      unfold F
      have h1 : Continuous (fun t : ℝ => LSeries.term (fun k => (μ k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n) := by
        by_cases hn : n = 0
        · simp [LSeries.term, hn]; exact continuous_const
        · simp only [LSeries.term, hn, ↓reduceIte]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          refine continuous_const.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp [hn_pos]))) ?_
          intro t
          exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
      have h2 : Continuous (fun t : ℝ => K ((c : ℂ) + (t : ℂ) * I)) := by
        simp only [K]
        refine (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp [hG]))).div (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
        · intro h; have := congr_arg Complex.re h; simp at this; linarith
      exact h1.mul h2
    exact hcont.aestronglyMeasurable
  have ho : ∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ≠ ⊤ := by
    let M : ℝ := ∫ t : ℝ, ‖K ((c : ℂ) + (t : ℂ) * I)‖
    have h0a : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    have h02 : ∀ n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ = ENNReal.ofReal (‖LSeries.term (fun k => (μ k : ℂ)) (c : ℂ) n‖ * M) := by
      intro n
      have h07 : ∀ t : ℝ, ‖F n t‖ = ‖LSeries.term (fun k => (μ k : ℂ)) (c : ℂ) n‖ * ‖K ((c : ℂ) + (t : ℂ) * I)‖ := by
        intro t; simp only [F, norm_mul]; congr 1
        by_cases hn : n = 0
        · simp [LSeries.term, hn]
        · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
          have h05 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h05,
            Complex.norm_cpow_eq_rpow_re_of_pos h05]; simp
      simp_rw [← ofReal_norm, h07]
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      have h1 : ∀ t : ℝ, ENNReal.ofReal (‖LSeries.term (fun k => (μ k : ℂ)) (c : ℂ) n‖ * ‖K ((c : ℂ) + (t : ℂ) * I)‖) =
          ENNReal.ofReal ‖LSeries.term (fun k => (μ k : ℂ)) (c : ℂ) n‖ * ENNReal.ofReal ‖K ((c : ℂ) + (t : ℂ) * I)‖ :=
        fun t => ENNReal.ofReal_mul (norm_nonneg _)
      simp_rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _ => norm_nonneg _)]
    simp_rw [h02]
    have h0b : Summable (fun n : ℕ => ‖LSeries.term (fun k => (μ k : ℂ)) (c : ℂ) n‖ * M) :=
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hc)).norm.mul_right M
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (norm_nonneg _) h0a) h0b]
    exact ENNReal.ofReal_ne_top
  have hY := integral_tsum hX ho
  have hV : ∀ n : ℕ, (2 * π : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if 1 ≤ n ∧ (n : ℝ) ≤ x then (((1 / 2 : ℝ) * (μ n : ℝ) * (x - (n : ℝ)) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [F, LSeries.term, hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h08 : ∀ t : ℝ, F n t = (μ n : ℂ) *
          ((x : ℂ) ^ ((c : ℂ) + 2 + (t : ℂ) * I) * (n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
        intro t; simp only [F, LSeries.term, hn, ↓reduceIte, K, Complex.cpow_neg]
        have h1 : (c : ℂ) + (t : ℂ) * I + 2 = (c : ℂ) + 2 + (t : ℂ) * I := by ring
        have h2 : (c : ℂ) + (t : ℂ) * I + 1 = (c : ℂ) + 1 + (t : ℂ) * I := by ring
        rw [h1, h2]; ring
      simp_rw [h08]
      rw [integral_const_mul, ← mul_assoc, mul_comm (2 * π : ℂ)⁻¹ _, mul_assoc, Erdos1100H1Proof.jU hc0 hG hn1]
      by_cases hnx : (n : ℝ) ≤ x
      · simp only [hn1, hnx, and_self, ↓reduceIte]; push_cast; ring
      · simp [hnx]
  have hK_tsum : (fun t : ℝ => ∑' n : ℕ, F n t) =
      fun t : ℝ => invZetaKernel x ((c : ℂ) + (t : ℂ) * I) := by
    ext t
    simp only [F, tsum_mul_right, invZetaKernel, K]
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
    rw [invZeta_eq_LSeries hre, LSeries, mul_div_assoc]
  rw [← hK_tsum, hY, ← tsum_mul_left]
  simp_rw [hV]
  rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
  · simp only [M2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2
    simp [hn1, hnx]
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    by_cases hn1 : 1 ≤ n
    · have hgt : Nat.floor x < n := hn.resolve_left (not_lt.mpr hn1)
      have h0c : x < (n : ℝ) := (Nat.floor_lt hG.le).mp hgt
      simp [not_le.mpr h0c]
    · simp [hn1]

lemma M2_contour_bound
    {c_zf C_inv : ℝ} (hc_pos : 0 < c_zf) (hc_le : c_zf ≤ 1 / 4) (hC_pos : 0 < C_inv)
    (hzf : ∀ (T : ℝ), 4 ≤ T → ∀ s : ℂ, 1 - c_zf / (Real.log T) ^ 9 ≤ s.re →
      s.re ≤ 2 → |s.im| ≤ T → riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C_inv * (Real.log T) ^ 9)
    {x : ℝ} (hxX0 : Real.exp ((2 : ℝ) ^ 11) ≤ x) :
    let u : ℝ := (Real.log x) ^ ((1 : ℝ) / 11)
    let T : ℝ := Real.exp u
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ t : ℝ, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (6 * Real.log x) * Real.exp 1 * x ^ 3 / T ^ 2 +
      2 * (C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3) +
      C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) * (4 * π / 3) := by
  let X0 : ℝ := Real.exp ((2 : ℝ) ^ 11)
  have h0i : 2 ≤ X0 := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
    have h2 : (2 : ℝ) ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hx2 : 2 ≤ x := h0i.trans hxX0
  have hx1 : 1 ≤ x := by linarith
  have hK : 0 < x := by linarith
  have h09 : (2 : ℝ) ^ 11 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxX0
    simpa [X0] using this
  have hH : 0 < Real.log x := by linarith
  intro u T c
  have h0j : 2 ≤ u := by
    have h1 : (2 : ℝ) = ((2 : ℝ) ^ 11) ^ ((1 : ℝ) / 11) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) h09 (by positivity)
  have h0k : 0 < u := by linarith
  have h0x : u ^ (11 : ℕ) = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]; norm_num
  have h0l : 4 ≤ T := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; congr 1; norm_num
      rw [hsq]; nlinarith
    exact h2.trans (Real.exp_le_exp.mpr h0j)
  have ho : 0 < T := by linarith
  have h0h : Real.log T = u := Real.log_exp u
  have h0a : 1 < c := by simp only [c]; linarith [div_pos one_pos hH]
  have h0b : c ≤ 2 := by
    simp only [c]
    have : 1 / Real.log x ≤ 1 := by rw [div_le_one hH]; linarith
    linarith
  let σ₁ : ℝ := 1 - c_zf / u ^ 9
  have hσ1_ge : 3 / 4 ≤ σ₁ := by
    simp only [σ₁]
    have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ (by linarith)
    have h1g : c_zf / u ^ 9 ≤ 1 / 4 := by
      calc c_zf / u ^ 9 ≤ c_zf / 1 := div_le_div_of_nonneg_left hc_pos.le one_pos hu9
        _ = c_zf := div_one _
        _ ≤ 1 / 4 := hc_le
    linarith
  have hσ1_lt_c : σ₁ < c := by
    have : 0 < c_zf / u ^ 9 := by positivity
    linarith
  have hW : ∀ s ∈ Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T, riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C_inv * u ^ 9 := by
    intro s hs
    rw [Set.uIcc_of_le hσ1_lt_c.le, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    have h := hzf T h0l s (by rw [h0h]; exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2)
    rwa [h0h] at h
  have hX : DifferentiableOn ℂ (invZetaKernel x) (Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T) := by
    intro s hs
    have h0e : 0 < s.re := by rw [Set.uIcc_of_le hσ1_lt_c.le] at hs; linarith [hs.1.1]
    have h0y : s ≠ 0 := by intro h; rw [h, zero_re] at h0e; linarith
    have h0z : s + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h14 : s + 2 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hd1 : DifferentiableAt ℂ invZeta s := invZeta_differentiableAt (hW s hs).1
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 2)) s :=
      (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _)) (Or.inl (by simp [hK]))
    have hd3 : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2)) s := by fun_prop
    exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0 : ℂ := (σ₁ : ℂ) + (-T : ℝ) * I
  let w0 : ℂ := (c : ℂ) + (T : ℝ) * I
  have h03 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (invZetaKernel x) z0 w0
    (by simpa [z0, w0] using hX)
  simp only [z0, w0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
    add_im, mul_im, mul_one, zero_add, smul_eq_mul] at h03
  have h0s : ∫ y : ℝ in (-T)..T, invZetaKernel x ((c : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ in (-T)..T, invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)) +
      I * ((∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
           (∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + (T : ℂ) * I))) := by
    have h1 := congr_arg (fun a : ℂ => -I * a) h03
    simp only [mul_zero, mul_sub, mul_add, neg_mul, ← mul_assoc, Complex.I_mul_I] at h1
    linear_combination h1
  have hO : ∀ t : ℝ, ‖invZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤ 6 * Real.log x := by
    intro t
    have hre1 : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [h0a]
    have hre2 : ((c : ℂ) + (t : ℂ) * I).re ≤ 2 := by simp [h0b]
    have hb := norm_invZeta_le_six_div hre1 hre2
    have hsub : ((c : ℂ) + (t : ℂ) * I).re - 1 = 1 / Real.log x := by simp [c]
    rw [hsub] at hb
    simpa [div_div_eq_mul_div] using hb
  have hG : Integrable (fun t : ℝ => invZetaKernel x ((c : ℂ) + (t : ℂ) * I)) := by
    let Mline : ℝ := (6 * Real.log x) * x ^ (c + 2)
    refine ((Erdos1100H1Proof.qC (by linarith : 0 < c)).norm.const_mul Mline).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · have h0t : Continuous (fun t : ℝ => invZetaKernel x ((c : ℂ) + (t : ℂ) * I)) := by
        unfold invZetaKernel
        have h1 : Continuous (fun t : ℝ => invZeta ((c : ℂ) + (t : ℂ) * I)) := by
          rw [continuous_iff_continuousAt]; intro t
          have h1c : 1 ≤ ((c : ℂ) + (t : ℂ) * I).re := by simp; linarith
          have hne : riemannZeta₁ ((c : ℂ) + (t : ℂ) * I) ≠ 0 := Erdos1100H1Proof.qA h1c
          have h0o : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
          exact (invZeta_differentiableAt hne).continuousAt.comp
            (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * I) h0o.continuousAt
        have h2 : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) :=
          Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp [hK]))
        refine (h1.mul h2).div (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
        · intro h; have := congr_arg Complex.re h; simp at this; linarith
      exact h0t.aestronglyMeasurable
    · simp only [invZetaKernel, norm_div, norm_inv]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hK, div_eq_mul_inv]
      have h1d : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      have h02 : ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1) * ((c : ℂ) + (t : ℂ) * I + 2) =
          ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I) := by ring
      rw [h1d, h02]
      have hbn := hO t
      have hxp : 0 ≤ x ^ (c + 2) := Real.rpow_nonneg hK.le _
      have h0f : 0 ≤ ‖((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)‖⁻¹ :=
        inv_nonneg.mpr (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbn hxp) h0f
  have h00 : ∫ t : ℝ, invZetaKernel x ((c : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ in Set.Iic (-T), invZetaKernel x ((c : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ in (-T)..T, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ in Set.Ioi T, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)) := by
    have hu1 : Set.Iic (-T) ∪ Set.Ioc (-T) T = Set.Iic T := Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hu2 : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have hd1 : Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1 ht2.1
    have hd2 : Disjoint (Set.Iic T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
    rw [← setIntegral_univ, ← hu2,
      setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,
      ← hu1, setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,
      intervalIntegral.integral_of_le (by linarith)]
  have h0p : x ^ (c + 2) = Real.exp 1 * x ^ 3 := by
    have h1 : x ^ (c + 2) = x ^ (1 / Real.log x) * x ^ (3 : ℝ) := by
      rw [← Real.rpow_add hK]; congr 1; simp only [c]; ring
    have h2 : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hK, mul_one_div_cancel hH.ne']
    rw [h1, h2]; norm_cast
  have h0g : ∀ s : ℂ, T ≤ |s.im| → T ^ 3 ≤ ‖s * (s + 1) * (s + 2)‖ := by
    intro s hs
    have h1 : T ≤ ‖s‖ := hs.trans (Complex.abs_im_le_norm s)
    have h2 : T ≤ ‖s + 1‖ := by
      have := Complex.abs_im_le_norm (s + 1); simp only [add_im, one_im, add_zero] at this; exact hs.trans this
    have h3 : T ≤ ‖s + 2‖ := by
      have := Complex.abs_im_le_norm (s + 2); simp only [add_im, im_ofNat, add_zero] at this; exact hs.trans this
    rw [norm_mul, norm_mul]
    calc T ^ 3 = T * T * T := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by gcongr
  have h04 : ‖∫ t : ℝ in Set.Ioi T, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) := by
    have hZ : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) ho
    have hY : ∫ t : ℝ in Set.Ioi T, t ^ (-3 : ℝ) = 1 / (2 * T ^ 2) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ho]
      have h1 : T ^ ((-3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
        rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ho.le, Real.rpow_two]
      rw [h1]; field_simp [ho.ne']; ring
    let Mtail : ℝ := (6 * Real.log x) * Real.exp 1 * x ^ 3
    calc ‖∫ t : ℝ in Set.Ioi T, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ in Set.Ioi T, ‖invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Set.Ioi T, Mtail * t ^ (-3 : ℝ) := by
          refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail) measurableSet_Ioi fun t ht => ?_
          have hV : 0 < t := ho.trans ht
          simp only [invZetaKernel, norm_div]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hK, show ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 by simp, h0p]
          have h02 : t ^ 3 ≤ ‖((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1) * ((c : ℂ) + (t : ℂ) * I + 2)‖ := by
            have h1 : t ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
              have := Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I); simpa [abs_of_pos hV] using this
            have h2 : t ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
              have := Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I + 1); simpa [abs_of_pos hV] using this
            have h3 : t ≤ ‖(c : ℂ) + (t : ℂ) * I + 2‖ := by
              have := Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I + 2); simpa [abs_of_pos hV] using this
            rw [norm_mul, norm_mul]
            calc t ^ 3 = t * t * t := by ring
              _ ≤ _ := by gcongr
          have h0c : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by rw [Real.rpow_neg hV.le]; norm_cast
          calc ‖invZeta ((c : ℂ) + (t : ℂ) * I)‖ * (Real.exp 1 * x ^ 3) /
                ‖((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1) * ((c : ℂ) + (t : ℂ) * I + 2)‖
              ≤ Mtail / t ^ 3 := by
                refine div_le_div₀ (by positivity) ?_ (by positivity) h02
                have hb := hO t
                simp only [Mtail]
                have hnn : 0 ≤ Real.exp 1 * x ^ 3 := by positivity
                nlinarith
            _ = Mtail * t ^ (-3 : ℝ) := by rw [div_eq_mul_inv, h0c]
      _ = Mtail * (1 / (2 * T ^ 2)) := by rw [integral_const_mul, hY]
      _ = (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) := by simp only [Mtail]; ring
  have h05 : ‖∫ t : ℝ in Set.Iic (-T), invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) := by
    have h1e : ∫ t : ℝ in Set.Iic (-T), ‖invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ =
        ∫ t : ℝ in Set.Ioi T, ‖invZetaKernel x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ := by
      rw [← integral_comp_neg_Ioi]
    have hZ : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) ho
    have hY : ∫ t : ℝ in Set.Ioi T, t ^ (-3 : ℝ) = 1 / (2 * T ^ 2) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ho]
      have h1 : T ^ ((-3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
        rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ho.le, Real.rpow_two]
      rw [h1]; field_simp [ho.ne']; ring
    let Mtail : ℝ := (6 * Real.log x) * Real.exp 1 * x ^ 3
    calc ‖∫ t : ℝ in Set.Iic (-T), invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ in Set.Iic (-T), ‖invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ in Set.Ioi T, ‖invZetaKernel x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ := h1e
      _ ≤ ∫ t : ℝ in Set.Ioi T, Mtail * t ^ (-3 : ℝ) := by
          refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht => ?_
          · have h1 : Integrable (fun t : ℝ => ‖invZetaKernel x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖) := by
              simpa using hG.norm.comp_neg
            exact h1.integrableOn
          · have hV : 0 < t := ho.trans ht
            simp only [invZetaKernel, norm_div]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hK,
              show ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 2).re = c + 2 by simp, h0p]
            have h02 : t ^ 3 ≤ ‖((c : ℂ) + ((-t : ℝ) : ℂ) * I) * ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 1) * ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 2)‖ := by
              have h1 : t ≤ ‖(c : ℂ) + ((-t : ℝ) : ℂ) * I‖ := by
                have := Complex.abs_im_le_norm ((c : ℂ) + ((-t : ℝ) : ℂ) * I); simpa [abs_neg, abs_of_pos hV] using this
              have h2 : t ≤ ‖(c : ℂ) + ((-t : ℝ) : ℂ) * I + 1‖ := by
                have := Complex.abs_im_le_norm ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 1); simpa [abs_neg, abs_of_pos hV] using this
              have h3 : t ≤ ‖(c : ℂ) + ((-t : ℝ) : ℂ) * I + 2‖ := by
                have := Complex.abs_im_le_norm ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 2); simpa [abs_neg, abs_of_pos hV] using this
              rw [norm_mul, norm_mul]
              calc t ^ 3 = t * t * t := by ring
                _ ≤ _ := by gcongr
            have h0c : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by rw [Real.rpow_neg hV.le]; norm_cast
            calc ‖invZeta ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ * (Real.exp 1 * x ^ 3) /
                  ‖((c : ℂ) + ((-t : ℝ) : ℂ) * I) * ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 1) * ((c : ℂ) + ((-t : ℝ) : ℂ) * I + 2)‖
                ≤ Mtail / t ^ 3 := by
                  refine div_le_div₀ (by positivity) ?_ (by positivity) h02
                  have hb := hO (-t)
                  simp only [Mtail]
                  have hnn : 0 ≤ Real.exp 1 * x ^ 3 := by positivity
                  nlinarith
              _ = Mtail * t ^ (-3 : ℝ) := by rw [div_eq_mul_inv, h0c]
      _ = Mtail * (1 / (2 * T ^ 2)) := by rw [integral_const_mul, hY]
      _ = (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) := by simp only [Mtail]; ring
  have h0d : ∀ ε : ℝ, |ε| = T → ‖∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
      C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3 := by
    intro ε hε
    have h1h : |c - σ₁| ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      have : 1 / Real.log x ≤ 1 / 4 := by rw [div_le_div_iff₀ hH (by norm_num)]; linarith
      linarith
    have h0q : ∀ σ ∈ Set.uIoc σ₁ c, ‖invZetaKernel x ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
        C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3 := by
      intro σ hσ
      rw [Set.uIoc_of_le hσ1_lt_c.le] at hσ
      have h0r : (σ : ℂ) + (ε : ℂ) * I ∈ Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T := by
        rw [Set.uIcc_of_le hσ1_lt_c.le, Set.uIcc_of_le (by linarith : -T ≤ T)]
        exact ⟨by simp; exact ⟨hσ.1.le, hσ.2⟩, by simp; exact abs_le.mp hε.le⟩
      have hld := (hW _ h0r).2
      have h02 := h0g ((σ : ℂ) + (ε : ℂ) * I) (by simp [hε])
      have h1f : ‖(x : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I + 2)‖ ≤ Real.exp 1 * x ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hK, show ((σ : ℂ) + (ε : ℂ) * I + 2).re = σ + 2 by simp, ← h0p]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.2])
      simp only [invZetaKernel, norm_div]
      rw [norm_mul, show C_inv * u ^ 9 * Real.exp 1 * x ^ 3 = (C_inv * u ^ 9) * (Real.exp 1 * x ^ 3) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul hld h1f (norm_nonneg _) (by positivity)) (by positivity) h02
    calc ‖∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + (ε : ℂ) * I)‖
        ≤ (C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3) * |c - σ₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const h0q
      _ ≤ (C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3) * 1 := by gcongr
      _ = C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3 := mul_one _
  have h0u : ‖∫ y : ℝ in (-T)..T, invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
      C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) * (4 * π / 3) := by
    have hxσ1 : x ^ (σ₁ + 2) = x ^ 3 * Real.exp (-c_zf * u ^ 2) := by
      have h1 : x ^ (σ₁ + 2) = x ^ (3 : ℝ) * x ^ (-c_zf / u ^ 9) := by
        rw [← Real.rpow_add hK]; congr 1; simp only [σ₁]; ring
      have h2 : x ^ (-c_zf / u ^ 9) = Real.exp (-c_zf * u ^ 2) := by
        rw [Real.rpow_def_of_pos hK]; congr 1; rw [← h0x]; field_simp [h0k.ne']
      rw [h1, h2]; norm_cast
    have h06 : ∀ y : ℝ, (3 / 4 : ℝ) * (1 + y ^ 2) ≤
        ‖((σ₁ : ℂ) + (y : ℂ) * I) * ((σ₁ : ℂ) + (y : ℂ) * I + 1) * ((σ₁ : ℂ) + (y : ℂ) * I + 2)‖ := by
      intro y
      have h0 : 3 / 4 ≤ ‖(σ₁ : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((σ₁ : ℂ) + (y : ℂ) * I)
        exact hσ1_ge.trans (by simpa [abs_of_pos (show 0 < σ₁ by linarith)] using this)
      have h1 : Real.sqrt (1 + y ^ 2) ≤ ‖(σ₁ : ℂ) + (y : ℂ) * I + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; apply Real.sqrt_le_sqrt
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
          one_re, add_im, mul_im, mul_one, zero_add, one_im]; nlinarith only [hσ1_ge]
      have h2 : Real.sqrt (1 + y ^ 2) ≤ ‖(σ₁ : ℂ) + (y : ℂ) * I + 2‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; apply Real.sqrt_le_sqrt
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
          re_ofNat, add_im, mul_im, mul_one, zero_add, im_ofNat]; nlinarith only [hσ1_ge]
      rw [norm_mul, norm_mul]
      have hsq : 1 + y ^ 2 ≤ ‖(σ₁ : ℂ) + (y : ℂ) * I + 1‖ * ‖(σ₁ : ℂ) + (y : ℂ) * I + 2‖ := by
        calc 1 + y ^ 2 = Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
      calc (3 / 4 : ℝ) * (1 + y ^ 2)
          ≤ ‖(σ₁ : ℂ) + (y : ℂ) * I‖ * (‖(σ₁ : ℂ) + (y : ℂ) * I + 1‖ * ‖(σ₁ : ℂ) + (y : ℂ) * I + 2‖) :=
            mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
        _ = _ := by ring
    let Mleft : ℝ := C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2))
    have h07 : IntervalIntegrable (fun y : ℝ => ‖invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)‖) volume (-T) T := by
      apply ContinuousOn.intervalIntegrable; refine ContinuousOn.norm ?_
      have h0v : ContinuousOn (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (Set.uIcc (-T) T) := by fun_prop
      refine hX.continuousOn.comp h0v fun y hy => ?_
      rw [Set.uIcc_of_le hσ1_lt_c.le]; exact ⟨by simp [hσ1_lt_c.le], by simpa using hy⟩
    have h08 : IntervalIntegrable (fun y : ℝ => Mleft * ((4 / 3 : ℝ) * (1 + y ^ 2)⁻¹)) volume (-T) T :=
      ((integrable_inv_one_add_sq.const_mul (4 / 3 : ℝ)).const_mul Mleft).intervalIntegrable
    have h0w : ∫ y : ℝ in (-T)..T, (1 + y ^ 2)⁻¹ ≤ π := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc ∫ y : ℝ in Set.Ioc (-T) T, (1 + y ^ 2)⁻¹
          ≤ ∫ y : ℝ, (1 + y ^ 2)⁻¹ :=
            setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _ => by positivity)
        _ = π := integral_univ_inv_one_add_sq
    calc ‖∫ y : ℝ in (-T)..T, invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ in (-T)..T, ‖invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ y : ℝ in (-T)..T, Mleft * ((4 / 3 : ℝ) * (1 + y ^ 2)⁻¹) := by
          refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy => ?_
          have h0r : (σ₁ : ℂ) + (y : ℂ) * I ∈ Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T := by
            rw [Set.uIcc_of_le hσ1_lt_c.le, Set.uIcc_of_le (by linarith : -T ≤ T)]
            exact ⟨by simp [hσ1_lt_c.le], by simp; exact hy⟩
          have hld := (hW _ h0r).2
          simp only [invZetaKernel, norm_div]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hK,
            show ((σ₁ : ℂ) + (y : ℂ) * I + 2).re = σ₁ + 2 by simp, hxσ1]
          calc ‖invZeta ((σ₁ : ℂ) + (y : ℂ) * I)‖ * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) /
                ‖((σ₁ : ℂ) + (y : ℂ) * I) * ((σ₁ : ℂ) + (y : ℂ) * I + 1) * ((σ₁ : ℂ) + (y : ℂ) * I + 2)‖
              ≤ Mleft / ((3 / 4 : ℝ) * (1 + y ^ 2)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hld (by positivity)) (by positivity) (h06 y)
            _ = Mleft * ((4 / 3 : ℝ) * (1 + y ^ 2)⁻¹) := by
                have h1y : 1 + y ^ 2 ≠ 0 := by positivity
                field_simp [h1y]
      _ = Mleft * (4 / 3 : ℝ) * ∫ y : ℝ in (-T)..T, (1 + y ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
      _ ≤ Mleft * (4 / 3 : ℝ) * π := by gcongr
      _ = C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) * (4 * π / 3) := by simp only [Mleft]; ring
  rw [h00, h0s]
  have hA := h0d (-T) (by simp [abs_of_pos ho])
  have hB := h0d T (by simp [abs_of_pos ho])
  let v1 := ∫ t : ℝ in Set.Iic (-T), invZetaKernel x ((c : ℂ) + (t : ℂ) * I)
  let v2 := ∫ y : ℝ in (-T)..T, invZetaKernel x ((σ₁ : ℂ) + (y : ℂ) * I)
  let v3 := ∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)
  let v4 := ∫ σ : ℝ in σ₁..c, invZetaKernel x ((σ : ℂ) + (T : ℂ) * I)
  let v5 := ∫ t : ℝ in Set.Ioi T, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)
  have h1 : ‖v1 + (v2 + I * (v3 - v4)) + v5‖ ≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := by
    have hI : ‖I * (v3 - v4)‖ ≤ ‖v3‖ + ‖v4‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
    have ha : ‖v1 + (v2 + I * (v3 - v4)) + v5‖ ≤ ‖v1 + (v2 + I * (v3 - v4))‖ + ‖v5‖ := norm_add_le _ _
    have hb : ‖v1 + (v2 + I * (v3 - v4))‖ ≤ ‖v1‖ + ‖v2 + I * (v3 - v4)‖ := norm_add_le _ _
    have hc' : ‖v2 + I * (v3 - v4)‖ ≤ ‖v2‖ + ‖I * (v3 - v4)‖ := norm_add_le _ _
    linarith only [hI, ha, hb, hc']
  have h2t : (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) +
      (6 * Real.log x) * Real.exp 1 * x ^ 3 / (2 * T ^ 2) =
      (6 * Real.log x) * Real.exp 1 * x ^ 3 / T ^ 2 := by ring
  change ‖v1 + (v2 + I * (v3 - v4)) + v5‖ ≤ _
  linarith only [h1, h04, h05, hA, hB, h0u, h2t]

theorem M2_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → |M2 x| ≤ B * x ^ 3 / (Real.log x) ^ 33 := by
  obtain ⟨c_zf, C_inv, hc_pos, hc_le, hC_pos, hzf⟩ := invZeta_zero_free
  let K363 : ℝ := ((363 : ℕ).factorial : ℝ)
  let K186 : ℝ := ((186 : ℕ).factorial : ℝ)
  let K11 : ℝ := ((11 : ℕ).factorial : ℝ)
  let K9 : ℝ := ((9 : ℕ).factorial : ℝ)
  have hK363 : ∀ {v : ℝ}, 0 < v → Real.exp (-v) ≤ K363 / v ^ 363 := fun hv => Erdos1100H1Proof.qU hv 363
  have hK186 : ∀ {v : ℝ}, 0 < v → Real.exp (-v) ≤ K186 / v ^ 186 := fun hv => Erdos1100H1Proof.qU hv 186
  have hK11 : ∀ {v : ℝ}, 0 < v → Real.exp (-v) ≤ K11 / v ^ 11 := fun hv => Erdos1100H1Proof.qU hv 11
  have hK9 : ∀ {v : ℝ}, 0 < v → Real.exp (-v) ≤ K9 / v ^ 9 := fun hv => Erdos1100H1Proof.qU hv 9
  let X0 : ℝ := Real.exp ((2 : ℝ) ^ 11)
  have h0a : 2 ≤ X0 := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
    have h2 : (2 : ℝ) ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  let B1 : ℝ := (6 * K11) * Real.exp 1 * K363
  let B2 : ℝ := 2 * C_inv * K9 * Real.exp 1 * K363
  let B3 : ℝ := C_inv * (4 * π / 3) * (K186 / c_zf ^ 186)
  let B_big : ℝ := B1 + B2 + B3
  let B_small : ℝ := ((2 : ℝ) ^ 11) ^ 33
  refine ⟨max B_big B_small, lt_of_lt_of_le (by positivity : 0 < B_small) (le_max_right _ _), ?_⟩
  intro x hx2
  have hG : 0 < x := by linarith
  have ho : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxX0 : X0 ≤ x
  · have hW : (2 : ℝ) ^ 11 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxX0; simpa [X0] using this
    let u : ℝ := (Real.log x) ^ ((1 : ℝ) / 11)
    have h0b : 2 ≤ u := by
      have h1 : (2 : ℝ) = ((2 : ℝ) ^ 11) ^ ((1 : ℝ) / 11) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hW (by positivity)
    have hH : 0 < u := by linarith
    have h0k : u ^ (11 : ℕ) = Real.log x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ho.le]; norm_num
    have h0l : u ^ (363 : ℕ) = (Real.log x) ^ 33 := by
      have h1 : (363 : ℕ) = 11 * 33 := by norm_num
      rw [h1, pow_mul, h0k]
    let T : ℝ := Real.exp u
    have h0s : 4 ≤ T := by
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; congr 1; norm_num
        rw [hsq]; nlinarith
      exact h2.trans (Real.exp_le_exp.mpr h0b)
    have h0c : 0 < T := by linarith
    let c : ℝ := 1 + 1 / Real.log x
    have h0d : 1 < c := by simp only [c]; linarith [div_pos one_pos ho]
    have hK := M2_contour_bound hc_pos hc_le hC_pos hzf hxX0
    dsimp only at hK
    have hX : Real.exp (-u) ≤ K363 / (Real.log x) ^ 33 := by rw [← h0l]; exact hK363 hH
    have h0e : Real.log x / T ≤ K11 := by
      rw [div_eq_mul_inv, show T⁻¹ = Real.exp (-u) by simp only [T, Real.exp_neg]]
      have h11 := hK11 hH; rw [h0k] at h11
      calc Real.log x * Real.exp (-u) ≤ Real.log x * (K11 / Real.log x) := by gcongr
        _ = K11 := mul_div_cancel₀ _ ho.ne'
    have h0j : u ^ 9 / T ≤ K9 := by
      rw [div_eq_mul_inv, show T⁻¹ = Real.exp (-u) by simp only [T, Real.exp_neg]]
      have h9 := hK9 hH
      calc u ^ 9 * Real.exp (-u) ≤ u ^ 9 * (K9 / u ^ 9) := by gcongr
        _ = K9 := mul_div_cancel₀ _ (pow_pos hH 9).ne'
    have hO : |M2 x| = ‖(2 * π : ℂ)⁻¹ * ∫ t : ℝ, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ := by
      rw [← M2_perron h0d (by linarith), Complex.norm_real, Real.norm_eq_abs]
    have hY : ‖(2 * π : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hZ : 1 / T ≤ K363 / (Real.log x) ^ 33 := by simpa [T, Real.exp_neg, one_div] using hX
    have h06 : (6 * Real.log x) * Real.exp 1 * x ^ 3 / T ^ 2 ≤ B1 * x ^ 3 / (Real.log x) ^ 33 := by
      calc (6 * Real.log x) * Real.exp 1 * x ^ 3 / T ^ 2
          = (6 * (Real.log x / T)) * (1 / T) * (Real.exp 1 * x ^ 3) := by ring
        _ ≤ (6 * K11) * (K363 / (Real.log x) ^ 33) * (Real.exp 1 * x ^ 3) := by gcongr
        _ = B1 * x ^ 3 / (Real.log x) ^ 33 := by simp only [B1]; ring
    have h07 : 2 * (C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3) ≤ B2 * x ^ 3 / (Real.log x) ^ 33 := by
      have h0o : 1 / T ^ 2 ≤ K363 / (Real.log x) ^ 33 := by
        calc 1 / T ^ 2 = (1 / T) * (1 / T) := by ring
          _ ≤ (1 / T) * 1 := by gcongr; rw [div_le_one h0c]; linarith
          _ = 1 / T := mul_one _
          _ ≤ K363 / (Real.log x) ^ 33 := hZ
      calc 2 * (C_inv * u ^ 9 * Real.exp 1 * x ^ 3 / T ^ 3)
          = 2 * C_inv * (u ^ 9 / T) * (1 / T ^ 2) * (Real.exp 1 * x ^ 3) := by ring
        _ ≤ 2 * C_inv * K9 * (K363 / (Real.log x) ^ 33) * (Real.exp 1 * x ^ 3) := by gcongr
        _ = B2 * x ^ 3 / (Real.log x) ^ 33 := by simp only [B2]; ring
    have h08 : C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) * (4 * π / 3) ≤
        B3 * x ^ 3 / (Real.log x) ^ 33 := by
      have h0t := hK186 (show 0 < c_zf * u ^ 2 by positivity)
      rw [show -(c_zf * u ^ 2) = -c_zf * u ^ 2 by ring] at h0t
      have h0f : u ^ 9 * (K186 / (c_zf * u ^ 2) ^ 186) = (K186 / c_zf ^ 186) / (Real.log x) ^ 33 := by
        rw [← h0l, mul_pow, ← pow_mul]
        have h0u : 2 * 186 = 363 + 9 := by norm_num
        rw [h0u, pow_add]
        have h0g : u ^ 9 ≠ 0 := (pow_pos hH 9).ne'
        have h00 : u ^ 363 ≠ 0 := (pow_pos hH 363).ne'
        have h02 : c_zf ^ 186 ≠ 0 := (pow_pos hc_pos 186).ne'
        field_simp [h0g, h00, h02]
      calc C_inv * u ^ 9 * (x ^ 3 * Real.exp (-c_zf * u ^ 2)) * (4 * π / 3)
          ≤ C_inv * u ^ 9 * (x ^ 3 * (K186 / (c_zf * u ^ 2) ^ 186)) * (4 * π / 3) := by gcongr
        _ = C_inv * (4 * π / 3) * (u ^ 9 * (K186 / (c_zf * u ^ 2) ^ 186)) * x ^ 3 := by ring
        _ = C_inv * (4 * π / 3) * ((K186 / c_zf ^ 186) / (Real.log x) ^ 33) * x ^ 3 := by rw [h0f]
        _ = B3 * x ^ 3 / (Real.log x) ^ 33 := by simp only [B3]; ring
    have h0i : |M2 x| ≤ ‖∫ t : ℝ, invZetaKernel x ((c : ℂ) + (t : ℂ) * I)‖ := by
      rw [hO, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hY
    have hB_big : |M2 x| ≤ B_big * x ^ 3 / (Real.log x) ^ 33 := by
      have hsum : B1 * x ^ 3 / (Real.log x) ^ 33 + B2 * x ^ 3 / (Real.log x) ^ 33 +
          B3 * x ^ 3 / (Real.log x) ^ 33 = B_big * x ^ 3 / (Real.log x) ^ 33 := by simp only [B_big]; ring
      linarith only [h0i, hK, h06, h07, h08, hsum]
    exact hB_big.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · push Not at hxX0
    have h04 : Real.log x ≤ (2 : ℝ) ^ 11 := by
      have := Real.log_le_log hG hxX0.le; simpa [X0] using this
    have hM2_triv : |M2 x| ≤ x ^ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 (Nat.floor x), |(1 / 2 : ℝ) * (μ n : ℝ) * (x - (n : ℝ)) ^ 2|
          ≤ ∑ _n ∈ Finset.Icc 1 (Nat.floor x), x ^ 2 := by
            apply Finset.sum_le_sum; intro n hn
            have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2
            have hmu : |(μ n : ℝ)| ≤ 1 := by
              have : |μ n| ≤ 1 := by
                by_cases hsf : Squarefree n
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow, abs_neg, abs_one, one_pow]
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
              exact_mod_cast this
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
            have hsq : |x - (n : ℝ)| ^ 2 ≤ x ^ 2 := by
              rw [abs_of_nonneg (by linarith)]; nlinarith
            nlinarith
        _ = ((Nat.floor x : ℕ) : ℝ) * x ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; simp
        _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (Nat.floor_le hG.le) (by positivity)
        _ = x ^ 3 := by ring
    have h0r : (Real.log x) ^ 33 ≤ B_small := pow_le_pow_left₀ ho.le h04 33
    calc |M2 x| ≤ x ^ 3 := hM2_triv
      _ = (Real.log x) ^ 33 * x ^ 3 / (Real.log x) ^ 33 := by field_simp [ho.ne']
      _ ≤ B_small * x ^ 3 / (Real.log x) ^ 33 := by gcongr
      _ ≤ max B_big B_small * x ^ 3 / (Real.log x) ^ 33 := by gcongr; exact le_max_right _ _

lemma sum_half_sq_sub_cube_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 - (1 / 6 : ℝ) * x ^ 3| ≤ 2 * x ^ 2 := by
  let N := Nat.floor x
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmono : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - t) ^ 2 ∧
      ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - t) ^ 2 ≤ (1 / 2 : ℝ) * (x - ((n - 1 : ℕ) : ℝ)) ^ 2 := by
    intro n hn1 hnN
    have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans hN_le
    have hstep : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn1
      exact_mod_cast this
    have hcont : ContinuousOn (fun t : ℝ => (1 / 2 : ℝ) * (x - t) ^ 2) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by fun_prop
    constructor
    · have hconst : ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 =
          (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, one_mul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hcont.intervalIntegrable
        (fun t ht => by
          have h1 : 0 ≤ x - (n : ℝ) := by linarith
          have h2 : x - (n : ℝ) ≤ x - t := by linarith [ht.2]
          nlinarith)
    · have hconst : ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - ((n - 1 : ℕ) : ℝ)) ^ 2 =
          (1 / 2 : ℝ) * (x - ((n - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, one_mul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable intervalIntegrable_const
        (fun t ht => by
          have h1 : 0 ≤ x - t := by linarith [ht.2]
          have h2 : x - t ≤ x - ((n - 1 : ℕ) : ℝ) := by linarith [ht.1]
          nlinarith)
  have hint_sum : ∑ n ∈ Finset.Icc 1 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - t) ^ 2 =
      ∫ t in (0 : ℝ)..(N : ℝ), (1 / 2 : ℝ) * (x - t) ^ 2 := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), ih, add_comm]
      have hcont : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * (x - t) ^ 2) volume a b :=
        fun a b => (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℝ) * (x - t) ^ 2).intervalIntegrable a b
      simpa using intervalIntegral.integral_add_adjacent_intervals (hcont 0 k) (hcont k (k + 1))
  have hint_val : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, (1 / 2 : ℝ) * (x - t) ^ 2 = (1 / 6 : ℝ) * x ^ 3 - (1 / 6 : ℝ) * (x - y) ^ 3 := by
    intro y
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun u : ℝ => -(1 / 6 : ℝ) * (x - u) ^ 3) ((1 / 2 : ℝ) * (x - t) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => x - u) (0 - 1) t :=
        (hasDerivAt_const t x).sub (hasDerivAt_id t)
      have h2 := (h1.pow 3).const_mul (-(1 / 6 : ℝ))
      have h3 : -(1 / 6 : ℝ) * ((3 : ℕ) * (x - t) ^ (3 - 1) * (0 - 1)) = (1 / 2 : ℝ) * (x - t) ^ 2 := by
        norm_num; ring
      rw [← h3]; exact h2
    have hcont : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * (x - t) ^ 2) volume 0 y :=
      (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℝ) * (x - t) ^ 2).intervalIntegrable 0 y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]; ring
  have hlo : ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 ≤ (1 / 6 : ℝ) * x ^ 3 := by
    calc ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / 2 : ℝ) * (x - t) ^ 2 :=
          Finset.sum_le_sum fun n hn => (hmono n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).1
      _ = (1 / 6 : ℝ) * x ^ 3 - (1 / 6 : ℝ) * (x - (N : ℝ)) ^ 3 := by rw [hint_sum, hint_val]
      _ ≤ (1 / 6 : ℝ) * x ^ 3 := by
          have : 0 ≤ (x - (N : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
          linarith
  have hhi : (1 / 6 : ℝ) * x ^ 3 - 2 * x ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 := by
    have hshift : ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - ((n - 1 : ℕ) : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * x ^ 2 + ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 - (1 / 2 : ℝ) * (x - (N : ℝ)) ^ 2 := by
      have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have : x < 1 := by simpa [N, h0] using hx_lt
        linarith)
      have hbij : ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (x - ((n - 1 : ℕ) : ℝ)) ^ 2 =
          ∑ k ∈ Finset.Icc 0 (N - 1), (1 / 2 : ℝ) * (x - (k : ℝ)) ^ 2 := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      have h0 : Finset.Icc 0 (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hN_ins : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), hN_ins, Finset.sum_insert (by simp; omega)]
      simp; ring
    have hupper := Finset.sum_le_sum fun n hn => (hmono n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).2
    rw [hint_sum, hint_val, hshift] at hupper
    have hrem : (x - (N : ℝ)) ^ 3 ≤ 1 := by
      have h1 : 0 ≤ x - (N : ℝ) := by linarith
      have h2 : x - (N : ℝ) ≤ 1 := by linarith
      nlinarith
    have hrem2 : 0 ≤ (x - (N : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem M_bound :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ N : ℕ, 8 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ)| ≤ C_M * (N : ℝ) / (Real.log (N : ℝ)) ^ 11 := by
  obtain ⟨B0, hB0_pos, hM2⟩ := M2_bound
  let K33 : ℝ := ((33 : ℕ).factorial : ℝ)
  let B : ℝ := B0 + 2 * K33
  have hB_pos : 0 < B := by positivity
  let A2 : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * ((μ n : ℝ) + 1) * (x - (n : ℝ)) ^ 2
  let A : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 (Nat.floor x), ((μ n : ℝ) + 1)
  have hA2_bd : ∀ x : ℝ, 2 ≤ x → |A2 x - (1 / 6 : ℝ) * x ^ 3| ≤ B * x ^ 3 / (Real.log x) ^ 33 := by
    intro x hx2
    have hG : 0 < x := by linarith
    have ho : 0 < Real.log x := Real.log_pos (by linarith)
    have hsplit : A2 x = M2 x + ∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 := by
      simp only [A2, M2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hsplit]
    have htri : |M2 x + ∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 - (1 / 6 : ℝ) * x ^ 3| ≤
        |M2 x| + |∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 - (1 / 6 : ℝ) * x ^ 3| := by
      have := abs_add_le (M2 x) (∑ n ∈ Finset.Icc 1 (Nat.floor x), (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 - (1 / 6 : ℝ) * x ^ 3)
      simpa [add_sub_assoc] using this
    have h33 : 2 * x ^ 2 ≤ 2 * K33 * x ^ 3 / (Real.log x) ^ 33 := by
      have hq := Erdos1100H1Proof.qU ho 33
      rw [Real.exp_neg, Real.exp_log hG, ← one_div] at hq
      calc 2 * x ^ 2 = 2 * x ^ 3 * (1 / x) := by field_simp [hG.ne']
        _ ≤ 2 * x ^ 3 * (K33 / (Real.log x) ^ 33) := by gcongr
        _ = 2 * K33 * x ^ 3 / (Real.log x) ^ 33 := by ring
    have h1 := hM2 x hx2
    have h2 := sum_half_sq_sub_cube_le (by linarith : 1 ≤ x)
    have : B0 * x ^ 3 / (Real.log x) ^ 33 + 2 * K33 * x ^ 3 / (Real.log x) ^ 33 =
        B * x ^ 3 / (Real.log x) ^ 33 := by simp only [B]; ring
    linarith
  have hμ1_nn : ∀ n : ℕ, 0 ≤ (μ n : ℝ) + 1 := by
    intro n
    have h : |μ n| ≤ 1 := by
      by_cases hsf : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    have hr : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast h
    linarith [(abs_le.mp hr).1]
  have hdiff2 : ∀ {x h : ℝ}, 0 ≤ x → 0 < h →
      h ^ 2 * A x ≤ A2 (x + 2 * h) - 2 * A2 (x + h) + A2 x ∧
      A2 (x + 2 * h) - 2 * A2 (x + h) + A2 x ≤ h ^ 2 * A (x + 2 * h) := by
    intro x h hx hh
    let N : ℕ := Nat.floor (x + 2 * h)
    have hV : Nat.floor x ≤ N := Nat.floor_mono (by linarith)
    have hW : Nat.floor (x + h) ≤ N := Nat.floor_mono (by linarith)
    have ho : ∀ y : ℝ, 0 ≤ y → Nat.floor y ≤ N →
        A2 y = ∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) + 1) * (if (n : ℝ) ≤ y then (1 / 2 : ℝ) * (y - (n : ℝ)) ^ 2 else 0) := by
      intro y hy hfl; simp only [A2]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2
        simp only [hny, ↓reduceIte]; ring
      · intro n hn hnot
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgt : Nat.floor y < n := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          exact hnot.resolve_left (not_lt.mpr hn1)
        have hH : y < (n : ℝ) := (Nat.floor_lt hy).mp hgt
        simp [not_le.mpr hH]
    have hG : ∀ y : ℝ, 0 ≤ y → Nat.floor y ≤ N →
        h ^ 2 * A y = ∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) + 1) * (if (n : ℝ) ≤ y then h ^ 2 else 0) := by
      intro y hy hfl; simp only [A, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2
        simp only [hny, ↓reduceIte]; ring
      · intro n hn hnot
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgt : Nat.floor y < n := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          exact hnot.resolve_left (not_lt.mpr hn1)
        have hH : y < (n : ℝ) := (Nat.floor_lt hy).mp hgt
        simp [not_le.mpr hH]
    have hcomb : A2 (x + 2 * h) - 2 * A2 (x + h) + A2 x =
        ∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x + 2 * h then (1 / 2 : ℝ) * (x + 2 * h - (n : ℝ)) ^ 2 else 0) -
           2 * (((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x + h then (1 / 2 : ℝ) * (x + h - (n : ℝ)) ^ 2 else 0)) +
           ((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x then (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 else 0)) := by
      rw [ho (x + 2 * h) (by linarith) le_rfl, ho (x + h) (by linarith) hW, ho x hx hV,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hcomb, hG x hx hV, hG (x + 2 * h) (by linarith) le_rfl]
    constructor <;> (
      refine Finset.sum_le_sum fun n _ => ?_
      have hK : ((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x + 2 * h then (1 / 2 : ℝ) * (x + 2 * h - (n : ℝ)) ^ 2 else 0) -
          2 * (((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x + h then (1 / 2 : ℝ) * (x + h - (n : ℝ)) ^ 2 else 0)) +
          ((μ n : ℝ) + 1) * (if (n : ℝ) ≤ x then (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 else 0) =
        ((μ n : ℝ) + 1) * ((if (n : ℝ) ≤ x + 2 * h then (1 / 2 : ℝ) * (x + 2 * h - (n : ℝ)) ^ 2 else 0) -
          2 * (if (n : ℝ) ≤ x + h then (1 / 2 : ℝ) * (x + h - (n : ℝ)) ^ 2 else 0) +
          (if (n : ℝ) ≤ x then (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 else 0)) := by ring
      rw [hK]; refine mul_le_mul_of_nonneg_left ?_ (hμ1_nn n)
      split_ifs <;> nlinarith)
  let C_M : ℝ := 1 + 1000 * B
  refine ⟨C_M, by positivity, ?_⟩
  intro N hN8
  have hxe2 : Real.exp 2 ≤ (N : ℝ) := by
    have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    have he1 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; congr 1; norm_num
    nlinarith [Real.exp_pos 1]
  set x : ℝ := (N : ℝ)
  have hG : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe2
  have hO : 2 ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 2) hxe2; simpa using this
  have ho : 0 < Real.log x := by linarith
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  let h : ℝ := x / (Real.log x) ^ 11
  have h03 : 0 < h := by positivity
  have h0h : (2 : ℝ) ^ 11 ≤ (Real.log x) ^ 11 := pow_le_pow_left₀ (by norm_num) hO 11
  have h0y : h ≤ x / 2048 := by
    simp only [h]; exact div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith [show (2 : ℝ) ^ 11 = 2048 by norm_num])
  have hH : ∀ a b : ℝ, (1 / 6 : ℝ) * (a + 2 * b) ^ 3 - 2 * ((1 / 6 : ℝ) * (a + b) ^ 3) + (1 / 6 : ℝ) * a ^ 3 = b ^ 2 * (a + b) := by
    intro a b; ring
  have hup : A x ≤ x + C_M * x / (Real.log x) ^ 11 := by
    have hd := (hdiff2 hG.le h03).1
    have he0 := hA2_bd x hx2
    have he1 := hA2_bd (x + h) (by linarith)
    have he2 := hA2_bd (x + 2 * h) (by linarith)
    have h0c : (Real.log x) ^ 33 ≤ (Real.log (x + h)) ^ 33 := pow_le_pow_left₀ ho.le (Real.log_le_log hG (by linarith)) 33
    have h0d : (Real.log x) ^ 33 ≤ (Real.log (x + 2 * h)) ^ 33 := pow_le_pow_left₀ ho.le (Real.log_le_log hG (by linarith)) 33
    have hb0 : A2 x - (1 / 6 : ℝ) * x ^ 3 ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by
      calc A2 x - (1 / 6 : ℝ) * x ^ 3 ≤ |A2 x - (1 / 6 : ℝ) * x ^ 3| := le_abs_self _
        _ ≤ B * x ^ 3 / (Real.log x) ^ 33 := he0
        _ ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by gcongr; linarith
    have hb1 : -(A2 (x + h) - (1 / 6 : ℝ) * (x + h) ^ 3) ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by
      calc -(A2 (x + h) - (1 / 6 : ℝ) * (x + h) ^ 3) ≤ |A2 (x + h) - (1 / 6 : ℝ) * (x + h) ^ 3| := neg_le_abs _
        _ ≤ B * (x + h) ^ 3 / (Real.log (x + h)) ^ 33 := he1
        _ ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by gcongr; linarith
    have hb2 : A2 (x + 2 * h) - (1 / 6 : ℝ) * (x + 2 * h) ^ 3 ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by
      calc A2 (x + 2 * h) - (1 / 6 : ℝ) * (x + 2 * h) ^ 3 ≤ |A2 (x + 2 * h) - (1 / 6 : ℝ) * (x + 2 * h) ^ 3| := le_abs_self _
        _ ≤ B * (x + 2 * h) ^ 3 / (Real.log (x + 2 * h)) ^ 33 := he2
        _ ≤ B * (2 * x) ^ 3 / (Real.log x) ^ 33 := by gcongr; linarith
    have h04 : h ^ 2 * A x ≤ h ^ 2 * (x + h) + 4 * (B * (2 * x) ^ 3 / (Real.log x) ^ 33) := by
      have hcd := hH x h; linarith
    have h0e : 4 * (B * (2 * x) ^ 3 / (Real.log x) ^ 33) = h ^ 2 * (32 * B * x / (Real.log x) ^ 11) := by
      simp only [h]; field_simp [hG.ne', ho.ne']; ring
    rw [h0e] at h04
    have hK : A x ≤ (x + h) + 32 * B * x / (Real.log x) ^ 11 := by
      have hhh : 0 < h ^ 2 := by positivity
      nlinarith only [h04, hhh]
    simp only [h, C_M] at hK ⊢
    have hnn : 0 ≤ B * x / (Real.log x) ^ 11 := by positivity
    linarith [show (1 + 1000 * B) * x / (Real.log x) ^ 11 = x / (Real.log x) ^ 11 + 1000 * (B * x / (Real.log x) ^ 11) by ring,
      show 32 * B * x / (Real.log x) ^ 11 = 32 * (B * x / (Real.log x) ^ 11) by ring]
  have hlo : x - C_M * x / (Real.log x) ^ 11 ≤ A x := by
    let y : ℝ := x - 2 * h
    have hW : x / 2 ≤ y := by simp only [y]; linarith
    have h0f : 2 ≤ y := by
      have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      have h4 : (4 : ℝ) ≤ x := by change (8 : ℝ) ≤ x at h8; linarith
      linarith
    have hX : 0 < y := by linarith
    have hY : ∀ z : ℝ, y ≤ z → z ≤ x → B * z ^ 3 / (Real.log z) ^ 33 ≤ 40 * B * x ^ 3 / (Real.log x) ^ 33 := by
      intro z hzy hzx
      have hz0 : 0 ≤ z := by linarith
      have hlogz9 : (9 / 10 : ℝ) * Real.log x ≤ Real.log z := by
        have hz9 : (1023 / 1024 : ℝ) * x ≤ z := by simp only [y] at hzy; linarith
        have h1 : Real.log ((1023 / 1024 : ℝ) * x) ≤ Real.log z := Real.log_le_log (by positivity) hz9
        rw [Real.log_mul (by norm_num) hG.ne'] at h1
        have hlog_frac : -(1 / 10 : ℝ) ≤ Real.log (1023 / 1024 : ℝ) := by
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1023 / 1024)
          norm_num at this; linarith
        linarith
      have h0u : (1 / 40 : ℝ) * (Real.log x) ^ 33 ≤ (Real.log z) ^ 33 := by
        have hpow : ((9 / 10 : ℝ) * Real.log x) ^ 33 ≤ (Real.log z) ^ 33 := pow_le_pow_left₀ (by positivity) hlogz9 33
        rw [mul_pow] at hpow
        have hnum : (1 / 40 : ℝ) ≤ (9 / 10 : ℝ) ^ 33 := by norm_num
        nlinarith [pow_pos ho 33]
      calc B * z ^ 3 / (Real.log z) ^ 33
          ≤ B * x ^ 3 / ((1 / 40 : ℝ) * (Real.log x) ^ 33) := div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
        _ = 40 * B * x ^ 3 / (Real.log x) ^ 33 := by ring
    have hd := (hdiff2 hX.le h03).2
    have h0l : y + 2 * h = x := by simp only [y]; ring
    rw [h0l] at hd
    have he0 := (hA2_bd y h0f).trans (hY y le_rfl (by simp only [y]; linarith))
    have he1 := (hA2_bd (y + h) (by linarith)).trans (hY (y + h) (by linarith) (by simp only [y]; linarith))
    have he2 := (hA2_bd x hx2).trans (hY x (by simp only [y]; linarith) le_rfl)
    have hb0 : -(A2 y - (1 / 6 : ℝ) * y ^ 3) ≤ 40 * B * x ^ 3 / (Real.log x) ^ 33 := (neg_le_abs _).trans he0
    have hb1 : A2 (y + h) - (1 / 6 : ℝ) * (y + h) ^ 3 ≤ 40 * B * x ^ 3 / (Real.log x) ^ 33 := (le_abs_self _).trans he1
    have hb2 : -(A2 x - (1 / 6 : ℝ) * x ^ 3) ≤ 40 * B * x ^ 3 / (Real.log x) ^ 33 := (neg_le_abs _).trans he2
    have hcd := hH y h; rw [h0l] at hcd
    have h06 : h ^ 2 * (y + h) - 4 * (40 * B * x ^ 3 / (Real.log x) ^ 33) ≤ h ^ 2 * A x := by linarith
    have h0e : 4 * (40 * B * x ^ 3 / (Real.log x) ^ 33) = h ^ 2 * (160 * B * x / (Real.log x) ^ 11) := by
      simp only [h]; field_simp [hG.ne', ho.ne']; ring
    rw [h0e] at h06
    have hK : (y + h) - 160 * B * x / (Real.log x) ^ 11 ≤ A x := by
      have hhh : 0 < h ^ 2 := by positivity
      nlinarith only [h06, hhh]
    have hyh : y + h = x - h := by simp only [y]; ring
    rw [hyh] at hK; simp only [h, C_M] at hK ⊢
    have hnn : 0 ≤ B * x / (Real.log x) ^ 11 := by positivity
    linarith [show (1 + 1000 * B) * x / (Real.log x) ^ 11 = x / (Real.log x) ^ 11 + 1000 * (B * x / (Real.log x) ^ 11) by ring,
      show 160 * B * x / (Real.log x) ^ 11 = 160 * (B * x / (Real.log x) ^ 11) by ring]
  have hA_eq : A x = ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) + x := by
    simp only [A, x, Nat.floor_natCast, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [hA_eq] at hup hlo
  rw [abs_le]; constructor <;> linarith

theorem sum_moebius_div_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 9 := by
  obtain ⟨C_M, hCM_pos, hM⟩ := M_bound
  let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)
  let M : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ)
  have htele_step : ∀ n : ℕ, 3 ≤ n →
      (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlogn : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn_pos]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogn1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hdiff_log : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
      have hid : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      linarith
    have hsub : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hlogn_pos.ne', hlogn1.ne']
    rw [hsub]
    calc (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)
        = (1 / ((n + 1 : ℕ) : ℝ)) / (Real.log ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          apply div_le_div₀ (by linarith) hdiff_log (by positivity)
          exact mul_le_mul_of_nonneg_right hlog_le hlogn1.le
  have hS_cauchy : ∀ N1 N2 : ℕ, 8 ≤ N1 → N1 ≤ N2 →
      |S N2 - S N1| ≤ 6 * C_M / (Real.log (N1 : ℝ)) ^ 9 := by
    intro N1 N2 hN1 hle
    have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (show 0 < N1 by omega)
    have hlog1_ge1 : 1 ≤ Real.log (N1 : ℝ) := by
      rw [Real.le_log_iff_exp_le hN1_pos]
      have : (8 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
      linarith [Real.exp_one_lt_d9]
    have hlog1_pos : 0 < Real.log (N1 : ℝ) := by linarith
    have habel : S N2 - S N1 = M N2 / (N2 : ℝ) - M N1 / (N1 : ℝ) +
        ∑ n ∈ Finset.Ico N1 N2, M n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      induction N2, hle using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hS_step : S (k + 1) = S k + (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          simp only [S]
          have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), add_comm]
        have hM_step : M (k + 1) = M k + (μ (k + 1) : ℝ) := by
          simp only [M]
          have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), add_comm]
        have hIco : Finset.Ico N1 (k + 1) = insert k (Finset.Ico N1 k) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), hS_step, hM_step]
        have : S k + (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) - S N1 = (S k - S N1) + (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by ring
        rw [this, ih]
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne, hk1_ne]; ring
    rw [habel]
    have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast (show 0 < N2 by omega)
    have hlog2_ge : Real.log (N1 : ℝ) ≤ Real.log (N2 : ℝ) := Real.log_le_log hN1_pos (by exact_mod_cast hle)
    have hbd1 : |M N1 / (N1 : ℝ)| ≤ C_M / (Real.log (N1 : ℝ)) ^ 9 := by
      rw [abs_div, abs_of_pos hN1_pos]
      calc |M N1| / (N1 : ℝ) ≤ (C_M * (N1 : ℝ) / (Real.log (N1 : ℝ)) ^ 11) / (N1 : ℝ) :=
            div_le_div_of_nonneg_right (hM N1 hN1) hN1_pos.le
        _ = C_M / (Real.log (N1 : ℝ)) ^ 11 := by field_simp [hN1_pos.ne']
        _ ≤ C_M / (Real.log (N1 : ℝ)) ^ 9 :=
            div_le_div_of_nonneg_left hCM_pos.le (by positivity) (pow_le_pow_right₀ hlog1_ge1 (by norm_num))
    have hbd2 : |M N2 / (N2 : ℝ)| ≤ C_M / (Real.log (N1 : ℝ)) ^ 9 := by
      rw [abs_div, abs_of_pos hN2_pos]
      calc |M N2| / (N2 : ℝ) ≤ (C_M * (N2 : ℝ) / (Real.log (N2 : ℝ)) ^ 11) / (N2 : ℝ) :=
            div_le_div_of_nonneg_right (hM N2 (by omega)) hN2_pos.le
        _ = C_M / (Real.log (N2 : ℝ)) ^ 11 := by field_simp [hN2_pos.ne']
        _ ≤ C_M / (Real.log (N1 : ℝ)) ^ 11 :=
            div_le_div_of_nonneg_left hCM_pos.le (by positivity) (pow_le_pow_left₀ hlog1_pos.le hlog2_ge 11)
        _ ≤ C_M / (Real.log (N1 : ℝ)) ^ 9 :=
            div_le_div_of_nonneg_left hCM_pos.le (by positivity) (pow_le_pow_right₀ hlog1_ge1 (by norm_num))
    have hbd_sum : |∑ n ∈ Finset.Ico N1 N2, M n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
        4 * C_M / (Real.log (N1 : ℝ)) ^ 9 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ n ∈ Finset.Ico N1 N2,
          |M n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
            (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        intro n hn
        have hn_ge : N1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlogn : Real.log (N1 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hN1_pos (by exact_mod_cast hn_ge)
        have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := hlog1_ge1.trans hlogn
        have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
        have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
        have hlogn1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : n + 1 ≤ n * n := by nlinarith
            exact_mod_cast this.trans_eq (sq n).symm
          calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1_pos this
            _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
        have hdiff_eq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
        rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))]
        have hMn := hM n (by omega)
        have hlog_cmp : (Real.log (N1 : ℝ)) ^ 8 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 11 := by
          have hsq4 : (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
            have : (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogn1_pos.le hlogn1_le 2
            linarith
          have h8 : (Real.log (N1 : ℝ)) ^ 8 ≤ (Real.log (n : ℝ)) ^ 8 := pow_le_pow_left₀ hlog1_pos.le hlogn 8
          have h10_le_11 : (Real.log (n : ℝ)) ^ 10 ≤ (Real.log (n : ℝ)) ^ 11 :=
            pow_le_pow_right₀ hlogn_ge1 (by norm_num)
          calc (Real.log (N1 : ℝ)) ^ 8 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2
              ≤ (Real.log (n : ℝ)) ^ 8 * (4 * (Real.log (n : ℝ)) ^ 2) :=
                mul_le_mul h8 hsq4 (sq_nonneg _) (by positivity)
            _ = 4 * (Real.log (n : ℝ)) ^ 10 := by ring
            _ ≤ 4 * (Real.log (n : ℝ)) ^ 11 := by linarith
        calc |M n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
            ≤ (C_M * (n : ℝ) / (Real.log (n : ℝ)) ^ 11) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hMn (by positivity)
          _ = 4 * C_M / (((n + 1 : ℕ) : ℝ) * (4 * (Real.log (n : ℝ)) ^ 11)) := by field_simp [hn_pos.ne', hn1_pos.ne']
          _ ≤ 4 * C_M / (((n + 1 : ℕ) : ℝ) * ((Real.log (N1 : ℝ)) ^ 8 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hlog_cmp hn1_pos.le)
          _ = (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) := by ring
          _ ≤ (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (htele_step n (by omega)) (by positivity)
      have htele : ∑ n ∈ Finset.Ico N1 N2, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 / Real.log (N1 : ℝ) - 1 / Real.log (N2 : ℝ) :=
        sum_Ico_telescope (fun k => 1 / Real.log (k : ℝ)) hle
      calc ∑ n ∈ Finset.Ico N1 N2, |M n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Finset.Ico N1 N2, (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / Real.log (N1 : ℝ) - 1 / Real.log (N2 : ℝ)) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ (4 * C_M / (Real.log (N1 : ℝ)) ^ 8) * (1 / Real.log (N1 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : 0 ≤ 1 / Real.log (N2 : ℝ) := by positivity
            linarith
        _ = 4 * C_M / (Real.log (N1 : ℝ)) ^ 9 := by ring
    have htri1 := abs_add_le (M N2 / (N2 : ℝ) - M N1 / (N1 : ℝ))
      (∑ n ∈ Finset.Ico N1 N2, M n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
    have htri2 := abs_sub (M N2 / (N2 : ℝ)) (M N1 / (N1 : ℝ))
    have hsum_eq : C_M / (Real.log (N1 : ℝ)) ^ 9 + C_M / (Real.log (N1 : ℝ)) ^ 9 +
        4 * C_M / (Real.log (N1 : ℝ)) ^ 9 = 6 * C_M / (Real.log (N1 : ℝ)) ^ 9 := by ring
    linarith
  have hCauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (max 2 (6 * C_M / ε)))
    refine ⟨max N0 8, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hmn : n ≤ m generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
    have hlogn : max 2 (6 * C_M / ε) < Real.log (n : ℝ) := hN0 n (le_trans (le_max_left _ _) hn)
    have hlog2 : (2 : ℝ) < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogn
    have hlog_eps : 6 * C_M / ε < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogn
    calc |S m - S n| ≤ 6 * C_M / (Real.log (n : ℝ)) ^ 9 := hS_cauchy n m hn8 hmn
      _ ≤ 6 * C_M / Real.log (n : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by linarith)
          have : (Real.log (n : ℝ)) ^ 1 ≤ (Real.log (n : ℝ)) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
          simpa using this
      _ < ε := by rw [div_lt_iff₀ (by linarith)]; exact (div_lt_iff₀ hε).mp hlog_eps |>.trans_eq (mul_comm _ _)
  obtain ⟨L, hSL⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hSL_bd : ∀ N : ℕ, 8 ≤ N → |L - S N| ≤ 6 * C_M / (Real.log (N : ℝ)) ^ 9 := by
    intro N hN8
    have htend : Tendsto (fun m => |S m - S N|) atTop (𝓝 |L - S N|) :=
      (hSL.sub_const (S N)).abs
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun m hm => hS_cauchy N m hN8 hm⟩)
  have hL0 : L = 0 := by
    by_contra hLne
    have hLpos : 0 < |L| := abs_pos.mpr hLne
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hSL (|L| / 4) (by positivity)
    let K := max N0 8
    have hK8 : 8 ≤ K := le_max_right _ _
    have hK_bd : ∀ n : ℕ, K ≤ n → |S n - L| ≤ |L| / 4 := by
      intro n hn
      have h1 := hN0 n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq] at h1; exact h1.le
    have htail_unif : ∀ σ : ℝ, 1 < σ → σ < 2 →
        |(invZeta (σ : ℂ)).re - ∑ n ∈ Finset.Icc 1 K, (μ n : ℝ) * (n : ℝ) ^ (-σ)| ≤ |L| / 2 := by
      intro σ hσ1 hσ2
      have hre : 1 < ((σ : ℝ) : ℂ).re := by simpa using hσ1
      have hterm_re : ∀ n : ℕ, (LSeries.term (fun k => (μ k : ℂ)) (σ : ℂ) n).re = (μ n : ℝ) * (n : ℝ) ^ (-σ) := by
        intro n
        by_cases hn : n = 0
        · simp [LSeries.term, hn, Real.zero_rpow (show -σ ≠ 0 by linarith)]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, ← Complex.ofReal_natCast,
            ← Complex.ofReal_cpow hn_pos.le]
          rw [← Complex.ofReal_inv, ← Real.rpow_neg hn_pos.le, ← Complex.ofReal_intCast,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      have hLSer : (invZeta (σ : ℂ)).re = ∑' n : ℕ, (μ n : ℝ) * (n : ℝ) ^ (-σ) := by
        rw [invZeta_eq_LSeries hre, LSeries, Complex.re_tsum (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre)]
        congr 1; ext n; exact hterm_re n
      have hsum_real : Summable (fun n : ℕ => (μ n : ℝ) * (n : ℝ) ^ (-σ)) := by
        have hs := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre)
        exact hs.congr fun n => by simpa [Complex.reCLM_apply] using hterm_re n
      have htend_ps : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (n : ℝ) ^ (-σ))
          atTop (𝓝 (invZeta (σ : ℂ)).re) := by
        rw [hLSer]
        have h1 := hsum_real.hasSum.tendsto_sum_nat
        refine (h1.comp (tendsto_add_atTop_nat 1)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        dsimp only [Function.comp_apply]
        have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero]; simp
      have hfin_tail : ∀ N : ℕ, K ≤ N →
          |∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (n : ℝ) ^ (-σ) -
            ∑ n ∈ Finset.Icc 1 K, (μ n : ℝ) * (n : ℝ) ^ (-σ)| ≤ |L| / 2 := by
        intro N hKN
        have habel_tail :
            ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * (n : ℝ) ^ (-σ) -
              ∑ n ∈ Finset.Icc 1 K, (μ n : ℝ) * (n : ℝ) ^ (-σ) =
            (S N - L) * (N : ℝ) ^ (1 - σ) - (S K - L) * (K : ℝ) ^ (1 - σ) +
            ∑ n ∈ Finset.Ico K N, (S n - L) * ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) := by
          induction N, hKN using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have h2 : Finset.Ico K (k + 1) = insert k (Finset.Ico K k) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hS_step : S (k + 1) - S k = (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
              simp only [S]; rw [h1, Finset.sum_insert (by simp)]; ring
            have hrpow_id : ((k + 1 : ℕ) : ℝ) ^ (1 - σ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
              rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add hk1_pos, Real.rpow_one]
              field_simp [hk1_pos.ne']
            rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
            have hstep_eq : (μ (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-σ) =
                ((S (k + 1) - L) - (S k - L)) * ((k + 1 : ℕ) : ℝ) ^ (1 - σ) := by
              rw [show (S (k + 1) - L) - (S k - L) = S (k + 1) - S k by ring, hS_step,
                div_mul_eq_mul_div, mul_div_assoc, hrpow_id]
            linarith
        rw [habel_tail]
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hK_rpow : (K : ℝ) ^ (1 - σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ K by omega)) (by linarith)
        have hN_rpow : (N : ℝ) ^ (1 - σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        have hK_nn : 0 ≤ (K : ℝ) ^ (1 - σ) := Real.rpow_nonneg hK_pos.le _
        have hN_nn : 0 ≤ (N : ℝ) ^ (1 - σ) := Real.rpow_nonneg hN_pos.le _
        have hsum_bd : |∑ n ∈ Finset.Ico K N, (S n - L) * ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ))| ≤
            (|L| / 4) * ((K : ℝ) ^ (1 - σ) - (N : ℝ) ^ (1 - σ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have htele : ∑ n ∈ Finset.Ico K N, ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) =
              (K : ℝ) ^ (1 - σ) - (N : ℝ) ^ (1 - σ) :=
            sum_Ico_telescope (fun k => (k : ℝ) ^ (1 - σ)) hKN
          calc ∑ n ∈ Finset.Ico K N, |(S n - L) * ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ))|
              ≤ ∑ n ∈ Finset.Ico K N, (|L| / 4) * ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) := by
                apply Finset.sum_le_sum; intro n hn
                have hnK : K ≤ n := (Finset.mem_Ico.mp hn).1
                have hdec : ((n + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (n : ℝ) ^ (1 - σ) :=
                  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega))
                    (by exact_mod_cast Nat.le_succ n) (by linarith)
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hdec)]
                exact mul_le_mul_of_nonneg_right (hK_bd n hnK) (sub_nonneg.mpr hdec)
            _ = (|L| / 4) * ((K : ℝ) ^ (1 - σ) - (N : ℝ) ^ (1 - σ)) := by rw [← Finset.mul_sum, htele]
        have ht1 := abs_add_le ((S N - L) * (N : ℝ) ^ (1 - σ) - (S K - L) * (K : ℝ) ^ (1 - σ))
          (∑ n ∈ Finset.Ico K N, (S n - L) * ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)))
        have ht2 := abs_sub ((S N - L) * (N : ℝ) ^ (1 - σ)) ((S K - L) * (K : ℝ) ^ (1 - σ))
        rw [abs_mul, abs_of_nonneg hN_nn, abs_mul, abs_of_nonneg hK_nn] at ht2
        have hSN : |S N - L| * (N : ℝ) ^ (1 - σ) ≤ (|L| / 4) * (N : ℝ) ^ (1 - σ) :=
          mul_le_mul_of_nonneg_right (hK_bd N hKN) hN_nn
        have hSK : |S K - L| * (K : ℝ) ^ (1 - σ) ≤ (|L| / 4) * (K : ℝ) ^ (1 - σ) :=
          mul_le_mul_of_nonneg_right (hK_bd K le_rfl) hK_nn
        nlinarith
      exact le_of_tendsto ((htend_ps.sub_const _).abs) (Filter.eventually_atTop.mpr ⟨K, hfin_tail⟩)
    have hinv_tend : Tendsto (fun σ : ℝ => (invZeta (σ : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun σ : ℝ => (invZeta (σ : ℂ)).re) (1 : ℝ) := by
        have hne1 : riemannZeta₁ ((1 : ℝ) : ℂ) ≠ 0 := by simp
        have h1 : ContinuousAt invZeta ((1 : ℝ) : ℂ) := (invZeta_differentiableAt hne1).continuousAt
        have h2 : ContinuousAt (fun σ : ℝ => invZeta (σ : ℂ)) (1 : ℝ) :=
          h1.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
        exact Complex.continuous_re.continuousAt.comp h2
      have hval : (invZeta ((1 : ℝ) : ℂ)).re = 0 := by simp [invZeta]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hfin_tend : Tendsto (fun σ : ℝ => ∑ n ∈ Finset.Icc 1 K, (μ n : ℝ) * (n : ℝ) ^ (-σ))
        (𝓝[>] (1 : ℝ)) (𝓝 (S K)) := by
      have hval : ∑ n ∈ Finset.Icc 1 K, (μ n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) = S K := by
        simp only [S]
        apply Finset.sum_congr rfl; intro n _
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [← hval]
      refine tendsto_finsetSum _ fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
      have hcont : ContinuousAt (fun σ : ℝ => (μ n : ℝ) * (n : ℝ) ^ (-σ)) (1 : ℝ) :=
        continuousAt_const.mul (ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hn_pos.ne'))
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_le : |0 - S K| ≤ |L| / 2 := by
      refine le_of_tendsto ((hinv_tend.sub hfin_tend).abs) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with σ hσ1 hσ2
      exact htail_unif σ hσ1 hσ2
    rw [zero_sub, abs_neg] at hlim_le
    have hSK_L := hK_bd K le_rfl
    have htri : |L| ≤ |S K| + |S K - L| := by
      have := abs_sub (S K) (S K - L); simpa using this
    linarith
  refine ⟨6 * C_M, by positivity, ?_⟩
  intro N hN8
  have h := hSL_bd N hN8
  rwa [hL0, zero_sub, abs_neg] at h

theorem psi_bound :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ N : ℕ, 8 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) - (N : ℝ)| ≤ C_ψ * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  let K22 : ℝ := ((22 : ℕ).factorial : ℝ)
  refine ⟨C_pnt + 2 * (2 ^ 22 * K22), by positivity, ?_⟩
  intro N hN8
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hN_pos]
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpsi_eq : ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) = Chebyshev.psi (N : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi_eq]
  have hθ := hpnt (N : ℝ) hN_ge2
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hsqrt : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 2 * (2 ^ 22 * K22) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have h22 := Erdos1100H1Proof.qU (show 0 < (1 / 2 : ℝ) * Real.log (N : ℝ) by positivity) 22
    have h09 : Real.exp (-((1 / 2 : ℝ) * Real.log (N : ℝ))) = Real.sqrt (N : ℝ) / (N : ℝ) := by
      have h0m : (0 : ℝ) < (N : ℝ) ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
      have h07 : (N : ℝ) ^ ((1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ)) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have h0a : (N : ℝ) ^ ((1 / 2 : ℝ)) / (N : ℝ) = ((N : ℝ) ^ ((1 / 2 : ℝ)))⁻¹ := by
        field_simp [hN_pos.ne', h0m.ne']; rw [sq]; exact h07
      rw [Real.sqrt_eq_rpow, show -((1 / 2 : ℝ) * Real.log (N : ℝ)) = Real.log (N : ℝ) * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hN_pos, Real.rpow_neg hN_pos.le, h0a]
    rw [h09] at h22
    have h0g : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 22 = (Real.log (N : ℝ)) ^ 22 / 2 ^ 22 := by ring
    rw [h0g] at h22
    have h0v : Real.sqrt (N : ℝ) / (N : ℝ) ≤ 2 ^ 22 * K22 / (Real.log (N : ℝ)) ^ 22 := by
      calc Real.sqrt (N : ℝ) / (N : ℝ) ≤ K22 / ((Real.log (N : ℝ)) ^ 22 / 2 ^ 22) := h22
        _ = 2 ^ 22 * K22 / (Real.log (N : ℝ)) ^ 22 := by ring
    calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        = (Real.sqrt (N : ℝ) / (N : ℝ)) * (2 * (N : ℝ) * Real.log (N : ℝ)) := by field_simp [hN_pos.ne']
      _ ≤ (2 ^ 22 * K22 / (Real.log (N : ℝ)) ^ 22) * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h0v (by positivity)
      _ = 2 * (2 ^ 22 * K22) * (N : ℝ) / (Real.log (N : ℝ)) ^ 21 := by
          have : (Real.log (N : ℝ)) ^ 22 = (Real.log (N : ℝ)) ^ 21 * Real.log (N : ℝ) := by ring
          rw [this]; field_simp [hlog_pos.ne']
      _ ≤ 2 * (2 ^ 22 * K22) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hlog_ge1 (by norm_num))
  have hθ9 : C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 10 ≤ C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hlog_ge1 (by norm_num))
  have htri : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤ |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| + |Chebyshev.theta (N : ℝ) - (N : ℝ)| := by
    have := abs_add_le (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) (Chebyshev.theta (N : ℝ) - (N : ℝ))
    simpa using this
  have hsum : 2 * (2 ^ 22 * K22) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 + C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 =
      (C_pnt + 2 * (2 ^ 22 * K22)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by ring
  linarith

end HLMobius



theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 :=
  ⟨HLMobius.psi_bound, HLMobius.sum_moebius_div_bound⟩
