import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1

Proves that the pure deterministic Type Ib Moebius-von Mangoldt-totient singular-series tail
tends to zero as `N -> atTop` once `W = 2 * prod_{q in s} q` contains all primes up to 100.

Proof outline:
1. Quantitative PNT `|psi(N) - N| <= C * N / (log N)^5` from the verified Apache-2.0
   `Erdos1100QuantPNT` module (reused from
   `proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean`,
   originating in `proofs/Erdos1100.erdos_1100.variants.normal_order.R1.H1.lean`, Apache-2.0).
2. Abel summation gives quantitative Mertens `|sum_{m <= N} Lambda(m)/m - (log N + cL)| <= C1 / (log N)^4`.
3. Hyperbola identity + 5/6 contraction at `Y = floor(N^(1/8))` proves `gSum N * log N -> 0`,
   where `gSum N = sum_{d <= N} mu(d) / d`.
4. Coprime recursion `gCop (p*M) z = sum_k p^(-k) gCop M (z / p^k)` yields both
   `gCop M N * log N -> 0` and uniform `|gCop M z| <= C0 * 7^(omega M) * (1/log z + 1/sqrt z)`.
   Expanding `d / phi(d) = sum_{e | d} 1 / phi(e)` gives `hPhi W U * log U -> 0` for
   `hPhi W U = sum_{d <= U, (d, W) = 1} mu(d) / phi(d)`, plus uniform boundedness and
   pointwise decay of `hPhi (p * W) U`.
5. CRT residue counting bounds the truncation/discrepancy error by `O_W(U^(-1/4)) -> 0`,
   and splitting `bd / phi(bd) - 1` for prime powers `b = p^k` decomposes the main term into
   Part A `Lsum_W(U) * (hPhi W U - gCop W U) -> 0` and Part B
   `sum_{p} (sum_{b=p^k <= U} log p / (b (p - 1))) * hPhi (p * W) U -> 0`.
-/

section Erdos1100QuantPNT
/- Proof of Erdos1100.erdos_1100.variants.normal_order.R1.H1. -/namespace Erdos1100H1Proof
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
end Erdos1100QuantPNT

namespace HLTypeIbTail

open Finset Filter Real ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

/- ### Part 1: Quantitative PNT for `ψ(N)` from `Erdos1100QuantPNT` -/

private noncomputable def psiNat (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Λ n

private noncomputable def psiErr (N : ℕ) : ℝ :=
  psiNat N - (N : ℝ)

private noncomputable def Lsum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)

private noncomputable def harm (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

private noncomputable def gSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ)

private noncomputable def gCop (M N : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Nat.Coprime d M), (μ d : ℝ) / (d : ℝ)

private noncomputable def hPhi (M N : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Nat.Coprime d M), (μ d : ℝ) / (d.totient : ℝ)

private lemma psi_sub_x_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |psiErr N| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  refine ⟨C_pnt + 2, by positivity, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hloN : ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [eventually_ge_atTop 3, hloN] with N hN hsmall
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpsi_eq : psiNat N = Chebyshev.psi (N : ℝ) := by
    unfold psiNat
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  unfold psiErr
  rw [hpsi_eq]
  have htheta := hpnt (N : ℝ) hN2
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hN1
  have hlog_pow : (Real.log (N : ℝ)) ^ 5 ≤ (Real.log (N : ℝ)) ^ 10 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have htheta5 : |Chebyshev.theta (N : ℝ) - (N : ℝ)| ≤ C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 :=
    htheta.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow)
  have hsmall' : (Real.log (N : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 : ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ = (Real.log (N : ℝ)) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ = Real.sqrt (N : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), ← Real.sqrt_eq_rpow]
    rwa [h1, h2] at hsmall
  have hdiff5 : |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| ≤
      2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    refine hdiff.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hpow6 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 6 := by ring
    calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5
        = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 6 := by rw [mul_assoc, hpow6]
      _ ≤ 2 * Real.sqrt (N : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
      _ = (N : ℝ) := hsq
      _ ≤ 2 * (N : ℝ) := by linarith
  have htri : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
      |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| + |Chebyshev.theta (N : ℝ) - (N : ℝ)| := by
    have : Chebyshev.psi (N : ℝ) - (N : ℝ) =
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) + (Chebyshev.theta (N : ℝ) - (N : ℝ)) := by
      ring
    rw [this]
    exact abs_add_le _ _
  calc |Chebyshev.psi (N : ℝ) - (N : ℝ)|
      ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
        linarith
    _ = (C_pnt + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring

private lemma psi_sub_x_all :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |psiErr N| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C0, hC0, hev⟩ := psi_sub_x_eventually
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  let B : ℝ := ∑ n ∈ Finset.Icc 2 (N0 + 2),
    |psiErr n| * (Real.log (n : ℝ)) ^ 5 / (n : ℝ)
  refine ⟨C0 + B + 1, by
    have hB : 0 ≤ B := Finset.sum_nonneg fun n hn => by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    linarith, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hbig : N0 ≤ N
  · have hB : 0 ≤ B := Finset.sum_nonneg fun n hn => by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    refine (hN0 N hbig).trans ?_
    gcongr
    linarith
  · have hmem : N ∈ Finset.Icc 2 (N0 + 2) := Finset.mem_Icc.mpr ⟨hN, by omega⟩
    have hle : |psiErr N| * (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ≤ B :=
      Finset.single_le_sum (f := fun n => |psiErr n| * (Real.log (n : ℝ)) ^ 5 / (n : ℝ))
        (fun n hn => by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
          positivity) hmem
    have hB1 : |psiErr N| * (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ≤ C0 + B + 1 := by linarith
    have hB2 : |psiErr N| * (Real.log (N : ℝ)) ^ 5 ≤ (C0 + B + 1) * (N : ℝ) := by
      rwa [div_le_iff₀ hNpos] at hB1
    rwa [le_div_iff₀ (by positivity)]

/- ### Part 2: Elementary telescoping & quantitative Mertens for `Lsum` -/

private lemma log_succ_sub_log_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
    rw [Real.log_div hmpos.ne' hm1pos.ne'] at h
    have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm1pos.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
    rw [Real.log_div hm1pos.ne' hmpos.ne'] at h
    have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      push_cast; field_simp [hmpos.ne']; ring
    linarith

private lemma inv_mul_log_pow5_le_sub (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      1 / (4 * (Real.log (m : ℝ)) ^ 4) - 1 / (4 * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 4) := by
  set a := Real.log (m : ℝ)
  set b := Real.log ((m + 1 : ℕ) : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 < a := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hab : a ≤ b := Real.log_le_log hmpos (by push_cast; linarith)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : 1 ≤ ((m + 1 : ℕ) : ℝ) * (b - a) := by
    have h1 := (log_succ_sub_log_bounds m (by omega)).1
    rwa [div_le_iff₀ hm1pos, mul_comm] at h1
  have hpoly : 4 * a ^ 3 ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
    have h1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    nlinarith [mul_le_mul_of_nonneg_right h2 ha.le, mul_le_mul_of_nonneg_right hab (sq_nonneg a)]
  have hmul1 : 4 * a ^ 3 ≤ ((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by
    calc 4 * a ^ 3 = 1 * (4 * a ^ 3) := (one_mul _).symm
      _ ≤ (((m + 1 : ℕ) : ℝ) * (b - a)) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) :=
          mul_le_mul hba hpoly (by positivity) (by linarith)
  have hmul2 : 4 * a ^ 4 ≤ ((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b := by
    have hfac : ((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b =
        (((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) * b := by ring
    rw [hfac]
    calc 4 * a ^ 4 = (4 * a ^ 3) * a := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) * b :=
          mul_le_mul hmul1 hab ha.le (by positivity)
  have hrhs : 1 / (4 * a ^ 4) - 1 / (4 * b ^ 4) = (b ^ 4 - a ^ 4) / (4 * a ^ 4 * b ^ 4) := by
    field_simp [ha.ne', hb.ne']
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (4 * a ^ 4 * b ^ 4) = (4 * a ^ 4) * b ^ 4 := by ring
    _ ≤ (((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b) * b ^ 4 :=
        mul_le_mul_of_nonneg_right hmul2 (by positivity)
    _ = (b ^ 4 - a ^ 4) * (((m + 1 : ℕ) : ℝ) * b ^ 5) := by ring

private lemma sum_inv_mul_log_pow5_Ico_le (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ m ∈ Finset.Ico N M,
      (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      1 / (4 * (Real.log (N : ℝ)) ^ 4) := by
  let F : ℕ → ℝ := fun k => 1 / (4 * (Real.log (k : ℝ)) ^ 4)
  have hle : ∑ m ∈ Finset.Ico N M,
      (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      ∑ m ∈ Finset.Ico N M, (F m - F (m + 1)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    exact inv_mul_log_pow5_le_sub m (hN.trans (Finset.mem_Ico.mp hm).1)
  have htel : ∀ k : ℕ, N ≤ k → ∑ m ∈ Finset.Ico N k, (F m - F (m + 1)) = F N - F k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring
  refine hle.trans ?_
  rw [htel M hNM]
  have hFM : 0 ≤ F M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hN.trans hNM)
    have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
    positivity
  linarith

private lemma harm_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    harm N ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harm]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    unfold harm at ih ⊢
    rw [hsplit, Finset.sum_insert hnot]
    have hlog := (log_succ_sub_log_bounds k hk).1
    linarith

private lemma harm_sub_log_asymp :
    ∃ γ₀ : ℝ, ∀ N : ℕ, 1 ≤ N → |harm N - Real.log (N : ℝ) - γ₀| ≤ (1 : ℝ) / (N : ℝ) := by
  let a : ℕ → ℝ := fun m => if m = 0 then 0 else
    1 / (m : ℝ) - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
  have ha_nn : ∀ m, 0 ≤ a m := by
    intro m
    by_cases hm : m = 0
    · simp [a, hm]
    · simp only [a, hm, ↓reduceIte]
      linarith [(log_succ_sub_log_bounds m (by omega)).2]
  have ha_le : ∀ m, 1 ≤ m → a m ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    simp only [a, show m ≠ 0 by omega, ↓reduceIte]
    linarith [(log_succ_sub_log_bounds m hm).1]
  have hsum_Ico : ∀ N M : ℕ, 1 ≤ N → N ≤ M →
      ∑ m ∈ Finset.Ico N M, a m ≤ (1 : ℝ) / (N : ℝ) := by
    intro N M hN hNM
    have hle : ∑ m ∈ Finset.Ico N M, a m ≤
        ∑ m ∈ Finset.Ico N M, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun m hm => ha_le m (hN.trans (Finset.mem_Ico.mp hm).1)
    have htel : ∀ k, N ≤ k →
        ∑ m ∈ Finset.Ico N k, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    refine hle.trans ?_
    rw [htel M hNM]
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hsum_a : Summable a := by
    refine summable_of_sum_range_le ha_nn (c := 1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsplit : ∑ m ∈ Finset.range n, a m = a 0 + ∑ m ∈ Finset.Ico 1 n, a m := by
        rw [← Finset.sum_range_add_sum_Ico a (by omega : 1 ≤ n), Finset.sum_range_one]
      rw [hsplit]
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0, zero_add]
      simpa using hsum_Ico 1 n le_rfl hn
  refine ⟨∑' m, a m, fun N hN => ?_⟩
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      harm k - Real.log (k : ℝ) =
        ∑ m ∈ Finset.range k, a m + (1 / (k : ℝ) - (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [harm, a]
    | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hharm : harm (k + 1) = harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
        unfold harm; rw [hsplit, Finset.sum_insert hnot]; ring
      rw [hharm, Finset.sum_range_succ]
      simp only [a, show k ≠ 0 by omega, ↓reduceIte] at ih ⊢
      linarith
  have hhd := hdiff N hN
  have htail : (∑' m, a m) - ∑ m ∈ Finset.range N, a m = ∑' m, a (m + N) := by
    rw [← hsum_a.sum_add_tsum_nat_add N]
    ring
  have htail_nn : 0 ≤ ∑' m, a (m + N) := tsum_nonneg fun m => ha_nn (m + N)
  have htail_le : ∑' m, a (m + N) ≤ 1 / (N : ℝ) := by
    refine Real.tsum_le_of_sum_range_le (fun m => ha_nn (m + N)) fun k => ?_
    have heq : ∑ m ∈ Finset.range k, a (m + N) = ∑ m ∈ Finset.Ico N (N + k), a m := by
      refine Finset.sum_nbij (fun m => m + N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - N, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hy.1⟩
      · intro m _; rfl
    rw [heq]
    exact hsum_Ico N (N + k) hN (by omega)
  have hterm : harm N - Real.log (N : ℝ) - ∑' m, a m =
      1 / (N : ℝ) - ∑' m, a (m + N) := by
    linarith [hhd, htail]
  rw [hterm, abs_le]
  constructor <;> linarith

private lemma Lsum_eq_abel (N : ℕ) (hN : 1 ≤ N) :
    Lsum N = harm N + psiErr N / (N : ℝ) +
      ∑ m ∈ Finset.Ico 1 N, psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Lsum, harm, psiErr, psiNat, ArithmeticFunction.vonMangoldt_apply_one]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hL : Lsum (k + 1) = Lsum k + Λ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      unfold Lsum; rw [hsplit, Finset.sum_insert hnot]; ring
    have hH : harm (k + 1) = harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
      unfold harm; rw [hsplit, Finset.sum_insert hnot]; ring
    have hpsi : psiNat (k + 1) = psiNat k + Λ (k + 1) := by
      unfold psiNat; rw [hsplit, Finset.sum_insert hnot]; ring
    have hLam : Λ (k + 1) = 1 + psiErr (k + 1) - psiErr k := by
      unfold psiErr; rw [hpsi]; push_cast; ring
    rw [hL, ih, hH, Finset.sum_Ico_succ_top hk, hLam]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hk1 ⊢
    field_simp [hk0, hk1]
    ring

private lemma Lsum_asymp :
    ∃ (cL C1 : ℝ), 0 < C1 ∧ ∀ N : ℕ, 2 ≤ N →
      |Lsum N - (Real.log (N : ℝ) + cL)| ≤ C1 / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨C0, hC0, hpsi⟩ := psi_sub_x_all
  obtain ⟨γ₀, hγ⟩ := harm_sub_log_asymp
  let f : ℕ → ℝ := fun m => if m = 0 then 0 else psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
  have hf_bd : ∀ m : ℕ, 2 ≤ m →
      |f m| ≤ C0 * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) * 32 := by
    intro m hm
    simp only [f, show m ≠ 0 by omega, ↓reduceIte]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hlog_ratio : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      have hsq : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; nlinarith
      calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log hm1pos hsq
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have hpow5 : (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 ≤ 32 * (Real.log (m : ℝ)) ^ 5 := by
      calc (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 ≤ (2 * Real.log (m : ℝ)) ^ 5 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))) hlog_ratio 5
        _ = 32 * (Real.log (m : ℝ)) ^ 5 := by ring
    rw [abs_div, abs_of_pos (mul_pos hmpos hm1pos)]
    calc |psiErr m| / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
        ≤ (C0 * (m : ℝ) / (Real.log (m : ℝ)) ^ 5) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (hpsi m hm) (by positivity)
      _ = C0 / (((m + 1 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ 5) := by
          field_simp [hmpos.ne', hm1pos.ne', hlogm.ne']
      _ ≤ C0 * (1 / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) * 32 := by
          have hlog1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
          rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hpow5 (mul_nonneg hC0.le hm1pos.le)]
  have hsum_Ico_abs : ∀ N M : ℕ, 2 ≤ N → N ≤ M →
      ∑ m ∈ Finset.Ico N M, |f m| ≤ 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    intro N M hN hNM
    calc ∑ m ∈ Finset.Ico N M, |f m|
        ≤ ∑ m ∈ Finset.Ico N M,
            (32 * C0) * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have := hf_bd m (hN.trans (Finset.mem_Ico.mp hm).1)
          linarith
      _ = (32 * C0) * ∑ m ∈ Finset.Ico N M,
            (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * C0) * (1 / (4 * (Real.log (N : ℝ)) ^ 4)) := by
          exact mul_le_mul_of_nonneg_left (sum_inv_mul_log_pow5_Ico_le N M hN hNM) (by positivity)
      _ = 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by ring
  have hsum_abs : Summable (fun m => |f m|) := by
    refine summable_of_sum_range_le (fun m => abs_nonneg _)
      (c := |f 1| + 8 * C0 / (Real.log 2) ^ 4) fun n => ?_
    by_cases hn2 : n ≤ 2
    · have hsub : Finset.range n ⊆ {0, 1} := by
        intro x hx; simp only [Finset.mem_range] at hx; simp; omega
      calc ∑ m ∈ Finset.range n, |f m|
          ≤ ∑ m ∈ ({0, 1} : Finset ℕ), |f m| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ = |f 1| := by simp [f]
        _ ≤ |f 1| + 8 * C0 / (Real.log 2) ^ 4 := by
            have : 0 ≤ 8 * C0 / (Real.log 2) ^ 4 := by
              have : 0 < Real.log 2 := Real.log_pos (by norm_num)
              positivity
            linarith
    · have h2n : 2 ≤ n := by omega
      have hsplit : ∑ m ∈ Finset.range n, |f m| =
          (∑ m ∈ Finset.range 2, |f m|) + ∑ m ∈ Finset.Ico 2 n, |f m| :=
        (Finset.sum_range_add_sum_Ico (fun m => |f m|) h2n).symm
      rw [hsplit]
      have hr2 : ∑ m ∈ Finset.range 2, |f m| = |f 1| := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [f]
      rw [hr2]
      have htail := hsum_Ico_abs 2 n le_rfl h2n
      norm_num at htail ⊢
      linarith
  have hsum_f : Summable f := hsum_abs.of_abs
  refine ⟨γ₀ + ∑' m, f m, 24 + 10 * C0, by positivity, fun N hN => ?_⟩
  have hL := Lsum_eq_abel N (by omega)
  have hsum_eq : ∑ m ∈ Finset.Ico 1 N, psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.range N, f m := by
    have hsplit : ∑ m ∈ Finset.range N, f m = f 0 + ∑ m ∈ Finset.Ico 1 N, f m := by
      rw [← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ N), Finset.sum_range_one]
    rw [hsplit, show f 0 = 0 by simp [f], zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
    simp [f, hm1]
  rw [hsum_eq] at hL
  have htail_eq : (∑' m, f m) - ∑ m ∈ Finset.range N, f m = ∑' m, f (m + N) := by
    rw [← hsum_f.sum_add_tsum_nat_add N]; ring
  have htail_bd : |∑' m, f (m + N)| ≤ 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    have h1 : |∑' m, f (m + N)| ≤ ∑' m, |f (m + N)| := by
      have hs : Summable (fun m => |f (m + N)|) := hsum_abs.comp_injective (add_left_injective N)
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun m => f (m + N)) hs
    refine h1.trans ?_
    refine Real.tsum_le_of_sum_range_le (fun m => abs_nonneg _) fun k => ?_
    have heq : ∑ m ∈ Finset.range k, |f (m + N)| = ∑ m ∈ Finset.Ico N (N + k), |f m| := by
      refine Finset.sum_nbij (fun m => m + N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - N, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hy.1⟩
      · intro m _; rfl
    rw [heq]
    exact hsum_Ico_abs N (N + k) hN (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 24 / (Real.log (N : ℝ)) ^ 4 := by
    have hexp := Real.pow_div_factorial_le_exp (Real.log (N : ℝ)) hlog_pos.le 4
    rw [Real.exp_log hNpos] at hexp
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hexp
    rw [div_le_div_iff₀ hNpos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 24)]
  have herr_bd : |psiErr N / (N : ℝ)| ≤ 2 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    rw [abs_div, abs_of_pos hNpos]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := Real.log_le_log (by norm_num) h2
      linarith [Real.log_two_gt_d9]
    calc |psiErr N| / (N : ℝ)
        ≤ (C0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) / (N : ℝ) :=
          div_le_div_of_nonneg_right (hpsi N hN) hNpos.le
      _ = C0 / (Real.log (N : ℝ)) ^ 5 := by field_simp [hNpos.ne']
      _ ≤ 2 * C0 / (Real.log (N : ℝ)) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ) := by ring
          rw [hpow]
          have hC0log : 0 ≤ C0 * (Real.log (N : ℝ)) ^ 4 :=
            mul_nonneg hC0.le (pow_nonneg hlog_pos.le 4)
          nlinarith [mul_le_mul_of_nonneg_left hlog2 hC0log]
  have hdecomp : Lsum N - (Real.log (N : ℝ) + (γ₀ + ∑' m, f m)) =
      (harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ) - ∑' m, f (m + N) := by
    linarith [hL, htail_eq]
  rw [hdecomp]
  have h1 : |harm N - Real.log (N : ℝ) - γ₀| ≤ 24 / (Real.log (N : ℝ)) ^ 4 :=
    (hγ N (by omega)).trans hinv_le
  calc |(harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ) - ∑' m, f (m + N)|
      ≤ |(harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ)| + |∑' m, f (m + N)| :=
        abs_sub _ _
    _ ≤ |harm N - Real.log (N : ℝ) - γ₀| + |psiErr N / (N : ℝ)| + |∑' m, f (m + N)| := by
        linarith [abs_add_le (harm N - Real.log (N : ℝ) - γ₀) (psiErr N / (N : ℝ))]
    _ ≤ 24 / (Real.log (N : ℝ)) ^ 4 + 2 * C0 / (Real.log (N : ℝ)) ^ 4 +
          8 * C0 / (Real.log (N : ℝ)) ^ 4 := by linarith
    _ = (24 + 10 * C0) / (Real.log (N : ℝ)) ^ 4 := by ring

/- ### Part 3: Master Identity, Round 1 (`O(1 / log N)`), and `5/6`-Contraction (`gSum N * log N → 0`) -/

private lemma moebius_mul_log_eq (n : ℕ) :
    (μ n : ℝ) * Real.log (n : ℝ) =
      -(∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Λ x.2) := by
  let f : ArithmeticFunction ℝ := ⟨fun k => (μ k : ℝ) * Real.log (k : ℝ), by simp⟩
  have hf_mul_zeta : f * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    have hconv1 : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k =
        (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
    have hlog_zero : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k * Real.log (k : ℝ) = 0 := by
      rw [hconv1]
      by_cases hk1 : k = 1
      · simp [hk1]
      · simp [ArithmeticFunction.one_apply_ne hk1]
    have hsum_split :
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (k : ℝ) =
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.1 : ℝ) +
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.2 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, zero_mul] at hprod; exact hne hprod.symm)
      have h2 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm)
      have hkcast : (k : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
      rw [hkcast, Real.log_mul h1 h2]
      ring
    have hmu_log : ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.2 : ℝ) = Λ k := by
      have h1 : ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k = Λ k := by
        rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
      rw [ArithmeticFunction.mul_apply] at h1
      simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply] using h1
    have hLHS : ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (k : ℝ) = 0 := by
      have : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k =
          ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) := by
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm
        simp [hx2]
      rw [← Finset.sum_mul, ← this]
      exact hlog_zero
    have hf_apply : (f * (ζ : ArithmeticFunction ℝ)) k =
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.1 : ℝ) := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm
      simp [f, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
    rw [ArithmeticFunction.neg_apply, hf_apply]
    linarith
  have hmain : f = -((μ : ArithmeticFunction ℝ) * Λ) := by
    calc f = f * 1 := (mul_one f).symm
      _ = f * ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = (f * (ζ : ArithmeticFunction ℝ)) * (μ : ArithmeticFunction ℝ) := (mul_assoc _ _ _).symm
      _ = (-Λ) * (μ : ArithmeticFunction ℝ) := by rw [hf_mul_zeta]
      _ = -((μ : ArithmeticFunction ℝ) * Λ) := by
          ext k
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.neg_apply, neg_mul,
            Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Nat.mem_divisorsAntidiagonal] at hx ⊢
            exact ⟨by rw [mul_comm]; exact hx.1, hx.2⟩
          · intro x₁ _ x₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro y hy
            simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hy
            exact ⟨(y.2, y.1), by simp [Nat.mem_divisorsAntidiagonal, mul_comm, hy.1, hy.2], rfl⟩
          · intro x _; ring
  have hval := congrArg (fun g : ArithmeticFunction ℝ => g n) hmain
  simpa [f, ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply] using hval

private lemma abs_gSum_le_two (N : ℕ) : |gSum N| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [gSum]
  have h1 : (1 : ℝ) = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ n ∈ Finset.Icc 2 N, ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn1 : n ≠ 1 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hconv : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n = 0 := by
        rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn1]
      rw [← hconv, ArithmeticFunction.mul_apply]
      rw [Nat.sum_divisorsAntidiagonal (fun d e => ((μ : ArithmeticFunction ℝ) d) * ((ζ : ArithmeticFunction ℝ) e))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : n / d ≠ 0 := by
        have hle := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd)
        have hd0 := Nat.pos_of_mem_divisors hd
        exact Nat.div_ne_zero_iff.mpr ⟨hd0.ne', hle⟩
      simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, hdpos]
    simp [hrest]
  have hinter : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
    have hLHS : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors), (μ p.2 : ℝ) := by
      rw [Finset.sum_sigma']
    have hRHS : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) =
        ∑ q ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)), (μ q.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      ring
    rw [hLHS, hRHS]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hp1, hpN⟩, hdvd, _⟩ := hp
      have hd0 : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
      refine ⟨⟨hd0, hdle.trans hpN⟩, ⟨Nat.div_pos hdle hd0, Nat.div_le_div_right hpN⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.1 / p₁.2 * p₁.2 := (Nat.div_mul_cancel hp₁.2.1).symm
          _ = p₂.1 / p₂.2 * p₂.2 := by rw [hq, h2]
          _ = p₂.1 := Nat.div_mul_cancel hp₂.2.1
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hle : q.1 * q.2 ≤ N := by
          calc q.1 * q.2 ≤ q.1 * (N / q.1) := Nat.mul_le_mul_left _ hq.2.2
            _ ≤ N := Nat.mul_div_le N q.1
        refine ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hle⟩, dvd_mul_right _ _, (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hq.1.1))
    · intro p _; rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiff : |(N : ℝ) * gSum N - 1| ≤ (N : ℝ) := by
    rw [h1, hinter]
    unfold gSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 N, ((N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hfac : (N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ) =
              (μ d : ℝ) * ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)) := by ring
          rw [hfac, abs_mul]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          have hfrac : |(N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)| ≤ 1 := by
            have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]
              exact_mod_cast Nat.div_mul_le_self N d
            have hlt : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
              rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
              have hnat : N ≤ (1 + N / d) * d := by
                have h := Nat.div_add_mod N d
                have hm := Nat.mod_lt N (Finset.mem_Icc.mp hd).1
                nlinarith
              exact_mod_cast hnat
            rw [abs_of_nonneg (by linarith)]
            exact hlt
          nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ))]
      _ = (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hmul : (N : ℝ) * |gSum N| ≤ 2 * (N : ℝ) := by
    have htri := abs_add_le ((N : ℝ) * gSum N - 1) 1
    simp only [sub_add_cancel, abs_one] at htri
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) * |gSum N| = |(N : ℝ)| * |gSum N| := by rw [abs_of_pos hNpos]
      _ = |(N : ℝ) * gSum N| := (abs_mul _ _).symm
      _ ≤ 2 * (N : ℝ) := by linarith
  nlinarith

private lemma sum_moebius_log_div_hyperbola (N Y : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      -(∑ d ∈ Finset.Icc 1 (N / Y), (μ d : ℝ) / (d : ℝ) * Lsum (N / d)) -
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum (N / Y)) := by
  let X := N / Y
  have hLHS : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      -(∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
          ((μ x.1 : ℝ) / (x.1 : ℝ)) * (Λ x.2 / (x.2 : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [moebius_mul_log_eq n, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hn_eq : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
    rw [hn_eq]; ring
  let P : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have hP_eq : ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
      ((μ x.1 : ℝ) / (x.1 : ℝ)) * (Λ x.2 / (x.2 : ℝ)) =
      ∑ p ∈ P, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => s.2) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hs
      obtain ⟨⟨hs1, hsN⟩, hprod, _⟩ := hs
      have h1 : 1 ≤ s.2.1 := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hprod; omega)
      have h2 : 1 ≤ s.2.2 := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hprod; omega)
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hs₁ hs₂
      have hfst : s₁.2.1 = s₂.2.1 := congrArg Prod.fst heq
      have hsnd : s₁.2.2 = s₂.2.2 := congrArg Prod.snd heq
      have h1 : s₁.1 = s₂.1 := by rw [← hs₁.2.1, ← hs₂.2.1, hfst, hsnd]
      exact Sigma.ext h1 (heq_of_eq heq)
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨p.1 * p.2, p⟩, ?_, rfl⟩
      have hpos : 0 < p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
      simp [Nat.mem_divisorsAntidiagonal,
        Nat.succ_le_of_lt hpos, hp.2, hpos.ne']
    · intro s _; rfl
  let P1 := P.filter (fun p => p.1 ≤ X)
  let P2 := P.filter (fun p => ¬ p.1 ≤ X)
  have hP_split : ∑ p ∈ P, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      (∑ p ∈ P1, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ))) +
      ∑ p ∈ P2, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 ≤ X) _).symm
  have hP1 : ∑ p ∈ P1, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) := by
    have hR : ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) =
        ∑ s ∈ (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (N / d)),
          ((μ s.1 : ℝ) / (s.1 : ℝ)) * (Λ s.2 / (s.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => by unfold Lsum; rw [Finset.mul_sum]
    rw [hR]
    refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hs
      refine ⟨(s.1, s.2), ?_, rfl⟩
      simp only [P1, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hprod : s.1 * s.2 ≤ N := by
        calc s.1 * s.2 ≤ s.1 * (N / s.1) := Nat.mul_le_mul_left _ hs.2.2
          _ ≤ N := Nat.mul_div_le N s.1
      have hXle : X ≤ N := Nat.div_le_self N Y
      exact ⟨⟨⟨⟨hs.1.1, hs.1.2.trans hXle⟩, ⟨hs.2.1, hs.2.2.trans (Nat.div_le_self N s.1)⟩⟩, hprod⟩, hs.1.2⟩
    · intro p _; rfl
  have hP2 : ∑ p ∈ P2, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) := by
    have hR : ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) =
        ∑ s ∈ (Finset.Icc 1 (Y - 1)).sigma (fun m => Finset.Ioc X (N / m)),
          ((μ s.2 : ℝ) / (s.2 : ℝ)) * (Λ s.1 / (s.1 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmY : m ≤ Y := by have := (Finset.mem_Icc.mp hm).2; omega
      have hXle : X ≤ N / m := Nat.div_le_div_left hmY hm1
      have hdiff : gSum (N / m) - gSum X = ∑ d ∈ Finset.Ioc X (N / m), (μ d : ℝ) / (d : ℝ) := by
        unfold gSum
        have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X (N / m)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
          omega
        have hunion : Finset.Icc 1 (N / m) = Finset.Icc 1 X ∪ Finset.Ioc X (N / m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_or_gt x X with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hXle⟩
            · exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hR]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
      have hXlt : X < p.1 := by omega
      have hNlt : N < p.1 * Y := (Nat.div_lt_iff_lt_mul hY).mp hXlt
      have hm_lt : p.2 < Y := by nlinarith [hp.1.2]
      refine ⟨⟨hp.1.1.2.1, by omega⟩, ⟨hXlt, (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hs
      refine ⟨(s.2, s.1), ?_, rfl⟩
      simp only [P2, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hprod : s.2 * s.1 ≤ N := (Nat.le_div_iff_mul_le hs.1.1).mp hs.2.2
      have hXpos : 1 ≤ X := Nat.div_pos hYN hY
      refine ⟨⟨⟨⟨by omega, hs.2.2.trans (Nat.div_le_self N s.1)⟩,
        ⟨hs.1.1, by omega⟩⟩, hprod⟩, by omega⟩
    · intro p _; rfl
  rw [hLHS, hP_eq, hP_split, hP1, hP2]
  ring

private lemma abel_moebius_log (X N : ℕ) (hX : 1 ≤ X) (hXN : X ≤ N) :
    ∑ n ∈ Finset.Ioc X N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      (gSum N - gSum X) * Real.log (N : ℝ) -
      ∑ n ∈ Finset.Ioc X (N - 1),
        (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  induction N, hXN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc X (X - 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    simp
  | succ k hk ih =>
    have hIoc1 : Finset.Ioc X (k + 1) = insert (k + 1) (Finset.Ioc X k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc X k := by simp
    have hstep : gSum (k + 1) - gSum k = (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold gSum
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]; ring
    rw [hIoc1, Finset.sum_insert hnot1, ih]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h0 : Finset.Ioc X (X - 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      have h1 : Finset.Ioc X X = ∅ := by simp
      simp only [Nat.add_sub_cancel, h0, h1, Finset.sum_empty, sub_zero, sub_self, zero_mul, add_zero]
      have : (μ (X + 1) : ℝ) * Real.log ((X + 1 : ℕ) : ℝ) / ((X + 1 : ℕ) : ℝ) =
          (gSum (X + 1) - gSum X) * Real.log ((X + 1 : ℕ) : ℝ) := by
        rw [hstep]; ring
      exact this
    · have hIoc2 : Finset.Ioc X k = insert k (Finset.Ioc X (k - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ioc X (k - 1) := by simp; omega
      rw [Nat.add_sub_cancel, hIoc2, Finset.sum_insert hnot2]
      have hterm : (μ (k + 1) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
          (gSum (k + 1) - gSum k) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [hstep]; ring
      rw [hterm]
      ring

private lemma master_identity (cL : ℝ) (N Y : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    let X := N / Y
    let Etilde := fun d : ℕ =>
      Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)
    gSum N * Real.log (N : ℝ) =
      -cL * gSum X +
      ∑ n ∈ Finset.Ioc X (N - 1),
        (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) -
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Etilde d := by
  intro X Etilde
  have hX1 : 1 ≤ X := Nat.div_pos hYN hY
  have hXN : X ≤ N := Nat.div_le_self N Y
  have hhyp := sum_moebius_log_div_hyperbola N Y hY hYN
  have hsplit_LHS : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      (∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) +
      ∑ n ∈ Finset.Ioc X N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X N) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hu : Finset.Icc 1 N = Finset.Icc 1 X ∪ Finset.Ioc X N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hu, Finset.sum_union hdisj]
  have hL_expand :
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) =
        (Real.log (N : ℝ) + cL) * gSum X -
        (∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) +
        ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Etilde d := by
    unfold gSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by simp only [Etilde]; ring
  have habel := abel_moebius_log X N hX1 hXN
  linarith

private lemma Etilde_bound (cL C1 : ℝ) (_hC1 : 0 < C1)
    (hL : ∀ n : ℕ, 2 ≤ n → |Lsum n - (Real.log (n : ℝ) + cL)| ≤ C1 / (Real.log (n : ℝ)) ^ 4)
    (N d : ℕ) (hd : 1 ≤ d) (hNd : 2 ≤ N / d) :
    |Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)| ≤
      (C1 + 24) / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqpos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N / d by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := hNd.trans (Nat.div_le_self N d)
    exact_mod_cast (show 0 < N by omega)
  have hlogq : 0 < Real.log ((N / d : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N / d by omega))
  have hlog_err : |Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))| ≤
      1 / ((N / d : ℕ) : ℝ) := by
    rw [← Real.log_div hNpos.ne' hdpos.ne']
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self N d
    have hlt : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hdpos]
      have : N ≤ (N / d + 1) * d := by
        have h := Nat.div_add_mod N d; have hm := Nat.mod_lt N hd; nlinarith
      exact_mod_cast this
    have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) :=
      Real.log_le_log hqpos hle
    rw [abs_of_nonpos (by linarith), neg_sub]
    calc Real.log ((N : ℝ) / (d : ℝ)) - Real.log ((N / d : ℕ) : ℝ)
        ≤ Real.log (((N / d : ℕ) : ℝ) + 1) - Real.log ((N / d : ℕ) : ℝ) := by
          linarith [Real.log_le_log (div_pos hNpos hdpos) hlt]
      _ ≤ 1 / ((N / d : ℕ) : ℝ) := by
          have := (log_succ_sub_log_bounds (N / d) (by omega)).2
          push_cast at this
          exact this
  have hinv_le : 1 / ((N / d : ℕ) : ℝ) ≤ 24 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
    have hexp := Real.pow_div_factorial_le_exp (Real.log ((N / d : ℕ) : ℝ)) hlogq.le 4
    rw [Real.exp_log hqpos] at hexp
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hexp
    rw [div_le_div_iff₀ hqpos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 24)]
  have hdecomp : Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL) =
      (Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)) +
      (Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))) := by ring
  rw [hdecomp]
  calc |(Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)) +
          (Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ)))|
      ≤ |Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)| +
        |Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))| := abs_add_le _ _
    _ ≤ C1 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 + 24 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
        linarith [hL (N / d) hNd]
    _ = (C1 + 24) / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by ring

private lemma dyadic_shell_inv_sum_le_two (N k : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Nat.log 2 (N / d) = k), (1 : ℝ) / (d : ℝ) ≤ 2 := by
  let Sk := (Finset.Icc 1 N).filter (fun d => Nat.log 2 (N / d) = k)
  rcases Sk.eq_empty_or_nonempty with hemp | _
  · simp [Sk, hemp]
  have hlo : ∀ d ∈ Sk, (N : ℝ) / (2 ^ (k + 1) : ℝ) < (d : ℝ) := by
    intro d hd
    have hdS := (Finset.mem_filter.mp hd).1
    have hlogk := (Finset.mem_filter.mp hd).2
    have hdpos : 0 < d := (Finset.mem_Icc.mp hdS).1
    have hlt : N / d < 2 ^ (k + 1) := by
      rw [← hlogk]; exact Nat.lt_pow_succ_log_self (by norm_num) (N / d)
    have hNlt : N < d * 2 ^ (k + 1) := by
      have := (Nat.div_lt_iff_lt_mul hdpos).mp hlt
      rwa [mul_comm] at this
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hNlt
  have hhi : ∀ d ∈ Sk, d ≤ N / 2 ^ k := by
    intro d hd
    have hdS := (Finset.mem_filter.mp hd).1
    have hlogk := (Finset.mem_filter.mp hd).2
    have hdpos : 0 < d := (Finset.mem_Icc.mp hdS).1
    have hqpos : 0 < N / d := Nat.div_pos (Finset.mem_Icc.mp hdS).2 hdpos
    have hge : 2 ^ k ≤ N / d := by
      rw [← hlogk]; exact Nat.pow_log_le_self 2 hqpos.ne'
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      calc d * 2 ^ k ≤ d * (N / d) := Nat.mul_le_mul_left _ hge
        _ ≤ N := Nat.mul_div_le N d)
  have hcard : Sk.card ≤ N / 2 ^ k := by
    have hsub : Sk ⊆ Finset.Icc 1 (N / 2 ^ k) := fun d hd =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, hhi d hd⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  calc ∑ d ∈ Sk, (1 : ℝ) / (d : ℝ)
      ≤ ∑ _d ∈ Sk, (2 ^ (k + 1) : ℝ) / (N : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hdpos : (0 : ℝ) < (d : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        rw [div_le_div_iff₀ hdpos hNpos]
        have := (div_lt_iff₀ (by positivity)).mp (hlo d hd)
        linarith
    _ = (Sk.card : ℝ) * ((2 ^ (k + 1) : ℝ) / (N : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N / 2 ^ k : ℕ) : ℝ) * ((2 ^ (k + 1) : ℝ) / (N : ℝ)) := by
        gcongr
    _ ≤ ((N : ℝ) / (2 ^ k : ℝ)) * ((2 ^ (k + 1) : ℝ) / (N : ℝ)) := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N (2 ^ k)
    _ = 2 := by
        have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [pow_succ]; field_simp [hNpos, h2k]

private lemma sum_inv_pow4_Ico_le_two (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (k : ℝ) ^ 4 ≤ 2 := by
  by_cases hK2 : K ≤ 1
  · have : Finset.Ico 1 K = ∅ := Finset.Ico_eq_empty_of_le hK2
    simp [this]
  · have hsp : ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (k : ℝ) ^ 4 =
        1 + ∑ k ∈ Finset.Ico 2 K, (1 : ℝ) / (k : ℝ) ^ 4 := by
      rw [← Finset.sum_Ico_consecutive (f := fun k => (1 : ℝ) / (k : ℝ) ^ 4)
        (by omega : 1 ≤ 2) (by omega : 2 ≤ K)]
      have h12 : ∑ k ∈ Finset.Ico (1 : ℕ) 2, (1 : ℝ) / (k : ℝ) ^ 4 = 1 := by
        rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
        simp
      rw [h12]
    rw [hsp]
    have hle2 : ∑ k ∈ Finset.Ico 2 K, (1 : ℝ) / (k : ℝ) ^ 4 ≤
        ∑ k ∈ Finset.Ico 2 K, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hsub]
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1pos : 0 < (k : ℝ) - 1 := by linarith
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        field_simp [hkpos.ne', hk1pos.ne']; ring
      rw [hdiff]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hk_sq : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk_pow4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by gcongr
          _ = (k : ℝ) ^ 4 := by ring
      linarith
    have htel : ∀ M, 2 ≤ M →
        ∑ k ∈ Finset.Ico 2 M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          1 - 1 / ((M - 1 : ℕ) : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih, Nat.add_sub_cancel]
        ring
    have htelK := htel K (by omega)
    have hnn : (0 : ℝ) ≤ 1 / ((K - 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma round1_gSum_bound :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ N : ℕ, 2 ≤ N → |gSum N| * Real.log (N : ℝ) ≤ B0 := by
  obtain ⟨cL, C1, hC1, hL⟩ := Lsum_asymp
  let C2 : ℝ := max (C1 + 24) (|cL| + 2)
  have hC2pos : 0 < C2 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨2 * |cL| + 60 * C2, by positivity, fun N hN => ?_⟩
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hm := master_identity cL N 1 le_rfl (by omega)
  simp only [Nat.div_one, Nat.sub_self] at hm
  have hIoc_empty : Finset.Ioc N (N - 1) = ∅ := by
    ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  have hIcc_empty : Finset.Icc 1 0 = ∅ := by simp
  rw [hIoc_empty, hIcc_empty, Finset.sum_empty, Finset.sum_empty] at hm
  have hsum_bd : |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))| ≤ 60 * C2 := by
    let fE : ℕ → ℝ := fun d => Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)
    have htri : |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) * fE d| ≤
        ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * |fE d| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      rw [abs_mul, abs_div, abs_of_pos hdpos]
      have hmu : |(μ d : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      gcongr
    refine htri.trans ?_
    let S := Finset.Icc 1 N
    let K := Nat.log 2 N + 1
    have hcover : S ⊆ (Finset.range K).biUnion (fun k => S.filter (fun d => Nat.log 2 (N / d) = k)) := by
      intro d hd
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 (N / d), Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
      have := Nat.log_mono_right (b := 2) (Nat.div_le_self N d)
      omega
    have hsum_bi : ∑ d ∈ S, (1 / (d : ℝ)) * |fE d| ≤
        ∑ k ∈ Finset.range K, ∑ d ∈ S.filter (fun d => Nat.log 2 (N / d) = k), (1 / (d : ℝ)) * |fE d| := by
      have h1 : ∑ d ∈ S, (1 / (d : ℝ)) * |fE d| ≤
          ∑ d ∈ (Finset.range K).biUnion (fun k => S.filter (fun d => Nat.log 2 (N / d) = k)),
            (1 / (d : ℝ)) * |fE d| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      refine h1.trans (le_of_eq (Finset.sum_biUnion ?_))
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hij ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    refine hsum_bi.trans ?_
    have hshell : ∀ k ∈ Finset.range K,
        ∑ d ∈ S.filter (fun d => Nat.log 2 (N / d) = k), (1 / (d : ℝ)) * |fE d| ≤
          if k = 0 then 2 * C2 else 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4) := by
      intro k _
      let Sk := S.filter (fun d => Nat.log 2 (N / d) = k)
      have hcard_inv : ∑ d ∈ Sk, (1 : ℝ) / (d : ℝ) ≤ 2 := dyadic_shell_inv_sum_le_two N k (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        calc ∑ d ∈ Sk, (1 / (d : ℝ)) * |fE d|
            ≤ ∑ d ∈ Sk, (1 / (d : ℝ)) * C2 := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdS := (Finset.mem_filter.mp hd).1
              have hlog0 := (Finset.mem_filter.mp hd).2
              have hd1 := (Finset.mem_Icc.mp hdS).1
              have hdN := (Finset.mem_Icc.mp hdS).2
              have hq1 : N / d = 1 := by
                have hpos : 0 < N / d := Nat.div_pos hdN hd1
                have hlt : N / d < 2 := by
                  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N / d)
                  simpa [hlog0] using this
                omega
              have hfE_le : |fE d| ≤ C2 := by
                simp only [fE, hq1, Lsum, Finset.Icc_self, Finset.sum_singleton,
                  ArithmeticFunction.vonMangoldt_apply_one, zero_div, zero_sub, abs_neg]
                have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
                have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
                have hle1 : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
                have hlt2 : (N : ℝ) < 2 * (d : ℝ) := by
                  have : N < 2 * d := by
                    have h := Nat.div_add_mod N d; rw [hq1, mul_one] at h; have hm := Nat.mod_lt N hd1; omega
                  exact_mod_cast this
                have hlog_nd : 0 ≤ Real.log (N : ℝ) - Real.log (d : ℝ) ∧
                    Real.log (N : ℝ) - Real.log (d : ℝ) ≤ 1 := by
                  rw [← Real.log_div hNpos.ne' hdpos.ne']
                  refine ⟨Real.log_nonneg (by rw [one_le_div hdpos]; exact hle1), ?_⟩
                  calc Real.log ((N : ℝ) / (d : ℝ)) ≤ (N : ℝ) / (d : ℝ) - 1 :=
                        Real.log_le_sub_one_of_pos (div_pos hNpos hdpos)
                    _ ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hdpos]; linarith
                have htri2 := abs_add_le (Real.log (N : ℝ) - Real.log (d : ℝ)) cL
                have hlog_abs : |Real.log (N : ℝ) - Real.log (d : ℝ)| ≤ 1 := by
                  rw [abs_of_nonneg hlog_nd.1]; exact hlog_nd.2
                have hC2_2 : |cL| + 2 ≤ C2 := le_max_right _ _
                linarith
              exact mul_le_mul_of_nonneg_left hfE_le (by positivity)
          _ = (∑ d ∈ Sk, (1 : ℝ) / (d : ℝ)) * C2 := by rw [← Finset.sum_mul]
          _ ≤ 2 * C2 := by gcongr
      · simp only [hk0, ↓reduceIte]
        have hk1 : 1 ≤ k := by omega
        calc ∑ d ∈ Sk, (1 / (d : ℝ)) * |fE d|
            ≤ ∑ d ∈ Sk, (1 / (d : ℝ)) * (C2 / (((k : ℝ) * Real.log 2) ^ 4)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdS := (Finset.mem_filter.mp hd).1
              have hlogk := (Finset.mem_filter.mp hd).2
              have hd1 := (Finset.mem_Icc.mp hdS).1
              have hdN := (Finset.mem_Icc.mp hdS).2
              have hqpos : 0 < N / d := Nat.div_pos hdN hd1
              have h2k : 2 ^ k ≤ N / d := by rw [← hlogk]; exact Nat.pow_log_le_self 2 hqpos.ne'
              have hq2 : 2 ≤ N / d := (show 2 ≤ 2 ^ k from by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1).trans h2k
              have hE := Etilde_bound cL C1 hC1 hL N d hd1 hq2
              have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log ((N / d : ℕ) : ℝ) := by
                have h1 : ((2 : ℝ) ^ k) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast h2k
                calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
                  _ ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_le_log (by positivity) h1
              have hkl_pos : 0 < (k : ℝ) * Real.log 2 :=
                mul_pos (by exact_mod_cast hk1) (Real.log_pos (by norm_num))
              have hpow_le : ((k : ℝ) * Real.log 2) ^ 4 ≤ (Real.log ((N / d : ℕ) : ℝ)) ^ 4 :=
                pow_le_pow_left₀ hkl_pos.le hlog_ge 4
              exact mul_le_mul_of_nonneg_left
                (hE.trans (div_le_div₀ hC2pos.le (le_max_left _ _) (by positivity) hpow_le))
                (by positivity)
          _ = (∑ d ∈ Sk, (1 : ℝ) / (d : ℝ)) * (C2 / (((k : ℝ) * Real.log 2) ^ 4)) := by
              rw [← Finset.sum_mul]
          _ ≤ 2 * (C2 / (((k : ℝ) * Real.log 2) ^ 4)) := by gcongr
          _ ≤ 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4) := by
              have hkl_pos : 0 < (k : ℝ) * Real.log 2 :=
                mul_pos (by exact_mod_cast hk1) (Real.log_pos (by norm_num))
              rw [mul_div_assoc']; gcongr; linarith
    refine (Finset.sum_le_sum hshell).trans ?_
    have hsplit : ∑ k ∈ Finset.range K,
        (if k = 0 then 2 * C2 else 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4)) =
        2 * C2 + ∑ k ∈ Finset.Ico 1 K, 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4) := by
      rw [← Finset.sum_range_add_sum_Ico
        (fun k => if k = 0 then 2 * C2 else 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4)) (by omega : 1 ≤ K)]
      simp only [Finset.sum_range_one, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [this]
    rw [hsplit]
    have hlog2_4 : (1 / 5 : ℝ) ≤ (Real.log 2) ^ 4 := by
      have hsq : (0.47 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith [Real.log_two_gt_d9]
      have h4 : (Real.log 2) ^ 4 = ((Real.log 2) ^ 2) ^ 2 := by ring
      rw [h4]; nlinarith
    have hsum_scaled : ∑ k ∈ Finset.Ico 1 K, 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4) ≤ 40 * C2 := by
      have hrew : ∑ k ∈ Finset.Ico 1 K, 4 * C2 / (((k : ℝ) * Real.log 2) ^ 4) =
          (4 * C2 / (Real.log 2) ^ 4) * ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (k : ℝ) ^ 4 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
      rw [hrew]
      have hcoef : 4 * C2 / (Real.log 2) ^ 4 ≤ 20 * C2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hlog2_4 (show (0 : ℝ) ≤ 20 * C2 by positivity)]
      calc (4 * C2 / (Real.log 2) ^ 4) * ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (k : ℝ) ^ 4
          ≤ (20 * C2) * 2 := mul_le_mul hcoef (sum_inv_pow4_Ico_le_two K)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 40 * C2 := by ring
    linarith
  have habs_g : |gSum N * Real.log (N : ℝ)| = |gSum N| * Real.log (N : ℝ) := by
    rw [abs_mul, abs_of_pos hlogN]
  rw [← habs_g, hm]
  simp only [add_zero, sub_zero]
  have h1 := abs_sub (-cL * gSum N) (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)))
  have h2 : |-cL * gSum N| ≤ 2 * |cL| := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left (abs_gSum_le_two N) (abs_nonneg cL)).trans_eq (mul_comm _ _)
  linarith

private lemma sqrt8_bounds_eventually (N1 : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
      3 ≤ Y ∧ N1 ≤ N / Y ∧
      (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / Y : ℕ) : ℝ) ∧
      (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
  refine (eventually_ge_atTop (max (2 ^ 32) ((2 * N1 + 4) ^ 2))).mono fun N hN => ?_
  dsimp only
  let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  have hN32 : 2 ^ 32 ≤ N := (le_max_left _ _).trans hN
  have hY4 : 4 ≤ Y := by
    have h1 : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
    have h2 : 2 ^ 8 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt'.mpr (by omega)
    have h3 : 2 ^ 4 ≤ Y := Nat.le_sqrt'.mpr (by omega)
    omega
  have hY8_le : Y ^ 8 ≤ N := by
    have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
    have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
    have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
    calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
      _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
      _ ≤ N := h3
  have hN_lt_2Y8 : N < (2 * Y) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt N) < (Y + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt N))
    have h2 : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.sqrt N)
    have h3 : N < (Nat.sqrt N + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' N
    have h2' : Nat.sqrt N + 1 ≤ ((Y + 1) ^ 2) ^ 2 := h2.trans_le (Nat.pow_le_pow_left h1 2)
    have h3' : N < (((Y + 1) ^ 2) ^ 2) ^ 2 := h3.trans_le (Nat.pow_le_pow_left h2' 2)
    calc N < (((Y + 1) ^ 2) ^ 2) ^ 2 := h3'
      _ = (Y + 1) ^ 8 := by ring
      _ ≤ (2 * Y) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hY_le_sq : Y ^ 2 ≤ N :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hY8_le
  have hNY_ge_N1 : N1 ≤ N / Y := by
    have hN_sq : (2 * N1 + 4) ^ 2 ≤ N := (le_max_right _ _).trans hN
    have hY_le_sqrt : Y ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hY_le_sq
    have hsq_ge : 2 * N1 + 4 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN_sq
    have : Y * N1 ≤ N :=
      (Nat.mul_le_mul hY_le_sqrt (by omega)).trans (Nat.sqrt_le N)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
  have hX_pow4 : N ^ 3 ≤ (N / Y) ^ 4 := by
    have hY4_le : Y ^ 4 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc Y ^ 4 * Y ^ 4 = Y ^ 8 := by ring
        _ ≤ N := hY8_le
    have hY_le_N2 : 2 * Y ≤ N := by
      have : Y ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hY_le_sq
      have hsq4 : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
      have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      nlinarith
    have hNY_mul : N ≤ 2 * Y * (N / Y) := by
      have h := Nat.div_add_mod N Y
      have hm : N % Y < Y := Nat.mod_lt N (by omega)
      have hdiv_ge : 1 ≤ N / Y := Nat.div_pos (by omega) (by omega)
      nlinarith
    have hsq16 : 16 * Y ^ 4 ≤ N := by
      have hsqN : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
      have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      nlinarith
    have hpow_step : N ^ 4 ≤ 16 * Y ^ 4 * (N / Y) ^ 4 := by
      calc N ^ 4 ≤ (2 * Y * (N / Y)) ^ 4 := Nat.pow_le_pow_left hNY_mul 4
        _ = 16 * Y ^ 4 * (N / Y) ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left (by
      calc N * N ^ 3 = N ^ 4 := by ring
        _ ≤ 16 * Y ^ 4 * (N / Y) ^ 4 := hpow_step
        _ ≤ N * (N / Y) ^ 4 := Nat.mul_le_mul_right _ hsq16) (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogX : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / Y : ℕ) : ℝ) := by
    have h1 : ((N : ℝ) ^ 3) ≤ (((N / Y : ℕ) : ℝ) ^ 4) := by exact_mod_cast hX_pow4
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hlogY : (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 : (N : ℝ) ≤ ((2 : ℝ) * (Y : ℝ)) ^ 8 := by exact_mod_cast hN_lt_2Y8.le
    have h2 := Real.log_le_log hNpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    have hlogY_ge : 2 * Real.log 2 ≤ Real.log (Y : ℝ) := by
      have : ((2 : ℝ) ^ 2) ≤ (Y : ℝ) := by exact_mod_cast (show 2 ^ 2 ≤ Y by omega)
      calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (Y : ℝ) := Real.log_le_log (by norm_num) this
    push_cast at h2; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨by omega, hNY_ge_N1, hlogX, hlogY⟩

private lemma gSum_contraction_step {B : ℝ} (hB : 0 < B)
    (hprev : ∃ N1 : ℕ, 2 ≤ N1 ∧ ∀ n : ℕ, N1 ≤ n → |gSum n| * Real.log (n : ℝ) ≤ B) :
    ∃ N2 : ℕ, 2 ≤ N2 ∧ ∀ N : ℕ, N2 ≤ N → |gSum N| * Real.log (N : ℝ) ≤ (5 / 6 : ℝ) * B := by
  obtain ⟨cL, C1, hC1, hL⟩ := Lsum_asymp
  obtain ⟨N1, hN1_2, hN1⟩ := hprev
  let C3 : ℝ := |cL| + C1 / (Real.log 2) ^ 4
  have hlo1 : ∀ᶠ N : ℕ in atTop,
      ((4 / 3 : ℝ) * |cL| * B + (8 / 3 : ℝ) * B * C3) / Real.log (N : ℝ) +
        (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 ≤ (1 / 6 : ℝ) * B := by
    have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun N : ℕ =>
        ((4 / 3 : ℝ) * |cL| * B + (8 / 3 : ℝ) * B * C3) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    have ht2 : Tendsto (fun N : ℕ =>
        (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) atTop (𝓝 0) := by
      have haux : Tendsto (fun t : ℝ => (1 + t) * (C1 + 24) / ((1 / 16 : ℝ) * t) ^ 4) atTop (𝓝 0) := by
        have hrew : ∀ᶠ t : ℝ in atTop,
            (1 + t) * (C1 + 24) / ((1 / 16 : ℝ) * t) ^ 4 =
              (65536 * (C1 + 24)) * (1 / t ^ 4 + 1 / t ^ 3) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']; ring
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        have h4 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 4) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        have h3 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        simpa using (h4.add h3).const_mul (65536 * (C1 + 24))
      exact haux.comp hlog_inf
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    exact hsum.eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h => le_of_lt h
  have hev := (hlo1.and (sqrt8_bounds_eventually N1)).and (eventually_ge_atTop 16)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N2, hN2⟩ := hev
  refine ⟨max N2 2, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨⟨hsmall, hY3, hXN1, hlogX, hlogY⟩, hN16⟩ := hN2 N ((le_max_left _ _).trans hN)
  let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  let X := N / Y
  have hY1 : 1 ≤ Y := by omega
  have hYN : Y ≤ N := by
    have h1 : Y ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le_self _
    have h2 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h3 : Nat.sqrt N ≤ N := Nat.sqrt_le_self _
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hXpos : 1 ≤ X := Nat.div_pos hYN hY1
  have hg_geX : ∀ n : ℕ, X ≤ n → |gSum n| ≤ (4 / 3 : ℝ) * B / Real.log (N : ℝ) := by
    intro n hn
    have hlogn_ge : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
      hlogX.trans (Real.log_le_log (by exact_mod_cast hXpos) (by exact_mod_cast hn))
    have h1 := hN1 n (hXN1.trans hn)
    rw [le_div_iff₀ hlogN]
    have h2 : |gSum n| * ((3 / 4 : ℝ) * Real.log (N : ℝ)) ≤ B :=
      (mul_le_mul_of_nonneg_left hlogn_ge (abs_nonneg _)).trans h1
    linarith
  have hT1 : |-cL * gSum X| ≤ (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) := by
    rw [abs_mul, abs_neg]
    calc |cL| * |gSum X| ≤ |cL| * ((4 / 3 : ℝ) * B / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hg_geX X le_rfl) (abs_nonneg _)
      _ = (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) := by ring
  have hT2 : |∑ n ∈ Finset.Ioc X (N - 1),
      (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| ≤ (1 / 3 : ℝ) * B := by
    have hlog_sub_nn : ∀ n ∈ Finset.Ioc X (N - 1),
        0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := fun n hn => by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have := (log_succ_sub_log_bounds n hn1).1
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc |∑ n ∈ Finset.Ioc X (N - 1),
            (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))|
        ≤ ∑ n ∈ Finset.Ioc X (N - 1),
            |gSum n - gSum X| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          rw [abs_mul, abs_of_nonneg (hlog_sub_nn n hn)]
      _ ≤ ∑ n ∈ Finset.Ioc X (N - 1),
            ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnX : X ≤ n := (Finset.mem_Ioc.mp hn).1.le
          have hdiff : |gSum n - gSum X| ≤ (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by
            calc |gSum n - gSum X| ≤ |gSum n| + |gSum X| := abs_sub _ _
              _ ≤ (4 / 3 : ℝ) * B / Real.log (N : ℝ) + (4 / 3 : ℝ) * B / Real.log (N : ℝ) := by
                  linarith [hg_geX n hnX, hg_geX X le_rfl]
              _ = (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right hdiff (hlog_sub_nn n hn)
      _ = ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) *
            ∑ n ∈ Finset.Ioc X (N - 1), (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) * ((1 / 8 : ℝ) * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have htel : ∀ M, X ≤ M →
              ∑ n ∈ Finset.Ioc X M, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
                Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((X + 1 : ℕ) : ℝ) := by
            intro M hM
            induction M, hM using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hsp : Finset.Ioc X (m + 1) = insert (m + 1) (Finset.Ioc X m) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih]; ring
          have hXleN1 : X ≤ N - 1 := by
            have : N / Y < N := Nat.div_lt_self (by omega) (by omega)
            omega
          rw [htel (N - 1) hXleN1, Nat.sub_add_cancel (by omega)]
          have hN_lt : (N : ℝ) < ((X + 1 : ℕ) : ℝ) * (Y : ℝ) := by
            have : N < (N / Y + 1) * Y := by
              have h := Nat.div_add_mod N Y; have hm := Nat.mod_lt N hY1; nlinarith
            exact_mod_cast this
          have hY8_le : ((Y : ℝ) ^ 8) ≤ (N : ℝ) := by
            have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
            have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
            have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' _
            have hY8 : Y ^ 8 ≤ N := by
              calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
                _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
                _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
                _ ≤ N := h3
            exact_mod_cast hY8
          have hlogY_le : Real.log (Y : ℝ) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
            have h2 := Real.log_le_log (by positivity) hY8_le
            rw [Real.log_pow] at h2
            push_cast at h2; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          have hdiff_le : Real.log (N : ℝ) - Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log (Y : ℝ) := by
            have h2 := Real.log_le_log hNpos hN_lt.le
            have hX1ne : ((X + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hYne : (Y : ℝ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
            rw [Real.log_mul hX1ne hYne] at h2
            linarith
          linarith
      _ = (1 / 3 : ℝ) * B := by field_simp [hlogN.ne']
  have hT3 : |∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)| ≤
      (1 / 3 : ℝ) * B + (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) := by
    have hL_bd : Lsum (Y - 1) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) + C3 := by
      have hY1_2 : 2 ≤ Y - 1 := by omega
      have hLY := hL (Y - 1) hY1_2
      have hlog_ge : Real.log 2 ≤ Real.log ((Y - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hY1_2)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogY1_le : Real.log ((Y - 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
        have hY8 : Y ^ 8 ≤ N := by
          have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
          have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
          have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' _
          calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
            _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
            _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
            _ ≤ N := h3
        have hle : ((Y - 1 : ℕ) : ℝ) ^ 8 ≤ (N : ℝ) := by
          have : (Y - 1) ^ 8 ≤ Y ^ 8 := Nat.pow_le_pow_left (by omega) 8
          exact_mod_cast this.trans hY8
        have hY1pos : (0 : ℝ) < ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Y - 1 by omega)
        have h2 := Real.log_le_log (pow_pos hY1pos 8) hle
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have hC1_le : C1 / (Real.log ((Y - 1 : ℕ) : ℝ)) ^ 4 ≤ C1 / (Real.log 2) ^ 4 :=
        div_le_div_of_nonneg_left hC1.le (by positivity) (pow_le_pow_left₀ hlog2.le hlog_ge 4)
      have hab := (abs_le.mp hLY).2
      have hcL_le : cL ≤ |cL| := le_abs_self cL
      simp only [C3]; linarith
    calc |∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)|
        ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), (Λ m / (m : ℝ)) * |gSum (N / m) - gSum X| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
      _ ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), (Λ m / (m : ℝ)) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmY : m ≤ Y := by have := (Finset.mem_Icc.mp hm).2; omega
          have hXle : X ≤ N / m := Nat.div_le_div_left hmY hm1
          have hdiff : |gSum (N / m) - gSum X| ≤ (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by
            calc |gSum (N / m) - gSum X| ≤ |gSum (N / m)| + |gSum X| := abs_sub _ _
              _ ≤ (4 / 3 : ℝ) * B / Real.log (N : ℝ) + (4 / 3 : ℝ) * B / Real.log (N : ℝ) := by
                  linarith [hg_geX (N / m) hXle, hg_geX X le_rfl]
              _ = (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by ring
          exact mul_le_mul_of_nonneg_left hdiff
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = Lsum (Y - 1) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) := by
          rw [← Finset.sum_mul]; rfl
      _ ≤ ((1 / 8 : ℝ) * Real.log (N : ℝ) + C3) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_bd (by positivity)
      _ = (1 / 3 : ℝ) * B + (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) := by
          field_simp [hlogN.ne']
  have hT4 : |∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))| ≤
      (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 := by
    calc |∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
            (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))|
        ≤ ∑ d ∈ Finset.Icc 1 X, (1 / (d : ℝ)) *
            ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hNd_ge : Y ≤ N / d := by
            rw [Nat.le_div_iff_mul_le hd1]
            calc Y * d ≤ Y * (N / Y) := Nat.mul_le_mul_left _ hdX
              _ ≤ N := Nat.mul_div_le N Y
          have hNd2 : 2 ≤ N / d := by omega
          have hE := Etilde_bound cL C1 hC1 hL N d hd1 hNd2
          have hlog_ge : (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / d : ℕ) : ℝ) :=
            hlogY.trans (Real.log_le_log (by exact_mod_cast hY1) (by exact_mod_cast hNd_ge))
          have hE' : |Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)| ≤
              (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
            hE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hlog_ge 4))
          rw [abs_mul, abs_div, abs_of_pos hdpos]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          exact mul_le_mul (div_le_div_of_nonneg_right hmu hdpos.le) hE' (abs_nonneg _) (by positivity)
      _ = harm X * ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          rw [← Finset.sum_mul]; rfl
      _ ≤ (1 + Real.log (N : ℝ)) * ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (harm_le_one_add_log X hXpos).trans (by
            linarith [Real.log_le_log (by exact_mod_cast hXpos)
              (show (X : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.div_le_self N Y)])
      _ = (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
  have hm := master_identity cL N Y hY1 hYN
  have habs_g : |gSum N * Real.log (N : ℝ)| = |gSum N| * Real.log (N : ℝ) := by
    rw [abs_mul, abs_of_pos hlogN]
  rw [← habs_g, hm]
  set A1 := -cL * gSum X
  set A2 := ∑ n ∈ Finset.Ioc X (N - 1),
      (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
  set A3 := ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)
  set A4 := ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))
  have htri : |A1 + A2 - A3 - A4| ≤ |A1| + |A2| + |A3| + |A4| := by
    calc |A1 + A2 - A3 - A4| ≤ |A1 + A2 - A3| + |A4| := abs_sub _ _
      _ ≤ |A1 + A2| + |A3| + |A4| := by linarith [abs_sub (A1 + A2) A3]
      _ ≤ |A1| + |A2| + |A3| + |A4| := by linarith [abs_add_le A1 A2]
  have hcomb : (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) +
      (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) =
      ((4 / 3 : ℝ) * |cL| * B + (8 / 3 : ℝ) * B * C3) / Real.log (N : ℝ) := by ring
  linarith

private lemma tendsto_gSum_mul_log :
    Tendsto (fun N : ℕ => gSum N * Real.log (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B0, hB0, hbase⟩ := round1_gSum_bound
  have hiter : ∀ k : ℕ, ∃ Nk : ℕ, 2 ≤ Nk ∧
      ∀ N : ℕ, Nk ≤ N → |gSum N| * Real.log (N : ℝ) ≤ (5 / 6 : ℝ) ^ k * B0 := by
    intro k
    induction k with
    | zero => exact ⟨2, le_rfl, fun N hN => by simpa using hbase N hN⟩
    | succ k ih =>
      obtain ⟨N', hN'2, hN'⟩ := gSum_contraction_step (B := (5 / 6 : ℝ) ^ k * B0) (by positivity) ih
      refine ⟨N', hN'2, fun N hN => ?_⟩
      calc |gSum N| * Real.log (N : ℝ) ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ k * B0) := hN' N hN
        _ = (5 / 6 : ℝ) ^ (k + 1) * B0 := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (5 / 6 : ℝ) ^ k * B0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (5 / 6 : ℝ) < 1)).mul_const B0
  obtain ⟨k, hk⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨Nk, hNk2, hNk⟩ := hiter k
  refine ⟨Nk, fun N hN => ?_⟩
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hlog_nn]
  exact (hNk N hN).trans_lt hk
/- ### Part 4: Coprime `gCop`, Totient `hPhi`, and `hPhi W U * log U → 0` -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀' h1r]
  linarith

private lemma geom_sum_half_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n
  linarith

private lemma log_div_sqrt_le (x : ℝ) (hx : 1 ≤ x) :
    Real.log x / Real.sqrt x ≤ 4 / Real.sqrt (Real.sqrt x) := by
  have hxpos : 0 < x := by linarith
  set t := Real.sqrt (Real.sqrt x)
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have htpos : 0 < t := Real.sqrt_pos.mpr hsqpos
  have ht2 : t ^ 2 = Real.sqrt x := Real.sq_sqrt hsqpos.le
  have ht4 : t ^ 4 = x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [ht2]
      _ = x := Real.sq_sqrt hxpos.le
  have hlog : Real.log x ≤ 4 * t := by
    calc Real.log x = Real.log (t ^ 4) := by rw [ht4]
      _ = 4 * Real.log t := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (t - 1) := by linarith [Real.log_le_sub_one_of_pos htpos]
      _ ≤ 4 * t := by linarith
  rw [← ht2, div_le_div_iff₀ (pow_pos htpos 2) htpos]
  nlinarith

private lemma inv_mul_sqrt_le_sub (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set a := Real.sqrt (m : ℝ)
  set b := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hapos : 0 < a := Real.sqrt_pos.mpr hmpos
  have hbpos : 0 < b := Real.sqrt_pos.mpr hm1pos
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have ha2 : a ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
  have hb2 : b ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1pos.le
  have hdiff : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
  have hsub : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
    have hba_pos : 0 < b + a := by linarith
    field_simp [hapos.ne', hbpos.ne', hba_pos.ne']
    nlinarith [hdiff]
  rw [hsub, ← hb2]
  have hden : a * b * (b + a) ≤ 2 * (b ^ 2 * b) := by
    have h1 : a * b ≤ b ^ 2 := by nlinarith
    have h2 : b + a ≤ 2 * b := by linarith
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sum_inv_mul_sqrt_Ioc_le (E M : ℕ) (hE : 1 ≤ E) (hEM : E ≤ M) :
    ∑ e ∈ Finset.Ioc E M, (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤ 2 / Real.sqrt (E : ℝ) := by
  let F : ℕ → ℝ := fun k => 2 / Real.sqrt (k : ℝ)
  have hle : ∑ e ∈ Finset.Ioc E M, (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
      ∑ e ∈ Finset.Ioc E M, (F (e - 1) - F e) := by
    refine Finset.sum_le_sum fun e he => ?_
    have heE : E < e := (Finset.mem_Ioc.mp he).1
    have hsub1 : (e - 1) + 1 = e := by omega
    have h1 := inv_mul_sqrt_le_sub (e - 1) (by omega)
    simpa only [hsub1, F] using h1
  have htel : ∀ k, E ≤ k → ∑ e ∈ Finset.Ioc E k, (F (e - 1) - F e) = F E - F k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsp : Finset.Ioc E (m + 1) = insert (m + 1) (Finset.Ioc E m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  refine hle.trans ?_
  rw [htel M hEM]
  have hFM : 0 ≤ F M := by positivity
  linarith

private lemma gCop_zero (M : ℕ) : gCop M 0 = 0 := by
  simp [gCop]

private lemma gCop_one (N : ℕ) : gCop 1 N = gSum N := by
  simp [gCop, gSum]

private lemma gCop_mul_prime_of_dvd {p M : ℕ} (hdvd : p ∣ M) (z : ℕ) :
    gCop (p * M) z = gCop M z := by
  unfold gCop
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h3.coprime_dvd_right hdvd, h3⟩⟩

private lemma gCop_mul_prime_step {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z : ℕ) :
    gCop (p * M) z = gCop M z + (1 / (p : ℝ)) * gCop (p * M) (z / p) := by
  let S := (Finset.Icc 1 z).filter (fun d => Nat.Coprime d M)
  have hsplit : gCop M z =
      (∑ d ∈ S.filter (fun d => ¬ p ∣ d), (μ d : ℝ) / (d : ℝ)) +
      ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d : ℝ) := by
    unfold gCop
    rw [← Finset.sum_filter_add_sum_filter_not S (fun d => ¬ p ∣ d)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp
  have h1 : ∑ d ∈ S.filter (fun d => ¬ p ∣ d), (μ d : ℝ) / (d : ℝ) = gCop (p * M) z := by
    unfold gCop
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [S, Finset.mem_filter, Nat.coprime_mul_iff_right]
    have hcop : Nat.Coprime d p ↔ ¬ p ∣ d := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    tauto
  have h2 : ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d : ℝ) =
      -(1 / (p : ℝ)) * gCop (p * M) (z / p) := by
    have h2a : ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d : ℝ) =
        ∑ d ∈ (S.filter (fun d => p ∣ d)).filter (fun d => ¬ p * p ∣ d), (μ d : ℝ) / (d : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun d => p ∣ d)) (fun d => ¬ p * p ∣ d)]
      have hzero : ∑ d ∈ (S.filter (fun d => p ∣ d)).filter (fun d => ¬ ¬ p * p ∣ d),
          (μ d : ℝ) / (d : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hpp : p * p ∣ d := of_not_not (Finset.mem_filter.mp hd).2
        have hnsq : ¬ Squarefree d := fun hsq => hp.not_isUnit (hsq p hpp)
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      rw [hzero, add_zero]
    rw [h2a]
    unfold gCop
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun d => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at hd ⊢
      obtain ⟨⟨⟨⟨hd1, hdz⟩, hdM⟩, hpd⟩, hppnd⟩ := hd
      have hq1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hp.pos
      have hqz : d / p ≤ z / p := Nat.div_le_div_right hdz
      have hqnd : ¬ p ∣ d / p := by
        intro hq
        apply hppnd
        obtain ⟨k, hk⟩ := hq
        refine ⟨k, ?_⟩
        have hdp := Nat.mul_div_cancel' hpd
        rw [hk] at hdp
        linarith
      have hqp : Nat.Coprime (d / p) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; exact hqnd
      have hqM : Nat.Coprime (d / p) M := hdM.coprime_dvd_left (Nat.div_dvd_of_dvd hpd)
      exact ⟨⟨hq1, hqz⟩, hqp, hqM⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1' : p ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
      have h2' : p ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
      rw [← Nat.mul_div_cancel' h1', ← Nat.mul_div_cancel' h2', heq]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at hq
      obtain ⟨⟨hq1, hqz⟩, hqp, hqM⟩ := hq
      refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hpqz : p * q ≤ z := (Nat.mul_le_mul_left p hqz).trans (Nat.mul_div_le z p)
      have hpM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hndvd
      have hppnd : ¬ p * p ∣ p * q := by
        intro h
        have h1' : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
        exact (hp.coprime_iff_not_dvd.mp hqp.symm) h1'
      exact ⟨⟨⟨⟨Nat.mul_pos hp.pos hq1, hpqz⟩, hpM.mul_left hqM⟩, dvd_mul_right p q⟩, hppnd⟩
    · intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hpd⟩, hppnd⟩ := hd
      have hqnd : ¬ p ∣ d / p := by
        intro hq
        apply hppnd
        obtain ⟨k, hk⟩ := hq
        refine ⟨k, ?_⟩
        have hdp := Nat.mul_div_cancel' hpd
        rw [hk] at hdp
        linarith
      have hcop : Nat.Coprime p (d / p) := hp.coprime_iff_not_dvd.mpr hqnd
      have hmul_d : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hmu : (μ d : ℝ) = -(μ (d / p) : ℝ) := by
        conv_lhs => rw [← hmul_d]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast; ring
      have hdcast : (d : ℝ) = (p : ℝ) * ((d / p : ℕ) : ℝ) := by exact_mod_cast hmul_d.symm
      rw [hmu, hdcast]
      ring
  linarith

private lemma gCop_mul_prime_unroll_gen {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z K : ℕ) :
    gCop (p * M) z =
      (∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * gCop M (z / p ^ k)) +
      (1 / (p : ℝ) ^ K) * gCop (p * M) (z / p ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, gCop_mul_prime_step hp hndvd (z / p ^ K),
      Nat.div_div_eq_div_mul, ← pow_succ]
    have hpow : (1 / (p : ℝ) ^ K) * (1 / (p : ℝ)) = 1 / (p : ℝ) ^ (K + 1) := by
      rw [pow_succ]; ring
    linarith [show (1 / (p : ℝ) ^ K) * (gCop M (z / p ^ K) +
        (1 / (p : ℝ)) * gCop (p * M) (z / p ^ (K + 1))) =
      (1 / (p : ℝ) ^ K) * gCop M (z / p ^ K) +
        (1 / (p : ℝ) ^ (K + 1)) * gCop (p * M) (z / p ^ (K + 1)) by rw [mul_add, ← mul_assoc, hpow]]

private lemma gCop_mul_prime_unroll {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z : ℕ) :
    gCop (p * M) z = ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * gCop M (z / p ^ k) := by
  have hlt : z < p ^ (z + 1) := by
    calc z < 2 ^ z := Nat.lt_two_pow_self
      _ ≤ 2 ^ (z + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ z)
      _ ≤ p ^ (z + 1) := Nat.pow_le_pow_left hp.two_le (z + 1)
  have h := gCop_mul_prime_unroll_gen hp hndvd z (z + 1)
  rw [Nat.div_eq_of_lt hlt, gCop_zero, mul_zero, add_zero] at h
  exact h

private lemma abs_gCop_le_totient (M : ℕ) (hM : 1 ≤ M) :
    ∀ z : ℕ, |gCop M z| ≤ 2 * ((M : ℝ) / (M.totient : ℝ)) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro z
    rcases Nat.eq_or_lt_of_le hM with rfl | hM2
    · rw [gCop_one]; simp [abs_gSum_le_two]
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ M := Nat.minFac_dvd M
      let q := M / p
      have hMq : p * q = M := Nat.mul_div_cancel' hpdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hqlt : q < M := Nat.div_lt_self (by omega) hp.one_lt
      by_cases hpq : p ∣ q
      · have hg : gCop M z = gCop q z := by rw [← hMq, gCop_mul_prime_of_dvd hpq]
        have hphi : M.totient = p * q.totient := by
          rw [← hMq]; exact Nat.totient_mul_of_prime_of_dvd hp hpq
        have hratio : (M : ℝ) / (M.totient : ℝ) = (q : ℝ) / (q.totient : ℝ) := by
          rw [hphi, ← hMq]
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          push_cast; field_simp [hp0]
        rw [hg, hratio]
        exact ih q hqlt hq1 z
      · have hphi : M.totient = (p - 1) * q.totient := by
          rw [← hMq]; exact Nat.totient_mul_of_prime_of_not_dvd hp hpq
        have hg : gCop M z = ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k) := by
          rw [← hMq]; exact gCop_mul_prime_unroll hp hpq z
        rw [hg]
        have hge : 0 ≤ (1 : ℝ) / (p : ℝ) ∧ (1 : ℝ) / (p : ℝ) < 1 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          refine ⟨by positivity, ?_⟩
          rw [div_lt_one (by linarith)]; linarith
        have hgeom : ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          have h1 := geom_sum_le_inv_one_sub hge.1 hge.2 (z + 1)
          have hrew : ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) =
              ∑ k ∈ Finset.range (z + 1), ((1 / (p : ℝ)) ^ k) := by
            refine Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
          rw [hrew]
          refine h1.trans_eq ?_
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
          have hp1ne : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            linarith
          rw [hp1]; field_simp [hp0, hp1ne]
        calc |∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)|
            ≤ ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * |gCop q (z / p ^ k)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * (2 * ((q : ℝ) / (q.totient : ℝ))) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (ih q hqlt hq1 (z / p ^ k)) (by positivity)
          _ = (∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k)) * (2 * ((q : ℝ) / (q.totient : ℝ))) := by
              rw [← Finset.sum_mul]
          _ ≤ ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * (2 * ((q : ℝ) / (q.totient : ℝ))) :=
              mul_le_mul_of_nonneg_right hgeom (by positivity)
          _ = 2 * ((M : ℝ) / (M.totient : ℝ)) := by
              rw [hphi, ← hMq]; push_cast; ring

private lemma totient_ratio_le_two_pow (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) / (M.totient : ℝ) ≤ (2 : ℝ) ^ M.primeFactors.card := by
  have h1 := Nat.totient_mul_prod_primeFactors M
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hphipos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hM)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ M.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    have hpp := (Nat.mem_primeFactors.mp hp).1
    exact_mod_cast (show 0 < p - 1 by have := hpp.two_le; omega)
  have hcast : (M.totient : ℝ) * (∏ p ∈ M.primeFactors, (p : ℝ)) =
      (M : ℝ) * ∏ p ∈ M.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have h1R := congrArg (fun n : ℕ => (n : ℝ)) h1
    simpa only [Nat.cast_mul, Nat.cast_prod] using h1R
  have hratio : (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphipos.ne' hprod_pos.ne']
    linarith
  rw [hratio]
  calc ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ))
      ≤ ∏ _p ∈ M.primeFactors, (2 : ℝ) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < p - 1 by have := hpp.two_le; omega)
        rw [div_le_iff₀ hp1pos]
        exact_mod_cast (show p ≤ 2 * (p - 1) by have := hpp.two_le; omega)
    _ = (2 : ℝ) ^ M.primeFactors.card := by simp [Finset.prod_const]

private lemma prime_pow_tail_inv_sum_le {p z : ℕ} (hp : p.Prime) (hz : 1 ≤ z) :
    ∑ k ∈ (Finset.range (z + 1)).filter (fun k => ¬ p ^ k ≤ Nat.sqrt z),
      (1 : ℝ) / (p : ℝ) ^ k ≤ 2 / Real.sqrt (z : ℝ) := by
  let R2 := (Finset.range (z + 1)).filter (fun k => ¬ p ^ k ≤ Nat.sqrt z)
  rcases R2.eq_empty_or_nonempty with hemp | hne
  · change ∑ k ∈ R2, _ ≤ _; rw [hemp, Finset.sum_empty]; positivity
  · let k0 := R2.min' hne
    have hk0_mem : k0 ∈ R2 := Finset.min'_mem R2 hne
    have hk0_gt : Nat.sqrt z < p ^ k0 := by
      have := (Finset.mem_filter.mp hk0_mem).2; omega
    have hpk0_ge_sq : Real.sqrt (z : ℝ) ≤ (p : ℝ) ^ k0 := by
      have hlt : z < (Nat.sqrt z + 1) ^ 2 := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' z
      have hleR : (z : ℝ) ≤ ((p : ℝ) ^ k0) ^ 2 := by
        exact_mod_cast hlt.le.trans (Nat.pow_le_pow_left hk0_gt 2)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hleR⟩
    have hsum_shift : ∑ k ∈ R2, (1 / (p : ℝ) ^ k) ≤
        (1 / (p : ℝ) ^ k0) * ∑ j ∈ Finset.range (z + 1), ((1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      have h1 : ∑ k ∈ R2, (1 / (p : ℝ) ^ k) ≤
          ∑ k ∈ R2, (1 / (p : ℝ) ^ k0) * ((1 / 2 : ℝ) ^ (k - k0)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkge : k0 ≤ k := Finset.min'_le R2 k hk
        have hpow : (p : ℝ) ^ k = (p : ℝ) ^ k0 * (p : ℝ) ^ (k - k0) := by
          rw [← pow_add, Nat.add_sub_cancel' hkge]
        have hinv_eq : (1 : ℝ) / (p : ℝ) ^ k = (1 / (p : ℝ) ^ k0) * (1 / (p : ℝ) ^ (k - k0)) := by
          rw [hpow]; ring
        rw [hinv_eq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [one_div_pow]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _)
      refine h1.trans ?_
      have h2 : ∑ k ∈ R2, (1 / (p : ℝ) ^ k0) * ((1 / 2 : ℝ) ^ (k - k0)) =
          ∑ j ∈ R2.image (fun k => k - k0), (1 / (p : ℝ) ^ k0) * ((1 / 2 : ℝ) ^ j) := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        dsimp only at hab
        have h1a := Finset.min'_le R2 a ha
        have h1b := Finset.min'_le R2 b hb
        omega
      rw [h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hkR : k < z + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    have hsqz : 0 < Real.sqrt (z : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hz)
    calc ∑ k ∈ R2, (1 / (p : ℝ) ^ k)
        ≤ (1 / (p : ℝ) ^ k0) * ∑ j ∈ Finset.range (z + 1), ((1 / 2 : ℝ) ^ j) := hsum_shift
      _ ≤ (1 / Real.sqrt (z : ℝ)) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one hsqz hpk0_ge_sq)
            (geom_sum_half_le_two (z + 1)) (by positivity) (by positivity)
      _ = 2 / Real.sqrt (z : ℝ) := by ring

private lemma abs_gCop_uniform_part1 {p q z : ℕ} {A : ℝ} (hp : p.Prime) (hz : 2 ≤ z) (hApos : 0 < A)
    (hih : ∀ n : ℕ, 2 ≤ n → |gCop q n| ≤ A * (1 / Real.log (n : ℝ) + 1 / Real.sqrt (n : ℝ))) :
    |∑ k ∈ (Finset.range (z + 1)).filter (fun k => p ^ k ≤ Nat.sqrt z),
        (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)| ≤
      A * (6 / Real.log (z : ℝ) + 5 / Real.sqrt (z : ℝ)) := by
  let R := Finset.range (z + 1)
  let R1 := R.filter (fun k => p ^ k ≤ Nat.sqrt z)
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hsqz : 0 < Real.sqrt (z : ℝ) := Real.sqrt_pos.mpr hzpos
  have hterm : ∀ k ∈ R1,
      (1 / (p : ℝ) ^ k) * |gCop q (z / p ^ k)| ≤
        A * ((1 / (2 : ℝ) ^ k) * (3 / Real.log (z : ℝ)) +
          ((1 / Real.sqrt 2) ^ k) * (Real.sqrt 2 / Real.sqrt (z : ℝ))) := by
    intro k hk
    have hpk_le : p ^ k ≤ Nat.sqrt z := (Finset.mem_filter.mp hk).2
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hz_ge : 2 ≤ z / p ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hz
      · have hpk2 : 2 ≤ p ^ k :=
          (show 2 ≤ p ^ 1 by simpa using hp.two_le).trans (Nat.pow_le_pow_right hp.pos hkpos)
        have hsq2 : 2 ≤ Nat.sqrt z := hpk2.trans hpk_le
        exact (Nat.le_div_iff_mul_le hpk_pos).mpr (by nlinarith [Nat.sqrt_le z])
    have hlog_inv : 1 / Real.log ((z / p ^ k : ℕ) : ℝ) ≤ 3 / Real.log (z : ℝ) := by
      have hlogq : 0 < Real.log ((z / p ^ k : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < z / p ^ k by omega))
      rw [div_le_div_iff₀ hlogq hlogz, one_mul]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [pow_zero, Nat.div_one]; linarith
      · have hpk2 : 2 ≤ p ^ k :=
          (show 2 ≤ p ^ 1 by simpa using hp.two_le).trans (Nat.pow_le_pow_right hp.pos hkpos)
        have hsq2 : 2 ≤ Nat.sqrt z := hpk2.trans hpk_le
        have hsq_le_div : Nat.sqrt z ≤ z / p ^ k :=
          (Nat.le_div_iff_mul_le hpk_pos).mpr (by nlinarith [Nat.sqrt_le z])
        have hz_le_cube : z ≤ (Nat.sqrt z) ^ 3 := by
          have hlt := Nat.lt_succ_sqrt z
          rcases Nat.eq_or_lt_of_le hsq2 with h2 | h3
          · rw [← h2] at hlt ⊢; omega
          · nlinarith [show (Nat.sqrt z) ^ 3 = Nat.sqrt z * Nat.sqrt z * Nat.sqrt z by ring]
        have hz_le_q3 : (z : ℝ) ≤ ((z / p ^ k : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast hz_le_cube.trans (Nat.pow_le_pow_left hsq_le_div 3)
        have h2 := Real.log_le_log hzpos hz_le_q3
        rw [Real.log_pow] at h2; push_cast at h2; linarith
    have hsqrt_inv : (1 / (p : ℝ) ^ k) * (1 / Real.sqrt ((z / p ^ k : ℕ) : ℝ)) ≤
        ((1 / Real.sqrt 2) ^ k) * (Real.sqrt 2 / Real.sqrt (z : ℝ)) := by
      have hdiv_ge : (z : ℝ) ≤ 2 * ((z / p ^ k : ℕ) : ℝ) * (p : ℝ) ^ k := by
        have hnat : z ≤ 2 * (z / p ^ k) * p ^ k := by
          have hda := Nat.div_add_mod z (p ^ k); have hm := Nat.mod_lt z hpk_pos; nlinarith
        exact_mod_cast hnat
      have hsqrt_pow : ∀ m : ℕ, Real.sqrt ((p : ℝ) ^ m) = (Real.sqrt (p : ℝ)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      have hsq_ge : Real.sqrt (z : ℝ) ≤
          Real.sqrt 2 * Real.sqrt ((z / p ^ k : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ k := by
        have h1 := Real.sqrt_le_sqrt hdiv_ge
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqrt_pow] at h1
        exact h1
      have hpk_eq : (p : ℝ) ^ k = (Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (p : ℝ)) ^ k := by
        rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
      have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
      have hsqq_pos : (0 : ℝ) < Real.sqrt ((z / p ^ k : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < z / p ^ k by omega))
      have hstep1 : (1 / (p : ℝ) ^ k) * (1 / Real.sqrt ((z / p ^ k : ℕ) : ℝ)) ≤
          (1 / (Real.sqrt (p : ℝ)) ^ k) * (Real.sqrt 2 / Real.sqrt (z : ℝ)) := by
        rw [hpk_eq]
        have hL : 1 / ((Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (p : ℝ)) ^ k) *
            (1 / Real.sqrt ((z / p ^ k : ℕ) : ℝ)) =
            1 / ((Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (p : ℝ)) ^ k *
              Real.sqrt ((z / p ^ k : ℕ) : ℝ)) := by ring
        have hR : 1 / (Real.sqrt (p : ℝ)) ^ k * (Real.sqrt 2 / Real.sqrt (z : ℝ)) =
            Real.sqrt 2 / ((Real.sqrt (p : ℝ)) ^ k * Real.sqrt (z : ℝ)) := by ring
        rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hsq_ge (pow_nonneg hsqp_pos.le k)
        nlinarith [mul_nonneg (pow_nonneg hsqp_pos.le k) hsq2_pos.le]
      refine hstep1.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [one_div_pow]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hsq2_pos k)
        (pow_le_pow_left₀ hsq2_pos.le (Real.sqrt_le_sqrt (by exact_mod_cast hp.two_le)) k)
    have hp2k : (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k)
    calc (1 / (p : ℝ) ^ k) * |gCop q (z / p ^ k)|
        ≤ (1 / (p : ℝ) ^ k) * (A * (1 / Real.log ((z / p ^ k : ℕ) : ℝ) +
            1 / Real.sqrt ((z / p ^ k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hih (z / p ^ k) hz_ge) (by positivity)
      _ = A * ((1 / (p : ℝ) ^ k) * (1 / Real.log ((z / p ^ k : ℕ) : ℝ)) +
            (1 / (p : ℝ) ^ k) * (1 / Real.sqrt ((z / p ^ k : ℕ) : ℝ))) := by ring
      _ ≤ A * ((1 / (2 : ℝ) ^ k) * (3 / Real.log (z : ℝ)) +
            ((1 / Real.sqrt 2) ^ k) * (Real.sqrt 2 / Real.sqrt (z : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hApos.le
          exact add_le_add
            (mul_le_mul hp2k hlog_inv (by positivity) (by positivity))
            hsqrt_inv
  have hsum_half : ∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 := by
    calc ∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k
        ≤ ∑ k ∈ R, (1 : ℝ) / (2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (z + 1), ((1 / 2 : ℝ) ^ k) :=
          Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
      _ ≤ 2 := geom_sum_half_le_two (z + 1)
  have hsum_sq2 : (∑ k ∈ R1, (1 / Real.sqrt 2) ^ k) * Real.sqrt 2 ≤ 5 := by
    have hsq2_gt : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq2_lt : Real.sqrt 2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv_lt : (1 : ℝ) / Real.sqrt 2 < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h1 : ∑ k ∈ R1, (1 / Real.sqrt 2) ^ k ≤ 1 / (1 - 1 / Real.sqrt 2) := by
      calc ∑ k ∈ R1, (1 / Real.sqrt 2) ^ k
          ≤ ∑ k ∈ R, (1 / Real.sqrt 2) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
        _ ≤ 1 / (1 - 1 / Real.sqrt 2) :=
            geom_sum_le_inv_one_sub (by positivity) hinv_lt (z + 1)
    have hrat : (1 / (1 - 1 / Real.sqrt 2)) * Real.sqrt 2 ≤ 5 := by
      have hden : 0 < 1 - 1 / Real.sqrt 2 := by linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hden]
      have hmul : 5 * (1 / Real.sqrt 2) ≤ 5 / 1.41 := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq2_gt.le
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hrat
  calc |∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)|
      ≤ ∑ k ∈ R1, (1 / (p : ℝ) ^ k) * |gCop q (z / p ^ k)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ∑ k ∈ R1, A * ((1 / (2 : ℝ) ^ k) * (3 / Real.log (z : ℝ)) +
          ((1 / Real.sqrt 2) ^ k) * (Real.sqrt 2 / Real.sqrt (z : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = A * ((∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k) * (3 / Real.log (z : ℝ)) +
          ((∑ k ∈ R1, (1 / Real.sqrt 2) ^ k) * Real.sqrt 2) / Real.sqrt (z : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ A * (2 * (3 / Real.log (z : ℝ)) + 5 / Real.sqrt (z : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hApos.le
        exact add_le_add
          (mul_le_mul_of_nonneg_right hsum_half (by positivity))
          (div_le_div_of_nonneg_right hsum_sq2 hsqz.le)
    _ = A * (6 / Real.log (z : ℝ) + 5 / Real.sqrt (z : ℝ)) := by ring

private lemma abs_gCop_uniform :
    ∃ C0 : ℝ, 2 ≤ C0 ∧ ∀ M : ℕ, 1 ≤ M → ∀ z : ℕ, 2 ≤ z →
      |gCop M z| ≤ C0 * (7 : ℝ) ^ M.primeFactors.card *
        (1 / Real.log (z : ℝ) + 1 / Real.sqrt (z : ℝ)) := by
  obtain ⟨B0, hB0, hround1⟩ := round1_gSum_bound
  refine ⟨max B0 2, le_max_right _ _, fun M hM => ?_⟩
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro z hz
    rcases Nat.eq_or_lt_of_le hM with rfl | hM2
    · rw [gCop_one]
      have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
      have h1 : |gSum z| ≤ B0 / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlog]; exact hround1 z hz
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, mul_one]
      have hsqnn : (0 : ℝ) ≤ 1 / Real.sqrt (z : ℝ) := by positivity
      calc |gSum z| ≤ B0 / Real.log (z : ℝ) := h1
        _ ≤ max B0 2 / Real.log (z : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hlog.le
        _ = max B0 2 * (1 / Real.log (z : ℝ)) := by ring
        _ ≤ max B0 2 * (1 / Real.log (z : ℝ) + 1 / Real.sqrt (z : ℝ)) := by
            have : (0 : ℝ) ≤ max B0 2 := by linarith [le_max_right B0 2]
            nlinarith
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ M := Nat.minFac_dvd M
      let q := M / p
      have hMq : p * q = M := Nat.mul_div_cancel' hpdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hqlt : q < M := Nat.div_lt_self (by omega) hp.one_lt
      by_cases hpq : p ∣ q
      · have hg : gCop M z = gCop q z := by rw [← hMq, gCop_mul_prime_of_dvd hpq]
        have hpf : M.primeFactors = q.primeFactors := by
          rw [← hMq, Nat.primeFactors_mul hp.ne_zero (by omega)]
          ext r; simp only [Finset.mem_union, Nat.mem_primeFactors]
          refine ⟨fun h => ?_, Or.inr⟩
          rcases h with ⟨hr, hrp, _⟩ | hrq
          · have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
            subst hr_eq; exact ⟨hp, hpq, by omega⟩
          · exact hrq
        rw [hg, hpf]; exact ih q hqlt hq1 z hz
      · have hpf : M.primeFactors.card = q.primeFactors.card + 1 := by
          rw [← hMq, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors,
            Finset.singleton_union, Finset.card_insert_of_notMem]
          intro hmem; exact hpq (Nat.mem_primeFactors.mp hmem).2.1
        have hg : gCop M z = ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k) := by
          rw [← hMq]; exact gCop_mul_prime_unroll hp hpq z
        rw [hg, hpf]
        set A : ℝ := max B0 2 * (7 : ℝ) ^ q.primeFactors.card
        have hApos : 0 < A := by
          have : (2 : ℝ) ≤ max B0 2 := le_max_right _ _; positivity
        let R := Finset.range (z + 1)
        let R1 := R.filter (fun k => p ^ k ≤ Nat.sqrt z)
        let R2 := R.filter (fun k => ¬ p ^ k ≤ Nat.sqrt z)
        have hsplit : ∑ k ∈ R, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k) =
            (∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)) +
            ∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k) :=
          (Finset.sum_filter_add_sum_filter_not R (fun k => p ^ k ≤ Nat.sqrt z) _).symm
        have hpart1 := abs_gCop_uniform_part1 hp hz hApos (ih q hqlt hq1)
        have hpart2 : |∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)| ≤ A * (2 / Real.sqrt (z : ℝ)) := by
          have hA_tight : ∀ n : ℕ, |gCop q n| ≤ A := fun n => by
            have h1 := (abs_gCop_le_totient q hq1 n).trans
              (mul_le_mul_of_nonneg_left (totient_ratio_le_two_pow q hq1) (by norm_num))
            exact h1.trans (mul_le_mul (le_max_right B0 2)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
              (by linarith [le_max_right B0 2]))
          calc |∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k)|
              ≤ ∑ k ∈ R2, (1 / (p : ℝ) ^ k) * |gCop q (z / p ^ k)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ ∑ k ∈ R2, (1 / (p : ℝ) ^ k) * A :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA_tight _) (by positivity)
            _ = (∑ k ∈ R2, (1 / (p : ℝ) ^ k)) * A := by rw [← Finset.sum_mul]
            _ ≤ (2 / Real.sqrt (z : ℝ)) * A :=
                mul_le_mul_of_nonneg_right (prime_pow_tail_inv_sum_le hp (by omega)) hApos.le
            _ = A * (2 / Real.sqrt (z : ℝ)) := by ring
        rw [hsplit]
        have htri := abs_add_le
          (∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k))
          (∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (z / p ^ k))
        have hpow_succ : max B0 2 * (7 : ℝ) ^ (q.primeFactors.card + 1) = A * 7 := by
          dsimp only [A]; rw [pow_succ]; ring
        rw [hpow_succ]
        have hlognn : (0 : ℝ) ≤ 1 / Real.log (z : ℝ) := by
          have : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
          positivity
        have hgap : A * 7 * (1 / Real.log (z : ℝ) + 1 / Real.sqrt (z : ℝ)) -
            (A * (6 / Real.log (z : ℝ) + 5 / Real.sqrt (z : ℝ)) + A * (2 / Real.sqrt (z : ℝ))) =
            A * (1 / Real.log (z : ℝ)) := by ring
        linarith [htri, hpart1, hpart2, hgap, mul_nonneg hApos.le hlognn]

private lemma tendsto_gCop_mul_log (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun N : ℕ => gCop M N * Real.log (N : ℝ)) atTop (𝓝 0) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    rcases Nat.eq_or_lt_of_le hM with rfl | hM2
    · simpa only [gCop_one] using tendsto_gSum_mul_log
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ M := Nat.minFac_dvd M
      let q := M / p
      have hMq : p * q = M := Nat.mul_div_cancel' hpdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hqlt : q < M := Nat.div_lt_self (by omega) hp.one_lt
      by_cases hpq : p ∣ q
      · have hg : (fun N => gCop M N * Real.log (N : ℝ)) = (fun N => gCop q N * Real.log (N : ℝ)) := by
          ext N; rw [← hMq, gCop_mul_prime_of_dvd hpq]
        rw [hg]
        exact ih q hqlt hq1
      · have hih := ih q hqlt hq1
        set B : ℝ := 2 * ((q : ℝ) / (q.totient : ℝ))
        have hBpos : 0 < B := by
          have : 0 < q.totient := Nat.totient_pos.mpr hq1
          positivity
        rw [Metric.tendsto_atTop] at hih ⊢
        intro ε hε
        obtain ⟨N0, hN0⟩ := hih (ε / 8) (by linarith)
        have hsmall2 : ∀ᶠ N : ℕ in atTop, 2 * B * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) < ε / 4 := by
          have ht : Tendsto (fun N : ℕ => 2 * B * (4 / Real.sqrt (Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
            have hsq1 : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
              (Filter.tendsto_atTop.mpr fun b => by
                filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
                have : max b 0 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
                exact (le_max_left b 0).trans this).comp tendsto_natCast_atTop_atTop
            have hsq2 : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt (N : ℝ))) atTop atTop :=
              (Filter.tendsto_atTop.mpr fun b => by
                filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
                have : max b 0 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
                exact (le_max_left b 0).trans this).comp hsq1
            simpa using (tendsto_const_nhds.div_atTop hsq2).const_mul (2 * B)
          filter_upwards [eventually_ge_atTop 2, ht.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with N hN hlt
          have h1 := log_div_sqrt_le (N : ℝ) (by exact_mod_cast (show 1 ≤ N by omega))
          have h2 : 2 * B * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ≤
              2 * B * (4 / Real.sqrt (Real.sqrt (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          exact h2.trans_lt hlt
        rw [Filter.eventually_atTop] at hsmall2
        obtain ⟨N1, hN1⟩ := hsmall2
        refine ⟨max (max N1 4) ((max N0 2) ^ 2), fun N hN => ?_⟩
        have hN1le : N1 ≤ N := (le_max_left N1 4).trans ((le_max_left _ _).trans hN)
        have hN4 : 4 ≤ N := (le_max_right N1 4).trans ((le_max_left _ _).trans hN)
        have hNsq : (max N0 2) ^ 2 ≤ N := (le_max_right _ _).trans hN
        have hsq_ge : max N0 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hNsq
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
        have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlogN]
        have hg : gCop M N = ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k) := by
          rw [← hMq]; exact gCop_mul_prime_unroll hp hpq N
        rw [hg]
        let R := Finset.range (N + 1)
        let R1 := R.filter (fun k => p ^ k ≤ Nat.sqrt N)
        let R2 := R.filter (fun k => ¬ p ^ k ≤ Nat.sqrt N)
        have hsplit : ∑ k ∈ R, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k) =
            (∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k)) +
            ∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k) :=
          (Finset.sum_filter_add_sum_filter_not R (fun k => p ^ k ≤ Nat.sqrt N) _).symm
        have h1 : |∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k)| * Real.log (N : ℝ) ≤ (3 / 4 : ℝ) * ε := by
          have hsum_half : ∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 := by
            calc ∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k
                ≤ ∑ k ∈ R, (1 : ℝ) / (2 : ℝ) ^ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ = ∑ k ∈ Finset.range (N + 1), ((1 / 2 : ℝ) ^ k) :=
                  Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
              _ ≤ 2 := geom_sum_half_le_two (N + 1)
          have hterm : ∀ k ∈ R1,
              (1 / (p : ℝ) ^ k) * |gCop q (N / p ^ k)| * Real.log (N : ℝ) ≤
                (1 / (2 : ℝ) ^ k) * ((3 / 8 : ℝ) * ε) := by
            intro k hk
            have hpk_le : p ^ k ≤ Nat.sqrt N := (Finset.mem_filter.mp hk).2
            have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
            have hdiv_ge : Nat.sqrt N ≤ N / p ^ k :=
              (Nat.le_div_iff_mul_le hpk_pos).mpr (by nlinarith [Nat.sqrt_le N])
            have hdiv_N0 : N0 ≤ N / p ^ k := (le_max_left N0 2).trans (hsq_ge.trans hdiv_ge)
            have hdiv_2 : 2 ≤ N / p ^ k := (le_max_right N0 2).trans (hsq_ge.trans hdiv_ge)
            have hlogq : 0 < Real.log ((N / p ^ k : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < N / p ^ k by omega))
            have hq_small := hN0 (N / p ^ k) hdiv_N0
            rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlogq] at hq_small
            have hlog_ratio : Real.log (N : ℝ) ≤ 3 * Real.log ((N / p ^ k : ℕ) : ℝ) := by
              have hsq2 : 2 ≤ Nat.sqrt N := (le_max_right N0 2).trans hsq_ge
              have hN_cube : N ≤ (Nat.sqrt N) ^ 3 := by
                have hlt := Nat.lt_succ_sqrt N
                rcases Nat.eq_or_lt_of_le hsq2 with h2 | h3
                · rw [← h2] at hlt ⊢; omega
                · nlinarith [show (Nat.sqrt N) ^ 3 = Nat.sqrt N * Nat.sqrt N * Nat.sqrt N by ring]
              have hN_q3 : (N : ℝ) ≤ ((N / p ^ k : ℕ) : ℝ) ^ 3 := by
                exact_mod_cast hN_cube.trans (Nat.pow_le_pow_left hdiv_ge 3)
              have h2 := Real.log_le_log hNpos hN_q3
              rw [Real.log_pow] at h2; push_cast at h2; linarith
            have hg_mul : |gCop q (N / p ^ k)| * Real.log (N : ℝ) ≤ (3 / 8 : ℝ) * ε := by
              calc |gCop q (N / p ^ k)| * Real.log (N : ℝ)
                  ≤ |gCop q (N / p ^ k)| * (3 * Real.log ((N / p ^ k : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog_ratio (abs_nonneg _)
                _ = 3 * (|gCop q (N / p ^ k)| * Real.log ((N / p ^ k : ℕ) : ℝ)) := by ring
                _ ≤ 3 * (ε / 8) := by linarith
                _ = (3 / 8 : ℝ) * ε := by ring
            have hp2k : (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k)
            rw [mul_assoc]
            exact mul_le_mul hp2k hg_mul (by positivity) (by positivity)
          calc |∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k)| * Real.log (N : ℝ)
              ≤ (∑ k ∈ R1, (1 / (p : ℝ) ^ k) * |gCop q (N / p ^ k)|) * Real.log (N : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hlogN.le
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ = ∑ k ∈ R1, (1 / (p : ℝ) ^ k) * |gCop q (N / p ^ k)| * Real.log (N : ℝ) := by
                rw [Finset.sum_mul]
            _ ≤ ∑ k ∈ R1, (1 / (2 : ℝ) ^ k) * ((3 / 8 : ℝ) * ε) := Finset.sum_le_sum hterm
            _ = (∑ k ∈ R1, (1 : ℝ) / (2 : ℝ) ^ k) * ((3 / 8 : ℝ) * ε) := by rw [← Finset.sum_mul]
            _ ≤ 2 * ((3 / 8 : ℝ) * ε) := mul_le_mul_of_nonneg_right hsum_half (by positivity)
            _ = (3 / 4 : ℝ) * ε := by ring
        have h2 : |∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k)| * Real.log (N : ℝ) < ε / 4 := by
          have htail : ∑ k ∈ R2, (1 / (p : ℝ) ^ k) ≤ 2 / Real.sqrt (N : ℝ) :=
            prime_pow_tail_inv_sum_le hp (by omega)
          calc |∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k)| * Real.log (N : ℝ)
              ≤ (∑ k ∈ R2, (1 / (p : ℝ) ^ k) * |gCop q (N / p ^ k)|) * Real.log (N : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hlogN.le
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ (∑ k ∈ R2, (1 / (p : ℝ) ^ k) * B) * Real.log (N : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hlogN.le
                exact Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left (abs_gCop_le_totient q hq1 (N / p ^ k)) (by positivity)
            _ = (∑ k ∈ R2, (1 / (p : ℝ) ^ k)) * B * Real.log (N : ℝ) := by rw [← Finset.sum_mul]
            _ ≤ (2 / Real.sqrt (N : ℝ)) * B * Real.log (N : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hlogN.le
                exact mul_le_mul_of_nonneg_right htail hBpos.le
            _ = 2 * B * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by ring
            _ < ε / 4 := hN1 N hN1le
        rw [hsplit]
        have htri := abs_add_le
          (∑ k ∈ R1, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k))
          (∑ k ∈ R2, (1 / (p : ℝ) ^ k) * gCop q (N / p ^ k))
        have hmul := mul_le_mul_of_nonneg_right htri hlogN.le
        linarith

private lemma div_totient_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (d.totient : ℝ) = ∑ e ∈ d.divisors, (1 : ℝ) / (e.totient : ℝ) := by
  let f : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else (1 : ℝ) / (k.totient : ℝ), by simp⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [f], fun {a b} ha hb hab => ?_⟩
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ↓reduceIte]
    rw [Nat.totient_mul hab]
    push_cast; ring
  have hprod := hf_mult.prodPrimeFactors_one_add_of_squarefree hd
  have hLHS : ∏ p ∈ d.primeFactors, (1 + f p) = (d : ℝ) / (d.totient : ℝ) := by
    have h1 : ∏ p ∈ d.primeFactors, (1 + f p) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primeFactors.mp hp).1
      simp only [f, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte, Nat.totient_prime hpp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
      have hp1ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show p - 1 ≠ 0 by have := hpp.two_le; omega)
      rw [hp1] at hp1ne ⊢
      field_simp [hp1ne]; ring
    rw [h1, Finset.prod_div_distrib]
    have h2 := Nat.totient_mul_prod_primeFactors d
    have hcast : (d.totient : ℝ) * (∏ p ∈ d.primeFactors, (p : ℝ)) =
        (d : ℝ) * ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      have h2R := congrArg (fun n : ℕ => (n : ℝ)) h2
      simpa only [Nat.cast_mul, Nat.cast_prod] using h2R
    have hphipos : (d.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)).ne'
    have hden_pos : (∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ)) ≠ 0 := by
      refine (Finset.prod_pos fun p hp => ?_).ne'
      have hpp := (Nat.mem_primeFactors.mp hp).1
      exact_mod_cast (show 0 < p - 1 by have := hpp.two_le; omega)
    rw [div_eq_div_iff hden_pos hphipos]
    linarith
  have hRHS : ∑ e ∈ d.divisors, f e = ∑ e ∈ d.divisors, (1 : ℝ) / (e.totient : ℝ) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    simp [f, he0]
  rw [← hLHS, hprod, hRHS]

private lemma hPhi_eq_sum_gCop (W U : ℕ) :
    hPhi W U =
      ∑ e ∈ (Finset.Icc 1 U).filter (fun e => Nat.Coprime e W),
        ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) := by
  let D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  have hLHS : hPhi W U =
      ∑ d ∈ D, ∑ e ∈ d.divisors, ((μ d : ℝ) / (d : ℝ)) * ((1 : ℝ) / (e.totient : ℝ)) := by
    unfold hPhi
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hsq : Squarefree d
    · rw [← Finset.mul_sum, ← div_totient_eq_sum_divisors hsq]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
      field_simp [hd0]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  have hsigma1 : ∑ d ∈ D, ∑ e ∈ d.divisors, ((μ d : ℝ) / (d : ℝ)) * ((1 : ℝ) / (e.totient : ℝ)) =
      ∑ p ∈ (D.sigma (fun d => d.divisors)).filter (fun p => Squarefree p.1),
        ((μ p.1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2.totient : ℝ)) := by
    rw [Finset.sum_sigma', ← Finset.sum_filter_add_sum_filter_not _ (fun p => Squarefree p.1)]
    have hz : ∑ p ∈ (D.sigma (fun d => d.divisors)).filter (fun p => ¬ Squarefree p.1),
        ((μ p.1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2.totient : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp hp).2]
      simp
    rw [hz, add_zero]
  have hRHS : ∑ e ∈ D, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) =
      ∑ q ∈ (D.sigma (fun e => (Finset.Icc 1 (U / e)).filter (fun f => Nat.Coprime f (e * W)))).filter
        (fun q => Squarefree q.1 ∧ Squarefree q.2),
        ((μ q.1 : ℝ) / ((q.1 : ℝ) * (q.1.totient : ℝ))) * ((μ q.2 : ℝ) / (q.2 : ℝ)) := by
    have h1 : ∑ e ∈ D, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) =
        ∑ q ∈ D.sigma (fun e => (Finset.Icc 1 (U / e)).filter (fun f => Nat.Coprime f (e * W))),
          ((μ q.1 : ℝ) / ((q.1 : ℝ) * (q.1.totient : ℝ))) * ((μ q.2 : ℝ) / (q.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun e _ => by unfold gCop; rw [Finset.mul_sum]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun q => Squarefree q.1 ∧ Squarefree q.2)]
    have hz : ∑ q ∈ (D.sigma (fun e => (Finset.Icc 1 (U / e)).filter (fun f => Nat.Coprime f (e * W)))).filter
        (fun q => ¬ (Squarefree q.1 ∧ Squarefree q.2)),
        ((μ q.1 : ℝ) / ((q.1 : ℝ) * (q.1.totient : ℝ))) * ((μ q.2 : ℝ) / (q.2 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hnot := (Finset.mem_filter.mp hq).2
      by_cases h1' : Squarefree q.1
      · have h2' : ¬ Squarefree q.2 := fun h => hnot ⟨h1', h⟩
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h2']; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1']; simp
    rw [hz, add_zero]
  rw [hLHS, hsigma1, hRHS]
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, D, Finset.mem_Icc, Nat.mem_divisors,
      Nat.coprime_mul_iff_right] at hp ⊢
    obtain ⟨⟨⟨⟨hd1, hdU⟩, hdW⟩, hedvd, _⟩, hdsq⟩ := hp
    have he1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hedvd hd1
    have heU : p.2 ≤ U := (Nat.le_of_dvd hd1 hedvd).trans hdU
    have heW : Nat.Coprime p.2 W := hdW.coprime_dvd_left hedvd
    have hf1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hd1 hedvd) he1
    have hfU : p.1 / p.2 ≤ U / p.2 := Nat.div_le_div_right hdU
    have hfW : Nat.Coprime (p.1 / p.2) W := hdW.coprime_dvd_left (Nat.div_dvd_of_dvd hedvd)
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hedvd
    have hsq_split : Nat.Coprime p.2 (p.1 / p.2) ∧ Squarefree p.2 ∧ Squarefree (p.1 / p.2) := by
      rw [← hmul] at hdsq
      exact Nat.squarefree_mul_iff.mp hdsq
    exact ⟨⟨⟨⟨he1, heU⟩, heW⟩, ⟨⟨hf1, hfU⟩, hsq_split.1.symm, hfW⟩⟩, hsq_split.2.1, hsq_split.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
    have h1 : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' hp₁.1.2.1, ← Nat.mul_div_cancel' hp₂.1.2.1, hq, h2]
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, D, Finset.mem_Icc,
      Nat.coprime_mul_iff_right] at hq
    obtain ⟨⟨⟨⟨he1, _⟩, heW⟩, ⟨⟨hf1, hfU⟩, hfe, hfW⟩⟩, hsqe, hsqf⟩ := hq
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, D, Finset.mem_Icc,
        Nat.mem_divisors]
      have hprodU : q.1 * q.2 ≤ U := (Nat.mul_le_mul_left q.1 hfU).trans (Nat.mul_div_le U q.1)
      have hsq_mul : Squarefree (q.1 * q.2) := (Nat.squarefree_mul hfe.symm).mpr ⟨hsqe, hsqf⟩
      exact ⟨⟨⟨⟨Nat.mul_pos he1 hf1, hprodU⟩, heW.mul_left hfW⟩, dvd_mul_right _ _, by positivity⟩, hsq_mul⟩
    · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 he1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at hp
    obtain ⟨⟨_, hedvd, _⟩, hdsq⟩ := hp
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hedvd
    have hcop : Nat.Coprime p.2 (p.1 / p.2) := by
      rw [← hmul] at hdsq; exact (Nat.squarefree_mul_iff.mp hdsq).1
    have hmu : (μ p.1 : ℝ) = (μ p.2 : ℝ) * (μ (p.1 / p.2) : ℝ) := by
      have hmu_int : μ p.1 = μ p.2 * μ (p.1 / p.2) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      exact_mod_cast hmu_int
    have hcast : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    rw [hmu, hcast]; ring

private lemma seven_pow_card_div_mul_totient_le {e : ℕ} (he : Squarefree e)
    (h101 : ∀ p ∈ e.primeFactors, 101 ≤ p) :
    (7 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * (e.totient : ℝ)) ≤
      1 / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
  have hepos_nat : 0 < e := Nat.pos_of_ne_zero he.ne_zero
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos_nat
  have hphipos : (0 : ℝ) < (e.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hepos_nat)
  have hsqpos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr hepos
  have hprod_e : ∏ p ∈ e.primeFactors, p = e := Nat.prod_primeFactors_of_squarefree he
  have hprod_phi : ∏ p ∈ e.primeFactors, (p - 1) = e.totient := by
    have h := Nat.totient_mul_prod_primeFactors e
    rw [hprod_e] at h
    exact (Nat.mul_left_cancel hepos_nat (by linarith)).symm
  have hsq_le : ((7 : ℝ) ^ e.primeFactors.card * (e : ℝ) / (e.totient : ℝ)) ^ 2 ≤ (e : ℝ) := by
    have hrew : ((7 : ℝ) ^ e.primeFactors.card * (e : ℝ) / (e.totient : ℝ)) ^ 2 =
        ∏ p ∈ e.primeFactors, ((7 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 2) := by
      rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
      have hce : (∏ p ∈ e.primeFactors, (p : ℝ)) = (e : ℝ) := by
        have hR := congrArg (fun n : ℕ => (n : ℝ)) hprod_e
        simpa only [Nat.cast_prod] using hR
      have hcp : (∏ p ∈ e.primeFactors, ((p - 1 : ℕ) : ℝ)) = (e.totient : ℝ) := by
        have hR := congrArg (fun n : ℕ => (n : ℝ)) hprod_phi
        simpa only [Nat.cast_prod] using hR
      rw [hce, hcp]
    rw [hrew]
    calc ∏ p ∈ e.primeFactors, ((7 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 2)
        ≤ ∏ p ∈ e.primeFactors, (p : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have hp101 : 101 ≤ p := h101 p hp
          have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
          rw [div_pow, div_le_iff₀ (pow_pos hp1pos 2)]
          have hpR : (101 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp101
          have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          rw [hsub]
          nlinarith
      _ = (e : ℝ) := by
          have hR := congrArg (fun n : ℕ => (n : ℝ)) hprod_e
          simpa only [Nat.cast_prod] using hR
  have hle_sqrt : (7 : ℝ) ^ e.primeFactors.card * (e : ℝ) / (e.totient : ℝ) ≤ Real.sqrt (e : ℝ) :=
    Real.le_sqrt_of_sq_le hsq_le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hmul := mul_le_mul_of_nonneg_right hle_sqrt hphipos.le
  rw [div_mul_cancel₀ _ hphipos.ne'] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul hsqpos.le
  have hsq : Real.sqrt (e : ℝ) * (e.totient : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) * (e.totient : ℝ) := by
    calc Real.sqrt (e : ℝ) * (e.totient : ℝ) * Real.sqrt (e : ℝ)
        = (Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ)) * (e.totient : ℝ) := by ring
      _ = (e : ℝ) * (e.totient : ℝ) := by rw [Real.mul_self_sqrt hepos.le]
  have hmul2' :
      (7 : ℝ) ^ e.primeFactors.card * ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
        Real.sqrt (e : ℝ) * (e.totient : ℝ) * Real.sqrt (e : ℝ) := by
    rw [← mul_assoc]
    exact hmul2
  exact hmul2'.trans_eq hsq

private lemma inv_totient_sq_le_inv_mul_sqrt {e : ℕ} (he : Squarefree e)
    (h101 : ∀ p ∈ e.primeFactors, 101 ≤ p) :
    (1 : ℝ) / ((e.totient : ℝ) ^ 2) ≤ 1 / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
  have hepos_nat : 0 < e := Nat.pos_of_ne_zero he.ne_zero
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos_nat
  have hphipos : (0 : ℝ) < (e.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hepos_nat)
  have hprod_e : ∏ p ∈ e.primeFactors, p = e := Nat.prod_primeFactors_of_squarefree he
  have hprod_phi : ∏ p ∈ e.primeFactors, (p - 1) = e.totient := by
    have h := Nat.totient_mul_prod_primeFactors e
    rw [hprod_e] at h
    exact (Nat.mul_left_cancel hepos_nat (by linarith)).symm
  have hpow4 : (e : ℝ) ^ 3 ≤ (e.totient : ℝ) ^ 4 := by
    have hce : (∏ p ∈ e.primeFactors, (p : ℝ)) = (e : ℝ) := by
      have hR := congrArg (fun n : ℕ => (n : ℝ)) hprod_e
      simpa only [Nat.cast_prod] using hR
    have hcp : (∏ p ∈ e.primeFactors, ((p - 1 : ℕ) : ℝ)) = (e.totient : ℝ) := by
      have hR := congrArg (fun n : ℕ => (n : ℝ)) hprod_phi
      simpa only [Nat.cast_prod] using hR
    rw [← hce, ← hcp, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
    have hp101 : 101 ≤ p := h101 p hp
    have hpR : (101 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp101
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsub]
    have h1 : 2 * (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show (2 * (p : ℝ)) * (p : ℝ) ^ 2 = 2 * (p : ℝ) ^ 3 by ring,
      show ((p : ℝ) - 1) ^ 2 * (2 * ((p : ℝ) - 1) ^ 2) = 2 * ((p : ℝ) - 1) ^ 4 by ring]
  have hsq : ((e : ℝ) * Real.sqrt (e : ℝ)) ^ 2 ≤ ((e.totient : ℝ) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hepos.le]
    have h1 : (e : ℝ) ^ 2 * (e : ℝ) = (e : ℝ) ^ 3 := by ring
    have h2 : ((e.totient : ℝ) ^ 2) ^ 2 = (e.totient : ℝ) ^ 4 := by ring
    rw [h1, h2]; exact hpow4
  have hle : (e : ℝ) * Real.sqrt (e : ℝ) ≤ (e.totient : ℝ) ^ 2 :=
    le_of_sq_le_sq hsq (by positivity)
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hle

private lemma tendsto_log_div_sqrt_natSqrt :
    Tendsto (fun U : ℕ => Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsq1 : Tendsto (fun U : ℕ => Real.sqrt (U : ℝ)) atTop atTop :=
    (Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)).comp tendsto_natCast_atTop_atTop
  have hsq2 : Tendsto (fun U : ℕ => Real.sqrt (Real.sqrt (U : ℝ))) atTop atTop :=
    (Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)).comp hsq1
  have hsq3 : Tendsto (fun U : ℕ => Real.sqrt (Real.sqrt (Real.sqrt (U : ℝ)))) atTop atTop :=
    (Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)).comp hsq2
  have hbd : ∀ᶠ U : ℕ in atTop,
      ‖Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)‖ ≤
        16 / Real.sqrt (Real.sqrt (Real.sqrt (U : ℝ))) := by
    filter_upwards [eventually_ge_atTop 16] with U hU
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
    have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
    have hsqU_ge4 : 4 ≤ Nat.sqrt U := Nat.le_sqrt'.mpr (by omega)
    have hsqU_ge : Real.sqrt (U : ℝ) / 2 ≤ (Nat.sqrt U : ℝ) := by
      have hlt : (U : ℝ) ≤ (2 * (Nat.sqrt U : ℝ)) ^ 2 := by
        have h1 : U < (Nat.sqrt U + 1) ^ 2 := by simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' U
        have h2 : U ≤ (2 * Nat.sqrt U) ^ 2 := h1.le.trans (Nat.pow_le_pow_left (by omega) 2)
        exact_mod_cast h2
      have h1 := Real.sqrt_le_sqrt hlt
      rw [Real.sqrt_sq (by positivity)] at h1
      linarith
    have h1 : Real.sqrt (Real.sqrt (U : ℝ) / 2) ≤ Real.sqrt ((Nat.sqrt U : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hsqU_ge
    have h2 : Real.sqrt (Real.sqrt (U : ℝ)) / 2 ≤ Real.sqrt ((Nat.sqrt U : ℕ) : ℝ) := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hdiv : Real.sqrt (Real.sqrt (U : ℝ) / 2) = Real.sqrt (Real.sqrt (U : ℝ)) / Real.sqrt 2 :=
        Real.sqrt_div (Real.sqrt_nonneg _) 2
      rw [hdiv] at h1
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq2).trans h1
    have hlog_sq : Real.log (U : ℝ) = 2 * Real.log (Real.sqrt (U : ℝ)) := by
      rw [Real.log_sqrt hUpos.le]; ring
    rw [Real.norm_of_nonneg (by positivity)]
    have hsqsq_pos : 0 < Real.sqrt (Real.sqrt (U : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hUpos)
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (U : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ U by omega))
    calc Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)
        ≤ Real.log (U : ℝ) / (Real.sqrt (Real.sqrt (U : ℝ)) / 2) :=
          div_le_div_of_nonneg_left hlogU (by positivity) h2
      _ = 4 * (Real.log (Real.sqrt (U : ℝ)) / Real.sqrt (Real.sqrt (U : ℝ))) := by
          rw [hlog_sq]; ring
      _ ≤ 4 * (4 / Real.sqrt (Real.sqrt (Real.sqrt (U : ℝ)))) :=
          mul_le_mul_of_nonneg_left (log_div_sqrt_le (Real.sqrt (U : ℝ)) h1_le_sq) (by norm_num)
      _ = 16 / Real.sqrt (Real.sqrt (Real.sqrt (U : ℝ))) := by ring
  exact squeeze_zero_norm' hbd (tendsto_const_nhds.div_atTop hsq3)

private lemma hPhi_range1_tendsto_zero {W : ℕ} (hW : 1 ≤ W) (E : ℕ) :
    Tendsto (fun U : ℕ =>
      ∑ e ∈ (Finset.Icc 1 E).filter (fun e => Nat.Coprime e W),
        ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ))
      atTop (𝓝 0) := by
  let DE := (Finset.Icc 1 E).filter (fun e => Nat.Coprime e W)
  have hterm : ∀ e ∈ DE, Tendsto (fun U : ℕ =>
      ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ))
      atTop (𝓝 0) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hdiv_inf : Tendsto (fun U : ℕ => U / e) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => by
        filter_upwards [eventually_ge_atTop (b * e)] with U hU
        exact (Nat.le_div_iff_mul_le he1).mpr hU
    have hg0 : Tendsto (fun U : ℕ => gCop (e * W) (U / e) * Real.log ((U / e : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_gCop_mul_log (e * W) (Nat.mul_pos he1 hW)).comp hdiv_inf
    have hlog_ratio : ∀ᶠ U : ℕ in atTop,
        |gCop (e * W) (U / e) * Real.log (U : ℝ)| ≤
          2 * |gCop (e * W) (U / e) * Real.log ((U / e : ℕ) : ℝ)| := by
      filter_upwards [eventually_ge_atTop (4 * e ^ 2)] with U hU
      have hUe2 : 2 ≤ U / e := (Nat.le_div_iff_mul_le he1).mpr (by nlinarith)
      have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by nlinarith)
      have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by nlinarith))
      have hlogq : 0 < Real.log ((U / e : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < U / e by omega))
      have hU_le_sq : (U : ℝ) ≤ ((U / e : ℕ) : ℝ) ^ 2 := by
        have h1 : 2 * e ≤ U / e := (Nat.le_div_iff_mul_le he1).mpr (by nlinarith)
        have hnat : U ≤ (U / e) ^ 2 := by
          have hda := Nat.div_add_mod U e; have hm := Nat.mod_lt U he1; nlinarith
        exact_mod_cast hnat
      have hlog_le : Real.log (U : ℝ) ≤ 2 * Real.log ((U / e : ℕ) : ℝ) := by
        have h2 := Real.log_le_log hUpos hU_le_sq
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      rw [abs_mul, abs_mul, abs_of_pos hlogU, abs_of_pos hlogq]
      nlinarith [abs_nonneg (gCop (e * W) (U / e))]
    have hg_logU : Tendsto (fun U : ℕ => gCop (e * W) (U / e) * Real.log (U : ℝ)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℕ => 2 * |gCop (e * W) (U / e) * Real.log ((U / e : ℕ) : ℝ)|) atTop (𝓝 0) := by
        simpa using hg0.abs.const_mul (2 : ℝ)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hlog_ratio] with U hU
      simpa only [Real.norm_eq_abs] using hU
    have hrew : (fun U : ℕ =>
        ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)) =
        (fun U : ℕ => ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * (gCop (e * W) (U / e) * Real.log (U : ℝ))) := by
      ext U; ring
    rw [hrew]
    simpa using hg_logU.const_mul ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ)))
  simpa using tendsto_finsetSum DE hterm

private lemma tendsto_hPhi_mul_log {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    Tendsto (fun U : ℕ => hPhi W U * Real.log (U : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C0, hC02, hC0⟩ := abs_gCop_uniform
  set CW : ℝ := C0 * (7 : ℝ) ^ W.primeFactors.card
  have hCWpos : 0 < CW := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E, hE2, hE_small⟩ : ∃ E : ℕ, 2 ≤ E ∧ 8 * CW / Real.sqrt (E : ℝ) < ε / 3 := by
    obtain ⟨E0, hE0⟩ := exists_nat_gt ((24 * CW / ε) ^ 2)
    refine ⟨max E0 2, le_max_right _ _, ?_⟩
    have hEpos : (0 : ℝ) < (max E0 2 : ℕ) := by exact_mod_cast (show 0 < max E0 2 by omega)
    have hsq_gt : 24 * CW / ε < Real.sqrt ((max E0 2 : ℕ) : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hE0.trans_le (by exact_mod_cast le_max_left E0 2)
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hEpos)]
    have h1 := (div_lt_iff₀ hε).mp hsq_gt
    linarith
  let DE := (Finset.Icc 1 E).filter (fun e => Nat.Coprime e W)
  have hRange1 := hPhi_range1_tendsto_zero hW E
  have hlog_sqsq := tendsto_log_div_sqrt_natSqrt
  have hev1 : ∀ᶠ U : ℕ in atTop,
      |∑ e ∈ DE, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)| < ε / 3 := by
    filter_upwards [hRange1.eventually (Metric.ball_mem_nhds 0 (by linarith : (0 : ℝ) < ε / 3))] with U hU
    simpa [Real.dist_eq] using hU
  have hev2 : ∀ᶠ U : ℕ in atTop,
      Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ) ≤ 1 := by
    filter_upwards [hlog_sqsq.eventually (Iio_mem_nhds zero_lt_one)] with U hU
    exact hU.le
  have hev3 : ∀ᶠ U : ℕ in atTop,
      4 * ((W : ℝ) / (W.totient : ℝ)) * (Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)) < ε / 3 := by
    have hmul : Tendsto (fun U : ℕ =>
        4 * ((W : ℝ) / (W.totient : ℝ)) * (Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using hlog_sqsq.const_mul (4 * ((W : ℝ) / (W.totient : ℝ)))
    exact hmul.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
  have hev_all := ((hev1.and hev2).and hev3).and (eventually_ge_atTop (max ((E + 1) ^ 2) 16))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨U0, hU0⟩ := hev_all
  refine ⟨U0, fun U hU => ?_⟩
  obtain ⟨⟨⟨hR1, hR2_log⟩, hR3_bd⟩, hUbig⟩ := hU0 U hU
  have hE1_sq : E + 1 ≤ Nat.sqrt U := Nat.le_sqrt'.mpr ((le_max_left _ _).trans hUbig)
  have hU16 : 16 ≤ U := (le_max_right _ _).trans hUbig
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  rw [Real.dist_eq, sub_zero, hPhi_eq_sum_gCop, Finset.sum_mul]
  let DU := (Finset.Icc 1 U).filter (fun e => Nat.Coprime e W)
  let D1 := DU.filter (fun e => e ≤ E)
  let D2 := DU.filter (fun e => E < e ∧ e ≤ Nat.sqrt U)
  let D3 := DU.filter (fun e => Nat.sqrt U < e)
  have hD1_eq : D1 = DE := by
    ext e
    simp only [D1, DU, DE, Finset.mem_filter, Finset.mem_Icc]
    have hEU : E ≤ U := by
      have : E + 1 ≤ U := hE1_sq.trans (Nat.sqrt_le_self U)
      omega
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hcop⟩, hle⟩; exact ⟨⟨h1, hle⟩, hcop⟩
    · rintro ⟨⟨h1, hle⟩, hcop⟩; exact ⟨⟨⟨h1, hle.trans hEU⟩, hcop⟩, hle⟩
  have hDU_split : ∀ f : ℕ → ℝ, ∑ e ∈ DU, f e = (∑ e ∈ D1, f e) + (∑ e ∈ D2, f e) + ∑ e ∈ D3, f e := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not DU (fun e => e ≤ E)]
    have hrest : ∑ e ∈ DU.filter (fun e => ¬ e ≤ E), f e = (∑ e ∈ D2, f e) + ∑ e ∈ D3, f e := by
      rw [← Finset.sum_filter_add_sum_filter_not (DU.filter (fun e => ¬ e ≤ E)) (fun e => e ≤ Nat.sqrt U)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e; simp only [D2, Finset.mem_filter, not_le]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [D3, Finset.mem_filter, not_le]
        constructor
        · rintro ⟨⟨heDU, _⟩, hgt⟩; exact ⟨heDU, hgt⟩
        · rintro ⟨heDU, hgt⟩; exact ⟨⟨heDU, by omega⟩, hgt⟩
    rw [hrest, add_assoc]
  rw [hDU_split, hD1_eq]
  -- Bound Range 2: E < e ≤ Nat.sqrt U
  have hR2 : |∑ e ∈ D2, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)| < ε / 3 := by
    have hterm2 : ∀ e ∈ D2,
        |((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)| ≤
          4 * CW * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
      intro e he
      have heDU := (Finset.mem_filter.mp he).1
      have ⟨heE, heSq⟩ := (Finset.mem_filter.mp he).2
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp heDU).1).1
      have heW : Nat.Coprime e W := (Finset.mem_filter.mp heDU).2
      by_cases hsq : Squarefree e
      · have hUe_ge : Nat.sqrt U ≤ U / e :=
          (Nat.le_div_iff_mul_le he1).mpr (by nlinarith [Nat.sqrt_le U])
        have hUe2 : 2 ≤ U / e := (by omega : 2 ≤ Nat.sqrt U).trans hUe_ge
        have hg := hC0 (e * W) (Nat.mul_pos he1 hW) (U / e) hUe2
        have hpf_le : (e * W).primeFactors.card ≤ e.primeFactors.card + W.primeFactors.card := by
          rw [Nat.primeFactors_mul (by omega) (by omega)]
          exact Finset.card_union_le _ _
        have h7_le : C0 * (7 : ℝ) ^ (e * W).primeFactors.card ≤ CW * (7 : ℝ) ^ e.primeFactors.card := by
          have : (7 : ℝ) ^ (e * W).primeFactors.card ≤ (7 : ℝ) ^ (e.primeFactors.card + W.primeFactors.card) :=
            pow_le_pow_right₀ (by norm_num) hpf_le
          dsimp only [CW]
          rw [pow_add] at this
          nlinarith [show (0 : ℝ) ≤ C0 by linarith]
        have hlog_le : Real.log (U : ℝ) / Real.log ((U / e : ℕ) : ℝ) ≤ 3 := by
          have hlogq : 0 < Real.log ((U / e : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < U / e by omega))
          rw [div_le_iff₀ hlogq]
          have hU_cube : U ≤ (Nat.sqrt U) ^ 3 := by
            have hlt := Nat.lt_succ_sqrt U
            have hsq3 : 3 ≤ Nat.sqrt U := by omega
            nlinarith [show (Nat.sqrt U) ^ 3 = Nat.sqrt U * Nat.sqrt U * Nat.sqrt U by ring]
          have hU_q3 : (U : ℝ) ≤ ((U / e : ℕ) : ℝ) ^ 3 := by
            exact_mod_cast hU_cube.trans (Nat.pow_le_pow_left hUe_ge 3)
          have h2 := Real.log_le_log hUpos hU_q3
          rw [Real.log_pow] at h2; push_cast at h2; linarith
        have hsq_le : Real.log (U : ℝ) / Real.sqrt ((U / e : ℕ) : ℝ) ≤ 1 := by
          refine (div_le_div_of_nonneg_left hlogU.le
            (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Nat.sqrt U by omega)))
            (Real.sqrt_le_sqrt (by exact_mod_cast hUe_ge))).trans hR2_log
        have hg_log : |gCop (e * W) (U / e)| * Real.log (U : ℝ) ≤ 4 * CW * (7 : ℝ) ^ e.primeFactors.card := by
          have hsum_le : (1 / Real.log ((U / e : ℕ) : ℝ) + 1 / Real.sqrt ((U / e : ℕ) : ℝ)) * Real.log (U : ℝ) ≤ 4 := by
            rw [add_mul, one_div_mul_eq_div, one_div_mul_eq_div]; linarith
          calc |gCop (e * W) (U / e)| * Real.log (U : ℝ)
              ≤ (C0 * (7 : ℝ) ^ (e * W).primeFactors.card *
                  (1 / Real.log ((U / e : ℕ) : ℝ) + 1 / Real.sqrt ((U / e : ℕ) : ℝ))) * Real.log (U : ℝ) :=
                mul_le_mul_of_nonneg_right hg hlogU.le
            _ ≤ (CW * (7 : ℝ) ^ e.primeFactors.card) *
                  ((1 / Real.log ((U / e : ℕ) : ℝ) + 1 / Real.sqrt ((U / e : ℕ) : ℝ)) * Real.log (U : ℝ)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right h7_le (by positivity)
            _ ≤ (CW * (7 : ℝ) ^ e.primeFactors.card) * 4 :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 4 * CW * (7 : ℝ) ^ e.primeFactors.card := by ring
        have he101 : ∀ p ∈ e.primeFactors, 101 ≤ p := fun p hp =>
          h101 p (Nat.mem_primeFactors.mp hp).1 (heW.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
        have hmu1 : |(μ e : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
        have h7bound := seven_pow_card_div_mul_totient_le hsq he101
        have hephipos : (0 : ℝ) < (e : ℝ) * (e.totient : ℝ) := by
          have : 0 < e.totient := Nat.totient_pos.mpr he1
          positivity
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hephipos, abs_of_pos hlogU, mul_assoc]
        calc |(μ e : ℝ)| / ((e : ℝ) * (e.totient : ℝ)) * (|gCop (e * W) (U / e)| * Real.log (U : ℝ))
            ≤ (1 / ((e : ℝ) * (e.totient : ℝ))) * (4 * CW * (7 : ℝ) ^ e.primeFactors.card) :=
              mul_le_mul (div_le_div_of_nonneg_right hmu1 hephipos.le) hg_log (by positivity) (by positivity)
          _ = 4 * CW * ((7 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * (e.totient : ℝ))) := by ring
          _ ≤ 4 * CW * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
              mul_le_mul_of_nonneg_left h7bound (by positivity)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp only [Int.cast_zero, zero_div, zero_mul, abs_zero]
        positivity
    calc |∑ e ∈ D2, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)|
        ≤ ∑ e ∈ D2, 4 * CW * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm2)
      _ = 4 * CW * ∑ e ∈ D2, (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 4 * CW * ∑ e ∈ Finset.Ioc E (Nat.sqrt U), (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro e he
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
          exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
      _ ≤ 4 * CW * (2 / Real.sqrt (E : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_Ioc_le E (Nat.sqrt U) (by omega) (by omega)) (by positivity)
      _ = 8 * CW / Real.sqrt (E : ℝ) := by ring
      _ < ε / 3 := hE_small
  -- Bound Range 3: Nat.sqrt U < e ≤ U
  have hR3 : |∑ e ∈ D3, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)| < ε / 3 := by
    have hterm3 : ∀ e ∈ D3,
        |((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)| ≤
          (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
      intro e he
      have heDU := (Finset.mem_filter.mp he).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp heDU).1).1
      have heW : Nat.Coprime e W := (Finset.mem_filter.mp heDU).2
      by_cases hsq : Squarefree e
      · have hg := abs_gCop_le_totient (e * W) (Nat.mul_pos he1 hW) (U / e)
        rw [Nat.totient_mul heW] at hg
        have he101 : ∀ p ∈ e.primeFactors, 101 ≤ p := fun p hp =>
          h101 p (Nat.mem_primeFactors.mp hp).1 (heW.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
        have hmu1 : |(μ e : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
        have hephipos : (0 : ℝ) < (e : ℝ) * (e.totient : ℝ) := by
          have : 0 < e.totient := Nat.totient_pos.mpr he1; positivity
        have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
        have hphie_pos : (0 : ℝ) < (e.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr he1)
        have hphiW_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hW)
        have hprod_eq : (1 / ((e : ℝ) * (e.totient : ℝ))) * (2 * (((e * W : ℕ) : ℝ) / ((e.totient * W.totient : ℕ) : ℝ))) * Real.log (U : ℝ) =
            (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (1 / ((e.totient : ℝ) ^ 2)) := by
          push_cast; field_simp [hepos.ne', hphie_pos.ne', hphiW_pos.ne']
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hephipos, abs_of_pos hlogU]
        calc |(μ e : ℝ)| / ((e : ℝ) * (e.totient : ℝ)) * |gCop (e * W) (U / e)| * Real.log (U : ℝ)
            ≤ (1 / ((e : ℝ) * (e.totient : ℝ))) *
                (2 * (((e * W : ℕ) : ℝ) / ((e.totient * W.totient : ℕ) : ℝ))) * Real.log (U : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hlogU.le
              exact mul_le_mul (div_le_div_of_nonneg_right hmu1 hephipos.le) hg (abs_nonneg _) (by positivity)
          _ = (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (1 / ((e.totient : ℝ) ^ 2)) := hprod_eq
          _ ≤ (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
              mul_le_mul_of_nonneg_left (inv_totient_sq_le_inv_mul_sqrt hsq he101) (by positivity)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp only [Int.cast_zero, zero_div, zero_mul, abs_zero]
        positivity
    calc |∑ e ∈ D3, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)|
        ≤ ∑ e ∈ D3, (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm3)
      _ = (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * ∑ e ∈ D3, (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) *
            ∑ e ∈ Finset.Ioc (Nat.sqrt U) U, (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro e he
          have heU := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
          have heGt := (Finset.mem_filter.mp he).2
          exact Finset.mem_Ioc.mpr ⟨heGt, heU⟩
      _ ≤ (2 * ((W : ℝ) / (W.totient : ℝ)) * Real.log (U : ℝ)) * (2 / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_inv_mul_sqrt_Ioc_le (Nat.sqrt U) U (by omega) (Nat.sqrt_le_self U)) (by positivity)
      _ = 4 * ((W : ℝ) / (W.totient : ℝ)) * (Real.log (U : ℝ) / Real.sqrt ((Nat.sqrt U : ℕ) : ℝ)) := by ring
      _ < ε / 3 := hR3_bd
  set S1 := ∑ e ∈ DE, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)
  set S2 := ∑ e ∈ D2, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)
  set S3 := ∑ e ∈ D3, ((μ e : ℝ) / ((e : ℝ) * (e.totient : ℝ))) * gCop (e * W) (U / e) * Real.log (U : ℝ)
  calc |S1 + S2 + S3| ≤ |S1 + S2| + |S3| := abs_add_le _ _
    _ ≤ |S1| + |S2| + |S3| := by linarith [abs_add_le S1 S2]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma hPhi_zero (M : ℕ) : hPhi M 0 = 0 := by
  simp [hPhi]

private lemma hPhi_mul_prime_step {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z : ℕ) :
    hPhi (p * M) z = hPhi M z + (1 / ((p - 1 : ℕ) : ℝ)) * hPhi (p * M) (z / p) := by
  let S := (Finset.Icc 1 z).filter (fun d => Nat.Coprime d M)
  have hsplit : hPhi M z =
      (∑ d ∈ S.filter (fun d => ¬ p ∣ d), (μ d : ℝ) / (d.totient : ℝ)) +
      ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d.totient : ℝ) := by
    unfold hPhi
    rw [← Finset.sum_filter_add_sum_filter_not S (fun d => ¬ p ∣ d)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp
  have h1 : ∑ d ∈ S.filter (fun d => ¬ p ∣ d), (μ d : ℝ) / (d.totient : ℝ) = hPhi (p * M) z := by
    unfold hPhi
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [S, Finset.mem_filter, Nat.coprime_mul_iff_right]
    have hcop : Nat.Coprime d p ↔ ¬ p ∣ d := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    tauto
  have h2 : ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d.totient : ℝ) =
      -(1 / ((p - 1 : ℕ) : ℝ)) * hPhi (p * M) (z / p) := by
    have h2a : ∑ d ∈ S.filter (fun d => p ∣ d), (μ d : ℝ) / (d.totient : ℝ) =
        ∑ d ∈ (S.filter (fun d => p ∣ d)).filter (fun d => ¬ p * p ∣ d), (μ d : ℝ) / (d.totient : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun d => p ∣ d)) (fun d => ¬ p * p ∣ d)]
      have hzero : ∑ d ∈ (S.filter (fun d => p ∣ d)).filter (fun d => ¬ ¬ p * p ∣ d),
          (μ d : ℝ) / (d.totient : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hpp : p * p ∣ d := of_not_not (Finset.mem_filter.mp hd).2
        have hnsq : ¬ Squarefree d := fun hsq => hp.not_isUnit (hsq p hpp)
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      rw [hzero, add_zero]
    rw [h2a]
    unfold hPhi
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun d => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at hd ⊢
      obtain ⟨⟨⟨⟨hd1, hdz⟩, hdM⟩, hpd⟩, hppnd⟩ := hd
      have hq1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hp.pos
      have hqz : d / p ≤ z / p := Nat.div_le_div_right hdz
      have hqnd : ¬ p ∣ d / p := by
        intro hq
        apply hppnd
        obtain ⟨k, hk⟩ := hq
        refine ⟨k, ?_⟩
        have hdp := Nat.mul_div_cancel' hpd
        rw [hk] at hdp; linarith
      exact ⟨⟨hq1, hqz⟩, by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; exact hqnd,
        hdM.coprime_dvd_left (Nat.div_dvd_of_dvd hpd)⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1' : p ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
      have h2' : p ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
      rw [← Nat.mul_div_cancel' h1', ← Nat.mul_div_cancel' h2', heq]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at hq
      obtain ⟨⟨hq1, hqz⟩, hqp, hqM⟩ := hq
      refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.pos⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc]
      have hpqz : p * q ≤ z := (Nat.mul_le_mul_left p hqz).trans (Nat.mul_div_le z p)
      have hpM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hndvd
      have hppnd : ¬ p * p ∣ p * q := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp hqp.symm) ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
      exact ⟨⟨⟨⟨Nat.mul_pos hp.pos hq1, hpqz⟩, hpM.mul_left hqM⟩, dvd_mul_right p q⟩, hppnd⟩
    · intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hpd⟩, hppnd⟩ := hd
      have hqnd : ¬ p ∣ d / p := by
        intro hq
        apply hppnd
        obtain ⟨k, hk⟩ := hq
        refine ⟨k, ?_⟩
        have hdp := Nat.mul_div_cancel' hpd
        rw [hk] at hdp; linarith
      have hcop : Nat.Coprime p (d / p) := hp.coprime_iff_not_dvd.mpr hqnd
      have hmul_d : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hmu : (μ d : ℝ) = -(μ (d / p) : ℝ) := by
        have hmu_int : μ d = -μ (d / p) := by
          conv_lhs => rw [← hmul_d]
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        exact_mod_cast hmu_int
      have hphi : (d.totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (((d / p).totient : ℕ) : ℝ) := by
        have h : d.totient = (p - 1) * (d / p).totient := by
          conv_lhs => rw [← hmul_d]
          exact Nat.totient_mul_of_prime_of_not_dvd hp hqnd
        exact_mod_cast h
      rw [hmu, hphi]; ring
  linarith

private lemma hPhi_mul_prime_unroll_gen {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z K : ℕ) :
    hPhi (p * M) z =
      (∑ k ∈ Finset.range K, (1 / ((p - 1 : ℕ) : ℝ) ^ k) * hPhi M (z / p ^ k)) +
      (1 / ((p - 1 : ℕ) : ℝ) ^ K) * hPhi (p * M) (z / p ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, hPhi_mul_prime_step hp hndvd (z / p ^ K),
      Nat.div_div_eq_div_mul, ← pow_succ]
    have hpow : (1 / ((p - 1 : ℕ) : ℝ) ^ K) * (1 / ((p - 1 : ℕ) : ℝ)) =
        1 / ((p - 1 : ℕ) : ℝ) ^ (K + 1) := by
      rw [pow_succ]; ring
    linarith [show (1 / ((p - 1 : ℕ) : ℝ) ^ K) * (hPhi M (z / p ^ K) +
        (1 / ((p - 1 : ℕ) : ℝ)) * hPhi (p * M) (z / p ^ (K + 1))) =
      (1 / ((p - 1 : ℕ) : ℝ) ^ K) * hPhi M (z / p ^ K) +
        (1 / ((p - 1 : ℕ) : ℝ) ^ (K + 1)) * hPhi (p * M) (z / p ^ (K + 1)) by
      rw [mul_add, ← mul_assoc, hpow]]

private lemma hPhi_mul_prime_unroll {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) (z : ℕ) :
    hPhi (p * M) z =
      ∑ k ∈ Finset.range (z + 1), (1 / ((p - 1 : ℕ) : ℝ) ^ k) * hPhi M (z / p ^ k) := by
  have hlt : z < p ^ (z + 1) := by
    calc z < 2 ^ z := Nat.lt_two_pow_self
      _ ≤ 2 ^ (z + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ z)
      _ ≤ p ^ (z + 1) := Nat.pow_le_pow_left hp.two_le (z + 1)
  have h := hPhi_mul_prime_unroll_gen hp hndvd z (z + 1)
  rw [Nat.div_eq_of_lt hlt, hPhi_zero, mul_zero, add_zero] at h
  exact h

private lemma tendsto_hPhi_zero {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    Tendsto (fun U : ℕ => hPhi W U) atTop (𝓝 0) := by
  have hmul := tendsto_hPhi_mul_log hW h101
  have hbd : ∀ᶠ U : ℕ in atTop, ‖hPhi W U‖ ≤ |hPhi W U * Real.log (U : ℝ)| := by
    filter_upwards [eventually_ge_atTop 3] with U hU
    have hlog1 : (1 : ℝ) ≤ Real.log (U : ℝ) := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < U by omega))]
      have h3 : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
      linarith [Real.exp_one_lt_d9]
    have hlog_pos : 0 < Real.log (U : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlog_pos]
    nlinarith [abs_nonneg (hPhi W U)]
  exact squeeze_zero_norm' hbd (by simpa using hmul.abs)

private lemma exists_bound_hPhi {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    ∃ MW : ℝ, 0 < MW ∧ ∀ n : ℕ, |hPhi W n| ≤ MW := by
  have h0 := tendsto_hPhi_zero hW h101
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N0, hN0⟩ := h0 1 zero_lt_one
  let B := ∑ n ∈ Finset.range (N0 + 1), |hPhi W n|
  refine ⟨B + 1, by
    have : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun n => ?_⟩
  by_cases hn : N0 ≤ n
  · have h1 := hN0 n hn
    rw [Real.dist_eq, sub_zero] at h1
    have : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hmem : n ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (by omega)
    have hle : |hPhi W n| ≤ B :=
      Finset.single_le_sum (f := fun k => |hPhi W k|) (fun _ _ => abs_nonneg _) hmem
    linarith

private lemma abs_hPhi_mul_prime_le {W p : ℕ} {MW : ℝ} (hMW : 0 < MW)
    (hbd : ∀ n : ℕ, |hPhi W n| ≤ MW) (hp : p.Prime) (hp3 : 3 ≤ p) (hndvd : ¬ p ∣ W) (U : ℕ) :
    |hPhi (p * W) U| ≤ 2 * MW := by
  rw [hPhi_mul_prime_unroll hp hndvd U]
  have hp1_ge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
  calc |∑ k ∈ Finset.range (U + 1), (1 / ((p - 1 : ℕ) : ℝ) ^ k) * hPhi W (U / p ^ k)|
      ≤ ∑ k ∈ Finset.range (U + 1), (1 / ((p - 1 : ℕ) : ℝ) ^ k) * |hPhi W (U / p ^ k)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ∑ k ∈ Finset.range (U + 1), ((1 / 2 : ℝ) ^ k) * MW := by
        refine Finset.sum_le_sum fun k _ => ?_
        apply mul_le_mul _ (hbd _) (abs_nonneg _) (by positivity)
        rw [one_div_pow]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by norm_num) hp1_ge2 k)
    _ = (∑ k ∈ Finset.range (U + 1), ((1 / 2 : ℝ) ^ k)) * MW := by rw [← Finset.sum_mul]
    _ ≤ 2 * MW := mul_le_mul_of_nonneg_right (geom_sum_half_le_two (U + 1)) hMW.le

private lemma tendsto_hPhi_mul_prime {W p : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ q : ℕ, q.Prime → Nat.Coprime q W → 101 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hndvd : ¬ p ∣ W) :
    Tendsto (fun U : ℕ => hPhi (p * W) U) atTop (𝓝 0) := by
  obtain ⟨MW, hMW, hbd⟩ := exists_bound_hPhi hW h101
  have h0 := tendsto_hPhi_zero hW h101
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun K : ℕ => ((1 / 2 : ℝ) ^ K) * (2 * MW)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * MW)
  obtain ⟨K, hK⟩ := (hpow.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
  have hfin : Tendsto (fun U : ℕ =>
      ∑ k ∈ Finset.range K, (1 / ((p - 1 : ℕ) : ℝ) ^ k) * hPhi W (U / p ^ k)) atTop (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.range K,
        Tendsto (fun U : ℕ => (1 / ((p - 1 : ℕ) : ℝ) ^ k) * hPhi W (U / p ^ k)) atTop (𝓝 0) := by
      intro k _
      have hdiv : Tendsto (fun U : ℕ => U / p ^ k) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b => by
          filter_upwards [eventually_ge_atTop (b * p ^ k)] with U hU
          exact (Nat.le_div_iff_mul_le (pow_pos hp.pos k)).mpr hU
      simpa using (h0.comp hdiv).const_mul (1 / ((p - 1 : ℕ) : ℝ) ^ k)
    simpa using tendsto_finsetSum (Finset.range K) hterm
  obtain ⟨U0, hU0⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (by linarith)
  refine ⟨U0, fun U hU => ?_⟩
  rw [Real.dist_eq, sub_zero, hPhi_mul_prime_unroll_gen hp hndvd U K]
  have h1 := hU0 U hU
  rw [Real.dist_eq, sub_zero] at h1
  have hp1_ge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
  have h2 : |(1 / ((p - 1 : ℕ) : ℝ) ^ K) * hPhi (p * W) (U / p ^ K)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow_le : 1 / ((p - 1 : ℕ) : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ K := by
      rw [one_div_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by norm_num) hp1_ge2 K)
    calc (1 / ((p - 1 : ℕ) : ℝ) ^ K) * |hPhi (p * W) (U / p ^ K)|
        ≤ ((1 / 2 : ℝ) ^ K) * (2 * MW) :=
          mul_le_mul hpow_le (abs_hPhi_mul_prime_le hMW hbd hp hp3 hndvd _) (abs_nonneg _) (by positivity)
      _ < ε / 2 := hK
  exact (abs_add_le _ _).trans_lt (by linarith)

/- ### Part 5: CRT Count Error, Prime-Power Split, Parts A & B, and Final Assembly -/

private lemma crt_count_error {W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hcop : Nat.Coprime M W)
    (r : ZMod W) (a U N : ℕ) :
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    |((S.filter (fun n => U < n + a ∧ M ∣ (n + a))).card : ℝ) -
        (N : ℝ) / ((W * M : ℕ) : ℝ)| ≤ 1 + (U : ℝ) / (M : ℝ) := by
  intro S
  let Sall := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ M ∣ (n + a))
  let T := S.filter (fun n => U < n + a ∧ M ∣ (n + a))
  have hT_eq : T = Sall.filter (fun n => U < n + a) := by
    ext n; simp only [T, S, Sall, Finset.mem_filter]; tauto
  have hcard_split : T.card + (Sall.filter (fun n => ¬ U < n + a)).card = Sall.card := by
    rw [hT_eq]
    exact Finset.card_filter_add_card_filter_not (s := Sall) (fun n => U < n + a)
  have hdiff_le : (Sall.filter (fun n => ¬ U < n + a)).card ≤ U / M := by
    let B := Sall.filter (fun n => ¬ U < n + a)
    have hinj : Set.InjOn (fun n => (n + a) / M) (B : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have hd1 : M ∣ n₁ + a := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2.2
      have hd2 : M ∣ n₂ + a := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).2.2
      have h1 : n₁ + a = M * ((n₁ + a) / M) := (Nat.mul_div_cancel' hd1).symm
      have h2 : n₂ + a = M * ((n₂ + a) / M) := (Nat.mul_div_cancel' hd2).symm
      rw [heq] at h1
      omega
    have hmaps : Set.MapsTo (fun n => (n + a) / M) (B : Set ℕ) ((Finset.Icc 1 (U / M)) : Set ℕ) := by
      intro n hn
      simp only [Finset.mem_coe, B, Sall, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨⟨hn1, _⟩, _, hdvd⟩, hle⟩ := hn
      have h1 : 1 ≤ (n + a) / M := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hM
      have h2 : (n + a) / M ≤ U / M := Nat.div_le_div_right (by omega)
      exact ⟨h1, h2⟩
    have hcard : B.card ≤ (Finset.Icc 1 (U / M)).card :=
      Finset.card_le_card_of_injOn (fun n => (n + a) / M) hmaps hinj
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact hcard
  -- Count Sall via CRT
  let b0 := (M - a % M) % M
  have hdvd_iff : ∀ n : ℕ, M ∣ (n + a) ↔ n ≡ b0 [MOD M] := by
    intro n
    rw [Nat.dvd_iff_mod_eq_zero, Nat.ModEq]
    have hmod_b0 : b0 % M = b0 := Nat.mod_eq_of_lt (Nat.mod_lt _ hM)
    rw [hmod_b0, Nat.add_mod]
    have ha_lt : a % M < M := Nat.mod_lt a hM
    have hn_lt : n % M < M := Nat.mod_lt n hM
    by_cases ha0 : a % M = 0
    · have hb0 : b0 = 0 := by simp [b0, ha0]
      rw [ha0, hb0, add_zero, Nat.mod_eq_of_lt hn_lt]
    · have hb0 : b0 = M - a % M := by
        dsimp only [b0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hb0]
      constructor
      · intro h0
        have hpos : 0 < n % M + a % M := by omega
        have hlt2 : n % M + a % M < 2 * M := by omega
        have hge : M ≤ n % M + a % M := by
          by_contra hlt
          have := Nat.mod_eq_of_lt (by omega : n % M + a % M < M)
          omega
        have hsub : (n % M + a % M) % M = n % M + a % M - M := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro h
        have hsum : n % M + a % M = M := by omega
        rw [hsum, Nat.mod_self]
  let cr := Nat.chineseRemainder hcop.symm r.val b0
  let c := cr.val
  let Q := W * M
  have hQpos : 0 < Q := Nat.mul_pos hW hM
  have hc_lt : c < Q := Nat.chineseRemainder_lt_mul hcop.symm r.val b0 (by omega) (by omega)
  have hSall_eq : Sall = (Finset.Ioc 0 N).filter (fun n => n % Q = c) := by
    ext n
    simp only [Sall, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hr, hdvd⟩
      refine ⟨hn, ?_⟩
      have h1 : n ≡ r.val [MOD W] := by
        rw [← ZMod.natCast_eq_natCast_iff, @ZMod.natCast_zmod_val W ⟨by omega⟩ r]; exact hr
      have h2 : n ≡ b0 [MOD M] := (hdvd_iff n).mp hdvd
      have h3 : n ≡ c [MOD Q] := Nat.chineseRemainder_modEq_unique hcop.symm h1 h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] at h3
      exact h3
    · rintro ⟨hn, hmod⟩
      have h3 : n ≡ c [MOD Q] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hc_lt]
      have h1 : n ≡ r.val [MOD W] := (h3.of_mul_right M).trans cr.prop.1
      have h2 : n ≡ b0 [MOD M] := (h3.of_mul_left W).trans cr.prop.2
      refine ⟨hn, ?_, (hdvd_iff n).mpr h2⟩
      rw [← @ZMod.natCast_zmod_val W ⟨by omega⟩ r, ZMod.natCast_eq_natCast_iff]
      exact h1
  have hSall_bounds : N / Q ≤ Sall.card ∧ Sall.card ≤ N / Q + 1 := by
    rw [hSall_eq]
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · have hcard : ((Finset.Ioc 0 N).filter (fun n => n % Q = c)).card = N / Q := by
        have hbij : ((Finset.Ioc 0 N).filter (fun n => n % Q = c)).card = (Finset.Icc 1 (N / Q)).card := by
          refine Finset.card_bij (fun n _ => n / Q) ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
            have hQ_dvd : Q ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
            exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hQ_dvd) hQpos, Nat.div_le_div_right hn.1.2⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            have h1 := (Finset.mem_filter.mp hn₁).2
            have h2 := (Finset.mem_filter.mp hn₂).2
            have hd1 := Nat.div_add_mod n₁ Q
            have hd2 := Nat.div_add_mod n₂ Q
            rw [heq] at hd1
            omega
          · intro q hq
            simp only [Finset.mem_Icc] at hq
            refine ⟨q * Q, ?_, Nat.mul_div_left q hQpos⟩
            simp only [Finset.mem_filter, Finset.mem_Ioc]
            have hle : q * Q ≤ N := (Nat.mul_le_mul_right Q hq.2).trans (Nat.div_mul_le_self N Q)
            exact ⟨⟨Nat.mul_pos hq.1 hQpos, hle⟩, by rw [hc0, Nat.mul_mod_left]⟩
        simpa [Nat.card_Icc] using hbij
      omega
    · constructor
      · have hle := Finset.card_le_card_of_injOn (fun q => q * Q + c)
          (s := Finset.range (N / Q))
          (t := (Finset.Ioc 0 N).filter (fun n => n % Q = c))
          (fun q hq => by
            simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
            have hleN : q * Q + c ≤ N := by
              have h1 : (q + 1) * Q ≤ (N / Q) * Q := Nat.mul_le_mul_right Q hq
              have h2 : (N / Q) * Q ≤ N := Nat.div_mul_le_self N Q
              nlinarith
            refine ⟨⟨by omega, hleN⟩, ?_⟩
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc_lt])
          (fun q₁ _ q₂ _ heq => by nlinarith)
        simpa using hle
      · have hle := Finset.card_le_card_of_injOn (fun n => n / Q)
          (s := (Finset.Ioc 0 N).filter (fun n => n % Q = c))
          (t := Finset.range (N / Q + 1))
          (fun n hn => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
            have := Nat.div_le_div_right (c := Q) hn.1.2
            omega)
          (fun n₁ hn₁ n₂ hn₂ heq => by
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp hn₁).2
            have h2 := (Finset.mem_filter.mp hn₂).2
            have hd1 := Nat.div_add_mod n₁ Q
            have hd2 := Nat.div_add_mod n₂ Q
            rw [heq] at hd1
            omega)
        simpa using hle
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_lo : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQposR]; exact_mod_cast Nat.div_mul_le_self N Q
  have hdiv_hi : (N : ℝ) / (Q : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hQposR]
    have : N ≤ (N / Q + 1) * Q := by
      have hda := Nat.div_add_mod N Q; have hm := Nat.mod_lt N hQpos; nlinarith
    exact_mod_cast this
  have hSall_err : |(Sall.card : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1 := by
    have hlo : ((N / Q : ℕ) : ℝ) ≤ (Sall.card : ℝ) := by exact_mod_cast hSall_bounds.1
    have hhi : (Sall.card : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hSall_bounds.2
    rw [abs_le]; constructor <;> linarith
  have hT_sub : (Sall.card : ℝ) - (T.card : ℝ) = ((Sall.filter (fun n => ¬ U < n + a)).card : ℝ) := by
    have hcast : (T.card : ℝ) + ((Sall.filter (fun n => ¬ U < n + a)).card : ℝ) = (Sall.card : ℝ) := by
      exact_mod_cast hcard_split
    linarith
  have hdiff_R : ((Sall.filter (fun n => ¬ U < n + a)).card : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
    have h1 : ((Sall.filter (fun n => ¬ U < n + a)).card : ℝ) ≤ ((U / M : ℕ) : ℝ) := by
      exact_mod_cast hdiff_le
    have h2 : ((U / M : ℕ) : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMposR]; exact_mod_cast Nat.div_mul_le_self U M
    exact h1.trans h2
  have hdecomp : (T.card : ℝ) - (N : ℝ) / (Q : ℝ) =
      ((Sall.card : ℝ) - (N : ℝ) / (Q : ℝ)) - ((Sall.card : ℝ) - (T.card : ℝ)) := by ring
  rw [show ((W * M : ℕ) : ℝ) = (Q : ℝ) by rfl]
  change |(T.card : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1 + (U : ℝ) / (M : ℝ)
  rw [hdecomp]
  calc |((Sall.card : ℝ) - (N : ℝ) / (Q : ℝ)) - ((Sall.card : ℝ) - (T.card : ℝ))|
      ≤ |(Sall.card : ℝ) - (N : ℝ) / (Q : ℝ)| + |(Sall.card : ℝ) - (T.card : ℝ)| := abs_sub _ _
    _ ≤ 1 + (U : ℝ) / (M : ℝ) := by
        have hcard_nn : (0 : ℝ) ≤ ((Sall.filter (fun n => ¬ U < n + a)).card : ℝ) := Nat.cast_nonneg _
        rw [hT_sub, abs_of_nonneg hcard_nn]
        linarith

private lemma totient_primePow_mul_dvd {p k d : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ∣ d) :
    (p ^ k * d).totient = p ^ k * d.totient := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Nat.totient_mul_of_prime_of_dvd hp hdvd
  | succ m hm ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hdvd _),
      ih, ← mul_assoc]

private lemma totient_primePow_split {b d : ℕ} (hb : IsPrimePow b) (hd : 1 ≤ d) :
    let p := b.minFac
    (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
      ((d : ℝ) / (d.totient : ℝ) - 1) +
        if ¬ p ∣ d then (1 / ((p - 1 : ℕ) : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) else 0 := by
  intro p
  obtain ⟨q, k, hq, hk, hqkb⟩ := (isPrimePow_nat_iff b).mp hb
  have hp_eq : p = q := by
    dsimp only [p]
    rw [← hqkb, Nat.pow_minFac (by omega), hq.minFac_eq]
  have hp : p.Prime := hp_eq ▸ hq
  have hpkb : p ^ k = b := hp_eq ▸ hqkb
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hphid : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (pow_pos hp.pos k)
  by_cases hpd : p ∣ d
  · simp only [hpd, not_true_eq_false, ↓reduceIte, add_zero]
    rw [← hpkb, totient_primePow_mul_dvd hp hk hpd]
    push_cast at hpk_pos ⊢
    field_simp [hpk_pos.ne', hphid.ne']
  · simp only [hpd, not_false_eq_true, ↓reduceIte]
    have hcop : Nat.Coprime (p ^ k) d := (hp.coprime_iff_not_dvd.mpr hpd).pow_left k
    rw [← hpkb, Nat.totient_mul hcop, Nat.totient_prime_pow hp hk]
    have hpk1_pos : (0 : ℝ) < ((p ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast (pow_pos hp.pos (k - 1))
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
    have hp_split : (p ^ k : ℕ) = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [hp_split]
    push_cast at hpk1_pos ⊢
    rw [hp_cast] at hp1_pos ⊢
    field_simp [hpk1_pos.ne', hp1_pos.ne', hphid.ne']
    ring

private lemma totient_primePow_mul_le_two_sqrt {b d : ℕ} (hb : IsPrimePow b) (hd : Squarefree d)
    (h101 : ∀ q ∈ d.primeFactors, 101 ≤ q) :
    (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) ≤ 2 * Real.sqrt (d : ℝ) ∧
    0 ≤ (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hb1 : 1 ≤ b := by
    obtain ⟨q, k, hq, _, rfl⟩ := (isPrimePow_nat_iff b).mp hb
    exact pow_pos hq.pos k
  have hnonneg : 0 ≤ (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) := by
    have hphi_pos : (0 : ℝ) < ((b * d).totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hb1 hd1))
    have hle : ((b * d).totient : ℝ) ≤ ((b * d : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (b * d)
    rw [sub_nonneg, one_le_div hphi_pos]
    exact hle
  refine ⟨?_, hnonneg⟩
  have hsplit := totient_primePow_split hb hd1
  dsimp only at hsplit
  have h7 := seven_pow_card_div_mul_totient_le hd h101
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hphipos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd1)
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hd_ratio_le : (d : ℝ) / (d.totient : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ d.primeFactors.card :=
      one_le_pow₀ (by norm_num)
    have h2 : 1 / ((d : ℝ) * (d.totient : ℝ)) ≤ 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
      (div_le_div_of_nonneg_right h1 (by positivity)).trans h7
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at h2
    have h3 : Real.sqrt (d : ℝ) ≤ (d.totient : ℝ) := by nlinarith
    rw [div_le_iff₀ hphipos]
    calc (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := (Real.mul_self_sqrt hdpos.le).symm
      _ ≤ Real.sqrt (d : ℝ) * (d.totient : ℝ) := mul_le_mul_of_nonneg_left h3 hsqpos.le
  rw [hsplit]
  by_cases hpd : b.minFac ∣ d
  · simp only [hpd, not_true_eq_false, ↓reduceIte, add_zero]
    linarith
  · simp only [hpd, not_false_eq_true, ↓reduceIte]
    have hp2 : 2 ≤ b.minFac := by
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hb
      rw [Nat.pow_minFac (by omega), hq.minFac_eq]; exact hq.two_le
    have hinv : (1 : ℝ) / ((b.minFac - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < b.minFac - 1 by omega))]
      exact_mod_cast (show 1 ≤ b.minFac - 1 by omega)
    have hterm : (1 / ((b.minFac - 1 : ℕ) : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) ≤ Real.sqrt (d : ℝ) := by
      calc (1 / ((b.minFac - 1 : ℕ) : ℝ)) * ((d : ℝ) / (d.totient : ℝ))
          ≤ 1 * Real.sqrt (d : ℝ) := mul_le_mul hinv hd_ratio_le (by positivity) zero_le_one
        _ = Real.sqrt (d : ℝ) := one_mul _
    linarith

private lemma main_sum_rewrite (W U : ℕ) :
    let D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
    ∑ b ∈ D, ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
        (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
      (∑ b ∈ D, Λ b / (b : ℝ)) * (hPhi W U - gCop W U) +
      ∑ b ∈ D.filter IsPrimePow,
        (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) * hPhi (b.minFac * W) U := by
  intro D
  have hinner : ∀ b ∈ D,
      ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
        (Λ b / (b : ℝ)) * (hPhi W U - gCop W U) +
        if IsPrimePow b then
          (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) * hPhi (b.minFac * W) U
        else 0 := by
    intro b hb
    by_cases hpp : IsPrimePow b
    · simp only [hpp, ↓reduceIte]
      obtain ⟨q, k, hq, hk, hqkb⟩ := (isPrimePow_nat_iff b).mp hpp
      have hp_eq : b.minFac = q := by rw [← hqkb, Nat.pow_minFac (by omega), hq.minFac_eq]
      have hp : b.minFac.Prime := hp_eq ▸ hq
      have hstep : ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
          (Λ b / (b : ℝ)) * ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ) - 1) +
          (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) *
            ∑ d ∈ D.filter (fun d => ¬ b.minFac ∣ d), (μ d : ℝ) / (d.totient : ℝ) := by
        have h1 : ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
              (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
            ∑ d ∈ D, ((Λ b / (b : ℝ)) * (((μ d : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ) - 1)) +
              if ¬ b.minFac ∣ d then
                (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) * ((μ d : ℝ) / (d.totient : ℝ))
              else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
          have hb0 : (b : ℝ) ≠ 0 := by
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
            exact_mod_cast (show b ≠ 0 by omega)
          have hbm0 : ((b.minFac - 1 : ℕ) : ℝ) ≠ 0 := by
            have := hp.two_le; exact_mod_cast (show b.minFac - 1 ≠ 0 by omega)
          have hphi0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
          have hsp := totient_primePow_split hpp hd1
          dsimp only at hsp
          rw [hsp]
          by_cases hpd : ¬ b.minFac ∣ d
          · rw [if_pos hpd, if_pos hpd]; field_simp [hd0, hb0, hbm0, hphi0]
          · rw [if_neg hpd, if_neg hpd]; ring
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
      have hdiff : ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ) - 1) =
          hPhi W U - gCop W U := by
        unfold hPhi gCop
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : (d : ℝ) ≠ 0 := by
          exact_mod_cast (show d ≠ 0 by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
        field_simp [hd0]
      have hfilt : D.filter (fun d => ¬ b.minFac ∣ d) =
          (Finset.Icc 1 U).filter (fun d => Nat.Coprime d (b.minFac * W)) := by
        ext d
        simp only [D, Finset.mem_filter, Nat.coprime_mul_iff_right]
        have hcop : Nat.Coprime d b.minFac ↔ ¬ b.minFac ∣ d := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        tauto
      rw [hstep, hdiff, hfilt]
      rfl
    · simp only [hpp, ↓reduceIte, add_zero]
      have hL0 : Λ b = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      simp [hL0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]

private lemma main_sum_partA_tendsto_zero {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    Tendsto (fun U : ℕ =>
      (∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), Λ b / (b : ℝ)) *
        (hPhi W U - gCop W U)) atTop (𝓝 0) := by
  obtain ⟨cL, C1, hC1, hL⟩ := Lsum_asymp
  have hmul0 : Tendsto (fun U : ℕ => (hPhi W U - gCop W U) * Real.log (U : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_hPhi_mul_log hW h101
    have h2 := tendsto_gCop_mul_log W hW
    have hrew_sub : (fun U : ℕ => (hPhi W U - gCop W U) * Real.log (U : ℝ)) =
        (fun U : ℕ => hPhi W U * Real.log (U : ℝ) - gCop W U * Real.log (U : ℝ)) := by
      ext U; ring
    rw [hrew_sub]
    simpa using h1.sub h2
  have hbd : ∀ᶠ U : ℕ in atTop,
      ‖(∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), Λ b / (b : ℝ)) *
        (hPhi W U - gCop W U)‖ ≤
        2 * |(hPhi W U - gCop W U) * Real.log (U : ℝ)| := by
    have hC_big : ∀ᶠ U : ℕ in atTop, |cL| + C1 / (Real.log 2) ^ 4 ≤ Real.log (U : ℝ) := by
      have hlog_inf : Tendsto (fun U : ℕ => Real.log (U : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact hlog_inf.eventually (eventually_ge_atTop _)
    filter_upwards [eventually_ge_atTop 2, hC_big] with U hU hlog_ge
    have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hU)
    have hLU : Lsum U ≤ 2 * Real.log (U : ℝ) := by
      have h1 := (abs_le.mp (hL U hU)).2
      have h2 : C1 / (Real.log (U : ℝ)) ^ 4 ≤ C1 / (Real.log 2) ^ 4 :=
        div_le_div_of_nonneg_left hC1.le (by positivity) (pow_le_pow_left₀ hlog2.le hlog2_le 4)
      have h3 : cL ≤ |cL| := le_abs_self cL
      linarith
    have hsum_nn : 0 ≤ ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), Λ b / (b : ℝ) :=
      Finset.sum_nonneg fun b _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hsum_le : ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), Λ b / (b : ℝ) ≤ Lsum U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsum_nn, abs_of_pos hlogU]
    calc (∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), Λ b / (b : ℝ)) *
            |hPhi W U - gCop W U|
        ≤ (2 * Real.log (U : ℝ)) * |hPhi W U - gCop W U| :=
          mul_le_mul_of_nonneg_right (hsum_le.trans hLU) (abs_nonneg _)
      _ = 2 * (|hPhi W U - gCop W U| * Real.log (U : ℝ)) := by ring
  exact squeeze_zero_norm' hbd (by simpa using hmul0.abs.const_mul (2 : ℝ))

private lemma partB_fiber_weight_le (W U p : ℕ) (hp : p.Prime) :
    ∑ b ∈ (((Finset.Icc 1 U).filter (fun b => Nat.Coprime b W)).filter IsPrimePow).filter
        (fun b => b.minFac = p),
      Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 16 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
  let F := (((Finset.Icc 1 U).filter (fun b => Nat.Coprime b W)).filter IsPrimePow).filter
    (fun b => b.minFac = p)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hsum_F : ∑ b ∈ F, Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
      (Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range U, ((1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    have hmaps : ∀ b ∈ F, Nat.log p b - 1 ∈ Finset.range U := by
      intro b hb
      have hb1 := (Finset.mem_filter.mp hb).1
      have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1).2
      have hbpp : IsPrimePow b := (Finset.mem_filter.mp hb1).2
      have hbfac : b.minFac = p := (Finset.mem_filter.mp hb).2
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hbpp
      have hqp : q = p := by rw [← hbfac, Nat.pow_minFac (by omega), hq.minFac_eq]
      subst hqp
      rw [Nat.log_pow hp.one_lt k]
      have hk_lt : k < q ^ k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k)
      exact Finset.mem_range.mpr (by omega)
    have hinj : ∀ b₁ ∈ F, ∀ b₂ ∈ F, Nat.log p b₁ - 1 = Nat.log p b₂ - 1 → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hpp1 : IsPrimePow b₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
      have hpp2 : IsPrimePow b₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
      have hf1 : b₁.minFac = p := (Finset.mem_filter.mp hb₁).2
      have hf2 : b₂.minFac = p := (Finset.mem_filter.mp hb₂).2
      obtain ⟨q₁, k₁, hq₁, hk₁, rfl⟩ := (isPrimePow_nat_iff b₁).mp hpp1
      obtain ⟨q₂, k₂, hq₂, hk₂, rfl⟩ := (isPrimePow_nat_iff b₂).mp hpp2
      have hq1p : q₁ = p := by rw [← hf1, Nat.pow_minFac (by omega), hq₁.minFac_eq]
      have hq2p : q₂ = p := by rw [← hf2, Nat.pow_minFac (by omega), hq₂.minFac_eq]
      subst hq1p; subst hq2p
      rw [Nat.log_pow hp.one_lt k₁, Nat.log_pow hp.one_lt k₂] at heq
      have hk12 : k₁ = k₂ := by omega
      rw [hk12]
    have hle1 : ∑ b ∈ F, Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
        ∑ b ∈ F, (Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) *
          ((1 / 2 : ℝ) ^ (Nat.log p b - 1)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb1 := (Finset.mem_filter.mp hb).1
      have hbpp : IsPrimePow b := (Finset.mem_filter.mp hb1).2
      have hbfac : b.minFac = p := (Finset.mem_filter.mp hb).2
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hbpp
      have hqp : q = p := by rw [← hbfac, Nat.pow_minFac (by omega), hq.minFac_eq]
      subst hqp
      rw [Nat.log_pow hp.one_lt k, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hpow : ((q ^ k : ℕ) : ℝ) = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
        have : q ^ k = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
        exact_mod_cast this
      rw [hpow]
      have hinv : (1 : ℝ) / (q : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) := by
        rw [one_div_pow]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _)
      have hrew1 : Real.log (q : ℝ) / ((q : ℝ) * (q : ℝ) ^ (k - 1) * ((q - 1 : ℕ) : ℝ)) =
          (Real.log (q : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) * (1 / (q : ℝ) ^ (k - 1)) := by
        field_simp [hppos.ne', hp1pos.ne']
      rw [hrew1]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    refine hle1.trans ?_
    have himg : ∑ b ∈ F, (Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) *
          ((1 / 2 : ℝ) ^ (Nat.log p b - 1)) =
        ∑ k ∈ F.image (fun b => Nat.log p b - 1),
          (Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) * ((1 / 2 : ℝ) ^ k) := by
      rw [Finset.sum_image]
      intro a ha b hb hab; exact hinj a ha b hb hab
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact hmaps b hb
  have hlog_sq : Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 4 := by
    have h1 := log_div_sqrt_le (p : ℝ) (by exact_mod_cast hp.one_lt.le)
    have hge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (p : ℝ)) := by
      have h1sq : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast hp.one_lt.le)
      exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact h1sq)
    have h2 : 4 / Real.sqrt (Real.sqrt (p : ℝ)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact h1.trans h2
  have hp1_ge : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
    have : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    have hR : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc ∑ b ∈ F, Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ))
      ≤ (Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) * 2 :=
        hsum_F.trans (mul_le_mul_of_nonneg_left (geom_sum_half_le_two U) (by positivity))
    _ ≤ (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) / 2))) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_left hlogp_nn (by positivity)
          (mul_le_mul_of_nonneg_left hp1_ge hppos.le)
    _ = 4 * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hppos.le
        have hsqp_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hppos).ne'
        field_simp [hppos.ne', hsqp_ne]
        nlinarith [hsqp]
    _ ≤ 4 * 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
    _ = 16 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring

private lemma main_sum_partB_tendsto_zero {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    Tendsto (fun U : ℕ =>
      ∑ b ∈ ((Finset.Icc 1 U).filter (fun b => Nat.Coprime b W)).filter IsPrimePow,
        (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) * hPhi (b.minFac * W) U) atTop (𝓝 0) := by
  obtain ⟨MW, hMW, hbdMW⟩ := exists_bound_hPhi hW h101
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q0, hQ0_2, hQ0_small⟩ : ∃ Q0 : ℕ, 2 ≤ Q0 ∧ 64 * MW / Real.sqrt (Q0 : ℝ) < ε / 2 := by
    obtain ⟨Q1, hQ1⟩ := exists_nat_gt ((128 * MW / ε) ^ 2)
    refine ⟨max Q1 2, le_max_right _ _, ?_⟩
    have hQpos : (0 : ℝ) < (max Q1 2 : ℕ) := by exact_mod_cast (show 0 < max Q1 2 by omega)
    have hsq_gt : 128 * MW / ε < Real.sqrt ((max Q1 2 : ℕ) : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hQ1.trans_le (by exact_mod_cast le_max_left Q1 2)
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hQpos)]
    have h1 := (div_lt_iff₀ hε).mp hsq_gt
    linarith
  let Psmall := (Finset.Icc 2 Q0).filter (fun p => p.Prime ∧ Nat.Coprime p W)
  have hsmall_zero : Tendsto (fun U : ℕ =>
      ∑ p ∈ Psmall, (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U|) atTop (𝓝 0) := by
    have hterm : ∀ p ∈ Psmall, Tendsto (fun U : ℕ =>
        (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U|) atTop (𝓝 0) := by
      intro p hp
      have ⟨hpP, hpW⟩ := (Finset.mem_filter.mp hp).2
      have hp3 : 3 ≤ p := by have := h101 p hpP hpW; omega
      have hndvd : ¬ p ∣ W := hpP.coprime_iff_not_dvd.mp hpW
      have ht := (tendsto_hPhi_mul_prime hW h101 hpP hp3 hndvd).abs
      simpa using ht.const_mul (16 / ((p : ℝ) * Real.sqrt (p : ℝ)))
    simpa using tendsto_finsetSum Psmall hterm
  obtain ⟨U0, hU0⟩ := (Metric.tendsto_atTop.mp hsmall_zero) (ε / 2) (by linarith)
  refine ⟨max U0 Q0, fun U hU => ?_⟩
  rw [Real.dist_eq, sub_zero]
  let Bset := ((Finset.Icc 1 U).filter (fun b => Nat.Coprime b W)).filter IsPrimePow
  let Pall := (Finset.Icc 2 U).filter (fun p => p.Prime ∧ Nat.Coprime p W)
  have hfiber_sum : ∑ b ∈ Bset, (Λ b / ((b : ℝ) * ((b.minFac - 1 : ℕ) : ℝ))) * hPhi (b.minFac * W) U =
      ∑ p ∈ Pall, (∑ b ∈ Bset.filter (fun b => b.minFac = p),
        Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ))) * hPhi (p * W) U := by
    have hmaps : ∀ b ∈ Bset, b.minFac ∈ Pall := by
      intro b hb
      have hb1 := (Finset.mem_filter.mp hb).1
      have hbpp : IsPrimePow b := (Finset.mem_filter.mp hb).2
      have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1).1).2
      have hbW : Nat.Coprime b W := (Finset.mem_filter.mp hb1).2
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hbpp
      have hmin : (q ^ k).minFac = q := by rw [Nat.pow_minFac (by omega), hq.minFac_eq]
      rw [hmin]
      have hqle : q ≤ q ^ k := Nat.le_self_pow (by omega) q
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqle.trans hbU⟩,
        hq, hbW.coprime_dvd_left (dvd_pow_self q (by omega))⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(Finset.mem_filter.mp hb).2]
  rw [hfiber_sum]
  have habs : |∑ p ∈ Pall, (∑ b ∈ Bset.filter (fun b => b.minFac = p),
        Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ))) * hPhi (p * W) U| ≤
      ∑ p ∈ Pall, (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hcoeff_nn : 0 ≤ ∑ b ∈ Bset.filter (fun b => b.minFac = p),
        Λ b / ((b : ℝ) * ((p - 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun b _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_right (partB_fiber_weight_le W U p (Finset.mem_filter.mp hp).2.1) (abs_nonneg _)
  refine habs.trans_lt ?_
  rw [← Finset.sum_filter_add_sum_filter_not Pall (fun p => p ≤ Q0)]
  have h1 : ∑ p ∈ Pall.filter (fun p => p ≤ Q0),
      (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U| < ε / 2 := by
    have hsub : Pall.filter (fun p => p ≤ Q0) ⊆ Psmall := by
      intro p hp
      simp only [Pall, Psmall, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
    have hle :
        ∑ p ∈ Pall.filter (fun p => p ≤ Q0), (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U| ≤
          ∑ p ∈ Psmall, (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsmallU := hU0 U ((le_max_left U0 Q0).trans hU)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hsmallU
    exact hle.trans_lt hsmallU
  have h2 : ∑ p ∈ Pall.filter (fun p => ¬ p ≤ Q0),
      (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U| < ε / 2 := by
    have hQ0U : Q0 ≤ U := (le_max_right U0 Q0).trans hU
    calc ∑ p ∈ Pall.filter (fun p => ¬ p ≤ Q0),
            (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U|
        ≤ ∑ p ∈ Pall.filter (fun p => ¬ p ≤ Q0),
            (32 * MW) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have ⟨hpP, hpW⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp3 : 3 ≤ p := by have := h101 p hpP hpW; omega
          have hndvd : ¬ p ∣ W := hpP.coprime_iff_not_dvd.mp hpW
          have hbdp := abs_hPhi_mul_prime_le hMW hbdMW hpP hp3 hndvd U
          calc (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * |hPhi (p * W) U|
              ≤ (16 / ((p : ℝ) * Real.sqrt (p : ℝ))) * (2 * MW) :=
                mul_le_mul_of_nonneg_left hbdp (by positivity)
            _ = (32 * MW) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      _ = (32 * MW) * ∑ p ∈ Pall.filter (fun p => ¬ p ≤ Q0),
            (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (32 * MW) * ∑ p ∈ Finset.Ioc Q0 U, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro p hp
          have hpU := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hgt := (Finset.mem_filter.mp hp).2
          exact Finset.mem_Ioc.mpr ⟨by omega, hpU⟩
      _ ≤ (32 * MW) * (2 / Real.sqrt (Q0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_Ioc_le Q0 U (by omega) hQ0U) (by positivity)
      _ = 64 * MW / Real.sqrt (Q0 : ℝ) := by ring
      _ < ε / 2 := hQ0_small
  linarith

private lemma main_sum_tendsto_zero {W : ℕ} (hW : 1 ≤ W)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) :
    Tendsto (fun U : ℕ =>
      ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1))
      atTop (𝓝 0) := by
  have hsum_AB := (main_sum_partA_tendsto_zero hW h101).add (main_sum_partB_tendsto_zero hW h101)
  rw [add_zero] at hsum_AB
  refine hsum_AB.congr fun U => (main_sum_rewrite W U).symm

private lemma solution_err_bound {W N : ℕ} (hW : 1 ≤ W) (hN16 : 16 ≤ N)
    (h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p) (r : ZMod W) (a : ℕ) :
    let U := Nat.sqrt (Nat.sqrt N) + 1
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    let D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
    |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)| ≤
      256 * (W.totient : ℝ) / Real.sqrt (Real.sqrt (U : ℝ)) := by
  intro U S D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hsqsq_ge2 : 2 ≤ Nat.sqrt (Nat.sqrt N) := by
    have h1 : 4 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
    exact Nat.le_sqrt'.mpr (by omega)
  have hU_ge2 : 2 ≤ U := by omega
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hU4_le : (U : ℝ) ^ 4 ≤ 16 * (N : ℝ) := by
    have h1 : 2 ≤ Nat.sqrt (Nat.sqrt N) := hsqsq_ge2
    have hU_le : U ≤ 2 * Nat.sqrt (Nat.sqrt N) := by omega
    have hq4 : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
      have ha : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
      have hb : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' _
      calc (Nat.sqrt (Nat.sqrt N)) ^ 4 = ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left ha 2
        _ ≤ N := hb
    exact_mod_cast (show U ^ 4 ≤ 16 * N from by
      calc U ^ 4 ≤ (2 * Nat.sqrt (Nat.sqrt N)) ^ 4 := Nat.pow_le_pow_left hU_le 4
        _ = 16 * (Nat.sqrt (Nat.sqrt N)) ^ 4 := by ring
        _ ≤ 16 * N := Nat.mul_le_mul_left 16 hq4)
  have hdiff_eq :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) := by
    have hM_rew : ((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) =
        ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega)
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
      push_cast; field_simp [hNpos.ne', hWpos.ne', hb0, hd0]
    rw [hM_rew, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hterm_bd : ∀ b ∈ D, ∀ d ∈ D,
      |(μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
        (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
          (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| ≤
        Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ)) := by
    intro b hb d hd
    by_cases hcond : IsPrimePow b ∧ Squarefree d
    · obtain ⟨hpp, hsq⟩ := hcond
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hbW : Nat.Coprime b W := (Finset.mem_filter.mp hb).2
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hdW : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
      have hmu1 : |(μ d : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hLb : Λ b ≤ Real.log (U : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hbU))
      have hd101 : ∀ p ∈ d.primeFactors, 101 ≤ p := fun p hp =>
        h101 p (Nat.mem_primeFactors.mp hp).1 (hdW.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
      have ⟨htot_le, htot_nn⟩ := totient_primePow_mul_le_two_sqrt hpp hsq hd101
      have htot_U : (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) ≤ 2 * Real.sqrt (U : ℝ) :=
        htot_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hdU)) (by norm_num))
      have hcrt := crt_count_error hW (Nat.mul_pos hb1 hd1) (hbW.mul_left hdW) r a U N
      have hcrt_le : 1 + (U : ℝ) / ((b * d : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by
        have hbd1 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hb1 hd1)
        have hdiv : (U : ℝ) / ((b * d : ℕ) : ℝ) ≤ (U : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h1U : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
        linarith
      have hcrt_U := hcrt.trans hcrt_le
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg htot_nn]
      have h12 : |(μ d : ℝ)| * Λ b ≤ Real.log (U : ℝ) := by
        calc |(μ d : ℝ)| * Λ b ≤ 1 * Real.log (U : ℝ) :=
              mul_le_mul hmu1 hLb ArithmeticFunction.vonMangoldt_nonneg zero_le_one
          _ = Real.log (U : ℝ) := one_mul _
      have h123 : |(μ d : ℝ)| * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) ≤
          Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) :=
        mul_le_mul h12 htot_U htot_nn (Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega)))
      exact mul_le_mul h123 hcrt_U (abs_nonneg _) (by
        have : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
        positivity)
    · have hzero : (μ d : ℝ) * Λ b = 0 := by
        by_cases hpp : IsPrimePow b
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun h => hcond ⟨hpp, h⟩)]; simp
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
      rw [hzero, zero_mul, zero_mul, abs_zero]
      have : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
      positivity
  have hDcard : (D.card : ℝ) ≤ (U : ℝ) := by
    have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Icc 1 U).card = U := by simp [Nat.card_Icc]
    exact_mod_cast h1.trans_eq h2
  have hsum_le : |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
        (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
          (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| ≤
      (U : ℝ) ^ 2 * (Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ))) := by
    calc |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))|
        ≤ ∑ b ∈ D, ∑ d ∈ D, |(μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _b ∈ D, ∑ _d ∈ D, (Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ))) :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => hterm_bd b hb d hd
      _ = (D.card : ℝ) ^ 2 * (Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (U : ℝ) ^ 2 * (Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ))) := by
          have hlognn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDcard 2) (by positivity)
  have hlog_sq := log_div_sqrt_le (U : ℝ) (by exact_mod_cast (show 1 ≤ U by omega))
  have hsqU_pos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hUpos
  have hinvN : (U : ℝ) ^ 3 * Real.sqrt (U : ℝ) / (N : ℝ) ≤ 16 / Real.sqrt (U : ℝ) := by
    rw [div_le_div_iff₀ hNpos hsqU_pos]
    have hsq : Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) = (U : ℝ) := Real.mul_self_sqrt hUpos.le
    calc (U : ℝ) ^ 3 * Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)
        = (U : ℝ) ^ 3 * (Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)) := by ring
      _ = (U : ℝ) ^ 4 := by rw [hsq]; ring
      _ ≤ 16 * (N : ℝ) := hU4_le
  have hlognn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
  calc ((W.totient : ℝ) / (N : ℝ)) *
          |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + a ∧ b * d ∣ (n + a))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))|
      ≤ ((W.totient : ℝ) / (N : ℝ)) *
          ((U : ℝ) ^ 2 * (Real.log (U : ℝ) * (2 * Real.sqrt (U : ℝ)) * (2 * (U : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (W.totient : ℝ) * Real.log (U : ℝ) * ((U : ℝ) ^ 3 * Real.sqrt (U : ℝ) / (N : ℝ)) := by ring
    _ ≤ 4 * (W.totient : ℝ) * Real.log (U : ℝ) * (16 / Real.sqrt (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hinvN (by positivity)
    _ = 64 * (W.totient : ℝ) * (Real.log (U : ℝ) / Real.sqrt (U : ℝ)) := by ring
    _ ≤ 64 * (W.totient : ℝ) * (4 / Real.sqrt (Real.sqrt (U : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = 256 * (W.totient : ℝ) / Real.sqrt (Real.sqrt (U : ℝ)) := by ring

private lemma solution_aux :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k m _ _ _ _ i₁ _ _ ε hε
  let s0 : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.Icc 3 100).filter Nat.Prime).attach.map
      ⟨fun ⟨q, hq⟩ => ⟨q, (Finset.mem_filter.mp hq).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩,
       fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (congrArg (fun z : {q : ℕ // q.Prime ∧ 3 ≤ q} => z.1) h)⟩
  refine Filter.eventually_atTop.mpr ⟨s0, fun s hs => ?_⟩
  intro W r _
  have hprod_pos : 0 < ∏ q ∈ s, (q : ℕ) :=
    Finset.prod_pos fun (q : {q : ℕ // q.Prime ∧ 3 ≤ q}) _ => q.2.1.pos
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have h2W : 2 ∣ W := dvd_mul_right 2 _
  have h101 : ∀ p : ℕ, p.Prime → Nat.Coprime p W → 101 ≤ p := by
    intro p hp hcop
    by_contra hlt
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have := hcop.coprime_dvd_right h2W
      simp at this
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hmem_f : p ∈ (Finset.Icc 3 100).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp⟩
    have hmem_s0 : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s0 := by
      simp only [s0, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨p, hmem_f⟩, rfl⟩
    have hmem_s : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s := hs hmem_s0
    have hp_dvd_prod : p ∣ ∏ q ∈ s, (q : ℕ) :=
      Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hmem_s
    exact (hp.coprime_iff_not_dvd.mp hcop) (dvd_mul_of_dvd_right hp_dvd_prod 2)
  have hU_inf : Tendsto (fun N : ℕ => Nat.sqrt (Nat.sqrt N) + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (b ^ 4)] with N hN
      have h1 : b ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by
        calc (b ^ 2) ^ 2 = b ^ 4 := by ring
          _ ≤ N := hN)
      have h2 : b ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt'.mpr h1
      omega
  have hMain : Tendsto (fun N : ℕ =>
      let U := Nat.sqrt (Nat.sqrt N) + 1
      ((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
              (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)) atTop (𝓝 0) := by
    have h0 := (main_sum_tendsto_zero hW h101).comp hU_inf
    simpa [Function.comp_def] using h0.const_mul ((W.totient : ℝ) / (W : ℝ))
  have hMain_ev : ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
              (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)| < ε / 2 := by
    have hM_ev := (Metric.tendsto_nhds.mp hMain) (ε / 2) (by linarith)
    filter_upwards [hM_ev] with N hN
    dsimp only at hN ⊢
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hErr_ev : ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      256 * (W.totient : ℝ) / Real.sqrt (Real.sqrt (U : ℝ)) < ε / 2 := by
    have hsq1 : Tendsto (fun U : ℕ => Real.sqrt (U : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop.mpr fun b => by
        filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
        exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)).comp tendsto_natCast_atTop_atTop
    have hsq2 : Tendsto (fun U : ℕ => Real.sqrt (Real.sqrt (U : ℝ))) atTop atTop :=
      (Filter.tendsto_atTop.mpr fun b => by
        filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with x hx
        exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)).comp hsq1
    have h0 : Tendsto (fun N : ℕ =>
        256 * (W.totient : ℝ) / Real.sqrt (Real.sqrt ((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop hsq2).comp hU_inf
    exact h0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  filter_upwards [hMain_ev, hErr_ev, eventually_ge_atTop 16] with N hMN hEN hN16
  dsimp only at hMN hEN ⊢
  have hErr := solution_err_bound hW hN16 h101 r (m i₁)
  dsimp only at hErr
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  set MainTerm := ((W.totient : ℝ) / (W : ℝ)) *
    ∑ b ∈ D, ∑ d ∈ D, ((μ d : ℝ) / (d : ℝ)) * (Λ b / (b : ℝ)) *
      (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)
  set FullTerm := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
      ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)
  have htri : |FullTerm| ≤ |FullTerm - MainTerm| + |MainTerm| := by
    have : FullTerm = (FullTerm - MainTerm) + MainTerm := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  change |FullTerm| < ε
  linarith

end HLTypeIbTail

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  HLTypeIbTail.solution_aux
