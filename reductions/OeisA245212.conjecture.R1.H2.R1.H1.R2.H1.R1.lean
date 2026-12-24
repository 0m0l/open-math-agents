import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R2

/-!
Rank-two dyadic cutoff and two finite arithmetic tests for A245212.

Credit: the parent rank split and its multiplicative moment lemmas are by
@xJayyman (PR #154403). This step parameterizes the odd core by two
prime powers, expands the full weighted divisor identity and proves
a binary restriction on the pair of exponents. The parent hypothesis
on the 2-adic valuation is not needed.

The first remaining obligation is a uniform bound and a signed rounding
lemma for the resulting bilinear equation. Its two analytic regimes give
different explicit candidates for q. The other two obligations are finite
integer tests: only t, p, e, f remain to be chosen, not q. Neither test
assumes primality of the reconstructed value. In the first test the
positive correction requires a lower cut on f; in the second test the
opposite correction yields a sharper upper bound on t.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1

open Finset
theorem binary_wt (p : ℤ) (b : ℕ) :
    (∑ i ∈ range (2*b), p^i*((i:ℤ)+1))=(1+p^b)*(∑ i ∈ range b, p^i*((i:ℤ)+1))+b*p^b*(∑ i ∈ range b, p^i) := by
  rw [two_mul, sum_range_add, add_mul, one_mul, add_assoc, mul_sum, mul_sum]
  congr 1
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  push_cast
  ring

theorem par_S {p : ℤ} (hp : Odd p) (b : ℕ) : (∑ i ∈ range b, p^i)%2=(b:ℤ)%2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,Int.add_emod,ih,Int.odd_iff.mp ((hp.pow : Odd (p^b)))]
    push_cast
    omega

theorem par_A {p : ℤ} (hp : Odd p) (b : ℕ) : (∑ i ∈ range (2*b), p^i*((i:ℤ)+1))%2=(b:ℤ)%2 := by
  have hh := Int.odd_iff.mp ((hp.pow : Odd (p^b)))
  rw [binary_wt,Int.add_emod,Int.mul_emod (1+p^b),show (1+p^b)%2=0 by omega,
    zero_mul,Int.mul_emod ((b:ℤ)*p^b),Int.mul_emod (b:ℤ),hh,par_S hp]
  rcases (show (b:ℤ)%2=0 ∨ (b:ℤ)%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem binary_aux {p : ℤ} (hp : Odd p) (c : ℕ) (hc : 0<c) (he : c%2=0) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ 2*(∑ i ∈ range c, p^i*((i:ℤ)+1))*u=c*v := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    obtain ⟨b,rfl⟩ := (show ∃ b, c=2*b from ⟨c/2, by omega⟩)
    by_cases hb : b%2=0
    · obtain ⟨u,v,hu,hv,h⟩ := ih b (by omega) (by omega) hb
      have hp4 : p^b%4=1 := by
        obtain ⟨d,hd⟩ := (show ∃ d, b=2*d from ⟨b/2, by omega⟩)
        rw [hd,mul_comm,pow_mul,pow_two]
        obtain ⟨a,ha⟩ := (hp.pow : Odd (p^d))
        rw [ha,show (2*a+1)*(2*a+1) = 4*(a*a+a)+1 by ring]
        omega
      let j := (1+p^b)/2
      have hj : 1+p^b=2*j := by unfold j;omega
      have hj' : Odd j := Int.odd_iff.mpr (by unfold j;omega)
      refine ⟨u,j*v+p^b*(∑ i ∈ range b, p^i)*u,hu,?_,?_⟩
      · have h1 := Int.odd_iff.mp (hj'.mul hv)
        have h2 := par_S hp b
        have h3 : (∑ i ∈ range b, p^i)%2=0 := by omega
        apply Int.odd_iff.mpr
        rw [Int.add_emod,h1,Int.mul_emod (p^b*_),Int.mul_emod (p^b),h3]
        simp
      · rw [binary_wt,hj]
        push_cast
        linear_combination 2*j*h
    · exact ⟨b,(∑ i ∈ range (2*b), p^i*((i:ℤ)+1)),Int.odd_iff.mpr (by omega),
        Int.odd_iff.mpr ((par_A hp b).trans (by omega)),by push_cast;ring⟩

theorem normalize_wt {p : ℤ} (hp : Odd p) (e : ℕ) :
    ∃ d z B X : ℤ, d≠0 ∧
      ((e:ℤ)+1)*p^e*z=d*B ∧ (∑ i ∈ range e, p^i*((i:ℤ)+1))*z=d*X ∧
      B%2=(if e%2=0 then 1 else 0) ∧ X%2=(if e%4=0 then 0 else 1) := by
  by_cases he : e%2=0
  · refine ⟨1,1,((e:ℤ)+1)*p^e,(∑ i ∈ range e, p^i*((i:ℤ)+1)),by decide,by ring,by ring,?_,?_⟩
    · rw [if_pos he]
      exact Int.odd_iff.mp ((Int.odd_iff.mpr (by omega) : Odd ((e:ℤ)+1)).mul ((hp.pow : Odd (p^e))))
    · obtain ⟨b,rfl⟩ := (show ∃ b, e=2*b from ⟨e/2, by omega⟩)
      rw [par_A hp]
      split <;> omega
  · obtain ⟨u,v,hu,hv,h⟩ := binary_aux hp (e+1) (by omega) (by omega)
    rw [sum_range_succ] at h
    push_cast at h
    refine ⟨(e:ℤ)+1,2*u,2*p^e*u,v-2*p^e*u,by omega,by ring,?_,?_,?_⟩
    · linear_combination h
    · rw [if_neg he,show 2*p^e*u=2*(p^e*u) by ring]
      omega
    · have h1 := Int.odd_iff.mp hv
      rw [if_neg (by omega : ¬e%4=0),show 2*p^e*u=2*(p^e*u) by ring]
      omega

theorem parity_mul {u : ℤ} (hu : Odd u) (a b : ℤ) :
    u*a*b%2 = (a%2*(b%2))%2 := by
  rw [Int.mul_emod,Int.mul_emod u,Int.odd_iff.mp hu,one_mul,Int.emod_emod]

theorem stride_table : ∀ e f : Fin 4,
    ((((if e.val%2=0 then (1:ℤ) else 0)*(if f.val%4=0 then 0 else 1))%2 +
      ((if f.val%2=0 then (1:ℤ) else 0)*(if e.val%4=0 then 0 else 1))%2)%2 =
      ((if e.val%4=0 then (0:ℤ) else 1)*(if f.val%4=0 then 0 else 1))%2) →
      (e.val%4=0 ∧ f.val%4=0 ∨ e.val%4=2 ∧ f.val%2=1 ∨ e.val%2=1 ∧ f.val%4=2) := by
  decide +kernel

theorem stride_period (e f : ℕ) (h :
    (((if e%2=0 then (1:ℤ) else 0)*(if f%4=0 then 0 else 1))%2 +
      ((if f%2=0 then (1:ℤ) else 0)*(if e%4=0 then 0 else 1))%2)%2 =
      ((if e%4=0 then (0:ℤ) else 1)*(if f%4=0 then 0 else 1))%2) :
    (e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2) := by
  have ht := stride_table ⟨e%4,Nat.mod_lt _ (by decide)⟩ ⟨f%4,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod,show e%4%2=e%2 by omega,show f%4%2=f%2 by omega] at ht
  exact ht h

theorem restrict_f {p q U V Z : ℤ} {e f : ℕ}
    (hp : Odd p) (hq : Odd q) (hu : Odd U) (hv : Odd V) (hz : Odd Z)
    (h : U*((e:ℤ)+1)*p^e*(∑ i ∈ range f, q^i*((i:ℤ)+1))+V*((f:ℤ)+1)*q^f*(∑ i ∈ range e, p^i*((i:ℤ)+1))-Z*(∑ i ∈ range e, p^i*((i:ℤ)+1))*(∑ i ∈ range f, q^i*((i:ℤ)+1))=0) :
    (e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2) := by
  obtain ⟨d,z,B,X,hd,hB,hX,hb,hx⟩ := normalize_wt hp e
  obtain ⟨D,w,A,Y,hD,hA,hY,ha,hy⟩ := normalize_wt hq f
  have h0 : U*B*Y+V*A*X-Z*X*Y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero hd hD)
    calc
      _ = U*(d*B)*(D*Y)+V*(D*A)*(d*X)-Z*(d*X)*(D*Y) := by ring
      _ = 0 := by
        rw [←hB,←hA,←hX,←hY]
        linear_combination z*w*h
      _ = _ := by ring
  have h1 := congrArg (fun a:ℤ => a%2) (eq_of_sub_eq_zero h0)
  rw [Int.add_emod,parity_mul hu,parity_mul hv,parity_mul hz,hb,ha,hx,hy] at h1
  exact stride_period e f h1

section
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2

theorem split_two {k m : ℕ} (hm : Odd m) (hcard : m.primeFactors.card=2)
    (hnone : ¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p<q ∧ 2≤e ∧ 2≤f ∧
      m=p^e*q^f := by
  obtain ⟨p,q,hpq,hpf⟩ : ∃ p q : ℕ, p<q ∧ m.primeFactors={p,q} := by
    obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp hcard
    rcases hxy.lt_or_gt with hl | hl
    · exact ⟨x,y,hl,h⟩
    · exact ⟨y,x,hl,h.trans (pair_comm _ _)⟩
  have hp0 : p∈m.primeFactors := by rw [hpf]; simp
  have hq0 : q∈m.primeFactors := by rw [hpf]; simp
  have hp := Nat.prime_of_mem_primeFactors hp0
  have hq := Nat.prime_of_mem_primeFactors hq0
  have hd := Nat.dvd_of_mem_primeFactors hp0
  have hd' := Nat.dvd_of_mem_primeFactors hq0
  have hp' := hm.of_dvd_nat hd
  have hq' := hm.of_dvd_nat hd'
  have hm0 := hm.pos.ne'
  have hf : m=p^(m.factorization p)*q^(m.factorization q) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod,Nat.support_factorization,hpf,prod_pair hpq.ne]
  have he1 := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have hf1 := (hq.dvd_iff_one_le_factorization hm0).mp hd'
  have hco := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨p,q,m.factorization p,m.factorization q,hp,hq,hp',hq',hpq,?_,?_,hf⟩
  · by_contra! he
    apply hnone
    refine ⟨p,2^k*q^(m.factorization q),hp,hp',
      ((Nat.coprime_two_right.mpr hp').pow_right _).mul_right (hco.pow_right _),?_⟩
    rw [show m.factorization p=1 by omega,pow_one] at hf
    exact (congrArg (fun a => 2^k*a) hf).trans (by ring)
  · by_contra! hf'
    apply hnone
    refine ⟨q,2^k*p^(m.factorization p),hq,hq',
      ((Nat.coprime_two_right.mpr hq').pow_right _).mul_right (hco.symm.pow_right _),?_⟩
    rw [show m.factorization q=1 by omega,pow_one] at hf
    exact (congrArg (fun a => 2^k*a) hf).trans (by ring)

theorem full_weight (n : ℕ) (hn : n≠0) (h : OeisA245212.a n=(σ 1 n : ℤ)) :
    ((∑ d ∈ n.divisors, d*d.divisors.card : ℕ) : ℤ)+(σ 1 n : ℤ) =
       2*(n:ℤ)*((n.divisors.card:ℕ):ℤ) := by
  have hid : (∑ d ∈ n.divisors, d*d.divisors.card)=
      n*n.divisors.card+∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by
          rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at h
  rw [hid]
  push_cast at *
  linarith only [h]

theorem weight_id (p e : ℕ) :
    ((p:ℤ)-1)^2*((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ)=
      ((e:ℤ)*((p:ℤ)-1)-1)*(p:ℤ)^e+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,pow_succ]
    push_cast at ih ⊢
    linear_combination ih

theorem weight_equation {p q k e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hpo : Odd p)
    (hqo : Odd q) (hpq : p<q)
    (h : OeisA245212.a (2^k*(p^e*q^f))=(σ 1 (2^k*(p^e*q^f)) : ℤ)) :
    let V := (2:ℤ)^(k+1)-1
    let C := ((k:ℤ)+1)*2^(k+1)
    let X := ((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ)
    let Y := ((∑ i ∈ range f, q^i*(i+1) : ℕ) : ℤ)
    (V*q-C)*((e:ℤ)+1)*(p:ℤ)^e*Y+(V*p-C)*((f:ℤ)+1)*(q:ℤ)^f*X-
      (V*((p:ℤ)*q-p-q)+C)*X*Y=0 := by
  have hco := Nat.Coprime.pow e f ((Nat.coprime_primes hp hq).mpr hpq.ne)
  have htp := Nat.coprime_two_left.mpr hpo
  have htq := Nat.coprime_two_left.mpr hqo
  have hc := ((htp.pow_right e).mul_right (htq.pow_right f)).pow_left k
  have hp0 := hp.pos
  have hq0 := hq.pos
  have heq := full_weight _ (by positivity) h
  rw [moment_mul hc,moment_mul hco,moment_prime_pow 2 k Nat.prime_two,
    moment_prime_pow p e hp,moment_prime_pow q f hq,
    isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime hco,
    Nat.Coprime.card_divisors_mul hc,Nat.Coprime.card_divisors_mul hco,
    Nat.divisors_prime_pow Nat.prime_two,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,
    sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq] at heq
  simp only [card_map,card_range] at heq
  have hI := odd_identity p e
  have hJ := odd_identity q f
  have hA := two_moment k
  have hS := two_geom k
  dsimp only
  push_cast at heq hI hJ hA hS ⊢
  rw [hA,hS,show (∑ i ∈ range (e+1), (p:ℤ)^i) = _ by exact eq_sub_of_add_eq hI.symm,
    show (∑ i ∈ range (f+1), (q:ℤ)^i) = _ by exact eq_sub_of_add_eq hJ.symm,
    sum_range_succ (fun i => (p:ℤ)^i*((i:ℤ)+1)),
    sum_range_succ (fun i => (q:ℤ)^i*((i:ℤ)+1))] at heq
  rw [pow_succ (2:ℤ)] at heq ⊢
  linear_combination -heq

open Finset
theorem weight_eq {p e : ℕ} (hp : 3≤p) (he : 2≤e) :
    ((e*(p-1)-1)*p^e+1)/(p-1)^2=∑ i ∈ range e, p^i*(i+1) := by
  have hp1 : 1≤p := by omega
  have h1 : 1≤e*(p-1) := by
    have h0 := Nat.mul_le_mul he (show 2≤p-1 by omega)
    omega
  have h : (p-1)^2*(∑ i ∈ range e, p^i*(i+1))=(e*(p-1)-1)*p^e+1 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_pow,Int.ofNat_sub hp1,Int.natCast_add,Int.natCast_mul _ (p^e),
      Int.ofNat_sub h1,Int.natCast_mul,Int.ofNat_sub hp1,Int.natCast_pow]
    norm_num only [Int.natCast_one]
    exact weight_id p e
  rw [←h]
  exact Nat.mul_div_cancel_left _ (pow_pos (by omega) _)

theorem inputs_stride {k p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p<q)
    (h : OeisA245212.a (2^k*(p^e*q^f))=(ArithmeticFunction.sigma 1 (2^k*(p^e*q^f)) : ℤ)) :
    (e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2) := by
  have hw := weight_equation hp hq hpo hqo hpq h
  dsimp only at hw
  have hpO : Odd (p:ℤ) := by exact_mod_cast hpo
  have hqO : Odd (q:ℤ) := by exact_mod_cast hqo
  have he : Even ((2:ℤ)^(k+1)) := (by decide : Even (2:ℤ)).pow_of_ne_zero (Nat.succ_ne_zero _)
  have hvO : Odd ((2:ℤ)^(k+1)-1) := he.sub_odd (by decide)
  have hcE : Even (((k:ℤ)+1)*2^(k+1)) := he.mul_left _
  apply restrict_f hpO hqO ((hvO.mul hqO).sub_even hcE) ((hvO.mul hpO).sub_even hcE)
    ((hvO.mul (((hpO.mul hqO).sub_odd hpO).sub_odd hqO)).add_even hcE)
  push_cast at hw
  exact hw

end

/-- Arithmetic trajectory of a zero of the two-block moment equation.
The two leading-coefficient estimates control the powers even when the
denominator V is very large. -/
def H1 : Prop :=
  ∀ k p q e f : ℕ, 1≤k → p.Prime → q.Prime → Odd p → Odd q → p<q → 2≤e → 2≤f →
    let t : ℕ := k+1
    let V : ℕ := 2^t-1
    let C : ℕ := t*2^t
    let X : ℕ := ((e*(p-1)-1)*p^e+1)/(p-1)^2
    let Y : ℕ := ((f*(q-1)-1)*q^f+1)/(q-1)^2
    ((V:ℤ)*q-C)*((e:ℤ)+1)*(p:ℤ)^e*Y + ((V:ℤ)*p-C)*((f:ℤ)+1)*(q:ℤ)^f*X
      - ((V:ℤ)*((p:ℤ)*q-p-q)+C)*X*Y = 0 →
    let g : ℕ := max e f
    let B : ℕ := 3*p*q*(p*(e+1)+q*(f+1))
    let U : ℕ := t*(g+1)^2*p^2*q^2
    let K : ℕ := C*((e+1)*p^e)
    let D : ℕ := V*((e+1)*p^e+X)-C*X
    let T : ℕ := (f+1)*q^f-(q-1)*Y
    p<3*t ∧ V*p<2*C ∧ 2*C<(3*p+1)*V ∧ t<512 ∧ g<80*t ∧ (16≤t → g<16*t) ∧
    q<64*C^6*(e+1)^3 ∧ (48≤t → q<16384*t^5) ∧ p^e<(V*B)^2 ∧ q^f<(V*B)^2 ∧
    (g+1<p → V<24*(t*(g+1)^2)*B^3 ∧ (6*U≤V → p^e<2*B ∨ q^f<2*B) ∧
      (12*U*B≤V → p^e<(2*B)^2 ∧ q^f<(2*B)^2)) ∧ 0<D ∧
    (p≤t →
      let H : ℕ := (C-V*p)*X
      e*(C-V*p)<(p+1)*V ∧ H<f*D ∧ (∀ r : ℕ, r≤f → q*(r*D-H)≤(r+1)*K) ∧
      q=(f*f*K+H)/(f*(f*D-H))+1 ∧ q∣K+H ∧ q*D*Y=K*Y+H*T) ∧
    (t<p →
      let H : ℕ := (V*p-C)*X
      t<224 ∧ q*(V*p-C)<C*(p-1) ∧ q=(f*K-1)/(f*D+H) ∧ q∣K-H ∧
        q*D*Y+H*T=K*Y)

/-- Positive correction: the rounded-up candidate for q. -/
def H2 : Prop :=
  ∀ t p e f : ℕ, 2≤t → t<512 → 3≤p → p.Prime → p≤t →
    2≤e → 2≤f → (e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2) →
    let V : ℕ := 2^t-1
    let C : ℕ := t*2^t
    let g : ℕ := max e f
    let X : ℕ := ((e*(p-1)-1)*p^e+1)/(p-1)^2
    let K : ℕ := C*((e+1)*p^e)
    let D : ℕ := V*((e+1)*p^e+X)-C*X
    let H : ℕ := (C-V*p)*X
    let q : ℕ := (f*f*K+H)/(f*(f*D-H))+1
    let Y : ℕ := ((f*(q-1)-1)*q^f+1)/(q-1)^2
    let T : ℕ := (f+1)*q^f-(q-1)*Y
    let B : ℕ := 3*p*q*(p*(e+1)+q*(f+1))
    let U : ℕ := t*(g+1)^2*p^2*q^2
    p<3*t → V*p<2*C → 2*C<(3*p+1)*V → g<80*t → (16≤t → g<16*t) →
    p<q → Odd q → q<64*C^6*(e+1)^3 → (48≤t → q<16384*t^5) →
    p^e<(V*B)^2 → q^f<(V*B)^2 →
    (g+1<p → V<24*(t*(g+1)^2)*B^3 ∧ (6*U≤V → p^e<2*B ∨ q^f<2*B) ∧
      (12*U*B≤V → p^e<(2*B)^2 ∧ q^f<(2*B)^2)) →
    0<D → e*(C-V*p)<(p+1)*V → H<f*D → (∀ r : ℕ, r≤f → q*(r*D-H)≤(r+1)*K) →
    q∣K+H → q*D*Y ≠ K*Y+H*T

/-- Negative correction: the rounded-down candidate for q. -/
def H3 : Prop :=
  ∀ t p e f : ℕ, 2≤t → t<224 → 3≤p → p.Prime → t<p →
    2≤e → 2≤f → (e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2) →
    let V : ℕ := 2^t-1
    let C : ℕ := t*2^t
    let g : ℕ := max e f
    let X : ℕ := ((e*(p-1)-1)*p^e+1)/(p-1)^2
    let K : ℕ := C*((e+1)*p^e)
    let D : ℕ := V*((e+1)*p^e+X)-C*X
    let H : ℕ := (V*p-C)*X
    let q : ℕ := (f*K-1)/(f*D+H)
    let Y : ℕ := ((f*(q-1)-1)*q^f+1)/(q-1)^2
    let T : ℕ := (f+1)*q^f-(q-1)*Y
    let B : ℕ := 3*p*q*(p*(e+1)+q*(f+1))
    let U : ℕ := t*(g+1)^2*p^2*q^2
    p<3*t → V*p<2*C → 2*C<(3*p+1)*V → g<80*t → (16≤t → g<16*t) →
    p<q → Odd q → q<64*C^6*(e+1)^3 → (48≤t → q<16384*t^5) →
    p^e<(V*B)^2 → q^f<(V*B)^2 →
    (g+1<p → V<24*(t*(g+1)^2)*B^3 ∧ (6*U≤V → p^e<2*B ∨ q^f<2*B) ∧
      (12*U*B≤V → p^e<(2*B)^2 ∧ q^f<(2*B)^2)) →
    0<D → q*(V*p-C)<C*(p-1) → q∣K-H → q*D*Y+H*T ≠ K*Y

theorem main : H1 → H2 → H3 → OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2.H1 := by
  intro cutoff low high k m hk hm _ hcard _ hnone heq
  obtain ⟨p,q,e,f,hp,hq,hpo,hqo,hpq,he,hf,rfl⟩ := split_two hm hcard hnone
  have hstride := inputs_stride hp hq hpo hqo hpq heq
  have hp' : 3≤p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  have hq' : 3≤q := hp'.trans hpq.le
  have hw := weight_equation hp hq hpo hqo hpq heq
  dsimp only at hw
  have ha := cutoff k p q e f hk hp hq hpo hqo hpq he hf
  dsimp only at ha
  have hv : ((2^(k+1)-1:ℕ):ℤ)=2^(k+1)-1 := by
    rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    rfl
  have hc : (((k+1)*2^(k+1):ℕ):ℤ)=((k:ℤ)+1)*2^(k+1) := by push_cast; rfl
  rw [←weight_eq hp' he,←weight_eq hq' hf,←hv,←hc] at hw
  obtain ⟨hp3,hpc,hc2,ht,hel,heh,hql,hqh,hb,hb',hu,hd,hl,hr⟩ := ha hw
  have ht' : 2≤k+1 := Nat.succ_le_succ hk
  rcases le_or_gt p (k+1) with hpt|hpt
  · obtain ⟨he',hf',hr',hqq,hdiv,hrow⟩ := hl hpt
    subst q
    exact low _ _ _ _ ht' ht hp' hp hpt he hf hstride hp3 hpc hc2 hel heh hpq hqo
      hql hqh hb hb' hu hd he' hf' hr' hdiv hrow
  · obtain ⟨ht'',hqv,hqq,hdiv,hrow⟩ := hr hpt
    subst q
    exact high _ _ _ _ ht' ht'' hp' hp hpt he hf hstride hp3 hpc hc2 hel heh hpq hqo
      hql hqh hb hb' hu hd hqv hdiv hrow

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1
