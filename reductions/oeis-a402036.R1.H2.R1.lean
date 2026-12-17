import OMAReductions.R_oeis_a402036_R1

/-!
If k is an odd prime, all prime factors of 2^k-1 exceed 2k and
there are at most k/2 distinct ones. Bernoulli's inequality and
the prime-power Euler factors bound its divisor sum by 4/3
times its value. This gives a uniform two-step descent for
p*2^k under a divisor-sum condition on p+2; in particular it
covers every lower twin prime p with p+2≤2k. Strong induction
eliminates these seeds from the minimal-counterexample search.
-/

open scoped BigOperators ArithmeticFunction.sigma
namespace OMA.R_oeis_a402036_R1_H2_R1

open OMA.S_oeis_a402036

private theorem p_dvd_q_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ∣ 2^p-1) : p ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ (2:ℕ)^p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : (2:ZMod q)^p = 1 := by
    have f := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast [Nat.cast_sub hpos] at f
    exact sub_eq_zero.mp f
  have hn : (2:ZMod q) ≠ 1 := by
    intro h2
    have hx : (1:ZMod q)+1 = 0+1 := by rw [show (1:ZMod q)+1=2 by ring, zero_add]; exact h2
    exact one_ne_zero (add_right_cancel hx)
  have h0 : (2:ZMod q) ≠ 0 := fun h2 => by
    rw [h2,zero_pow hp.ne_zero] at he
    exact zero_ne_one he
  have ho : orderOf (2:ZMod q) = p :=
    ((Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one he)).resolve_left
      fun h1 => hn (orderOf_eq_one_iff.1 h1)
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one h0

private theorem mersenne_large_prime {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q ∈ (2^p-1).primeFactors) : 2*p+1 ≤ q := by
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hd := p_dvd_q_sub_one hp hqP (Nat.dvd_of_mem_primeFactors hq)
  have hq2 : q ≠ 2 := by
    intro h; rw [h] at hd
    have hle := Nat.le_of_dvd (by decide : 0<2-1) hd
    omega
  obtain ⟨k,hk⟩ := hd
  have hoq := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hk0 : 0 < k := by
    by_contra! he
    have hq1 := hqP.one_lt
    have hk1 : k=0 := by omega
    simp [hk1] at hk
    omega
  have hk1 : k≠1 := by
    intro h
    rw [h,mul_one] at hk
    omega
  have hb := Nat.mul_le_mul_left p (show 2≤k by omega)
  omega

private theorem card_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 * (2^p-1).primeFactors.card ≤ p := by
  let n := 2^p-1
  have hn : 0 < n := by
    dsimp [n]
    have he : 2 ≤ 2^p := Nat.le_self_pow hp.ne_zero 2
    omega
  have hprod : (4:ℕ)^n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => by
      have h := mersenne_large_prime hp hp3 hq
      omega
  have hdiv := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h : (2:ℕ)^(2*n.primeFactors.card) < 2^p := by
    rw [pow_mul]
    exact (hprod.trans hdiv).trans_lt (by dsimp [n]; omega)
  have hh : 2*n.primeFactors.card < p :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  exact hh.le


private theorem sigma_prod_bound {n : ℕ} (hn : 0<n) :
    (σ 1 n : ℝ)*(∏ q ∈ n.primeFactors, (1-1/(q:ℝ))) ≤ n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne',
    Nat.cast_prod, ← Finset.prod_mul_distrib]
  have hterm (q : ℕ) (hq : q∈n.primeFactors) :
      (↑(∑ i ∈ Finset.range (n.factorization q+1),q^(i*1)) : ℝ)*(1-1/(q:ℝ)) ≤
        (q:ℝ)^n.factorization q := by
    have hp := (Nat.prime_of_mem_primeFactors hq).one_lt
    have hqp : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
    push_cast
    simp only [mul_one]
    rw [show (1:ℝ)-1/q=((q:ℝ)-1)/q by field_simp, ← mul_div_assoc,geom_sum_mul]
    rw [div_le_iff₀ hqp,pow_succ]
    linarith
  have ht := Finset.prod_le_prod (fun q hq => by
    have hp : (1:ℝ)≤q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le
    have hh : (0:ℝ) ≤ 1-1/(q:ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hp (by linarith))
    exact mul_nonneg (Nat.cast_nonneg _) hh) hterm
  refine ht.trans_eq ?_
  have hf := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod,Nat.support_factorization] at hf
  exact_mod_cast hf

private theorem sum_of_divisors_mersenne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    3 * σ 1 (2^p-1) ≤ 4 * (2^p-1) := by
  let n := 2^p-1
  have hn : 0<n := by
    have h := Nat.le_self_pow hp.ne_zero 2
    dsimp [n]; omega
  let c : ℝ := 1-1/(2*(p:ℝ))
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hc0 : 0≤c := by
    have hp3' : (3:ℝ)≤p := by exact_mod_cast hp3
    dsimp [c]
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hf (q : ℕ) (hq : q∈n.primeFactors) : c≤1-1/(q:ℝ) := by
    have hq' : (2:ℝ)*p+1≤q := by exact_mod_cast mersenne_large_prime hp hp3 hq
    dsimp [c]
    linarith [one_div_le_one_div_of_le (show (0:ℝ)<2*p by positivity)
      (show (2:ℝ)*p≤q by linarith)]
  have hprod : c^n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, (1-1/(q:ℝ)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hc0) hf
  have hbern := one_add_mul_sub_le_pow (show -1≤c by linarith) n.primeFactors.card
  have hcard : (2:ℝ)*n.primeFactors.card ≤ p := by exact_mod_cast card_bound hp hp3
  have hcfrac : (n.primeFactors.card:ℝ)/(2*(p:ℝ)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl : (3:ℝ)/4 ≤ ∏ q ∈ n.primeFactors, (1-1/(q:ℝ)) := by
    refine le_trans ?_ (hbern.trans hprod)
    dsimp [c]
    rw [show (1-1/(2*(p:ℝ))-1) = -(1/(2*(p:ℝ))) by ring, mul_neg, mul_one_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (σ 1 n))
  have hσ := hmul.trans (sigma_prod_bound hn)
  have result : (3:ℝ)*(σ 1 n : ℝ) ≤ 4*(n:ℝ) := by linarith
  exact_mod_cast result


private abbrev C := chowla

private theorem C_sigma {n : ℕ} (hn : 1<n) : σ 1 n = C n + n + 1 := by
  have he : n.properDivisors.filter (1<·) = n.properDivisors.erase 1 := by
    ext d
    simp only [Finset.mem_erase,Finset.mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨by omega,h⟩
    · rintro ⟨h,h'⟩
      have h0 := Nat.pos_of_mem_properDivisors h'
      exact ⟨h',by omega⟩
  change σ 1 n = (∑ d ∈ n.properDivisors.filter (1 < ·), d) + n + 1
  rw [he,ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hh := Finset.sum_erase_add n.properDivisors id
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  change (∑ x ∈ n.properDivisors.erase 1, x) + 1 = ∑ x ∈ n.properDivisors, x at hh
  omega

private theorem sigma_prime {q : ℕ} (hq : q.Prime) : σ 1 q=q+1 := by
  rw [← pow_one q,ArithmeticFunction.sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ, add_comm]

private theorem two_sigma (k : ℕ) : σ 1 (2^k) = 2^(k+1)-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (R:=ℕ) 1 (k+1)
  norm_num at h
  exact Nat.eq_sub_of_add_eq h

/-- A two-step descent for a prime times a prime-exponent power of two:
the successor is (p+2) times a Mersenne number, and a condition on
the divisor sum of p+2 bounds the second update. -/
private theorem prime_two_steps {p k : ℕ} (hp : p.Prime)
    (hp3 : 3≤p) (hk : k.Prime) (hk3 : 3≤k) (hsmall : p+2≤2*k)
    (hσ : 2*σ 1 (p+2) ≤ 3*(p+1)) :
    C (C (p*2^k)) < p*2^k := by
  let M := 2^k-1
  have htwo : 2 ≤ 2^k := Nat.le_self_pow hk.ne_zero _
  have hpos : 0 < M := by dsimp [M]; omega
  have hM : M+1=2^k := by dsimp [M]; omega
  have hcop : p.Coprime (2^k) := (hp.coprime_iff_not_dvd.mpr (by
    intro h; have h := Nat.le_of_dvd (by decide : 0<2) h; omega)).pow_right k
  have s₀ := (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime hcop
  rw [sigma_prime hp,two_sigma] at s₀
  have hn : 1 < p*2^k := by nlinarith
  have hf := C_sigma hn
  have hs : C (p*2^k) = (p+2)*M := by
    rw [pow_succ,← hM] at s₀
    rw [show (M+1)*2-1=2*M+1 by omega] at s₀
    rw [← hM,s₀] at hf
    rw [← hM]
    nlinarith
  have hcop₂ : (p+2).Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hh
    have hd := Nat.minFac_prime hh
    have hv := Nat.minFac_dvd ((p+2).gcd M)
    have hleft := hv.trans (Nat.gcd_dvd_left (p+2) M)
    have hright := hv.trans (Nat.gcd_dvd_right (p+2) M)
    have hl := Nat.le_of_dvd (by omega : 0 < p+2) hleft
    have he := mersenne_large_prime hk hk3 (Nat.mem_primeFactors.mpr ⟨hd,hright,hpos.ne'⟩)
    omega
  have s₁ := (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime hcop₂
  have h₁ : 1 < (p+2)*M := by nlinarith
  have hf₁ := C_sigma h₁
  rw [s₁] at hf₁
  have hm : 3*σ 1 M ≤ 4*M := sum_of_divisors_mersenne hk hk3
  have ht := Nat.mul_le_mul_left (σ 1 (p+2)) hm
  have hu := Nat.mul_le_mul_right M hσ
  rw [hs,← hM]
  nlinarith

private theorem twin_prime_two_steps {p k : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime)
    (hp3 : 3≤p) (hk : k.Prime) (hk3 : 3≤k) (hsmall : p+2≤2*k) :
    C (C (p*2^k)) < p*2^k := by
  apply prime_two_steps hp hp3 hk hk3 hsmall
  rw [sigma_prime hp2]
  omega


private def Periodic (n : ℕ) : Prop :=
  ∃ i p : ℕ, 0<p ∧ C^[i+p] n = C^[i] n

private def ExceptionalDescent (n : ℕ) : Prop :=
  ∃ p k, p.Prime ∧ 3≤p ∧ k.Prime ∧ 3≤k ∧ p+2≤2*k ∧
    2*σ 1 (p+2) ≤ 3*(p+1) ∧ n=p*2^k

private theorem shift_periodic {n t : ℕ} (h : Periodic (C^[t] n)) :
    Periodic n := by
  obtain ⟨i,p,hp,he⟩ := h
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at he
  refine ⟨i+t,p,hp,?_⟩
  simpa only [show i+t+p=i+p+t by omega] using he

private theorem zero_periodic : Periodic 0 := by
  exact ⟨0,1,by decide,by simp [chowla]⟩

private theorem descent_certificate : ∀ n, ExceptionalDescent n → (C^[2]) n < n := by
  rintro n ⟨p,k,hp,hp3,hk,hk3,hl,hσ,rfl⟩
  exact prime_two_steps hp hp3 hk hk3 hl hσ

private theorem reduce_large
    (hdesc : ∀ n, ExceptionalDescent n → (C^[2]) n < n)
    (hres : ∀ n : ℕ, 0<n → n≤C n → ¬ExceptionalDescent n → Periodic n) :
    ∀ n : ℕ, Periodic n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simpa only [hz] using zero_periodic
    by_cases h₁ : C n < n
    · exact shift_periodic (t:=1) (ih _ h₁)
    by_cases he : ExceptionalDescent n
    · exact shift_periodic (ih _ (hdesc n he))
    exact hres n (by omega) (by omega) he

/-- Symbolic two-step descent on the Mersenne-product family. -/
def H1 : Prop := ∀ n, ExceptionalDescent n → (C^[2]) n < n

/-- Only seeds with neither a one-step descent nor the certified
two-step descent remain. The parent already certifies this through 200. -/
def H2 : Prop :=
  ∀ n : ℕ, 0<n → n≤C n → ¬ExceptionalDescent n → Periodic n

theorem certificate : H1 := descent_certificate

theorem main : H1 → H2 → OMA.R_oeis_a402036_R1.H2 := by
  intro h₁ hres n _ _
  exact reduce_large h₁ hres n

end OMA.R_oeis_a402036_R1_H2_R1
