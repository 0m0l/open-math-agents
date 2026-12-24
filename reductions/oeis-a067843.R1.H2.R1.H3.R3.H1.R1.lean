import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R3

-- Credit: @NikolaACTesla
/-!
## A067843, even powers with at least 131 distinct prime factors

Uses the parent reduction by @MBimrose, the common-divisor restriction of
@joce (desk notes 977445 and 978181), and the dyadic argument also given by
@para1lel in PR 268401. See PR 268546 for a related sieve in the exponent-one case.

H1 is a finite product inequality, checked computationally outside Lean.
H2 is the unbounded residual above the cutoff. Both are explicit hypotheses.
The proof below discharges the transfer from a putative counterexample,
including the exclusion of incompatible primes and all exponents above 64
from the finite part. It does not claim a Lean proof of the cutoff.

Reproducible integer check of H1, for each even e from 2 through 64:
Scan primes r from 5 through 60000. Keep candidates for which (3/2)^((r-1)/gcd(e,r-1))
equals 1 modulo r. Assign r to the first previously retained q with q | r-1
and 2*3^(e-1) != 1 modulo q if one exists. Otherwise retain r.
Stop as soon as the product of retained primes reaches 2*246*10^2566
or (2^count-1)^e reaches 246*10^2566. Check the following by cross multiplication:
* The product of (r-1)/r over all but the last retained prime exceeds 1/2.
* For each q the product over its assigned primes is at least (q-1)/q.

Indeed, replace all assigned primes present in S by their single absent q.
The disjoint groups ensure this cannot increase the size, prime product or
product of ratios. Any primes beyond the scan are larger than the retained
ones. Thus a ratio below 1/2 forces at least count primes and at least the
retained prime product. At e=2 the scan needs 682 retained primes up to 19681.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R1
open Nat

private lemma common_factor {p a N : ℕ} (hp : p.Prime)
    (hN : N + 3 = 2*p^(a+1)) (hf : 2 + N.totient = (p^(a+1)).totient) :
    N.gcd N.totient ∣ p+3 := by
  rw [totient_prime_pow_succ hp, Nat.mul_sub, Nat.mul_one] at hf
  rw [pow_succ] at hN
  have hd := Nat.gcd_dvd_left N N.totient
  have ht := Nat.gcd_dvd_right N N.totient
  have hv := Nat.dvd_sub hd (dvd_mul_of_dvd_right ht 2)
  rw [show N - 2*N.totient = 2*p^a+1 by omega] at hv
  have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hv p) hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hh
  rwa [show 2*(p^a*p)+p-N = p+3 by omega] at hh
private lemma edge {p a N q r : ℕ} (hp : p.Prime)
    (hN : N + 3 = 2*p^(a+1)) (hf : 2 + N.totient = (p^(a+1)).totient)
    (hq : q ∣ N) (hr : r.Prime) (hd : r ∣ N) (he : q ∣ r-1) :
    (p : ZMod q) = -3 ∧ 2*(p : ZMod q)^a + 1 = 0 := by
  have dv := Nat.totient_dvd_of_dvd hd
  rw [totient_prime hr] at dv
  have hφ := dvd_trans he dv
  have h3 := dvd_trans (Nat.dvd_gcd hq hφ) (common_factor hp hN hf)
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  rw [Nat.cast_add,Nat.cast_ofNat] at hc
  refine ⟨eq_neg_of_add_eq_zero_left hc,?_⟩
  rw [totient_prime_pow_succ hp, Nat.mul_sub, Nat.mul_one] at hf
  rw [pow_succ] at hN
  have hv := Nat.dvd_sub hq (dvd_mul_of_dvd_right hφ 2)
  rw [show N - 2*N.totient = 2*p^a+1 by omega] at hv
  simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hv

private lemma even_edge {p a N q r : ℕ} (hp : p.Prime)
    (hN : N + 3 = 2*p^(a+1)) (hf : 2 + N.totient = (p^(a+1)).totient)
    (hq : q ∣ N) (hr : r.Prime) (hd : r ∣ N) (he : q ∣ r-1)
    (ha : Odd a) : 2*(3 : ZMod q)^a = 1 := by
  obtain ⟨h1,h2⟩ := edge hp hN hf hq hr hd he
  rw [h1, ha.neg_pow] at h2
  rw [mul_neg,neg_add_eq_zero] at h2
  exact h2

private lemma even_valuation {p : ℕ} (hp : 3 ≤ p) (ho : Odd p) (a : ℕ) :
    ∃ u : ℕ, Odd u ∧ p^(2*a+1)*(p-1) = 2+(p+1)*u := by
  have h1 : p-1+1=p := by omega
  have h2 : p-2+2=p := by omega
  induction a with
  | zero =>
    refine ⟨p-2,by rw [Nat.odd_iff]; rw [Nat.odd_iff] at ho; omega,?_⟩
    rw [show 2*0+1=1 by decide,pow_one]
    have eq : p-1=p-2+1 := by omega
    rw [eq]
    generalize p-2=t at *
    rw [← h2]
    ring
  | succ a ih =>
    obtain ⟨u,hu,h⟩ := ih
    refine ⟨p^2*u + 2*(p-1), ((show Odd (p^2) from ho.pow).mul hu).add_even (even_two_mul _),?_⟩
    rw [show 2*(a+1)+1=2+(2*a+1) by omega,pow_add,Nat.mul_assoc,h]
    generalize p-1=t at *
    rw [← h1]
    ring

private lemma two_pow_bound {p N a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hN : ¬2 ∣ N) (hf : 2+N.totient = (p^(2*a+2)).totient) :
    2^N.primeFactors.card ∣ p+1 := by
  have div : 2^N.primeFactors.card ∣ N.totient := by
    have d := Finset.prod_dvd_prod_of_dvd (s:=N.primeFactors) (fun _ => 2)
      (fun q => q-1) (by
        intro q hq
        obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
        have hn : q ≠ 2 := by rintro rfl; exact hN hd
        have := pr.eq_two_or_odd
        omega)
    rw [Finset.prod_const] at d
    rw [Nat.totient_eq_div_primeFactors_mul N]
    exact dvd_mul_of_dvd_right d _
  have ep : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨u,hu,h⟩ := even_valuation ep ho a
  rw [totient_prime_pow_succ hp (2*a+1), h] at hf
  rw [Nat.add_left_cancel hf] at div
  exact ((Nat.coprime_two_left.mpr hu).pow_left _).dvd_of_dvd_mul_right div

def H1 : Prop :=
  ∀ e : ℕ, Even e → 2 ≤ e → e ≤ 64 →
    ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^e) % r = 3 % r) →
    (∀ q ∈ S, ∀ r ∈ S, q ∣ r-1 → 2*(3 : ZMod q)^(e-1) = 1) →
    (∏ q ∈ S, q) < 2*(246*10^2566) →
    (2^S.card-1)^e < 246*10^2566 →
    (∏ q ∈ S, q) ≤ 2*(∏ q ∈ S, (q-1))

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p % 4 = 3 → p % 3 = 2 → 7 ≤ p → Even e → 2 ≤ e →
    246*10^2566 ≤ p^e →
    2^(2*p^e-3).primeFactors.card ∣ p+1 →
    Nat.totient (2*p^e-3) + 2 ≠ Nat.totient (p^e)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H1 := by
  intro small large p e hp h4 h3 h7 he h2 hc eq
  let N := 2*p^e-3
  have pk : 7 ≤ p^e := le_trans h7 (Nat.le_self_pow (by omega) _)
  have hn : N+3=2*p^e := by unfold N; omega
  have hf : 2+N.totient = (p^e).totient := by rw [Nat.add_comm]; exact eq
  have hodd : ¬2 ∣ N := by omega
  have dp : 2^N.primeFactors.card ∣ p+1 := by
    obtain ⟨b,hb⟩ := he
    apply two_pow_bound (a:=b-1) hp (Nat.odd_iff.mpr (by omega)) hodd
    rw [show 2*(b-1)+2=e by omega]
    exact hf
  by_cases big : 246*10^2566 ≤ p^e
  · exact large p e hp h4 h3 h7 he h2 big dp eq
  have lb : 2^N.primeFactors.card ≤ p+1 := Nat.le_of_dvd (by omega) dp
  have bound : (2^N.primeFactors.card-1)^e < 246*10^2566 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2^N.primeFactors.card-1 ≤ p) e) (lt_of_not_ge big)
  have cap : e ≤ 64 := by
    by_contra hc'
    have h66 : 66 ≤ e := by obtain ⟨b,hb⟩ := he; omega
    have low : 2^131 ≤ 2^N.primeFactors.card := Nat.pow_le_pow_right (by decide) hc
    have cmp : 246*10^2566 ≤ (2^131-1 : ℕ)^66 := by
      rw [show (10:ℕ)^2566 = (10^128)^20 * 10^6 by rw [← pow_mul, ← pow_add]]
      decide
    exact (not_le_of_gt bound) (cmp.trans ((Nat.pow_le_pow_right (by decide) h66).trans
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right low 1) e)))
  have props : ∀ r ∈ N.primeFactors, r.Prime ∧ 5 ≤ r ∧ ∃ x : ℕ, (2*x^e) % r = 3 % r := by
    intro r hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hn3 : ¬3 ∣ N := by
      have hh : ¬3 ∣ p^e := fun d => (show ¬3 ∣ p by omega) (Nat.prime_three.dvd_of_dvd_pow d)
      omega
    have r5 : 5 ≤ r := by
      have := pr.two_le
      have := pr.eq_two_or_odd
      by_contra hl
      rcases (show r=2 ∨ r=3 by omega) with u|u <;> subst r <;> omega
    refine ⟨pr,r5,p,?_⟩
    rw [← hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have edges : ∀ q ∈ N.primeFactors, ∀ r ∈ N.primeFactors, q ∣ r-1 →
      2*(3 : ZMod q)^(e-1) = 1 := by
    intro q hq r hr hed
    have ha : Odd (e-1) := by obtain ⟨b,hb⟩ := he; rw [Nat.odd_iff]; omega
    exact even_edge hp (by rw [Nat.sub_add_cancel (by omega : 1 ≤ e)]; exact hn)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ e)]; exact hf)
      (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr) hed ha
  have hd := Nat.prod_primeFactors_dvd N
  have pn := Nat.le_of_dvd (show 0<N by omega) hd
  have ratio := small e he h2 cap N.primeFactors props edges (by omega) bound
  have hle : N ≤ 2*N.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul N, ← Nat.mul_assoc,
        Nat.mul_comm 2, Nat.mul_assoc]
    exact (Nat.div_mul_cancel hd).symm.le.trans (Nat.mul_le_mul_left _ ratio)
  have := Nat.totient_le (p^e)
  omega

end OMA.R_oeis_a067843_R1_H2_R1_H3_R3_H1_R1

