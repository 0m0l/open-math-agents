import OMAStatements.S_oeis_a236417
import Mathlib

/-!
For 99 ≤ n ≤ 198, only the two partition-prime certificates at 13 and 23
are needed; all 100 totient identities are checked in the kernel.
After 198, it suffices to use the highly divisible branch 4 | phi(k),
24 | phi(n-k). The exact conversion to inverse-totient products lets one
search for admissible prime-power factors of each fixed target instead
of scanning k. Separate the even and odd additive covers. We also prove
the necessary support bound n ≤ 288(p-1)^2 and the resulting infinitude
of special primes if the root holds.
-/

namespace OMA.R_oeis_a236417_R1
open OMA.S_oeis_a236417

private theorem phi_square (n : ℕ) :
    n ≤ 2 * (Nat.totient n)^2 ∧ (n%2=1 → n≤(Nat.totient n)^2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp]
    have hpow : 1 ≤ p^j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    by_cases hp2 : p=2
    · subst p
      constructor
      · rw [pow_succ]
        simp only [Nat.reduceSubDiff, mul_one]
        nlinarith
      · intro h
        rw [pow_succ] at h
        omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpp : p ≤ (p-1)^2 := by
        have he : p-1+1=p := by omega
        nlinarith
      have hmul : p^j*p ≤ (p^j*(p-1))^2 := by
        calc
          p^j*p ≤ p^j*(p-1)^2 := Nat.mul_le_mul_left _ hpp
          _ ≤ (p^j*(p-1))^2 := by
            rw [mul_pow]
            have h : p^j ≤ (p^j)^2 := by nlinarith
            exact Nat.mul_le_mul_right _ h
      rw [pow_succ]
      exact ⟨by omega,fun _ => hmul⟩
  | coprime a b ha hb hc ha' hb' =>
    rw [Nat.totient_mul hc,mul_pow]
    have hodd : a%2=1 ∨ b%2=1 := by
      by_contra! h
      have hd1 : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hd2 : 2 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hd := Nat.dvd_gcd hd1 hd2
      rw [hc.gcd_eq_one] at hd
      norm_num at hd
    constructor
    · rcases hodd with h | h
      · have hmul := Nat.mul_le_mul (ha'.2 h) hb'.1
        nlinarith
      · have hmul := Nat.mul_le_mul ha'.1 (hb'.2 h)
        nlinarith
    · intro h
      rw [Nat.mul_mod a b 2] at h
      have haa : a%2=1 := by
        by_contra! h'
        have he : a%2=0 := by omega
        simp [he] at h
      have hbb : b%2=1 := by
        by_contra! h'
        have he : b%2=0 := by omega
        simp [he] at h
      exact Nat.mul_le_mul (ha'.2 haa) (hb'.2 hbb)

private theorem support_bound (k l p : ℕ)
    (_hk : 0<k) (_hl : 0<l)
    (h : 12*p=6*Nat.totient k+Nat.totient l+12) :
    k+l ≤ 288*(p-1)^2 := by
  have h1 := (phi_square k).1
  have h2 := (phi_square l).1
  have hp : 1 ≤ p := by omega
  have he : 6*Nat.totient k+Nat.totient l=12*(p-1) := by omega
  have hs : Nat.totient k+Nat.totient l ≤ 12*(p-1) := by omega
  have hsq : (Nat.totient k+Nat.totient l)^2≤(12*(p-1))^2 := Nat.pow_le_pow_left hs _
  nlinarith

private theorem special_unbounded
    (h : ∀ n : ℕ, 98 < n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    12 * p = 6 * Nat.totient k + Nat.totient (n - k) + 12 ∧ p.Prime ∧ (r p).Prime) :
    ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧ (r p).Prime := by
  intro B
  let n := 288*B^2+99
  obtain ⟨k,p,hk,hkn,he,hp,hr⟩ := h n (by dsimp [n]; omega)
  refine ⟨p,?_,hp,hr⟩
  have hs := support_bound k (n-k) p hk (by omega) he
  have hh : n ≤ 288*(p-1)^2 := by omega
  by_contra! hB
  have hpow : (p-1)^2≤B^2 := Nat.pow_le_pow_left (by omega) _
  dsimp [n] at hh
  omega

private theorem prod_totient (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q^(e q+1)) = ∏ q ∈ S, q^(e q)*(q-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS,Finset.prod_insert hpS]
    have hprime := hp p (Finset.mem_insert_self _ _)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p^(e p+1)) (∏ q ∈ S,q^(e q+1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply Nat.Coprime.pow _ _
      exact hprime.coprime_iff_not_dvd.mpr (fun hd =>
        hpS (by have he := ((hS q hq).dvd_iff_eq hprime.ne_one).mp hd; simpa [he] using hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hprime, ih hS]

private theorem prod_pos (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ q ∈ S, q.Prime) :
    0 < ∏ q ∈ S, q^(e q+1) := by
  exact Finset.prod_pos (fun q hq => pow_pos (hp q hq).pos _)

private theorem preimage_products (k t : ℕ) (hk : 0 < k) :
    Nat.totient k = t ↔ ∃ (S : Finset ℕ) (e : ℕ → ℕ),
      (∀ q ∈ S, q.Prime) ∧ (∏ q ∈ S, q^(e q+1)) = k ∧
      (∏ q ∈ S, q^(e q)*(q-1)) = t := by
  constructor
  · intro h
    let e := fun q => k.factorization q-1
    have hprime : ∀ q ∈ k.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
    have heq : (∏ q ∈ k.primeFactors, q^(e q+1))=k := by
      calc
        (∏ q ∈ k.primeFactors, q^(e q+1)) = (∏ q ∈ k.primeFactors, q^k.factorization q) := by
          apply Finset.prod_congr rfl
          intro q hq
          have hf : 0 < k.factorization q := by
            have hf' : k.factorization q ≠ 0 := by
              exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
            omega
          dsimp [e]
          congr 1
          omega
        _ = k := (Nat.prod_primeFactors_pow_factorization hk.ne').symm
    refine ⟨k.primeFactors,e,hprime,heq,?_⟩
    rw [←prod_totient _ _ hprime,heq,h]
  · rintro ⟨S,e,hS,he,ht⟩
    rw [←he,prod_totient S e hS,ht]

private theorem high_equiv (n : ℕ) :
    (∃ k p : ℕ, 0 < k ∧ k < n ∧
      12*p=6*Nat.totient k+Nat.totient (n-k)+12 ∧ p.Prime ∧ (r p).Prime ∧
      4 ∣ Nat.totient k ∧ 24 ∣ Nat.totient (n-k)) ↔
    (∃ (a b : ℕ) (S T : Finset ℕ) (e f : ℕ → ℕ),
      (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ T, q.Prime) ∧
      (∏ q ∈ S, q^(e q)*(q-1))=4*a ∧ (∏ q ∈ T, q^(f q)*(q-1))=24*b ∧
      (∏ q ∈ S, q^(e q+1))+(∏ q ∈ T, q^(f q+1))=n ∧
      (2*(a+b)+1).Prime ∧ (r (2*(a+b)+1)).Prime) := by
  constructor
  · rintro ⟨k,p,hk,hn,he,hp,hr,⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨S,e,hS,h1,h2⟩ := (preimage_products k _ hk).mp ha
    obtain ⟨T,f,hT,h3,h4⟩ := (preimage_products (n-k) _ (by omega)).mp hb
    have hpp : p=2*(a+b)+1 := by omega
    exact ⟨a,b,S,T,e,f,hS,hT,h2,h4,by omega,hpp ▸ hp,hpp ▸ hr⟩
  · rintro ⟨a,b,S,T,e,f,hS,hT,hA,hB,hn,hp,hr⟩
    let k := ∏ q ∈ S, q^(e q+1)
    let l := ∏ q ∈ T, q^(f q+1)
    have hk : 0 < k := prod_pos S e hS
    have hl : 0 < l := prod_pos T f hT
    have hsum : k+l=n := hn
    have hkl : n-k=l := by omega
    have hphiK : Nat.totient k=4*a := (prod_totient S e hS).trans hA
    have hphiL : Nat.totient l=24*b := (prod_totient T f hT).trans hB
    refine ⟨k,2*(a+b)+1,hk,by omega,?_,hp,hr,⟨a,hphiK⟩,⟨b,?_⟩⟩
    · rw [hkl,hphiK,hphiL]; omega
    · rw [hkl,hphiL]


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem finite_range (h13 : (r 13).Prime) (h23 : (r 23).Prime)
    (n : ℕ) (hn1 : 98 < n) (hn2 : n ≤ 198) :
    ∃ k p : ℕ, 0 < k ∧ k < n ∧
      12*p=6*Nat.totient k+Nat.totient (n-k)+12 ∧ p.Prime ∧ (r p).Prime := by
  interval_cases n
  · exact ⟨26,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨44,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨27,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨50,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨25,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨33,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨50,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨55,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨25,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨75,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨33,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨15,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨16,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨38,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨25,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨7,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨20,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨9,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨28,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨50,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨14,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨60,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨29,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨18,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨44,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨36,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨21,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨19,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨15,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨16,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨32,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨26,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨21,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨20,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨1,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨2,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨9,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨24,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨32,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨19,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨34,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨14,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨5,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨30,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨66,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨8,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨38,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨10,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨82,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨12,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨21,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨11,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨5,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨13,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨32,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨8,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨3,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨4,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨82,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨6,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨15,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨16,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨40,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨36,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨26,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨26,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨63,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨28,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨24,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨7,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨68,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨5,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨37,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨36,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨8,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨36,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨10,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨51,23,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨12,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨5,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨18,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨34,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨8,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨48,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨10,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨22,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨12,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨7,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨17,13,by decide,by decide,by decide,by decide,h13⟩
  · exact ⟨9,13,by decide,by decide,by decide,by decide,h13⟩


def H1 : Prop := (r 13).Prime ∧ (r 23).Prime

def H2 : Prop :=
    ∀ n : ℕ, 198 < n → n%2=0 →
      ∃ (a b : ℕ) (S T : Finset ℕ) (e f : ℕ → ℕ),
        (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ T, q.Prime) ∧
        (∏ q ∈ S, q^(e q)*(q-1))=4*a ∧ (∏ q ∈ T, q^(f q)*(q-1))=24*b ∧
        (∏ q ∈ S, q^(e q+1))+(∏ q ∈ T, q^(f q+1))=n ∧
        (2*(a+b)+1).Prime ∧ (r (2*(a+b)+1)).Prime

def H3 : Prop :=
    ∀ n : ℕ, 198 < n → n%2=1 →
      ∃ (a b : ℕ) (S T : Finset ℕ) (e f : ℕ → ℕ),
        (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ T, q.Prime) ∧
        (∏ q ∈ S, q^(e q)*(q-1))=4*a ∧ (∏ q ∈ T, q^(f q)*(q-1))=24*b ∧
        (∏ q ∈ S, q^(e q+1))+(∏ q ∈ T, q^(f q+1))=n ∧
        (2*(a+b)+1).Prime ∧ (r (2*(a+b)+1)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236417.main := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n ≤ 198
  · exact finite_range h1.1 h1.2 n hn hsmall
  have hbig : 198 < n := by omega
  have hhigh : ∃ k p : ℕ, 0 < k ∧ k < n ∧
      12*p=6*Nat.totient k+Nat.totient (n-k)+12 ∧ p.Prime ∧ (r p).Prime ∧
      4 ∣ Nat.totient k ∧ 24 ∣ Nat.totient (n-k) := by
    apply (high_equiv n).mpr
    by_cases h : n%2=0
    · exact h2 n hbig h
    · exact h3 n hbig (by omega)
  obtain ⟨k,p,hk,hkn,he,hp,hr,_,_⟩ := hhigh
  exact ⟨k,p,hk,hkn,he,hp,hr⟩

end OMA.R_oeis_a236417_R1
