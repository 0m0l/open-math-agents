import OMAReductions.R_oeis_a064591_R1_H2_R1_H3_R1
import Mathlib

/-!
# A064591 outside the multiples of four

Source https://oeis.org/A064591, Michel Lagneau's conjecture (2015).
Builds on @divmxnd0x #5498, @anmolspace #7052, @csjune #111389 and
@TheBeems #285817. The inclusion-exclusion identity is @csjune's.

Write N for the nonunitary sum and U for the complementary divisor sum.
Remove the largest repeated prime power p^e from a candidate n, leaving m.
Multiplying the divisor sum equation by p-1 gives
  p^e (m + U(m) - p(m - N(m))) = N(m) + p U(m).
Here 0 < N(m) < m. Thus p must divide N(m), and for each such prime
there is at most one possible power. This gives a finite test at fixed m.
The odd arm is a square. In the twice-odd arm the odd part has exactly
one prime with odd exponent, and that prime and exponent are 1 modulo 4.
Excluding every remaining cofactor in H4 is open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1

open Finset ArithmeticFunction OMA.S_oeis_a064591

private theorem unitary_split {p e m : ℕ} (hp : p.Prime) (he : 0 < e)
    (hm : 0 < m) (cp : p.Coprime m) :
    (∏ q ∈ (p^e*m).primeFactors, (q ^ (p^e*m).factorization q + 1)) =
    (p^e+1) * ∏ q ∈ m.primeFactors, (q ^ m.factorization q + 1) := by
  have nd := hp.coprime_iff_not_dvd.mp cp
  have np : p ∉ m.primeFactors := fun h => nd (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
    Nat.primeFactors_prime_pow he.ne' hp, singleton_union, prod_insert np,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne', hp.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  congr 1
  apply prod_congr rfl
  intro q hq
  have ne : p ≠ q := by rintro rfl; contradiction
  rw [Finsupp.single_eq_of_ne ne.symm, zero_add]

private theorem positive_remainder {q m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hs : q*q ∣ m) : 0 < nonunitarySigma m := by
  have hmem : q ∈ m.divisors.filter (fun d => 1 < Nat.gcd d (m/d)) := by
    obtain ⟨k,hk⟩ := hs
    have eq : m = q*(q*k) := by rw [hk]; ring
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q*k,eq⟩,hm.ne'⟩,?_⟩
    rw [eq,Nat.mul_div_cancel_left _ hq.pos,Nat.gcd_eq_left (dvd_mul_right _ _)]
    exact hq.one_lt
  exact hq.pos.trans_le (single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hmem)

private theorem unitary_eight {n : ℕ} (hn : ¬ 4 ∣ n)
    (hc : 3 ≤ (n.primeFactors.filter (fun p => p*p ∣ n)).card) :
    8 ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  have h : 2^S.card ∣ ∏ p ∈ S, (p ^ n.factorization p + 1) := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨hd,hp⟩ := mem_filter.mp h
    have ho := (Nat.prime_of_mem_primeFactors hd).odd_of_ne_two (by rintro rfl; exact hn hp)
    exact even_iff_two_dvd.mp (ho.pow.add_odd odd_one)
  exact dvd_trans (show 2^3 ∣ 2^S.card from pow_dvd_pow 2 hc)
    (dvd_trans h (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))

private theorem square_mod {n : ℕ} (hs : IsSquare n) (ho : Odd n) : n % 8 = 1 := by
  obtain ⟨x, rfl⟩ := hs
  have hx : x % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ x := by omega
    exact ho.not_two_dvd_nat (dvd_mul_of_dvd_left hd _)
  rw [Nat.mul_mod]
  have hcases : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
  rcases hcases with h|h|h|h <;> rw [h]

/-- The unitary divisors choose a whole prime power or none. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
    nonunitarySigma n + (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = sigma 1 n

/-- Euler form from the exact two-adic valuation of the divisor sum. -/
def H2 : Prop := ∀ m : ℕ, Odd m → sigma 1 m % 4 = 2 →
    ∃ p ∈ m.primeFactors, p % 4 = 1 ∧ m.factorization p % 4 = 1 ∧
      ∀ q ∈ m.primeFactors, q ≠ p → Even (m.factorization q)

/-- The equation is linear in the removed prime power. -/
def H3 : Prop := ∀ p e m N U : ℕ, p.Prime → 2 ≤ e → 0 < m → 0 < U → 0 < N →
    sigma 1 (p^e) * (N+U) = p^e*m + (p^e+1)*U →
    N < m ∧ p ∣ N ∧ p*(m-N) < m+U ∧ p^e * (m+U-p*(m-N)) = N+p*U

/-- Test prime divisors of N(m) larger than every repeated prime of m. -/
def H4 : Prop := ∀ m p e : ℕ, 0 < m → p.Prime → Odd p → 2 ≤ e → p.Coprime m →
    (∀ q ∈ m.primeFactors, q*q ∣ m → q < p) →
    let N := nonunitarySigma m
    let U := ∏ q ∈ m.primeFactors, (q ^ m.factorization q + 1)
    let n := p^e*m
    0 < N → N < m → p ∣ N → p*(m-N) < m+U →
    ((Odd n ∧ IsSquare n ∧ sigma 1 n % 8 = 1) ∨
      (n % 4 = 2 ∧ 18 ∣ n ∧ ∃ r ∈ (n/2).primeFactors,
        r % 4 = 1 ∧ (n/2).factorization r % 4 = 1 ∧
        ∀ q ∈ (n/2).primeFactors, q ≠ r → Even ((n/2).factorization q))) →
    p^e * (m+U-p*(m-N)) ≠ N+p*U

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064591_R1_H2_R1_H3_R1.H2 := by
  intro unitary shape force rest n hn
  dsimp only
  intro hc hpar _ _ hfour heighteen _ h
  have heq : nonunitarySigma n = n := by
    have hi := OMA.R_oeis_a064591_R1_H2_R1.inclusion_formula hn
    dsimp only at hi
    exact_mod_cast hi.trans h
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  have ne : S.Nonempty := card_pos.mp (show 0 < S.card by change 3 ≤ S.card at hc; omega)
  let p := S.max' ne
  have hpS : p ∈ S := S.max'_mem ne
  obtain ⟨hpf,hps⟩ := mem_filter.mp hpS
  have hp := Nat.prime_of_mem_primeFactors hpf
  have hpo : Odd p := hp.odd_of_ne_two (by intro h; rw [h] at hps; exact hfour hps)
  let e := n.factorization p
  let m := n / p^e
  have he : 2 ≤ e := (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa [sq] using hps)
  have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
  have cp : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have split : p^e*m = n := Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hmax : ∀ q ∈ m.primeFactors, q*q ∣ m → q < p := by
    intro q hq hq2
    have hqn : q*q ∣ n := split ▸ dvd_mul_of_dvd_right hq2 (p^e)
    have hqS : q ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (dvd_mul_right q q) hqn, hn.ne'⟩,hqn⟩
    apply lt_of_le_of_ne (le_max' S q hqS)
    intro eq
    change q = p at eq
    exact hp.coprime_iff_not_dvd.mp cp (eq ▸ Nat.dvd_of_mem_primeFactors hq)
  let N := nonunitarySigma m
  let U := ∏ q ∈ m.primeFactors, (q ^ m.factorization q + 1)
  have hN : 0 < N := by
    have hex : ∃ q ∈ S, q ≠ p := by
      by_contra! h
      have sub : S ⊆ {p} := fun q hq => mem_singleton.mpr (h q hq)
      have hh := card_le_card sub
      rw [card_singleton] at hh
      exact (by change 3 ≤ S.card at hc; omega)
    obtain ⟨q,hq,neq⟩ := hex
    obtain ⟨hqf,hq2⟩ := mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors hqf
    have cop := (Nat.coprime_primes prime hp).mpr neq
    rw [← split] at hq2
    apply positive_remainder prime hm
    rw [← sq]
    exact (cop.pow 2 e).dvd_of_dvd_mul_left
      (by simpa [sq] using hq2)
  have hU : 0 < U := prod_pos fun _ _ => Nat.succ_pos _
  have hnSigma := unitary n hn
  rw [heq] at hnSigma
  have congr8 : sigma 1 n % 8 = n % 8 := by
    obtain ⟨t,ht⟩ := unitary_eight hfour hc
    rw [ht] at hnSigma
    omega
  have sig : sigma 1 (p^e) * (N+U) = p^e*m + (p^e+1)*U := by
    have sigm : N+U = sigma 1 m := unitary m hm
    rw [sigm, ← isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left e)]
    rw [← split, unitary_split hp (by omega : 0 < e) hm cp] at hnSigma
    exact hnSigma.symm
  obtain ⟨hlt,hdvd,hbd,hforced⟩ := force p e m N U hp he hm hU hN sig
  apply rest m p e hm hp hpo he cp hmax hN hlt hdvd hbd _ hforced
  rw [split]
  rcases Nat.even_or_odd n with hev|hod
  · have hn2 : n % 4 = 2 := by have : 2 ∣ n := even_iff_two_dvd.mp hev; omega
    have ho : Odd (n/2) := Nat.odd_iff.mpr (by omega)
    have hs : sigma 1 n = 3 * sigma 1 (n/2) := by
      have hs2 : sigma 1 2 = 3 := by simp [sigma_one_apply,Nat.prime_two.divisors]
      have eq := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (Nat.coprime_two_left.mpr ho)
      rw [show 2*(n/2) = n by omega,hs2] at eq
      exact eq
    exact Or.inr ⟨hn2,heighteen hev,shape (n/2) ho (by omega)⟩
  · have sqr := hpar.resolve_left (Nat.not_even_iff_odd.mpr hod)
    exact Or.inl ⟨hod,sqr,congr8.trans (square_mod sqr hod)⟩

end OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1
