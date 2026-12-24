import OMAReductions.R_oeis_a248029_R1_H1_R1
import Mathlib

-- Reduction oeis-a248029.R1.H1.R1.H1.R2 of step oeis-a248029.R1.H1.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a248029_R1_H1_R1_H1_R2


/-!
Write n = b u and σ(n) = c d. If u < d ≤ 2u, the proposed witness
is m = b(d-u). Euler's product formula makes its divisibility test
local at the distinct primes of b, without any multiplicity test.
A unitary prime power b gives a particularly simple sufficient
condition involving only the proper divisor sum of its cofactor.
-/

open Finset ArithmeticFunction

/-- Euler cancellation. All primes of s are automatic, and each
remaining prime may be supplied by c or by one factor q-1. -/
lemma local_test {b s c : ℕ} (hb : 0 < b) (hs : 0 < s) (hc : 0 < c) :
    b ∣ (b*s).totient * c ↔ ∀ p ∈ b.primeFactors,
      p ∣ s ∨ p ∣ c ∨ ∃ q ∈ (b*s).primeFactors, p ∣ q-1 := by
  let R := ∏ p ∈ (b*s).primeFactors, p
  let T := ∏ p ∈ (b*s).primeFactors, (p-1)
  have hR : 0 < R := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hT : 0 < T := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have he : (b*s).totient*c*R = b*(s*(c*T)) := by
    calc
      _ = ((b*s).totient*R)*c := by ring
      _ = (b*s*T)*c := by rw [show (b*s).totient * R = b*s*T from
        Nat.totient_mul_prod_primeFactors _]
      _ = _ := by ring
  have hn : s*(c*T) ≠ 0 := by positivity
  rw [← Nat.mul_dvd_mul_iff_right hR, he, Nat.mul_dvd_mul_iff_left hb]
  unfold R
  rw [Nat.prod_primeFactors_dvd_iff hn]
  have hd (p : ℕ) (hp : p.Prime) :
      p ∣ s*(c*T) ↔ p ∣ s ∨ p ∣ c ∨ ∃ q ∈ (b*s).primeFactors, p ∣ q-1 := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact or_congr Iff.rfl (or_congr Iff.rfl
      ((Nat.prime_iff.mp hp).dvd_finsetProd_iff fun q => q-1))
  constructor
  · intro h p hp
    have hmem : p ∈ (b*s).primeFactors := by
      rw [Nat.primeFactors_mul hb.ne' hs.ne']
      exact mem_union_left _ hp
    exact (hd p (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mem_primeFactors (h hmem))
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    apply hpr.mem_primeFactors _ hn
    rw [Nat.primeFactors_mul hb.ne' hs.ne'] at hp
    rcases mem_union.mp hp with hpb | hps
    · exact (hd p hpr).mpr (h p hpb)
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hps) _

lemma scaled_iff {n b u c d : ℕ} (hb : 0 < b) (hcd : 0 < c)
    (hen : n = b*u) (heσ : (∑ j ∈ n.divisors, j) = c*d) (hlo : u < d) :
    (b*(d-u)+n) ∣ (b*(d-u)).totient * (∑ j ∈ n.divisors, j) ↔
      ∀ p ∈ b.primeFactors, p ∣ d-u ∨ p ∣ c ∨
        ∃ q ∈ (b*(d-u)).primeFactors, p ∣ q-1 := by
  have hsum : b*(d-u)+n = b*d := by rw [hen, ← mul_add, Nat.sub_add_cancel hlo.le]
  rw [hsum, heσ, ← mul_assoc, Nat.mul_dvd_mul_iff_right (by omega : 0 < d),
    local_test hb (Nat.sub_pos_of_lt hlo) hcd]


lemma sigma_mul {b u : ℕ} (h : b.Coprime u) :
    (∑ j ∈ (b*u).divisors, j) =
      (∑ j ∈ b.divisors, j) * (∑ j ∈ u.divisors, j) := by
  simp only [← sigma_one_apply]
  exact isMultiplicative_sigma.map_mul_of_coprime h

lemma sigma_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ¬p ∣ ∑ j ∈ (p^a).divisors, j := by
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', pow_zero]
  have hd : p ∣ ∑ i ∈ range a, p^(i+1) :=
    dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)

lemma proper_pos {u : ℕ} (hu : 1 < u) : 0 < ∑ j ∈ u.properDivisors, j :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hu)

/-- For an entire prime power in n the test has only one prime to
supply. It depends on u and p but is independent of the exponent. -/
lemma unitary_iff {p a u : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hu : 1 < u) (hcop : p.Coprime u) :
    let s := ∑ j ∈ u.properDivisors, j
    (p^a*s + p^a*u) ∣ (p^a*s).totient * (∑ j ∈ (p^a*u).divisors, j) ↔
      p ∣ s ∨ ∃ q ∈ s.primeFactors, p ∣ q-1 := by
  intro s
  have hs : 0 < s := proper_pos hu
  have hb : 0 < p^a := pow_pos hp.pos _
  have hc : 0 < ∑ j ∈ (p^a).divisors, j := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hσ : (∑ j ∈ u.divisors, j) = s+u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [sigma_mul (hcop.pow_left a), hσ, ← mul_add, ← mul_assoc,
    Nat.mul_dvd_mul_iff_right (by omega : 0 < s+u), local_test hb hs hc,
    Nat.primeFactors_mul hb.ne' hs.ne', Nat.primeFactors_prime_pow ha.ne' hp]
  have hprev : ¬p ∣ p-1 := fun h => by
    exact (Nat.sub_lt hp.pos one_pos).not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h)
  simp [sigma_prime_power hp a, hprev]


lemma scaled_witness {n b u c d : ℕ} (hn : 0 < n)
    (hen : n = b*u) (heσ : (∑ j ∈ n.divisors, j) = c*d)
    (hlo : u < d) (hhi : d ≤ 2*u)
    (h : ∀ p ∈ b.primeFactors, p ∣ d-u ∨ p ∣ c ∨
        ∃ q ∈ (b*(d-u)).primeFactors, p ∣ q-1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ m.totient * (∑ j ∈ n.divisors, j) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hen; omega)
  have hc : 0 < c := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heσ
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at heσ
    omega
  exact ⟨b*(d-u), Nat.mul_pos hb (Nat.sub_pos_of_lt hlo), hen ▸
    (Nat.mul_le_mul_left b (by omega : d-u ≤ u)), (scaled_iff hb hc hen heσ hlo).mpr h⟩

/-- In the absence of a solution, each nonabundant cofactor obtained
by removing an entire prime power has a constrained proper sum. -/
lemma residual {n : ℕ} (hne : ¬(∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ m.totient * (∑ j ∈ n.divisors, j))) :
    ∀ p a u : ℕ, p.Prime → 0 < a → n = p^a*u → p.Coprime u → 1 < u →
      (∑ j ∈ u.divisors, j) ≤ 2*u →
      let s := ∑ j ∈ u.properDivisors, j
      ¬p ∣ s ∧ ∀ q ∈ s.primeFactors, ¬p ∣ q-1 := by
  intro p a u hp ha he hcop hu hbound s
  have hs : 0 < s := proper_pos hu
  have hle : s ≤ u := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hbound
    unfold s
    omega
  have hfail : ¬(p ∣ s ∨ ∃ q ∈ s.primeFactors, p ∣ q-1) := by
    intro hok
    apply hne
    rw [he]
    exact ⟨p^a*s, Nat.mul_pos (pow_pos hp.pos _) hs, Nat.mul_le_mul_left _ hle,
      (unitary_iff hp ha hu hcop).mpr hok⟩
  exact ⟨fun h => hfail (.inl h), fun q hq h => hfail (.inr ⟨q, hq, h⟩)⟩

/-- When σ(n) is coprime to n, no part of its unused factor c can
help cover a prime of b. This form omits c from the local tests. -/
lemma coprime_scaled_iff {n b u c d : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hen : n = b*u) (heσ : (∑ j ∈ n.divisors, j) = c*d) (hlo : u < d)
    (hcop : n.Coprime (∑ j ∈ n.divisors, j)) :
    (b*(d-u)+n) ∣ (b*(d-u)).totient * (∑ j ∈ n.divisors, j) ↔
      ∀ p ∈ b.primeFactors, p ∣ d-u ∨ ∃ q ∈ (b*(d-u)).primeFactors, p ∣ q-1 := by
  rw [scaled_iff hb hc hen heσ hlo]
  constructor
  · intro h p hp
    rcases h p hp with h₁ | h₂ | h₃
    · exact .inl h₁
    · have hn : p ∣ n := hen.symm ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) u
      have hsum : p ∣ ∑ j ∈ n.divisors, j := heσ.symm ▸ dvd_mul_of_dvd_left h₂ d
      exact (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
        hn hsum hcop).elim
    · exact .inr h₃
  · intro h p hp
    exact (h p hp).imp id Or.inr


lemma sigma_fixed : (∑ j ∈ Nat.divisors 60025, j) = 86831 := by
  rw [show (60025:ℕ) = 5^2*7^4 by decide, sigma_mul (by decide),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
  norm_num [sum_range_succ]

/-- The factor 13 of the proper sum supplies 3 via 13-1. -/
lemma family_witness (a : ℕ) (ha : 0 < a) :
    let n := 3^a * 60025
    let m := 3^a * 26806
    0 < m ∧ m ≤ n ∧ (m+n) ∣ m.totient * (∑ j ∈ n.divisors, j) := by
  have h := sigma_fixed
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have hs : (∑ j ∈ Nat.properDivisors 60025, j) = 26806 := by
    apply Nat.add_right_cancel (m := 60025)
    exact h
  have he := unitary_iff (by decide : Nat.Prime 3) ha (by decide : 1 < 60025) (by decide)
  dsimp only at he
  rw [hs] at he
  refine ⟨by positivity, Nat.mul_le_mul_left _ (by decide), he.mpr (.inr ?_)⟩
  exact ⟨13, (show Nat.Prime 13 by decide).mem_primeFactors (by decide) (by decide), by decide⟩

lemma three_sum (e : ℕ) :
    2 * (∑ j ∈ (3^e : ℕ).divisors, j) + 1 = 3*3^e := by
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ, pow_succ]; omega

lemma three_residues (k : ℕ) :
    let x := (3:ℕ)^(2*k+2)
    9 ≤ x ∧ x % 4 = 1 ∧ (x % 5 = 1 ∨ x % 5 = 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*k.succ+2 = 2*k+2+2 by omega, pow_add]
    dsimp only at *
    omega


/-- Even exponents give abundant odd squares avoiding the entire
interval (n,2n] among divisors of twice their divisor sum. -/
lemma family_gap (k : ℕ) :
    let n := (3:ℕ)^(2*k+2)*60025
    let z := ∑ j ∈ n.divisors, j
    1 < n ∧ Odd n ∧ Odd z ∧ 2*n < z ∧
      ∀ d : ℕ, d ∣ 2*z → n < d → 2*n < d := by
  dsimp only
  rw [sigma_mul ((show Nat.Coprime 3 60025 by decide).pow_left _), sigma_fixed]
  have hr := three_residues k
  dsimp only at hr
  have he := three_sum (2*k+2)
  rw [Nat.odd_iff, Nat.odd_iff]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rintro d ⟨e, heq⟩ hd
  have hlt : e < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  interval_cases e <;> omega


lemma trivial_factor {n b t r : ℕ} (hn : 0 < n) (hs : n = r^2)
    (he : n = b*t) (hc : t.Coprime b) (ht : Squarefree t) : t = 1 := by
  have htpos : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
  have hdiv : t ∣ r^2 := by rw [← hs, he]; exact dvd_mul_left _ _
  obtain ⟨w, hw⟩ := (ht.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hdiv
  have hb : b = t*w^2 := by
    apply Nat.mul_right_cancel htpos
    rw [← he, hs, hw]
    ring
  exact Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) (by rw [hb]; exact dvd_mul_right _ _)

lemma odd_strip {n a u : ℕ} (ho : Odd n) (he : n = 2^a*u) : n = u := by
  by_cases h : a = 0
  · simpa [h] using he
  exact (ho.not_two_dvd_nat (he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) u)).elim


/-- This family meets all the restrictions of the assigned step,
including the prime-count bound and the squarefree deletion test. -/
lemma family_inputs (i : ℕ) :
    let n := (3:ℕ)^(2*i+2)*60025
    let z := ∑ d ∈ n.divisors, d
    1 < n ∧ Odd n ∧ Odd z ∧
    (∀ k t : ℕ, 2^k ∣ z → (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) ∧
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t →
      2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) →
      u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*z → n+2 < d → 2*n < d) := by
  intro n z
  obtain ⟨hn, ho, hz, hab, hgap⟩ := family_gap i
  change 1 < n at hn
  refine ⟨hn, ho, hz, ?_, ?_, ?_, ?_, fun d hd h => hgap d hd (lt_of_le_of_lt (Nat.le_add_right _ _) h)⟩
  · intro k t hk ht
    have hk0 : k = 0 := by
      by_contra h
      exact hz.not_two_dvd_nat ((dvd_pow_self 2 h).trans hk)
    have h3 : 3 ∈ n.primeFactors :=
      (show Nat.Prime 3 by decide).mem_primeFactors
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : 2*i+2 ≠ 0)) _) (by omega)
    have h5 : 5 ∈ n.primeFactors :=
      (show Nat.Prime 5 by decide).mem_primeFactors
        (dvd_mul_of_dvd_right (by decide : 5 ∣ (60025:ℕ)) _) (by omega)
    have hcard : 2 ≤ n.primeFactors.card := by
      have hs : ({3,5} : Finset ℕ) ⊆ n.primeFactors := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h3
        · exact h5
      simpa using card_le_card hs
    have ht0 : t = 0 := by have := ht 3 h3; omega
    subst k t
    omega
  · intro b t he hc _ hs
    have hn2 : n = (3^(i+1)*245)^2 := by
      unfold n
      rw [mul_pow, ← pow_mul, show (i+1)*2 = 2*i+2 by omega]
      rfl
    have ht := trivial_factor (by omega) hn2 he hc hs
    rw [ht, mul_one] at he
    rw [← he]
    exact hab
  · intro a u he _
    rw [← odd_strip ho he]
    exact hab
  · intro a u d he _ hd h
    rw [← odd_strip ho he] at hd h ⊢
    exact hgap d (dvd_mul_of_dvd_right hd _) (lt_of_le_of_lt (Nat.le_add_right _ _) h)


/-- Seek a scaled divisor in the coprime case using only primes
from the proposed witness itself to cover the scale. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let z := ∑ j ∈ n.divisors, j
    Odd z → 2*n < z → (∀ d : ℕ, d ∣ 2*z → n+2 < d → 2*n < d) →
    n.Coprime z →
    (∀ p a u : ℕ, p.Prime → 0 < a → n = p^a*u → p.Coprime u → 1 < u →
      (∑ j ∈ u.divisors, j) ≤ 2*u →
      let s := ∑ j ∈ u.properDivisors, j
      ¬p ∣ s ∧ ∀ q ∈ s.primeFactors, ¬p ∣ q-1) →
    ∃ b u c d : ℕ, n = b*u ∧ z = c*d ∧ u < d ∧ d ≤ 2*u ∧
      ∀ p ∈ b.primeFactors, p ∣ d-u ∨ ∃ q ∈ (b*(d-u)).primeFactors, p ∣ q-1

/-- When n and its sum share primes, only primes of the scale
absent from both the difference and the unused quotient need q. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let z := ∑ j ∈ n.divisors, j
    Odd z → 2*n < z → (∀ d : ℕ, d ∣ 2*z → n+2 < d → 2*n < d) →
    ¬n.Coprime z →
    (∀ p a u : ℕ, p.Prime → 0 < a → n = p^a*u → p.Coprime u → 1 < u →
      (∑ j ∈ u.divisors, j) ≤ 2*u →
      let s := ∑ j ∈ u.properDivisors, j
      ¬p ∣ s ∧ ∀ q ∈ s.primeFactors, ¬p ∣ q-1) →
    ∃ b u c d : ℕ, n = b*u ∧ z = c*d ∧ u < d ∧ d ≤ 2*u ∧
      ∀ p ∈ b.primeFactors, ¬p ∣ c → ¬p ∣ d-u →
        ∃ q ∈ (b*(d-u)).primeFactors, p ∣ q-1

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1_H1_R1.H1 := by
  intro narrow broad n hn ho hz _ hcases
  have hgt : 2*n < (∑ j ∈ n.divisors, j) := hcases.2.1 0 n (by simp) ho
  by_contra hfail
  have hr := residual hfail
  apply hfail
  by_cases hc : n.Coprime (∑ j ∈ n.divisors, j)
  · obtain ⟨b,u,c,d,hb,hd,hlo,hhi,hp⟩ := narrow n hn ho hz hgt hcases.2.2.2 hc hr
    exact scaled_witness (by omega) hb hd hlo hhi fun p h => (hp p h).imp id Or.inr
  · obtain ⟨b,u,c,d,hb,hd,hlo,hhi,hp⟩ := broad n hn ho hz hgt hcases.2.2.2 hc hr
    apply scaled_witness (by omega) hb hd hlo hhi
    intro p h
    by_cases hs : p ∣ d-u
    · exact .inl hs
    by_cases hpc : p ∣ c
    · exact .inr (.inl hpc)
    exact .inr (.inr (hp p h hpc hs))

end OMA.R_oeis_a248029_R1_H1_R1_H1_R2
