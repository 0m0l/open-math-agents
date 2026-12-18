import OMAStatements.S_mo_303516
import Mathlib

/- Constructive tests for Zhi-Wei Sun's totient congruence. The common-divisor
and square-divisor constructions of Gerhard Paseman in the original discussion
are instances of the divisor test below. -/

namespace OMA.R_mo_303516_R1

private def Solved (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (m + n) ∣ m.totient * n.totient

private theorem shifted {m k : ℕ} (large : m < k * m.totient)
    (h : k ∣ (k * m.totient - m).totient) : Solved m := by
  refine ⟨k * m.totient - m, Nat.sub_pos_of_lt large, ?_⟩
  rw [Nat.add_sub_of_le large.le]
  exact dvd_trans (dvd_of_eq (mul_comm k m.totient)) (Nat.mul_dvd_mul_left _ h)

private theorem parity {m : ℕ} (h : m + 2 < 2 * m.totient) : Solved m := by
  apply shifted (k := 2) (by omega)
  exact (Nat.totient_even (by omega : 2 < 2 * m.totient - m)).two_dvd

private theorem forced_divisor {m d : ℕ} (hd : d ∣ m)
    (compat : d ∣ d.totient * m.totient) (large : m < d.totient * m.totient) :
    Solved m := by
  apply shifted large
  exact Nat.totient_dvd_of_dvd (Nat.dvd_sub compat hd)

private theorem prime_of_sum {m p : ℕ} (hp : p.Prime) (dv : p ∣ m + m.totient)
    (large : m < (p-1) * m.totient) : Solved m := by
  apply shifted large
  have raw := Nat.dvd_sub (dvd_mul_right p m.totient) dv
  have eq : (p-1) * m.totient - m = p * m.totient - (m + m.totient) := by
    rw [Nat.sub_mul, one_mul]
    omega
  rw [eq, ← Nat.totient_prime hp]
  exact Nat.totient_dvd_of_dvd raw

private theorem prime_of_double_sum {m k : ℕ} (hp : (2*k+1).Prime)
    (dv : 2*k+1 ∣ 2*m + m.totient) (large : m < k * m.totient) : Solved m := by
  let n := k * m.totient - m
  have hn : n + m = k * m.totient := Nat.sub_add_cancel large.le
  have eq : 2*n + (2*m + m.totient) = (2*k+1)*m.totient := by
    calc
      _ = 2*(n+m) + m.totient := by ring
      _ = _ := by rw [hn]; ring
  have both : 2*k+1 ∣ 2*n + (2*m + m.totient) := eq ▸ dvd_mul_right _ _
  have dn : 2*k+1 ∣ n := by
    rcases hp.dvd_mul.mp ((Nat.dvd_add_left dv).mp both) with two | done
    · have bound := Nat.le_of_dvd (by decide : 0 < 2) two
      have lo := hp.two_le
      omega
    · exact done
  apply shifted large
  have phi := Nat.totient_dvd_of_dvd dn
  rw [Nat.totient_prime hp, Nat.add_sub_cancel] at phi
  exact dvd_trans (dvd_mul_left k 2) phi

private theorem prime_witness {m p : ℕ} (hp : p.Prime) :
    (m + p) ∣ m.totient * p.totient ↔ (m + p) ∣ m.totient * (m + 1) := by
  rw [Nat.totient_prime hp]
  have sum : m.totient * (p - 1) + m.totient * (m + 1) = (m + p) * m.totient := by
    have hp' := hp.one_le
    calc
      _ = m.totient * ((p - 1) + (m + 1)) := (Nat.mul_add ..).symm
      _ = (m + p) * m.totient := by rw [show p - 1 + (m + 1) = m + p by omega, mul_comm]
  have hsum : (m + p) ∣ m.totient * (p - 1) + m.totient * (m + 1) :=
    sum ▸ dvd_mul_right _ _
  constructor <;> intro h
  · exact (Nat.dvd_add_right h).mp hsum
  · exact (Nat.dvd_add_left h).mp hsum

private theorem small {m : ℕ} (hm : 6 < m) (h : m ≤ 42) : Solved m := by
  let w : Array ℕ := #[0,0,0,0,0,0,0,5,8,3,14,9,20,11,10,9,16,7,18,5,12,3,38,21,8,15,58,9,20,11,18,14,32,7,14,13,12,35,22,9,24,7,46]
  have checked : ∀ i : Fin 43, 6 < i.val → 0 < w[i.val]! ∧
      (i.val + w[i.val]!) ∣ i.val.totient * (w[i.val]!).totient := by
    dsimp only [w]
    decide +kernel
  exact ⟨w[m]!, checked ⟨m, by omega⟩ hm⟩

private theorem few_primes {m : ℕ} (hm : 30 < m) (ho : Odd m)
    (hcard : m.primeFactors.card ≤ 2) : m + 2 < 2 * m.totient := by
  have factor := Nat.totient_eq_mul_prod_factors m
  have low {p : ℕ} (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have htwo := (Nat.prime_of_mem_primeFactors hp).two_le
    have nottwo : p ≠ 2 := by
      rintro rfl
      exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have invbound {a p : ℕ} (ha : 0 < a) (hap : a ≤ p) :
      (p : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
    exact (inv_le_inv₀ (by exact_mod_cast lt_of_lt_of_le ha hap) (by exact_mod_cast ha)).mpr
      (by exact_mod_cast hap)
  have pair {p q : ℕ} (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hlt : p < q) :
      (8 : ℚ)/15 ≤ (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) := by
    have p3 := low hp
    have q5 : 5 ≤ q := by
      have hq4 : q ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors hq)
      omega
    have hp' : (2 : ℚ)/3 ≤ 1 - (p : ℚ)⁻¹ := by linarith [invbound (by decide : 0 < 3) p3]
    have hq' : (4 : ℚ)/5 ≤ 1 - (q : ℚ)⁻¹ := by linarith [invbound (by decide : 0 < 5) q5]
    have bound := mul_le_mul hp' hq' (by norm_num : (0 : ℚ) ≤ 4/5) (by linarith)
    norm_num at bound ⊢
    exact bound
  have lb : (8 : ℚ)/15 ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
    by_cases hz : m.primeFactors.card = 0
    · rw [Finset.card_eq_zero.mp hz]; norm_num
    by_cases hs : m.primeFactors.card = 1
    · obtain ⟨p, h⟩ := Finset.card_eq_one.mp hs
      have hp := low (p := p) (by simp [h])
      rw [h]; simp only [Finset.prod_singleton]
      linarith [invbound (by decide : 0 < 3) hp]
    obtain ⟨p,q,ne,h⟩ := Finset.card_eq_two.mp (show m.primeFactors.card = 2 by omega)
    have hp : p ∈ m.primeFactors := by simp [h]
    have hq : q ∈ m.primeFactors := by simp [h]
    rw [h, Finset.prod_pair ne]
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact pair hp hq lt
    · rw [mul_comm]; exact pair hq hp gt
  have scaled := mul_le_mul_of_nonneg_left lb (by positivity : (0 : ℚ) ≤ m)
  rw [← factor] at scaled
  have base : 8 * m ≤ 15 * m.totient := by
    exact_mod_cast (show (8 : ℚ) * m ≤ 15 * m.totient by linarith)
  omega

private theorem four_of_two_odd_primes {n : ℕ}
    (many : 2 ≤ (n.primeFactors.erase 2).card) : 4 ∣ n.totient := by
  obtain ⟨p, hp', q, hq', ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨p2, hp⟩ := Finset.mem_erase.mp hp'
  obtain ⟨q2, hq⟩ := Finset.mem_erase.mp hq'
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have dp := Nat.dvd_of_mem_primeFactors hp
  have dq := Nat.dvd_of_mem_primeFactors hq
  have cp := (Nat.coprime_primes pp pq).mpr ne
  have dv := Nat.totient_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd dp dq)
  rw [Nat.totient_mul cp] at dv
  have evp := (Nat.totient_even (by have := pp.two_le; omega : 2 < p)).two_dvd
  have evq := (Nat.totient_even (by have := pq.two_le; omega : 2 < q)).two_dvd
  exact dvd_trans (Nat.mul_dvd_mul evp evq) dv

/-- Odd residual inputs have at least three distinct prime factors. -/
def H1 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card → 2 * m.totient ≤ m + 2 →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1) * m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (m < 4 * m.totient → ((4 * m.totient - m).primeFactors.erase 2).card ≤ 1) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

/-- Even residual inputs after the divisor and finite prime-witness tests. -/
def H2 : Prop := ∀ m : ℕ, 42 < m → Even m →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1) * m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (m < 4 * m.totient → ((4 * m.totient - m).primeFactors.erase 2).card ≤ 1) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

theorem main : H1 → H2 → type_of% @OMA.S_mo_303516.main := by
  intro odd_case even_case m hm
  change Solved m
  by_cases small_m : m ≤ 42
  · exact small hm small_m
  by_cases hPar : m + 2 < 2 * m.totient
  · exact parity hPar
  by_cases big : ∃ p ∈ (m + m.totient).primeFactors, m < (p-1) * m.totient
  · obtain ⟨p, mem, large⟩ := big
    exact prime_of_sum (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem) large
  push_neg at big
  by_cases second : ∃ k : ℕ, (2*k+1).Prime ∧ 2*k+1 ∣ 2*m+m.totient ∧ m < k*m.totient
  · obtain ⟨k, prime, dvd, large⟩ := second
    exact prime_of_double_sum prime dvd large
  push_neg at second
  by_cases hd : ∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m
  · by_cases hs : ∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime
    · by_cases h4 : m < 4 * m.totient ∧ 4 ∣ (4 * m.totient - m).totient
      · exact shifted h4.1 h4.2
      have restr (lt : m < 4 * m.totient) :
          ((4 * m.totient - m).primeFactors.erase 2).card ≤ 1 := by
        by_contra! two
        exact h4 ⟨lt, four_of_two_odd_primes two⟩
      have h : ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient := by
        rcases Nat.even_or_odd m with he | ho
        · exact even_case m (by omega) he big second restr hd hs
        · by_cases many : 3 ≤ m.primeFactors.card
          · exact odd_case m (by omega) ho many (by omega) big second restr hd hs
          · exact (hPar (few_primes (by omega) ho (by omega))).elim
      obtain ⟨n, hn, _, w⟩ := h
      exact ⟨n, hn, w⟩
    · push_neg at hs
      obtain ⟨s, sd, lt, prime⟩ := hs
      refine ⟨s-m, Nat.sub_pos_of_lt lt, (prime_witness prime).mpr ?_⟩
      simpa [Nat.add_sub_of_le lt.le] using sd
  · push_neg at hd
    obtain ⟨d, dm, compat, lt⟩ := hd
    exact forced_divisor dm compat lt

end OMA.R_mo_303516_R1
