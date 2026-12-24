import OMAReductions.R_mo_303516_R1

/-!
# Two simultaneous square constraints on the odd totient problem
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Write F = φ(m). When m < 4F, the two divisor tests on m+F and 2m+F,
together with the failure of the shifts 4F−m and 8F−m, imply
m+F = (3^a)² and m+F/2 = (5^b 7^c)². In particular m is 1 modulo
8 and coprime to 3. The factors of 4F−m and (8F−m)/9 are also tightly
constrained. Every prime factor is 17 or 23 modulo 24, and a telescoping
product proves that there are at least 7865 distinct ones. The other range m ≥ 4F is retained.
-/

namespace OMA.R_mo_303516_R1_H1_R1

/-- Simultaneous powers forced by the failure of the divisor tests. -/
def H1 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    2*m.totient ≤ m+2 → m < 4*m.totient →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    ((4*m.totient-m).primeFactors.erase 2).card ≤ 1 →
    ¬ 8 ∣ (8*m.totient-m).totient →
    ¬ 3 ∣ m ∧ m % 8 = 1 ∧
    ∃ a b c q r i j : ℕ, m+m.totient = (3^a)^2 ∧
      m+m.totient/2 = (5^b*7^c)^2 ∧
      q.Prime ∧ q%8 = 7 ∧ 4*m.totient-m = q^i ∧
      r.Prime ∧ r%8 = 7 ∧ 8*m.totient-m = 9*r^j

/-- The residual inputs with m < 4φ(m). -/
def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 7865 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, p%24 = 17 ∨ p%24 = 23) →
    2*m.totient ≤ m+2 → m < 4*m.totient → ¬ 3 ∣ m → m % 8 = 1 →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∀ a b c q r i j : ℕ, m+m.totient = (3^a)^2 →
      m+m.totient/2 = (5^b*7^c)^2 →
      q.Prime → q%8 = 7 → 4*m.totient-m = q^i →
      r.Prime → r%8 = 7 → 8*m.totient-m = 9*r^j →
      ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

/-- The range in which the first prime divisor test allows primes beyond 3. -/
def H3 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    4*m.totient ≤ m →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

/-- The simultaneous squares force two residue classes and a large support. -/
def H4 : Prop := ∀ m : ℕ, 42 < m → Odd m → ¬ 3 ∣ m → m%8 = 1 →
    2*m.totient ≤ m+2 → ∀ a z : ℕ, m+m.totient = (3^a)^2 →
    m+m.totient/2 = z^2 →
    7865 ≤ m.primeFactors.card ∧ (∀ p ∈ m.primeFactors, p%24 = 17 ∨ p%24 = 23)

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_303516_R1.H1 := by
  intro classify small large support m hm ho many half first second four common test
  by_cases lt : m < 4*m.totient
  · by_cases eight : 8 ∣ (8*m.totient-m).totient
    · let n := 8*m.totient-m
      have eq : m+n = 8*m.totient := by dsimp [n]; omega
      have dv : m+n ∣ m.totient*n.totient := by
        rw [eq, mul_comm 8]
        exact Nat.mul_dvd_mul_left _ eight
      refine ⟨n, by omega, ?_, dv⟩
      intro hp
      have raw := (OMA.R_mo_303516_R1.prime_witness hp).mp dv
      exact test (m+n) raw (by omega) (by simpa using hp)
    obtain ⟨n3, mod8, a, b, c, q, r, i, j, sq, sq', pq, rq, eq, pr, rr, er⟩ :=
      classify m hm ho many half lt first second (four lt) eight
    obtain ⟨size, res⟩ := support m hm ho n3 mod8 half a (5^b*7^c) sq sq'
    exact small m hm ho size res half lt n3 mod8 common test a b c q r i j
      sq sq' pq rq eq pr rr er
  · exact large m hm ho many (by omega) first second common test

end OMA.R_mo_303516_R1_H1_R1
