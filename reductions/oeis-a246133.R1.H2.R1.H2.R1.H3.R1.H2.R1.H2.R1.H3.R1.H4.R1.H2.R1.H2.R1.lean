import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# A246133: no counterexample has a cofactor up to 133, or one with three small digits

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at
least two prime factors, under necessary conditions bundled per prime, where the cofactor
c of every prime factor q (n = q^v c) is larger than min(q, 61) and, for q ≥ 5, has
c / q > 16 or c % q > 16.

H1 is a statement about every prime q ≥ 5, with no bound on its size: if m > 1 is odd and
not divisible by q, with m / q^2 ≤ 12, m / q % q ≤ 16 and m % q ≤ 16, then q^3 does not
divide C(2m,m) - 2. Write m = q u + d0 and u = q d2 + d1 with d0 = m % q, d1 = m / q % q,
d2 = m / q^2. The exact identity C(2(M+d), M+d) ∏ (M + j) = C(2M,M) ∏ 2 (2M + 2j - 1)
(products over 1 ≤ j ≤ d), used for M = q u, d = d0 and for M = q d2, d = d1, together with
C(2 q x, q x) ≡ C(2x,x) modulo q^3, turns C(2m,m) ≡ 2 modulo q^3 into a congruence between
two explicit products. Modulo q it says that q divides C(2 d2, d2) C(2 d1, d1) C(2 d0, d0) - 2,
a fixed number for fixed digits. Only its prime factors can occur as q, and each of them is
a single check. The case d2 = 0 is the two-digit statement of the parent reduction again
(now with d1 ≤ 16), and d2 = d1 = 0 is a single digit.

H2 extends the single-digit statement of the grandparent reduction from a ≤ 61 to a ≤ 133:
for every odd a with 61 < a ≤ 133 and every prime q > 2a, q^3 does not divide C(2a,a) - 2.
For a fixed a this is a finite question about the fixed number C(2a,a) - 2.

H3 treats the cofactors up to 133 at the primes below them: for a ≤ 133 and q < a not dividing
a, C(2a,a) is not 2 modulo q^3 if q ≥ 5, and C(2a,a)(1 + 9a^3) is not 2 modulo 243 if q = 3.
A finite check.

H4 is the parent statement with a stronger hypothesis on the cofactor c of every prime
factor q of n: c > 133 (the parent has c > min(q, 61)), and if q ≥ 5 then c / q^2 > 12 or
c / q % q > 16 or c % q > 16. It stays open.

Why H1, H2, H3 and H4 give the parent: let q be a prime factor of n with cofactor c ≤ 133.
If c < q, then 61 < c by the parent's hypothesis, c is odd and a single digit in base q, the
parent's digit test says 2c < q and its test modulo q^3 says C(2c,c) ≡ 2, which H2 excludes.
If q < c and q ≥ 5, the test modulo q^3 contradicts H3. If q = 3 < c, then 9 divides n
because n = 3^v c ≥ 10^9 and c ≤ 133, so the parent's test modulo 243 holds, against H3.
So every cofactor is above 133. If q ≥ 5 and c / q^2 ≤ 12, c / q % q ≤ 16, c % q ≤ 16, then c is odd,
c > 1 because n is not a prime power, q does not divide c, the test modulo q^3 says
C(2c,c) ≡ 2, and H1 excludes that. Hence no counterexample n has a prime factor with a
cofactor c ≤ 133, or a prime factor q ≥ 5 with a cofactor d2 q^2 + d1 q + d0,
d2 ≤ 12, d1 ≤ 16, 1 ≤ d0 ≤ 16, however large q and its exponent are.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1

open Nat Finset

/-- Three small digits. For a prime `q ≥ 5` and an odd `m > 1` not divisible by `q`, with
`m / q ^ 2 ≤ 12`, `m / q % q ≤ 16` and `m % q ≤ 16`, the number `C(2m,m) - 2` is not divisible
by `q ^ 3`. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → 5 ≤ q → Odd m → 1 < m → ¬ q ∣ m → m / q ^ 2 ≤ 12 → m / q % q ≤ 16 →
    m % q ≤ 16 → ¬ centralBinom m ≡ 2 [MOD q ^ 3]

/-- Single digits. For every odd `a` with `61 < a ≤ 133` and every prime `q > 2 a`, the number
`C(2a,a) - 2` is not divisible by `q ^ 3`. -/
def H2 : Prop :=
  ∀ a q : ℕ, Odd a → 61 < a → a ≤ 133 → q.Prime → 2 * a < q → ¬ centralBinom a ≡ 2 [MOD q ^ 3]

/-- Small primes. For `a ≤ 133` and `q < a` not dividing `a`: if `q ≥ 5` then `C(2a,a) - 2` is not
divisible by `q ^ 3`, and if `q = 3` then `C(2a,a) (1 + 9 a ^ 3)` is not `2` modulo `243`. -/
def H3 : Prop :=
  ∀ a q : ℕ, a ≤ 133 → q < a → ¬ q ∣ a →
    (5 ≤ q → ¬ centralBinom a ≡ 2 [MOD q ^ 3]) ∧
    (q = 3 → ¬ centralBinom a * (1 + 9 * a ^ 3) ≡ 2 [MOD 243])

/-- Tail. The parent statement with a stronger hypothesis in the third line: for every prime
factor `q` of `n` the cofactor `c = n / q ^ v` is larger than `133`, and if `q ≥ 5` then
`c / q ^ 2 > 12` or `c / q % q > 16` or `c % q > 16`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
  (∀ q : ℕ, q.Prime → q ∣ n → let c := n / q ^ n.factorization q
   133 < c ∧ (5 ≤ q → 12 < c / q ^ 2 ∨ 16 < c / q % q ∨ 16 < c % q)) →
  (∀ p : ℕ, p.Prime → p ∣ n →
  let m := n / p ^ n.factorization p
  (∀ d ∈ digits p m, 2 * d < p) ∧ ((digits p m).map centralBinom).prod ≡ 2 [MOD p] ∧
  (5 ≤ p → centralBinom m ≡ 2 [MOD p ^ 3] ∧
   ((∏ i ∈ range (digits p m).length,
    let d := m / p ^ i % p; let Z := ZMod (p ^ 3); let q : Z := (m / p ^ (i + 1) : ℕ)
    let A : Z := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : Z)⁻¹
    let B : Z := 2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : Z)⁻¹ ^ 2 + ∑ j ∈ Ico 1 (d + 1), (j : Z)⁻¹ ^ 2
    (centralBinom d : Z) * (1 + 2 * p * q * A + (p : Z) ^ 2 * q ^ 2 * B)) = 2) ∧
   (∀ L : List (ℕ × ℕ), (∀ d ∈ L, 0 < d.1 ∧ 2 * d.1 < p ^ d.2) →
    m = L.foldr (fun d u => p ^ (d.2 + 2) * u + d.1) 0 →
    let D := L.map Prod.fst; 17 ≤ D.sum ∧ (D.map centralBinom).prod ≡ 2 [MOD p ^ 3] ∧ p ^ 3 + 2 ≤ 4 ^ D.sum)) ∧
  (7 ≤ p → 2 ≤ n.factorization p → let W := ZMod (p ^ 5)
   (centralBinom m : W) * (1 + 2 * (m : W) ^ 3 * p * ∑ k ∈ Ico 1 p, (k : W)⁻¹) = 2)) →
  (5 ∣ n → 2 ≤ n.factorization 5 → let m := n / 5 ^ n.factorization 5
  centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 3125] ∧ ¬ centralBinom m ≡ 2 [MOD 625]) →
  (3 ∣ n →
  let m := n / 3 ^ n.factorization 3; let L := (digits 3 m).length; let w := (digits 3 m).sum
  let a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
  let b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
  centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 27] ∧
  (2 ≤ n.factorization 3 → centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 243]) ∧
  Odd w ∧ 3 ∣ (w - 1) / 2 + a ∧ 3 ∣ ((w - 1) / 2 + a) / 3 + b + w + 2 * a) →
  (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ¬ centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
  (3 ∣ n ∧ ¬ centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2 [MOD 3 ^ (3 * n.factorization 3)])

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro family single smallq tail n big oddn h1 notpower cof bundle five three
  refine tail n big oddn h1 notpower ?_ bundle five three
  intro q hq hqn
  dsimp only
  have hcof := cof q hq hqn
  dsimp only at hcof
  refine ⟨?_, ?_⟩
  · by_contra small
    rw [not_lt] at small
    have hb := bundle q hq hqn
    dsimp only at hb
    obtain ⟨digitTest, -, cubeTest, -⟩ := hb
    set c := n / q ^ n.factorization q with hc
    have hn0 : n ≠ 0 := by omega
    have split : q ^ n.factorization q * c = n := Nat.ordProj_mul_ordCompl_eq_self n q
    have hqc : ¬ q ∣ c := Nat.not_dvd_ordCompl hq hn0
    have cq : c ≠ q := fun h => hqc ⟨1, by omega⟩
    rcases Nat.lt_or_ge c q with clt | cge
    · have c61 : 61 < c := by
        rcases min_lt_iff.mp hcof.1 with h' | h' <;> omega
      have codd : Odd c := oddn.of_dvd_nat (Dvd.intro_left _ split)
      have twoc : 2 * c < q := by
        apply digitTest c
        rw [Nat.digits_of_lt q c (by omega) clt]
        exact List.mem_singleton_self c
      exact single c q codd c61 small hq twoc (cubeTest (by omega)).1
    · obtain ⟨h5, h3⟩ := smallq c q small (by omega) hqc
      by_cases hq5 : 5 ≤ q
      · exact h5 hq5 (cubeTest hq5).1
      · have hq2 : q ≠ 2 := by
          intro h2
          rw [h2] at hqn
          exact (Nat.not_even_iff_odd.mpr oddn) (even_iff_two_dvd.mpr hqn)
        have hq3 : q = 3 := by
          have h2 := hq.two_le
          have h4 : q ≠ 4 := by
            intro h
            rw [h] at hq
            exact absurd hq (by norm_num)
          omega
        have e3 : c = n / 3 ^ n.factorization 3 := by rw [hc, hq3]
        have hv : 2 ≤ n.factorization 3 := by
          by_contra hv
          have hv1 : n.factorization 3 ≤ 1 := by omega
          have hp : 3 ^ n.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hv1
          have hcA : n / 3 ^ n.factorization 3 ≤ 133 := by rw [← e3]; exact small
          have hs : 3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3) = n :=
            Nat.ordProj_mul_ordCompl_eq_self n 3
          have hn : n ≤ 3 ^ 1 * 133 := by
            calc n = 3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3) := hs.symm
              _ ≤ 3 ^ 1 * 133 := Nat.mul_le_mul hp hcA
          omega
        have ht := three (hq3 ▸ hqn)
        dsimp only at ht
        rw [← e3] at ht
        exact h3 hq3 (ht.2.1 hv)
  intro hq5
  by_contra small
  rw [not_or, not_or, not_lt, not_lt, not_lt] at small
  obtain ⟨hd2, hd1, hd0⟩ := small
  have hb := bundle q hq hqn
  dsimp only at hb
  obtain ⟨-, -, cubeTest, -⟩ := hb
  set c := n / q ^ n.factorization q with hc
  have hn0 : n ≠ 0 := by omega
  have split : q ^ n.factorization q * c = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hv : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
  have hqc : ¬ q ∣ c := Nat.not_dvd_ordCompl hq hn0
  have c0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at split
    omega
  have c1 : c ≠ 1 := by
    intro h
    apply notpower
    rw [h, mul_one] at split
    rw [← split]
    exact hq.isPrimePow.pow hv.ne'
  have codd : Odd c := oddn.of_dvd_nat (Dvd.intro_left _ split)
  exact family q c hq hq5 codd (by omega) hqc hd2 hd1 hd0 (cubeTest hq5).1

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
