import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @Pampasgras

/-!
# A246133: no counterexample has a prime factor with a cofactor within 24 of half of it

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at
least two prime factors, under necessary conditions bundled per prime, where the cofactor
c of every prime factor q (n = q^v c) is larger than 133, for q ≥ 5 has c / q^2 > 12 or
c / q % q > 16 or c % q > 16, and for c < q has q ≤ 3 · 16^(q/2 - c).

H1 is a statement about every prime q, with no bound on its size: if c > 1 is odd, 2c < q
and q / 2 - c ≤ 24, then C(2c,c) is not 2 modulo q^2. Write h = (q - 1) / 2 and j = h - c.
Modulo q, 16^j C(2c,c) ≡ (-1)^h C(2j,j), so C(2c,c) ≡ 2 forces q to divide the fixed number
2 · 16^j + C(2j,j) (j even) or 2 · 16^j - C(2j,j) (j odd): for each j ≤ 24 only finitely many
primes q remain, the prime factors of that number. Modulo q^2, Morley's congruence
C(2h,h) ≡ (-16)^h and the exact ratio C(2(h-j),h-j) / C(2h,h) turn C(2c,c) ≡ 2 into one
congruence with a modular power, which fails for every remaining prime (the largest has
23 digits). The condition c > 1 is needed: C(2,1) = 2.

H2 is the parent statement with one more hypothesis on a cofactor c below q, in the third
line: 24 < q / 2 - c. The hypothesis 1 < n of the parent is dropped; it follows from
10^9 ≤ n. H2 stays open.

Why H1 and H2 give the parent: let q be a prime factor of n with cofactor c < q. Then c is
a single digit in base q, the parent's digit test says 2c < q, c is odd because n is odd,
c > 133, q ≥ 5, and the parent's test modulo q^3 gives C(2c,c) ≡ 2 modulo q^2. If
q / 2 - c ≤ 24, H1 contradicts that. Hence no counterexample n has a prime factor q whose
cofactor c satisfies q / 2 - 24 ≤ c < q / 2, however large q and its exponent are.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1

open Nat Finset

/-- Near the top digit. For a prime `q` and an odd `c > 1` with `2 * c < q` and
`q / 2 - c ≤ 24`, the number `C(2c,c)` is not congruent to `2` modulo `q ^ 2`. -/
def H1 : Prop :=
  ∀ q c : ℕ, q.Prime → Odd c → 1 < c → 2 * c < q → q / 2 - c ≤ 24 →
    ¬ centralBinom c ≡ 2 [MOD q ^ 2]

/-- Tail. The parent statement with one more hypothesis in the third line: a cofactor `c`
below `q` has `24 < q / 2 - c`. The hypothesis `1 < n` of the parent is dropped (it follows
from the first one). -/
def H2 : Prop :=
 ∀ n : ℕ, 1000000000 ≤ n → Odd n → ¬ IsPrimePow n →
 (∀ q : ℕ, q.Prime → q ∣ n → let c := n / q ^ n.factorization q
 133 < c ∧ (5 ≤ q → 12 < c / q ^ 2 ∨ 16 < c / q % q ∨ 16 < c % q) ∧ (c < q → 24 < q / 2 - c ∧ q ≤ 3 * 16 ^ (q / 2 - c))) →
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

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro near tail n big oddn h1 notpower cof bundle five three
  refine tail n big oddn notpower ?_ bundle five three
  intro q hq hqn
  dsimp only
  have hcof := cof q hq hqn
  dsimp only at hcof
  refine ⟨hcof.1, hcof.2.1, fun clt => ⟨?_, hcof.2.2 clt⟩⟩
  by_contra hle
  rw [not_lt] at hle
  have hb := bundle q hq hqn
  dsimp only at hb
  obtain ⟨digitTest, -, cubeTest, -⟩ := hb
  set c := n / q ^ n.factorization q with hc
  have hbig : 133 < c := hcof.1
  have split : q ^ n.factorization q * c = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have codd : Odd c := oddn.of_dvd_nat (Dvd.intro_left _ split)
  have c0 : c ≠ 0 := by omega
  have twoc : 2 * c < q := by
    apply digitTest c
    rw [Nat.digits_of_lt q c c0 clt]
    exact List.mem_singleton_self c
  have hcube := (cubeTest (by omega)).1
  exact near q c hq codd (by omega) twoc hle (hcube.of_dvd (pow_dvd_pow q (by norm_num)))

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
