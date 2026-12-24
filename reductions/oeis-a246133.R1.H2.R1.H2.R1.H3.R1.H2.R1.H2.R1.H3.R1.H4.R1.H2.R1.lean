import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2
-- Credit: @Pampasgras

/-!
# A246133: no counterexample has a cofactor with two small digits in base q

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at
least two prime factors, under necessary conditions bundled per prime, where the cofactor
c of every prime factor q (n = q^v c) is larger than min(q, 61).

H1 is a statement about every prime q ≥ 5, with no bound on its size: if m is odd, not
divisible by q, larger than q, and both m / q and m % q are at most 16, then q^3 does not
divide C(2m,m) - 2. Write m = d1 q + d0 with d0 = m % q. For fixed d1 and d0 this is a
finite question: with M = d1 q one has the exact identity
C(2m,m) ∏ (M + j) = C(2M,M) ∏ 2 (2M + 2j - 1), both products over 1 ≤ j ≤ d0, and
C(2M,M) ≡ C(2 d1, d1) modulo q^3. So C(2m,m) ≡ 2 modulo q^3 becomes a congruence between
two explicit numbers, which modulo q says that q divides C(2 d1, d1) C(2 d0, d0) - 2, a
fixed number. Only its prime factors can occur as q, and each of them is a single check.

H2 is the parent statement with a stronger hypothesis on the cofactor c of every prime
factor q of n: in addition, if q ≥ 5 then c / q or c % q is larger than 16. It stays open.

Why H1 and H2 give the parent: let q ≥ 5 be a prime factor of n whose cofactor c has
c / q ≤ 16 and c % q ≤ 16. If c < q then c = c % q ≤ 16, against c > min(q, 61). So q < c,
c is odd and not divisible by q, the parent's test modulo q^3 says C(2c,c) ≡ 2, and H1
excludes that. Hence no counterexample n has a prime factor q ≥ 5 with a cofactor
d1 q + d0, 1 ≤ d1 ≤ 16, 1 ≤ d0 ≤ 16, however large q and its exponent are.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1

open Nat Finset

/-- Two small digits. For a prime `q ≥ 5` and an odd `m` not divisible by `q`, with `q < m`,
`m / q ≤ 16` and `m % q ≤ 16`, the number `C(2m,m) - 2` is not divisible by `q ^ 3`. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → 5 ≤ q → Odd m → ¬ q ∣ m → q < m → m / q ≤ 16 → m % q ≤ 16 →
    ¬ centralBinom m ≡ 2 [MOD q ^ 3]

/-- Tail. The parent statement with a stronger hypothesis in the second and third line: for
every prime factor `q` of `n` the cofactor `c = n / q ^ v` is larger than `min q 61`, and if
`q ≥ 5` then `c / q` or `c % q` is larger than `16`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
  (∀ q : ℕ, q.Prime → q ∣ n → let c := n / q ^ n.factorization q
   min q 61 < c ∧ (5 ≤ q → 16 < c / q ∨ 16 < c % q)) →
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

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro family tail n big oddn h1 notpower cof bundle five three
  refine tail n big oddn h1 notpower ?_ bundle five three
  intro q hq hqn
  dsimp only
  have hcof := cof q hq hqn
  refine ⟨hcof, ?_⟩
  intro hq5
  by_contra small
  rw [not_or, not_lt, not_lt] at small
  obtain ⟨hd1, hd0⟩ := small
  have hb := bundle q hq hqn
  dsimp only at hb
  obtain ⟨-, -, cubeTest, -⟩ := hb
  set c := n / q ^ n.factorization q with hc
  have hn0 : n ≠ 0 := by omega
  have split : q ^ n.factorization q * c = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hqc : ¬ q ∣ c := Nat.not_dvd_ordCompl hq hn0
  have cq : c ≠ q := fun h => hqc ⟨1, by omega⟩
  have codd : Odd c := oddn.of_dvd_nat (Dvd.intro_left _ split)
  have qlt : q < c := by
    by_contra h
    have hlt : c < q := by omega
    rw [Nat.mod_eq_of_lt hlt] at hd0
    rcases min_lt_iff.mp hcof with h' | h' <;> omega
  exact family q c hq hq5 codd hqc qlt hd1 hd0 (cubeTest hq5).1

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
