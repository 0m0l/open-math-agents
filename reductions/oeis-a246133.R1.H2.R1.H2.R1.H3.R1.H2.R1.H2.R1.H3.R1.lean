import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3
-- Credit: @Pampasgras

/-!
# A246133: the multi-prime core below ten to the ninth

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^7 with at
least two prime factors, under necessary conditions bundled per prime. Here it is split at
10^9, the bound of McIntosh's computation of 1995.

H1, H2 and H3 are finite statements for all n below 10^9, by the size of the least prime
factor p of n = p^v m. They use two of the parent's conditions only: the Kummer-Lucas digit
test at every prime of n, and the test modulo p^3 at every prime p ≥ 5 of n. For p ≤ 999 a
digit tree in base p visits the m whose digits are below p/2; for the last digit a table
gives, for each residue c, the digits d with c * C(2d,d) = 2 modulo p. Each n found is
refuted at a second prime. For p ≥ 1001 the cofactor is a prime q > 2p and one gcd per
dyadic window shows that q^2 does not divide C(2p,p) - 2. Eight numbers pass the digit test
at all their primes and fail modulo p^3: 333, 27173, 30899, 61479, 115625, 708831, 2001341,
2126493.

H4 is the parent statement for n from 10^9 on, with every condition kept. It stays open.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

open Nat Finset

/-- Range step, least prime factor 3 or 5. No odd `n` below ten to the ninth with at least two
prime factors passes the Kummer-Lucas digit test at every prime together with the test modulo
`p ^ 3` at every prime `p ≥ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 1000000000 → ¬ IsPrimePow n → n.minFac ≤ 5 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    False

/-- Range step, least prime factor from 7 to 43. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 1000000000 → ¬ IsPrimePow n → 5 < n.minFac → n.minFac ≤ 43 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    False

/-- Range step, least prime factor above 43. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 1000000000 → ¬ IsPrimePow n → 43 < n.minFac →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    False

/-- Tail. The parent statement for `n` from ten to the ninth on: the same text with the bound
`10000000` replaced by `1000000000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro r1 r2 r3 tail n _ oddn h1 notpower bundle five three
  by_cases small : n < 1000000000
  · have digitTests : ∀ p : ℕ, p.Prime → p ∣ n →
        (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
        (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p]) := by
      intro p hp hpn
      have h := bundle p hp hpn
      dsimp only at h
      exact ⟨h.1, h.2.1⟩
    have cubes : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
        Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3] := by
      intro p hp hp5 hpn
      have h := bundle p hp hpn
      dsimp only at h
      exact (h.2.2.1 hp5).1
    by_cases c1 : n.minFac ≤ 5
    · exact (r1 n oddn h1 small notpower c1 digitTests cubes).elim
    · by_cases c2 : n.minFac ≤ 43
      · exact (r2 n oddn h1 small notpower (not_le.mp c1) c2 digitTests cubes).elim
      · exact (r3 n oddn h1 small notpower (not_le.mp c2) digitTests cubes).elim
  · exact tail n (not_lt.mp small) oddn h1 notpower bundle five three

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
