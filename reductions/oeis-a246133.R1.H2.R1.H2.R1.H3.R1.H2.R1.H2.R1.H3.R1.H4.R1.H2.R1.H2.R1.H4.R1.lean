import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4
-- Credit: @Pampasgras

/-!
# A246133: no counterexample has a prime factor with a cofactor just below half of it

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at
least two prime factors, under necessary conditions bundled per prime, where the cofactor
c of every prime factor q (n = q^v c) is larger than 133 and, for q ≥ 5, has
c / q^2 > 12 or c / q % q > 16 or c % q > 16.

H1 is a statement about every odd prime q, with no bound on its size and no exception:
if 2c < q and 3 · 16^j < q for j = q / 2 - c, then C(2c,c) is not 2 modulo q.
The reason is a reflection of central binomial coefficients modulo q. With h = (q - 1) / 2,
which is q / 2 for odd q, one has C(2m,m) ≡ (-4)^m C(h,m) modulo q for m ≤ h, hence
16^j C(2(h-j), h-j) ≡ (-1)^h C(2j,j) modulo q. If C(2c,c) ≡ 2 for c = h - j, then q divides
2 · 16^j - C(2j,j) or 2 · 16^j + C(2j,j); both are positive and at most 3 · 16^j < q, which is
impossible. So a cofactor within about (log_2 q) / 4 of q / 2 never passes the digit test at q:
the seven values c = h - 6, ..., h for every prime q > 50331648, eight for q > 805306368.

H2 is the parent statement with one more hypothesis on the cofactor c of every prime factor
q of n, at the end of the third line: if c < q then q ≤ 3 · 16^j with j = q / 2 - c.
It stays open.

Why H1 and H2 give the parent: let q be a prime factor of n with cofactor c < q. Then c is
a single digit in base q, the parent's digit test says 2c < q and C(2c,c) ≡ 2 modulo q, and
q is odd because c > 133. If 3 · 16^j < q for j = q / 2 - c, H1 contradicts that congruence.
Hence no counterexample n has a prime factor q whose cofactor c is a single digit in base q
with 3 · 16^(q/2 - c) < q, however large q and its exponent are. The families of the ancestors have small digits; this one has the digits at
the top of the range that the digit test allows.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1

open Nat Finset

/-- Top digits. For an odd prime `q` and `c` with `2 * c < q`: if `3 * 16 ^ (q / 2 - c) < q`,
then `C(2c,c)` is not congruent to `2` modulo `q`. -/
def H1 : Prop :=
  ∀ q c : ℕ, q.Prime → q ≠ 2 → 2 * c < q → 3 * 16 ^ (q / 2 - c) < q →
    ¬ centralBinom c ≡ 2 [MOD q]

/-- Tail. The parent statement with one more hypothesis at the end of the third line: for every
prime factor `q` of `n` whose cofactor `c = n / q ^ v` is below `q`, `q ≤ 3 * 16 ^ (q / 2 - c)`.
The continuation lines are indented by one column to stay within the length limit. -/
def H2 : Prop :=
 ∀ n : ℕ, 1000000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
 (∀ q : ℕ, q.Prime → q ∣ n → let c := n / q ^ n.factorization q
 133 < c ∧ (5 ≤ q → 12 < c / q ^ 2 ∨ 16 < c / q % q ∨ 16 < c % q) ∧ (c < q → q ≤ 3 * 16 ^ (q / 2 - c))) →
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

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro top tail n big oddn h1 notpower cof bundle five three
  refine tail n big oddn h1 notpower ?_ bundle five three
  intro q hq hqn
  dsimp only
  have hcof := cof q hq hqn
  dsimp only at hcof
  refine ⟨hcof.1, hcof.2, ?_⟩
  intro clt
  by_contra hlt
  rw [not_le] at hlt
  have hb := bundle q hq hqn
  dsimp only at hb
  obtain ⟨digitTest, prodTest, -⟩ := hb
  set c := n / q ^ n.factorization q with hc
  have hbig : 133 < c := hcof.1
  have c0 : c ≠ 0 := by omega
  have twoc : 2 * c < q := by
    apply digitTest c
    rw [Nat.digits_of_lt q c c0 clt]
    exact List.mem_singleton_self c
  have hq2 : q ≠ 2 := by omega
  rw [Nat.digits_of_lt q c c0 clt] at prodTest
  have e : (List.map centralBinom [c]).prod = centralBinom c := by simp
  rw [e] at prodTest
  exact top q c hq hq2 twoc hlt prodTest

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
