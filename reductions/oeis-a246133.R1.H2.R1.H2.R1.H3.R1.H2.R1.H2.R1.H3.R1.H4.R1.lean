import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4
-- Credit: @Pampasgras

/-!
# A246133: no counterexample has a small cofactor at a larger prime

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at
least two prime factors, under necessary conditions bundled per prime. For a prime factor q
of n = q^v c call c the cofactor of q.

H1 is a statement about every prime, with no bound on its size: for every odd a with
1 < a ≤ 61 and every prime q > 2a, q^3 does not divide C(2a,a) - 2. For a fixed a this
is a finite question, since C(2a,a) - 2 is a fixed number below 4^a; the statement covers
all odd values of a in that range at once.

H2 is the parent statement with one more hypothesis: the cofactor of every prime factor q
of n is larger than min(q, 61). It stays open.

Why H1 and H2 give the parent: let q be a prime factor of n whose cofactor c is at most q
and at most 61. Then c is odd, c > 1 because n is not a prime power, and c < q because q
does not divide c. So c is a single digit in base q, the parent's digit test at q says
2c < q, and its test modulo q^3 says C(2c,c) ≡ 2, which H1 excludes. Hence no
counterexample n has a prime factor q with an odd cofactor c ≤ 61 below q: none of the
forms 3 q^v, 5 q^v, ..., 61 q^v with a prime q > 61, however large q and v are.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1

open Nat Finset

/-- Small cofactors. For every odd `a` with `1 < a ≤ 61` and every prime `q > 2 a`, the
number `C(2a,a) - 2` is not divisible by `q ^ 3`. -/
def H1 : Prop :=
  ∀ a q : ℕ, Odd a → 1 < a → a ≤ 61 → q.Prime → 2 * a < q → ¬ centralBinom a ≡ 2 [MOD q ^ 3]

/-- Tail with large cofactors. The parent statement with one more hypothesis, in the second
line: for every prime factor `q` of `n` the cofactor `n / q ^ v` is larger than `min q 61`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
  (∀ q : ℕ, q.Prime → q ∣ n → min q 61 < n / q ^ n.factorization q) →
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

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro family tail n big oddn h1 notpower bundle five three
  refine tail n big oddn h1 notpower ?_ bundle five three
  intro q hq hqn
  by_contra small
  rw [not_lt, le_min_iff] at small
  have hb := bundle q hq hqn
  dsimp only at hb
  obtain ⟨digitTest, -, cubeTest, -⟩ := hb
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
  have cq : c ≠ q := fun h => hqc ⟨1, by omega⟩
  have clt : c < q := by omega
  have codd : Odd c := oddn.of_dvd_nat (Dvd.intro_left _ split)
  have twoc : 2 * c < q := by
    apply digitTest c
    rw [Nat.digits_of_lt q c c0 clt]
    exact List.mem_singleton_self c
  exact family c q codd (by omega) small.2 hq twoc (cubeTest (by omega)).1

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
