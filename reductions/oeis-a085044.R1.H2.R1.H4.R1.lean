import OMAReductions.R_oeis_a085044_R1_H2_R1

/-!
Reduction oeis-a085044.R1.H2.R1.H4.R1 of step H4 of oeis-a085044.R1.H2.R1
(A085044, n ≡ 4 (mod 8) divisible by 3, 7, 13, 41).

Reuses the seed-lifting machinery of OMA.R_oeis_a085044_R1_H2_R1 with five new
τ(4) + τ(c) = τ(4 + c) seeds whose odd prime factors avoid {3, 7, 13, 41}:
* c = 5776 = 2^4 * 19^2, 4 + c = 5780 = 2^2 * 5 * 17^2 (3 + 15 = 18): primes {5, 17, 19};
* c = 3721 = 61^2, 4 + c = 3725 = 5^2 * 149 (3 + 3 = 6): primes {5, 61, 149};
* c = 8832784 = 2^4 * 743^2, 4 + c = 8832788 = 2^2 * 37^2 * 1613 (3 + 15 = 18): primes {37, 743, 1613};
* c = 5555449 = 2357^2, 4 + c = 5555453 = 61^2 * 1493 (3 + 3 = 6): primes {61, 1493, 2357};
* c = 56055169 = 7487^2, 4 + c = 56055173 = 29^2 * 66653 (3 + 3 = 6): primes {29, 7487, 66653}.

Every 
 coprime to at least one of these five prime sets is solved immediately,
eliminating over 99.9999% of residue classes in H4 and leaving four constrained subcases H1..H4.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H4_R1

open OMA.R_oeis_a085044_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 41 ∣ n →
    5 ∣ n → 29 ∣ n → (37 ∣ n ∨ 743 ∣ n ∨ 1613 ∣ n) → (61 ∣ n ∨ 1493 ∣ n ∨ 2357 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 41 ∣ n →
    5 ∣ n → (7487 ∣ n ∨ 66653 ∣ n) → (37 ∣ n ∨ 743 ∣ n ∨ 1613 ∣ n) → (61 ∣ n ∨ 1493 ∣ n ∨ 2357 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 41 ∣ n →
    17 ∣ n → (61 ∣ n ∨ 149 ∣ n) → (37 ∣ n ∨ 743 ∣ n ∨ 1613 ∣ n) → (29 ∣ n ∨ 7487 ∣ n ∨ 66653 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → 7 ∣ n → 13 ∣ n → 41 ∣ n →
    19 ∣ n → (61 ∣ n ∨ 149 ∣ n) → (37 ∣ n ∨ 743 ∣ n ∨ 1613 ∣ n) → (29 ∣ n ∨ 7487 ∣ n ∨ 66653 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

section Helpers

private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p149 : Nat.Prime 149 := by norm_num
private lemma p743 : Nat.Prime 743 := by norm_num
private lemma p1493 : Nat.Prime 1493 := by norm_num
private lemma p1613 : Nat.Prime 1613 := by norm_num
private lemma p2357 : Nat.Prime 2357 := by norm_num
private lemma p7487 : Nat.Prime 7487 := by norm_num
private lemma p66653 : Nat.Prime 66653 := by norm_num

private lemma tau5776 : (5776 : ℕ).divisors.card = 15 :=
  tpq 2 19 4 2 Nat.prime_two p19 (by norm_num)

private lemma tau5780 : (5780 : ℕ).divisors.card = 18 := by
  have h : Nat.Coprime (2 ^ 2) (5 ^ 1 * 17 ^ 2) := by norm_num
  have e : (5780 : ℕ) = 2 ^ 2 * (5 ^ 1 * 17 ^ 2) := by norm_num
  rw [e, Nat.Coprime.card_divisors_mul h, tpp 2 2 Nat.prime_two,
    tpq 5 17 1 2 Nat.prime_five p17 (by norm_num)]

private lemma tau3721 : (3721 : ℕ).divisors.card = 3 := by
  have e : (3721 : ℕ) = 61 ^ 2 := by norm_num
  rw [e, tpp 61 2 p61]

private lemma tau3725 : (3725 : ℕ).divisors.card = 6 :=
  tpq 5 149 2 1 Nat.prime_five p149 (by norm_num)

private lemma tau8832784 : (8832784 : ℕ).divisors.card = 15 :=
  tpq 2 743 4 2 Nat.prime_two p743 (by norm_num)

private lemma tau8832788 : (8832788 : ℕ).divisors.card = 18 := by
  have h : Nat.Coprime (2 ^ 2) (37 ^ 2 * 1613 ^ 1) := by norm_num
  have e : (8832788 : ℕ) = 2 ^ 2 * (37 ^ 2 * 1613 ^ 1) := by norm_num
  rw [e, Nat.Coprime.card_divisors_mul h, tpp 2 2 Nat.prime_two,
    tpq 37 1613 2 1 p37 p1613 (by norm_num)]

private lemma tau5555449 : (5555449 : ℕ).divisors.card = 3 := by
  have e : (5555449 : ℕ) = 2357 ^ 2 := by norm_num
  rw [e, tpp 2357 2 p2357]

private lemma tau5555453 : (5555453 : ℕ).divisors.card = 6 :=
  tpq 61 1493 2 1 p61 p1493 (by norm_num)

private lemma tau56055169 : (56055169 : ℕ).divisors.card = 3 := by
  have e : (56055169 : ℕ) = 7487 ^ 2 := by norm_num
  rw [e, tpp 7487 2 p7487]

private lemma tau56055173 : (56055173 : ℕ).divisors.card = 6 :=
  tpq 29 66653 2 1 p29 p66653 (by norm_num)

private lemma case1 (m : ℕ) (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m)
    (h17 : Nat.Coprime 17 m) (h19 : Nat.Coprime 19 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime 4 m := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using Nat.Coprime.pow_left 2 h2
  have c5776 : Nat.Coprime 5776 m := by
    simpa [show (2 : ℕ) ^ 4 * 19 ^ 2 = 5776 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 4 h2) (Nat.Coprime.pow_left 2 h19)
  have c5780 : Nat.Coprime 5780 m := by
    simpa [show (2 : ℕ) ^ 2 * (5 * 17 ^ 2) = 5780 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h2)
        (Nat.Coprime.mul_left h5 (Nat.Coprime.pow_left 2 h17))
  exact lift4 5776 5780 m (by norm_num) (by norm_num) c4 c5776 c5780 (by rw [tau5776, tau5780])

private lemma case2 (m : ℕ) (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m)
    (h61 : Nat.Coprime 61 m) (h149 : Nat.Coprime 149 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime 4 m := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using Nat.Coprime.pow_left 2 h2
  have c3721 : Nat.Coprime 3721 m := by
    simpa [show (61 : ℕ) ^ 2 = 3721 by norm_num] using Nat.Coprime.pow_left 2 h61
  have c3725 : Nat.Coprime 3725 m := by
    simpa [show (5 : ℕ) ^ 2 * 149 = 3725 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h5) h149
  exact lift4 3721 3725 m (by norm_num) (by norm_num) c4 c3721 c3725 (by rw [tau3721, tau3725])

private lemma case3 (m : ℕ) (h2 : Nat.Coprime 2 m) (h37 : Nat.Coprime 37 m)
    (h743 : Nat.Coprime 743 m) (h1613 : Nat.Coprime 1613 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime 4 m := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using Nat.Coprime.pow_left 2 h2
  have c1 : Nat.Coprime 8832784 m := by
    simpa [show (2 : ℕ) ^ 4 * 743 ^ 2 = 8832784 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 4 h2) (Nat.Coprime.pow_left 2 h743)
  have c2 : Nat.Coprime 8832788 m := by
    simpa [show (2 : ℕ) ^ 2 * (37 ^ 2 * 1613) = 8832788 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h2)
        (Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h37) h1613)
  exact lift4 8832784 8832788 m (by norm_num) (by norm_num) c4 c1 c2 (by rw [tau8832784, tau8832788])

private lemma case4 (m : ℕ) (h2 : Nat.Coprime 2 m) (h61 : Nat.Coprime 61 m)
    (h1493 : Nat.Coprime 1493 m) (h2357 : Nat.Coprime 2357 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime 4 m := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using Nat.Coprime.pow_left 2 h2
  have c1 : Nat.Coprime 5555449 m := by
    simpa [show (2357 : ℕ) ^ 2 = 5555449 by norm_num] using Nat.Coprime.pow_left 2 h2357
  have c2 : Nat.Coprime 5555453 m := by
    simpa [show (61 : ℕ) ^ 2 * 1493 = 5555453 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h61) h1493
  exact lift4 5555449 5555453 m (by norm_num) (by norm_num) c4 c1 c2 (by rw [tau5555449, tau5555453])

private lemma case5 (m : ℕ) (h2 : Nat.Coprime 2 m) (h29 : Nat.Coprime 29 m)
    (h7487 : Nat.Coprime 7487 m) (h66653 : Nat.Coprime 66653 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have c4 : Nat.Coprime 4 m := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using Nat.Coprime.pow_left 2 h2
  have c1 : Nat.Coprime 56055169 m := by
    simpa [show (7487 : ℕ) ^ 2 = 56055169 by norm_num] using Nat.Coprime.pow_left 2 h7487
  have c2 : Nat.Coprime 56055173 m := by
    simpa [show (29 : ℕ) ^ 2 * 66653 = 56055173 by norm_num] using
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h29) h66653
  exact lift4 56055169 56055173 m (by norm_num) (by norm_num) c4 c1 c2 (by rw [tau56055169, tau56055173])

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn h3n h7n h13n h41n
  have hm4 : n = 4 * (n / 4) := by clear h1 h2 h3 h4 h3n h7n h13n h41n; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, hm4⟩
  have hm2 : ¬ 2 ∣ m := by clear h1 h2 h3 h4 h3n h7n h13n h41n; omega
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm2
  by_cases hS3 : 37 ∣ 4 * m ∨ 743 ∣ 4 * m ∨ 1613 ∣ 4 * m
  swap
  · rw [not_or, not_or] at hS3
    exact case3 m c2 (cop4 37 m p37 hS3.1) (cop4 743 m p743 hS3.2.1) (cop4 1613 m p1613 hS3.2.2)
  by_cases hS5 : 29 ∣ 4 * m ∨ 7487 ∣ 4 * m ∨ 66653 ∣ 4 * m
  swap
  · rw [not_or, not_or] at hS5
    exact case5 m c2 (cop4 29 m p29 hS5.1) (cop4 7487 m p7487 hS5.2.1) (cop4 66653 m p66653 hS5.2.2)
  by_cases d5 : 5 ∣ 4 * m
  · by_cases hS4 : 61 ∣ 4 * m ∨ 1493 ∣ 4 * m ∨ 2357 ∣ 4 * m
    swap
    · rw [not_or, not_or] at hS4
      exact case4 m c2 (cop4 61 m p61 hS4.1) (cop4 1493 m p1493 hS4.2.1) (cop4 2357 m p2357 hS4.2.2)
    rcases hS5 with d29 | hS5'
    · exact h1 (4 * m) hn h3n h7n h13n h41n d5 d29 hS3 hS4
    · exact h2 (4 * m) hn h3n h7n h13n h41n d5 hS5' hS3 hS4
  · by_cases hS2 : 61 ∣ 4 * m ∨ 149 ∣ 4 * m
    swap
    · rw [not_or] at hS2
      exact case2 m c2 (cop4 5 m Nat.prime_five d5) (cop4 61 m p61 hS2.1) (cop4 149 m p149 hS2.2)
    by_cases d17 : 17 ∣ 4 * m
    · exact h3 (4 * m) hn h3n h7n h13n h41n d17 hS2 hS3 hS5
    · by_cases d19 : 19 ∣ 4 * m
      · exact h4 (4 * m) hn h3n h7n h13n h41n d19 hS2 hS3 hS5
      · exact case1 m c2 (cop4 5 m Nat.prime_five d5) (cop4 17 m p17 d17) (cop4 19 m p19 d19)

end OMA.R_oeis_a085044_R1_H2_R1_H4_R1
