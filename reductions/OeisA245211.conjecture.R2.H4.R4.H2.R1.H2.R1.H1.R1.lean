import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1

/-!
The exact valuation of the divisor count plus one constrains the number of
exponents in each residue class. Over `ZMod 16`, the divisor count is
`3^r * 5^b * 9^d`, where the counts correspond to exponents equal to two or
four modulo eight, and to exponents with the high bit set modulo sixteen.
-/
namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1_H1_R1

open scoped BigOperators

private def countTwo (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card

private def countFour (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => n.factorization p % 8 = 4)).card

private def countHigh (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => 8 ≤ n.factorization p % 16)).card

private theorem factor_table (e : Fin 16) (hEven : e.val % 2 = 0)
    (hTwo : e.val % 4 = 2 → e.val % 8 = 2) :
    ((e.val : ℕ) : ZMod 16) + 1 =
      (if e.val % 4 = 2 then 3 else 1) *
      (if e.val % 8 = 4 then 5 else 1) *
      (if 8 ≤ e.val then 9 else 1) := by
  revert hEven hTwo
  fin_cases e <;> decide

private theorem factor_mod (e : ℕ) (hEven : 2 ∣ e)
    (hTwo : e % 4 = 2 → e % 8 = 2) :
    (e : ZMod 16) + 1 =
      (if e % 4 = 2 then 3 else 1) *
      (if e % 8 = 4 then 5 else 1) *
      (if 8 ≤ e % 16 then 9 else 1) := by
  have hr₂ : e % 16 % 2 = e % 2 := by omega
  have hr₄ : e % 16 % 4 = e % 4 := by omega
  have hr₈ : e % 16 % 8 = e % 8 := by omega
  have h := factor_table ⟨e % 16, Nat.mod_lt _ (by decide)⟩
    (by change e % 16 % 2 = 0; rw [hr₂]; exact Nat.mod_eq_zero_of_dvd hEven)
    (by change e % 16 % 4 = 2 → e % 16 % 8 = 2; rw [hr₄, hr₈]; exact hTwo)
  change ((e % 16 : ℕ) : ZMod 16) + 1 =
    (if e % 16 % 4 = 2 then 3 else 1) *
    (if e % 16 % 8 = 4 then 5 else 1) *
    (if 8 ≤ e % 16 then 9 else 1) at h
  rw [hr₄, hr₈, ZMod.natCast_mod] at h
  exact h

private theorem prod_select (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (x : ZMod 16) : (∏ p ∈ s, if P p then x else 1) = x ^ (s.filter P).card := by
  have hYes : (∏ p ∈ s.filter P, if P p then x else 1) = ∏ _p ∈ s.filter P, x :=
    Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2
  have hNo : (∏ p ∈ s.filter (fun p => ¬ P p), if P p then x else 1) =
      ∏ _p ∈ s.filter (fun p => ¬ P p), (1 : ZMod 16) :=
    Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_filter.mp hp).2
  rw [← Finset.prod_filter_mul_prod_filter_not s P (fun p => if P p then x else 1),
    hYes, hNo, Finset.prod_const, Finset.prod_const, one_pow, mul_one]

private theorem count_product {n : ℕ} (hn : 0 < n)
    (hEven : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hTwo : ∀ p ∈ n.primeFactors, n.factorization p % 4 = 2 → n.factorization p % 8 = 2) :
    (n.divisors.card : ZMod 16) = 3 ^ countTwo n * 5 ^ countFour n * 9 ^ countHigh n := by
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ = ∏ p ∈ n.primeFactors,
        (if n.factorization p % 4 = 2 then 3 else 1) *
        (if n.factorization p % 8 = 4 then 5 else 1) *
        (if 8 ≤ n.factorization p % 16 then 9 else 1) :=
      Finset.prod_congr rfl fun p hp => factor_mod _ (hEven p hp) (hTwo p hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_select, prod_select, prod_select] <;> rfl

private theorem periodic_power {x : ZMod 16} {k : ℕ} (hx : x ^ k = 1) (j : ℕ) :
    x ^ j = x ^ (j % k) := by
  calc
    _ = x ^ (j % k + k * (j / k)) :=
      congrArg (fun m => x ^ m) (Nat.mod_add_div j k).symm
    _ = _ := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

private theorem counts_table (isThree : Bool) (r b : Fin 4) (d : Fin 2) :
    r.val % 2 = 1 →
    (3 : ZMod 16) ^ r.val * 5 ^ b.val * 9 ^ d.val =
      (if isThree then 7 else 15) →
    b.val % 2 = 1 ∧ (r.val + 3 * b.val + 2 * d.val) % 4 =
      (if isThree then 2 else 0) := by
  cases isThree <;> fin_cases r <;> fin_cases b <;> fin_cases d <;> decide

private theorem counts_congruence {r b d : ℕ} (isThree : Bool) (hOdd : Odd r)
    (h : (3 : ZMod 16) ^ r * 5 ^ b * 9 ^ d = (if isThree then 7 else 15)) :
    Odd b ∧ (r + 3 * b + 2 * d) % 4 = (if isThree then 2 else 0) := by
  rw [periodic_power (x := 3) (k := 4) (by decide),
    periodic_power (x := 5) (k := 4) (by decide),
    periodic_power (x := 9) (k := 2) (by decide)] at h
  have hOddR := Nat.odd_iff.mp hOdd
  have hReduced := counts_table isThree ⟨r % 4, Nat.mod_lt _ (by decide)⟩
    ⟨b % 4, Nat.mod_lt _ (by decide)⟩ ⟨d % 2, Nat.mod_lt _ (by decide)⟩
    (by change r % 4 % 2 = 1; omega) h
  obtain ⟨hb, hsum⟩ := hReduced
  change b % 4 % 2 = 1 at hb
  change (r % 4 + 3 * (b % 4) + 2 * (d % 2)) % 4 =
    (if isThree then 2 else 0) at hsum
  refine ⟨Nat.odd_iff.mpr (by omega), ?_⟩
  omega

private theorem divisor_count_remainder {t r : ℕ} (hVal : padicValNat 2 (t + 1) = r)
    (hr : 3 ≤ r) : t % 16 = if r = 3 then 7 else 15 := by
  have hDiv (k : ℕ) : 2 ^ k ∣ t + 1 ↔ k ≤ r := by
    rw [← hVal]
    exact padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero t)
  by_cases h3 : r = 3
  · have h8 : 8 ∣ t + 1 := (hDiv 3).mpr hr
    have h16 : ¬ 16 ∣ t + 1 := fun hd => by have := (hDiv 4).mp hd; omega
    have h8mod := Nat.mod_eq_zero_of_dvd h8
    have h16mod : (t + 1) % 16 ≠ 0 := fun h => h16 (Nat.dvd_of_mod_eq_zero h)
    rw [if_pos h3]
    omega
  · have h16 : 16 ∣ t + 1 := (hDiv 4).mpr (by omega)
    have h16mod := Nat.mod_eq_zero_of_dvd h16
    rw [if_neg h3]
    omega

/-- Exactly three exponents are two modulo eight. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  (∀ p ∈ n.primeFactors, n.factorization p % 4 = 2 → n.factorization p % 8 = 2) →
  countTwo n = 3 → padicValNat 2 (n.divisors.card + 1) = 3 →
  Odd (countFour n) →
  (countTwo n + 3 * countFour n + 2 * countHigh n) % 4 = 2 →
  OeisA245211.a n ≠ n

/-- At least five exponents are two modulo eight. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  (∀ p ∈ n.primeFactors, n.factorization p % 4 = 2 → n.factorization p % 8 = 2) →
  Odd (countTwo n) → 5 ≤ countTwo n →
  padicValNat 2 (n.divisors.card + 1) = countTwo n →
  Odd (countFour n) →
  (countTwo n + 3 * countFour n + 2 * countHigh n) % 4 = 0 →
  OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1.H1 := by
  intro three larger n hn hodd hs hEven r hOddR hr hTwo hVal
  change Odd (countTwo n) at hOddR
  change 3 ≤ countTwo n at hr
  change padicValNat 2 (n.divisors.card + 1) = countTwo n at hVal
  have hRem := divisor_count_remainder hVal hr
  have hProd := (count_product hn hEven hTwo).symm
  rw [← ZMod.natCast_mod n.divisors.card 16, hRem] at hProd
  by_cases h3 : countTwo n = 3
  · have hRes : (3 : ZMod 16) ^ countTwo n * 5 ^ countFour n * 9 ^ countHigh n =
        (if true then 7 else 15) := by simpa [h3] using hProd
    obtain ⟨hFour, hCongr⟩ := counts_congruence true hOddR hRes
    exact three n hn hodd hs hEven hTwo h3 (hVal.trans h3) hFour hCongr
  · have hRes : (3 : ZMod 16) ^ countTwo n * 5 ^ countFour n * 9 ^ countHigh n =
        (if false then 7 else 15) := by simpa [h3] using hProd
    obtain ⟨hFour, hCongr⟩ := counts_congruence false hOddR hRes
    have hp := Nat.odd_iff.mp hOddR
    exact larger n hn hodd hs hEven hTwo hOddR (by omega) hVal hFour hCongr

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H2_R1_H1_R1
