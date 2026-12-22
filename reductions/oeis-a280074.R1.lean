import OMAStatements.S_oeis_a280074

namespace OMA.R_oeis_a280074_R1

open OMA.S_oeis_a280074

/- Split the possible starts at half the witness. Each interval includes both endpoints. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 7814853364204051720685 ≤ m → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem sd_prime_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    sd (p ^ e) = (e + 1) * (e + 2) / 2 := by
  unfold sd
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  calc
    _ = ∑ i ∈ Finset.range (e + 1 + 1), i := by
      simpa only [Nat.add_zero] using (Finset.sum_range_succ' (fun i : ℕ => i) (e + 1)).symm
    _ = _ := by
      rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

open ArithmeticFunction in
theorem sd_mul {a b : ℕ} (h : Nat.Coprime a b) : sd (a * b) = sd a * sd b := by
  have hmul := (isMultiplicative_zeta.mul (isMultiplicative_sigma (k := 0)))
  simpa only [zeta_mul_apply, sigma_zero_apply, sd] using hmul.map_mul_of_coprime h

lemma sd_prime {p : ℕ} (hp : Nat.Prime p) : sd p = 3 := by
  simpa using sd_prime_pow hp 1

/-- The empty product has no prime divisors to test. -/
lemma tests_one {P : ℕ → Prop} : ∀ q, Nat.Prime q → q ∣ 1 → P q := by
  intro q hq h
  exact (hq.ne_one (Nat.eq_one_of_dvd_one h)).elim

/-- Extend the tests on d by checking the prime base of the next power. -/
lemma tests_mul {P : ℕ → Prop} {q e d : ℕ} (hq : Nat.Prime q)
    (ht : P q) (hd : ∀ r, Nat.Prime r → r ∣ d → P r) :
    ∀ r, Nat.Prime r → r ∣ q ^ e * d → P r := by
  intro r hr h
  rcases hr.dvd_mul.mp h with hpow | hrest
  · have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hpow)
    exact heq.symm ▸ ht
  · exact hd r hr hrest

/-- Lucas criterion with binary exponentiation. In k steps the accumulator r
is multiplied by b^e modulo p whenever e fits in k bits. -/
theorem certified_prime (p a : ℕ) (hb : p - 1 < 2 ^ 66) :
    let pow := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ r => r)
      (fun _ f b e r => f (b * b % p) (e / 2) (if e % 2 = 0 then r else r * b % p))
    pow 66 a (p - 1) 1 % p = 1 % p →
    (∀ q, Nat.Prime q → q ∣ p - 1 → pow 66 a ((p - 1) / q) 1 % p ≠ 1 % p) →
    Nat.Prime p := by
  intro pow h ht
  have spec (k b e r : ℕ) (he : e < 2 ^ k) :
      (pow k b e r : ZMod p) = (r : ZMod p) * (b : ZMod p) ^ e := by
    induction k generalizing b e r with
    | zero =>
      have : e = 0 := by simpa using he
      change (r : ZMod p) = _
      simp [this]
    | succ k ih =>
      have hhalf : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      change (pow k (b * b % p) (e / 2) (if e % 2 = 0 then r else r * b % p) : ZMod p) = _
      rw [ih _ _ _ hhalf, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      split
      · next h => rw [show 2 * (e / 2) = e by omega]
      · next h =>
          rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ',
            show 2 * (e / 2) + 1 = e by omega]
  have test (e : ℕ) (he : e < 2 ^ 66) :
      pow 66 a e 1 % p = 1 % p ↔ (a : ZMod p) ^ e = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff', spec 66 a e 1 he, Nat.cast_one, one_mul]
  apply lucas_primality p (a : ZMod p) ((test _ hb).mp h)
  intro q hq hd hbad
  have hlt := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hb
  exact ht q hq hd ((test _ hlt).mpr hbad)

/- Primality certificates, in dependency order. -/
lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_13 : Nat.Prime 13 := by norm_num
lemma prime_17 : Nat.Prime 17 := by norm_num
lemma prime_19 : Nat.Prime 19 := by norm_num
lemma prime_29 : Nat.Prime 29 := by norm_num
lemma prime_31 : Nat.Prime 31 := by norm_num
lemma prime_37 : Nat.Prime 37 := by norm_num
lemma prime_53 : Nat.Prime 53 := by norm_num
lemma prime_61 : Nat.Prime 61 := by norm_num
lemma prime_71 : Nat.Prime 71 := by norm_num
lemma prime_73 : Nat.Prime 73 := by norm_num
lemma prime_79 : Nat.Prime 79 := by norm_num
lemma prime_83 : Nat.Prime 83 := by norm_num
lemma prime_89 : Nat.Prime 89 := by norm_num
lemma prime_101 : Nat.Prime 101 := by norm_num
lemma prime_103 : Nat.Prime 103 := by norm_num
lemma prime_109 : Nat.Prime 109 := by norm_num
lemma prime_127 : Nat.Prime 127 := by norm_num
lemma prime_131 : Nat.Prime 131 := by norm_num
lemma prime_139 : Nat.Prime 139 := by norm_num
lemma prime_163 : Nat.Prime 163 := by norm_num
lemma prime_179 : Nat.Prime 179 := by norm_num
lemma prime_211 : Nat.Prime 211 := by norm_num
lemma prime_229 : Nat.Prime 229 := by norm_num
lemma prime_233 : Nat.Prime 233 := by norm_num
lemma prime_241 : Nat.Prime 241 := by norm_num
lemma prime_631 : Nat.Prime 631 := by norm_num
lemma prime_647 : Nat.Prime 647 := by norm_num
lemma prime_673 : Nat.Prime 673 := by norm_num
lemma prime_677 : Nat.Prime 677 := by norm_num
lemma prime_743 : Nat.Prime 743 := by norm_num
lemma prime_937 : Nat.Prime 937 := by norm_num

lemma prime_1279 : Nat.Prime 1279 := by
  apply certified_prime 1279 3 (by decide) (by decide +kernel)
  rw [show 1279 - 1 =
    2 ^ 1 * (3 ^ 2 * (71 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_71 (by decide +kernel) tests_one

lemma prime_1783 : Nat.Prime 1783 := by
  apply certified_prime 1783 10 (by decide) (by decide +kernel)
  rw [show 1783 - 1 =
    2 ^ 1 * (3 ^ 4 * (11 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) tests_one

lemma prime_2213 : Nat.Prime 2213 := by
  apply certified_prime 2213 2 (by decide) (by decide +kernel)
  rw [show 2213 - 1 =
    2 ^ 2 * (7 ^ 1 * (79 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_7 (by decide +kernel) <|
    tests_mul prime_79 (by decide +kernel) tests_one

lemma prime_2377 : Nat.Prime 2377 := by
  apply certified_prime 2377 5 (by decide) (by decide +kernel)
  rw [show 2377 - 1 =
    2 ^ 3 * (3 ^ 3 * (11 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) tests_one

lemma prime_2693 : Nat.Prime 2693 := by
  apply certified_prime 2693 2 (by decide) (by decide +kernel)
  rw [show 2693 - 1 =
    2 ^ 2 * (673 ^ 1 * 1) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_673 (by decide +kernel) tests_one

lemma prime_2971 : Nat.Prime 2971 := by
  apply certified_prime 2971 10 (by decide) (by decide +kernel)
  rw [show 2971 - 1 =
    2 ^ 1 * (3 ^ 3 * (5 ^ 1 * (11 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) tests_one

lemma prime_4051 : Nat.Prime 4051 := by
  apply certified_prime 4051 10 (by decide) (by decide +kernel)
  rw [show 4051 - 1 =
    2 ^ 1 * (3 ^ 4 * (5 ^ 2 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) tests_one

lemma prime_5081 : Nat.Prime 5081 := by
  apply certified_prime 5081 3 (by decide) (by decide +kernel)
  rw [show 5081 - 1 =
    2 ^ 3 * (5 ^ 1 * (127 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_127 (by decide +kernel) tests_one

lemma prime_6871 : Nat.Prime 6871 := by
  apply certified_prime 6871 3 (by decide) (by decide +kernel)
  rw [show 6871 - 1 =
    2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (229 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_229 (by decide +kernel) tests_one

lemma prime_9371 : Nat.Prime 9371 := by
  apply certified_prime 9371 2 (by decide) (by decide +kernel)
  rw [show 9371 - 1 =
    2 ^ 1 * (5 ^ 1 * (937 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_937 (by decide +kernel) tests_one

lemma prime_9787 : Nat.Prime 9787 := by
  apply certified_prime 9787 3 (by decide) (by decide +kernel)
  rw [show 9787 - 1 =
    2 ^ 1 * (3 ^ 1 * (7 ^ 1 * (233 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_7 (by decide +kernel) <|
    tests_mul prime_233 (by decide +kernel) tests_one

lemma prime_18427 : Nat.Prime 18427 := by
  apply certified_prime 18427 2 (by decide) (by decide +kernel)
  rw [show 18427 - 1 =
    2 ^ 1 * (3 ^ 1 * (37 ^ 1 * (83 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_37 (by decide +kernel) <|
    tests_mul prime_83 (by decide +kernel) tests_one

lemma prime_18743 : Nat.Prime 18743 := by
  apply certified_prime 18743 5 (by decide) (by decide +kernel)
  rw [show 18743 - 1 =
    2 ^ 1 * (9371 ^ 1 * 1) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_9371 (by decide +kernel) tests_one

lemma prime_28559 : Nat.Prime 28559 := by
  apply certified_prime 28559 11 (by decide) (by decide +kernel)
  rw [show 28559 - 1 =
    2 ^ 1 * (109 ^ 1 * (131 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_109 (by decide +kernel) <|
    tests_mul prime_131 (by decide +kernel) tests_one

lemma prime_57119 : Nat.Prime 57119 := by
  apply certified_prime 57119 19 (by decide) (by decide +kernel)
  rw [show 57119 - 1 =
    2 ^ 1 * (28559 ^ 1 * 1) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_28559 (by decide +kernel) tests_one

lemma prime_64567 : Nat.Prime 64567 := by
  apply certified_prime 64567 3 (by decide) (by decide +kernel)
  rw [show 64567 - 1 =
    2 ^ 1 * (3 ^ 2 * (17 ^ 1 * (211 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_17 (by decide +kernel) <|
    tests_mul prime_211 (by decide +kernel) tests_one

lemma prime_68711 : Nat.Prime 68711 := by
  apply certified_prime 68711 11 (by decide) (by decide +kernel)
  rw [show 68711 - 1 =
    2 ^ 1 * (5 ^ 1 * (6871 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_6871 (by decide +kernel) tests_one

lemma prime_97373 : Nat.Prime 97373 := by
  apply certified_prime 97373 2 (by decide) (by decide +kernel)
  rw [show 97373 - 1 =
    2 ^ 2 * (11 ^ 1 * (2213 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) <|
    tests_mul prime_2213 (by decide +kernel) tests_one

lemma prime_117679 : Nat.Prime 117679 := by
  apply certified_prime 117679 3 (by decide) (by decide +kernel)
  rw [show 117679 - 1 =
    2 ^ 1 * (3 ^ 1 * (11 ^ 1 * (1783 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) <|
    tests_mul prime_1783 (by decide +kernel) tests_one

lemma prime_123007 : Nat.Prime 123007 := by
  apply certified_prime 123007 3 (by decide) (by decide +kernel)
  rw [show 123007 - 1 =
    2 ^ 1 * (3 ^ 1 * (13 ^ 1 * (19 ^ 1 * (83 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_13 (by decide +kernel) <|
    tests_mul prime_19 (by decide +kernel) <|
    tests_mul prime_83 (by decide +kernel) tests_one

lemma prime_153059 : Nat.Prime 153059 := by
  apply certified_prime 153059 2 (by decide) (by decide +kernel)
  rw [show 153059 - 1 =
    2 ^ 1 * (103 ^ 1 * (743 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_103 (by decide +kernel) <|
    tests_mul prime_743 (by decide +kernel) tests_one

lemma prime_184271 : Nat.Prime 184271 := by
  apply certified_prime 184271 19 (by decide) (by decide +kernel)
  rw [show 184271 - 1 =
    2 ^ 1 * (5 ^ 1 * (18427 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_18427 (by decide +kernel) tests_one

lemma prime_245521 : Nat.Prime 245521 := by
  apply certified_prime 245521 14 (by decide) (by decide +kernel)
  rw [show 245521 - 1 =
    2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (11 ^ 1 * (31 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_11 (by decide +kernel) <|
    tests_mul prime_31 (by decide +kernel) tests_one

lemma prime_1112731 : Nat.Prime 1112731 := by
  apply certified_prime 1112731 7 (by decide) (by decide +kernel)
  rw [show 1112731 - 1 =
    2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (29 ^ 1 * (1279 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_29 (by decide +kernel) <|
    tests_mul prime_1279 (by decide +kernel) tests_one

lemma prime_1162067 : Nat.Prime 1162067 := by
  apply certified_prime 1162067 2 (by decide) (by decide +kernel)
  rw [show 1162067 - 1 =
    2 ^ 1 * (31 ^ 1 * (18743 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_31 (by decide +kernel) <|
    tests_mul prime_18743 (by decide +kernel) tests_one

lemma prime_1216087 : Nat.Prime 1216087 := by
  apply certified_prime 1216087 3 (by decide) (by decide +kernel)
  rw [show 1216087 - 1 =
    2 ^ 1 * (3 ^ 1 * (29 ^ 2 * (241 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_29 (by decide +kernel) <|
    tests_mul prime_241 (by decide +kernel) tests_one

lemma prime_2818657 : Nat.Prime 2818657 := by
  apply certified_prime 2818657 5 (by decide) (by decide +kernel)
  rw [show 2818657 - 1 =
    2 ^ 5 * (3 ^ 2 * (9787 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_9787 (by decide +kernel) tests_one

lemma prime_35524529 : Nat.Prime 35524529 := by
  apply certified_prime 35524529 3 (by decide) (by decide +kernel)
  rw [show 35524529 - 1 =
    2 ^ 4 * (13 ^ 1 * (19 ^ 1 * (89 ^ 1 * (101 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_13 (by decide +kernel) <|
    tests_mul prime_19 (by decide +kernel) <|
    tests_mul prime_89 (by decide +kernel) <|
    tests_mul prime_101 (by decide +kernel) tests_one

lemma prime_153581513 : Nat.Prime 153581513 := by
  apply certified_prime 153581513 3 (by decide) (by decide +kernel)
  rw [show 153581513 - 1 =
    2 ^ 3 * (7 ^ 1 * (677 ^ 1 * (4051 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_7 (by decide +kernel) <|
    tests_mul prime_677 (by decide +kernel) <|
    tests_mul prime_4051 (by decide +kernel) tests_one

lemma prime_462911243 : Nat.Prime 462911243 := by
  apply certified_prime 462911243 2 (by decide) (by decide +kernel)
  rw [show 462911243 - 1 =
    2 ^ 1 * (2377 ^ 1 * (97373 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_2377 (by decide +kernel) <|
    tests_mul prime_97373 (by decide +kernel) tests_one

lemma prime_527437279 : Nat.Prime 527437279 := by
  apply certified_prime 527437279 3 (by decide) (by decide +kernel)
  rw [show 527437279 - 1 =
    2 ^ 1 * (3 ^ 3 * (83 ^ 1 * (117679 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_83 (by decide +kernel) <|
    tests_mul prime_117679 (by decide +kernel) tests_one

lemma prime_1392629621 : Nat.Prime 1392629621 := by
  apply certified_prime 1392629621 2 (by decide) (by decide +kernel)
  rw [show 1392629621 - 1 =
    2 ^ 2 * (5 ^ 1 * (163 ^ 1 * (631 ^ 1 * (677 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_163 (by decide +kernel) <|
    tests_mul prime_631 (by decide +kernel) <|
    tests_mul prime_677 (by decide +kernel) tests_one

lemma prime_1706946457 : Nat.Prime 1706946457 := by
  apply certified_prime 1706946457 7 (by decide) (by decide +kernel)
  rw [show 1706946457 - 1 =
    2 ^ 3 * (3 ^ 1 * (37 ^ 1 * (647 ^ 1 * (2971 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_37 (by decide +kernel) <|
    tests_mul prime_647 (by decide +kernel) <|
    tests_mul prime_2971 (by decide +kernel) tests_one

lemma prime_115809964541 : Nat.Prime 115809964541 := by
  apply certified_prime 115809964541 3 (by decide) (by decide +kernel)
  rw [show 115809964541 - 1 =
    2 ^ 2 * (5 ^ 1 * (163 ^ 1 * (35524529 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_163 (by decide +kernel) <|
    tests_mul prime_35524529 (by decide +kernel) tests_one

lemma prime_271381738129 : Nat.Prime 271381738129 := by
  apply certified_prime 271381738129 7 (by decide) (by decide +kernel)
  rw [show 271381738129 - 1 =
    2 ^ 4 * (3 ^ 1 * (5081 ^ 1 * (1112731 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5081 (by decide +kernel) <|
    tests_mul prime_1112731 (by decide +kernel) tests_one

lemma prime_403862590091 : Nat.Prime 403862590091 := by
  apply certified_prime 403862590091 2 (by decide) (by decide +kernel)
  rw [show 403862590091 - 1 =
    2 ^ 1 * (5 ^ 1 * (29 ^ 1 * (1392629621 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_29 (by decide +kernel) <|
    tests_mul prime_1392629621 (by decide +kernel) tests_one

lemma prime_807725180183 : Nat.Prime 807725180183 := by
  apply certified_prime 807725180183 5 (by decide) (by decide +kernel)
  rw [show 807725180183 - 1 =
    2 ^ 1 * (403862590091 ^ 1 * 1) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_403862590091 (by decide +kernel) tests_one

lemma prime_123482560884923 : Nat.Prime 123482560884923 := by
  apply certified_prime 123482560884923 2 (by decide) (by decide +kernel)
  rw [show 123482560884923 - 1 =
    2 ^ 1 * (19 ^ 1 * (61 ^ 1 * (101 ^ 1 * (527437279 ^ 1 * 1)))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_19 (by decide +kernel) <|
    tests_mul prime_61 (by decide +kernel) <|
    tests_mul prime_101 (by decide +kernel) <|
    tests_mul prime_527437279 (by decide +kernel) tests_one

lemma prime_134748144082420369 : Nat.Prime 134748144082420369 := by
  apply certified_prime 134748144082420369 11 (by decide) (by decide +kernel)
  rw [show 134748144082420369 - 1 =
    2 ^ 4 * (3 ^ 1 * (53 ^ 2 * (73 ^ 1 * (89 ^ 1 * (2693 ^ 1 * (57119 ^ 1 * 1)))))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_53 (by decide +kernel) <|
    tests_mul prime_73 (by decide +kernel) <|
    tests_mul prime_89 (by decide +kernel) <|
    tests_mul prime_2693 (by decide +kernel) <|
    tests_mul prime_57119 (by decide +kernel) tests_one

lemma prime_158686891875729521 : Nat.Prime 158686891875729521 := by
  apply certified_prime 158686891875729521 3 (by decide) (by decide +kernel)
  rw [show 158686891875729521 - 1 =
    2 ^ 4 * (5 ^ 1 * (1162067 ^ 1 * (1706946457 ^ 1 * 1))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_1162067 (by decide +kernel) <|
    tests_mul prime_1706946457 (by decide +kernel) tests_one

lemma prime_711411321274834021 : Nat.Prime 711411321274834021 := by
  apply certified_prime 711411321274834021 2 (by decide) (by decide +kernel)
  rw [show 711411321274834021 - 1 =
    2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (139 ^ 1 * (184271 ^ 1 * (462911243 ^ 1 * 1))))) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_3 (by decide +kernel) <|
    tests_mul prime_5 (by decide +kernel) <|
    tests_mul prime_139 (by decide +kernel) <|
    tests_mul prime_184271 (by decide +kernel) <|
    tests_mul prime_462911243 (by decide +kernel) tests_one

lemma prime_48239835581506492103 : Nat.Prime 48239835581506492103 := by
  apply certified_prime 48239835581506492103 5 (by decide) (by decide +kernel)
  rw [show 48239835581506492103 - 1 =
    2 ^ 1 * (179 ^ 1 * (134748144082420369 ^ 1 * 1)) by decide]
  exact tests_mul prime_2 (by decide +kernel) <|
    tests_mul prime_179 (by decide +kernel) <|
    tests_mul prime_134748144082420369 (by decide +kernel) tests_one

lemma sd_3111 {p a b c : ℕ}
    (hp : Nat.Prime p) (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
    (h₁ : Nat.Coprime (p ^ 3) a) (h₂ : Nat.Coprime (p ^ 3 * a) b)
    (h₃ : Nat.Coprime (p ^ 3 * a * b) c) : sd (p ^ 3 * a * b * c) = 270 := by
  rw [sd_mul h₃, sd_mul h₂, sd_mul h₁, sd_prime_pow hp, sd_prime ha, sd_prime hb, sd_prime hc]

lemma sd_241 {p q a : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : Nat.Prime a)
    (h₁ : Nat.Coprime (p ^ 2) (q ^ 4)) (h₂ : Nat.Coprime (p ^ 2 * q ^ 4) a) :
    sd (p ^ 2 * q ^ 4 * a) = 270 := by
  rw [sd_mul h₂, sd_mul h₁, sd_prime_pow hp, sd_prime_pow hq, sd_prime ha]

/-- All eight factorizations give the same sum. -/
theorem sd_witness (i : ℕ) (hi : i < 8) : sd (15629706728408103441368 + i) = 270 := by
  interval_cases i
  · rw [show 15629706728408103441368 + 0 = 2 ^ 3 * 68711 * 245521 * 115809964541 by decide]
    exact sd_3111 prime_2 prime_68711 prime_245521 prime_115809964541
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 1 = 7 ^ 3 * 3 * 123007 * 123482560884923 by decide]
    exact sd_3111 prime_7 prime_3 prime_123007 prime_123482560884923
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 2 = 13 ^ 3 * 2 * 5 * 711411321274834021 by decide]
    exact sd_3111 prime_13 prime_2 prime_5 prime_711411321274834021
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 3 = 31 ^ 3 * 153059 * 1216087 * 2818657 by decide]
    exact sd_3111 prime_31 prime_153059 prime_1216087 prime_2818657
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 4 = 2 ^ 2 * 3 ^ 4 * 48239835581506492103 by decide]
    exact sd_241 prime_2 prime_3 prime_48239835581506492103
      (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 5 = 17 ^ 3 * 61 * 64567 * 807725180183 by decide]
    exact sd_3111 prime_17 prime_61 prime_64567 prime_807725180183
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 6 = 11 ^ 3 * 2 * 37 * 158686891875729521 by decide]
    exact sd_3111 prime_11 prime_2 prime_37 prime_158686891875729521
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show 15629706728408103441368 + 7 = 5 ^ 3 * 3 * 153581513 * 271381738129 by decide]
    exact sd_3111 prime_5 prime_3 prime_153581513 prime_271381738129
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem leastRunSd_bounds : 1 ≤ leastRunSd 8 ∧ leastRunSd 8 ≤ 15629706728408103441368 := by
  let S := {k : ℕ | 1 ≤ k ∧ ∀ i < 8, sd (k + i) = sd k}
  have hK : 15629706728408103441368 ∈ S := by
    refine ⟨by decide, fun i hi => ?_⟩
    exact (sd_witness i hi).trans (by simpa using (sd_witness 0 (by decide)).symm)
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨15629706728408103441368, hK⟩
  exact ⟨hmin.1, Nat.sInf_le hK⟩

/-- A positive exponent transfers along equality of the multisets. -/
lemma exponent_of_sig_eq {a b p : ℕ} (h : sig a = sig b)
    (hp : 0 < a.factorization p) : ∃ q, b.factorization q = a.factorization p := by
  have hm : p ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hp.ne'
  have ha : a.factorization p ∈ sig a :=
    Multiset.mem_map.mpr ⟨p, hm, rfl⟩
  rw [h] at ha
  obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp ha
  exact ⟨q, hq⟩

lemma offset_mod_eight (m r : ℕ) (hr : r < 8) : ∃ j < 8, (m + j) % 8 = r := by
  by_cases h : m % 8 ≤ r
  · exact ⟨r - m % 8, by omega, by omega⟩
  · exact ⟨8 + r - m % 8, by omega, by omega⟩

/-- The residues 4 and 0 mod 8 force two exponents in each signature. -/
theorem twoCube_of_sigRun {m : ℕ} (hm : 1 ≤ m)
    (hs : ∀ i < 8, sig (m + i) = sig m) :
    ∀ i < 8, (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q) := by
  obtain ⟨j, hj, hj4⟩ := offset_mod_eight m 4 (by decide)
  obtain ⟨k, hk, hk0⟩ := offset_mod_eight m 0 (by decide)
  have hj2 : 2 ≤ (m + j).factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega), Nat.dvd_iff_mod_eq_zero]
    change (m + j) % 4 = 0
    omega
  have hj3 : ¬ 3 ≤ (m + j).factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega), Nat.dvd_iff_mod_eq_zero]
    change ¬ (m + j) % 8 = 0
    omega
  have hk3 : 3 ≤ (m + k).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_iff_mod_eq_zero.mpr hk0)
  intro i hi
  obtain ⟨p, hp⟩ := exponent_of_sig_eq (p := 2) ((hs j hj).trans (hs i hi).symm) (by omega)
  obtain ⟨q, hq⟩ := exponent_of_sig_eq (p := 2) ((hs k hk).trans (hs i hi).symm) (by omega)
  exact ⟨⟨p, by omega⟩, ⟨q, by omega⟩⟩

/-- Separating the two minima only requires an exclusion up to the witness. -/
theorem main_of_exclusion
    (excludeRun : ∀ m : ℕ, 1 ≤ m → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
      (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)) :
    ∃ n : ℕ, 1 ≤ n ∧ leastRunSd n ≠ A034173 n := by
  refine ⟨8, by decide, ?_⟩
  obtain ⟨hlo, hhi⟩ := leastRunSd_bounds
  let S := {m : ℕ | 1 ≤ m ∧ ∀ i < 8, sig (m + i) = sig m}
  change leastRunSd 8 ≠ sInf S
  rcases S.eq_empty_or_nonempty with he | hn
  · rw [he, Nat.sInf_empty]
    omega
  · have hmin : sInf S ∈ S := Nat.sInf_mem hn
    have hgt : 15629706728408103441368 < sInf S := by
      apply lt_of_not_ge
      intro hle
      exact excludeRun (sInf S) hmin.1 hle (twoCube_of_sigRun hmin.1 hmin.2)
    exact ne_of_lt (lt_of_le_of_lt hhi hgt)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280074.main := by
  intro h₁ h₂
  apply main_of_exclusion
  intro m hm hK
  by_cases h : m ≤ 7814853364204051720684
  · exact h₁ m hm h
  · exact h₂ m (by omega) hK

end OMA.R_oeis_a280074_R1
