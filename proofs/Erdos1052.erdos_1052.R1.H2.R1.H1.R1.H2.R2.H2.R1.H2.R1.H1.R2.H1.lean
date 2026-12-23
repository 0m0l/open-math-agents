import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R2

-- Credit: @para1lel

/-!
Each excluded dyadic exponent d admits a prime divisor of 1 + z^d from which
a chain of prime divisors of successors reaches some p ≠ 5 with 3 or 5 dividing
p + 1. We can always use 5 as an additional seed, since a ≡ 2 modulo 4.
Using the two distinct reachable primes 5 and p therefore supplies two copies
of 3 (from 5 + 1 and p + 1), or two copies of 5 (from 5 itself and p + 1).

The larger initial divisors were found using FactorDB. The primality certificates
below use Lucas's criterion, with binary modular exponentiation in the kernel.
-/

namespace DyadicChains

private def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    if e = 0 then 1 else
      let b := modPow p a k (e / 2)
      b * b * (if e % 2 = 0 then 1 else a) % p

private lemma cast_modPow (p a k e : ℕ) (hlt : e < 2 ^ k) :
    (modPow p a k e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    simp [this, modPow]
  | succ k ih =>
    rw [modPow]
    split
    · subst e; simp
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (e / 2)
        (by rw [pow_succ] at hlt; omega), ← sq, ← pow_mul]
      split
      · rw [Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]
      · rw [← pow_succ, show e / 2 * 2 + 1 = e by omega]

private def Primes : List ℕ → Prop
  | [] => True
  | r :: rs => r.Prime ∧ Primes rs

private lemma mem_factors {q : ℕ} (hq : q.Prime) (rs : List ℕ) (hr : Primes rs)
    (hd : q ∣ rs.prod) : q ∈ rs := by
  induction rs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rw [Primes] at hr
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hr.1).mp h))
    · exact List.mem_cons_of_mem _ (ih hr.2 h)

private def lucasCheck (p a k : ℕ) (rs : List ℕ) : Prop :=
  1 < p ∧ p - 1 < 2 ^ k ∧ p - 1 ∣ rs.prod ^ k ∧ modPow p a k (p - 1) = 1 ∧
    rs.all (fun q => decide (modPow p a k ((p - 1) / q) % p ≠ 1)) = true

private lemma certify (p a k : ℕ) (rs : List ℕ) (hpr : Primes rs)
    (h : lucasCheck p a k rs) : p.Prime := by
  obtain ⟨hp, hlt, hf, hpow, hqs⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_modPow p a k (p - 1) hlt, hpow, Nat.cast_one]
  intro q hq hdiv heq
  have hmem := mem_factors hq rs hpr (hq.dvd_of_dvd_pow (hdiv.trans hf))
  have hne := of_decide_eq_true (List.all_eq_true.mp hqs q hmem)
  rw [← cast_modPow p a k _ ((Nat.div_le_self _ _).trans_lt hlt), ← Nat.cast_one (R := ZMod p)] at heq
  have hc := (ZMod.natCast_eq_natCast_iff ..).mp heq
  exact hne (Eq.trans hc (Nat.mod_eq_of_lt hp))

private def Reach (z d p : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 5 * (1 + z ^ d) ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p

private lemma seed {z d r : ℕ} (hp : r.Prime)
    (h : r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ^ d) : Reach z d r :=
  ⟨r, hp, h.1, h.2.1, dvd_mul_of_dvd_right h.2.2 5, .refl⟩

private lemma step {z d p q : ℕ} (hr : Reach z d p) (hp : q.Prime)
    (h : q ≠ 2 ∧ q ≠ z ∧ q ∣ p + 1) : Reach z d q := by
  obtain ⟨r, h1, h2, h3, h4, path⟩ := hr
  exact ⟨r, h1, h2, h3, h4, path.tail ⟨hp, h⟩⟩

private def Blocked (z k : ℕ) : Prop :=
  ∃ p : ℕ, Reach z (2 ^ k) p ∧ p ≠ 5 ∧ (3 ∣ p + 1 ∨ 5 ∣ p + 1)

private lemma five_seed {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have he : a = 4 * (a / 4) + 2 := by omega
  have h := (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow (a / 4)
  rw [one_pow] at h
  rw [← Nat.modEq_zero_iff_dvd, he, pow_add, pow_mul]
  exact ((h.mul_right (2 ^ 2)).add_right 1).trans (by decide)

/-- Either 3 or 5 occurs twice in the product with F = {p,5}. -/
private lemma promote {z a e : ℕ} (hz : 5 < z) (ha : a % 4 = 2)
    (noSquare : ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
      ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
        ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1))
    (k : ℕ) (hd : 2 ^ k ∣ e) (block : Blocked z k) : 2 ^ (k + 1) ∣ e := by
  obtain ⟨w, hw⟩ := hd
  rcases Nat.even_or_odd w with ⟨t, ht⟩ | ho
  · exact ⟨t, by rw [hw, ht, pow_succ, mul_assoc, two_mul]⟩
  obtain ⟨p, hr, hp, hc⟩ := block
  have allReach : ∀ x ∈ ({p, 5} : Finset ℕ), Reach z (2 ^ k) x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr
    · exact ⟨5, by decide, by decide, hz.ne, dvd_mul_right _ _, .refl⟩
  have no := noSquare (2 ^ k) w (by positivity) ho hw 5 (five_seed ha) {p, 5} allReach
  rw [Finset.prod_pair hp] at no
  exfalso
  rcases hc with h | h
  · apply no 3 (by decide) (by decide) (by omega)
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h (by decide : 3 ∣ 5 + 1)) _
  · apply no 5 (by decide) (by decide) hz.ne
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)

/- The Lucas certificates are ordered by their primes, so each citation of
a factor of p − 1 refers to an earlier certificate. -/

private lemma prime_2 : Nat.Prime 2 := by norm_num
private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_17 : Nat.Prime 17 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_23 : Nat.Prime 23 := by norm_num
private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_41 : Nat.Prime 41 := by norm_num
private lemma prime_43 : Nat.Prime 43 := by norm_num
private lemma prime_47 : Nat.Prime 47 := by norm_num
private lemma prime_59 : Nat.Prime 59 := by norm_num
private lemma prime_61 : Nat.Prime 61 := by norm_num
private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_73 : Nat.Prime 73 := by norm_num
private lemma prime_79 : Nat.Prime 79 := by norm_num
private lemma prime_83 : Nat.Prime 83 := by norm_num
private lemma prime_103 : Nat.Prime 103 := by norm_num
private lemma prime_113 : Nat.Prime 113 := by norm_num
private lemma prime_127 : Nat.Prime 127 := by norm_num
private lemma prime_137 : Nat.Prime 137 := by norm_num
private lemma prime_149 : Nat.Prime 149 := by norm_num
private lemma prime_157 : Nat.Prime 157 := by norm_num
private lemma prime_167 : Nat.Prime 167 := by norm_num
private lemma prime_173 : Nat.Prime 173 := by norm_num
private lemma prime_181 : Nat.Prime 181 := by norm_num
private lemma prime_191 : Nat.Prime 191 := by norm_num
private lemma prime_199 : Nat.Prime 199 := by norm_num
private lemma prime_233 : Nat.Prime 233 := by norm_num
private lemma prime_251 : Nat.Prime 251 := by norm_num
private lemma prime_257 : Nat.Prime 257 := by norm_num
private lemma prime_269 : Nat.Prime 269 := by norm_num
private lemma prime_307 : Nat.Prime 307 := by norm_num
private lemma prime_311 : Nat.Prime 311 := by norm_num
private lemma prime_367 : Nat.Prime 367 := by norm_num
private lemma prime_373 : Nat.Prime 373 := by norm_num
private lemma prime_397 : Nat.Prime 397 := by norm_num
private lemma prime_401 : Nat.Prime 401 := by norm_num
private lemma prime_467 : Nat.Prime 467 := by norm_num
private lemma prime_523 : Nat.Prime 523 := by norm_num
private lemma prime_571 : Nat.Prime 571 := by norm_num
private lemma prime_631 : Nat.Prime 631 := by norm_num
private lemma prime_661 : Nat.Prime 661 := by norm_num
private lemma prime_709 : Nat.Prime 709 := by norm_num
private lemma prime_743 : Nat.Prime 743 := by norm_num
private lemma prime_769 : Nat.Prime 769 := by norm_num
private lemma prime_883 : Nat.Prime 883 := by norm_num

private lemma prime_1171 : Nat.Prime 1171 :=
  certify 1171 2 11 [2, 3, 5, 13]
    ⟨prime_2, prime_3, prime_5, prime_13, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1409 : Nat.Prime 1409 :=
  certify 1409 3 11 [2, 11]
    ⟨prime_2, prime_11, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_2971 : Nat.Prime 2971 :=
  certify 2971 10 12 [2, 3, 5, 11]
    ⟨prime_2, prime_3, prime_5, prime_11, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_3329 : Nat.Prime 3329 :=
  certify 3329 3 12 [2, 13]
    ⟨prime_2, prime_13, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_3769 : Nat.Prime 3769 :=
  certify 3769 7 12 [2, 3, 157]
    ⟨prime_2, prime_3, prime_157, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_4889 : Nat.Prime 4889 :=
  certify 4889 3 13 [2, 13, 47]
    ⟨prime_2, prime_13, prime_47, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_6229 : Nat.Prime 6229 :=
  certify 6229 2 13 [2, 3, 173]
    ⟨prime_2, prime_3, prime_173, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_7417 : Nat.Prime 7417 :=
  certify 7417 5 13 [2, 3, 103]
    ⟨prime_2, prime_3, prime_103, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_7537 : Nat.Prime 7537 :=
  certify 7537 7 13 [2, 3, 157]
    ⟨prime_2, prime_3, prime_157, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_7681 : Nat.Prime 7681 :=
  certify 7681 17 13 [2, 3, 5]
    ⟨prime_2, prime_3, prime_5, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_12583 : Nat.Prime 12583 :=
  certify 12583 5 14 [2, 3, 233]
    ⟨prime_2, prime_3, prime_233, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_15073 : Nat.Prime 15073 :=
  certify 15073 5 14 [2, 3, 157]
    ⟨prime_2, prime_3, prime_157, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_15361 : Nat.Prime 15361 :=
  certify 15361 7 14 [2, 3, 5]
    ⟨prime_2, prime_3, prime_5, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_17203 : Nat.Prime 17203 :=
  certify 17203 2 15 [2, 3, 47, 61]
    ⟨prime_2, prime_3, prime_47, prime_61, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_18049 : Nat.Prime 18049 :=
  certify 18049 13 15 [2, 3, 47]
    ⟨prime_2, prime_3, prime_47, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_18433 : Nat.Prime 18433 :=
  certify 18433 5 15 [2, 3]
    ⟨prime_2, prime_3, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_19319 : Nat.Prime 19319 :=
  certify 19319 11 15 [2, 13, 743]
    ⟨prime_2, prime_13, prime_743, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_19819 : Nat.Prime 19819 :=
  certify 19819 3 15 [2, 3, 367]
    ⟨prime_2, prime_3, prime_367, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_25409 : Nat.Prime 25409 :=
  certify 25409 3 15 [2, 397]
    ⟨prime_2, prime_397, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_29669 : Nat.Prime 29669 :=
  certify 29669 2 15 [2, 7417]
    ⟨prime_2, prime_7417, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_30187 : Nat.Prime 30187 :=
  certify 30187 5 15 [2, 3, 13, 43]
    ⟨prime_2, prime_3, prime_13, prime_43, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_36097 : Nat.Prime 36097 :=
  certify 36097 5 16 [2, 3, 47]
    ⟨prime_2, prime_3, prime_47, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_38639 : Nat.Prime 38639 :=
  certify 38639 29 16 [2, 19319]
    ⟨prime_2, prime_19319, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_39113 : Nat.Prime 39113 :=
  certify 39113 3 16 [2, 4889]
    ⟨prime_2, prime_4889, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_51283 : Nat.Prime 51283 :=
  certify 51283 2 16 [2, 3, 7, 11, 37]
    ⟨prime_2, prime_3, prime_7, prime_11, prime_37, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_51329 : Nat.Prime 51329 :=
  certify 51329 3 16 [2, 401]
    ⟨prime_2, prime_401, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_56489 : Nat.Prime 56489 :=
  certify 56489 3 16 [2, 23, 307]
    ⟨prime_2, prime_23, prime_307, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_65537 : Nat.Prime 65537 :=
  certify 65537 3 17 [2]
    ⟨prime_2, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_146477 : Nat.Prime 146477 :=
  certify 146477 2 18 [2, 11, 3329]
    ⟨prime_2, prime_11, prime_3329, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_151681 : Nat.Prime 151681 :=
  certify 151681 11 18 [2, 3, 5, 79]
    ⟨prime_2, prime_3, prime_5, prime_79, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_156901 : Nat.Prime 156901 :=
  certify 156901 6 18 [2, 3, 5, 523]
    ⟨prime_2, prime_3, prime_5, prime_523, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_158003 : Nat.Prime 158003 :=
  certify 158003 2 18 [2, 13, 59, 103]
    ⟨prime_2, prime_13, prime_59, prime_103, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_184417 : Nat.Prime 184417 :=
  certify 184417 10 18 [2, 3, 17, 113]
    ⟨prime_2, prime_3, prime_17, prime_113, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_205133 : Nat.Prime 205133 :=
  certify 205133 2 18 [2, 51283]
    ⟨prime_2, prime_51283, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_286721 : Nat.Prime 286721 :=
  certify 286721 11 19 [2, 5, 7]
    ⟨prime_2, prime_5, prime_7, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_2190329 : Nat.Prime 2190329 :=
  certify 2190329 6 22 [2, 7, 39113]
    ⟨prime_2, prime_7, prime_39113, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_2197703 : Nat.Prime 2197703 :=
  certify 2197703 5 22 [2, 13, 181, 467]
    ⟨prime_2, prime_13, prime_181, prime_467, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_15190529 : Nat.Prime 15190529 :=
  certify 15190529 3 24 [2, 29669]
    ⟨prime_2, prime_29669, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_23258113 : Nat.Prime 23258113 :=
  certify 23258113 17 25 [2, 3, 67, 113]
    ⟨prime_2, prime_3, prime_67, prime_113, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_46146251 : Nat.Prime 46146251 :=
  certify 46146251 6 26 [2, 5, 19, 29, 67]
    ⟨prime_2, prime_5, prime_19, prime_29, prime_67, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_592476821 : Nat.Prime 592476821 :=
  certify 592476821 7 30 [2, 5, 13, 59, 2971]
    ⟨prime_2, prime_5, prime_13, prime_59, prime_2971, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_880232449 : Nat.Prime 880232449 :=
  certify 880232449 7 30 [2, 3, 23, 6229]
    ⟨prime_2, prime_3, prime_23, prime_6229, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1184953643 : Nat.Prime 1184953643 :=
  certify 1184953643 2 31 [2, 592476821]
    ⟨prime_2, prime_592476821, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1209139201 : Nat.Prime 1209139201 :=
  certify 1209139201 31 31 [2, 3, 5, 41]
    ⟨prime_2, prime_3, prime_5, prime_41, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1691123713 : Nat.Prime 1691123713 :=
  certify 1691123713 7 31 [2, 3, 17203]
    ⟨prime_2, prime_3, prime_17203, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1760464897 : Nat.Prime 1760464897 :=
  certify 1760464897 5 31 [2, 3, 23, 6229]
    ⟨prime_2, prime_3, prime_23, prime_6229, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1761796163 : Nat.Prime 1761796163 :=
  certify 1761796163 2 31 [2, 7, 73, 137, 12583]
    ⟨prime_2, prime_7, prime_73, prime_137, prime_12583, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_2191178753 : Nat.Prime 2191178753 :=
  certify 2191178753 3 32 [2, 7, 29, 83, 127]
    ⟨prime_2, prime_7, prime_29, prime_83, prime_127, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_3523592327 : Nat.Prime 3523592327 :=
  certify 3523592327 5 32 [2, 1761796163]
    ⟨prime_2, prime_1761796163, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_6115414751 : Nat.Prime 6115414751 :=
  certify 6115414751 19 33 [2, 5, 167, 146477]
    ⟨prime_2, prime_5, prime_167, prime_146477, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_7686743777 : Nat.Prime 7686743777 :=
  certify 7686743777 3 33 [2, 1171, 205133]
    ⟨prime_2, prime_1171, prime_205133, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_29616504833 : Nat.Prime 29616504833 :=
  certify 29616504833 3 35 [2, 56489]
    ⟨prime_2, prime_56489, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_3141385388033 : Nat.Prime 3141385388033 :=
  certify 3141385388033 3 42 [2, 127, 571, 661]
    ⟨prime_2, prime_127, prime_571, prime_661, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_150292432920577 : Nat.Prime 150292432920577 :=
  certify 150292432920577 5 48 [2, 3, 6115414751]
    ⟨prime_2, prime_3, prime_6115414751, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_181688942081191 : Nat.Prime 181688942081191 :=
  certify 181688942081191 3 48 [2, 3, 5, 19, 269, 1184953643]
    ⟨prime_2, prime_3, prime_5, prime_19, prime_269, prime_1184953643, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_459565845280093 : Nat.Prime 459565845280093 :=
  certify 459565845280093 2 49 [2, 3, 17, 41, 158003, 38639]
    ⟨prime_2, prime_3, prime_17, prime_41, prime_158003, prime_38639, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_9509784532697089 : Nat.Prime 9509784532697089 :=
  certify 9509784532697089 31 54 [2, 3, 191, 631, 19819]
    ⟨prime_2, prime_3, prime_191, prime_631, prime_19819, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_24218746606094333 : Nat.Prime 24218746606094333 :=
  certify 24218746606094333 2 55 [2, 31, 25409, 7686743777]
    ⟨prime_2, prime_31, prime_25409, prime_7686743777, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_316955440822738177 : Nat.Prime 316955440822738177 :=
  certify 316955440822738177 5 59 [2, 3, 19, 156901, 46146251]
    ⟨prime_2, prime_3, prime_19, prime_156901, prime_46146251, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1486811410142377153 : Nat.Prime 1486811410142377153 :=
  certify 1486811410142377153 5 61 [2, 3, 2197703, 3523592327]
    ⟨prime_2, prime_3, prime_2197703, prime_3523592327, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_432205133115497383153 : Nat.Prime 432205133115497383153 :=
  certify 432205133115497383153 5 69 [2, 3, 7, 311, 459565845280093]
    ⟨prime_2, prime_3, prime_7, prime_311, prime_459565845280093, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_668960152470852980519 : Nat.Prime 668960152470852980519 :=
  certify 668960152470852980519 11 70 [2, 11, 29, 199, 181688942081191]
    ⟨prime_2, prime_11, prime_29, prime_199, prime_181688942081191, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_72019615177179018262963851313153 : Nat.Prime 72019615177179018262963851313153 :=
  certify 72019615177179018262963851313153 5 106 [2, 3, 2190329, 668960152470852980519]
    ⟨prime_2, prime_3, prime_2190329, prime_668960152470852980519, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma prime_1578535964835518545627495431146947018052208210150401 : Nat.Prime 1578535964835518545627495431146947018052208210150401 :=
  certify 1578535964835518545627495431146947018052208210150401 3 171 [2, 5, 13, 17, 883, 30187, 24218746606094333, 432205133115497383153]
    ⟨prime_2, prime_5, prime_13, prime_17, prime_883, prime_30187, prime_24218746606094333, prime_432205133115497383153, trivial⟩
    (by unfold lucasCheck; decide +kernel)

private lemma block_11_3 : Blocked 11 3 :=
  ⟨17, seed (z := 11) (d := 2 ^ 3) prime_17 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_4 : Blocked 11 4 :=
  ⟨51329, seed (z := 11) (d := 2 ^ 4) prime_51329 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_5 : Blocked 11 5 :=
  ⟨257, seed (z := 11) (d := 2 ^ 5) prime_257 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_6 : Blocked 11 6 :=
  ⟨251, step (seed (z := 11) (d := 2 ^ 6) prime_316955440822738177 (by decide +kernel))
      prime_251 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_7 : Blocked 11 7 :=
  ⟨23, step (step (seed (z := 11) (d := 2 ^ 7) prime_15361 (by decide +kernel))
      prime_7681 (by decide +kernel))
      prime_23 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_8 : Blocked 11 8 :=
  ⟨15190529, seed (z := 11) (d := 2 ^ 8) prime_15190529 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_9 : Blocked 11 9 :=
  ⟨1578535964835518545627495431146947018052208210150401, seed (z := 11) (d := 2 ^ 9) prime_1578535964835518545627495431146947018052208210150401 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_10 : Blocked 11 10 :=
  ⟨880232449, step (seed (z := 11) (d := 2 ^ 10) prime_1760464897 (by decide +kernel))
      prime_880232449 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_11 : Blocked 11 11 :=
  ⟨23, step (seed (z := 11) (d := 2 ^ 11) prime_1691123713 (by decide +kernel))
      prime_23 (by decide +kernel),
    by decide +kernel⟩

private lemma block_11_12 : Blocked 11 12 :=
  ⟨167, step (seed (z := 11) (d := 2 ^ 12) prime_72019615177179018262963851313153 (by decide +kernel))
      prime_167 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_3 : Blocked 17 3 :=
  ⟨41, step (seed (z := 17) (d := 2 ^ 3) prime_184417 (by decide +kernel))
      prime_41 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_4 : Blocked 17 4 :=
  ⟨257, seed (z := 17) (d := 2 ^ 4) prime_257 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_5 : Blocked 17 5 :=
  ⟨1409, seed (z := 17) (d := 2 ^ 5) prime_1409 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_6 : Blocked 17 6 :=
  ⟨769, seed (z := 17) (d := 2 ^ 6) prime_769 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_7 : Blocked 17 7 :=
  ⟨3329, seed (z := 17) (d := 2 ^ 7) prime_3329 (by decide +kernel),
    by decide +kernel⟩

private lemma block_17_8 : Blocked 17 8 :=
  ⟨11, step (step (seed (z := 17) (d := 2 ^ 8) prime_150292432920577 (by decide +kernel))
      prime_373 (by decide +kernel))
      prime_11 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_3 : Blocked 19 3 :=
  ⟨3769, step (step (seed (z := 19) (d := 2 ^ 3) prime_15073 (by decide +kernel))
      prime_7537 (by decide +kernel))
      prime_3769 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_4 : Blocked 19 4 :=
  ⟨11, step (seed (z := 19) (d := 2 ^ 4) prime_1486811410142377153 (by decide +kernel))
      prime_11 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_5 : Blocked 19 5 :=
  ⟨149, step (seed (z := 19) (d := 2 ^ 5) prime_151681 (by decide +kernel))
      prime_149 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_6 : Blocked 19 6 :=
  ⟨18049, step (seed (z := 19) (d := 2 ^ 6) prime_36097 (by decide +kernel))
      prime_18049 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_7 : Blocked 19 7 :=
  ⟨257, seed (z := 19) (d := 2 ^ 7) prime_257 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_8 : Blocked 19 8 :=
  ⟨11, step (seed (z := 19) (d := 2 ^ 8) prime_23258113 (by decide +kernel))
      prime_11 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_9 : Blocked 19 9 :=
  ⟨2191178753, seed (z := 19) (d := 2 ^ 9) prime_2191178753 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_10 : Blocked 19 10 :=
  ⟨709, step (seed (z := 19) (d := 2 ^ 10) prime_18433 (by decide +kernel))
      prime_709 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_11 : Blocked 19 11 :=
  ⟨286721, seed (z := 19) (d := 2 ^ 11) prime_286721 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_12 : Blocked 19 12 :=
  ⟨3141385388033, seed (z := 19) (d := 2 ^ 12) prime_3141385388033 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_13 : Blocked 19 13 :=
  ⟨9509784532697089, seed (z := 19) (d := 2 ^ 13) prime_9509784532697089 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_14 : Blocked 19 14 :=
  ⟨65537, seed (z := 19) (d := 2 ^ 14) prime_65537 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_15 : Blocked 19 15 :=
  ⟨47, step (seed (z := 19) (d := 2 ^ 15) prime_1209139201 (by decide +kernel))
      prime_47 (by decide +kernel),
    by decide +kernel⟩

private lemma block_19_16 : Blocked 19 16 :=
  ⟨29616504833, seed (z := 19) (d := 2 ^ 16) prime_29616504833 (by decide +kernel),
    by decide +kernel⟩

end DyadicChains

open DyadicChains

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro z hz a e _ h3 ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have up := promote (z := z) (by omega) ha hs
  rcases hz with rfl | rfl | rfl
  · have h4 := up 3 h3 block_11_3
    have h5 := up 4 h4 block_11_4
    have h6 := up 5 h5 block_11_5
    have h7 := up 6 h6 block_11_6
    have h8 := up 7 h7 block_11_7
    have h9 := up 8 h8 block_11_8
    have h10 := up 9 h9 block_11_9
    have h11 := up 10 h10 block_11_10
    have h12 := up 11 h11 block_11_11
    exact up 12 h12 block_11_12
  · have h4 := up 3 h3 block_17_3
    have h5 := up 4 h4 block_17_4
    have h6 := up 5 h5 block_17_5
    have h7 := up 6 h6 block_17_6
    have h8 := up 7 h7 block_17_7
    exact up 8 h8 block_17_8
  · have h4 := up 3 h3 block_19_3
    have h5 := up 4 h4 block_19_4
    have h6 := up 5 h5 block_19_5
    have h7 := up 6 h6 block_19_6
    have h8 := up 7 h7 block_19_7
    have h9 := up 8 h8 block_19_8
    have h10 := up 9 h9 block_19_9
    have h11 := up 10 h10 block_19_10
    have h12 := up 11 h11 block_19_11
    have h13 := up 12 h12 block_19_12
    have h14 := up 13 h13 block_19_13
    have h15 := up 14 h14 block_19_14
    have h16 := up 15 h15 block_19_15
    exact up 16 h16 block_19_16

