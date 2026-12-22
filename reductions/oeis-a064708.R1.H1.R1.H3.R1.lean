import OMAReductions.R_oeis_a064708_R1_H1_R1

-- Coprime interior of the offset-5 window. Proved here: the five algebraic cofactors are
-- prime powers, and none of them is a square, so an even exponent is impossible.
-- Left open: an odd perfect power of exponent at least 3, and the case where all five are prime.
-- Credit: @eskrishnaram-ai

namespace OMA.R_oeis_a064708_R1_H1_R1_H3_R1

open OMA.R_oeis_a064708_R1

/-- Odd perfect power: a coprime window does not make any constrained cofactor an m^k with k at least 3. -/
def H1 : Prop := ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
  Nat.gcd a b = 1 → (∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2) →
  ¬ ∃ m k : ℕ, 2 ≤ m ∧ 3 ≤ k ∧ (2 ^ (a - 1) * 3 ^ b - 1 = m ^ k ∨
    2 ^ (a - 1) * 3 ^ b + 1 = m ^ k ∨ 2 ^ a * 3 ^ (b - 1) - 1 = m ^ k ∨
    2 ^ a * 3 ^ (b - 1) + 1 = m ^ k ∨ 2 ^ (a - 2) * 3 ^ b - 1 = m ^ k)

/-- All-prime constellation: five prime cofactors do not give a coprime window. -/
def H2 : Prop := ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
  Nat.gcd a b = 1 → (2 ^ (a - 1) * 3 ^ b - 1).Prime →
  (2 ^ (a - 1) * 3 ^ b + 1).Prime → (2 ^ a * 3 ^ (b - 1) - 1).Prime →
  (2 ^ a * 3 ^ (b - 1) + 1).Prime → (2 ^ (a - 2) * 3 ^ b - 1).Prime →
  ¬ ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2

lemma sq_mod_four_ne_three (y : ℕ) : y ^ 2 % 4 ≠ 3 := by
  have hmod : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num

lemma one_le_two_three (u v : ℕ) : 1 ≤ 2 ^ u * 3 ^ v := by
  calc
    1 = 1 * 1 := by norm_num
    _ ≤ 2 ^ u * 3 ^ v :=
      Nat.mul_le_mul (Nat.one_le_pow u 2 (by decide)) (Nat.one_le_pow v 3 (by decide))

lemma not_square_minus {u v y : ℕ} (hu : 2 ≤ u) (h : y ^ 2 = 2 ^ u * 3 ^ v - 1) : False := by
  have h4 : 4 ∣ 2 ^ u := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hu
    refine ⟨2 ^ k, ?_⟩
    rw [hk, pow_add]
    norm_num
  have hdvd : 4 ∣ 2 ^ u * 3 ^ v := dvd_mul_of_dvd_left h4 _
  have hpos : 1 ≤ 2 ^ u * 3 ^ v := one_le_two_three u v
  have hmod : (2 ^ u * 3 ^ v - 1) % 4 = 3 := by
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have : t = 0 := by omega
      simp [ht, this] at hpos
    have : 2 ^ u * 3 ^ v - 1 = 4 * (t - 1) + 3 := by
      rw [ht]
      omega
    rw [this, Nat.add_mod, Nat.mul_mod]
    norm_num
  rw [← h] at hmod
  exact sq_mod_four_ne_three y hmod

lemma three_pow_mod_eight_two_mul (k : ℕ) : 3 ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma three_pow_mod_eight_succ (k : ℕ) : 3 ^ (2 * k + 1) % 8 = 3 := by
  rw [pow_add, pow_one, Nat.mul_mod, three_pow_mod_eight_two_mul]

/-- The only solutions of `3 ^ d - 1 = 2 ^ m` with `d ≥ 1` are `(1, 1)` and `(2, 3)`. -/
lemma three_pow_sub_one_eq_two_pow {d m : ℕ} (hd : 1 ≤ d) (h : 3 ^ d - 1 = 2 ^ m) :
    (d = 1 ∧ m = 1) ∨ (d = 2 ∧ m = 3) := by
  have h3 : 3 ≤ 3 ^ d := by
    calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hm : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, pow_zero] at h
    omega
  by_cases hd1 : d = 1
  · subst hd1
    have hm1 : 2 ^ m = 2 ^ 1 := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) hm1⟩
  · have hd2 : 2 ≤ d := by omega
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have hml : m ≤ 2 := by omega
      interval_cases m
      · rw [pow_one] at h
        have hle : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
        have : 3 ^ d = 3 ^ 1 := by
          have : 3 ^ d = 3 := by omega
          simp [pow_one, this]
        exact hd1 (Nat.pow_right_injective (by decide : 1 < 3) this)
      · have : (2 : ℕ) ^ 2 = 4 := by norm_num
        rw [this] at h
        have hle : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
        have h9 : 9 ≤ 3 ^ d := by
          calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd2
        omega
    have h8 : 8 ∣ 2 ^ m := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm3
      refine ⟨2 ^ k, ?_⟩
      rw [hk, pow_add]
      norm_num
    have hmod : 3 ^ d % 8 = 1 := by
      have hdvd : 8 ∣ 3 ^ d - 1 := by rwa [h]
      obtain ⟨t, ht⟩ := hdvd
      have : 3 ^ d = 8 * t + 1 := by omega
      rw [this, Nat.add_mod, Nat.mul_mod]
      norm_num
    have hdvd2 : 2 ∣ d := by
      by_contra hnd
      have hodd : Odd d := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hnd)
      obtain ⟨k, hk⟩ := hodd
      have : 3 ^ d % 8 = 3 := by simpa [hk] using three_pow_mod_eight_succ k
      omega
    obtain ⟨e, he⟩ := hdvd2
    have he1 : 1 ≤ e := by omega
    have hprod : (3 ^ e - 1) * (3 ^ e + 1) = 3 ^ d - 1 := by
      have h1 : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
      have hsq : 1 ≤ 3 ^ (2 * e) := Nat.one_le_pow (2 * e) 3 (by decide)
      have hid : (3 ^ e - 1) * (3 ^ e + 1) = 3 ^ (2 * e) - 1 := by
        zify [h1, hsq]
        ring
      rw [he]
      exact hid
    rw [h] at hprod
    have hd1p : 3 ^ e - 1 ∣ 2 ^ m := ⟨3 ^ e + 1, hprod.symm⟩
    have hd2p : 3 ^ e + 1 ∣ 2 ^ m := ⟨3 ^ e - 1, by rw [mul_comm]; exact hprod.symm⟩
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd1p
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd2p
    have hrs : r < s := by
      have hlt : 3 ^ e - 1 < 3 ^ e + 1 := by
        have hle : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
        omega
      rw [hr, hs] at hlt
      by_contra hle
      have hsr : s ≤ r := by omega
      exact Nat.lt_irrefl (2 ^ r)
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hsr))
    have hdiff : 2 ^ s - 2 ^ r = 2 := by
      have hle : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
      rw [← hs, ← hr]
      omega
    have hsplit : 2 ^ s - 2 ^ r = 2 ^ r * (2 ^ (s - r) - 1) := by
      have hsle : r ≤ s := le_of_lt hrs
      calc
        2 ^ s - 2 ^ r = 2 ^ r * 2 ^ (s - r) - 2 ^ r := by
          rw [← pow_add, Nat.add_sub_of_le hsle]
        _ = 2 ^ r * (2 ^ (s - r) - 1) := by
          simpa [mul_one] using (Nat.mul_sub (2 ^ r) (2 ^ (s - r)) 1).symm
    have hmul : 2 ^ r * (2 ^ (s - r) - 1) = 2 := by rw [← hsplit, hdiff]
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      rw [this, pow_zero] at hr
      have : 3 ≤ 3 ^ e := by
        calc
          3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he1
      omega
    have hr_eq : r = 1 := by
      have hd2r : 2 ^ r ∣ 2 ^ 1 := by
        refine ⟨2 ^ (s - r) - 1, ?_⟩
        simpa [pow_one] using hmul.symm
      obtain ⟨k, hk, heqk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd2r
      have : r = k := Nat.pow_right_injective (by decide : 1 < 2) heqk
      omega
    have hsr1 : s - r = 1 := by
      have hmul2 : 2 * (2 ^ (s - r) - 1) = 2 := by
        simpa [hr_eq, pow_one] using hmul
      have hsub : 2 ^ (s - r) - 1 = 1 := by
        have : 2 * (2 ^ (s - r) - 1) = 2 * 1 := by simpa [mul_one] using hmul2
        exact Nat.mul_left_cancel (by decide : 0 < 2) this
      have hle : 1 ≤ 2 ^ (s - r) := Nat.one_le_pow (s - r) 2 (by decide)
      have : 2 ^ (s - r) = 2 ^ 1 := by
        rw [pow_one]
        omega
      exact Nat.pow_right_injective (by decide : 1 < 2) this
    have he_eq : e = 1 := by
      have hsub : 3 ^ e - 1 = 2 := by simpa [hr_eq, pow_one] using hr
      have hle : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
      have heq3 : 3 ^ e = 3 := by omega
      have : 3 ^ e = 3 ^ 1 := by simpa [pow_one] using heq3
      exact Nat.pow_right_injective (by decide : 1 < 3) this
    have hs_eq : s = 2 := by
      have : s = r + (s - r) := by omega
      omega
    have hm_eq : m = 3 := by
      have heq : 2 ^ m = 2 ^ (r + s) := by
        rw [pow_add, ← hr, ← hs, hprod]
      have : m = r + s := Nat.pow_right_injective (by decide : 1 < 2) heq
      omega
    have hd_eq : d = 2 := by rw [he, he_eq]
    exact Or.inr ⟨hd_eq, hm_eq⟩

lemma fac_two (u v : ℕ) : (2 ^ u * 3 ^ v).factorization 2 = u := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp [Finsupp.add_apply]

lemma fac_three (u v : ℕ) : (2 ^ u * 3 ^ v).factorization 3 = v := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp [Finsupp.add_apply]

lemma fac_other {u v p : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (2 ^ u * 3 ^ v).factorization p = 0 := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp [Finsupp.add_apply, hp2, hp3]

lemma eq_two_three_pow {n a2 a3 : ℕ} (hn : n ≠ 0) (h2 : n.factorization 2 = a2)
    (h3 : n.factorization 3 = a3) (ho : ∀ p, p ≠ 2 → p ≠ 3 → n.factorization p = 0) :
    n = 2 ^ a2 * 3 ^ a3 := by
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  intro p
  by_cases hp2 : p = 2
  · subst hp2
    rw [h2, fac_two]
  · by_cases hp3 : p = 3
    · subst hp3
      rw [h3, fac_three]
    · rw [ho p hp2 hp3, fac_other hp2 hp3]

lemma fac_coprime_zero {A B p : ℕ} (_hA : A ≠ 0) (_hB : B ≠ 0) (hcop : Nat.Coprime A B) :
    A.factorization p = 0 ∨ B.factorization p = 0 := by
  by_contra h
  push Not at h
  have hAp : p.Prime := by
    by_contra hp
    exact h.1 (Nat.factorization_eq_zero_of_not_prime _ hp)
  have hBp : p.Prime := by
    by_contra hp
    exact h.2 (Nat.factorization_eq_zero_of_not_prime _ hp)
  have hAd : p ∣ A := by
    by_contra hd
    exact h.1 (Nat.factorization_eq_zero_of_not_dvd hd)
  have hBd : p ∣ B := by
    by_contra hd
    exact h.2 (Nat.factorization_eq_zero_of_not_dvd hd)
  have hgcd : p ∣ Nat.gcd A B := Nat.dvd_gcd hAd hBd
  rw [hcop] at hgcd
  exact Nat.Prime.not_dvd_one hAp hgcd

lemma two_three_split {A B u v : ℕ} (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (h : A * B = 2 ^ u * 3 ^ v) :
    (A = 2 ^ u ∧ B = 3 ^ v) ∨ (A = 3 ^ v ∧ B = 2 ^ u) ∨ (A = 1 ∧ B = 2 ^ u * 3 ^ v) ∨
      (A = 2 ^ u * 3 ^ v ∧ B = 1) := by
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have hfac : (A * B).factorization = A.factorization + B.factorization :=
    Nat.factorization_mul hA0 hB0
  have h2sum : A.factorization 2 + B.factorization 2 = u := by
    have hEq : (A * B).factorization 2 = (A.factorization + B.factorization) 2 :=
      congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    rw [h, fac_two, Finsupp.add_apply] at hEq
    exact hEq.symm
  have h3sum : A.factorization 3 + B.factorization 3 = v := by
    have hEq : (A * B).factorization 3 = (A.factorization + B.factorization) 3 :=
      congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    rw [h, fac_three, Finsupp.add_apply] at hEq
    exact hEq.symm
  have hother (p : ℕ) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      A.factorization p = 0 ∧ B.factorization p = 0 := by
    have hEq : (A * B).factorization p = (A.factorization + B.factorization) p :=
      congrArg (fun f : ℕ →₀ ℕ => f p) hfac
    rw [h, fac_other hp2 hp3, Finsupp.add_apply] at hEq
    omega
  have hd2 := fac_coprime_zero hA0 hB0 hcop (p := 2)
  have hd3 := fac_coprime_zero hA0 hB0 hcop (p := 3)
  have hAeq : A = 2 ^ A.factorization 2 * 3 ^ A.factorization 3 :=
    eq_two_three_pow hA0 rfl rfl fun p hp2 hp3 => (hother p hp2 hp3).1
  have hBeq : B = 2 ^ B.factorization 2 * 3 ^ B.factorization 3 :=
    eq_two_three_pow hB0 rfl rfl fun p hp2 hp3 => (hother p hp2 hp3).2
  rcases hd2 with hA2 | hB2 <;> rcases hd3 with hA3 | hB3
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simpa [hA2, hA3] using hAeq
    · have hb2 : B.factorization 2 = u := by simpa [hA2] using h2sum
      have hb3 : B.factorization 3 = v := by simpa [hA3] using h3sum
      simpa [hb2, hb3] using hBeq
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · have ha3 : A.factorization 3 = v := by simpa [hB3] using h3sum
      simpa [hA2, ha3] using hAeq
    · have hb2 : B.factorization 2 = u := by simpa [hA2] using h2sum
      simpa [hb2, hB3] using hBeq
  · refine Or.inl ⟨?_, ?_⟩
    · have ha2 : A.factorization 2 = u := by simpa [hB2] using h2sum
      simpa [ha2, hA3] using hAeq
    · have hb3 : B.factorization 3 = v := by simpa [hA3] using h3sum
      simpa [hB2, hb3] using hBeq
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · have ha2 : A.factorization 2 = u := by simpa [hB2] using h2sum
      have ha3 : A.factorization 3 = v := by simpa [hB3] using h3sum
      simpa [ha2, ha3] using hAeq
    · simpa [hB2, hB3] using hBeq

lemma not_square_plus {u v y : ℕ} (hu : 12 ≤ u) (hv : 12 ≤ v)
    (h : y ^ 2 = 2 ^ u * 3 ^ v + 1) : False := by
  have hy0 : y ≠ 0 := by
    intro hy
    simp [hy] at h
  have hy1 : 1 ≤ y := by omega
  have hprod0 : (y - 1) * (y + 1) = y ^ 2 - 1 := by
    have hsq : 1 ≤ y ^ 2 := by
      calc
        1 = 1 ^ 2 := by norm_num
        _ ≤ y ^ 2 := Nat.pow_le_pow_left hy1 2
    zify [hy1, hsq]
    ring
  have hprod : (y - 1) * (y + 1) = 2 ^ u * 3 ^ v := by
    have : y ^ 2 - 1 = 2 ^ u * 3 ^ v := by omega
    rw [hprod0, this]
  have hyodd : y % 2 = 1 := by
    have hmod : y ^ 2 % 2 = 1 := by
      rw [h, Nat.add_mod, Nat.mul_mod]
      have : 2 ^ u % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      rw [this]
      norm_num
    have : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases this with he | ho
    · rw [Nat.pow_mod, he] at hmod
      norm_num at hmod
    · exact ho
  have h2a : 2 ∣ y - 1 := by omega
  have h2b : 2 ∣ y + 1 := by omega
  obtain ⟨A, hA⟩ := h2a
  obtain ⟨B, hB⟩ := h2b
  have hBA : B = A + 1 := by
    have : y + 1 = y - 1 + 2 := by omega
    rw [hA, hB] at this
    omega
  have hAB : A * B = 2 ^ (u - 2) * 3 ^ v := by
    have h4 : 4 * (A * B) = 2 ^ u * 3 ^ v := by
      calc
        4 * (A * B) = (2 * A) * (2 * B) := by ring
        _ = (y - 1) * (y + 1) := by rw [← hA, ← hB]
        _ = 2 ^ u * 3 ^ v := hprod
    have hpow : 2 ^ u = 4 * 2 ^ (u - 2) := by
      have : u = 2 + (u - 2) := by omega
      rw [this, pow_add]
      norm_num
    rw [hpow, mul_assoc] at h4
    exact Nat.mul_left_cancel (by norm_num) h4
  have hApos : 0 < A := by
    by_contra h0
    have : A = 0 := by omega
    simp [this] at hAB
  have hBpos : 0 < B := by
    rw [hBA]
    omega
  have hcop : Nat.Coprime A B := by
    rw [hBA]
    exact (Nat.coprime_self_add_right).2 (Nat.coprime_one_right A)
  rcases two_three_split hApos hBpos hcop hAB with hcase | hcase | hcase | hcase
  · rcases hcase with ⟨hAp, hBp⟩
    have : 3 ^ v - 1 = 2 ^ (u - 2) := by
      have : 3 ^ v = 2 ^ (u - 2) + 1 := by
        rw [← hBp, hBA, hAp]
      omega
    have hsol := three_pow_sub_one_eq_two_pow (by omega : 1 ≤ v) this
    omega
  · rcases hcase with ⟨hAp, hBp⟩
    have : 3 ^ v + 1 = 2 ^ (u - 2) := by
      rw [← hAp, ← hBA, hBp]
    have := catalan_a this
    omega
  · rcases hcase with ⟨hAp, hBp⟩
    have hB2 : B = 2 := by
      rw [hBA, hAp]
    rw [hBp] at hB2
    have h6 : 6 ≤ 2 ^ (u - 2) * 3 ^ v := by
      calc
        6 = 2 * 3 := by norm_num
        _ = 2 ^ 1 * 3 ^ 1 := by norm_num
        _ ≤ 2 ^ (u - 2) * 3 ^ v :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ u - 2))
            (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ v))
    omega
  · rcases hcase with ⟨_, hBp⟩
    rw [hBA] at hBp
    omega

lemma mul_three_sub {a b : ℕ} (hb : 1 ≤ b) :
    3 * (2 ^ a * 3 ^ (b - 1) - 1) = 2 ^ a * 3 ^ b - 3 := by
  have hpow : 3 * (2 ^ a * 3 ^ (b - 1)) = 2 ^ a * 3 ^ b := by
    rw [show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb]]
    ring
  rw [Nat.mul_sub, hpow, mul_one]

lemma mul_three_add {a b : ℕ} (hb : 1 ≤ b) :
    3 * (2 ^ a * 3 ^ (b - 1) + 1) = 2 ^ a * 3 ^ b + 3 := by
  have hpow : 3 * (2 ^ a * 3 ^ (b - 1)) = 2 ^ a * 3 ^ b := by
    rw [show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb]]
    ring
  calc
    3 * (2 ^ a * 3 ^ (b - 1) + 1) = 3 * (2 ^ a * 3 ^ (b - 1)) + 3 := by ring
    _ = 2 ^ a * 3 ^ b + 3 := by rw [hpow]

lemma mul_two_sub {a b : ℕ} (ha : 1 ≤ a) :
    2 * (2 ^ (a - 1) * 3 ^ b - 1) = 2 ^ a * 3 ^ b - 2 := by
  have hpow : 2 * (2 ^ (a - 1) * 3 ^ b) = 2 ^ a * 3 ^ b := by
    rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel ha]]
    ring
  rw [Nat.mul_sub, hpow, mul_one]

lemma mul_two_add {a b : ℕ} (ha : 1 ≤ a) :
    2 * (2 ^ (a - 1) * 3 ^ b + 1) = 2 ^ a * 3 ^ b + 2 := by
  have hpow : 2 * (2 ^ (a - 1) * 3 ^ b) = 2 ^ a * 3 ^ b := by
    rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel ha]]
    ring
  calc
    2 * (2 ^ (a - 1) * 3 ^ b + 1) = 2 * (2 ^ (a - 1) * 3 ^ b) + 2 := by ring
    _ = 2 ^ a * 3 ^ b + 2 := by rw [hpow]

lemma mul_four_sub {a b : ℕ} (ha : 2 ≤ a) :
    4 * (2 ^ (a - 2) * 3 ^ b - 1) = 2 ^ a * 3 ^ b - 4 := by
  have hpow : 4 * (2 ^ (a - 2) * 3 ^ b) = 2 ^ a * 3 ^ b := by
    have ha2 : a = (a - 2) + 2 := by omega
    rw [show 2 ^ a = 2 ^ (a - 2) * 4 by rw [ha2, pow_add]; norm_num]
    ring
  rw [Nat.mul_sub, hpow, mul_one]

lemma coprime_three_sub {a b : ℕ} (hb : 2 ≤ b) :
    Nat.Coprime 3 (2 ^ a * 3 ^ (b - 1) - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have hmod : 2 ^ a * 3 ^ (b - 1) % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 1 ≤ 2 ^ a * 3 ^ (b - 1) := one_le_two_three a (b - 1)
  have : (2 ^ a * 3 ^ (b - 1) - 1) % 3 = 2 := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have : t = 0 := by omega
      simp [ht, this] at hpos
    have : 2 ^ a * 3 ^ (b - 1) - 1 = 3 * (t - 1) + 2 := by
      rw [ht]
      omega
    rw [this, Nat.add_mod, Nat.mul_mod]
    norm_num
  have : (2 ^ a * 3 ^ (b - 1) - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

lemma coprime_three_add {a b : ℕ} (hb : 2 ≤ b) :
    Nat.Coprime 3 (2 ^ a * 3 ^ (b - 1) + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have hmod : (2 ^ a * 3 ^ (b - 1) + 1) % 3 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod]
    have : 3 ^ (b - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    rw [this]
    norm_num
  have : (2 ^ a * 3 ^ (b - 1) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

lemma coprime_two_sub {a b : ℕ} (ha : 2 ≤ a) : Nat.Coprime 2 (2 ^ (a - 1) * 3 ^ b - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hd
  have hpos : 1 ≤ 2 ^ (a - 1) * 3 ^ b := one_le_two_three (a - 1) b
  have hmod : (2 ^ (a - 1) * 3 ^ b - 1) % 2 = 1 := by
    have he : 2 ∣ 2 ^ (a - 1) * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨t, ht⟩ := he
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have : t = 0 := by omega
      simp [ht, this] at hpos
    have : 2 ^ (a - 1) * 3 ^ b - 1 = 2 * (t - 1) + 1 := by
      rw [ht]
      omega
    rw [this, Nat.add_mod, Nat.mul_mod]
    norm_num
  have : (2 ^ (a - 1) * 3 ^ b - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

lemma coprime_two_add {a b : ℕ} (ha : 2 ≤ a) : Nat.Coprime 2 (2 ^ (a - 1) * 3 ^ b + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hd
  have hmod : (2 ^ (a - 1) * 3 ^ b + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod]
    have : 2 ^ (a - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [this]
    norm_num
  have : (2 ^ (a - 1) * 3 ^ b + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

lemma coprime_four_sub {a b : ℕ} (ha : 3 ≤ a) : Nat.Coprime (2 ^ (a - 2) * 3 ^ b - 1) 4 := by
  have h2 : Nat.Coprime (2 ^ (a - 2) * 3 ^ b - 1) 2 := by
    rw [Nat.coprime_comm]
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have hpos : 1 ≤ 2 ^ (a - 2) * 3 ^ b := one_le_two_three (a - 2) b
    have hmod : (2 ^ (a - 2) * 3 ^ b - 1) % 2 = 1 := by
      have he : 2 ∣ 2 ^ (a - 2) * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      obtain ⟨t, ht⟩ := he
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        simp [ht, this] at hpos
      have : 2 ^ (a - 2) * 3 ^ b - 1 = 2 * (t - 1) + 1 := by
        rw [ht]
        omega
      rw [this, Nat.add_mod, Nat.mul_mod]
      norm_num
    have : (2 ^ (a - 2) * 3 ^ b - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  exact h2.pow_right 2

lemma cofactor_gt_one_sub {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : 1 < 2 ^ u * 3 ^ v - 1 := by
  have h4 : 4 ≤ 2 ^ u * 3 ^ v := by
    have h2 : 2 ≤ 2 ^ u := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    have h3 : 2 ≤ 3 ^ v := by
      calc
        2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    calc
      4 = 2 * 2 := by norm_num
      _ ≤ 2 ^ u * 3 ^ v := Nat.mul_le_mul h2 h3
  omega

lemma cofactor_gt_one_add {u v : ℕ} : 1 < 2 ^ u * 3 ^ v + 1 := by
  calc
    1 < 2 := by norm_num
    _ = 1 + 1 := by norm_num
    _ ≤ 2 ^ u * 3 ^ v + 1 := Nat.add_le_add_right (one_le_two_three u v) 1

lemma prime_or_ge3 {n : ℕ} (hcard : n.primeFactors.card = 1) (hsq : ∀ y, y ^ 2 ≠ n) :
    n.Prime ∨ ∃ m k, 2 ≤ m ∧ 3 ≤ k ∧ n = m ^ k := by
  obtain ⟨p, hpset⟩ := Finset.card_eq_one.mp hcard
  have hmem : p ∈ n.primeFactors := by simp [hpset]
  obtain ⟨hp, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hmem
  have heq := pow_of_card_one hp hdvd hn0 hcard
  set e := n.factorization p
  have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).1 hdvd
  by_cases heven : Even e
  · obtain ⟨t, ht⟩ := heven.two_dvd
    have : n = (p ^ t) ^ 2 := by
      rw [heq, ht, mul_comm, pow_mul]
    exact (hsq (p ^ t) this.symm).elim
  · have hodd : Odd e := Nat.not_even_iff_odd.mp heven
    obtain ⟨t, ht⟩ := hodd
    by_cases ht0 : t = 0
    · left
      have heone : e = 1 := by rw [ht, ht0]; norm_num
      simpa [heq, heone, pow_one] using hp
    · right
      refine ⟨p, e, Nat.Prime.two_le hp, ?_, heq⟩
      omega

lemma cofactors_card {a b : ℕ} (ha : 13 ≤ a) (hb : 13 ≤ b)
    (hW : ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2) :
    (2 ^ (a - 1) * 3 ^ b - 1).primeFactors.card = 1 ∧
      (2 ^ (a - 1) * 3 ^ b + 1).primeFactors.card = 1 ∧
      (2 ^ a * 3 ^ (b - 1) - 1).primeFactors.card = 1 ∧
      (2 ^ a * 3 ^ (b - 1) + 1).primeFactors.card = 1 ∧
      (2 ^ (a - 2) * 3 ^ b - 1).primeFactors.card = 1 := by
  have hN : 8 ≤ 2 ^ a * 3 ^ b := by
    have h2 : 8 ≤ 2 ^ a := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      8 = 8 * 1 := by norm_num
      _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul h2 (Nat.one_le_pow _ _ (by norm_num))
  have hcSub : (2 ^ a * 3 ^ (b - 1) - 1).primeFactors.card = 1 := by
    have heq : 2 ^ a * 3 ^ b - 5 + 2 = 3 * (2 ^ a * 3 ^ (b - 1) - 1) := by
      have : 2 ^ a * 3 ^ b - 5 + 2 = 2 ^ a * 3 ^ b - 3 := by omega
      rw [this, mul_three_sub (by omega)]
    have hx : 1 < 2 ^ a * 3 ^ (b - 1) - 1 := cofactor_gt_one_sub (by omega) (by omega)
    exact pp_of_coprime_mul (by rw [mul_comm]; exact heq.symm) (coprime_three_sub (by omega)).symm hx
      (by norm_num) (hW 2 (by norm_num))
  have hcAdd : (2 ^ a * 3 ^ (b - 1) + 1).primeFactors.card = 1 := by
    have heq : 2 ^ a * 3 ^ b - 5 + 8 = 3 * (2 ^ a * 3 ^ (b - 1) + 1) := by
      have : 2 ^ a * 3 ^ b - 5 + 8 = 2 ^ a * 3 ^ b + 3 := by omega
      rw [this, mul_three_add (by omega)]
    have hx : 1 < 2 ^ a * 3 ^ (b - 1) + 1 := cofactor_gt_one_add
    exact pp_of_coprime_mul (by rw [mul_comm]; exact heq.symm) (coprime_three_add (by omega)).symm hx
      (by norm_num) (hW 8 (by norm_num))
  have hbSub : (2 ^ (a - 1) * 3 ^ b - 1).primeFactors.card = 1 := by
    have heq : 2 ^ a * 3 ^ b - 5 + 3 = 2 * (2 ^ (a - 1) * 3 ^ b - 1) := by
      have : 2 ^ a * 3 ^ b - 5 + 3 = 2 ^ a * 3 ^ b - 2 := by omega
      rw [this, mul_two_sub (by omega)]
    have hx : 1 < 2 ^ (a - 1) * 3 ^ b - 1 := cofactor_gt_one_sub (by omega) (by omega)
    exact pp_of_coprime_mul (by rw [mul_comm]; exact heq.symm) (coprime_two_sub (by omega)).symm hx
      (by norm_num) (hW 3 (by norm_num))
  have hbAdd : (2 ^ (a - 1) * 3 ^ b + 1).primeFactors.card = 1 := by
    have heq : 2 ^ a * 3 ^ b - 5 + 7 = 2 * (2 ^ (a - 1) * 3 ^ b + 1) := by
      have : 2 ^ a * 3 ^ b - 5 + 7 = 2 ^ a * 3 ^ b + 2 := by omega
      rw [this, mul_two_add (by omega)]
    have hx : 1 < 2 ^ (a - 1) * 3 ^ b + 1 := cofactor_gt_one_add
    exact pp_of_coprime_mul (by rw [mul_comm]; exact heq.symm) (coprime_two_add (by omega)).symm hx
      (by norm_num) (hW 7 (by norm_num))
  have hdSub : (2 ^ (a - 2) * 3 ^ b - 1).primeFactors.card = 1 := by
    have heq : 2 ^ a * 3 ^ b - 5 + 1 = 4 * (2 ^ (a - 2) * 3 ^ b - 1) := by
      have : 2 ^ a * 3 ^ b - 5 + 1 = 2 ^ a * 3 ^ b - 4 := by omega
      rw [this, mul_four_sub (by omega)]
    have hx : 1 < 2 ^ (a - 2) * 3 ^ b - 1 := cofactor_gt_one_sub (by omega) (by omega)
    exact pp_of_coprime_mul (by rw [mul_comm]; exact heq.symm) (coprime_four_sub (by omega)) hx
      (by norm_num) (hW 1 (by norm_num))
  exact ⟨hbSub, hbAdd, hcSub, hcAdd, hdSub⟩

lemma not_sq_cofactors {a b : ℕ} (ha : 13 ≤ a) (hb : 13 ≤ b) :
    (∀ y, y ^ 2 ≠ 2 ^ (a - 1) * 3 ^ b - 1) ∧
      (∀ y, y ^ 2 ≠ 2 ^ (a - 1) * 3 ^ b + 1) ∧
      (∀ y, y ^ 2 ≠ 2 ^ a * 3 ^ (b - 1) - 1) ∧
      (∀ y, y ^ 2 ≠ 2 ^ a * 3 ^ (b - 1) + 1) ∧
      (∀ y, y ^ 2 ≠ 2 ^ (a - 2) * 3 ^ b - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact not_square_minus (by omega : 2 ≤ a - 1) hy
  · intro y hy
    exact not_square_plus (by omega : 12 ≤ a - 1) (by omega : 12 ≤ b) hy
  · intro y hy
    exact not_square_minus (by omega : 2 ≤ a) hy
  · intro y hy
    exact not_square_plus (by omega : 12 ≤ a) (by omega : 12 ≤ b - 1) hy
  · intro y hy
    exact not_square_minus (by omega : 2 ≤ a - 2) hy

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1_H1_R1.H3 := by
  intro hOdd hAll a b ha hb ha12 hb12 hg hW
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := cofactors_card ha hb hW
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := not_sq_cofactors ha hb
  have pack (h : ∃ m k, 2 ≤ m ∧ 3 ≤ k ∧
      (2 ^ (a - 1) * 3 ^ b - 1 = m ^ k ∨ 2 ^ (a - 1) * 3 ^ b + 1 = m ^ k ∨
        2 ^ a * 3 ^ (b - 1) - 1 = m ^ k ∨ 2 ^ a * 3 ^ (b - 1) + 1 = m ^ k ∨
          2 ^ (a - 2) * 3 ^ b - 1 = m ^ k)) : False :=
    hOdd a b ha hb ha12 hb12 hg hW h
  rcases prime_or_ge3 hc1 hs1 with h1 | ⟨m, k, hm, hk, heq⟩
  · rcases prime_or_ge3 hc2 hs2 with h2 | ⟨m, k, hm, hk, heq⟩
    · rcases prime_or_ge3 hc3 hs3 with h3 | ⟨m, k, hm, hk, heq⟩
      · rcases prime_or_ge3 hc4 hs4 with h4 | ⟨m, k, hm, hk, heq⟩
        · rcases prime_or_ge3 hc5 hs5 with h5 | ⟨m, k, hm, hk, heq⟩
          · exact hAll a b ha hb ha12 hb12 hg h1 h2 h3 h4 h5 hW
          · exact pack ⟨m, k, hm, hk, Or.inr (Or.inr (Or.inr (Or.inr heq)))⟩
        · exact pack ⟨m, k, hm, hk, Or.inr (Or.inr (Or.inr (Or.inl heq)))⟩
      · exact pack ⟨m, k, hm, hk, Or.inr (Or.inr (Or.inl heq))⟩
    · exact pack ⟨m, k, hm, hk, Or.inr (Or.inl heq)⟩
  · exact pack ⟨m, k, hm, hk, Or.inl heq⟩

end OMA.R_oeis_a064708_R1_H1_R1_H3_R1
