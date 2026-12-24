import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

-- Credit: @Cylonyx

/-!
# Restrict the prime support of the odd bases

For smooth summands, use the specialization of von Känel–Matschke's
S-unit database D1 to two proper powers with a power-of-two sum.
Theorem B of arXiv:1605.06079 gives completeness of D1. The filter to
this specialization leaves the single row (169, 343, 512).
The argument excludes that row because 13 divides 169 but 13³ does not.
The existing short-height and prime-residue certificates constrain the nonsmooth case.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R2

private def primeAt (i : Fin 7) : ℕ :=
  (![5, 7, 11, 13, 17, 19, 23] : Fin 7 → ℕ) i

private theorem short_prime_index {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h24 : r < 24) :
    ∃ i, primeAt i = r := by
  interval_cases r <;> first | decide | norm_num at hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem short_table :
    ∀ (a : Fin 13) (b : Fin 4) (i j : Fin 7), i < j →
      let s := (2 * a.val + 3) ^ primeAt i + (2 * b.val + 3) ^ primeAt j
      s ≠ 2 ^ s.log2 := by decide

private theorem no_short_output {a b p q k : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq7 : 7 ≤ q)
    (hk : k < 24) : a ^ p + b ^ q ≠ 2 ^ k := by
  intro heq
  have haPow : a ^ p < 2 ^ k := by
    have := pow_pos (by omega : 0 < b) q
    omega
  have hbPow : b ^ q < 2 ^ k := by
    have := pow_pos (by omega : 0 < a) p
    omega
  have hkPow : (2 : ℕ) ^ k < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hk
  have ha28 : a < 28 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 5
    have hpow' := Nat.pow_le_pow_right (by omega : 0 < a) hp5
    omega
  have hb11 : b < 11 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 7
    have hpow' := Nat.pow_le_pow_right (by omega : 0 < b) hq7
    omega
  have hqk : q < k := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 ≤ b) q) hbPow
  obtain ⟨i, hi⟩ := short_prime_index hp hp5 (by omega)
  obtain ⟨j, hj⟩ := short_prime_index hq (by omega) (by omega)
  have increasing_index : ∀ i j : Fin 7, primeAt i < primeAt j → i < j := by decide
  have hi_lt_j : i < j := increasing_index i j (by simpa only [hi, hj] using hpq)
  let a' : Fin 13 := ⟨(a - 3) / 2, by omega⟩
  let b' : Fin 4 := ⟨(b - 3) / 2, by omega⟩
  have ha' : 2 * a'.val + 3 = a := by dsimp [a']; omega
  have hb' : 2 * b'.val + 3 = b := by dsimp [b']; omega
  have htable := short_table a' b' i j hi_lt_j
  dsimp only at htable
  rw [ha', hb', hi, hj, heq, Nat.log2_two_pow] at htable
  exact htable rfl

private def cubicPrimeAt (i : Fin 6) : ℕ :=
  (![11, 13, 17, 19, 23, 29] : Fin 6 → ℕ) i

private theorem cubic_prime_index {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (h31 : q < 31) :
    ∃ i, cubicPrimeAt i = q := by
  interval_cases q <;> first | decide | norm_num at hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Kernel evaluation traverses the table of base, prime, and height combinations.
private theorem cubic_short_table :
    ∀ (i : Fin 6) (b : Fin 9) (k : Fin 48),
      let d := 2 ^ k.val - (2 * b.val + 3) ^ cubicPrimeAt i
      0 < d → (Nat.nthRoot 3 d) ^ 3 ≠ d := by decide

/-- Verify all odd-base cubic sums with prime exponent at least 11 and output below 2⁴⁸. -/
private theorem no_short_cubic_output {a b q k : ℕ} (ha : 0 < a) (hb : 3 ≤ b)
    (hbo : b % 2 = 1) (hq : q.Prime) (hq11 : 11 ≤ q)
    (hk : k < 48) : a ^ 3 + b ^ q ≠ 2 ^ k := by
  intro he
  have ha3 : 0 < a ^ 3 := pow_pos ha _
  have hbq : b ^ q < 2 ^ k := by omega
  have hheight : (2 : ℕ) ^ k < 2 ^ 48 := Nat.pow_lt_pow_right (by decide) hk
  have hb21 : b < 21 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 11
    have h2 := Nat.pow_le_pow_right (by omega : 0 < b) hq11
    norm_num at h1 hheight
    omega
  have hq31 : q < 31 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h
    have h2 := Nat.pow_le_pow_left hb q
    norm_num at h1 hheight
    omega
  obtain ⟨i, hi⟩ := cubic_prime_index hq hq11 hq31
  let j : Fin 9 := ⟨(b - 3) / 2, by omega⟩
  have hj : 2 * j.val + 3 = b := by dsimp [j]; omega
  have hd : (2 : ℕ) ^ k - b ^ q = a ^ 3 := by omega
  have htable := cubic_short_table i j ⟨k, hk⟩
  dsimp only at htable
  rw [hj, hi, hd, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at htable
  exact htable ha3 rfl


private theorem three_dvd_dyadic_cube_height {a b q k : ℕ} (hq : 2 ≤ q) (hb : 3 ∣ b)
    (he : a ^ 3 + b ^ q = 2 ^ k) : 3 ∣ k := by
  have hb2 : 9 ∣ b ^ 2 := by
    obtain ⟨t, rfl⟩ := hb
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ (3 : ℕ) ^ 2) _
  have hbq : 9 ∣ b ^ q := by
    rw [show q = 2 + (q - 2) by omega, pow_add]
    exact dvd_mul_of_dvd_left hb2 _
  have hc := congrArg (fun n : ℕ => (n : ZMod 9)) he
  push_cast at hc
  have hb0 : (b : ZMod 9) ^ q = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hbq
  have hperiod : (2 : ZMod 9) ^ k = (2 : ZMod 9) ^ (k % 6) := by
    conv_lhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul,
      show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, mul_one]
  rw [hb0, add_zero, hperiod] at hc
  have table : ∀ (x : ZMod 9) (i : Fin 6), x ^ 3 = (2 : ZMod 9) ^ i.val →
      i.val % 3 = 0 := by decide
  have hmod := table (a : ZMod 9) ⟨k % 6, Nat.mod_lt _ (by decide)⟩ hc
  change k % 6 % 3 = 0 at hmod
  omega

private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

/-- The 53-smooth database classification for this power-of-two slice. -/
def H1 : Prop :=
  ∀ u v k : ℕ, 8 ≤ u → u ≤ v → 3 < k → u.Coprime v → u + v = 2 ^ k →
    (∀ r : ℕ, r.Prime → r ∣ u * v → r ≤ 53) →
    (∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ u = m ^ e) →
    (∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ v = m ^ e) →
    u = 169 ∧ v = 343 ∧ 2 ^ k = 512

/-- A hypothetical solution outside the 53-smooth slice. -/
def H2 : Prop :=
  ∀ {a b p q k : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → 3 < k → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → 24 ≤ k → (p = 3 → 48 ≤ k) →
    (∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r) →
    (p = 3 → 3 ∣ b → 3 ∣ k) →
    (¬ p ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → p ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / p) = 1) →
    (¬ q ∣ k → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → q ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1) →
    a ^ p + b ^ q ≠ 2 ^ k

private theorem pow_at_least_eight {a n : ℕ} (ha : 2 ≤ a) (hn : 3 ≤ n) :
    8 ≤ a ^ n := by
  calc
    8 = (2 : ℕ) ^ 3 := by decide
    _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
    _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn

private theorem pow_ne_169 {a n : ℕ} (hn : 3 ≤ n) : a ^ n ≠ 169 := by
  intro heq
  have hp : Nat.Prime 13 := by norm_num
  have hd : 13 ∣ a ^ n := by
    rw [heq]
    norm_num
  have hcube : 13 ^ 3 ∣ a ^ n :=
    (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 3).trans (pow_dvd_pow a hn)
  rw [heq] at hcube
  have hle : (13 : ℕ) ^ 3 ≤ 169 := Nat.le_of_dvd (by decide) hcube
  change (2197 : ℕ) ≤ 169 at hle
  omega

private theorem smooth_powers {a b p q : ℕ}
    (hs : ¬ ∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r) :
    ∀ r : ℕ, r.Prime → r ∣ a ^ p * b ^ q → r ≤ 53 := by
  intro r hr hd
  by_contra! hlarge
  apply hs
  refine ⟨r, hr, ?_, hlarge⟩
  rcases hr.dvd_mul.mp hd with ha | hb
  · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow ha) b
  · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hb) a

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro htable hlarge a b p q k ha hb hoa hob hco hres hp hpq hpp hqp hk h35 h37 heq
  by_cases hs : ∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r
  · have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    have cubic_height (hp3 : p = 3) : 48 ≤ k := by
      have hq5 : q ≠ 5 := h35.resolve_left (not_ne_iff.mpr hp3)
      have hq7 : q ≠ 7 := h37.resolve_left (not_ne_iff.mpr hp3)
      have hq11 : 11 ≤ q := by
        have hq4 : 4 ≤ q := by omega
        by_contra! hq
        interval_cases q <;> first | exact hq5 rfl | exact hq7 rfl | norm_num at hqp
      by_contra! hshort
      exact no_short_cubic_output (show 0 < a by omega) hb3 hob hqp hq11 hshort
        (by simpa only [hp3] using heq)
    have height : 24 ≤ k := by
      by_cases hp3 : p = 3
      · exact (by decide : 24 ≤ 48).trans (cubic_height hp3)
      · have hp5 : 5 ≤ p := by
          by_contra! hp'
          interval_cases p <;> first | exact hp3 rfl | norm_num at hpp
        have hq7 : 7 ≤ q := by
          have hq6 : 6 ≤ q := by omega
          by_contra! hq
          interval_cases q <;> norm_num at hqp
        by_contra! hshort
        exact no_short_output ha3 hb3 hoa hob hpp hqp hp5 hpq hq7 hshort heq
    have cubic_mod_nine (hp3 : p = 3) (hb3 : 3 ∣ b) : 3 ∣ k :=
      three_dvd_dyadic_cube_height hqp.two_le hb3 (by simpa only [hp3] using heq)
    have residue_b (hpk : ¬ p ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓb : ℓ ∣ b)
        (hℓp : p ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / p) = 1 := by
      by_contra hn
      exact hpk (prime_dvd_dyadic_height_of_nonpower hpp hℓ hℓp hn hqp.pos hℓb heq)
    have residue_a (hqk : ¬ q ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓa : ℓ ∣ a)
        (hℓq : q ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1 := by
      by_contra hn
      exact hqk (prime_dvd_dyadic_height_of_nonpower hqp hℓ hℓq hn hpp.pos hℓa
        ((Nat.add_comm _ _).trans heq))
    exact hlarge ha hb hoa hob hco hres hp hpq hpp hqp hk h35 h37 height cubic_height hs
      cubic_mod_nine residue_b residue_a heq
  have hbases : a.Coprime b := hco
  have hpa : ∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ a ^ p = m ^ e :=
    ⟨a, p, ha, by omega, rfl⟩
  have hqb : ∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ b ^ q = m ^ e :=
    ⟨b, q, hb, by omega, rfl⟩
  have hsmooth : ∀ r : ℕ, r.Prime → r ∣ a ^ p * b ^ q → r ≤ 53 := smooth_powers hs
  rcases le_total (a ^ p) (b ^ q) with hab | hba
  · have hrow := htable (a ^ p) (b ^ q) k (pow_at_least_eight ha hp) hab hk
      (hbases.pow p q) heq hsmooth hpa hqb
    exact pow_ne_169 hp hrow.1
  · have heq' : b ^ q + a ^ p = 2 ^ k := (Nat.add_comm _ _).trans heq
    have hsmooth' : ∀ r : ℕ, r.Prime → r ∣ b ^ q * a ^ p → r ≤ 53 := by
      intro r hr hd
      exact hsmooth r hr (by simpa only [Nat.mul_comm] using hd)
    have hrow := htable (b ^ q) (a ^ p) k (pow_at_least_eight hb (by omega)) hba hk
      ((hbases.pow p q).symm) heq' hsmooth' hqb hpa
    exact pow_ne_169 (by omega : 3 ≤ q) hrow.1

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R2
