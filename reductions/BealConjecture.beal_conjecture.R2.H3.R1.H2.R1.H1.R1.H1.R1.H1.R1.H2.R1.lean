import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# 3-Adic and 5th-Power Descent for the Ramified `(3, 3, 5)` Wall (`3 ∣ x + y`)

Reduces `OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2`
(impossibility of `3 ∣ x + y` for primitive integer solutions of `x ^ 3 + y ^ 3 = z ^ 5` with
`0 < x + y`) by performing the exact 3-adic valuation analysis `x + y = 81 * a ^ 5`,
`x ^ 2 - x * y + y ^ 2 = 3 * b ^ 5`, `z = 3 * a * b`, extracting order-3 cyclotomic prime
support (`q % 6 = 1` for every prime `q ∣ b`, hence `b % 6 = 1` and `7 ≤ b`), normalizing
`t = |x - y|` to pure `ℕ`, and splitting on the 2-adic parity of `a`:

* `H1`: **Even-`a` / `2 ∣ x + y` wall** — writing `a = 2 * a'`, `t = 2 * t'`, forces
  `b ^ 5 ≠ 559872 * a' ^ 10 + t' ^ 2` with `25 ≤ b`, `b % 24 = 1`, `Odd t'`, `¬ 3 ∣ t'`,
  pairwise coprimality, and `q % 6 = 1` on all prime divisors of `b`.
* `H2`: **Odd-`a` / `Odd (x + y)` wall** — forces `4 * b ^ 5 ≠ 2187 * a ^ 10 + t ^ 2` with
  `7 ≤ b`, `Odd a`, `b % 6 = 1`, `Odd t`, `¬ 3 ∣ t`, pairwise coprimality, and `q % 6 = 1` on
  all prime divisors of `b`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Even-`a` ramified `(3, 3, 5)` Poonen descent wall (`2 ∣ x + y`):
`b ^ 5 ≠ 559872 * a ^ 10 + t ^ 2` with `25 ≤ b`, `b % 24 = 1`, `Odd t`, `¬ 3 ∣ t`,
pairwise coprimality, and `q % 6 = 1` on every prime divisor of `b`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, 0 < a → 25 ≤ b → 0 < t →
    b % 24 = 1 → Odd t → ¬ 3 ∣ t →
    a.Coprime b → t.Coprime b → (2 * a).Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    b ^ 5 ≠ 559872 * a ^ 10 + t ^ 2

/-- Odd-`a` ramified `(3, 3, 5)` Poonen descent wall (`Odd (x + y)`):
`4 * b ^ 5 ≠ 2187 * a ^ 10 + t ^ 2` with `7 ≤ b`, `Odd a`, `b % 6 = 1`, `Odd t`, `¬ 3 ∣ t`,
pairwise coprimality, and `q % 6 = 1` on every prime divisor of `b`. -/
def H2 : Prop :=
  ∀ a b t : ℕ, 0 < a → 7 ≤ b → 0 < t →
    Odd a → b % 6 = 1 → Odd t → ¬ 3 ∣ t →
    a.Coprime b → t.Coprime b → a.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 5 ≠ 2187 * a ^ 10 + t ^ 2

section Helpers

private theorem not_prime_dvd_of_isCoprime {x y : ℤ} {q : ℕ} (hq : q.Prime)
    (hxy : IsCoprime x y) (hqx : (q : ℤ) ∣ x) (hqy : (q : ℤ) ∣ y) : False := by
  obtain ⟨u, v, huv⟩ := hxy
  have hq1 : (q : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hqx u) (dvd_mul_of_dvd_right hqy v)
  have hqn : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1
  exact hq.ne_one (Nat.eq_one_of_dvd_one hqn)

private theorem dvd_of_prime_dvd_two_mul {q : ℕ} {x : ℤ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : (q : ℤ) ∣ 2 * x) : (q : ℤ) ∣ x := by
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hd with h2 | hx
  · exfalso
    have hq2' : q ∣ 2 := Int.natCast_dvd_natCast.mp h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  · exact hx

private theorem prime_mod6_of_dvd_quad {x y : ℤ} {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hxy : IsCoprime x y)
    (hqA : (q : ℤ) ∣ x ^ 2 - x * y + y ^ 2) : q % 6 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hZ : (x : ZMod q) ^ 2 - (x : ZMod q) * (y : ZMod q) + (y : ZMod q) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - x * y + y ^ 2) q).mpr hqA
    push_cast at h
    exact h
  have hy0 : (y : ZMod q) ≠ 0 := by
    intro hyz
    have hqy : (q : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hyz
    rw [hyz, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sq] at hZ
    have hqx : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp (mul_self_eq_zero.mp hZ)
    exact not_prime_dvd_of_isCoprime hq hxy hqx hqy
  set r : ZMod q := -(x : ZMod q) * (y : ZMod q)⁻¹
  have hyr : (y : ZMod q) * r = -(x : ZMod q) := by
    dsimp only [r]
    linear_combination -(x : ZMod q) * mul_inv_cancel₀ hy0
  have hy2r : (y : ZMod q) ^ 2 * (r ^ 2 + r + 1) = 0 := by
    linear_combination hZ + ((y : ZMod q) * r - (x : ZMod q)) * hyr + (y : ZMod q) * hyr
  have hr2 : r ^ 2 + r + 1 = 0 := (mul_eq_zero.mp hy2r).resolve_left (pow_ne_zero 2 hy0)
  have hr3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr2
  have hr_ne1 : r ≠ 1 := by
    intro h1
    rw [h1] at hr2
    have h3z : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hr2
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp h3z))
  have hr_ne0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hr3
    exact zero_ne_one hr3
  have hord : orderOf r = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hr3) with h1 | h3
    · exfalso
      have := pow_orderOf_eq_one r
      rw [h1, pow_one] at this
      exact hr_ne1 this
    · exact h3
  have h3dvd : 3 ∣ q - 1 := by
    simpa [hord] using ZMod.orderOf_dvd_card_sub_one hr_ne0
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ := h3dvd
  have hqge : 2 ≤ q := hq.two_le
  omega

private theorem mod6_eq_one_of_primes :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) → b % 6 = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hpr
    by_cases hb1 : b = 1
    · rw [hb1]
    · have hq : b.minFac.Prime := Nat.minFac_prime hb1
      have hqd : b.minFac ∣ b := Nat.minFac_dvd b
      obtain ⟨b', hb'⟩ := hqd
      have hb'pos : 0 < b' := by
        by_contra h0
        have : b' = 0 := by omega
        rw [this, mul_zero] at hb'
        omega
      have hb'lt : b' < b := by
        have hq2 : 2 ≤ b.minFac := hq.two_le
        have h1 : 2 * b' ≤ b.minFac * b' := Nat.mul_le_mul_right b' hq2
        omega
      have hb'_mod : b' % 6 = 1 :=
        ih b' hb'lt hb'pos (fun q hq' hqb' => hpr q hq' (dvd_trans hqb' ⟨b.minFac, by rw [mul_comm]; exact hb'⟩))
      have hq_mod : b.minFac % 6 = 1 := hpr b.minFac hq (Nat.minFac_dvd b)
      have hbm : b % 6 = (b.minFac * b') % 6 := congrArg (· % 6) hb'
      rw [hbm, Nat.mul_mod, hq_mod, hb'_mod]

private theorem odd_pow5_mod8 {b : ℕ} (hb : b % 2 = 1) : b ^ 5 % 8 = b % 8 := by
  have hsq : b ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases (by omega : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7) with h | h | h | h <;> rw [h]
  rw [show b ^ 5 = (b ^ 2) ^ 2 * b by ring, Nat.mul_mod, Nat.pow_mod (b ^ 2), hsq]
  simp

private theorem coprime_of_quad_div {x y : ℤ} {a : ℕ} (hxy : IsCoprime x y)
    (hs : x + y = 81 * (a : ℤ) ^ 5) {t : ℕ} (ht : (x - y).natAbs = t)
    (hodd : Odd a ∨ Odd t) : a.Coprime t := by
  refine Nat.coprime_of_dvd ?_
  intro q hq hqa hqt
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨k, hk⟩ := hqa; omega
    · obtain ⟨k, hk⟩ := hqt; omega
  have hqs : (q : ℤ) ∣ x + y := by
    rw [hs]
    exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hqa) (by decide : 5 ≠ 0)) 81
  have hqtZ : (q : ℤ) ∣ x - y := Int.natCast_dvd.mpr (ht ▸ hqt)
  have hq2x : (q : ℤ) ∣ 2 * x := by
    have : 2 * x = (x + y) + (x - y) := by ring
    rw [this]; exact dvd_add hqs hqtZ
  have hq2y : (q : ℤ) ∣ 2 * y := by
    have : 2 * y = (x + y) - (x - y) := by ring
    rw [this]; exact dvd_sub hqs hqtZ
  exact not_prime_dvd_of_isCoprime hq hxy
    (dvd_of_prime_dvd_two_mul hq hq2 hq2x) (dvd_of_prime_dvd_two_mul hq hq2 hq2y)

private theorem finish_parity (h1 : H1) (h2 : H2) {x y : ℤ} {a b t : ℕ}
    (hxy : IsCoprime x y) (hs_val : x + y = 81 * (a : ℤ) ^ 5) (ht_eq : (x - y).natAbs = t)
    (hapos : 0 < a) (hb7 : 7 ≤ b) (htpos : 0 < t) (hb_odd : b % 2 = 1) (hnot3t : ¬ 3 ∣ t)
    (hab : a.Coprime b) (htb : t.Coprime b) (hb_mod6 : b % 6 = 1)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (hmain_eq : 4 * b ^ 5 = 2187 * a ^ 10 + t ^ 2) : False := by
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    have ha'pos : 0 < a' := by omega
    have h2t : 2 ∣ t := by
      have h2a10 : 2 ∣ 2187 * a ^ 10 :=
        dvd_mul_of_dvd_right (dvd_pow ⟨a', ha'⟩ (by decide : 10 ≠ 0)) 2187
      have h2b5 : 2 ∣ 4 * b ^ 5 := ⟨2 * b ^ 5, by ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_right h2a10).mp (hmain_eq.symm ▸ h2b5))
    obtain ⟨t', ht'⟩ := h2t
    have ht'pos : 0 < t' := by omega
    have hred : b ^ 5 = 559872 * a' ^ 10 + t' ^ 2 := by
      have h4 : 4 * b ^ 5 = 4 * (559872 * a' ^ 10 + t' ^ 2) := by
        rw [hmain_eq, ha', ht', mul_pow, mul_pow,
          show (2 : ℕ) ^ 10 = 1024 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        ring
      omega
    have ht'_odd : Odd t' := by
      have ht'1 : t' % 2 = 1 := by
        by_contra h0
        have h2t' : t' ^ 2 % 2 = 0 := by
          rw [Nat.pow_mod, show t' % 2 = 0 by omega, zero_pow (by decide : 2 ≠ 0)]; rfl
        have hbp : b ^ 5 % 2 = 1 := by
          rw [Nat.pow_mod, hb_odd, one_pow]; rfl
        omega
      exact ⟨t' / 2, by omega⟩
    have hnot3t' : ¬ 3 ∣ t' := fun h => hnot3t (ht' ▸ dvd_mul_of_dvd_right h 2)
    have ha'b : a'.Coprime b := hab.coprime_dvd_left ⟨2, by rw [mul_comm]; exact ha'⟩
    have ht'b : t'.Coprime b := htb.coprime_dvd_left ⟨2, by rw [mul_comm]; exact ht'⟩
    have h2a't' : (2 * a').Coprime t' := by
      have h1' : a'.Coprime t' := by
        refine Nat.coprime_of_dvd ?_
        intro q hq hqa' hqt'
        have hq2 : q ≠ 2 := by
          rintro rfl; obtain ⟨m, hm⟩ := ht'_odd; obtain ⟨k, hk⟩ := hqt'; omega
        have hqs : (q : ℤ) ∣ x + y := by
          rw [hs_val, ha']
          have hqa : (q : ℤ) ∣ (2 * a' : ℕ) :=
            Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hqa' 2)
          exact dvd_mul_of_dvd_right (dvd_pow hqa (by decide : 5 ≠ 0)) 81
        have hqtZ : (q : ℤ) ∣ x - y :=
          Int.natCast_dvd.mpr (ht_eq ▸ ht' ▸ dvd_mul_of_dvd_right hqt' 2)
        have hq2x : (q : ℤ) ∣ 2 * x := by
          have : 2 * x = (x + y) + (x - y) := by ring
          rw [this]; exact dvd_add hqs hqtZ
        have hq2y : (q : ℤ) ∣ 2 * y := by
          have : 2 * y = (x + y) - (x - y) := by ring
          rw [this]; exact dvd_sub hqs hqtZ
        exact not_prime_dvd_of_isCoprime hq hxy
          (dvd_of_prime_dvd_two_mul hq hq2 hq2x) (dvd_of_prime_dvd_two_mul hq hq2 hq2y)
      have h2t'_cop : (2 : ℕ).Coprime t' :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (by have := Nat.odd_iff.mp ht'_odd; omega)
      exact h2t'_cop.mul_left h1'
    have hb_mod8 : b % 8 = 1 := by
      have ht'sq : t' ^ 2 % 8 = 1 := by
        have ht'1 : t' % 2 = 1 := Nat.odd_iff.mp ht'_odd
        rw [Nat.pow_mod]
        rcases (by omega : t' % 8 = 1 ∨ t' % 8 = 3 ∨ t' % 8 = 5 ∨ t' % 8 = 7) with h | h | h | h <;> rw [h]
      have hbp8 : b ^ 5 % 8 = 1 := by omega
      have := odd_pow5_mod8 hb_odd
      omega
    have hb_mod24 : b % 24 = 1 := by omega
    have hb25 : 25 ≤ b := by omega
    exact h1 a' b t' ha'pos hb25 ht'pos hb_mod24 ht'_odd hnot3t' ha'b ht'b h2a't' hb_primes hred
  · have ha_odd : Odd a := ⟨a / 2, by omega⟩
    have ht_odd : Odd t := by
      have ht1 : t % 2 = 1 := by
        by_contra h0
        have ht2_0 : t ^ 2 % 2 = 0 := by
          rw [Nat.pow_mod, show t % 2 = 0 by omega, zero_pow (by decide : 2 ≠ 0)]; rfl
        have ha10_1 : a ^ 10 % 2 = 1 := by
          rw [Nat.pow_mod, ha1, one_pow]; rfl
        have h2187 : (2187 * a ^ 10) % 2 = 1 := by rw [Nat.mul_mod, ha10_1]
        omega
      exact ⟨t / 2, by omega⟩
    have hat : a.Coprime t := coprime_of_quad_div hxy hs_val ht_eq (Or.inl ha_odd)
    exact h2 a b t hapos hb7 htpos ha_odd hb_mod6 ht_odd hnot3t hab htb hat hb_primes hmain_eq

end Helpers

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 x y z hxy _ _ heq hspos h3s
  set s : ℤ := x + y
  set A : ℤ := x ^ 2 - x * y + y ^ 2
  have hfac : s * A = z ^ 5 := by
    dsimp only [s, A]
    linear_combination heq
  have h4A : 4 * A = s ^ 2 + 3 * (x - y) ^ 2 := by dsimp only [s, A]; ring
  have hApos : 0 < A := by nlinarith only [hspos, h4A, sq_nonneg (x - y)]
  have hzpos : 0 < z := by
    by_contra hzle
    have hz0 : z ≤ 0 := by omega
    have hz5 : z ^ 5 ≤ 0 := by
      have hpos : 0 ≤ (-z) ^ 5 := pow_nonneg (by omega) 5
      rw [Odd.neg_pow (by decide : Odd 5)] at hpos
      omega
    nlinarith only [hspos, hApos, hfac, hz5]
  have hnot3xy : ¬ (3 : ℤ) ∣ x - y := by
    intro h3t
    have h2x : (3 : ℤ) ∣ 2 * x := by
      have : 2 * x = (x + y) + (x - y) := by ring
      rw [this]; exact dvd_add h3s h3t
    have h2y : (3 : ℤ) ∣ 2 * y := by
      have : 2 * y = (x + y) - (x - y) := by ring
      rw [this]; exact dvd_sub h3s h3t
    exact not_prime_dvd_of_isCoprime Nat.prime_three hxy
      (dvd_of_prime_dvd_two_mul Nat.prime_three (by decide) h2x)
      (dvd_of_prime_dvd_two_mul Nat.prime_three (by decide) h2y)
  have h3A : (3 : ℤ) ∣ A := by
    obtain ⟨m, hm⟩ := h3s
    have h4 : (3 : ℤ) ∣ 4 * A := ⟨3 * m ^ 2 + (x - y) ^ 2, by rw [h4A, hm]; ring⟩
    rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_mul.mp h4 with h34 | h3A'
    · obtain ⟨k, hk⟩ := h34; omega
    · exact h3A'
  have hnot9A : ¬ (9 : ℤ) ∣ A := by
    intro h9A
    obtain ⟨m, hm⟩ := h3s
    obtain ⟨k, hk⟩ := h9A
    have h9t : (9 : ℤ) ∣ 3 * (x - y) ^ 2 := ⟨4 * k - m ^ 2, by
      have : 4 * (9 * k) = (3 * m) ^ 2 + 3 * (x - y) ^ 2 := by rw [← hk, ← hm]; exact h4A
      linear_combination -this⟩
    have h3t2 : (3 : ℤ) ∣ (x - y) ^ 2 := by
      obtain ⟨r, hr⟩ := h9t
      exact ⟨r, by linarith only [hr]⟩
    exact hnot3xy ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3t2)
  obtain ⟨A1, hA1⟩ := h3A
  have hA1pos : 0 < A1 := by omega
  have hnot3A1 : ¬ (3 : ℤ) ∣ A1 := fun ⟨k, hk⟩ => hnot9A ⟨k, by rw [hA1, hk]; ring⟩
  have hAodd : A % 2 = 1 := by
    have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
    · exfalso
      exact not_prime_dvd_of_isCoprime Nat.prime_two hxy ⟨x / 2, by omega⟩ ⟨y / 2, by omega⟩
    · obtain ⟨u, hu⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, y = 2 * v + 1 := ⟨y / 2, by omega⟩
      have : A = 2 * (2 * u ^ 2 - 2 * u * v - u + 2 * v ^ 2 + 2 * v) + 1 := by
        dsimp only [A]; rw [hu, hv]; ring
      omega
    · obtain ⟨u, hu⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, y = 2 * v := ⟨y / 2, by omega⟩
      have : A = 2 * (2 * u ^ 2 + 2 * u - 2 * u * v - v + 2 * v ^ 2) + 1 := by
        dsimp only [A]; rw [hu, hv]; ring
      omega
    · obtain ⟨u, hu⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, y = 2 * v + 1 := ⟨y / 2, by omega⟩
      have : A = 2 * (2 * u ^ 2 + u - 2 * u * v + 2 * v ^ 2 + v) + 1 := by
        dsimp only [A]; rw [hu, hv]; ring
      omega
  have hA1odd : A1 % 2 = 1 := by omega
  set S_nat : ℕ := (3 * s).natAbs
  set A1_nat : ℕ := A1.natAbs
  set z_nat : ℕ := z.natAbs
  have hS_eq : (S_nat : ℤ) = 3 * s := by
    dsimp only [S_nat]; rw [Int.natCast_natAbs, abs_of_pos (by omega)]
  have hA1_eq : (A1_nat : ℤ) = A1 := by
    dsimp only [A1_nat]; rw [Int.natCast_natAbs, abs_of_pos hA1pos]
  have hz_eq : (z_nat : ℤ) = z := by
    dsimp only [z_nat]; rw [Int.natCast_natAbs, abs_of_pos hzpos]
  have hnat_mul : S_nat * A1_nat = z_nat ^ 5 := by
    have hZ : (S_nat : ℤ) * (A1_nat : ℤ) = (z_nat : ℤ) ^ 5 := by
      rw [hS_eq, hA1_eq, hz_eq]
      calc 3 * s * A1 = s * (3 * A1) := by ring
        _ = s * A := by rw [← hA1]
        _ = z ^ 5 := hfac
    exact_mod_cast hZ
  have hcop_SA1 : S_nat.Coprime A1_nat := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqS hqA1
    have hqA1Z : (q : ℤ) ∣ A1 := hA1_eq ▸ Int.natCast_dvd_natCast.mpr hqA1
    have hq3 : q ≠ 3 := by rintro rfl; exact hnot3A1 hqA1Z
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hqA1Z; omega
    have hq3s : (q : ℤ) ∣ 3 * s := hS_eq ▸ Int.natCast_dvd_natCast.mpr hqS
    have hqs : (q : ℤ) ∣ s := by
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hq3s with h | h
      · exfalso
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h))
      · exact h
    have hqA : (q : ℤ) ∣ A := hA1 ▸ dvd_mul_of_dvd_right hqA1Z 3
    have hq3t2 : (q : ℤ) ∣ 3 * (x - y) ^ 2 := by
      have : 3 * (x - y) ^ 2 = 4 * A - s ^ 2 := by linarith only [h4A]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hqA 4) (dvd_pow hqs (by decide : 2 ≠ 0))
    have hqt2 : (q : ℤ) ∣ (x - y) ^ 2 := by
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hq3t2 with h | h
      · exfalso
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h))
      · exact h
    have hqt : (q : ℤ) ∣ x - y := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqt2
    have hq2x : (q : ℤ) ∣ 2 * x := by
      have : 2 * x = s + (x - y) := by dsimp only [s]; ring
      rw [this]; exact dvd_add hqs hqt
    have hq2y : (q : ℤ) ∣ 2 * y := by
      have : 2 * y = s - (x - y) := by dsimp only [s]; ring
      rw [this]; exact dvd_sub hqs hqt
    exact not_prime_dvd_of_isCoprime hq hxy
      (dvd_of_prime_dvd_two_mul hq hq2 hq2x) (dvd_of_prime_dvd_two_mul hq hq2 hq2y)
  obtain ⟨c1, hc1⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop_SA1.gcd_eq_one) hnat_mul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop_SA1.symm.gcd_eq_one)
    ((Nat.mul_comm A1_nat S_nat).trans hnat_mul)
  have h3c1 : 3 ∣ c1 := Nat.prime_three.dvd_of_dvd_pow (hc1 ▸ (Int.natCast_dvd_natCast.mp
    (hS_eq.symm ▸ dvd_mul_right (3 : ℤ) s)))
  obtain ⟨a, rfl⟩ := h3c1
  have hs_val : s = 81 * (a : ℤ) ^ 5 := by
    have h1 : 3 * s = ((3 * a) ^ 5 : ℕ) := by rw [← hS_eq, hc1]
    push_cast at h1
    have h2 : (3 * (a : ℤ)) ^ 5 = 3 * (81 * (a : ℤ) ^ 5) := by ring
    linarith only [h1, h2]
  have hA_val : A = 3 * (b : ℤ) ^ 5 := by
    have h1 : A1 = (b ^ 5 : ℕ) := by rw [← hA1_eq, hb]
    push_cast at h1
    rw [hA1, h1]
  have hapos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hs_val
    norm_num at hs_val
    omega
  have hbpos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hA_val
    norm_num at hA_val
    omega
  have hcb : (3 * a).Coprime b := by
    rw [hc1, hb] at hcop_SA1
    rw [Nat.coprime_pow_left_iff (by decide : 0 < 5),
      Nat.coprime_pow_right_iff (by decide : 0 < 5)] at hcop_SA1
    exact hcop_SA1
  have hab : a.Coprime b := hcb.coprime_dvd_left (dvd_mul_left a 3)
  have hb_odd : b % 2 = 1 := by
    by_contra h0
    have h2b : 2 ∣ b := ⟨b / 2, by omega⟩
    have h2A1 : (2 : ℤ) ∣ A1 := by
      rw [← hA1_eq, hb]
      exact Int.natCast_dvd_natCast.mpr (dvd_pow h2b (by decide : 5 ≠ 0))
    obtain ⟨k, hk⟩ := h2A1
    omega
  have hnot3b : ¬ 3 ∣ b := fun h3b =>
    hnot3A1 (by rw [← hA1_eq, hb]; exact Int.natCast_dvd_natCast.mpr (dvd_pow h3b (by decide : 5 ≠ 0)))
  set t : ℕ := (x - y).natAbs
  have ht2_eq : (t : ℤ) ^ 2 = (x - y) ^ 2 := by
    dsimp only [t]; rw [Int.natCast_natAbs, sq_abs]
  have hmain_eq : 4 * b ^ 5 = 2187 * a ^ 10 + t ^ 2 := by
    have hZ : 4 * (b : ℤ) ^ 5 = 2187 * (a : ℤ) ^ 10 + (t : ℤ) ^ 2 := by
      have h1 : 12 * (b : ℤ) ^ 5 = 6561 * (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 := by
        calc 12 * (b : ℤ) ^ 5 = 4 * A := by rw [hA_val]; ring
          _ = s ^ 2 + 3 * (x - y) ^ 2 := h4A
          _ = 6561 * (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 := by rw [hs_val, ← ht2_eq]; ring
      linarith only [h1]
    exact_mod_cast hZ
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at hmain_eq
    have h3b5 : 3 ∣ 4 * b ^ 5 := ⟨729 * a ^ 10, by rw [hmain_eq]; ring⟩
    rcases Nat.prime_three.dvd_mul.mp h3b5 with h34 | h3b'
    · obtain ⟨k, hk⟩ := h34; omega
    · exact hnot3b (Nat.prime_three.dvd_of_dvd_pow h3b')
  have hnot3t : ¬ 3 ∣ t := fun h3t => hnot3xy (Int.natCast_dvd.mpr h3t)
  have htb : t.Coprime b := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqt hqb
    have hq3 : q ≠ 3 := by rintro rfl; exact hnot3b hqb
    have hqprod : q ∣ 2187 * a ^ 10 := by
      have : 2187 * a ^ 10 + t ^ 2 = 4 * b ^ 5 := hmain_eq.symm
      exact (Nat.dvd_add_left (dvd_pow hqt (by decide : 2 ≠ 0))).mp
        (this ▸ dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 5 ≠ 0)) 4)
    have hqa : q ∣ a := by
      rcases hq.dvd_mul.mp hqprod with hq2187 | hqa10
      · exfalso
        have hq3p : q ∣ 3 ^ 7 := hq2187
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3p))
      · exact hq.dvd_of_dvd_pow hqa10
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb))
  have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
    intro q hq hqb
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hqb; omega
    have hq3 : q ≠ 3 := by rintro rfl; exact hnot3b hqb
    have hqA : (q : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
      change (q : ℤ) ∣ A
      rw [hA_val]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hqb) (by decide : 5 ≠ 0)) 3
    exact prime_mod6_of_dvd_quad hq hq2 hq3 hxy hqA
  have hb_mod6 : b % 6 = 1 := mod6_eq_one_of_primes b hbpos hb_primes
  have hb_gt1 : 1 < b := by
    by_contra hle
    have hb1 : b = 1 := by omega
    have ha10 : 1 ≤ a ^ 10 := Nat.one_le_pow 10 a hapos
    rw [hb1] at hmain_eq
    omega
  have hb7 : 7 ≤ b := by omega
  exact finish_parity h1 h2 hxy hs_val rfl hapos hb7 htpos hb_odd hnot3t hab htb hb_mod6
    hb_primes hmain_eq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
