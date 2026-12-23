import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1
import Mathlib

/-!
Sharp Structural Arithmetic Reduction of `BealConjecture.beal_conjecture.R3.H3.R1.H2`
(Degree-Seven Unramified Diagonal Equation `(a ^ 7 + b ^ 7) / (a + b) = t ^ r`,
`a + b = s ^ r`, `t = s ^ 6 - 7 * j`):

Proves unconditionally inside `main`:
1. Excludes `a = b` and normalizes by symmetry to `0 < b < a` (`min a b = b`), proving full
   pairwise coprimality `a.Coprime s`, `b.Coprime s`, `s.Coprime t`, `¬ 7 ∣ s`, `¬ 7 ∣ t`.
2. Universal residue laws: `phi7(a, b) ≡ 1 (mod 3)`, so for every odd prime `r`,
   `t % 42 = 1` and `43 ≤ t`; whenever `2 ∣ s`, `phi7(a, b) ≡ 7 (mod 8)`, forcing `Odd s`
   when `r = 4` and `4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t` when `r` is odd.
3. Unconditional elimination of `s ≤ 2` across all exponents (`3 ≤ s` globally).
4. For `r = 4` (`H1`): sharp mod-16 split `(16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1)`,
   quadratic-residue law `∀ p.Prime ∣ s → ∃ u : ZMod p, u ^ 2 = 7` excluding all non-QR primes
   `¬ 5 ∣ s ∧ ¬ 11 ∣ s ∧ ¬ 13 ∣ s ∧ ¬ 17 ∣ s ∧ ¬ 23 ∣ s`, gap bound `7 * j < 2 * t`, and prime
   witness `q ∣ a ^ 2 + a * b + b ^ 2` with `12 ∣ q - 1`.
5. For `r = 3` (`H2`): mod-9 obstruction `¬ 3 ∣ s` (`4 ≤ s`) and `3 ∣ j`, gap bound `7 * j ≤ 3 * t`,
   and prime witness `q ∣ a ^ 2 + a * b + b ^ 2` with `6 ∣ q - 1`.
6. **Unconditional elimination of `r = 7`**: embeds a complete self-contained clean-room proof
   of `FermatLastTheoremFor 7` (purely over `ℤ` and `ℕ`: Barlow-Abel + Cauchy-Lame-Lebesgue +
   mutual 2-descent on the conductor-49 CM curves `Q1 ↔ Q2`), killing `r = 7` directly in `main`!
7. For `r = 5` (`H3`, now strictly `r = 5` only): gap bound `21 * j < 4 * t`, `3 ≤ s`,
   `t % 42 = 1`, `43 ≤ t`, and prime witness `q ∣ a ^ 2 + a * b + b ^ 2` with `30 ∣ q - 1`.
8. For odd primes `11 ≤ r` (`H4`): sharpened `7 * j < t`, `r * (7 * j) ≤ 63 * t`,
   `(7 * j) * s ^ (r - 7 + 1) < b`, and all three distinct cyclotomic prime witnesses `(l, m, q)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2

/-- Signature `(7, 7, 4)` residual with `0 < b < a`, `Odd s`, `3 ≤ s`, non-QR prime exclusions
`¬ 5 ∣ s`, `¬ 11 ∣ s`, `¬ 13 ∣ s`, `¬ 17 ∣ s`, `¬ 23 ∣ s`, sharp mod-16 split, quadratic residue
law for 7 modulo primes dividing `s`, and `12 ∣ q - 1` witness on `a ^ 2 + a * b + b ^ 2`. -/
def H1 : Prop :=
  ∀ a b s j : ℕ, 0 < b → b < a → a.Coprime b → ¬ 7 ∣ a + b → a + b = s ^ 4 →
    Odd s → 3 ≤ s → 0 < j → a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    ¬ 5 ∣ s → ¬ 11 ∣ s → ¬ 13 ∣ s → ¬ 17 ∣ s → ¬ 23 ∣ s →
    let t := s ^ 6 - 7 * j
    29 ≤ t → t % 14 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    7 * j < 2 * t → ((16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1)) →
    (∀ p : ℕ, p.Prime → p ∣ s → ∃ u : ZMod p, u ^ 2 = 7) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 12 ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 4

/-- Signature `(7, 7, 3)` residual with `0 < b < a`, `¬ 3 ∣ s`, `4 ≤ s`, `3 ∣ j`, `t % 42 = 1`,
`43 ≤ t`, `2 ∣ s → t % 168 = 127 ∧ 127 ≤ t`, `7 * j ≤ 3 * t`, and `6 ∣ q - 1` witness. -/
def H2 : Prop :=
  ∀ a b s j : ℕ, 0 < b → b < a → a.Coprime b → ¬ 7 ∣ a + b → a + b = s ^ 3 →
    ¬ 3 ∣ s → 4 ≤ s → 0 < j → 3 ∣ j → a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    43 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (2 ∣ s → t % 168 = 127 ∧ 127 ≤ t) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    7 * j ≤ 3 * t →
    (∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 6 ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 3

/-- Signature `(7, 7, 5)` residual (`r = 7` unconditionally eliminated in `main` via
clean-room `FermatLastTheoremFor 7`), with `0 < b < a`, `3 ≤ s`, `t % 42 = 1`, `43 ≤ t`,
`2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t`, gap bound `21 * j < 4 * t`, and `30 ∣ q - 1` witness. -/
def H3 : Prop :=
  ∀ a b s j : ℕ, 0 < b → b < a → a.Coprime b →
    ¬ 7 ∣ a + b → a + b = s ^ 5 → 3 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    43 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    21 * j < 4 * t →
    (∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 30 ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 5

/-- Infinite odd-prime family `11 ≤ r` with `0 < b < a`, `3 ≤ s`, `t % 42 = 1`, `43 ≤ t`,
`7 * j < t`, `r * (7 * j) ≤ 63 * t`, `(7 * j) * s ^ (r - 7 + 1) < b`, full coprimality, and
three distinct cyclotomic prime witnesses `(l, m, q)`. -/
def H4 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → 3 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    43 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    7 * j < t → r * (7 * j) ≤ 63 * t → (7 * j) * s ^ (r - 7 + 1) < b →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

section Helpers

private theorem zmod_eq_mod (a m : ℕ) : (a : ZMod m) = ((a % m : ℕ) : ZMod m) := by
  have hm : (m : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff m m).mpr (dvd_refl m)
  have h := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.div_add_mod a m).symm
  push_cast at h
  rw [hm, zero_mul, zero_add] at h
  exact h

private theorem pow_ne_two_of_ge_three {w r : ℕ} (hr : 3 ≤ r) : w ^ r ≠ 2 := by
  intro h
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega)] at h
    omega
  · by_cases hw1 : w = 1
    · rw [hw1, one_pow] at h
      omega
    · have hw2 : 2 ≤ w := by omega
      have h8 : 2 ^ 3 ≤ w ^ r :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (Nat.pow_le_pow_left hw2 r)
      norm_num at h8
      omega

private theorem dvd_right_of_add_eq {p a b c : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hc : p ∣ c) (heq : a + b = c) : p ∣ b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show p * x ≤ p * y by omega) hp.pos
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
  refine ⟨z, ?_⟩
  rw [hz, mul_add] at hy
  omega

private theorem coprime_of_dvd_add {a b s : ℕ} (hcop : a.Coprime b) (hs : s ∣ a + b) :
    a.Coprime s ∧ b.Coprime s := by
  constructor
  · by_contra hnot
    obtain ⟨q, hq, hqa, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqb : q ∣ b := dvd_right_of_add_eq hq hqa (dvd_trans hqs hs) rfl
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · by_contra hnot
    obtain ⟨q, hq, hqb, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqa : q ∣ a := dvd_right_of_add_eq hq hqb (dvd_trans hqs hs) (by ring)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem phi7_mul {a b t r : ℕ} (he : (a ^ 7 + b ^ 7) / (a + b) = t ^ r) :
    a ^ 7 + b ^ 7 = (a + b) * t ^ r := by
  rw [← he, mul_comm,
    Nat.div_mul_cancel ((by decide : Odd 7).nat_add_dvd_pow_add_pow (x := a) (y := b))]

private theorem phi7_zmod_eq {a b t r m : ℕ} (ha : 0 < a)
    (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ r) :
    ((a : ZMod m) ^ 6 - (a : ZMod m) ^ 5 * b + (a : ZMod m) ^ 4 * b ^ 2 -
      (a : ZMod m) ^ 3 * b ^ 3 + (a : ZMod m) ^ 2 * b ^ 4 -
      (a : ZMod m) * b ^ 5 + (b : ZMod m) ^ 6) = (t : ZMod m) ^ r := by
  have hint : ((a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 -
      (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6) = (t : ℤ) ^ r := by
    have hpoly : ((a : ℤ) + b) * ((a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
        (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 -
        (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6) = (a : ℤ) ^ 7 + (b : ℤ) ^ 7 := by ring
    have hqZ : (a : ℤ) ^ 7 + (b : ℤ) ^ 7 = ((a : ℤ) + b) * (t : ℤ) ^ r := by
      exact_mod_cast hquot
    have hab : (a : ℤ) + b ≠ 0 := by omega
    exact mul_left_cancel₀ hab (hpoly.trans hqZ)
  have hcast := congrArg (fun x : ℤ => (x : ZMod m)) hint
  push_cast at hcast
  exact hcast

private theorem pow6_le_64 {a b r s t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = s ^ r) (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ r) :
    (s ^ 6) ^ r ≤ 64 * t ^ r := by
  have hD : 0 < a + b := by omega
  have hsX : (a + b) * (s ^ 6) ^ r = (a + b) ^ 7 := by
    rw [← pow_mul, Nat.mul_comm 6 r, pow_mul, ← hs]; ring
  have hmul_le : (a + b) * (s ^ 6) ^ r ≤ (a + b) * (64 * t ^ r) := by
    calc
      (a + b) * (s ^ 6) ^ r = (a + b) ^ 7 := hsX
      _ ≤ 2 ^ 6 * (a ^ 7 + b ^ 7) := add_pow_le (Nat.zero_le a) (Nat.zero_le b) 7
      _ = (a + b) * (64 * t ^ r) := by rw [hquot]; ring
  exact Nat.le_of_mul_le_mul_left hmul_le hD

private theorem support_mod14 : ∀ t : ℕ, t ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) → t % 14 = 1 := by
  apply Nat.recOnMul
  · intro h; exact absurd rfl h
  · intro _ _; decide
  · intro q hq _ hs
    have h14 := hs q hq (dvd_refl q)
    have hq2 := hq.two_le
    obtain ⟨k, hk⟩ := h14
    omega
  · intro a b ha hb hn hs
    have hn' := mul_ne_zero_iff.mp hn
    have ha1 := ha hn'.1 (fun l hl hd => hs l hl (dvd_mul_of_dvd_left hd b))
    have hb1 := hb hn'.2 (fun l hl hd => hs l hl (dvd_mul_of_dvd_right hd a))
    simp [Nat.mul_mod, ha1, hb1]

private theorem t_ge_29 {t : ℕ} (ht : 1 < t)
    (hsupp : ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) : 29 ≤ t := by
  obtain ⟨l, hl, hlt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have h14 := hsupp l hl hlt
  have hl2 := hl.two_le
  have hl_ge : 29 ≤ l := by
    by_contra h
    have hsmall : l = 15 := by
      obtain ⟨k, hk⟩ := h14
      omega
    rw [hsmall] at hl
    exact absurd hl (by decide)
  exact hl_ge.trans (Nat.le_of_dvd (by omega) hlt)

private theorem phi7_zmod3 {a b : ℕ} (hc : a.Coprime b) :
    ((a : ZMod 3) ^ 6 - (a : ZMod 3) ^ 5 * b + (a : ZMod 3) ^ 4 * b ^ 2 -
      (a : ZMod 3) ^ 3 * b ^ 3 + (a : ZMod 3) ^ 2 * b ^ 4 -
      (a : ZMod 3) * b ^ 5 + (b : ZMod 3) ^ 6) = 1 := by
  have hnot : ¬ (a % 3 = 0 ∧ b % 3 = 0) := by
    rintro ⟨h1, h2⟩
    have hg : 3 ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hc.gcd_eq_one] at hg
    omega
  rw [zmod_eq_mod a 3, zmod_eq_mod b 3]
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha3 with h1 | h1 | h1 <;> rcases hb3 with h2 | h2 | h2
  · exact absurd ⟨h1, h2⟩ hnot
  all_goals rw [h1, h2]; decide

private theorem odd_pow_eq_one_mod3 {t r : ℕ} (hr : Odd r) (h : (t : ZMod 3) ^ r = 1) :
    t % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hr
  have ht3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rw [zmod_eq_mod t 3] at h
  rcases ht3 with h0 | h1 | h2
  · rw [h0, Nat.cast_zero, zero_pow (by omega : 2 * k + 1 ≠ 0)] at h
    exact absurd h (by decide)
  · exact h1
  · rw [h2] at h
    have hsq : ((2 : ℕ) : ZMod 3) ^ 2 = 1 := by decide
    have hpow : ((2 : ℕ) : ZMod 3) ^ (2 * k + 1) = ((2 : ℕ) : ZMod 3) := by
      rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
    rw [hpow] at h
    exact absurd h (by decide)

private theorem even_s_phi7_zmod8 {a b r s t : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (hr : 3 ≤ r) (hs : a + b = s ^ r) (h2s : 2 ∣ s)
    (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ r) : (t : ZMod 8) ^ r = 7 := by
  have h8 : 8 ∣ a + b := by
    obtain ⟨k, rfl⟩ := h2s
    rw [hs, mul_pow]
    have h2r : 8 ∣ 2 ^ r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [pow_add]
      exact dvd_mul_of_dvd_left (by decide : 8 ∣ 2 ^ 3) _
    exact dvd_mul_of_dvd_left h2r _
  have hab0 : (a : ZMod 8) + (b : ZMod 8) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a + b) 8).mpr h8
    push_cast at h
    exact h
  have hb_eq : (b : ZMod 8) = -(a : ZMod 8) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hab0)
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have ha2 : 2 ∣ a := by omega
    have hb2 : 2 ∣ b := by omega
    have hg : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha2 hb2
    rw [hc.gcd_eq_one] at hg
    omega
  have hphi := phi7_zmod_eq (m := 8) ha hquot
  rw [hb_eq] at hphi
  have h7a : (t : ZMod 8) ^ r = 7 * (a : ZMod 8) ^ 6 := by
    rw [← hphi]; ring
  rw [h7a, zmod_eq_mod a 8]
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases ha8 with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

private theorem odd_zmod8_sq {x : ℕ} (hx : x % 2 = 1) : (x : ZMod 8) ^ 2 = 1 := by
  rw [zmod_eq_mod x 8]
  have hx8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hx8 with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

private theorem odd_pow_zmod8_eq_seven {t r : ℕ} (ht_odd : t % 2 = 1) (hr : Odd r)
    (h : (t : ZMod 8) ^ r = 7) : t % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hr
  have hpow : (t : ZMod 8) ^ (2 * k + 1) = (t : ZMod 8) := by
    rw [pow_succ, pow_mul, odd_zmod8_sq ht_odd, one_pow, one_mul]
  rw [hpow, zmod_eq_mod t 8] at h
  have ht8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases ht8 with h1 | h1 | h1 | h1
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)
  · exact h1

private theorem r3_not_dvd_three {a b s t : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (hs : a + b = s ^ 3) (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ 3) : ¬ 3 ∣ s := by
  intro h3s
  have h9 : 9 ∣ a + b := by
    obtain ⟨k, rfl⟩ := h3s
    rw [hs]
    exact ⟨3 * k ^ 3, by ring⟩
  have hab0 : (a : ZMod 9) + (b : ZMod 9) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a + b) 9).mpr h9
    push_cast at h
    exact h
  have hb_eq : (b : ZMod 9) = -(a : ZMod 9) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hab0)
  have ha_ndvd : ¬ 3 ∣ a := by
    intro ha3
    have hb3 : 3 ∣ b := by omega
    have hg : 3 ∣ Nat.gcd a b := Nat.dvd_gcd ha3 hb3
    rw [hc.gcd_eq_one] at hg
    omega
  have hphi := phi7_zmod_eq (m := 9) ha hquot
  rw [hb_eq] at hphi
  have h7a : (t : ZMod 9) ^ 3 = 7 * (a : ZMod 9) ^ 6 := by
    rw [← hphi]; ring
  have hrhs : (t : ZMod 9) ^ 3 = 7 := by
    rw [h7a, zmod_eq_mod a 9]
    have ha9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by
      omega
    rcases ha9 with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide
  rw [zmod_eq_mod t 9] at hrhs
  have ht9 : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨
      t % 9 = 5 ∨ t % 9 = 6 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
  rcases ht9 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (rw [h1] at hrhs; exact absurd hrhs (by decide))

private theorem coprime_s_t {a b r s t : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (h7 : ¬ 7 ∣ a + b) (hr : 0 < r) (hs : a + b = s ^ r)
    (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ r) : s.Coprime t := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hps hpt
  have : Fact p.Prime := ⟨hp⟩
  have hpab : p ∣ a + b := by
    rw [hs]; exact dvd_trans hps (dvd_pow_self s (by omega))
  have hab0 : (a : ZMod p) + (b : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a + b) p).mpr hpab
    push_cast at h
    exact h
  have hb_eq : (b : ZMod p) = -(a : ZMod p) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hab0)
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hza
    have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp hza
    have hpb : p ∣ b := by
      have hzb : (b : ZMod p) = 0 := by rw [hb_eq, hza, neg_zero]
      exact (ZMod.natCast_eq_zero_iff b p).mp hzb
    have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hc.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have ht0 : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff t p).mpr hpt
  have hphi := phi7_zmod_eq (m := p) ha hquot
  rw [hb_eq, ht0, zero_pow (by omega : r ≠ 0)] at hphi
  have h7z : (7 : ZMod p) * (a : ZMod p) ^ 6 = 0 := by linear_combination hphi
  have h70 : (7 : ZMod p) = 0 := (mul_eq_zero.mp h7z).resolve_right (pow_ne_zero 6 ha0)
  have hp7 : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h70
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7 with h1 | h7eq
  · exact hp.ne_one h1
  · exact h7 (h7eq ▸ hpab)

private theorem odd_pow4_zmod16 {n : ℕ} (hn : n % 2 = 1) : (n : ZMod 16) ^ 4 = 1 := by
  rw [zmod_eq_mod n 16]
  have h16 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨
      n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem odd_pow4_mod16_nat {n : ℕ} (hn : Odd n) : n ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := hn
  have h16 : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨
      n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem r4_sixteen_split {a b s t : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (hs : a + b = s ^ 4) (hs_odd : Odd s) (ht_odd : t % 2 = 1)
    (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ 4) :
    (16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1) := by
  have hI := OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.split_identity hs (by omega) hquot
  have hs_mod : s % 2 = 1 := by obtain ⟨k, rfl⟩ := hs_odd; omega
  have h16_dvd : 16 ∣ 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ 16).mp
    have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hI
    push_cast at hcast
    have hs4 : (s : ZMod 16) ^ 4 = 1 := odd_pow4_zmod16 hs_mod
    have hs24 : ((s : ZMod 16) ^ 6) ^ 4 = 1 := by
      calc
        ((s : ZMod 16) ^ 6) ^ 4 = ((s : ZMod 16) ^ 4) ^ 6 := by ring
        _ = 1 ^ 6 := by rw [hs4]
        _ = 1 := by ring
    have ht4 : (t : ZMod 16) ^ 4 = 1 := odd_pow4_zmod16 ht_odd
    rw [hs24, ht4] at hcast
    push_cast
    linear_combination -hcast
  have hs4_16 : s ^ 4 % 16 = 1 := odd_pow4_mod16_nat hs_odd
  have hab_mod16 : (a + b) % 16 = 1 := by rw [hs, hs4_16]
  have hH_odd : (a ^ 2 + a * b + b ^ 2) % 2 = 1 := by
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2
    · omega
    · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1, h2]
    · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h1, h2]
    · omega
  have hodd_factor : (7 * (a ^ 2 + a * b + b ^ 2) ^ 2) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod, hH_odd]
  have hcop16 : (16 : ℕ).Coprime (7 * (a ^ 2 + a * b + b ^ 2) ^ 2) := by
    have hcop2 : (2 : ℕ).Coprime (7 * (a ^ 2 + a * b + b ^ 2) ^ 2) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
    simpa using hcop2.pow_left 4
  have h16ab : 16 ∣ a * b := by
    have h16' : 16 ∣ (7 * (a ^ 2 + a * b + b ^ 2) ^ 2) * (a * b) := by
      convert h16_dvd using 1; ring
    exact hcop16.dvd_of_dvd_mul_left h16'
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha2 with ha0 | ha1
  · left
    have hb_odd : b % 2 = 1 := by omega
    have hcop16b : (16 : ℕ).Coprime b := by
      have hcop2b : (2 : ℕ).Coprime b :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
      simpa using hcop2b.pow_left 4
    have h16a : 16 ∣ a := hcop16b.dvd_of_dvd_mul_right h16ab
    obtain ⟨m, hm⟩ := h16a
    exact ⟨⟨m, hm⟩, by omega⟩
  · right
    have hcop16a : (16 : ℕ).Coprime a := by
      have hcop2a : (2 : ℕ).Coprime a :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
      simpa using hcop2a.pow_left 4
    have h16b : 16 ∣ b := hcop16a.dvd_of_dvd_mul_left h16ab
    obtain ⟨m, hm⟩ := h16b
    exact ⟨⟨m, hm⟩, by omega⟩

private theorem r4_quad_res {a b s t p : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (hs : a + b = s ^ 4) (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ 4)
    (hp : p.Prime) (hps : p ∣ s) : ∃ u : ZMod p, u ^ 2 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpab : p ∣ a + b := by
    rw [hs]; exact dvd_trans hps (dvd_pow_self s (by decide : 4 ≠ 0))
  have hab0 : (a : ZMod p) + (b : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a + b) p).mpr hpab
    push_cast at h
    exact h
  have hb_eq : (b : ZMod p) = -(a : ZMod p) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hab0)
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hza
    have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp hza
    have hpb : p ∣ b := by
      have hzb : (b : ZMod p) = 0 := by rw [hb_eq, hza, neg_zero]
      exact (ZMod.natCast_eq_zero_iff b p).mp hzb
    have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hc.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have hphi := phi7_zmod_eq (m := p) ha hquot
  rw [hb_eq] at hphi
  have h7a : 7 * (a : ZMod p) ^ 6 = (t : ZMod p) ^ 4 := by linear_combination hphi
  refine ⟨(t : ZMod p) ^ 2 / (a : ZMod p) ^ 3, ?_⟩
  rw [div_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 4 by decide, show 3 * 2 = 6 by decide, ← h7a]
  exact mul_div_cancel_right₀ (7 : ZMod p) (pow_ne_zero 6 ha0)

private theorem no_sq_seven_zmod5 : ∀ u : ZMod 5, u ^ 2 ≠ 7 := by decide
private theorem no_sq_seven_zmod11 : ∀ u : ZMod 11, u ^ 2 ≠ 7 := by decide
private theorem no_sq_seven_zmod13 : ∀ u : ZMod 13, u ^ 2 ≠ 7 := by decide
private theorem no_sq_seven_zmod17 : ∀ u : ZMod 17, u ^ 2 ≠ 7 := by decide
private theorem no_sq_seven_zmod23 : ∀ u : ZMod 23, u ^ 2 ≠ 7 := by decide

private theorem coprime_b_H {a b : ℕ} (hc : a.Coprime b) : b.Coprime (a ^ 2 + a * b + b ^ 2) := by
  refine Nat.coprime_of_dvd ?_
  intro q hq hqb hqH
  have : Fact q.Prime := ⟨hq⟩
  have hzb := (ZMod.natCast_eq_zero_iff b q).mpr hqb
  have hzH := (ZMod.natCast_eq_zero_iff _ q).mpr hqH
  push_cast at hzH
  rw [hzb] at hzH
  have hza : (a : ZMod q) = 0 := by
    by_contra hn
    have : (a : ZMod q) ^ 2 = 0 := by simpa using hzH
    exact pow_ne_zero 2 hn this
  have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a q).mp hza) hqb
  rw [hc.gcd_eq_one] at hg
  exact hq.ne_one (Nat.eq_one_of_dvd_one hg)

private theorem three_dvd_sub_one_of_dvd_H {a b q : ℕ} (hc : a.Coprime b)
    (hq : q.Prime) (hq3 : 3 < q) (hqH : q ∣ a ^ 2 + a * b + b ^ 2) : 3 ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hBH := coprime_b_H hc
  have hmod := (ZMod.natCast_eq_zero_iff _ q).mpr hqH
  push_cast at hmod
  have hbq : (b : ZMod q) ≠ 0 := by
    intro hz
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff b q).mp hz) hqH
    rw [hBH.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have hcubic : (a : ZMod q) ^ 3 = (b : ZMod q) ^ 3 := by
    linear_combination ((a : ZMod q) - b) * hmod
  have hne : (a : ZMod q) ≠ (b : ZMod q) := by
    intro e
    rw [e] at hmod
    have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 0 := by linear_combination hmod
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp
      ((mul_eq_zero.mp h3b).resolve_right (pow_ne_zero 2 hbq))
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact (OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.equal_or_split
    (by decide : Nat.Prime 3) hbq hcubic).resolve_left hne

private theorem odd_prime_witness_H {a b r s t : ℕ} (ha : 0 < a)
    (hc : a.Coprime b) (h7 : ¬ 7 ∣ a + b) (hrp : r.Prime) (hro : Odd r)
    (hs : a + b = s ^ r) (hs3 : 3 ≤ s) (ht : t < s ^ 6)
    (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ r) (hr_le : r ≤ 7) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧
      (r = 3 → 6 ∣ q - 1) ∧ (5 ≤ r → 6 * r ∣ q - 1) := by
  have hI := OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.split_identity hs (by omega) hquot
  have hcop := (coprime_s_t ha hc h7 hrp.pos hs hquot).pow_left 6
  set H := a ^ 2 + a * b + b ^ 2
  have hsub : (s ^ 6) ^ r - t ^ r = 7 * a * b * H ^ 2 := by omega
  have hH_ge : 3 * (a + b) ^ 2 ≤ 4 * H := by
    dsimp [H]
    have h2 : 4 * ((a : ℤ) ^ 2 + a * b + b ^ 2) - 3 * ((a : ℤ) + b) ^ 2 = ((a : ℤ) - b) ^ 2 := by
      ring
    have h3 : 3 * ((a : ℤ) + b) ^ 2 ≤ 4 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := by
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h3
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    obtain ⟨k, hk⟩ := hro
    omega
  have hH2_gt : r * (s ^ 6 - t) < H ^ 2 := by
    have hsr : s ^ 3 ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr3
    have h4H : 3 * (s ^ 3) ^ 2 ≤ 4 * H := by
      calc
        3 * (s ^ 3) ^ 2 ≤ 3 * (s ^ r) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hsr 2)
        _ = 3 * (a + b) ^ 2 := by rw [← hs]
        _ ≤ 4 * H := hH_ge
    have hs6 : 729 ≤ s ^ 6 := by
      calc
        729 = 3 ^ 6 := by decide
        _ ≤ s ^ 6 := Nat.pow_le_pow_left hs3 6
    have h3s6 : 3 * s ^ 6 ≤ 4 * H := by
      simpa [← pow_mul] using h4H
    have h16 : 9 * (s ^ 6) ^ 2 ≤ 16 * H ^ 2 := by nlinarith
    have hrsub : r * (s ^ 6 - t) ≤ 7 * s ^ 6 :=
      Nat.mul_le_mul hr_le (Nat.sub_le (s ^ 6) t)
    have hstep : 16 * (r * (s ^ 6 - t)) < 9 * (s ^ 6) ^ 2 := by nlinarith
    nlinarith
  have hH2_dvd : H ^ 2 ∣ (s ^ 6) ^ r - t ^ r := by
    rw [hsub]; exact ⟨7 * a * b, by ring⟩
  obtain ⟨q, hq, hqH2, hqr⟩ := OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.exists_split
    hrp hro ht hcop hH2_dvd hH2_gt
  have hqH : q ∣ H := hq.dvd_of_dvd_pow hqH2
  have hq_ge : r + 1 ≤ q := by
    have hq2 := hq.two_le
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hqr
    omega
  have hq2 : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  refine ⟨q, hq, hqH, ?_, ?_⟩
  · intro hr3eq
    subst hr3eq
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hq2 hqr
  · intro hr5
    have hq3 : 3 ∣ q - 1 := three_dvd_sub_one_of_dvd_H hc hq (by omega) hqH
    have hq6 : 6 ∣ q - 1 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hq2 hq3
    have hr6 : r.Coprime 6 := hrp.coprime_iff_not_dvd.mpr (fun h => by
      have hle := Nat.le_of_dvd (by decide : 0 < 6) h
      obtain ⟨k, hk⟩ := hro
      have hr5eq : r = 5 := by omega
      rw [hr5eq] at h
      exact absurd h (by decide))
    exact hr6.symm.mul_dvd_of_dvd_of_dvd hq6 hqr

private theorem r4_witness_H {a b s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h7 : ¬ 7 ∣ a + b) (hs : a + b = s ^ 4) (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (ht_odd : t % 2 = 1) (hquot : a ^ 7 + b ^ 7 = (a + b) * t ^ 4) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 12 ∣ q - 1 := by
  have hI := OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.split_identity hs (by omega) hquot
  have hcop_st := (coprime_s_t ha hc h7 (by decide : 0 < 4) hs hquot).pow_left 6
  set H := a ^ 2 + a * b + b ^ 2
  have hs_mod : s % 2 = 1 := by obtain ⟨k, rfl⟩ := hs_odd; omega
  have hsum_mod4 : (s ^ 12 + t ^ 2) % 4 = 2 := by
    have hs2 : (s ^ 12) % 4 = 1 := by
      have h1 : s ^ 12 = (s ^ 2) ^ 6 := by ring
      have h2 : s ^ 2 % 4 = 1 := by
        have : s % 4 = 1 ∨ s % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [h1]
      simp [Nat.pow_mod, h2]
    have ht2 : (t ^ 2) % 4 = 1 := by
      have : t % 4 = 1 ∨ t % 4 = 3 := by omega
      rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega
  set M := (s ^ 12 + t ^ 2) / 2
  have h2M : 2 * M = s ^ 12 + t ^ 2 := by omega
  have hM_odd : M % 2 = 1 := by omega
  have hM_dvd_prod : M ∣ 7 * a * b * H ^ 2 := by
    have hfac : (s ^ 12 + t ^ 2) ∣ 7 * a * b * H ^ 2 := by
      have hdiff : (s ^ 6) ^ 4 - t ^ 4 = 7 * a * b * H ^ 2 := by omega
      have hge : t ^ 2 ≤ s ^ 12 := by
        have hlt : t ^ 4 ≤ (s ^ 6) ^ 4 := by omega
        have h1 : (t ^ 2) ^ 2 ≤ (s ^ 12) ^ 2 := by
          calc
            (t ^ 2) ^ 2 = t ^ 4 := by ring
            _ ≤ (s ^ 6) ^ 4 := hlt
            _ = (s ^ 12) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have hmul : (s ^ 12 - t ^ 2) * (s ^ 12 + t ^ 2) = (s ^ 6) ^ 4 - t ^ 4 := by
        have hZ : (((s ^ 12 - t ^ 2) * (s ^ 12 + t ^ 2) : ℕ) : ℤ) =
            (((s ^ 6) ^ 4 - t ^ 4 : ℕ) : ℤ) := by
          push_cast
          rw [Nat.cast_sub hge, Nat.cast_sub (show t ^ 4 ≤ (s ^ 6) ^ 4 by omega)]
          push_cast
          ring
        exact_mod_cast hZ
      rw [← hdiff, ← hmul]
      exact dvd_mul_left _ _
    exact dvd_trans ⟨2, by omega⟩ hfac
  have hprime_mod4 : ∀ q : ℕ, q.Prime → q ∣ M → 4 ∣ q - 1 := by
    intro q hq hqM
    have : Fact q.Prime := ⟨hq⟩
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2; omega
    have hq_sum : q ∣ s ^ 12 + t ^ 2 := dvd_trans hqM ⟨2, by omega⟩
    have hmod := (ZMod.natCast_eq_zero_iff _ q).mpr hq_sum
    push_cast at hmod
    have htq : (t : ZMod q) ≠ 0 := by
      intro htz
      rw [htz] at hmod
      have hs12z : (s : ZMod q) ^ 12 = 0 := by simpa using hmod
      have hs6z : ((s ^ 6 : ℕ) : ZMod q) = 0 := by
        have h1 : ((s ^ 6 : ℕ) : ZMod q) ^ 2 = 0 := by push_cast; convert hs12z using 1; ring
        by_contra hn
        exact pow_ne_zero 2 hn h1
      have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff (s ^ 6) q).mp hs6z)
        ((ZMod.natCast_eq_zero_iff t q).mp htz)
      rw [hcop_st.gcd_eq_one] at hg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
    set u : ZMod q := (s : ZMod q) ^ 6 / (t : ZMod q)
    have hu2 : u ^ 2 = -1 := by
      dsimp [u]
      rw [div_pow, ← pow_mul, show 6 * 2 = 12 by decide]
      have hneg : (s : ZMod q) ^ 12 = -((t : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hmod
      rw [hneg, neg_div, div_self (pow_ne_zero 2 htq)]
    have hu4 : u ^ 4 = 1 := by
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hu2]
        _ = 1 := by ring
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hu2
      exact one_ne_zero (neg_eq_zero.mp hu2.symm)
    have hord_dvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
      intro h1
      have h2z : (2 : ZMod q) = 0 := by linear_combination -h1
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with e | e
      · exact hq.ne_one e
      · exact hq_ne2 e
    have hord_eq : orderOf u = 4 := by
      have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hord_dvd
      have hne0 : orderOf u ≠ 0 := by
        intro h0
        rw [h0] at hord_dvd
        exact absurd hord_dvd (by decide)
      have hne1 : orderOf u ≠ 1 := by
        intro h1
        have hp1 := pow_orderOf_eq_one u
        rw [h1, pow_one] at hp1
        have : u ^ 2 = 1 := by rw [hp1, one_pow]
        exact hneg1_ne (hu2.symm.trans this)
      have hne2 : orderOf u ≠ 2 := by
        intro h2
        have hp2 := pow_orderOf_eq_one u
        rw [h2] at hp2
        exact hneg1_ne (hu2.symm.trans hp2)
      have hne3 : orderOf u ≠ 3 := by
        intro h3
        rw [h3] at hord_dvd
        exact absurd hord_dvd (by decide)
      omega
    simpa [hord_eq] using ZMod.orderOf_dvd_card_sub_one hu0
  have hM_cop7 : M.Coprime 7 := by
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
    intro h7M
    have h4 := hprime_mod4 7 (by decide) h7M
    exact absurd h4 (by decide)
  have hM_dvd_abH : M ∣ (a * b) * H ^ 2 := by
    have h1 : M ∣ 7 * ((a * b) * H ^ 2) := by convert hM_dvd_prod using 1; ring
    exact hM_cop7.dvd_of_dvd_mul_left h1
  have hab_lt_M : a * b < M := by
    have h4ab : 4 * (a * b) ≤ s ^ 8 := by
      have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by
        have hZ : 4 * ((a : ℤ) * b) ≤ ((a : ℤ) + b) ^ 2 := by
          nlinarith [sq_nonneg ((a : ℤ) - b)]
        exact_mod_cast hZ
      rw [hs, ← pow_mul] at h1
      exact h1
    have hs4_ge : 81 ≤ s ^ 4 := by
      calc
        81 = 3 ^ 4 := by decide
        _ ≤ s ^ 4 := Nat.pow_le_pow_left hs3 4
    have hs12 : 81 * s ^ 8 ≤ s ^ 12 := by
      calc
        81 * s ^ 8 ≤ s ^ 4 * s ^ 8 := Nat.mul_le_mul_right _ hs4_ge
        _ = s ^ 12 := by ring
    omega
  set g := Nat.gcd M (a * b)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_le : g ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.gcd_dvd_right _ _)
  set d := M / g
  have hd_gt1 : 1 < d := by
    have h1 : g * d = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    nlinarith
  have hd_dvd_M : d ∣ M := ⟨g, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩
  have hd_dvd_H2 : d ∣ H ^ 2 := by
    have hcop_d : d.Coprime (a * b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv : d ∣ (a * b / g) * H ^ 2 := by
      obtain ⟨k, hk⟩ := hM_dvd_abH
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * ((a * b / g) * H ^ 2) = (g * (a * b / g)) * H ^ 2 := by ring
        _ = (a * b) * H ^ 2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = M * k := hk
        _ = (g * d) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = g * (d * k) := by ring
    exact hcop_d.dvd_of_dvd_mul_left hdiv
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hqM : q ∣ M := dvd_trans hqd hd_dvd_M
  have hq4 : 4 ∣ q - 1 := hprime_mod4 q hq hqM
  have hqH : q ∣ H := hq.dvd_of_dvd_pow (dvd_trans hqd hd_dvd_H2)
  have hq_ge5 : 5 ≤ q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hq4
    omega
  have hq3 : 3 ∣ q - 1 := three_dvd_sub_one_of_dvd_H hc hq (by omega) hqH
  exact ⟨q, hq, hqH, (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hq4 hq3⟩

-- Clean-room self-contained FermatLastTheoremFor 7 (eliminates r = 7 unconditionally)

-- Section 1: Elementary Nat / Int arithmetic, modular obstructions, and power splitting

private theorem nat_pow_inj {k a b : ℕ} (hk : k ≠ 0) (h : a ^ k = b ^ k) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt hk))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt hk))

private theorem int_pow7_inj {a b : ℤ} (h : a ^ 7 = b ^ 7) : a = b := by
  have habs : a.natAbs = b.natAbs := by
    apply nat_pow_inj (k := 7) (by decide)
    have h1 := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using h1
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem nat_coprime_of_no_prime_dvd {x y : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ x → ¬ p ∣ y) : x.Coprime y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp (dvd_trans hpd (Nat.gcd_dvd_left x y)) (dvd_trans hpd (Nat.gcd_dvd_right x y))

private theorem int_isCoprime_of_no_prime_dvd {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ y) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp (dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left x y))
    (dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right x y))

private theorem int_isCoprime_prime {x : ℤ} {p : ℕ} (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ x) :
    IsCoprime x (p : ℤ) := by
  apply int_isCoprime_of_no_prime_dvd
  intro q hq hqx hqp
  have hqp' : q ∣ p := Int.ofNat_dvd.mp hqp
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp'
  rw [hqeq] at hqx
  exact hnd hqx

private theorem zmod8_sq_ne_five : ∀ w : ZMod 8, w ^ 2 ≠ 5 := by decide

private theorem int_sq_ne_five_mod8 {w q : ℤ} (h : w ^ 2 = 8 * q + 5) : False := by
  have h8 := congrArg (Int.cast (R := ZMod 8)) h
  push_cast at h8
  have h0 : (8 : ZMod 8) = 0 := by decide
  rw [h0, zero_mul, zero_add] at h8
  exact zmod8_sq_ne_five (w : ZMod 8) h8

private theorem zmod7_sq_add_pow4_ne_zero :
    ∀ a d : ZMod 7, a ≠ 0 → d ≠ 0 → a ^ 2 + d ^ 4 ≠ 0 := by decide

private theorem int_sq_add_pow4_not_dvd7 {a d : ℤ}
    (ha : ¬ (7 : ℤ) ∣ a) (hd : ¬ (7 : ℤ) ∣ d) (h : (7 : ℤ) ∣ a ^ 2 + d ^ 4) : False := by
  have ha0 : (a : ZMod 7) ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp h0)
  have hd0 : (d : ZMod 7) ≠ 0 := by
    intro h0
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d 7).mp h0)
  have hsum : ((a ^ 2 + d ^ 4 : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + d ^ 4) 7).mpr h
  push_cast at hsum
  exact zmod7_sq_add_pow4_ne_zero (a : ZMod 7) (d : ZMod 7) ha0 hd0 hsum

private theorem int_sq_mod8_of_odd {x : ℤ} (hx : Odd x) : ∃ r : ℤ, x ^ 2 = 8 * r + 1 := by
  obtain ⟨k, rfl⟩ := hx
  set q : ℤ := k / 2
  by_cases h : k % 2 = 0
  · refine ⟨2 * q ^ 2 + q, ?_⟩
    have hk : k = 2 * q := by omega
    rw [hk]; ring
  · refine ⟨2 * q ^ 2 + 3 * q + 1, ?_⟩
    have hk : k = 2 * q + 1 := by omega
    rw [hk]; ring

private theorem nat_coprime_mul_eq_pow {x y c k : ℕ} (hk : 0 < k)
    (hcop : x.Coprime y) (hmul : x * y = c ^ k) :
    ∃ u v : ℕ, x = u ^ k ∧ y = v ^ k ∧ u.Coprime v ∧ u * v = c := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  have huv : u * v = c := by
    apply nat_pow_inj (Nat.ne_of_gt hk)
    rw [mul_pow, ← hu, ← hv, hmul]
  have huv_cop : u.Coprime v := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpu hpv
    have hpx : p ∣ x := by rw [hu]; exact dvd_pow hpu (Nat.ne_of_gt hk)
    have hpy : p ∣ y := by rw [hv]; exact dvd_pow hpv (Nat.ne_of_gt hk)
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  exact ⟨u, v, hu, hv, huv_cop, huv⟩

private theorem nat_coprime_mul_eq_343_pow4 {x y b : ℕ} (hb : 0 < b)
    (hcop : x.Coprime y) (hmul : x * y = 343 * b ^ 4) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 7 ∣ d ∧
      ((x = 343 * c ^ 4 ∧ y = d ^ 4) ∨ (x = d ^ 4 ∧ y = 343 * c ^ 4)) := by
  have h7p : Nat.Prime 7 := by decide
  by_cases h7y : 7 ∣ y
  · have h7nx : ¬ 7 ∣ x := by
      intro h7x
      have h7g : 7 ∣ Nat.gcd x y := Nat.dvd_gcd h7x h7y
      rw [hcop.gcd_eq_one] at h7g
      omega
    have hcop7 : x.Coprime 343 := by
      have h1 : x.Coprime (7 ^ 3) := ((h7p.coprime_iff_not_dvd.mpr h7nx).symm).pow_right 3
      simpa using h1
    have h343y : 343 ∣ y := hcop7.symm.dvd_of_dvd_mul_left ⟨b ^ 4, hmul⟩
    obtain ⟨y', hy'⟩ := h343y
    have hmul' : x * y' = b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 343)
      calc
        343 * (x * y') = x * (343 * y') := by ring
        _ = x * y := by rw [← hy']
        _ = 343 * b ^ 4 := hmul
    have hcop' : x.Coprime y' := hcop.coprime_dvd_right ⟨343, by rw [hy']; ring⟩
    obtain ⟨d, c, hd, hc, hdc, hmulb⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 4) hcop' hmul'
    have hcd : c * d = b := by rw [mul_comm]; exact hmulb
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hcd; omega)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hcd; omega)
    have h7nd : ¬ 7 ∣ d := fun h7d => h7nx (by rw [hd]; exact dvd_pow h7d (by decide))
    exact ⟨c, d, hc_pos, hd_pos, hdc.symm, hcd, h7nd, Or.inr ⟨hd, by rw [hy', hc]⟩⟩
  · have hcop7 : y.Coprime 343 := by
      have h1 : y.Coprime (7 ^ 3) := ((h7p.coprime_iff_not_dvd.mpr h7y).symm).pow_right 3
      simpa using h1
    have h343x : 343 ∣ x := hcop7.symm.dvd_of_dvd_mul_right ⟨b ^ 4, hmul⟩
    obtain ⟨x', hx'⟩ := h343x
    have hmul' : x' * y = b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 343)
      calc
        343 * (x' * y) = (343 * x') * y := by ring
        _ = x * y := by rw [← hx']
        _ = 343 * b ^ 4 := hmul
    have hcop' : x'.Coprime y := hcop.coprime_dvd_left ⟨343, by rw [hx']; ring⟩
    obtain ⟨c, d, hc, hd, hcd_cop, hcd⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 4) hcop' hmul'
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hcd; omega)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hcd; omega)
    have h7nd : ¬ 7 ∣ d := fun h7d => h7y (by rw [hd]; exact dvd_pow h7d (by decide))
    exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, Or.inl ⟨by rw [hx', hc], hd⟩⟩

private theorem int_dvd_iff_natAbs_dvd {a b : ℤ} : a ∣ b ↔ a.natAbs ∣ b.natAbs := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.natAbs, by rw [Int.natAbs_mul]⟩
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
    · exact ⟨(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨-(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨-(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩

private theorem nat_coprime_mul_eq_5488_pow4 {x y b : ℕ} (hb : 0 < b)
    (hcop : x.Coprime y) (hmul : x * y = 5488 * b ^ 4) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 2 ∣ d ∧
      ((¬ 7 ∣ d ∧ x + y = 5488 * c ^ 4 + d ^ 4) ∨
       (¬ 7 ∣ c ∧ x + y = 16 * c ^ 4 + 343 * d ^ 4)) := by
  have h2p : Nat.Prime 2 := Nat.prime_two
  have aux : ∀ u v : ℕ, u.Coprime v → u * v = 5488 * b ^ 4 → ¬ 2 ∣ v →
      ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 2 ∣ d ∧
        ((¬ 7 ∣ d ∧ u + v = 5488 * c ^ 4 + d ^ 4) ∨
         (¬ 7 ∣ c ∧ u + v = 16 * c ^ 4 + 343 * d ^ 4)) := by
    intro u v huv hmul' hv2
    have hcop16 : v.Coprime 16 := by
      have h1 : v.Coprime (2 ^ 4) := ((h2p.coprime_iff_not_dvd.mpr hv2).symm).pow_right 4
      simpa using h1
    have h16u : 16 ∣ u := hcop16.symm.dvd_of_dvd_mul_right ⟨343 * b ^ 4, by linarith only [hmul']⟩
    obtain ⟨u1, hu1⟩ := h16u
    have hmul1 : u1 * v = 343 * b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      calc
        16 * (u1 * v) = (16 * u1) * v := by ring
        _ = u * v := by rw [← hu1]
        _ = 16 * (343 * b ^ 4) := by linarith only [hmul']
    have hcop1 : u1.Coprime v := huv.coprime_dvd_left ⟨16, by rw [hu1]; ring⟩
    obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, hsplit⟩ :=
      nat_coprime_mul_eq_343_pow4 hb hcop1 hmul1
    rcases hsplit with ⟨hu1c, hvd⟩ | ⟨hu1d, hvc⟩
    · have h2nd : ¬ 2 ∣ d := fun h2d => hv2 (by rw [hvd]; exact dvd_pow h2d (by decide))
      refine ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inl ⟨h7nd, ?_⟩⟩
      rw [hu1, hu1c, hvd]; ring
    · have h2nc : ¬ 2 ∣ c := fun h2c => hv2 (by rw [hvc]; exact dvd_mul_of_dvd_right (dvd_pow h2c (by decide)) 343)
      refine ⟨d, c, hd_pos, hc_pos, hcd_cop.symm, by rw [mul_comm]; exact hcd, h2nc, Or.inr ⟨h7nd, ?_⟩⟩
      rw [hu1, hu1d, hvc]
  by_cases h2y : 2 ∣ y
  · have h2nx : ¬ 2 ∣ x := by
      intro h2x
      have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
      rw [hcop.gcd_eq_one] at h2g
      omega
    obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, hres⟩ :=
      aux y x hcop.symm (by rw [mul_comm]; exact hmul) h2nx
    rcases hres with ⟨h7nd, hsum⟩ | ⟨h7nc, hsum⟩
    · exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inl ⟨h7nd, by linarith only [hsum]⟩⟩
    · exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inr ⟨h7nc, by linarith only [hsum]⟩⟩
  · exact aux x y hcop hmul h2y

private theorem int_coprime_mul_eq_pow7 {x y w : ℤ}
    (hcop : IsCoprime x y) (hmul : x * y = w ^ 7) :
    ∃ a b : ℤ, x = a ^ 7 ∧ y = b ^ 7 ∧ IsCoprime a b ∧ a * b = w := by
  have hcop_nat : x.natAbs.Coprime y.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hmul_nat : x.natAbs * y.natAbs = w.natAbs ^ 7 := by
    have h1 := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  obtain ⟨a0, b0, ha0, hb0, hab0_cop, _⟩ :=
    nat_coprime_mul_eq_pow (by decide : 0 < 7) hcop_nat hmul_nat
  let a : ℤ := if 0 ≤ x then (a0 : ℤ) else -(a0 : ℤ)
  let b : ℤ := if 0 ≤ y then (b0 : ℤ) else -(b0 : ℤ)
  have ha7 : x = a ^ 7 := by
    dsimp only [a]
    split_ifs with hx
    · have h1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
      rw [← h1, ha0]; push_cast; rfl
    · have h1 : (x.natAbs : ℤ) = -x := by
        rcases Int.natAbs_eq x with h | h <;> omega
      have h2 : (-(a0 : ℤ)) ^ 7 = -((a0 : ℤ) ^ 7) := by ring
      rw [h2]
      have h3 : ((a0 ^ 7 : ℕ) : ℤ) = -x := by rw [← ha0]; exact h1
      push_cast at h3
      linarith only [h3]
  have hb7 : y = b ^ 7 := by
    dsimp only [b]
    split_ifs with hy
    · have h1 : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
      rw [← h1, hb0]; push_cast; rfl
    · have h1 : (y.natAbs : ℤ) = -y := by
        rcases Int.natAbs_eq y with h | h <;> omega
      have h2 : (-(b0 : ℤ)) ^ 7 = -((b0 : ℤ) ^ 7) := by ring
      rw [h2]
      have h3 : ((b0 ^ 7 : ℕ) : ℤ) = -y := by rw [← hb0]; exact h1
      push_cast at h3
      linarith only [h3]
  have hab_cop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have ha_abs : a.natAbs = a0 := by
      dsimp only [a]; split_ifs <;> simp
    have hb_abs : b.natAbs = b0 := by
      dsimp only [b]; split_ifs <;> simp
    change Nat.gcd a.natAbs b.natAbs = 1
    rw [ha_abs, hb_abs]
    exact hab0_cop.gcd_eq_one
  have hab_eq : a * b = w := by
    apply int_pow7_inj
    rw [mul_pow, ← ha7, ← hb7, hmul]
  exact ⟨a, b, ha7, hb7, hab_cop, hab_eq⟩

-- Section 2: Elementary mutual 2-descent on Q1 and Q2

private theorem q1_not_seven_dvd_A {W A B : ℕ} (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    ¬ 7 ∣ A := by
  intro h7A
  obtain ⟨A1, hA1⟩ := h7A
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hA_cast : (A : ℤ) = 7 * (A1 : ℤ) := by rw [hA1]; push_cast; ring
  rw [hA_cast] at hQ
  have hW7 : (7 : ℤ) ∣ (W : ℤ) := h7p.dvd_of_dvd_pow (n := 2)
    ⟨49 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4),
      by linear_combination hQ⟩
  obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp hW7
  have hW_cast : (W : ℤ) = 7 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hQ
  have hQ' : (W1 : ℤ) ^ 2 = 7 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4) := by
    have h1 : 49 * (W1 : ℤ) ^ 2 = 49 * (7 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4)) := by
      linear_combination hQ
    linarith only [h1]
  have hW17 : (7 : ℤ) ∣ (W1 : ℤ) := h7p.dvd_of_dvd_pow ⟨_, hQ'⟩
  obtain ⟨W2, hW2⟩ := Int.ofNat_dvd.mp hW17
  have hW1_cast : (W1 : ℤ) = 7 * (W2 : ℤ) := by rw [hW2]; push_cast; ring
  rw [hW1_cast] at hQ'
  have h7B4 : (7 : ℤ) ∣ 16 * (B : ℤ) ^ 4 := by
    refine ⟨(W2 : ℤ) ^ 2 - (A1 : ℤ) ^ 4 + 3 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2, ?_⟩
    have h1 : 7 * (16 * (B : ℤ) ^ 4) = 7 * (7 * ((W2 : ℤ) ^ 2 - (A1 : ℤ) ^ 4 + 3 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2)) := by
      linear_combination -hQ'
    linarith only [h1]
  have h7B : (7 : ℤ) ∣ (B : ℤ) := by
    rcases h7p.dvd_or_dvd h7B4 with h16 | hB4
    · exfalso
      have : 7 ∣ 16 := Int.ofNat_dvd.mp h16
      omega
    · exact h7p.dvd_of_dvd_pow hB4
  have h7g : 7 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A1, hA1⟩ (Int.ofNat_dvd.mp h7B)
  rw [hcop.gcd_eq_one] at h7g
  omega

private theorem q2_not_seven_dvd_A {W A B : ℕ} (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    ¬ 7 ∣ A := by
  intro h7A
  obtain ⟨A1, hA1⟩ := h7A
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hA_cast : (A : ℤ) = 7 * (A1 : ℤ) := by rw [hA1]; push_cast; ring
  rw [hA_cast] at hQ
  have hW7 : (7 : ℤ) ∣ (W : ℤ) := h7p.dvd_of_dvd_pow (n := 2)
    ⟨49 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4),
      by linear_combination hQ⟩
  obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp hW7
  have hW_cast : (W : ℤ) = 7 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hQ
  have hQ' : (W1 : ℤ) ^ 2 = 7 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4) := by
    have h1 : 49 * (W1 : ℤ) ^ 2 = 49 * (7 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4)) := by
      linear_combination hQ
    linarith only [h1]
  have hW17 : (7 : ℤ) ∣ (W1 : ℤ) := h7p.dvd_of_dvd_pow ⟨_, hQ'⟩
  obtain ⟨W2, hW2⟩ := Int.ofNat_dvd.mp hW17
  have hW1_cast : (W1 : ℤ) = 7 * (W2 : ℤ) := by rw [hW2]; push_cast; ring
  rw [hW1_cast] at hQ'
  have h7B4 : (7 : ℤ) ∣ (B : ℤ) ^ 4 := by
    refine ⟨(A1 : ℤ) ^ 4 + 6 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (W2 : ℤ) ^ 2, ?_⟩
    have h1 : 7 * (B : ℤ) ^ 4 = 7 * (7 * ((A1 : ℤ) ^ 4 + 6 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (W2 : ℤ) ^ 2)) := by
      linear_combination hQ'
    linarith only [h1]
  have h7B : (7 : ℤ) ∣ (B : ℤ) := h7p.dvd_of_dvd_pow h7B4
  have h7g : 7 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A1, hA1⟩ (Int.ofNat_dvd.mp h7B)
  rw [hcop.gcd_eq_one] at h7g
  omega

private theorem q2_not_both_odd {W A B : ℕ} (hA : ¬ 2 ∣ A) (hB : ¬ 2 ∣ B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    False := by
  have hAo : Odd (A : ℤ) := ⟨(A / 2 : ℕ), by omega⟩
  have hBo : Odd (B : ℤ) := ⟨(B / 2 : ℕ), by omega⟩
  obtain ⟨r, hr⟩ := int_sq_mod8_of_odd hAo
  obtain ⟨s, hs⟩ := int_sq_mod8_of_odd hBo
  set K : ℤ := 2 * r + 294 * s + 37
  have hK_eq : (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 = 4 * K := by
    dsimp only [K]; linarith only [hr, hs]
  have hKo : Odd K := ⟨r + 147 * s + 18, by dsimp only [K]; ring⟩
  have hW16 : (W : ℤ) ^ 2 = 16 * (K ^ 2 - 1372 * (B : ℤ) ^ 4) := by
    have hcs : ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) ^ 2 - (W : ℤ) ^ 2 = 21952 * (B : ℤ) ^ 4 := by
      linear_combination -hQ
    rw [hK_eq] at hcs
    linear_combination -hcs
  have h4W : 4 ∣ W := by
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    have h2W : (2 : ℤ) ∣ (W : ℤ) := h2p.dvd_of_dvd_pow (n := 2)
      ⟨8 * (K ^ 2 - 1372 * (B : ℤ) ^ 4), by linear_combination hW16⟩
    obtain ⟨W0, hW0⟩ := Int.ofNat_dvd.mp h2W
    have hW0_eq : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    rw [hW0_eq] at hW16
    have h2W0 : (2 : ℤ) ∣ (W0 : ℤ) := h2p.dvd_of_dvd_pow (n := 2)
      ⟨2 * (K ^ 2 - 1372 * (B : ℤ) ^ 4), by
        have h1 : 4 * (W0 : ℤ) ^ 2 = 4 * (2 * (2 * (K ^ 2 - 1372 * (B : ℤ) ^ 4))) := by
          linear_combination hW16
        linarith only [h1]⟩
    obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp h2W0
    exact ⟨W1, by rw [hW0, hW1]; ring⟩
  obtain ⟨W1, hW1⟩ := h4W
  have hW_cast : (W : ℤ) = 4 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hW16
  have hW1_sq : (W1 : ℤ) ^ 2 = K ^ 2 - 1372 * (B : ℤ) ^ 4 := by
    have h1 : 16 * (W1 : ℤ) ^ 2 = 16 * (K ^ 2 - 1372 * (B : ℤ) ^ 4) := by linear_combination hW16
    linarith only [h1]
  obtain ⟨t, ht⟩ := int_sq_mod8_of_odd hKo
  have hB4 : (B : ℤ) ^ 4 = (8 * s + 1) ^ 2 := by
    have : (B : ℤ) ^ 4 = ((B : ℤ) ^ 2) ^ 2 := by ring
    rw [this, hs]
  rw [ht, hB4] at hW1_sq
  exact int_sq_ne_five_mod8 (w := (W1 : ℤ))
    (q := t - 10976 * s ^ 2 - 2744 * s - 172) (by linear_combination hW1_sq)

private theorem q1_B_even {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    2 ∣ B := by
  by_contra h2B
  have h7A : ¬ 7 ∣ A := q1_not_seven_dvd_A hcop hQ
  set X : ℤ := 2 * (W : ℤ) + (2 * (A : ℤ) ^ 2 - 147 * (B : ℤ) ^ 2)
  set Y : ℤ := 2 * (W : ℤ) - (2 * (A : ℤ) ^ 2 - 147 * (B : ℤ) ^ 2)
  have hXY : X * Y = 343 * (B : ℤ) ^ 4 := by
    dsimp only [X, Y]; linear_combination 4 * hQ
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = 4 * (W : ℤ) := by dsimp only [X, Y]; ring
  have hWnn : (0 : ℤ) ≤ (W : ℤ) := by exact_mod_cast Nat.zero_le W
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum, hWnn]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum, hWnn]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 343 * B ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((343 * B ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_ne2 : p ≠ 2 := by
      intro h2
      have h2prod : 2 ∣ 343 * B ^ 4 := by rw [← hXY_nat, ← h2]; exact dvd_mul_of_dvd_left hpX _
      rcases Nat.prime_two.dvd_mul.mp h2prod with h2c | h2b
      · omega
      · exact h2B (Nat.prime_two.dvd_of_dvd_pow h2b)
    have hp_prod : p ∣ 343 * B ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B : p = 7 ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hp_prod with hp343 | hpB4
      · rw [show (343 : ℕ) = 7 ^ 3 by decide] at hp343
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp343))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_diff : (p : ℤ) ∣ 4 * (A : ℤ) ^ 2 - 294 * (B : ℤ) ^ 2 := by
      have h1 : X - Y = 4 * (A : ℤ) ^ 2 - 294 * (B : ℤ) ^ 2 := by dsimp only [X, Y]; ring
      rw [← h1]; exact dvd_sub hpX' hpY'
    have hp_294B2 : (p : ℤ) ∣ 294 * (B : ℤ) ^ 2 := by
      rcases hp_7_or_B with rfl | hpB
      · exact ⟨42 * (B : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB) (by decide : 2 ≠ 0)) 294
    have hp_4A2 : (p : ℤ) ∣ 4 * (A : ℤ) ^ 2 := by
      have h1 := dvd_add hp_diff hp_294B2
      simpa [sub_add_cancel] using h1
    have hpA : p ∣ A := by
      rcases hp_int.dvd_or_dvd hp_4A2 with hp4 | hpA2
      · exfalso
        have hp22 : p ∣ 4 := Int.ofNat_dvd.mp hp4
        rw [show (4 : ℕ) = 2 ^ 2 by decide] at hp22
        exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp22))
      · exact Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B with rfl | hpB
    · exact h7A hpA
    · have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, _, _, _, hcd, h7nd, hsplit⟩ :=
    nat_coprime_mul_eq_343_pow4 hB hXY_cop hXY_nat
  have hB_eq : (B : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  have hdiff : X - Y = 4 * (A : ℤ) ^ 2 - 294 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    dsimp only [X, Y]; rw [hB_eq]; ring
  rcases hsplit with ⟨hXeq, hYeq⟩ | ⟨hXeq, hYeq⟩
  · have hX' : X = 343 * (c : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = (d : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have h7A_int : ¬ (7 : ℤ) ∣ 2 * (A : ℤ) := by
      intro h7
      have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      rcases h7p.dvd_or_dvd h7 with h72 | h7a
      · have : 7 ∣ 2 := Int.ofNat_dvd.mp h72; omega
      · exact h7A (Int.ofNat_dvd.mp h7a)
    have h7d_int : ¬ (7 : ℤ) ∣ (d : ℤ) := fun h => h7nd (Int.ofNat_dvd.mp h)
    have hsum7 : (7 : ℤ) ∣ (2 * (A : ℤ)) ^ 2 + (d : ℤ) ^ 4 := by
      refine ⟨42 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 49 * (c : ℤ) ^ 4, ?_⟩
      linear_combination -hdiff + hX' - hY'
    exact int_sq_add_pow4_not_dvd7 h7A_int h7d_int hsum7
  · have hX' : X = (d : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = 343 * (c : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have hQ2 : ((2 * A : ℕ) : ℤ) ^ 2 =
        (d : ℤ) ^ 4 + 294 * (d : ℤ) ^ 2 * (c : ℤ) ^ 2 - 343 * (c : ℤ) ^ 4 := by
      push_cast; linear_combination -hdiff + hX' - hY'
    have h2nc : ¬ 2 ∣ c := fun h2c => h2B (by rw [← hcd]; exact dvd_mul_of_dvd_left h2c d)
    have h2nd : ¬ 2 ∣ d := fun h2d => h2B (by rw [← hcd]; exact dvd_mul_of_dvd_right h2d c)
    exact q2_not_both_odd h2nd h2nc hQ2

private theorem q1_step_to_q2 {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    ∃ W' A' B' : ℕ, 0 < A' ∧ 0 < B' ∧ B' < B ∧ A'.Coprime B' ∧
      (W' : ℤ) ^ 2 = (A' : ℤ) ^ 4 + 294 * (A' : ℤ) ^ 2 * (B' : ℤ) ^ 2 - 343 * (B' : ℤ) ^ 4 := by
  have h2B : 2 ∣ B := q1_B_even hB hcop hQ
  have h7A : ¬ 7 ∣ A := q1_not_seven_dvd_A hcop hQ
  obtain ⟨B1, hB1⟩ := h2B
  have hB1_pos : 0 < B1 := by omega
  have h2nA : ¬ 2 ∣ A := by
    intro h2A
    have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A ⟨B1, hB1⟩
    rw [hcop.gcd_eq_one] at h2g
    omega
  have hB_cast : (B : ℤ) = 2 * (B1 : ℤ) := by rw [hB1]; push_cast; ring
  rw [hB_cast] at hQ
  have hcs : (W : ℤ) ^ 2 - ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) ^ 2 = 4 * 343 * (B1 : ℤ) ^ 4 := by
    linear_combination hQ
  have h2nW : ¬ 2 ∣ W := by
    intro h2W
    obtain ⟨W0, hW0⟩ := h2W
    have hW_cast : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    have hA_odd : ∃ k : ℤ, (A : ℤ) = 2 * k + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hA_odd
    rw [hW_cast, hk] at hQ
    have : (2 : ℤ) ∣ 1 := by
      refine ⟨2 * (W0 : ℤ) ^ 2 - 8 * k ^ 4 - 16 * k ^ 3 - 12 * k ^ 2 - 4 * k +
        294 * (2 * k + 1) ^ 2 * (B1 : ℤ) ^ 2 - 43904 * (B1 : ℤ) ^ 4, ?_⟩
      linear_combination -hQ
    omega
  have h2sum : (2 : ℤ) ∣ (W : ℤ) + ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) := by
    have hW_odd : ∃ k : ℤ, (W : ℤ) = 2 * k + 1 := ⟨(W / 2 : ℕ), by omega⟩
    have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hW_odd
    obtain ⟨l, hl⟩ := hA_odd
    refine ⟨k + 2 * l ^ 2 + 2 * l + 1 - 147 * (B1 : ℤ) ^ 2, ?_⟩
    rw [hk, hl]; ring
  have h2diff : (2 : ℤ) ∣ (W : ℤ) - ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) := by
    have hW_odd : ∃ k : ℤ, (W : ℤ) = 2 * k + 1 := ⟨(W / 2 : ℕ), by omega⟩
    have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hW_odd
    obtain ⟨l, hl⟩ := hA_odd
    refine ⟨k - 2 * l ^ 2 - 2 * l + 147 * (B1 : ℤ) ^ 2, ?_⟩
    rw [hk, hl]; ring
  obtain ⟨X, hX⟩ := h2sum
  obtain ⟨Y, hY⟩ := h2diff
  have hXY : X * Y = 343 * (B1 : ℤ) ^ 4 := by
    have h1 : (2 * X) * (2 * Y) = 4 * 343 * (B1 : ℤ) ^ 4 := by
      rw [← hX, ← hY]; linear_combination hcs
    linarith only [h1]
  have hB1pos_int : (0 : ℤ) < (B1 : ℤ) := by exact_mod_cast hB1_pos
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = (W : ℤ) := by linarith only [hX, hY]
  have hWnn : (0 : ℤ) ≤ (W : ℤ) := by exact_mod_cast Nat.zero_le W
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum, hWnn]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum, hWnn]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 343 * B1 ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((343 * B1 ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_diff : (p : ℤ) ∣ (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by
      have h1 : X - Y = (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by linarith only [hX, hY]
      rw [← h1]; exact dvd_sub hpX' hpY'
    have hp_prod : p ∣ 343 * B1 ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B1 : p = 7 ∨ p ∣ B1 := by
      rcases hp.dvd_mul.mp hp_prod with hp343 | hpB4
      · rw [show (343 : ℕ) = 7 ^ 3 by decide] at hp343
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp343))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_294 : (p : ℤ) ∣ 294 * (B1 : ℤ) ^ 2 := by
      rcases hp_7_or_B1 with rfl | hpB1
      · exact ⟨42 * (B1 : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB1) (by decide : 2 ≠ 0)) 294
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by
      have h1 := dvd_add hp_diff hp_294
      simpa [sub_add_cancel] using h1
    have hpA : p ∣ A := Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B1 with rfl | hpB1
    · exact h7A hpA
    · have hpB : p ∣ B := by rw [hB1]; exact dvd_mul_of_dvd_right hpB1 2
      have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, hsplit⟩ :=
    nat_coprime_mul_eq_343_pow4 hB1_pos hXY_cop hXY_nat
  have hB1_eq : (B1 : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  have hdiff : X - Y = (A : ℤ) ^ 2 - 294 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    have h1 : X - Y = (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by linarith only [hX, hY]
    rw [h1, hB1_eq]; ring
  rcases hsplit with ⟨hXeq, hYeq⟩ | ⟨hXeq, hYeq⟩
  · exfalso
    have hX' : X = 343 * (c : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = (d : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have h7A_int : ¬ (7 : ℤ) ∣ (A : ℤ) := fun h => h7A (Int.ofNat_dvd.mp h)
    have h7d_int : ¬ (7 : ℤ) ∣ (d : ℤ) := fun h => h7nd (Int.ofNat_dvd.mp h)
    have hsum7 : (7 : ℤ) ∣ (A : ℤ) ^ 2 + (d : ℤ) ^ 4 := by
      refine ⟨42 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 49 * (c : ℤ) ^ 4, ?_⟩
      linarith only [hdiff, hX', hY']
    exact int_sq_add_pow4_not_dvd7 h7A_int h7d_int hsum7
  · have hX' : X = (d : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = 343 * (c : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have hc_lt : c < B := by
      have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c hd_pos
      omega
    refine ⟨A, d, c, hd_pos, hc_pos, hc_lt, hcd_cop.symm, ?_⟩
    linarith only [hdiff, hX', hY']

private theorem q2_step_to_q1 {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    ∃ W' A' B' : ℕ, 0 < A' ∧ 0 < B' ∧ B' ≤ B ∧ A'.Coprime B' ∧
      (W' : ℤ) ^ 2 = (A' : ℤ) ^ 4 - 147 * (A' : ℤ) ^ 2 * (B' : ℤ) ^ 2 + 5488 * (B' : ℤ) ^ 4 := by
  have h7A : ¬ 7 ∣ A := q2_not_seven_dvd_A hcop hQ
  have hpar : (2 ∣ A ∧ ¬ 2 ∣ B) ∨ (¬ 2 ∣ A ∧ 2 ∣ B) := by
    by_cases h2A : 2 ∣ A
    · have h2nB : ¬ 2 ∣ B := by
        intro h2B
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcop.gcd_eq_one] at h2g
        omega
      exact Or.inl ⟨h2A, h2nB⟩
    · by_cases h2B : 2 ∣ B
      · exact Or.inr ⟨h2A, h2B⟩
      · exact (q2_not_both_odd h2A h2B hQ).elim
  have hM_odd : Odd ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) := by
    rcases hpar with ⟨⟨a1, ha1⟩, h2nB⟩ | ⟨h2nA, ⟨b1, hb1⟩⟩
    · have hB_odd : ∃ l : ℤ, (B : ℤ) = 2 * l + 1 := ⟨(B / 2 : ℕ), by omega⟩
      obtain ⟨l, hl⟩ := hB_odd
      have hA_cast : (A : ℤ) = 2 * (a1 : ℤ) := by rw [ha1]; push_cast; ring
      refine ⟨2 * (a1 : ℤ) ^ 2 + 147 * (2 * l ^ 2 + 2 * l) + 73, ?_⟩
      rw [hA_cast, hl]; ring
    · have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
      obtain ⟨l, hl⟩ := hA_odd
      have hB_cast : (B : ℤ) = 2 * (b1 : ℤ) := by rw [hb1]; push_cast; ring
      refine ⟨2 * l ^ 2 + 2 * l + 294 * (b1 : ℤ) ^ 2, ?_⟩
      rw [hl, hB_cast]; ring
  have hcs : ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) ^ 2 - (W : ℤ) ^ 2 = 21952 * (B : ℤ) ^ 4 := by
    linear_combination -hQ
  have hW_odd : Odd (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    by_contra hWn
    have h2W : 2 ∣ W := by
      by_contra h2nW
      exact hWn ⟨(W / 2 : ℕ), by omega⟩
    obtain ⟨W0, hW0⟩ := h2W
    have hW_cast : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    rw [hm, hW_cast] at hcs
    have : (2 : ℤ) ∣ 1 := by
      refine ⟨10976 * (B : ℤ) ^ 4 + 2 * (W0 : ℤ) ^ 2 - 2 * m ^ 2 - 2 * m, ?_⟩
      linear_combination hcs
    omega
  have h2sum : (2 : ℤ) ∣ ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) + (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    obtain ⟨w, hw⟩ := hW_odd
    exact ⟨m + w + 1, by rw [hm, hw]; ring⟩
  have h2diff : (2 : ℤ) ∣ ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) - (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    obtain ⟨w, hw⟩ := hW_odd
    exact ⟨m - w, by rw [hm, hw]; ring⟩
  obtain ⟨X, hX⟩ := h2sum
  obtain ⟨Y, hY⟩ := h2diff
  have hXY : X * Y = 5488 * (B : ℤ) ^ 4 := by
    have h1 : (2 * X) * (2 * Y) = 21952 * (B : ℤ) ^ 4 := by
      rw [← hX, ← hY]; linear_combination hcs
    linarith only [h1]
  have hBpos_int : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 := by linarith only [hX, hY]
  have hsum_pos : 0 < X + Y := by rw [hsum]; positivity
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum_pos]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum_pos]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 5488 * B ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((5488 * B ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_sum : (p : ℤ) ∣ (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 := by
      rw [← hsum]; exact dvd_add hpX' hpY'
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hp_sum
      obtain ⟨m, hm⟩ := hM_odd
      obtain ⟨k, hk⟩ := hp_sum
      omega
    have hp_prod : p ∣ 5488 * B ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B : p = 7 ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hp_prod with hp5488 | hpB4
      · rw [show (5488 : ℕ) = 2 ^ 4 * 7 ^ 3 by decide] at hp5488
        rcases hp.dvd_mul.mp hp5488 with hp24 | hp73
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp24)) hp_ne2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp73))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_147 : (p : ℤ) ∣ 147 * (B : ℤ) ^ 2 := by
      rcases hp_7_or_B with rfl | hpB
      · exact ⟨21 * (B : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB) (by decide : 2 ≠ 0)) 147
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by
      have h1 := dvd_sub hp_sum hp_147
      simpa [add_sub_cancel_right] using h1
    have hpA : p ∣ A := Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B with rfl | hpB
    · exact h7A hpA
    · have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, hres⟩ :=
    nat_coprime_mul_eq_5488_pow4 hB hXY_cop hXY_nat
  have hB_eq : (B : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  rcases hres with ⟨_, hsum_eq⟩ | ⟨_, hsum_eq⟩
  · have hsum_int : X + Y = 5488 * (c : ℤ) ^ 4 + (d : ℤ) ^ 4 := by
      have h1 : ((X.toNat + Y.toNat : ℕ) : ℤ) = ((5488 * c ^ 4 + d ^ 4 : ℕ) : ℤ) := by
        exact_mod_cast hsum_eq
      push_cast at h1
      rw [hX_cast, hY_cast] at h1
      exact h1
    have hc_le : c ≤ B := by
      have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c hd_pos
      omega
    refine ⟨A, d, c, hd_pos, hc_pos, hc_le, hcd_cop.symm, ?_⟩
    rw [hB_eq] at hsum
    linarith only [hsum, hsum_int]
  · exfalso
    have hsum_int : X + Y = 16 * (c : ℤ) ^ 4 + 343 * (d : ℤ) ^ 4 := by
      have h1 : ((X.toNat + Y.toNat : ℕ) : ℤ) = ((16 * c ^ 4 + 343 * d ^ 4 : ℕ) : ℤ) := by
        exact_mod_cast hsum_eq
      push_cast at h1
      rw [hX_cast, hY_cast] at h1
      exact h1
    have hQ1_alt : ((4 * A : ℕ) : ℤ) ^ 2 =
        ((4 * c : ℕ) : ℤ) ^ 4 - 147 * ((4 * c : ℕ) : ℤ) ^ 2 * (d : ℤ) ^ 2 +
        5488 * (d : ℤ) ^ 4 := by
      rw [hB_eq] at hsum
      have hA2 : (A : ℤ) ^ 2 = 16 * (c : ℤ) ^ 4 - 147 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 343 * (d : ℤ) ^ 4 := by
        linarith only [hsum, hsum_int]
      push_cast
      linear_combination 16 * hA2
    have h4c_cop : (4 * c).Coprime d := by
      have h4_cop : Nat.Coprime 4 d := by
        have h1 : (2 ^ 2).Coprime d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left 2
        simpa using h1
      exact h4_cop.mul_left hcd_cop
    exact h2nd (q1_B_even hd_pos h4c_cop hQ1_alt)

private theorem no_q1 : ∀ B : ℕ, ∀ W A : ℕ, 0 < B → A.Coprime B →
    (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4 →
    False := by
  intro B
  refine Nat.strong_induction_on B ?_
  intro B ih W A hB hcop hQ
  obtain ⟨W1, A1, B1, _, hB1_pos, hB1_lt, hcop1, hQ2⟩ := q1_step_to_q2 hB hcop hQ
  obtain ⟨W2, A2, B2, _, hB2_pos, hB2_le, hcop2, hQ1'⟩ := q2_step_to_q1 hB1_pos hcop1 hQ2
  exact ih B2 (Nat.lt_of_le_of_lt hB2_le hB1_lt) W2 A2 hB2_pos hcop2 hQ1'

-- Section 3: Barlow-Abel 7th-power factorization & Case I via ZMod 29

private theorem pow7_sum_factor_not7 {u v w : ℤ} (hcop : IsCoprime u v)
    (h7w : ¬ (7 : ℤ) ∣ w) (heq : u ^ 7 + v ^ 7 = w ^ 7) :
    ∃ a α : ℤ, u + v = a ^ 7 ∧
      u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
        u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6 = α ^ 7 ∧
      a * α = w := by
  set T : ℤ := u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
    u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6
  have hmul : (u + v) * T = w ^ 7 := by dsimp only [T]; linear_combination heq
  have hT_id : T = (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
      4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) + 7 * v ^ 6 := by
    dsimp only [T]; ring
  have hcop_sT : IsCoprime (u + v) T := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hps hpT
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hp7v6 : (p : ℤ) ∣ 7 * v ^ 6 := by
      have h1 := dvd_sub hpT (dvd_mul_of_dvd_left hps
        (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 - 4 * u ^ 2 * v ^ 3 +
         5 * u * v ^ 4 - 6 * v ^ 5))
      have h2 : T - (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
          4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) = 7 * v ^ 6 := by
        linarith only [hT_id]
      rwa [h2] at h1
    rcases hp_int.dvd_or_dvd hp7v6 with hp7 | hpv6
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hps
      have h7w7 : (7 : ℤ) ∣ w ^ 7 := by rw [← hmul]; exact dvd_mul_of_dvd_left hps T
      have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact h7w (h7p.dvd_of_dvd_pow h7w7)
    · have hpv : (p : ℤ) ∣ v := hp_int.dvd_of_dvd_pow hpv6
      have hpu : (p : ℤ) ∣ u := by
        have h1 := dvd_sub hps hpv
        simpa [add_sub_cancel_right] using h1
      have hpg : p ∣ Int.gcd u v := Int.dvd_gcd hpu hpv
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨a, α, ha, hα, _, haα⟩ := int_coprime_mul_eq_pow7 hcop_sT hmul
  exact ⟨a, α, ha, hα, haα⟩

private theorem zmod7_pow7_eq_self : ∀ x : ZMod 7, x ^ 7 = x := by decide

private theorem pow7_sum_factor_dvd7 {u v w : ℤ} (hcop : IsCoprime u v)
    (h7w : (7 : ℤ) ∣ w) (heq : u ^ 7 + v ^ 7 = w ^ 7) :
    ∃ c : ℤ, u + v = 7 ^ 6 * c ^ 7 ∧ (7 * c) ∣ w := by
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h7uv : (7 : ℤ) ∣ u + v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 7).mp
    have hw0 : (w : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mpr h7w
    have hz := congrArg (Int.cast (R := ZMod 7)) heq
    push_cast at hz ⊢
    rw [zmod7_pow7_eq_self, zmod7_pow7_eq_self, hw0] at hz
    simpa using hz
  obtain ⟨s, hs⟩ := h7uv
  obtain ⟨w1, hw1⟩ := h7w
  have hu_eq : u = 7 * s - v := by linarith only [hs]
  set T : ℤ := u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
    u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6
  set T1 : ℤ := v ^ 6 + 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
    245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5)
  have hT_eq : T = 7 * T1 := by
    dsimp only [T, T1]; rw [hu_eq]; ring
  have h7nv : ¬ (7 : ℤ) ∣ v := by
    intro h7v
    have h7u : (7 : ℤ) ∣ u := by
      rw [hu_eq]; exact dvd_sub ⟨s, rfl⟩ h7v
    have h7g : 7 ∣ Int.gcd u v := Int.dvd_gcd h7u h7v
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h7g
    omega
  have h7nT1 : ¬ (7 : ℤ) ∣ T1 := by
    intro h7T1
    have h7v6 : (7 : ℤ) ∣ v ^ 6 := by
      have hrest : (7 : ℤ) ∣ 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
          245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5) := by
        rw [mul_assoc]; exact dvd_mul_right 7 _
      have h1 := dvd_sub h7T1 hrest
      have h2 : T1 - 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
          245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5) = v ^ 6 := by
        dsimp only [T1]; ring
      rwa [h2] at h1
    exact h7nv (h7p.dvd_of_dvd_pow h7v6)
  have hmul : s * T1 = 7 ^ 5 * w1 ^ 7 := by
    have h1 : (7 * s) * (7 * T1) = (7 * w1) ^ 7 := by
      rw [← hs, ← hT_eq, ← hw1]
      dsimp only [T]; linear_combination heq
    have h2 : 49 * (s * T1) = 49 * (7 ^ 5 * w1 ^ 7) := by linear_combination h1
    linarith only [h2]
  have hcop75 : IsCoprime T1 ((7 : ℤ) ^ 5) :=
    (int_isCoprime_prime (by decide) h7nT1).pow_right
  have h75s : (7 : ℤ) ^ 5 ∣ s := hcop75.symm.dvd_of_dvd_mul_right ⟨w1 ^ 7, hmul⟩
  obtain ⟨s1, hs1⟩ := h75s
  have hmul1 : s1 * T1 = w1 ^ 7 := by
    have h1 : 7 ^ 5 * (s1 * T1) = 7 ^ 5 * w1 ^ 7 := by
      calc
        7 ^ 5 * (s1 * T1) = (7 ^ 5 * s1) * T1 := by ring
        _ = s * T1 := by rw [← hs1]
        _ = 7 ^ 5 * w1 ^ 7 := hmul
    linarith only [h1]
  have hcop_s1T1 : IsCoprime s1 T1 := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hps1 hpT1
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hps : (p : ℤ) ∣ s := by rw [hs1]; exact dvd_mul_of_dvd_right hps1 _
    have hpuv : (p : ℤ) ∣ u + v := by rw [hs]; exact dvd_mul_of_dvd_right hps 7
    have hpT : (p : ℤ) ∣ T := by rw [hT_eq]; exact dvd_mul_of_dvd_right hpT1 7
    have hT_id : T = (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
        4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) + 7 * v ^ 6 := by
      dsimp only [T]; ring
    have hp7v6 : (p : ℤ) ∣ 7 * v ^ 6 := by
      have h1 := dvd_sub hpT (dvd_mul_of_dvd_left hpuv
        (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 - 4 * u ^ 2 * v ^ 3 +
         5 * u * v ^ 4 - 6 * v ^ 5))
      have h2 : T - (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
          4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) = 7 * v ^ 6 := by
        linarith only [hT_id]
      rwa [h2] at h1
    rcases hp_int.dvd_or_dvd hp7v6 with hp7 | hpv6
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hpT1
      exact h7nT1 hpT1
    · have hpv : (p : ℤ) ∣ v := hp_int.dvd_of_dvd_pow hpv6
      have hpu : (p : ℤ) ∣ u := by
        have h1 := dvd_sub hpuv hpv
        simpa [add_sub_cancel_right] using h1
      have hpg : p ∣ Int.gcd u v := Int.dvd_gcd hpu hpv
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, γ, hc, _, _, hcγ⟩ := int_coprime_mul_eq_pow7 hcop_s1T1 hmul1
  refine ⟨c, ?_, ⟨γ, ?_⟩⟩
  · rw [hs, hs1, hc]; ring
  · rw [hw1, ← hcγ]; ring

private theorem zmod29_pow7_mem :
    ∀ x : ZMod 29, x ^ 7 = 0 ∨ x ^ 7 ∈ ([1, 12, 17, 28] : List (ZMod 29)) := by decide

private theorem zmod29_pow7_eq_zero : ∀ x : ZMod 29, x ^ 7 = 0 → x = 0 := by decide

private theorem zmod29_sum_three_ne :
    ∀ a ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    ∀ b ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    ∀ c ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    a + b + c ≠ 0 := by decide

private theorem zmod29_mul_seven_ne :
    ∀ a ∈ ([0, 1, 12, 17, 28] : List (ZMod 29)),
    ∀ b ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    a ≠ 7 * b := by decide

private theorem zmod29_pow7_sum_zero {a b c : ZMod 29} (h : a ^ 7 + b ^ 7 + c ^ 7 = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases zmod29_pow7_mem a with ha | ha
  · exact Or.inl (zmod29_pow7_eq_zero a ha)
  rcases zmod29_pow7_mem b with hb | hb
  · exact Or.inr (Or.inl (zmod29_pow7_eq_zero b hb))
  rcases zmod29_pow7_mem c with hc | hc
  · exact Or.inr (Or.inr (zmod29_pow7_eq_zero c hc))
  exact absurd h (zmod29_sum_three_ne (a ^ 7) ha (b ^ 7) hb (c ^ 7) hc)

private theorem flt7_case1_wlog {x y z : ℤ}
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7x : ¬ (7 : ℤ) ∣ x) (h7y : ¬ (7 : ℤ) ∣ y) (h7z : ¬ (7 : ℤ) ∣ z)
    (h29z : (29 : ℤ) ∣ z) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have hyz_eq : y ^ 7 + z ^ 7 = (-x) ^ 7 := by
    have : (-x) ^ 7 = -(x ^ 7) := by ring
    linarith only [heq, this]
  have hzx_eq : z ^ 7 + x ^ 7 = (-y) ^ 7 := by
    have : (-y) ^ 7 = -(y ^ 7) := by ring
    linarith only [heq, this]
  have hxy_eq : x ^ 7 + y ^ 7 = (-z) ^ 7 := by
    have : (-z) ^ 7 = -(z ^ 7) := by ring
    linarith only [heq, this]
  obtain ⟨a, _, ha, _, _⟩ := pow7_sum_factor_not7 hyz (fun h => h7x (dvd_neg.mp h)) hyz_eq
  obtain ⟨b, _, hb, _, _⟩ := pow7_sum_factor_not7 hzx (fun h => h7y (dvd_neg.mp h)) hzx_eq
  obtain ⟨c, γ, hc, hγ, _⟩ := pow7_sum_factor_not7 hxy (fun h => h7z (dvd_neg.mp h)) hxy_eq
  have hz29 : (z : ZMod 29) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 29).mpr h29z
  have hy29_eq : (y : ZMod 29) = (a : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) ha
    push_cast at h1; rw [hz29, add_zero] at h1; exact h1
  have hx29_eq : (x : ZMod 29) = (b : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hb
    push_cast at h1; rw [hz29, zero_add] at h1; exact h1
  have hxy29_eq : (x : ZMod 29) + (y : ZMod 29) = (c : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hc
    push_cast at h1; exact h1
  have hsum29 : (a : ZMod 29) ^ 7 + (b : ZMod 29) ^ 7 + (-(c : ZMod 29)) ^ 7 = 0 := by
    have hneg : (-(c : ZMod 29)) ^ 7 = -((c : ZMod 29) ^ 7) := by ring
    rw [hneg, ← hy29_eq, ← hx29_eq, ← hxy29_eq]; ring
  have h29nx : (x : ZMod 29) ≠ 0 := by
    intro h0
    have h29x : (29 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 29).mp h0
    have h29g : 29 ∣ Int.gcd z x := Int.dvd_gcd h29z h29x
    rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at h29g
    omega
  have h29ny : (y : ZMod 29) ≠ 0 := by
    intro h0
    have h29y : (29 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 29).mp h0
    have h29g : 29 ∣ Int.gcd y z := Int.dvd_gcd h29y h29z
    rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at h29g
    omega
  have ha0 : (a : ZMod 29) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hy29_eq; exact h29ny hy29_eq
  have hb0 : (b : ZMod 29) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hx29_eq; exact h29nx hx29_eq
  have hc0 : (c : ZMod 29) = 0 := by
    rcases zmod29_pow7_sum_zero hsum29 with h1 | h1 | h1
    · exact absurd h1 ha0
    · exact absurd h1 hb0
    · exact neg_eq_zero.mp h1
  have hy_neg_x : (y : ZMod 29) = -(x : ZMod 29) := by
    rw [hc0, zero_pow (by decide)] at hxy29_eq
    exact eq_neg_of_add_eq_zero_right hxy29_eq
  have hγ29 : (γ : ZMod 29) ^ 7 = 7 * ((b : ZMod 29) ^ 6) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hγ
    push_cast at h1
    rw [hy_neg_x] at h1
    have h2 : (x : ZMod 29) ^ 6 - (x : ZMod 29) ^ 5 * -(x : ZMod 29) +
        (x : ZMod 29) ^ 4 * (-(x : ZMod 29)) ^ 2 - (x : ZMod 29) ^ 3 * (-(x : ZMod 29)) ^ 3 +
        (x : ZMod 29) ^ 2 * (-(x : ZMod 29)) ^ 4 - (x : ZMod 29) * (-(x : ZMod 29)) ^ 5 +
        (-(x : ZMod 29)) ^ 6 = 7 * (x : ZMod 29) ^ 6 := by ring
    rw [h2, hx29_eq] at h1
    calc
      (γ : ZMod 29) ^ 7 = 7 * ((b : ZMod 29) ^ 7) ^ 6 := h1.symm
      _ = 7 * ((b : ZMod 29) ^ 6) ^ 7 := by ring
  have hγ_mem : (γ : ZMod 29) ^ 7 ∈ ([0, 1, 12, 17, 28] : List (ZMod 29)) := by
    rcases zmod29_pow7_mem (γ : ZMod 29) with h0 | hm
    · rw [h0]; decide
    · simp only [List.mem_cons] at hm ⊢; exact Or.inr hm
  have hb6_mem : ((b : ZMod 29) ^ 6) ^ 7 ∈ ([1, 12, 17, 28] : List (ZMod 29)) := by
    rcases zmod29_pow7_mem ((b : ZMod 29) ^ 6) with h0 | hm
    · exfalso
      have hb60 : (b : ZMod 29) ^ 6 = 0 := zmod29_pow7_eq_zero _ h0
      have hb70 : (b : ZMod 29) ^ 7 = 0 := by rw [pow_succ, hb60, zero_mul]
      exact hb0 (zmod29_pow7_eq_zero _ hb70)
    · exact hm
  exact zmod29_mul_seven_ne _ hγ_mem _ hb6_mem hγ29

private theorem flt7_case1 {x y z : ℤ}
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7x : ¬ (7 : ℤ) ∣ x) (h7y : ¬ (7 : ℤ) ∣ y) (h7z : ¬ (7 : ℤ) ∣ z)
    (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have h29 := congrArg (Int.cast (R := ZMod 29)) heq
  push_cast at h29
  rcases zmod29_pow7_sum_zero h29 with hx0 | hy0 | hz0
  · exact flt7_case1_wlog hyz hzx hxy h7y h7z h7x
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x 29).mp hx0) (by linarith only [heq])
  · exact flt7_case1_wlog hzx hxy hyz h7z h7x h7y
      ((ZMod.intCast_zmod_eq_zero_iff_dvd y 29).mp hy0) (by linarith only [heq])
  · exact flt7_case1_wlog hxy hyz hzx h7x h7y h7z
      ((ZMod.intCast_zmod_eq_zero_iff_dvd z 29).mp hz0) heq

-- Section 4: Case II Cauchy-Lame-Lebesgue reduction to no_q1 & main theorem

private theorem flt7_case2_wlog {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7z : (7 : ℤ) ∣ z) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have h7nx : ¬ (7 : ℤ) ∣ x := by
    intro h7x
    have h7g : 7 ∣ Int.gcd z x := Int.dvd_gcd h7z h7x
    rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at h7g
    omega
  have h7ny : ¬ (7 : ℤ) ∣ y := by
    intro h7y
    have h7g : 7 ∣ Int.gcd y z := Int.dvd_gcd h7y h7z
    rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at h7g
    omega
  have hyz_eq : y ^ 7 + z ^ 7 = (-x) ^ 7 := by
    have : (-x) ^ 7 = -(x ^ 7) := by ring
    linarith only [heq, this]
  have hzx_eq : z ^ 7 + x ^ 7 = (-y) ^ 7 := by
    have : (-y) ^ 7 = -(y ^ 7) := by ring
    linarith only [heq, this]
  have hxy_eq : x ^ 7 + y ^ 7 = (-z) ^ 7 := by
    have : (-z) ^ 7 = -(z ^ 7) := by ring
    linarith only [heq, this]
  obtain ⟨a, α, ha, _, haα⟩ := pow7_sum_factor_not7 hyz (fun h => h7nx (dvd_neg.mp h)) hyz_eq
  obtain ⟨b, β, hb, _, hbβ⟩ := pow7_sum_factor_not7 hzx (fun h => h7ny (dvd_neg.mp h)) hzx_eq
  obtain ⟨c, hc, h7cz⟩ := pow7_sum_factor_dvd7 hxy (dvd_neg.mpr h7z) hxy_eq
  have hax : a ∣ x := dvd_neg.mp ⟨α, haα.symm⟩
  have hby : b ∣ y := dvd_neg.mp ⟨β, hbβ.symm⟩
  have hcz : c ∣ z := dvd_trans (⟨7, by ring⟩ : c ∣ 7 * c) (dvd_neg.mp h7cz)
  have ha_ne : a ≠ 0 := fun h0 => hx (by rw [h0] at hax; exact zero_dvd_iff.mp hax)
  have hb_ne : b ≠ 0 := fun h0 => hy (by rw [h0] at hby; exact zero_dvd_iff.mp hby)
  have hc_ne : c ≠ 0 := fun h0 => hz (by rw [h0] at hcz; exact zero_dvd_iff.mp hcz)
  set r : ℤ := a * b * c
  have hr_ne : r ≠ 0 := mul_ne_zero (mul_ne_zero ha_ne hb_ne) hc_ne
  set S : ℤ := x + y + z
  set F : ℤ := (x + y) * (y + z) * (z + x)
  set P : ℤ := (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) ^ 2 + x * y * z * (x + y + z)
  set Q : ℤ := x ^ 2 + y ^ 2 + z ^ 2
  have hF_eq : F = 7 ^ 6 * r ^ 7 := by
    dsimp only [F, r]; rw [ha, hb, hc]; ring
  have hS7_id : S ^ 7 - (x ^ 7 + y ^ 7 + z ^ 7) = 7 * F * P := by
    dsimp only [S, F, P]; ring
  have hS7 : S ^ 7 = (7 * r) ^ 7 * P := by
    have h1 : S ^ 7 = 7 * F * P := by linarith only [hS7_id, heq]
    rw [h1, hF_eq]; ring
  have h7r_dvd_S : (7 * r) ∣ S := by
    have h1 : (7 * r) ^ 7 ∣ S ^ 7 := ⟨P, hS7⟩
    have h2 : (7 * r).natAbs ^ 7 ∣ S.natAbs ^ 7 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow]
      exact int_dvd_iff_natAbs_dvd.mp h1
    exact int_dvd_iff_natAbs_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp h2)
  obtain ⟨m, hm⟩ := h7r_dvd_S
  have hP_eq : P = m ^ 7 := by
    have h1 : (7 * r) ^ 7 * P = (7 * r) ^ 7 * m ^ 7 := by
      calc
        (7 * r) ^ 7 * P = S ^ 7 := hS7.symm
        _ = (7 * r * m) ^ 7 := by rw [hm]
        _ = (7 * r) ^ 7 * m ^ 7 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 7 (mul_ne_zero (by decide) hr_ne)) h1
  have hP_pos : 0 < P := by
    have h16P : 16 * P = 3 * ((y + z) ^ 2 + (z + x) ^ 2 + (x + y) ^ 2) ^ 2 +
        4 * ((y + z) ^ 2 * (z + x) ^ 2 + (z + x) ^ 2 * (x + y) ^ 2 +
             (x + y) ^ 2 * (y + z) ^ 2) := by
      dsimp only [P]; ring
    have hyz_ne : y + z ≠ 0 := by rw [ha]; exact pow_ne_zero 7 ha_ne
    have hsq_pos : 0 < (y + z) ^ 2 := sq_pos_of_ne_zero hyz_ne
    nlinarith only [h16P, hsq_pos, sq_nonneg (z + x), sq_nonneg (x + y),
      sq_nonneg ((y + z) * (z + x)), sq_nonneg ((z + x) * (x + y)), sq_nonneg ((x + y) * (y + z))]
  have hm_pos : 0 < m := by
    by_contra hm_le
    have h1 : m ^ 7 ≤ 0 := by
      have h2 : m ^ 7 = m * (m ^ 2) ^ 3 := by ring
      rw [h2]
      have h3 : 0 ≤ (m ^ 2) ^ 3 := by positivity
      nlinarith only [hm_le, h3]
    linarith only [hP_pos, hP_eq, h1]
  have h2_sum : (2 : ℤ) ∣ x + y + z := by
    have h2 : ((x + y + z : ℤ) : ZMod 2) = 0 := by
      have h1 := congrArg (Int.cast (R := ZMod 2)) heq
      have hpow2 : ∀ t : ZMod 2, t ^ 7 = t := by decide
      push_cast at h1 ⊢
      rw [hpow2, hpow2, hpow2] at h1
      exact h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mp h2
  have hnot_all_even : ¬ ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
    rintro ⟨h2x, h2y⟩
    have h2g : 2 ∣ Int.gcd x y := Int.dvd_gcd h2x h2y
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  have hP_odd : ¬ (2 : ℤ) ∣ P := by
    intro h2P
    have hP0 : (P : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd P 2).mpr h2P
    have hS0 : ((x + y + z : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mpr h2_sum
    have hxy0 : ¬ ((x : ZMod 2) = 0 ∧ (y : ZMod 2) = 0) := by
      rintro ⟨hx0, hy0⟩
      exact hnot_all_even ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy0⟩
    have hchk : ∀ u v t : ZMod 2, u + v + t = 0 → ¬ (u = 0 ∧ v = 0) →
        (u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 + u * v * t * (u + v + t) ≠ 0 := by
      decide
    dsimp only [P] at hP0
    push_cast at hP0 hS0
    exact hchk (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) hS0 hxy0 hP0
  have h2nm : ¬ (2 : ℤ) ∣ m := fun h2m => hP_odd (by rw [hP_eq]; exact dvd_pow h2m (by decide))
  have h2F : (2 : ℤ) ∣ F := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd F 2).mp
    have hS0 : ((x + y + z : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mpr h2_sum
    have hchk : ∀ u v t : ZMod 2, u + v + t = 0 → (u + v) * (v + t) * (t + u) = 0 := by decide
    dsimp only [F]
    push_cast at hS0 ⊢
    exact hchk (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) hS0
  have h2r : (2 : ℤ) ∣ r := by
    rw [hF_eq] at h2F
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    rcases h2p.dvd_or_dvd h2F with h27 | h2r7
    · exfalso
      have : 2 ∣ 7 ^ 6 := Int.ofNat_dvd.mp h27
      exact absurd this (by decide)
    · exact h2p.dvd_of_dvd_pow h2r7
  have hP_mod_prime : ∀ p : ℕ, p.Prime → ∀ u v t : ℤ,
      (p : ℤ) ∣ u → (p : ℤ) ∣ v + t → ¬ (p : ℤ) ∣ t →
      ¬ (p : ℤ) ∣ (u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 + u * v * t * (u + v + t) := by
    intro p hp u v t hpu hpvt hpnt hpP
    obtain ⟨k, hk⟩ := hpu
    obtain ⟨l, hl⟩ := hpvt
    have hv_eq : v = (p : ℤ) * l - t := by linarith only [hl]
    have hcong : (p : ℤ) ∣ ((u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 +
        u * v * t * (u + v + t)) - t ^ 4 := by
      set M : ℤ := (p : ℤ) * k ^ 2 + (p : ℤ) * k * l + (p : ℤ) * l ^ 2 - l * t
      refine ⟨2 * t ^ 2 * M + (p : ℤ) * M ^ 2 + k * v * t * (u + v + t), ?_⟩
      dsimp only [M]
      rw [hk, hv_eq]
      ring
    have hpt4 : (p : ℤ) ∣ t ^ 4 := by
      have h1 := dvd_sub hpP hcong
      simpa [sub_sub_cancel] using h1
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hpnt (hp_int.dvd_of_dvd_pow hpt4)
  have hcop_m_7r : IsCoprime m (7 * r) := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpm hp7r
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpP : (p : ℤ) ∣ P := by rw [hP_eq]; exact dvd_pow hpm (by decide)
    have hp_split : (p : ℤ) ∣ 7 ∨ (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b ∨ (p : ℤ) ∣ c := by
      dsimp only [r] at hp7r
      rcases hp_int.dvd_or_dvd hp7r with h7 | habc
      · exact Or.inl h7
      rcases hp_int.dvd_or_dvd habc with hab | hc'
      · rcases hp_int.dvd_or_dvd hab with ha' | hb'
        · exact Or.inr (Or.inl ha')
        · exact Or.inr (Or.inr (Or.inl hb'))
      · exact Or.inr (Or.inr (Or.inr hc'))
    rcases hp_split with hp7 | hpa | hpb | hpc
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hpP
      have h7xy : (7 : ℤ) ∣ x + y := by rw [hc]; exact ⟨7 ^ 5 * c ^ 7, by ring⟩
      have hP_perm : P = (z ^ 2 + x ^ 2 + y ^ 2 + z * x + x * y + y * z) ^ 2 +
          z * x * y * (z + x + y) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime 7 (by decide) z x y h7z h7xy h7ny hpP
    · have hpx : (p : ℤ) ∣ x := dvd_trans hpa hax
      have hpyz : (p : ℤ) ∣ y + z := by rw [ha]; exact dvd_pow hpa (by decide)
      have hpnz : ¬ (p : ℤ) ∣ z := by
        intro hpz
        have hpg : p ∣ Int.gcd z x := Int.dvd_gcd hpz hpx
        rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      exact hP_mod_prime p hp x y z hpx hpyz hpnz hpP
    · have hpy : (p : ℤ) ∣ y := dvd_trans hpb hby
      have hpzx : (p : ℤ) ∣ z + x := by rw [hb]; exact dvd_pow hpb (by decide)
      have hpnx : ¬ (p : ℤ) ∣ x := by
        intro hpx
        have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
        rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hP_perm : P = (y ^ 2 + z ^ 2 + x ^ 2 + y * z + z * x + x * y) ^ 2 +
          y * z * x * (y + z + x) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime p hp y z x hpy hpzx hpnx hpP
    · have hpz : (p : ℤ) ∣ z := dvd_trans hpc hcz
      have hpxy : (p : ℤ) ∣ x + y := by
        rw [hc]; exact dvd_mul_of_dvd_right (dvd_pow hpc (by decide)) (7 ^ 6)
      have hpny : ¬ (p : ℤ) ∣ y := by
        intro hpy
        have hpg : p ∣ Int.gcd y z := Int.dvd_gcd hpy hpz
        rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hP_perm : P = (z ^ 2 + x ^ 2 + y ^ 2 + z * x + x * y + y * z) ^ 2 +
          z * x * y * (z + x + y) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime p hp z x y hpz hpxy hpny hpP
  have h4P_id : 4 * P = Q ^ 2 + 3 * S ^ 4 - 4 * S * F := by
    dsimp only [P, Q, S, F]; ring
  set R : ℤ := 4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4 + 4 * 7 ^ 7 * r ^ 8
  have hQ2_eq : m * R = Q ^ 2 := by
    dsimp only [R]
    rw [hP_eq, hm, hF_eq] at h4P_id
    linear_combination h4P_id
  have hR_pos : 0 < R := by
    have h16R : 16 * R = (8 * m ^ 3 - 3 * 7 ^ 4 * r ^ 4) ^ 2 + 7 ^ 7 * r ^ 8 := by
      dsimp only [R]; ring
    have hr8_pos : 0 < r ^ 8 := by
      have : r ^ 8 = (r ^ 4) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 4 hr_ne)
    nlinarith only [h16R, hr8_pos, sq_nonneg (8 * m ^ 3 - 3 * 7 ^ 4 * r ^ 4)]
  have hQ_nonneg : 0 ≤ Q := by dsimp only [Q]; positivity
  have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
  have hR_cast : (R.toNat : ℤ) = R := Int.toNat_of_nonneg (le_of_lt hR_pos)
  have hQ_cast : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hQ_nonneg
  have hmR_nat : m.toNat * R.toNat = Q.toNat ^ 2 := by
    have h1 : ((m.toNat * R.toNat : ℕ) : ℤ) = ((Q.toNat ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hm_cast, hR_cast, hQ_cast]; exact hQ2_eq
    exact Int.ofNat.inj h1
  have hmR_cop : m.toNat.Coprime R.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpm hpR
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpm' : (p : ℤ) ∣ m := by rw [← hm_cast]; exact Int.ofNat_dvd.mpr hpm
    have hpR' : (p : ℤ) ∣ R := by rw [← hR_cast]; exact Int.ofNat_dvd.mpr hpR
    have hp_tail : (p : ℤ) ∣ 4 * 7 ^ 7 * r ^ 8 := by
      have hrest : (p : ℤ) ∣ 4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4 :=
        dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpm' (by decide : 6 ≠ 0)) 4)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hpm' (by decide : 3 ≠ 0)) _) _)
      have h1 := dvd_sub hpR' hrest
      have h2 : R - (4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4) = 4 * 7 ^ 7 * r ^ 8 := by
        dsimp only [R]; ring
      rwa [h2] at h1
    have hp_2_or_7r : p = 2 ∨ (p : ℤ) ∣ 7 * r := by
      rcases hp_int.dvd_or_dvd hp_tail with hp47 | hpr8
      · rcases hp_int.dvd_or_dvd hp47 with hp4 | hp77
        · have hp22 : p ∣ 4 := Int.ofNat_dvd.mp hp4
          rw [show (4 : ℕ) = 2 ^ 2 by decide] at hp22
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp22))
        · have hp7 : (p : ℤ) ∣ 7 := hp_int.dvd_of_dvd_pow hp77
          exact Or.inr (dvd_mul_of_dvd_left hp7 r)
      · exact Or.inr (dvd_mul_of_dvd_right (hp_int.dvd_of_dvd_pow hpr8) 7)
    rcases hp_2_or_7r with rfl | hp7r
    · exact h2nm hpm'
    · have hpg : p ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm' hp7r
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨u, v, hu, hv, _, _⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 2) hmR_cop hmR_nat
  have hm_u2 : m = (u : ℤ) ^ 2 := by rw [← hm_cast, hu]; push_cast; rfl
  have hR_v2 : R = (v : ℤ) ^ 2 := by rw [← hR_cast, hv]; push_cast; rfl
  obtain ⟨r1, hr1⟩ := h2r
  have hr1_ne : r1 ≠ 0 := fun h0 => hr_ne (by rw [hr1, h0]; ring)
  have hR_4 : (v : ℤ) ^ 2 = 4 * ((u : ℤ) ^ 12 - 12 * 7 ^ 4 * (u : ℤ) ^ 6 * r1 ^ 4 +
      256 * 7 ^ 7 * r1 ^ 8) := by
    rw [← hR_v2]; dsimp only [R]; rw [hm_u2, hr1]; ring
  have h2v : 2 ∣ v := by
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact Int.ofNat_dvd.mp (h2p.dvd_of_dvd_pow (n := 2) ⟨2 * ((u : ℤ) ^ 12 -
      12 * 7 ^ 4 * (u : ℤ) ^ 6 * r1 ^ 4 + 256 * 7 ^ 7 * r1 ^ 8), by linarith only [hR_4]⟩)
  obtain ⟨v1, hv1⟩ := h2v
  set A : ℕ := u ^ 3
  set B : ℕ := 14 * r1.natAbs ^ 2
  have hB_pos : 0 < B := by
    have h1 : 0 < r1.natAbs := Int.natAbs_pos.mpr hr1_ne
    dsimp only [B]; positivity
  have hQ1 : (v1 : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4 := by
    have hv_cast : (v : ℤ) = 2 * (v1 : ℤ) := by rw [hv1]; push_cast; ring
    have hA_cast : (A : ℤ) = (u : ℤ) ^ 3 := by dsimp only [A]; push_cast; rfl
    have hB_cast : (B : ℤ) = 14 * r1 ^ 2 := by
      dsimp only [B]; push_cast; rw [sq_abs]
    rw [hv_cast] at hR_4
    rw [hA_cast, hB_cast]
    have h1 : 4 * (v1 : ℤ) ^ 2 = 4 * (((u : ℤ) ^ 3) ^ 4 - 147 * ((u : ℤ) ^ 3) ^ 2 * (14 * r1 ^ 2) ^ 2 +
        5488 * (14 * r1 ^ 2) ^ 4) := by
      linear_combination hR_4
    linarith only [h1]
  have hAB_cop : A.Coprime B := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpA hpB
    have hpu : p ∣ u := hp.dvd_of_dvd_pow hpA
    have hpm : (p : ℤ) ∣ m := by
      rw [hm_u2]; exact dvd_pow (Int.ofNat_dvd.mpr hpu) (by decide : 2 ≠ 0)
    dsimp only [B] at hpB
    rcases hp.dvd_mul.mp hpB with hp14 | hpr12
    · have hp27 : p ∣ 2 * 7 := hp14
      rcases hp.dvd_mul.mp hp27 with hp2 | hp7
      · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        rw [hp_eq2] at hpm
        exact h2nm hpm
      · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp7
        rw [hp_eq7] at hpm
        have hpg : 7 ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm ⟨r, rfl⟩
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
        exact absurd (Nat.le_of_dvd (by decide) hpg) (by decide)
    · have hpr1 : p ∣ r1.natAbs := hp.dvd_of_dvd_pow hpr12
      have hpr1_int : (p : ℤ) ∣ r1 := int_dvd_iff_natAbs_dvd.mpr (by simpa using hpr1)
      have hp7r : (p : ℤ) ∣ 7 * r := by
        rw [hr1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpr1_int 2) 7
      have hpg : p ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm hp7r
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  exact no_q1 B v1 A hB_pos hAB_cop hQ1

private theorem flt7_int {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have hyz : IsCoprime y z := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpy hpz
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpx7 : (p : ℤ) ∣ x ^ 7 := by
      have h1 : x ^ 7 = -(y ^ 7 + z ^ 7) := by linarith only [heq]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hpy (by decide)) (dvd_pow hpz (by decide)))
    have hpx : (p : ℤ) ∣ x := hp_int.dvd_of_dvd_pow hpx7
    have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hzx : IsCoprime z x := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpz hpx
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpy7 : (p : ℤ) ∣ y ^ 7 := by
      have h1 : y ^ 7 = -(z ^ 7 + x ^ 7) := by linarith only [heq]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hpz (by decide)) (dvd_pow hpx (by decide)))
    have hpy : (p : ℤ) ∣ y := hp_int.dvd_of_dvd_pow hpy7
    have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  by_cases h7z : (7 : ℤ) ∣ z
  · exact flt7_case2_wlog hx hy hz hxy hyz hzx h7z heq
  by_cases h7y : (7 : ℤ) ∣ y
  · exact flt7_case2_wlog hz hx hy hzx hxy hyz h7y (by linarith only [heq])
  by_cases h7x : (7 : ℤ) ∣ x
  · exact flt7_case2_wlog hy hz hx hyz hzx hxy h7x (by linarith only [heq])
  exact flt7_case1 hxy hyz hzx h7x h7y h7z heq

private theorem flt7_kill : FermatLastTheoremFor 7 := by
  intro a b c ha hb hc heq
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc7 : d ^ 7 ∣ c ^ 7 := by
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd hda 7) (pow_dvd_pow_of_dvd hdb 7)
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp hdc7
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', hc'⟩ := hdc
  have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
  have hb'_ne : b' ≠ 0 := fun h0 => hb (by rw [hb', h0, mul_zero])
  have hc'_ne : c' ≠ 0 := fun h0 => hc (by rw [hc', h0, mul_zero])
  have heq' : a' ^ 7 + b' ^ 7 = c' ^ 7 := by
    have hd7_pos : 0 < d ^ 7 := pow_pos hd_pos 7
    have hmul : d ^ 7 * (a' ^ 7 + b' ^ 7) = d ^ 7 * c' ^ 7 := by
      calc
        d ^ 7 * (a' ^ 7 + b' ^ 7) = (d * a') ^ 7 + (d * b') ^ 7 := by
          rw [mul_pow, mul_pow, mul_add]
        _ = a ^ 7 + b ^ 7 := by rw [← ha', ← hb']
        _ = c ^ 7 := heq
        _ = (d * c') ^ 7 := by rw [hc']
        _ = d ^ 7 * c' ^ 7 := by rw [mul_pow]
    exact Nat.eq_of_mul_eq_mul_left hd7_pos hmul
  have hcop_nat : a'.Coprime b' := by
    have h1 : d * Nat.gcd a' b' = d := by
      calc
        d * Nat.gcd a' b' = Nat.gcd (d * a') (d * b') := (Nat.gcd_mul_left d a' b').symm
        _ = Nat.gcd a b := by rw [← ha', ← hb']
        _ = d := rfl
    have h2 : Nat.gcd a' b' = 1 := by
      have : d * Nat.gcd a' b' = d * 1 := by simpa using h1
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    exact Nat.coprime_iff_gcd_eq_one.mpr h2
  have hcopZ : IsCoprime (a' : ℤ) (b' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hcop_nat.gcd_eq_one
  have heqZ : (a' : ℤ) ^ 7 + (b' : ℤ) ^ 7 + (-(c' : ℤ)) ^ 7 = 0 := by
    have h1 : (a' : ℤ) ^ 7 + (b' : ℤ) ^ 7 = (c' : ℤ) ^ 7 := by exact_mod_cast heq'
    have h2 : (-(c' : ℤ)) ^ 7 = -(c' : ℤ) ^ 7 := by ring
    linarith only [h1, h2]
  exact flt7_int (by exact_mod_cast ha'_ne) (by exact_mod_cast hb'_ne)
    (by intro h0; exact hc'_ne (by omega)) hcopZ heqZ

private theorem solve_ordered (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {a b r s j : ℕ} (hb : 0 < b) (hba : b < a) (hc : a.Coprime b)
    (hr : r = 4 ∨ (r.Prime ∧ Odd r)) (h7 : ¬ 7 ∣ a + b) (hs : a + b = s ^ r) (hj : 0 < j)
    (ht : 1 < s ^ 6 - 7 * j)
    (hsupp : ∀ l : ℕ, l.Prime → l ∣ s ^ 6 - 7 * j → 14 ∣ l - 1)
    (hrbnd : r * (7 * j) ≤ 63 * (s ^ 6 - 7 * j))
    (hgap : 7 ≤ r → (7 * j) * s ^ (r - 7 + 1) < min a b)
    (hwit : 11 ≤ r → ∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1)
    (he : (a ^ 7 + b ^ 7) / (a + b) = (s ^ 6 - 7 * j) ^ r) : False := by
  have ha : 0 < a := by omega
  set t := s ^ 6 - 7 * j
  have hquot := phi7_mul he
  have hpow64 := pow6_le_64 ha hb hs hquot
  have ht29 : 29 ≤ t := t_ge_29 ht hsupp
  have ht14 : t % 14 = 1 := support_mod14 t (by omega) hsupp
  have ht_odd : t % 2 = 1 := by omega
  have hts6 : t + 7 * j = s ^ 6 := by omega
  have hr_pos : 0 < r := by
    rcases hr with rfl | ⟨hrp, _⟩
    · decide
    · exact hrp.pos
  have hs_dvd : s ∣ a + b := by rw [hs]; exact dvd_pow_self s (by omega)
  obtain ⟨has, hbs⟩ := coprime_of_dvd_add hc hs_dvd
  have hst : s.Coprime t := coprime_s_t ha hc h7 hr_pos hs hquot
  have hnot7s : ¬ 7 ∣ s := fun h7s => h7 (dvd_trans h7s hs_dvd)
  have hnot7t : ¬ 7 ∣ t := by
    intro h7t
    obtain ⟨m, hm⟩ := h7t
    omega
  have hmin_eq : min a b = b := min_eq_right hba.le
  rcases hr with rfl | ⟨hrp, hro⟩
  · -- Case r = 4
    have hs_odd : Odd s := by
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | hso
      · exfalso
        have h2s : 2 ∣ s := ⟨k, by omega⟩
        have h8 := even_s_phi7_zmod8 ha hc (by decide : 3 ≤ 4) hs h2s hquot
        have ht4 : (t : ZMod 8) ^ 4 = 1 := by
          calc
            (t : ZMod 8) ^ 4 = ((t : ZMod 8) ^ 2) ^ 2 := by ring
            _ = 1 ^ 2 := by rw [odd_zmod8_sq ht_odd]
            _ = 1 := by ring
        rw [ht4] at h8
        exact absurd h8 (by decide)
      · exact hso
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have hs_odd_mod : s % 2 = 1 := by obtain ⟨k, rfl⟩ := hs_odd; omega
      have hs1 : s = 1 := by omega
      rw [hs1] at hts6
      omega
    have h7j_lt : 7 * j < 2 * t := by
      have hlt : (s ^ 6) ^ 4 < (3 * t) ^ 4 := by
        calc
          (s ^ 6) ^ 4 ≤ 64 * t ^ 4 := hpow64
          _ < 81 * t ^ 4 := by nlinarith [pow_pos (by omega : 0 < t) 4]
          _ = (3 * t) ^ 4 := by ring
      have hst3 : s ^ 6 < 3 * t := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hlt
      omega
    have h16 := r4_sixteen_split ha hc hs hs_odd ht_odd hquot
    have hqr : ∀ p : ℕ, p.Prime → p ∣ s → ∃ u : ZMod p, u ^ 2 = 7 :=
      fun p hp hps => r4_quad_res ha hc hs hquot hp hps
    have hnot5s : ¬ 5 ∣ s := fun h5 => by
      obtain ⟨u, hu⟩ := hqr 5 (by decide) h5; exact no_sq_seven_zmod5 u hu
    have hnot11s : ¬ 11 ∣ s := fun h11 => by
      obtain ⟨u, hu⟩ := hqr 11 (by decide) h11; exact no_sq_seven_zmod11 u hu
    have hnot13s : ¬ 13 ∣ s := fun h13 => by
      obtain ⟨u, hu⟩ := hqr 13 (by decide) h13; exact no_sq_seven_zmod13 u hu
    have hnot17s : ¬ 17 ∣ s := fun h17 => by
      obtain ⟨u, hu⟩ := hqr 17 (by decide) h17; exact no_sq_seven_zmod17 u hu
    have hnot23s : ¬ 23 ∣ s := fun h23 => by
      obtain ⟨u, hu⟩ := hqr 23 (by decide) h23; exact no_sq_seven_zmod23 u hu
    have hw4 := r4_witness_H ha hb hc h7 hs hs_odd hs3 ht_odd hquot
    exact h1 a b s j hb hba hc h7 hs hs_odd hs3 hj has hbs hnot7s
      hnot5s hnot11s hnot13s hnot17s hnot23s ht29 ht14 hst hnot7t hsupp h7j_lt h16 hqr hw4 he
  · -- Case r odd prime
    have hr3_le : 3 ≤ r := by
      have hr2 := hrp.two_le
      obtain ⟨k, hk⟩ := hro
      omega
    have ht3 : t % 3 = 1 := by
      have hphi3 := phi7_zmod_eq (m := 3) ha hquot
      rw [phi7_zmod3 hc] at hphi3
      exact odd_pow_eq_one_mod3 hro hphi3.symm
    have ht42 : t % 42 = 1 := by omega
    have ht43 : 43 ≤ t := by omega
    have heven_s : 2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t := by
      intro h2s
      have h8 := even_s_phi7_zmod8 ha hc hr3_le hs h2s hquot
      have ht8 := odd_pow_zmod8_eq_seven ht_odd hro h8
      have ht168 : t % 168 = 127 := by omega
      have ht127 : 127 ≤ t := by omega
      have hs4 : 4 ≤ s := by
        by_contra hlt
        obtain ⟨k, rfl⟩ := h2s
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;> omega
      exact ⟨hs4, ht168, ht127⟩
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs_cases with rfl | rfl | rfl
      · omega
      · omega
      · have := (heven_s (dvd_refl 2)).1; omega
    by_cases hr3 : r = 3
    · subst hr3
      have h3s := r3_not_dvd_three ha hc hs hquot
      have hs4 : 4 ≤ s := by
        by_contra hlt
        have hs_eq : s = 3 := by omega
        exact h3s (by rw [hs_eq])
      have h3j : 3 ∣ j := by
        have hs6_mod : s ^ 6 % 3 = 1 := by
          have : s % 3 = 1 ∨ s % 3 = 2 := by omega
          rcases this with h | h <;> simp [Nat.pow_mod, h]
        omega
      have h7j_le : 7 * j ≤ 3 * t := by
        have hle : (s ^ 6) ^ 3 ≤ (4 * t) ^ 3 := by
          calc
            (s ^ 6) ^ 3 ≤ 64 * t ^ 3 := hpow64
            _ = (4 * t) ^ 3 := by ring
        have hst4 : s ^ 6 ≤ 4 * t := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hle
        omega
      obtain ⟨q, hq, hqH, hq6, _⟩ :=
        odd_prime_witness_H ha hc h7 hrp hro hs hs3 (by omega) hquot (by omega)
      exact h2 a b s j hb hba hc h7 hs h3s hs4 hj h3j has hbs hnot7s ht43 ht42 hst hnot7t
        (fun d => (heven_s d).2) hsupp h7j_le ⟨q, hq, hqH, hq6 rfl⟩ he
    by_cases hr5 : r = 5
    · subst hr5
      have h21j : 21 * j < 4 * t := by
        have hlt : (3 * s ^ 6) ^ 5 < (7 * t) ^ 5 := by
          calc
            (3 * s ^ 6) ^ 5 = 243 * (s ^ 6) ^ 5 := by ring
            _ ≤ 243 * (64 * t ^ 5) := Nat.mul_le_mul_left 243 hpow64
            _ < 16807 * t ^ 5 := by nlinarith [pow_pos (by omega : 0 < t) 5]
            _ = (7 * t) ^ 5 := by ring
        have h37 : 3 * s ^ 6 < 7 * t := (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp hlt
        omega
      obtain ⟨q, hq, hqH, _, hq30⟩ :=
        odd_prime_witness_H ha hc h7 hrp hro hs hs3 (by omega) hquot (by omega)
      exact h3 a b s j hb hba hc h7 hs hs3 hj has hbs hnot7s
        ht43 ht42 hst hnot7t heven_s hsupp h21j ⟨q, hq, hqH, hq30 (by decide)⟩ he
    by_cases hr7 : r = 7
    · subst hr7
      have heq_flt7 : a ^ 7 + b ^ 7 = (s * t) ^ 7 := by rw [mul_pow, ← hs, hquot]
      have hst_ne : s * t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
      exact flt7_kill a b (s * t) (by omega) (by omega) hst_ne heq_flt7
    · -- Case r ≥ 11 odd prime
      have hr11 : 11 ≤ r := by
        by_contra hlt
        have hr9 : r = 9 := by
          obtain ⟨k, hk⟩ := hro
          omega
        subst hr9
        exact absurd hrp (by decide)
      have h7j_lt : 7 * j < t := by
        have hpow2 : 64 < 2 ^ r := by
          have h1 : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 64 < 2 ^ 7 := by decide
          omega
        have hlt : (s ^ 6) ^ r < (2 * t) ^ r := by
          calc
            (s ^ 6) ^ r ≤ 64 * t ^ r := hpow64
            _ < 2 ^ r * t ^ r := Nat.mul_lt_mul_of_pos_right hpow2 (pow_pos (by omega : 0 < t) r)
            _ = (2 * t) ^ r := by rw [mul_pow]
        have hst2 : s ^ 6 < 2 * t := (Nat.pow_lt_pow_iff_left (by omega : r ≠ 0)).mp hlt
        omega
      have hgap11 : (7 * j) * s ^ (r - 7 + 1) < b := by
        have h := hgap (by omega)
        rwa [hmin_eq] at h
      exact h4 a b r s j hb hba hc hrp hro hr11 h7 hs hs3 hj has hbs hnot7s
        ht43 ht42 hst hnot7t heven_s hsupp h7j_lt hrbnd hgap11 (hwit hr11) he

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4 a b r s j ha hb hc hr h7 hs hj
  dsimp only
  intro ht hsupp hrbnd hgap hwit he
  have hr3 : 3 ≤ r := by
    rcases hr with rfl | ⟨hrp, hro⟩
    · decide
    · have := hrp.two_le
      obtain ⟨k, hk⟩ := hro
      omega
  by_cases hab_eq : a = b
  · subst hab_eq
    have ha1 : a = 1 := by
      have hgcd : a.gcd a = 1 := hc.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      exact hgcd
    rw [ha1] at hs
    exact pow_ne_two_of_ge_three hr3 hs.symm
  · by_cases hba : b < a
    · exact solve_ordered h1 h2 h3 h4 hb hba hc hr h7 hs hj ht hsupp hrbnd hgap hwit he
    · have hab_lt : a < b := by omega
      have h7' : ¬ 7 ∣ b + a := by rw [add_comm]; exact h7
      have hs' : b + a = s ^ r := by rw [add_comm]; exact hs
      have hgap' : 7 ≤ r → (7 * j) * s ^ (r - 7 + 1) < min b a := by
        intro h
        rw [min_comm]
        exact hgap h
      have hwit' : 11 ≤ r → ∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ b ∧ m ∣ a ∧
          q ∣ b ^ 2 + b * a + a ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
          r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1 := by
        intro h11
        obtain ⟨l, m, q, hl, hm, hq, hla, hmb, hqH, hlm, hlq, hmq, hrl, hrm, hrq⟩ := hwit h11
        refine ⟨m, l, q, hm, hl, hq, hmb, hla, ?_, hlm.symm, hmq, hlq, hrm, hrl, hrq⟩
        have hsym : b ^ 2 + b * a + a ^ 2 = a ^ 2 + a * b + b ^ 2 := by ring
        rw [hsym]
        exact hqH
      have he' : (b ^ 7 + a ^ 7) / (b + a) = (s ^ 6 - 7 * j) ^ r := by
        rw [add_comm (b ^ 7), add_comm b]
        exact he
      exact solve_ordered h1 h2 h3 h4 ha hab_lt hc.symm hr h7' hs' hj ht hsupp hrbnd hgap' hwit' he'

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2
