import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2
import Mathlib

/-!
Signature `(3, 3, r)` (`r = 4` or `r` prime at least `5`):
Symmetry Normalization, 3-adic `r`-th Power Descent, Mod-4 Elimination of `Even (u + v)`
in `(3, 3, 4)`, Cyclotomic `q % 6 = 1` Prime Support, and Three-Way Descent Reduction of
`BealConjecture.beal_conjecture.R3.H3.R2.H3`.

Proves unconditionally in `main`:
1. Excludes `u = v` (since `u.Coprime v` forces `u = v = 1` and `w ^ r ≠ 2`) and normalizes
   to `v < u` with `t = u - v > 0`, giving subtraction-free `ℕ` identities
   `u ^ 3 + v ^ 3 = s * Q`, `4 * Q = s ^ 2 + 3 * t ^ 2`, and `s ^ 2 = Q + 3 * u * v`
   where `s = u + v` and `Q = v ^ 2 + v * t + t ^ 2` is odd with `3 ≤ Q`.
2. Proves `gcd(s, Q) ∣ 3`, exact `3 ∥ Q` when `3 ∣ s`, and `q % 6 = 1` for every prime
   `q ≠ 3` dividing `Q`.
3. Splits cleanly into three descent walls:
   * `H1` (`r = 4`): eliminates `Even (u + v) ∧ ¬ 3 ∣ u + v` unconditionally mod 4, factors the
     remaining odd unramified branch into `a ^ 4 + m ^ 2 = 2 * b ^ 2 ∧ 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2`,
     and isolates the ramified branch `4 * b ^ 4 ≠ 243 * a ^ 8 + t ^ 2`.
   * `H2` (prime `5 ≤ r`, unramified `¬ 3 ∣ u + v`): `4 * b ^ r ≠ a ^ (2 * r) + 3 * t ^ 2`.
   * `H3` (prime `5 ≤ r`, ramified `3 ∣ u + v`): `4 * b ^ r ≠ 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1

/-- Fourth-power signature `(3, 3, 4)` descent: after eliminating `Even (u + v) ∧ ¬ 3 ∣ u + v`
unconditionally mod 4, reduces `u ^ 3 + v ^ 3 ≠ w ^ 4` to the unramified simultaneous odd
quadratic system `a ^ 4 + m ^ 2 = 2 * b ^ 2 ∧ 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2` and the ramified
descent `4 * b ^ 4 ≠ 243 * a ^ 8 + t ^ 2`. -/
def H1 : Prop :=
  (∀ a b m n : ℕ, 0 < a → 2 ≤ b → 0 < m → 0 < n →
    Odd a → Odd b → Odd m → Odd n →
    a.Coprime b → m.Coprime n → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ¬ (a ^ 4 + m ^ 2 = 2 * b ^ 2 ∧ 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2)) ∧
  (∀ a b t : ℕ, 0 < a → 2 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 4 ≠ 243 * a ^ 8 + t ^ 2)

/-- Unramified prime signature `(3, 3, r)` descent (`r.Prime`, `5 ≤ r`, `¬ 3 ∣ u + v`):
`4 * b ^ r ≠ a ^ (2 * r) + 3 * t ^ 2` with `0 < a`, `2 ≤ b`, `0 < t`, `a.Coprime b`,
`¬ 3 ∣ a`, `¬ 3 ∣ b`, and prime support `q % 6 = 1` on `b`. -/
def H2 : Prop :=
  ∀ r a b t : ℕ, r.Prime → 5 ≤ r → 0 < a → 2 ≤ b → a.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) → 0 < t →
    4 * b ^ r ≠ a ^ (2 * r) + 3 * t ^ 2

/-- Ramified prime signature `(3, 3, r)` descent (`r.Prime`, `5 ≤ r`, `3 ∣ u + v`):
`4 * b ^ r ≠ 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2` with `0 < a`, `2 ≤ b`, `0 < t`,
`a.Coprime b`, `¬ 3 ∣ b`, and prime support `q % 6 = 1` on `b`. -/
def H3 : Prop :=
  ∀ r a b t : ℕ, r.Prime → 5 ≤ r → 0 < a → 2 ≤ b → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) → 0 < t →
    4 * b ^ r ≠ 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2

section

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem coprime_mul_eq_pow {x y m n : ℕ} (hn : n ≠ 0)
    (hcop : x.Coprime y) (hmul : x * y = m ^ n) :
    ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n ∧ m = a * b ∧ a.Coprime b := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply (Nat.pow_left_inj hn).mp
    rw [mul_pow, ← ha, ← hb, hmul]
  · rw [ha, hb] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self a hn)).coprime_dvd_right (dvd_pow_self b hn)

private theorem prime_pow_dvd_of_not_dvd {p a b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) :
    ∀ e : ℕ, p ^ e ∣ a * b → p ^ e ∣ a := by
  intro e
  induction e with
  | zero =>
    intro _
    exact one_dvd a
  | succ e ih =>
    intro h
    have hpe : p ^ e ∣ a * b := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) h
    obtain ⟨a', ha'⟩ := ih hpe
    rw [ha', pow_succ] at h
    obtain ⟨k, hk⟩ := h
    have hpa'b : a' * b = p * k := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      calc
        p ^ e * (a' * b) = p ^ e * a' * b := by ring
        _ = p ^ e * p * k := hk
        _ = p ^ e * (p * k) := by ring
    have hpa' : p ∣ a' := (hp.dvd_mul.mp ⟨k, hpa'b⟩).resolve_right hb
    obtain ⟨c, hc⟩ := hpa'
    exact ⟨c, by rw [ha', hc, pow_succ]; ring⟩

private theorem dvd_right_of_add_eq {p a b c : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hc : p ∣ c) (heq : a + b = c) : p ∣ b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show p * x ≤ p * y by omega) hp.pos
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
  refine ⟨z, ?_⟩
  rw [hz, mul_add] at hy
  omega

private theorem pow_ne_two_of_ge_four {w r : ℕ} (hr : 4 ≤ r) : w ^ r ≠ 2 := by
  intro h
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega)] at h
    omega
  · by_cases hw1 : w = 1
    · rw [hw1, one_pow] at h
      omega
    · have hw2 : 2 ≤ w := by omega
      have h16 : 2 ^ 4 ≤ w ^ r :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (Nat.pow_le_pow_left hw2 r)
      norm_num at h16
      omega

private theorem phi3_nat_odd {v t : ℕ} (hcop : (v + t).Coprime v) :
    (v ^ 2 + v * t + t ^ 2) % 2 = 1 := by
  have hnotboth : ¬ (v % 2 = 0 ∧ t % 2 = 0) := by
    rintro ⟨hv2, ht2⟩
    have h2v : 2 ∣ v := ⟨v / 2, by omega⟩
    have h2u : 2 ∣ v + t := ⟨(v + t) / 2, by omega⟩
    have h2g : 2 ∣ (v + t).gcd v := Nat.dvd_gcd h2u h2v
    rw [hcop.gcd_eq_one] at h2g
    have h1 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
    omega
  have hv_mod : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have ht_mod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hv_mod with hv2 | hv2 <;> rcases ht_mod with ht2 | ht2
  · exact absurd ⟨hv2, ht2⟩ hnotboth
  · rw [Nat.add_mod, Nat.add_mod (v ^ 2), Nat.pow_mod v, Nat.mul_mod, Nat.pow_mod t, hv2, ht2]
  · rw [Nat.add_mod, Nat.add_mod (v ^ 2), Nat.pow_mod v, Nat.mul_mod, Nat.pow_mod t, hv2, ht2]
  · rw [Nat.add_mod, Nat.add_mod (v ^ 2), Nat.pow_mod v, Nat.mul_mod, Nat.pow_mod t, hv2, ht2]

private theorem phi3_nat_prime_mod_six {v t q : ℕ} (hcop : (v + t).Coprime v)
    (hq : q.Prime) (hq3 : q ≠ 3) (hdvd : q ∣ v ^ 2 + v * t + t ^ 2) : q % 6 = 1 := by
  have hoddQ : (v ^ 2 + v * t + t ^ 2) % 2 = 1 := phi3_nat_odd hcop
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hdvd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hQ0 : (v : ZMod q) ^ 2 + (v : ZMod q) * (t : ZMod q) + (t : ZMod q) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (v ^ 2 + v * t + t ^ 2) q).mpr hdvd
    push_cast at h
    exact h
  have hv_ne : (v : ZMod q) ≠ 0 := by
    intro hv0
    rw [hv0] at hQ0
    have ht2 : (t : ZMod q) ^ 2 = 0 := by linear_combination hQ0
    have ht0 : (t : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn ht2
    have hqv : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp hv0
    have hqt : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp ht0
    have hqg : q ∣ (v + t).gcd v := Nat.dvd_gcd (dvd_add hqv hqt) hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hne : ((v : ZMod q) + (t : ZMod q)) ≠ -(v : ZMod q) := by
    intro hvt
    have ht_eq : (t : ZMod q) = -(2 * (v : ZMod q)) := by linear_combination hvt
    rw [ht_eq] at hQ0
    have h3v2 : (3 : ZMod q) * (v : ZMod q) ^ 2 = 0 := by linear_combination hQ0
    have h3z : (3 : ZMod q) = 0 :=
      (mul_eq_zero.mp h3v2).resolve_right (pow_ne_zero 2 hv_ne)
    have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq_dvd3 with h1' | h3'
    · exact hq.ne_one h1'
    · exact hq3 h3'
  have hcube : ((v : ZMod q) + (t : ZMod q)) ^ 3 = (-(v : ZMod q)) ^ 3 := by
    linear_combination (2 * (v : ZMod q) + (t : ZMod q)) * hQ0
  have h3dvd : 3 ∣ q - 1 :=
    (equal_or_split (by decide : Nat.Prime 3) (neg_ne_zero.mpr hv_ne) hcube).resolve_left hne
  have hodd : Odd q := hq.odd_of_ne_two hq_ne2
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := h3dvd
  omega

private theorem odd_of_pow_odd {x r : ℕ} (hr : 0 < r) (hodd : x ^ r % 2 = 1) : Odd x := by
  have hx2 : x % 2 = 1 := by
    by_contra h
    have hx0 : x % 2 = 0 := by omega
    have hpow0 : x ^ r % 2 = 0 := by
      rw [Nat.pow_mod, hx0, zero_pow (by omega)]; rfl
    omega
  exact ⟨x / 2, by omega⟩

private theorem r4_unramified_factor (h1_unram : ∀ a b m n : ℕ, 0 < a → 2 ≤ b → 0 < m → 0 < n →
    Odd a → Odd b → Odd m → Odd n →
    a.Coprime b → m.Coprime n → ¬ 3 ∣ a → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ¬ (a ^ 4 + m ^ 2 = 2 * b ^ 2 ∧ 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2))
    {a b t : ℕ} (ha : 0 < a) (hb2 : 2 ≤ b) (ht : 0 < t)
    (hb_odd : Odd b) (hab : a.Coprime b) (h3a : ¬ 3 ∣ a) (h3b : ¬ 3 ∣ b)
    (hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (heq : 4 * b ^ 4 = a ^ 8 + 3 * t ^ 2) : False := by
  have hb_mod2 : b % 2 = 1 := by obtain ⟨k, hk⟩ := hb_odd; omega
  have hb4_mod4 : b ^ 4 % 4 = 1 := by
    have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hb4 with h | h <;> rw [Nat.pow_mod, h]
  have ha_odd : Odd a := by
    by_contra hnot
    have ha_mod2 : a % 2 = 0 := by
      by_contra h1
      exact hnot ⟨a / 2, by omega⟩
    obtain ⟨a0, ha0⟩ : ∃ a0, a = 2 * a0 := ⟨a / 2, by omega⟩
    have ha8 : a ^ 8 = 256 * a0 ^ 8 := by rw [ha0]; ring
    have ht_even : t % 2 = 0 := by
      by_contra ht1
      have ht_mod2 : t % 2 = 1 := by omega
      have ht2_mod2 : t ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ht_mod2]
      have hmod := congrArg (fun x : ℕ => x % 2) heq
      have h256 : (256 * a0 ^ 8) % 2 = 0 := by omega
      rw [ha8, Nat.add_mod, h256, Nat.mul_mod 3, ht2_mod2] at hmod
      omega
    obtain ⟨t0, ht0⟩ : ∃ t0, t = 2 * t0 := ⟨t / 2, by omega⟩
    have hdiv4 : b ^ 4 = 64 * a0 ^ 8 + 3 * t0 ^ 2 := by
      have ht2 : t ^ 2 = 4 * t0 ^ 2 := by rw [ht0]; ring
      rw [ha8, ht2] at heq
      omega
    have ht0_sq : t0 ^ 2 % 4 = 0 ∨ t0 ^ 2 % 4 = 1 := by
      have h4 : t0 % 4 = 0 ∨ t0 % 4 = 1 ∨ t0 % 4 = 2 ∨ t0 % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · left; rw [Nat.pow_mod, h]
      · right; rw [Nat.pow_mod, h]
      · left; rw [Nat.pow_mod, h]
      · right; rw [Nat.pow_mod, h]
    have hmod4 := congrArg (fun x : ℕ => x % 4) hdiv4
    have h64 : (64 * a0 ^ 8) % 4 = 0 := by omega
    rw [hb4_mod4, Nat.add_mod, h64, Nat.mul_mod 3] at hmod4
    rcases ht0_sq with h | h <;> rw [h] at hmod4 <;> omega
  have ha_mod2 : a % 2 = 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
  have ha4_lt : a ^ 4 < 2 * b ^ 2 := by
    have ht2 : 0 < 3 * t ^ 2 := Nat.mul_pos (by decide : 0 < 3) (pow_pos ht 2)
    have hsq : (a ^ 4) ^ 2 < (2 * b ^ 2) ^ 2 := by
      have h1 : (a ^ 4) ^ 2 = a ^ 8 := by ring
      have h2 : (2 * b ^ 2) ^ 2 = 4 * b ^ 4 := by ring
      omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  let F1 : ℕ := 2 * b ^ 2 - a ^ 4
  let F2 : ℕ := 2 * b ^ 2 + a ^ 4
  have hF1_pos : 0 < F1 := by dsimp [F1]; omega
  have hF1_add : a ^ 4 + F1 = 2 * b ^ 2 := by dsimp [F1]; omega
  have hF_prod : F1 * F2 = 3 * t ^ 2 := by
    have h1 : F1 * F2 + a ^ 8 = 4 * b ^ 4 := by
      have h2 : F1 * F2 = F1 * (F1 + 2 * a ^ 4) := by dsimp [F1, F2]; congr 1; omega
      have h3 : (a ^ 4 + F1) ^ 2 = 4 * b ^ 4 := by rw [hF1_add]; ring
      calc
        F1 * F2 + a ^ 8 = F1 * (F1 + 2 * a ^ 4) + a ^ 8 := by rw [h2]
        _ = (a ^ 4 + F1) ^ 2 := by ring
        _ = 4 * b ^ 4 := h3
    omega
  have ha4_mod2 : a ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ha_mod2]
  have hF1_odd : F1 % 2 = 1 := by dsimp [F1]; omega
  have hF2_odd : F2 % 2 = 1 := by dsimp [F2]; omega
  have hF_cop : F1.Coprime F2 := by
    by_contra hnot
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hq1
      omega
    have hq4b2 : q ∣ 4 * b ^ 2 := by
      have hsum : F1 + F2 = 4 * b ^ 2 := by dsimp [F1, F2]; omega
      rw [← hsum]
      exact dvd_add hq1 hq2
    have hq2a4 : q ∣ 2 * a ^ 4 := by
      have hdiff : F1 + 2 * a ^ 4 = F2 := by dsimp [F1, F2]; omega
      exact dvd_right_of_add_eq hq hq1 hq2 hdiff
    have hnot_q2 : ¬ q ∣ 2 := by
      intro hq2'
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq2' with h1' | h2'
      · exact hq.ne_one h1'
      · exact hq_ne2 h2'
    have hnot_q4 : ¬ q ∣ 4 := by
      intro hq4'
      exact hnot_q2 (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4'))
    have hqb : q ∣ b := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq4b2).resolve_left hnot_q4)
    have hqa : q ∣ a := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq2a4).resolve_left hnot_q2)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have h3_dvd_F2 : 3 ∣ F2 := by
    have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by
      by_contra h
      exact h3a ⟨a / 3, by omega⟩
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
      by_contra h
      exact h3b ⟨b / 3, by omega⟩
    have ha4_3 : a ^ 4 % 3 = 1 := by
      rcases ha3 with h | h <;> rw [Nat.pow_mod, h]
    have hb2_3 : b ^ 2 % 3 = 1 := by
      rcases hb3 with h | h <;> rw [Nat.pow_mod, h]
    have hF2_3 : F2 % 3 = 0 := by
      dsimp [F2]
      rw [Nat.add_mod, Nat.mul_mod 2, hb2_3, ha4_3]
    exact ⟨F2 / 3, by omega⟩
  obtain ⟨F2', hF2'⟩ := h3_dvd_F2
  have hF1F2'_eq : F1 * F2' = t ^ 2 := by
    have h3eq : 3 * (F1 * F2') = 3 * t ^ 2 := by
      calc
        3 * (F1 * F2') = F1 * (3 * F2') := by ring
        _ = F1 * F2 := by rw [← hF2']
        _ = 3 * t ^ 2 := hF_prod
    omega
  have hF1F2'_cop : F1.Coprime F2' := hF_cop.coprime_dvd_right ⟨3, by rw [hF2']; ring⟩
  obtain ⟨m, n, hm, hn, _, hmn_cop⟩ := coprime_mul_eq_pow (by decide : 2 ≠ 0) hF1F2'_cop hF1F2'_eq
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_pow (by decide : 2 ≠ 0)] at hm
    omega
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, zero_pow (by decide : 2 ≠ 0)] at hn
    rw [hn, mul_zero] at hF2'
    dsimp [F2] at hF2'
    have hb2_pos : 0 < b ^ 2 := pow_pos (by omega) 2
    omega
  have hm_odd : Odd m := odd_of_pow_odd (by decide : 0 < 2) (hm ▸ hF1_odd)
  have hF2'_odd : F2' % 2 = 1 := by omega
  have hn_odd : Odd n := odd_of_pow_odd (by decide : 0 < 2) (hn ▸ hF2'_odd)
  have heq1 : a ^ 4 + m ^ 2 = 2 * b ^ 2 := by rw [← hm]; exact hF1_add
  have heq2 : 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2 := by rw [← hn]; exact hF2'
  exact h1_unram a b m n ha hb2 hm_pos hn_pos ha_odd hb_odd hm_odd hn_odd
    hab hmn_cop h3a h3b hb_primes ⟨heq1, heq2⟩

private theorem descent_core {r v t w : ℕ} (hr4 : 4 ≤ r)
    (hv : 0 < v) (ht : 0 < t) (hcop : (v + t).Coprime v)
    (heq : (v + t) ^ 3 + v ^ 3 = w ^ r) :
    (∃ a b : ℕ, 0 < a ∧ 2 ≤ b ∧ Odd b ∧ a.Coprime b ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) ∧ 4 * b ^ r = a ^ (2 * r) + 3 * t ^ 2) ∨
    (∃ a b : ℕ, 0 < a ∧ 2 ≤ b ∧ Odd b ∧ a.Coprime b ∧ ¬ 3 ∣ b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) ∧
      4 * b ^ r = 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2) := by
  let s : ℕ := 2 * v + t
  let Q : ℕ := v ^ 2 + v * t + t ^ 2
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hQ_ge3 : 3 ≤ Q := by
    have hv2 : 1 ≤ v ^ 2 := pow_pos hv 2
    have hvt : 1 ≤ v * t := Nat.mul_pos hv ht
    have ht2 : 1 ≤ t ^ 2 := pow_pos ht 2
    dsimp [Q]
    omega
  have hQ_odd : Q % 2 = 1 := phi3_nat_odd hcop
  have hprod : s * Q = w ^ r := by
    have hid : s * Q = (v + t) ^ 3 + v ^ 3 := by dsimp [s, Q]; ring
    rw [hid, heq]
  have h4Q : 4 * Q = s ^ 2 + 3 * t ^ 2 := by dsimp [s, Q]; ring
  have hs2_eq : Q + 3 * ((v + t) * v) = s ^ 2 := by dsimp [s, Q]; ring
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ s → q ∣ Q → q = 3 := by
    intro q hq hqs hqQ
    have hqs2 : q ∣ s ^ 2 := dvd_trans hqs (dvd_pow_self s (by decide : 2 ≠ 0))
    have hq3uv : q ∣ 3 * ((v + t) * v) := dvd_right_of_add_eq hq hqQ hqs2 hs2_eq
    rcases hq.dvd_mul.mp hq3uv with hq3 | hquv
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
      · exact absurd h1' hq.ne_one
      · exact h3'
    · exfalso
      rcases hq.dvd_mul.mp hquv with hqu | hqv
      · have hqv : q ∣ v := dvd_right_of_add_eq hq hqu hqs (by dsimp [s]; ring)
        have hqg : q ∣ (v + t).gcd v := Nat.dvd_gcd hqu hqv
        rw [hcop.gcd_eq_one] at hqg
        exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
      · have hqu : q ∣ v + t := dvd_right_of_add_eq hq hqv hqs (by dsimp [s]; ring)
        have hqg : q ∣ (v + t).gcd v := Nat.dvd_gcd hqu hqv
        rw [hcop.gcd_eq_one] at hqg
        exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  by_cases h3s : 3 ∣ s
  · -- Ramified: 3 ∣ s
    right
    have h3s2 : 3 ∣ s ^ 2 := dvd_trans h3s (dvd_pow_self s (by decide : 2 ≠ 0))
    have h3Q : 3 ∣ Q :=
      dvd_right_of_add_eq (by decide : Nat.Prime 3) ⟨(v + t) * v, rfl⟩ h3s2
        (by rw [add_comm]; exact hs2_eq)
    have hnot9Q : ¬ 9 ∣ Q := by
      intro h9Q
      obtain ⟨s0, hs0⟩ := h3s
      have h9s2 : 9 ∣ s ^ 2 := ⟨s0 ^ 2, by rw [hs0]; ring⟩
      have h9_3uv : 9 ∣ 3 * ((v + t) * v) := by
        obtain ⟨x, hx⟩ := h9Q
        obtain ⟨y, hy⟩ := h9s2
        have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show 9 * x ≤ 9 * y by omega) (by decide)
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
        refine ⟨z, ?_⟩
        rw [hz, mul_add] at hy
        omega
      obtain ⟨k, hk⟩ := h9_3uv
      have h3uv : 3 ∣ (v + t) * v := ⟨k, by omega⟩
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3uv with h3u | h3v
      · have h3v : 3 ∣ v :=
          dvd_right_of_add_eq (by decide : Nat.Prime 3) h3u ⟨s0, hs0⟩ (by dsimp [s]; ring)
        have h3g : 3 ∣ (v + t).gcd v := Nat.dvd_gcd h3u h3v
        rw [hcop.gcd_eq_one] at h3g
        have h1 : 3 = 1 := Nat.eq_one_of_dvd_one h3g
        omega
      · have h3u : 3 ∣ v + t :=
          dvd_right_of_add_eq (by decide : Nat.Prime 3) h3v ⟨s0, hs0⟩ (by dsimp [s]; ring)
        have h3g : 3 ∣ (v + t).gcd v := Nat.dvd_gcd h3u h3v
        rw [hcop.gcd_eq_one] at h3g
        have h1 : 3 = 1 := Nat.eq_one_of_dvd_one h3g
        omega
    obtain ⟨Q1, hQ1⟩ := h3Q
    have hnot3Q1 : ¬ 3 ∣ Q1 := by
      intro h3Q1
      obtain ⟨k, hk⟩ := h3Q1
      exact hnot9Q ⟨k, by rw [hQ1, hk]; ring⟩
    have h3w : 3 ∣ w := by
      have h3wr : 3 ∣ w ^ r := by rw [← hprod]; exact dvd_mul_of_dvd_left h3s Q
      exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3wr
    obtain ⟨w1, hw1⟩ := h3w
    have hsQ1_eq : s * Q1 = 3 ^ (r - 1) * w1 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc
        3 * (s * Q1) = s * (3 * Q1) := by ring
        _ = s * Q := by rw [← hQ1]
        _ = w ^ r := hprod
        _ = (3 * w1) ^ r := by rw [hw1]
        _ = 3 ^ r * w1 ^ r := mul_pow 3 w1 r
        _ = 3 * (3 ^ (r - 1) * w1 ^ r) := by
          rw [show 3 ^ r = 3 * 3 ^ (r - 1) by
            rw [← pow_succ', show r - 1 + 1 = r by omega]]
          ring
    have h3r1_s : 3 ^ (r - 1) ∣ s :=
      prime_pow_dvd_of_not_dvd (by decide : Nat.Prime 3) hnot3Q1 (r - 1) ⟨w1 ^ r, hsQ1_eq⟩
    obtain ⟨s1, hs1⟩ := h3r1_s
    have hs1Q1_eq : s1 * Q1 = w1 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) (r - 1))
      calc
        3 ^ (r - 1) * (s1 * Q1) = 3 ^ (r - 1) * s1 * Q1 := by ring
        _ = s * Q1 := by rw [← hs1]
        _ = 3 ^ (r - 1) * w1 ^ r := hsQ1_eq
    have hs1Q1_cop : s1.Coprime Q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqs1, hqQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs : q ∣ s := dvd_trans hqs1 ⟨3 ^ (r - 1), by rw [hs1]; ring⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨3, by rw [hQ1]; ring⟩
      have hq3 : q = 3 := hcommon q hq hqs hqQ
      exact hnot3Q1 (hq3 ▸ hqQ1)
    obtain ⟨a, b, ha, hb, _, hab_cop⟩ := coprime_mul_eq_pow (by omega : r ≠ 0) hs1Q1_cop hs1Q1_eq
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by omega)] at ha
      rw [ha, mul_zero] at hs1
      omega
    have hnot3b : ¬ 3 ∣ b := by
      intro h3b
      apply hnot3Q1
      rw [hb]
      exact dvd_trans h3b (dvd_pow_self b (by omega))
    have hb_odd : Odd b := by
      have hQ1_odd : Q1 % 2 = 1 := by omega
      exact odd_of_pow_odd (by omega) (hb ▸ hQ1_odd)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hq3 : q ≠ 3 := fun h => hnot3b (h ▸ hqb)
      have hqQ : q ∣ v ^ 2 + v * t + t ^ 2 := by
        change q ∣ Q
        rw [hQ1, hb]
        exact dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b (by omega))) 3
      exact phi3_nat_prime_mod_six hcop hq hq3 hqQ
    have hram_eq : 4 * b ^ r = 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2 := by
      have h3pow : (3 ^ (r - 1)) ^ 2 = 3 * 3 ^ (2 * r - 3) := by
        rw [← pow_mul, ← pow_succ', show (r - 1) * 2 = 2 * r - 3 + 1 by omega]
      have hapow : (a ^ r) ^ 2 = a ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm r 2]
      have h3mul : 3 * (4 * b ^ r) = 3 * (3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2) := by
        calc
          3 * (4 * b ^ r) = 4 * Q := by rw [hQ1, hb]; ring
          _ = s ^ 2 + 3 * t ^ 2 := h4Q
          _ = (3 ^ (r - 1) * a ^ r) ^ 2 + 3 * t ^ 2 := by rw [hs1, ha]
          _ = (3 ^ (r - 1)) ^ 2 * (a ^ r) ^ 2 + 3 * t ^ 2 := by rw [mul_pow]
          _ = 3 * 3 ^ (2 * r - 3) * a ^ (2 * r) + 3 * t ^ 2 := by rw [h3pow, hapow]
          _ = 3 * (3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2) := by ring
      omega
    have hb2 : 2 ≤ b := by
      have ha2r : 1 ≤ a ^ (2 * r) := pow_pos ha_pos (2 * r)
      have h3big : 3 ^ 5 ≤ 3 ^ (2 * r - 3) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have hprod_ge : 3 ^ 5 * 1 ≤ 3 ^ (2 * r - 3) * a ^ (2 * r) := Nat.mul_le_mul h3big ha2r
      norm_num at hprod_ge
      by_contra hlt
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow (by omega)] at hram_eq
        omega
      · rw [one_pow] at hram_eq
        omega
    exact ⟨a, b, ha_pos, hb2, hb_odd, hab_cop, hnot3b, hb_primes, hram_eq⟩
  · -- Unramified: ¬ 3 ∣ s
    left
    have hsQ_cop : s.Coprime Q := by
      by_contra hnot
      obtain ⟨q, hq, hqs, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hq3 : q = 3 := hcommon q hq hqs hqQ
      exact h3s (hq3 ▸ hqs)
    obtain ⟨a, b, ha, hb, _, hab_cop⟩ := coprime_mul_eq_pow (by omega : r ≠ 0) hsQ_cop hprod
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by omega)] at ha
      omega
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow (by omega)] at hb
        omega
      · rw [one_pow] at hb
        omega
    have hb_odd : Odd b := odd_of_pow_odd (by omega) (hb ▸ hQ_odd)
    have hnot3a : ¬ 3 ∣ a := by
      intro h3a
      apply h3s
      rw [ha]
      exact dvd_trans h3a (dvd_pow_self a (by omega))
    have hnot3Q : ¬ 3 ∣ Q := by
      intro h3Q
      have h3s2 : 3 ∣ s ^ 2 := by
        rw [← hs2_eq]
        exact dvd_add h3Q ⟨(v + t) * v, rfl⟩
      exact h3s ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3s2)
    have hnot3b : ¬ 3 ∣ b := by
      intro h3b
      apply hnot3Q
      rw [hb]
      exact dvd_trans h3b (dvd_pow_self b (by omega))
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hqQ : q ∣ v ^ 2 + v * t + t ^ 2 := by
        change q ∣ Q
        rw [hb]
        exact dvd_trans hqb (dvd_pow_self b (by omega))
      have hq3 : q ≠ 3 := fun h => hnot3Q (h ▸ hqQ)
      exact phi3_nat_prime_mod_six hcop hq hq3 hqQ
    have hunram_eq : 4 * b ^ r = a ^ (2 * r) + 3 * t ^ 2 := by
      have hapow : (a ^ r) ^ 2 = a ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm r 2]
      calc
        4 * b ^ r = 4 * Q := by rw [hb]
        _ = s ^ 2 + 3 * t ^ 2 := h4Q
        _ = (a ^ r) ^ 2 + 3 * t ^ 2 := by rw [ha]
        _ = a ^ (2 * r) + 3 * t ^ 2 := by rw [hapow]
    exact ⟨a, b, ha_pos, hb2, hb_odd, hab_cop, hnot3a, hnot3b, hb_primes, hunram_eq⟩

private theorem solve_ordered (h1 : H1) (h2 : H2) (h3 : H3)
    {r v t w : ℕ} (hr : r = 4 ∨ (r.Prime ∧ 5 ≤ r))
    (hv : 0 < v) (ht : 0 < t) (hcop : (v + t).Coprime v)
    (heq : (v + t) ^ 3 + v ^ 3 = w ^ r) : False := by
  have hr4 : 4 ≤ r := by
    rcases hr with rfl | ⟨_, hr5⟩ <;> omega
  rcases descent_core hr4 hv ht hcop heq with
    ⟨a, b, ha, hb2, hb_odd, hab, h3a, h3b, hb_primes, heq_u⟩ |
    ⟨a, b, ha, hb2, _, hab, h3b, hb_primes, heq_r⟩
  · rcases hr with rfl | ⟨hrp, hr5⟩
    · exact r4_unramified_factor h1.1 ha hb2 ht hb_odd hab h3a h3b hb_primes heq_u
    · exact h2 r a b t hrp hr5 ha hb2 hab h3a h3b hb_primes ht heq_u
  · rcases hr with rfl | ⟨hrp, hr5⟩
    · have h35 : 3 ^ (2 * 4 - 3) = 243 := by decide
      have h24 : 2 * 4 = 8 := by decide
      rw [h35, h24] at heq_r
      exact h1.2 a b t ha hb2 ht hab h3b hb_primes heq_r
    · exact h3 r a b t hrp hr5 ha hb2 hab h3b hb_primes ht heq_r

end

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2.H3 := by
  intro h1 h2 h3 r u v w hr hu hv huv heq
  have hr4 : 4 ≤ r := by
    rcases hr with rfl | ⟨_, hr5⟩ <;> omega
  by_cases huv_eq : u = v
  · subst huv_eq
    have hu1 : u = 1 := by
      have hgcd : u.gcd u = 1 := huv.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      exact hgcd
    rw [hu1] at heq
    norm_num at heq
    exact pow_ne_two_of_ge_four hr4 heq.symm
  · by_cases hlt : v < u
    · let t : ℕ := u - v
      have ht : 0 < t := by dsimp [t]; omega
      have hvt : v + t = u := by dsimp [t]; omega
      rw [← hvt] at huv heq
      exact solve_ordered h1 h2 h3 hr hv ht huv heq
    · have hlt' : u < v := by omega
      let t : ℕ := v - u
      have ht : 0 < t := by dsimp [t]; omega
      have hut : u + t = v := by dsimp [t]; omega
      have hcop' : (u + t).Coprime u := by rw [hut]; exact huv.symm
      have heq' : (u + t) ^ 3 + u ^ 3 = w ^ r := by rw [hut, add_comm]; exact heq
      exact solve_ordered h1 h2 h3 hr hu ht hcop' heq'

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1
