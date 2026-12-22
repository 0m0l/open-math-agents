import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
/-!
Beal's Conjecture (Odd Prime-Power Right-Hand Side, `gcd x y = 2 ^ t`):
Symmetry Normalization, Fermat Fourth-Power Descent, Mod-4/Mod-8/Mod-16 Obstructions,
and Three-Way `t`-Split Reduction of `BealConjecture.beal_conjecture.R2.H1.R1.H2`.

Proves unconditionally in `main`:
1. Symmetry normalization to `Even a` and `Odd b` with `6 ≤ a` (using the non-power-of-two
   guards), full pairwise coprimality `a.Coprime p` and `b.Coprime p`, and `b ^ y % 8 = p ^ k % 8`.
2. Self-contained Fermat infinite descent proving `A ^ 4 + B ^ 4 ≠ C ^ 2` AND self-contained
   Lucas Gaussian-integer + Fermat right-triangle descent proving `A ^ 4 + B ^ 4 ≠ C ^ 3` for
   coprime positive integers, eliminating ALL even `k` AND ALL multiples of `3` in the `2 ≤ t`
   branch (forcing `Odd k`, `¬ 3 ∣ k`, and `5 ≤ k`).
3. Three-way decomposition by `t` in `Nat.gcd x y = 2 ^ t`:
   * `H1` (`2 ≤ t`): Collapses to `A ^ 4 + B ^ 4 ≠ p ^ k` with `Even A`, `Odd B`, `6 ≤ A`,
     `Odd k`, `¬ 3 ∣ k`, `5 ≤ k`, `p % 16 = 1`, and `17 ≤ p`.
   * `H2` (`t = 1`): `Nat.gcd x y = 2` with `4 ≤ x`, `4 ≤ y`, `p % 4 = 1` (proved in `ZMod p`
     via multiplicative order `4`), `p ^ k % 8 = 1`, and `Odd k → p % 8 = 1`.
   * `H3` (`t = 0`): `Nat.Coprime x y` with full mod-8 congruence laws.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2

/-- Fourth-power left-hand branch (`2 ≤ t`): collapses `a ^ x + b ^ y = p ^ k` with
`4 ∣ x` and `4 ∣ y` to `A ^ 4 + B ^ 4 ≠ p ^ k` with `Even A`, `Odd B`, `6 ≤ A`,
full pairwise coprimality, `Odd k` (all even `k` eliminated by Fermat descent),
`¬ 3 ∣ k` and `5 ≤ k` (all multiples of `3` eliminated by Lucas's `A^4 + B^4 ≠ C^3`
Gaussian-integer and right-triangle descent), `p % 16 = 1`, and `17 ≤ p`. -/
def H1 : Prop :=
  ∀ {A B p k : ℕ}, 0 < A → 0 < B → 5 ≤ k → Even A → Odd B → 6 ≤ A →
    Nat.Coprime A B → Nat.Coprime A p → Nat.Coprime B p →
    p.Prime → Odd k → ¬ 3 ∣ k → p % 16 = 1 → 17 ≤ p →
    A ^ 4 + B ^ 4 ≠ p ^ k

/-- Even-gcd-two branch (`t = 1`, `Nat.gcd x y = 2`): normalized to `Even a`, `Odd b`,
`6 ≤ a`, `4 ≤ x`, `4 ≤ y`, full pairwise coprimality, `p % 4 = 1`, `p ^ k % 8 = 1`,
and `Odd k → p % 8 = 1`. -/
def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 4 ≤ x → 4 ≤ y → 2 < k →
    Even a → Odd b → 6 ≤ a →
    Nat.Coprime a b → Nat.Coprime a p → Nat.Coprime b p →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.gcd x y = 2 →
    p % 4 = 1 → p ^ k % 8 = 1 → (Odd k → p % 8 = 1) →
    a ^ x + b ^ y ≠ p ^ k

/-- Coprime-exponent branch (`t = 0`, `Nat.Coprime x y`): normalized to `Even a`, `Odd b`,
`6 ≤ a`, full pairwise coprimality, and exact mod-8 congruence laws. -/
def H3 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Even a → Odd b → 6 ≤ a →
    Nat.Coprime a b → Nat.Coprime a p → Nat.Coprime b p →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.Coprime x y →
    b ^ y % 8 = p ^ k % 8 →
    (Even y → p ^ k % 8 = 1) →
    (Even k → Odd y → b % 8 = 1) →
    (Odd k → Odd y → b % 8 = p % 8) →
    a ^ x + b ^ y ≠ p ^ k

section

private theorem even_iff_mod_two (n : ℕ) : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

private theorem odd_iff_mod_two (n : ℕ) : Odd n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

private theorem pow_mod_two (x : ℕ) : ∀ k : ℕ, 0 < k → x ^ k % 2 = x % 2 := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [pow_succ, Nat.mul_mod, ih (by omega)]
      have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]

private theorem prime_dvd_of_dvd_pow {p m n : ℕ} (hp : p.Prime) (h : p ∣ m ^ n) : p ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((m ^ n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (m ^ n) p).mpr h
  push_cast at h0
  have hm0 : (m : ZMod p) = 0 := by
    by_contra hn
    exact pow_ne_zero n hn h0
  exact (ZMod.natCast_eq_zero_iff m p).mp hm0

private theorem coprime_left_of_pow_add_pow {a b c x y z : ℕ}
    (hab : a.Coprime b) (hx : x ≠ 0) (hz : z ≠ 0)
    (heq : a ^ x + b ^ y = c ^ z) : a.Coprime c := by
  by_contra hnot
  obtain ⟨q, hq, hqa, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hqax : q ∣ a ^ x := dvd_trans hqa (dvd_pow_self a hx)
  have hqcz : q ∣ c ^ z := dvd_trans hqc (dvd_pow_self c hz)
  have hqby : q ∣ b ^ y := by
    obtain ⟨u, hu⟩ := hqax
    obtain ⟨v, hv⟩ := hqcz
    have huv : u ≤ v := Nat.le_of_mul_le_mul_left (show q * u ≤ q * v by omega) hq.pos
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le huv
    refine ⟨w, ?_⟩
    rw [hw, mul_add] at hv
    omega
  have hqb : q ∣ b := prime_dvd_of_dvd_pow hq hqby
  have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
  rw [hab.gcd_eq_one] at hqg
  exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem even_pow_mod_eight {x k : ℕ} (hx : Even x) (hk : 3 ≤ k) : x ^ k % 8 = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  have h8 : 8 ∣ x ^ 3 := ⟨m ^ 3, by rw [hm]; ring⟩
  have hdiv : 8 ∣ x ^ k := by
    rw [ht, pow_add]
    exact dvd_mul_of_dvd_left h8 (x ^ t)
  obtain ⟨q, hq⟩ := hdiv
  omega

private theorem even_pow_mod_sixteen {x k : ℕ} (hx : Even x) (hk : 4 ≤ k) :
    x ^ k % 16 = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  have h16 : 16 ∣ x ^ 4 := ⟨m ^ 4, by rw [hm]; ring⟩
  have hdiv : 16 ∣ x ^ k := by
    rw [ht, pow_add]
    exact dvd_mul_of_dvd_left h16 (x ^ t)
  obtain ⟨q, hq⟩ := hdiv
  omega

private theorem odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨m, hm⟩ := hx
  by_cases hm2 : m % 2 = 0
  · have hq : x = 4 * (m / 2) + 1 := by omega
    have h8 : x ^ 2 = 8 * (2 * (m / 2) ^ 2 + (m / 2)) + 1 := by rw [hq]; ring
    omega
  · have hq : x = 4 * (m / 2) + 3 := by omega
    have h8 : x ^ 2 = 8 * (2 * (m / 2) ^ 2 + 3 * (m / 2) + 1) + 1 := by rw [hq]; ring
    omega

private theorem odd_pow_odd_mod_eight {x k : ℕ} (hx : Odd x) (hk : Odd k) :
    x ^ k % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 1) * x ^ 2 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    rw [hstep, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem even_pow_of_odd_mod_eight {x k : ℕ} (hx : Odd x) (hk : Even k) :
    x ^ k % 8 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : x ^ ((m + 1) + (m + 1)) = x ^ (m + m) * x ^ 2 := by
      rw [show (m + 1) + (m + 1) = (m + m) + 2 by omega, pow_add]
    rw [hstep, Nat.mul_mod, ih, hsq]

private theorem odd_pow_four_mod_sixteen {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h2 : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  obtain ⟨q, hq⟩ : ∃ q, x ^ 2 = 8 * q + 1 := ⟨x ^ 2 / 8, by omega⟩
  have h16 : x ^ 4 = 16 * (4 * q ^ 2 + q) + 1 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (8 * q + 1) ^ 2 := by rw [hq]
      _ = 16 * (4 * q ^ 2 + q) + 1 := by ring
  omega

private theorem odd_pow_mul_four_mod_sixteen {x : ℕ} (hx : Odd x) :
    ∀ q : ℕ, x ^ (4 * q) % 16 = 1 := by
  intro q
  have h4 : x ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hx
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hstep : x ^ (4 * (q + 1)) = x ^ (4 * q) * x ^ 4 := by
      rw [show 4 * (q + 1) = 4 * q + 4 by omega, pow_add]
    rw [hstep, Nat.mul_mod, ih, h4]

private theorem mod_sixteen_eq_one_of_odd_pow {x k : ℕ} (hx : Odd x) (hk : Odd k)
    (h1 : x ^ k % 16 = 1) : x % 16 = 1 := by
  obtain ⟨m, hm⟩ := hk
  have h4 : x ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hx
  by_cases hm2 : m % 2 = 0
  · have hk4 : k = 4 * (m / 2) + 1 := by omega
    have hq : x ^ (4 * (m / 2)) % 16 = 1 := odd_pow_mul_four_mod_sixteen hx (m / 2)
    rw [hk4, pow_add, pow_one, Nat.mul_mod, hq, one_mul] at h1
    omega
  · have hk4 : k = 4 * (m / 2) + 3 := by omega
    have hq : x ^ (4 * (m / 2)) % 16 = 1 := odd_pow_mul_four_mod_sixteen hx (m / 2)
    rw [hk4, pow_add, Nat.mul_mod, hq, one_mul] at h1
    have hcube : x ^ 3 % 16 = 1 := by omega
    have hmul : x ^ 4 = x ^ 3 * x := by ring
    rw [hmul, Nat.mul_mod, hcube, one_mul] at h4
    omega

private theorem sum_sq_prime_mod_four {p u v : ℕ} (hp2 : 2 < p) (hp : p.Prime)
    (hpv : ¬ p ∣ v) (hdvd : p ∣ u ^ 2 + v ^ 2) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsqZ : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) p).mpr hdvd
    push_cast at h
    exact h
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  let z : ZMod p := (u : ZMod p) / (v : ZMod p)
  have hz2 : z ^ 2 = -1 := by
    dsimp [z]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hv0)]
    linear_combination hsqZ
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0] at hz2
    have h10 : (1 : ZMod p) = 0 := by linear_combination hz2
    exact one_ne_zero h10
  have hz4 : z ^ 4 = 1 := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz2]
      _ = 1 := by ring
  have hz2_ne : z ^ 2 ≠ 1 := by
    intro h1
    have h20 : (2 : ZMod p) = 0 := by linear_combination hz2 - h1
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hp_dvd2
    omega
  have hord_dvd : orderOf z ∣ 4 := orderOf_dvd_of_pow_eq_one hz4
  have hord_pos : 0 < orderOf z := by
    by_contra h0
    have hz0 : orderOf z = 0 := by omega
    rw [hz0] at hord_dvd
    exact absurd hord_dvd (by decide)
  have hord_le : orderOf z ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hord_dvd
  have hord_ne1 : orderOf z ≠ 1 := by
    intro h1
    have hpow := pow_orderOf_eq_one z
    rw [h1, pow_one] at hpow
    exact hz2_ne (by rw [hpow]; ring)
  have hord_ne2 : orderOf z ≠ 2 := by
    intro h2
    have hpow := pow_orderOf_eq_one z
    rw [h2] at hpow
    exact hz2_ne hpow
  have hord_ne3 : orderOf z ≠ 3 := by
    intro h3
    rw [h3] at hord_dvd
    exact absurd hord_dvd (by decide)
  have hord4 : orderOf z = 4 := by omega
  have h4dvd : 4 ∣ p - 1 := by
    simpa [hord4] using ZMod.orderOf_dvd_card_sub_one hz_ne
  obtain ⟨q, hq⟩ := h4dvd
  omega

private theorem coprime_mul_eq_fourth {u v w : ℕ} (hcop : u.Coprime v) (hmul : u * v = w ^ 4) :
    ∃ r s : ℕ, u = r ^ 4 ∧ v = s ^ 4 ∧ r.Coprime s := by
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm v u).trans hmul)
  refine ⟨r, s, hr, hs, ?_⟩
  rw [hr, hs] at hcop
  exact (hcop.coprime_dvd_left (dvd_pow_self r (by decide : 4 ≠ 0))).coprime_dvd_right
    (dvd_pow_self s (by decide : 4 ≠ 0))

private theorem four_dvd_right_of_odd_mul {a b c : ℕ} (ha : a % 2 = 1) (heq : a * b = 4 * c) :
    4 ∣ b := by
  have hmod : (a % 4 * (b % 4)) % 4 = 0 := by
    have h := congrArg (fun n : ℕ => n % 4) heq
    rw [Nat.mul_mod] at h
    omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ha4 with h1 | h3
  · rw [h1] at hmod
    exact ⟨b / 4, by omega⟩
  · rw [h3] at hmod
    exact ⟨b / 4, by omega⟩

private theorem no_fourth_add_fourth_eq_sq :
    ∀ c a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro c
  refine Nat.strong_induction_on
    (p := fun c => ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ^ 4 + b ^ 4 ≠ c ^ 2) c ?_
  intro c ih a b ha hb hab heq
  have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha2, hb2⟩
    have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab.gcd_eq_one] at h2g
    have h1 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
    omega
  have hnot_both_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
    rintro ⟨ha1, hb1⟩
    have ha4 : a ^ 4 % 4 = 1 := by
      have h := odd_pow_four_mod_sixteen ((odd_iff_mod_two a).mpr ha1)
      omega
    have hb4 : b ^ 4 % 4 = 1 := by
      have h := odd_pow_four_mod_sixteen ((odd_iff_mod_two b).mpr hb1)
      omega
    have hc2_mod : c ^ 2 % 4 = 2 := by
      have h := congrArg (fun n : ℕ => n % 4) heq
      rw [Nat.add_mod, ha4, hb4] at h
      omega
    by_cases hc2 : c % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
      have h4 : c ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
      omega
    · obtain ⟨q, hq⟩ : ∃ q, c = 2 * q + 1 := ⟨c / 2, by omega⟩
      have h4 : c ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      omega
  have hstep : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y →
      Even x → Odd y → x ^ 4 + y ^ 4 = c ^ 2 → False := by
    intro x y hx hy hxy hevx hoddy hxyeq
    have hoddc : Odd c := by
      have hx2 : x ^ 4 % 2 = 0 := by
        have h1 := pow_mod_two x 4 (by decide : 0 < 4)
        have h2 := (even_iff_mod_two x).mp hevx
        omega
      have hy2 : y ^ 4 % 2 = 1 := by
        have h1 := pow_mod_two y 4 (by decide : 0 < 4)
        have h2 := (odd_iff_mod_two y).mp hoddy
        omega
      have hc2 : c ^ 2 % 2 = 1 := by
        have h := congrArg (fun n : ℕ => n % 2) hxyeq
        rw [Nat.add_mod, hx2, hy2] at h
        omega
      have hcm : c % 2 = 1 := by
        have h1 := pow_mod_two c 2 (by decide : 0 < 2)
        omega
      exact (odd_iff_mod_two c).mpr hcm
    have hy2_lt_c : y ^ 2 < c := by
      have hx4_pos : 0 < x ^ 4 := pow_pos hx 4
      have hsq : (y ^ 2) ^ 2 < c ^ 2 := by
        have hy4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
        omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hy2_odd : y ^ 2 % 2 = 1 := by
      have h1 := odd_sq_mod_eight hoddy
      omega
    have hc_odd : c % 2 = 1 := (odd_iff_mod_two c).mp hoddc
    let u : ℕ := (c - y ^ 2) / 2
    let v : ℕ := (c + y ^ 2) / 2
    have huv_add : u + v = c := by omega
    have huv_sub : v = u + y ^ 2 := by omega
    have hu_pos : 0 < u := by omega
    have hv_pos : 0 < v := by omega
    obtain ⟨x1, hx1⟩ : ∃ x1, x = 2 * x1 := by
      obtain ⟨k, hk⟩ := hevx
      exact ⟨k, by omega⟩
    have hx1_pos : 0 < x1 := by omega
    have h4uv : 4 * (u * v) = x ^ 4 := by
      have hdiff : (u + v) ^ 2 = 4 * (u * v) + (y ^ 2) ^ 2 := by
        rw [huv_sub]
        ring
      have hy4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [huv_add, hy4] at hdiff
      omega
    have huv_eq : u * v = 4 * x1 ^ 4 := by
      have hx4 : x ^ 4 = 16 * x1 ^ 4 := by rw [hx1]; ring
      omega
    have huv_cop : u.Coprime v := by
      by_contra hnot
      obtain ⟨q, hq, hqu, hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqy2 : q ∣ y ^ 2 := by
        obtain ⟨m1, hm1⟩ := hqu
        obtain ⟨m2, hm2⟩ := hqv
        have hle : m1 ≤ m2 := Nat.le_of_mul_le_mul_left (show q * m1 ≤ q * m2 by omega) hq.pos
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        refine ⟨d, ?_⟩
        rw [hd, mul_add] at hm2
        omega
      have hqy : q ∣ y := prime_dvd_of_dvd_pow hq hqy2
      have hqx4 : q ∣ x ^ 4 := by
        have hquv : q ∣ 4 * (u * v) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqu v) 4
        rw [h4uv] at hquv
        exact hquv
      have hqx : q ∣ x := prime_dvd_of_dvd_pow hq hqx4
      have hqg : q ∣ x.gcd y := Nat.dvd_gcd hqx hqy
      rw [hxy.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hu_even : u % 2 = 0 := by
      by_contra hu_odd
      have hu1 : u % 2 = 1 := by omega
      have h4v : 4 ∣ v := four_dvd_right_of_odd_mul hu1 huv_eq
      obtain ⟨v1, hv1⟩ := h4v
      have huv1_eq : u * v1 = x1 ^ 4 := by
        have h1 : 4 * (u * v1) = 4 * x1 ^ 4 := by
          calc
            4 * (u * v1) = u * (4 * v1) := by ring
            _ = u * v := by rw [← hv1]
            _ = 4 * x1 ^ 4 := huv_eq
        omega
      have huv1_cop : u.Coprime v1 := huv_cop.coprime_dvd_right ⟨4, by rw [hv1]; ring⟩
      obtain ⟨s, _, hs, _, _⟩ := coprime_mul_eq_fourth huv1_cop huv1_eq
      have hs_odd : Odd s := by
        have hs4 : s ^ 4 % 2 = 1 := by omega
        have hsm : s % 2 = 1 := by
          have h1 := pow_mod_two s 4 (by decide : 0 < 4)
          omega
        exact (odd_iff_mod_two s).mpr hsm
      have hu_mod4 : u % 4 = 1 := by
        have h1 := odd_pow_four_mod_sixteen hs_odd
        omega
      have hy2_mod4 : y ^ 2 % 4 = 1 := by
        have h1 := odd_sq_mod_eight hoddy
        omega
      omega
    have hv1_mod : v % 2 = 1 := by omega
    have h4u : 4 ∣ u := four_dvd_right_of_odd_mul hv1_mod (by rw [mul_comm]; exact huv_eq)
    obtain ⟨u1, hu1⟩ := h4u
    have hu1v_eq : u1 * v = x1 ^ 4 := by
      have h1 : 4 * (u1 * v) = 4 * x1 ^ 4 := by
        calc
          4 * (u1 * v) = (4 * u1) * v := by ring
          _ = u * v := by rw [← hu1]
          _ = 4 * x1 ^ 4 := huv_eq
      omega
    have hu1v_cop : u1.Coprime v := huv_cop.coprime_dvd_left ⟨4, by rw [hu1]; ring⟩
    obtain ⟨r, s, hr, hs, hrs_cop⟩ := coprime_mul_eq_fourth hu1v_cop hu1v_eq
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr
      simp at hr
      omega
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0] at hs
      simp at hs
      omega
    have hs4_eq : 4 * r ^ 4 + y ^ 2 = s ^ 4 := by
      rw [← hr, ← hs]
      omega
    have hc_eq : c = 4 * r ^ 4 + s ^ 4 := by
      rw [← hr, ← hs]
      omega
    have hs_odd : Odd s := by
      have hs4 : s ^ 4 % 2 = 1 := by omega
      have hsm : s % 2 = 1 := by
        have h1 := pow_mod_two s 4 (by decide : 0 < 4)
        omega
      exact (odd_iff_mod_two s).mpr hsm
    have hs_lt_c : s < c := by
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
      have hs_le_s4 : s ≤ s ^ 4 := by
        have hs3 : 1 ≤ s ^ 3 := pow_pos hs_pos 3
        have h1 : s * 1 ≤ s * s ^ 3 := Nat.mul_le_mul_left s hs3
        have h2 : s ^ 4 = s * s ^ 3 := by ring
        omega
      omega
    have hy_lt_s2 : y < s ^ 2 := by
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
      have hsq : y ^ 2 < (s ^ 2) ^ 2 := by
        have hs4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
        omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hs2_odd : s ^ 2 % 2 = 1 := by
      have h1 := odd_sq_mod_eight hs_odd
      omega
    have hy_odd : y % 2 = 1 := (odd_iff_mod_two y).mp hoddy
    let p1 : ℕ := (s ^ 2 - y) / 2
    let q1 : ℕ := (s ^ 2 + y) / 2
    have hpq_add : p1 + q1 = s ^ 2 := by omega
    have hpq_sub : q1 = p1 + y := by omega
    have hp1_pos : 0 < p1 := by omega
    have hq1_pos : 0 < q1 := by omega
    have hpq_mul : p1 * q1 = r ^ 4 := by
      have hdiff : (p1 + q1) ^ 2 = 4 * (p1 * q1) + y ^ 2 := by
        rw [hpq_sub]
        ring
      have hs4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [hpq_add, hs4] at hdiff
      omega
    have hpq_cop : p1.Coprime q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqp1, hqq1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs2 : q ∣ s ^ 2 := by rw [← hpq_add]; exact dvd_add hqp1 hqq1
      have hqs : q ∣ s := prime_dvd_of_dvd_pow hq hqs2
      have hqr4 : q ∣ r ^ 4 := by rw [← hpq_mul]; exact dvd_mul_of_dvd_left hqp1 q1
      have hqr : q ∣ r := prime_dvd_of_dvd_pow hq hqr4
      have hqg : q ∣ r.gcd s := Nat.dvd_gcd hqr hqs
      rw [hrs_cop.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    obtain ⟨w1, w2, hw1, hw2, hw_cop⟩ := coprime_mul_eq_fourth hpq_cop hpq_mul
    have hw1_pos : 0 < w1 := by
      by_contra h0
      have h1 : w1 = 0 := by omega
      rw [h1] at hw1
      simp at hw1
      omega
    have hw2_pos : 0 < w2 := by
      by_contra h0
      have h1 : w2 = 0 := by omega
      rw [h1] at hw2
      simp at hw2
      omega
    have hw_eq : w1 ^ 4 + w2 ^ 4 = s ^ 2 := by
      rw [← hw1, ← hw2]
      exact hpq_add
    exact ih s hs_lt_c w1 w2 hw1_pos hw2_pos hw_cop hw_eq
  by_cases ha2 : a % 2 = 0
  · have hb1 : b % 2 = 1 := by
      by_contra h
      exact hnot_both_even ⟨ha2, by omega⟩
    exact hstep a b ha hb hab ((even_iff_mod_two a).mpr ha2) ((odd_iff_mod_two b).mpr hb1) heq
  · have ha1 : a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 := by
      by_contra h
      exact hnot_both_odd ⟨ha1, by omega⟩
    exact hstep b a hb ha hab.symm ((even_iff_mod_two b).mpr hb2) ((odd_iff_mod_two a).mpr ha1)
      (by rw [add_comm]; exact heq)

-- Embedded self-contained Lucas Gaussian-integer + descent proof of A^4 + B^4 ≠ C^3.

private theorem b443_coprime_mul_eq_pow_both {a b c k : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ k) : ∃ x y : ℕ, a = x ^ k ∧ b = y ^ k := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem b443_mod8_sq_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h1 | h1 | h1 | h1 <;> simp [Nat.pow_mod, h1]

private theorem b443_mod8_pow4_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 8 = 1 := by
  have hsq : n ^ 4 = (n ^ 2) ^ 2 := by ring
  rw [hsq, Nat.pow_mod, b443_mod8_sq_odd h]

private theorem b443_mod8_pow4_even {n : ℕ} (h : n % 2 = 0) : n ^ 4 % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 4 = 8 * (2 * k ^ 4) := by ring
  rw [h1]
  omega

private theorem b443_mod4_sq (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [Nat.pow_mod, h]

private theorem b443_mod3_pow4_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : n ^ 4 % 3 = 1 := by
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h1 | h1 <;> simp [Nat.pow_mod, h1]

private theorem b443_sq_pos_of_pos_eq {a x : ℕ} (ha : 0 < a) (h : a = x ^ 2) : 0 < x := by
  by_contra hx
  have hx0 : x = 0 := by omega
  rw [hx0] at h
  norm_num at h
  omega

private theorem b443_pow4_pos_of_pos_eq {a x : ℕ} (ha : 0 < a) (h : a = x ^ 4) : 0 < x := by
  by_contra hx
  have hx0 : x = 0 := by omega
  rw [hx0] at h
  norm_num at h
  omega

-- Step 6: Self-contained Fermat infinite descent for `m ^ 4 ≠ n ^ 4 + y ^ 2`.

private theorem b443_descent_odd_even_uv {m n u v : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (hcop_uv : u.Coprime v) (hm_odd : m % 2 = 1)
    (hu_even : u % 2 = 0) (hv_odd : v % 2 = 1)
    (hsum : u ^ 2 + v ^ 2 = m ^ 2) (hprod : 2 * u * v = n ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  set u' := u / 2
  have hu_eq : u = 2 * u' := by omega
  have hu'_pos : 0 < u' := by omega
  have hn_even : n % 2 = 0 := by
    have hn2_even : n ^ 2 % 2 = 0 := by
      have h1 : n ^ 2 = 2 * (u * v) := by linarith only [hprod]
      omega
    by_contra h
    have h1 : n ^ 2 % 2 = 1 := by
      have : n % 2 = 1 := by omega
      simp [Nat.pow_mod, this]
    omega
  set n' := n / 2
  have hn_eq : n = 2 * n' := by omega
  have hprod' : u' * v = n' ^ 2 := by
    have h1 : 4 * (u' * v) = 4 * n' ^ 2 := by
      calc
        4 * (u' * v) = 2 * (2 * u') * v := by ring
        _ = 2 * u * v := by rw [← hu_eq]
        _ = n ^ 2 := hprod
        _ = (2 * n') ^ 2 := by rw [hn_eq]
        _ = 4 * n' ^ 2 := by ring
    omega
  have hcop_u'v : u'.Coprime v := hcop_uv.coprime_dvd_left ⟨2, by omega⟩
  obtain ⟨c, d, hc, hd⟩ := b443_coprime_mul_eq_pow_both hcop_u'v hprod'
  have hc_pos : 0 < c := b443_sq_pos_of_pos_eq hu'_pos hc
  have hd_pos : 0 < d := b443_sq_pos_of_pos_eq hv hd
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have h0 : d % 2 = 0 := by omega
    have : v % 2 = 0 := by rw [hd]; simp [Nat.pow_mod, h0]
    omega
  have hcop_cd : c.Coprime d := by
    have h1 : (c ^ 2).Coprime (d ^ 2) := by rw [← hc, ← hd]; exact hcop_u'v
    exact (h1.coprime_dvd_left (dvd_pow_self c (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self d (by decide : 2 ≠ 0))
  have hmd : 4 * c ^ 4 + d ^ 4 = m ^ 2 := by
    have h1 : u = 2 * c ^ 2 := by rw [hu_eq, hc]
    calc
      4 * c ^ 4 + d ^ 4 = (2 * c ^ 2) ^ 2 + (d ^ 2) ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [← h1, ← hd]
      _ = m ^ 2 := hsum
  have hd2_lt_m : d ^ 2 < m := by
    have hlt : (d ^ 2) ^ 2 < m ^ 2 := by
      have hc4 : 0 < c ^ 4 := pow_pos hc_pos 4
      have hsq : (d ^ 2) ^ 2 = d ^ 4 := by ring
      linarith only [hmd, hc4, hsq]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt
  have hd2_odd : d ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hd_odd]
  set P := (m + d ^ 2) / 2
  set Q := (m - d ^ 2) / 2
  have hP2 : 2 * P = m + d ^ 2 := by omega
  have hQ2 : 2 * Q = m - d ^ 2 := by omega
  have hP_pos : 0 < P := by omega
  have hQ_pos : 0 < Q := by omega
  have hPQ_add : P + Q = m := by omega
  have hPQ_sub : P = Q + d ^ 2 := by omega
  have hPQ_mul : P * Q = c ^ 4 := by
    have hPZ : 2 * (P : ℤ) = (m : ℤ) + (d : ℤ) ^ 2 := by exact_mod_cast hP2
    have hQZ : 2 * (Q : ℤ) = (m : ℤ) - (d : ℤ) ^ 2 := by
      have h1 : 2 * Q + d ^ 2 = m := by omega
      have h2 : 2 * (Q : ℤ) + (d : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast h1
      linarith only [h2]
    have hmdZ : 4 * (c : ℤ) ^ 4 + (d : ℤ) ^ 4 = (m : ℤ) ^ 2 := by exact_mod_cast hmd
    have hZ : 4 * ((P : ℤ) * Q) = 4 * (c : ℤ) ^ 4 := by
      calc
        4 * ((P : ℤ) * Q) = (2 * (P : ℤ)) * (2 * (Q : ℤ)) := by ring
        _ = ((m : ℤ) + (d : ℤ) ^ 2) * ((m : ℤ) - (d : ℤ) ^ 2) := by rw [hPZ, hQZ]
        _ = (m : ℤ) ^ 2 - (d : ℤ) ^ 4 := by ring
        _ = 4 * (c : ℤ) ^ 4 := by linarith only [hmdZ]
    have h4 : 4 * (P * Q) = 4 * c ^ 4 := by exact_mod_cast hZ
    omega
  have hcop_PQ : P.Coprime Q := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpP hpQ
    have hpm : p ∣ m := by rw [← hPQ_add]; exact dvd_add hpP hpQ
    have hpd2 : p ∣ d ^ 2 := by
      have h1 : d ^ 2 = P - Q := by omega
      rw [h1]; exact Nat.dvd_sub hpP hpQ
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (by rw [← hPQ_mul]; exact dvd_mul_of_dvd_left hpP Q)
    have hg := Nat.dvd_gcd hpc hpd
    rw [hcop_cd.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨x, w, hx, hw⟩ := b443_coprime_mul_eq_pow_both hcop_PQ hPQ_mul
  have hx_pos : 0 < x := b443_pow4_pos_of_pos_eq hP_pos hx
  have hw_pos : 0 < w := b443_pow4_pos_of_pos_eq hQ_pos hw
  have hcop_xw : x.Coprime w := by
    have h1 : (x ^ 4).Coprime (w ^ 4) := by rw [← hx, ← hw]; exact hcop_PQ
    exact (h1.coprime_dvd_left (dvd_pow_self x (by decide : 4 ≠ 0))).coprime_dvd_right
      (dvd_pow_self w (by decide : 4 ≠ 0))
  have hx_lt : x < m := by
    have h1 : x ≤ x ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) x
    omega
  exact ⟨x, w, d, hx_pos, hw_pos, hd_pos, hx_lt, hcop_xw, by omega⟩

private theorem b443_descent_odd_even {m n y : ℕ} (hm : 0 < m) (hn : 0 < n) (hy : 0 < y)
    (hcop : m.Coprime n) (hm_odd : m % 2 = 1) (hn_even : n % 2 = 0)
    (heq : m ^ 4 = n ^ 4 + y ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  have hnm : n < m := by
    have hlt : n ^ 4 < m ^ 4 := by
      have hy2 : 0 < y ^ 2 := pow_pos hy 2
      linarith only [heq, hy2]
    exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hlt
  have hm2_gt : n ^ 2 < m ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hnm
  have hn2_pos : 0 < n ^ 2 := pow_pos hn 2
  have hfac : (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) = y ^ 2 := by
    have hZ : (((m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub hm2_gt.le]
      push_cast
      have heqZ : (m : ℤ) ^ 4 = (n : ℤ) ^ 4 + (y : ℤ) ^ 2 := by exact_mod_cast heq
      have hring : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) =
          (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by ring
      linarith only [heqZ, hring]
    exact_mod_cast hZ
  have hm2_odd : m ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
  have hn2_even : n ^ 2 % 2 = 0 := by simp [Nat.pow_mod, hn_even]
  have hcop_fac : (m ^ 2 - n ^ 2).Coprime (m ^ 2 + n ^ 2) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hp_ne2 : p ≠ 2 := by intro h; subst h; omega
    have hsum : p ∣ 2 * m ^ 2 := by
      have : 2 * m ^ 2 = (m ^ 2 - n ^ 2) + (m ^ 2 + n ^ 2) := by omega
      rw [this]; exact dvd_add h1 h2
    have hdiff : p ∣ 2 * n ^ 2 := by
      have : 2 * n ^ 2 = (m ^ 2 + n ^ 2) - (m ^ 2 - n ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    have hcop2p : p.Coprime 2 :=
      hp.coprime_iff_not_dvd.mpr (fun h => hp_ne2 (by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with e | e
        · exact absurd e hp.ne_one
        · exact e))
    have hpm : p ∣ m := hp.dvd_of_dvd_pow (hcop2p.dvd_of_dvd_mul_left hsum)
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (hcop2p.dvd_of_dvd_mul_left hdiff)
    have hg := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨a, b, ha, hb⟩ := b443_coprime_mul_eq_pow_both hcop_fac hfac
  have ha_pos : 0 < a := b443_sq_pos_of_pos_eq (by omega) ha
  have hb_pos : 0 < b := b443_sq_pos_of_pos_eq (by omega) hb
  have hab_lt : a < b := by
    have : a ^ 2 < b ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have h0 : a % 2 = 0 := by omega
    have : (m ^ 2 - n ^ 2) % 2 = 0 := by rw [ha]; simp [Nat.pow_mod, h0]
    omega
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have h0 : b % 2 = 0 := by omega
    have : (m ^ 2 + n ^ 2) % 2 = 0 := by rw [hb]; simp [Nat.pow_mod, h0]
    omega
  have hcop_ab : a.Coprime b := by
    have h1 : (a ^ 2).Coprime (b ^ 2) := by rw [← ha, ← hb]; exact hcop_fac
    exact (h1.coprime_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0))
  set u := (b + a) / 2
  set v := (b - a) / 2
  have hu2 : 2 * u = b + a := by omega
  have hv2 : 2 * v = b - a := by omega
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have huv_add : u + v = b := by omega
  have huv_sub : u - v = a := by omega
  have hcop_uv : u.Coprime v := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hpb : p ∣ b := by rw [← huv_add]; exact dvd_add h1 h2
    have hpa : p ∣ a := by rw [← huv_sub]; exact Nat.dvd_sub h1 h2
    have hg := Nat.dvd_gcd hpa hpb
    rw [hcop_ab.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have huZ : 2 * (u : ℤ) = (b : ℤ) + (a : ℤ) := by exact_mod_cast hu2
  have hvZ : 2 * (v : ℤ) = (b : ℤ) - (a : ℤ) := by
    have h1 : 2 * v + a = b := by omega
    have h2 : 2 * (v : ℤ) + (a : ℤ) = (b : ℤ) := by exact_mod_cast h1
    linarith only [h2]
  have haZ : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by
    have h1 : a ^ 2 + n ^ 2 = m ^ 2 := by omega
    exact_mod_cast h1
  have hbZ : (b : ℤ) ^ 2 = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by
    have h1 : b ^ 2 = m ^ 2 + n ^ 2 := by omega
    exact_mod_cast h1
  have huv_sum : u ^ 2 + v ^ 2 = m ^ 2 := by
    have hZ : 4 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = 4 * (m : ℤ) ^ 2 := by
      calc
        4 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = (2 * (u : ℤ)) ^ 2 + (2 * (v : ℤ)) ^ 2 := by ring
        _ = ((b : ℤ) + (a : ℤ)) ^ 2 + ((b : ℤ) - (a : ℤ)) ^ 2 := by rw [huZ, hvZ]
        _ = 2 * ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) := by ring
        _ = 4 * (m : ℤ) ^ 2 := by linarith only [haZ, hbZ]
    have h4 : 4 * (u ^ 2 + v ^ 2) = 4 * m ^ 2 := by exact_mod_cast hZ
    omega
  have huv_prod : 2 * u * v = n ^ 2 := by
    have hZ : 4 * (2 * (u : ℤ) * (v : ℤ)) = 4 * (n : ℤ) ^ 2 := by
      calc
        4 * (2 * (u : ℤ) * (v : ℤ)) = 2 * ((2 * (u : ℤ)) * (2 * (v : ℤ))) := by ring
        _ = 2 * (((b : ℤ) + (a : ℤ)) * ((b : ℤ) - (a : ℤ))) := by rw [huZ, hvZ]
        _ = 2 * ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) := by ring
        _ = 4 * (n : ℤ) ^ 2 := by linarith only [haZ, hbZ]
    have h4 : 4 * (2 * u * v) = 4 * n ^ 2 := by exact_mod_cast hZ
    omega
  have hpar_uv : (u % 2 = 0 ∧ v % 2 = 1) ∨ (v % 2 = 0 ∧ u % 2 = 1) := by omega
  rcases hpar_uv with ⟨hu_e, hv_o⟩ | ⟨hv_e, hu_o⟩
  · exact b443_descent_odd_even_uv hm hn hu_pos hv_pos hcop_uv hm_odd hu_e hv_o huv_sum huv_prod
  · exact b443_descent_odd_even_uv hm hn hv_pos hu_pos hcop_uv.symm hm_odd hv_e hu_o
      (by linarith only [huv_sum]) (by linarith only [huv_prod])

private theorem b443_descent_odd_odd {m n y : ℕ} (hm : 0 < m) (hn : 0 < n) (hy : 0 < y)
    (hcop : m.Coprime n) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (heq : m ^ 4 = n ^ 4 + y ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  have hnm : n < m := by
    have hlt : n ^ 4 < m ^ 4 := by
      have hy2 : 0 < y ^ 2 := pow_pos hy 2
      linarith only [heq, hy2]
    exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hlt
  have hm2_gt : n ^ 2 < m ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hnm
  have hm2_odd : m ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
  have hn2_odd : n ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hn_odd]
  have hy_even : y % 2 = 0 := by
    by_contra h
    have hy2_odd : y ^ 2 % 2 = 1 := by
      have : y % 2 = 1 := by omega
      simp [Nat.pow_mod, this]
    have hm4 : m ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
    have hn4 : n ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hn_odd]
    omega
  set y' := y / 2
  have hy_eq : y = 2 * y' := by omega
  set A := (m ^ 2 - n ^ 2) / 2
  set B := (m ^ 2 + n ^ 2) / 2
  have hA2 : 2 * A = m ^ 2 - n ^ 2 := by omega
  have hB2 : 2 * B = m ^ 2 + n ^ 2 := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hAB_add : A + B = m ^ 2 := by omega
  have hAB_sub : B - A = n ^ 2 := by omega
  have hAB_mul : A * B = y' ^ 2 := by
    have hAZ : 2 * (A : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
      have h1 : 2 * A + n ^ 2 = m ^ 2 := by omega
      have h2 : 2 * (A : ℤ) + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast h1
      linarith only [h2]
    have hBZ : 2 * (B : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by exact_mod_cast hB2
    have heqZ : (m : ℤ) ^ 4 = (n : ℤ) ^ 4 + (2 * (y' : ℤ)) ^ 2 := by
      rw [hy_eq] at heq
      exact_mod_cast heq
    have hZ : 4 * ((A : ℤ) * B) = 4 * (y' : ℤ) ^ 2 := by
      calc
        4 * ((A : ℤ) * B) = (2 * (A : ℤ)) * (2 * (B : ℤ)) := by ring
        _ = ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) := by rw [hAZ, hBZ]
        _ = (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by ring
        _ = 4 * (y' : ℤ) ^ 2 := by
          have h4 : (2 * (y' : ℤ)) ^ 2 = 4 * (y' : ℤ) ^ 2 := by ring
          linarith only [heqZ, h4]
    have h4 : 4 * (A * B) = 4 * y' ^ 2 := by exact_mod_cast hZ
    omega
  have hcop_AB : A.Coprime B := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hpm : p ∣ m := hp.dvd_of_dvd_pow (by rw [← hAB_add]; exact dvd_add h1 h2)
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (by rw [← hAB_sub]; exact Nat.dvd_sub h2 h1)
    have hg := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨a, b, ha, hb⟩ := b443_coprime_mul_eq_pow_both hcop_AB hAB_mul
  have ha_pos : 0 < a := b443_sq_pos_of_pos_eq hA_pos ha
  have hb_pos : 0 < b := b443_sq_pos_of_pos_eq hB_pos hb
  have hcop_ba : b.Coprime a := by
    have h1 : (a ^ 2).Coprime (b ^ 2) := by rw [← ha, ← hb]; exact hcop_AB
    exact ((h1.coprime_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0))).symm
  have hb_lt_m : b < m := by
    have : b ^ 2 < m ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have hnew : b ^ 4 = a ^ 4 + (m * n) ^ 2 := by
    have hmZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (m : ℤ) ^ 2 := by
      have h1 : a ^ 2 + b ^ 2 = m ^ 2 := by omega
      exact_mod_cast h1
    have hnZ : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
      have h1 : a ^ 2 + n ^ 2 = b ^ 2 := by omega
      have h2 : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 = (b : ℤ) ^ 2 := by exact_mod_cast h1
      linarith only [h2]
    have hZ : (b : ℤ) ^ 4 = (a : ℤ) ^ 4 + ((m : ℤ) * n) ^ 2 := by
      calc
        (b : ℤ) ^ 4 = (a : ℤ) ^ 4 + ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) * ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) := by
          ring
        _ = (a : ℤ) ^ 4 + (m : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
          rw [show (b : ℤ) ^ 2 + (a : ℤ) ^ 2 = (m : ℤ) ^ 2 by linarith only [hmZ], hnZ]
        _ = (a : ℤ) ^ 4 + ((m : ℤ) * n) ^ 2 := by ring
    exact_mod_cast hZ
  exact ⟨b, a, m * n, hb_pos, ha_pos, Nat.mul_pos hm hn, hb_lt_m, hcop_ba, hnew⟩

private theorem b443_no_fourth_sub_fourth_eq_sq :
    ∀ m n y : ℕ, 0 < m → 0 < n → 0 < y → m.Coprime n → m ^ 4 ≠ n ^ 4 + y ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n y hm hn hy hcop heq
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm2 with hm_even | hm_odd <;> rcases hn2 with hn_even | hn_odd
    · have hg : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hg
      omega
    · have hm4 : m ^ 4 % 4 = 0 := by have := b443_mod8_pow4_even hm_even; omega
      have hn4 : n ^ 4 % 4 = 1 := by have := b443_mod8_pow4_odd hn_odd; omega
      rcases b443_mod4_sq y with hy0 | hy1 <;> omega
    · obtain ⟨x, w, d, hx, hw, hd, hlt, hcw, hxw⟩ :=
        b443_descent_odd_even hm hn hy hcop hm_odd hn_even heq
      exact ih x hlt w d hx hw hd hcw hxw
    · obtain ⟨x, w, d, hx, hw, hd, hlt, hcw, hxw⟩ :=
        b443_descent_odd_odd hm hn hy hcop hm_odd hn_odd heq
      exact ih x hlt w d hx hw hd hcw hxw

-- Steps 5-7: Eliminate the simultaneous system `r^4 - 27*p^4 = s^2` and `r^4 - 3*p^4 = q^2`.

private theorem b443_extract_mn_of_system {r p q s : ℕ} (_hr : 0 < r) (hp : 0 < p)
    (_hq : 0 < q) (hs : 0 < s) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hs_odd : s % 2 = 1) (hr3 : ¬ 3 ∣ r) (hcop_rp : r.Coprime p)
    (heq1 : s ^ 2 + 27 * p ^ 4 = r ^ 4) (heq2 : q ^ 2 + 3 * p ^ 4 = r ^ 4) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m % 2 = 1 ∧ n % 2 = 1 ∧ ¬ 3 ∣ m ∧ ¬ 3 ∣ n ∧
      m.Coprime n ∧ 3 * (q : ℤ) = (m : ℤ) ^ 4 + 2 * (n : ℤ) ^ 4 ∧
      (s : ℤ) ^ 2 = (2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ^ 2 := by
  have hsq_lt : s < q := by
    have hp4 : 0 < p ^ 4 := pow_pos hp 4
    have : s ^ 2 < q ^ 2 := by linarith only [heq1, heq2, hp4]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have hprod8 : (3 * q - s) * (3 * q + s) = 8 * r ^ 4 := by
    have hZ : (((3 * q - s) * (3 * q + s) : ℕ) : ℤ) = ((8 * r ^ 4 : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (by omega : s ≤ 3 * q)]
      push_cast
      have h1 : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq1
      have h2 : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq2
      have hring : (3 * (q : ℤ) - s) * (3 * (q : ℤ) + s) = 9 * (q : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
        ring
      linarith only [h1, h2, hring]
    exact_mod_cast hZ
  have hmod16 : (8 * r ^ 4) % 16 = 8 := by
    have hr4 : r ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hr_odd]
    omega
  have hone4 : 4 ∣ 3 * q - s ∨ 4 ∣ 3 * q + s := by
    by_contra h
    have h1 : (3 * q - s) % 8 = 2 ∨ (3 * q - s) % 8 = 6 := by omega
    have h2 : (3 * q + s) % 8 = 2 ∨ (3 * q + s) % 8 = 6 := by omega
    have h3 : ((3 * q - s) * (3 * q + s)) % 8 = 4 := by
      rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2 <;> simp [Nat.mul_mod, a1, a2]
    omega
  have hcommon : ∀ A B : ℕ, 0 < A → 0 < B → A * B = r ^ 4 →
      (∀ l : ℕ, l.Prime → l ∣ A → l ∣ B → l ∣ 3 * q - s ∧ l ∣ 3 * q + s) →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m % 2 = 1 ∧ n % 2 = 1 ∧ ¬ 3 ∣ m ∧ ¬ 3 ∣ n ∧
        m.Coprime n ∧ A = m ^ 4 ∧ B = n ^ 4 := by
    intro A B hA_pos hB_pos hAB hdiv_both
    have hcop_AB : A.Coprime B := by
      refine Nat.coprime_of_dvd ?_
      intro l hl hlA hlB
      have hlr : l ∣ r := hl.dvd_of_dvd_pow (by rw [← hAB]; exact dvd_mul_of_dvd_left hlA B)
      have hl_ne2 : l ≠ 2 := by intro h; subst h; omega
      have hl_ne3 : l ≠ 3 := by intro h; subst h; exact hr3 hlr
      obtain ⟨hl1, hl2⟩ := hdiv_both l hl hlA hlB
      have hl6q : l ∣ 6 * q := by
        have : 6 * q = (3 * q - s) + (3 * q + s) := by omega
        rw [this]; exact dvd_add hl1 hl2
      have hl_cop6 : l.Coprime 6 := hl.coprime_iff_not_dvd.mpr (fun h => by
        have hle := Nat.le_of_dvd (by decide : 0 < 6) h
        have hl2 := hl.two_le
        have : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hl_ne2 rfl
        · exact hl_ne3 rfl
        · exact absurd hl (by decide)
        · exact absurd h (by decide)
        · exact absurd hl (by decide))
      have hlq : l ∣ q := hl_cop6.dvd_of_dvd_mul_left hl6q
      have hl3p4 : l ∣ 3 * p ^ 4 := by
        have : 3 * p ^ 4 = r ^ 4 - q ^ 2 := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_pow hlr (by decide : 4 ≠ 0)) (dvd_pow hlq (by decide : 2 ≠ 0))
      have hl_cop3 : l.Coprime 3 := hl.coprime_iff_not_dvd.mpr (fun h => by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with e | e
        · exact hl.ne_one e
        · exact hl_ne3 e)
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (hl_cop3.dvd_of_dvd_mul_left hl3p4)
      have hg := Nat.dvd_gcd hlr hlp
      rw [hcop_rp.gcd_eq_one] at hg
      exact hl.ne_one (Nat.eq_one_of_dvd_one hg)
    obtain ⟨m, n, hm4, hn4⟩ := b443_coprime_mul_eq_pow_both hcop_AB hAB
    have hm_pos : 0 < m := b443_pow4_pos_of_pos_eq hA_pos hm4
    have hn_pos : 0 < n := b443_pow4_pos_of_pos_eq hB_pos hn4
    have hmn_eq : m * n = r := by
      apply (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
      rw [mul_pow, ← hm4, ← hn4, hAB]
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h0 : m % 2 = 0 := by omega
      have : r % 2 = 0 := by rw [← hmn_eq]; simp [Nat.mul_mod, h0]
      omega
    have hn_odd : n % 2 = 1 := by
      by_contra h
      have h0 : n % 2 = 0 := by omega
      have : r % 2 = 0 := by rw [← hmn_eq]; simp [Nat.mul_mod, h0]
      omega
    have hm3 : ¬ 3 ∣ m := fun h => hr3 (hmn_eq ▸ dvd_mul_of_dvd_left h n)
    have hn3 : ¬ 3 ∣ n := fun h => hr3 (hmn_eq ▸ dvd_mul_of_dvd_right h m)
    have hcop_mn : m.Coprime n := by
      have h1 : (m ^ 4).Coprime (n ^ 4) := by rw [← hm4, ← hn4]; exact hcop_AB
      exact (h1.coprime_dvd_left (dvd_pow_self m (by decide : 4 ≠ 0))).coprime_dvd_right
        (dvd_pow_self n (by decide : 4 ≠ 0))
    exact ⟨m, n, hm_pos, hn_pos, hm_odd, hn_odd, hm3, hn3, hcop_mn, hm4, hn4⟩
  rcases hone4 with h4sub | h4add
  · set A := (3 * q + s) / 2
    set B := (3 * q - s) / 4
    have hA2 : 2 * A = 3 * q + s := by omega
    have hB4 : 4 * B = 3 * q - s := by obtain ⟨k, hk⟩ := h4sub; omega
    have hAB : A * B = r ^ 4 := by
      have h8 : 8 * (A * B) = 8 * r ^ 4 := by
        calc
          8 * (A * B) = (4 * B) * (2 * A) := by ring
          _ = (3 * q - s) * (3 * q + s) := by rw [hB4, hA2]
          _ = 8 * r ^ 4 := hprod8
      omega
    obtain ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, hm4, hn4⟩ :=
      hcommon A B (by omega) (by omega) hAB (fun l _ hA hB =>
        ⟨dvd_trans hB ⟨4, by omega⟩, dvd_trans hA ⟨2, by omega⟩⟩)
    refine ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, ?_, ?_⟩
    · have h1 : 3 * q = m ^ 4 + 2 * n ^ 4 := by omega
      exact_mod_cast h1
    · have h1 : (s : ℤ) = (m : ℤ) ^ 4 - 2 * (n : ℤ) ^ 4 := by
        have h2 : s + 2 * n ^ 4 = m ^ 4 := by omega
        have h3 : (s : ℤ) + 2 * (n : ℤ) ^ 4 = (m : ℤ) ^ 4 := by exact_mod_cast h2
        linarith only [h3]
      rw [h1]; ring
  · set A := (3 * q - s) / 2
    set B := (3 * q + s) / 4
    have hA2 : 2 * A = 3 * q - s := by omega
    have hB4 : 4 * B = 3 * q + s := by obtain ⟨k, hk⟩ := h4add; omega
    have hAB : A * B = r ^ 4 := by
      have h8 : 8 * (A * B) = 8 * r ^ 4 := by
        calc
          8 * (A * B) = (2 * A) * (4 * B) := by ring
          _ = (3 * q - s) * (3 * q + s) := by rw [hA2, hB4]
          _ = 8 * r ^ 4 := hprod8
      omega
    obtain ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, hm4, hn4⟩ :=
      hcommon A B (by omega) (by omega) hAB (fun l _ hA hB =>
        ⟨dvd_trans hA ⟨2, by omega⟩, dvd_trans hB ⟨4, by omega⟩⟩)
    refine ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, ?_, ?_⟩
    · have h1 : 3 * q = m ^ 4 + 2 * n ^ 4 := by omega
      exact_mod_cast h1
    · have h1 : (s : ℤ) = 2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4 := by
        have h2 : s + m ^ 4 = 2 * n ^ 4 := by omega
        have h3 : (s : ℤ) + (m : ℤ) ^ 4 = 2 * (n : ℤ) ^ 4 := by exact_mod_cast h2
        linarith only [h3]
      rw [h1]

private theorem b443_no_simultaneous_system {r p q s : ℕ} (hr : 0 < r) (hp : 0 < p)
    (hq : 0 < q) (hs : 0 < s) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hs_odd : s % 2 = 1) (hr3 : ¬ 3 ∣ r) (hcop_rp : r.Coprime p)
    (heq1 : s ^ 2 + 27 * p ^ 4 = r ^ 4) (heq2 : q ^ 2 + 3 * p ^ 4 = r ^ 4) : False := by
  obtain ⟨m, n, hm, hn, hm_odd, hn_odd, hm3, hn3, hcop_mn, hq_expr, hs_expr⟩ :=
    b443_extract_mn_of_system hr hp hq hs hr_odd hq_odd hs_odd hr3 hcop_rp heq1 heq2
  have h27Z : 27 * (p : ℤ) ^ 4 = ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) := by
    have h1 : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq1
    have h2 : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq2
    have h216 : 216 * (p : ℤ) ^ 4 = (3 * (q : ℤ)) ^ 2 - 9 * (s : ℤ) ^ 2 := by
      have hsq : (3 * (q : ℤ)) ^ 2 = 9 * (q : ℤ) ^ 2 := by ring
      linarith only [h1, h2, hsq]
    rw [hq_expr, hs_expr] at h216
    have hring : ((m : ℤ) ^ 4 + 2 * (n : ℤ) ^ 4) ^ 2 - 9 * (2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ^ 2 =
        8 * (((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4)) := by ring
    linarith only [h216, hring]
  have hpos_prod : 0 < ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) := by
    have hp4 : 0 < (p : ℤ) ^ 4 := pow_pos (by omega) 4
    linarith only [h27Z, hp4]
  have hn4_lt_m4 : n ^ 4 < m ^ 4 := by
    by_contra hle
    have h1 : (m : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 := by exact_mod_cast (show m ^ 4 ≤ n ^ 4 by omega)
    have hn4 : 0 < (n : ℤ) ^ 4 := pow_pos (by omega) 4
    have h2 : 0 < 4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4 := by linarith only [h1, hn4]
    have h3 : ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) h2.le
    linarith only [hpos_prod, h3]
  have hm4_lt_4n4 : m ^ 4 < 4 * n ^ 4 := by
    by_contra hle
    have h1 : 4 * (n : ℤ) ^ 4 ≤ (m : ℤ) ^ 4 := by exact_mod_cast (show 4 * n ^ 4 ≤ m ^ 4 by omega)
    have hn4 : 0 < (n : ℤ) ^ 4 := pow_pos (by omega) 4
    have h2 : 0 < (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by linarith only [h1, hn4]
    have h3 : ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith only [h1])
    linarith only [hpos_prod, h3]
  have h27 : 27 * p ^ 4 = (m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) := by
    have hZ : ((27 * p ^ 4 : ℕ) : ℤ) = (((m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub hn4_lt_m4.le, Nat.cast_sub hm4_lt_4n4.le]
      push_cast
      exact h27Z
    exact_mod_cast hZ
  have hm4_mod3 : m ^ 4 % 3 = 1 := b443_mod3_pow4_of_not_dvd hm3
  have hn4_mod3 : n ^ 4 % 3 = 1 := b443_mod3_pow4_of_not_dvd hn3
  set X := (m ^ 4 - n ^ 4) / 3
  set Y := (4 * n ^ 4 - m ^ 4) / 3
  have hX3 : 3 * X = m ^ 4 - n ^ 4 := by omega
  have hY3 : 3 * Y = 4 * n ^ 4 - m ^ 4 := by omega
  have hX_pos : 0 < X := by omega
  have hY_pos : 0 < Y := by omega
  have hXY : X * Y = 3 * p ^ 4 := by
    have h9 : 9 * (X * Y) = 9 * (3 * p ^ 4) := by
      calc
        9 * (X * Y) = (3 * X) * (3 * Y) := by ring
        _ = (m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) := by rw [hX3, hY3]
        _ = 27 * p ^ 4 := h27.symm
        _ = 9 * (3 * p ^ 4) := by ring
    omega
  have hcop_XY : X.Coprime Y := by
    refine Nat.coprime_of_dvd ?_
    intro l hl hlX hlY
    have hln : l ∣ n := hl.dvd_of_dvd_pow (by
      have : n ^ 4 = X + Y := by omega
      rw [this]; exact dvd_add hlX hlY)
    have hlm : l ∣ m := hl.dvd_of_dvd_pow (by
      have : m ^ 4 = 4 * X + Y := by omega
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hlX 4) hlY)
    have hg := Nat.dvd_gcd hlm hln
    rw [hcop_mn.gcd_eq_one] at hg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hg)
  have h3_ndvd_Y : ¬ 3 ∣ Y := by
    intro h3Y
    obtain ⟨Y', hY'⟩ := h3Y
    have hXY' : X * Y' = p ^ 4 := by
      have h3 : 3 * (X * Y') = 3 * p ^ 4 := by
        calc
          3 * (X * Y') = X * (3 * Y') := by ring
          _ = X * Y := by rw [← hY']
          _ = 3 * p ^ 4 := hXY
      omega
    have hcop_XY' : X.Coprime Y' := hcop_XY.coprime_dvd_right ⟨3, by omega⟩
    obtain ⟨_, v, _, hv⟩ := b443_coprime_mul_eq_pow_both hcop_XY' hXY'
    have h9v4 : 4 * n ^ 4 - m ^ 4 = 9 * v ^ 4 := by rw [← hY3, hY', hv]; ring
    have hmod8_lhs : (4 * n ^ 4 - m ^ 4) % 8 = 3 := by
      have hm8 := b443_mod8_pow4_odd hm_odd
      have hn8 := b443_mod8_pow4_odd hn_odd
      omega
    have hv_odd : v % 2 = 1 := by
      by_contra h
      have h0 : v % 2 = 0 := by omega
      have hv8 := b443_mod8_pow4_even h0
      omega
    have hv8 := b443_mod8_pow4_odd hv_odd
    omega
  have h3_dvd_X : 3 ∣ X := by
    have h3_dvd : 3 ∣ X * Y := ⟨p ^ 4, by omega⟩
    exact ((by decide : Nat.Prime 3).dvd_mul.mp h3_dvd).resolve_right h3_ndvd_Y
  obtain ⟨X', hX'⟩ := h3_dvd_X
  have hX'_pos : 0 < X' := by omega
  have hX'Y : X' * Y = p ^ 4 := by
    have h3 : 3 * (X' * Y) = 3 * p ^ 4 := by
      calc
        3 * (X' * Y) = (3 * X') * Y := by ring
        _ = X * Y := by rw [← hX']
        _ = 3 * p ^ 4 := hXY
    omega
  have hcop_X'Y : X'.Coprime Y := hcop_XY.coprime_dvd_left ⟨3, by omega⟩
  obtain ⟨u, _, hu, _⟩ := b443_coprime_mul_eq_pow_both hcop_X'Y hX'Y
  have hu_pos : 0 < u := b443_pow4_pos_of_pos_eq hX'_pos hu
  have hfinal : m ^ 4 = n ^ 4 + (3 * u ^ 2) ^ 2 := by
    have h1 : m ^ 4 - n ^ 4 = 9 * u ^ 4 := by rw [← hX3, hX', hu]; ring
    have h2 : (3 * u ^ 2) ^ 2 = 9 * u ^ 4 := by ring
    omega
  exact b443_no_fourth_sub_fourth_eq_sq m n (3 * u ^ 2) hm hn (by positivity) hcop_mn hfinal

-- Step 4: Linear zero-branch mod-8 / div-3 reduction from `A^2 = u*(u^2-3v^2), B^2 = v*(3u^2-v^2)`.

private theorem b443_extract_u_r_s {A : ℕ} {u v : ℤ} (hA : 0 < A) (hA_odd : A % 2 = 1)
    (hcop_uv : u.natAbs.Coprime v.natAbs) (hu_mod8 : u % 8 = 1)
    (hD_mod8 : (u ^ 2 - 3 * v ^ 2) % 8 = 1)
    (hAu : (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ ¬ 3 ∣ r ∧
      u = (r : ℤ) ^ 2 ∧ u ^ 2 - 3 * v ^ 2 = (s : ℤ) ^ 2 := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, zero_mul] at hAu; nlinarith
  have hD_ne : u ^ 2 - 3 * v ^ 2 ≠ 0 := by intro h; rw [h, mul_zero] at hAu; nlinarith
  set U := u.natAbs
  set D := (u ^ 2 - 3 * v ^ 2).natAbs
  have hUD_mul : U * D = A ^ 2 := by
    have h1 : (u * (u ^ 2 - 3 * v ^ 2)).natAbs = ((A : ℤ) ^ 2).natAbs :=
      congrArg Int.natAbs hAu.symm
    simpa [U, D, Int.natAbs_mul] using h1
  have hgcd_UD_dvd3 : Nat.gcd U D ∣ 3 := by
    set g := Nat.gcd U D
    have hgu : (g : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left U D)) (Int.natAbs_dvd.mpr (dvd_refl u))
    have hgD : (g : ℤ) ∣ u ^ 2 - 3 * v ^ 2 :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right U D)) (Int.natAbs_dvd.mpr (dvd_refl _))
    have hg3v2 : (g : ℤ) ∣ 3 * v ^ 2 := by
      have h1 : 3 * v ^ 2 = u ^ 2 - (u ^ 2 - 3 * v ^ 2) := by ring
      rw [h1]
      exact dvd_sub (dvd_pow hgu (by decide : 2 ≠ 0)) hgD
    have hgn : g ∣ 3 * v.natAbs ^ 2 := by
      have h1 : ((g : ℤ) ∣ ((3 * v.natAbs ^ 2 : ℕ) : ℤ)) := by
        simpa [Int.natAbs_sq] using hg3v2
      exact_mod_cast h1
    have hg_copv : g.Coprime (v.natAbs ^ 2) :=
      (hcop_uv.coprime_dvd_left (Nat.gcd_dvd_left U D)).pow_right 2
    exact hg_copv.dvd_of_dvd_mul_right hgn
  have hu_ndvd3 : ¬ 3 ∣ U := by
    intro h3U
    have h3uZ : (3 : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr h3U) (Int.natAbs_dvd.mpr (dvd_refl u))
    have h3DZ : (3 : ℤ) ∣ u ^ 2 - 3 * v ^ 2 :=
      dvd_sub (dvd_pow h3uZ (by decide : 2 ≠ 0)) (dvd_mul_right 3 _)
    have h3D : 3 ∣ D := by
      have := Int.natAbs_dvd_natAbs.mpr h3DZ
      simpa [D] using this
    have hgcd3 : Nat.gcd U D = 3 := Nat.dvd_antisymm hgcd_UD_dvd3 (Nat.dvd_gcd h3U h3D)
    have h3A : 3 ∣ A := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by
      rw [← hUD_mul]; exact dvd_mul_of_dvd_left h3U D)
    obtain ⟨U', hU'⟩ := h3U
    obtain ⟨D', hD'⟩ := h3D
    obtain ⟨A', hA'⟩ := h3A
    have hmul' : U' * D' = A' ^ 2 := by
      have h9 : 9 * (U' * D') = 9 * A' ^ 2 := by
        calc
          9 * (U' * D') = (3 * U') * (3 * D') := by ring
          _ = U * D := by rw [← hU', ← hD']
          _ = A ^ 2 := hUD_mul
          _ = (3 * A') ^ 2 := by rw [hA']
          _ = 9 * A' ^ 2 := by ring
      omega
    have hcop' : U'.Coprime D' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (3 * U') (3 * D') = 3 * Nat.gcd U' D' := Nat.gcd_mul_left 3 U' D'
      rw [← hU', ← hD', hgcd3] at h1
      omega
    obtain ⟨r, _, hr, _⟩ := b443_coprime_mul_eq_pow_both hcop' hmul'
    have hU_odd : U % 2 = 1 := by
      rcases Int.natAbs_eq u with h | h <;> omega
    have hr_odd : r % 2 = 1 := by
      by_contra h
      have h0 : r % 2 = 0 := by omega
      have : U % 2 = 0 := by rw [hU', hr]; simp [Nat.mul_mod, Nat.pow_mod, h0]
      omega
    have hU8 : U % 8 = 3 := by
      have hr8 := b443_mod8_sq_odd hr_odd
      rw [hU', hr]
      omega
    rcases Int.natAbs_eq u with hu_pos | hu_neg <;> omega
  have hcop_UD : U.Coprime D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hgcd_UD_dvd3 with h1 | h3
    · exact h1
    · exact absurd (h3 ▸ Nat.gcd_dvd_left U D) hu_ndvd3
  obtain ⟨r, s, hr_eq, hs_eq⟩ := b443_coprime_mul_eq_pow_both hcop_UD hUD_mul
  have hU_pos : 0 < U := Int.natAbs_pos.mpr hu_ne
  have hD_pos_nat : 0 < D := Int.natAbs_pos.mpr hD_ne
  have hr_pos : 0 < r := b443_sq_pos_of_pos_eq hU_pos hr_eq
  have hs_pos : 0 < s := b443_sq_pos_of_pos_eq hD_pos_nat hs_eq
  have hr_odd : r % 2 = 1 := by
    have hU_odd : U % 2 = 1 := by rcases Int.natAbs_eq u with h | h <;> omega
    by_contra h
    have h0 : r % 2 = 0 := by omega
    have : U % 2 = 0 := by rw [hr_eq]; simp [Nat.pow_mod, h0]
    omega
  have hs_odd : s % 2 = 1 := by
    have hD_odd : D % 2 = 1 := by rcases Int.natAbs_eq (u ^ 2 - 3 * v ^ 2) with h | h <;> omega
    by_contra h
    have h0 : s % 2 = 0 := by omega
    have : D % 2 = 0 := by rw [hs_eq]; simp [Nat.pow_mod, h0]
    omega
  have hr3 : ¬ 3 ∣ r := fun h => hu_ndvd3 (by rw [hr_eq]; exact dvd_pow h (by decide : 2 ≠ 0))
  have hu_eq : u = (r : ℤ) ^ 2 := by
    have hU8 : U % 8 = 1 := by rw [hr_eq]; exact b443_mod8_sq_odd hr_odd
    rcases Int.natAbs_eq u with h | h
    · change u = (U : ℤ) at h
      rw [h, hr_eq]; norm_cast
    · omega
  have hD_pos : 0 < u ^ 2 - 3 * v ^ 2 := by
    have hA2_pos : 0 < (A : ℤ) ^ 2 := pow_pos (by omega) 2
    have hu_pos : 0 < u := by rw [hu_eq]; exact pow_pos (by omega) 2
    nlinarith only [hAu, hA2_pos, hu_pos]
  have hD_eq : u ^ 2 - 3 * v ^ 2 = (s : ℤ) ^ 2 := by
    have h1 : (D : ℤ) = u ^ 2 - 3 * v ^ 2 := Int.natAbs_of_nonneg hD_pos.le
    rw [← h1, hs_eq]; norm_cast
  exact ⟨r, s, hr_pos, hs_pos, hr_odd, hs_odd, hr3, hu_eq, hD_eq⟩

private theorem b443_extract_v_p_q {B : ℕ} {u v : ℤ} (_hB : 0 < B)
    (hcop_uv : u.natAbs.Coprime v.natAbs) (hv_pos : 0 < v)
    (hE_pos : 0 < 3 * u ^ 2 - v ^ 2) (hE_mod8 : (3 * u ^ 2 - v ^ 2) % 8 = 3)
    (hBv : (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ q % 2 = 1 ∧
      v = 3 * (p : ℤ) ^ 2 ∧ 3 * u ^ 2 - v ^ 2 = 3 * (q : ℤ) ^ 2 := by
  have hv_ne : v ≠ 0 := by omega
  have hE_ne : 3 * u ^ 2 - v ^ 2 ≠ 0 := by omega
  set V := v.natAbs
  set E := (3 * u ^ 2 - v ^ 2).natAbs
  have hVE_mul : V * E = B ^ 2 := by
    have h1 : (v * (3 * u ^ 2 - v ^ 2)).natAbs = ((B : ℤ) ^ 2).natAbs :=
      congrArg Int.natAbs hBv.symm
    simpa [V, E, Int.natAbs_mul] using h1
  have hgcd_VE_dvd3 : Nat.gcd V E ∣ 3 := by
    set g := Nat.gcd V E
    have hgv : (g : ℤ) ∣ v :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left V E)) (Int.natAbs_dvd.mpr (dvd_refl v))
    have hgE : (g : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right V E)) (Int.natAbs_dvd.mpr (dvd_refl _))
    have hg3u2 : (g : ℤ) ∣ 3 * u ^ 2 := by
      have h1 : 3 * u ^ 2 = (3 * u ^ 2 - v ^ 2) + v ^ 2 := by ring
      rw [h1]
      exact dvd_add hgE (dvd_pow hgv (by decide : 2 ≠ 0))
    have hgn : g ∣ 3 * u.natAbs ^ 2 := by
      have h1 : ((g : ℤ) ∣ ((3 * u.natAbs ^ 2 : ℕ) : ℤ)) := by
        simpa [Int.natAbs_sq] using hg3u2
      exact_mod_cast h1
    have hg_copu : g.Coprime (u.natAbs ^ 2) :=
      (hcop_uv.symm.coprime_dvd_left (Nat.gcd_dvd_left V E)).pow_right 2
    exact hg_copu.dvd_of_dvd_mul_right hgn
  have hEc : (E : ℤ) = 3 * u ^ 2 - v ^ 2 := Int.natAbs_of_nonneg hE_pos.le
  have h3V : 3 ∣ V := by
    by_contra hndvd
    have hcop_VE : V.Coprime E := by
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hgcd_VE_dvd3 with h1 | h3
      · exact h1
      · exact absurd (h3 ▸ Nat.gcd_dvd_left V E) hndvd
    obtain ⟨_, w, _, hw_eq⟩ := b443_coprime_mul_eq_pow_both hcop_VE hVE_mul
    have hw_odd : w % 2 = 1 := by
      by_contra h
      have h0 : w % 2 = 0 := by omega
      have : E % 2 = 0 := by rw [hw_eq]; simp [Nat.pow_mod, h0]
      omega
    have hE8 : E % 8 = 1 := by rw [hw_eq]; exact b443_mod8_sq_odd hw_odd
    omega
  have h3vZ : (3 : ℤ) ∣ v :=
    Int.dvd_trans (Int.ofNat_dvd.mpr h3V) (Int.natAbs_dvd.mpr (dvd_refl v))
  have h3EZ : (3 : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
    dvd_sub (dvd_mul_right 3 _) (dvd_pow h3vZ (by decide : 2 ≠ 0))
  have h3E : 3 ∣ E := by
    have := Int.natAbs_dvd_natAbs.mpr h3EZ
    simpa [E] using this
  have hgcd_VE3 : Nat.gcd V E = 3 := Nat.dvd_antisymm hgcd_VE_dvd3 (Nat.dvd_gcd h3V h3E)
  have h3B : 3 ∣ B := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by
    rw [← hVE_mul]; exact dvd_mul_of_dvd_left h3V E)
  obtain ⟨V', hV'⟩ := h3V
  obtain ⟨E', hE'⟩ := h3E
  obtain ⟨B', hB'⟩ := h3B
  have hmul_VE' : V' * E' = B' ^ 2 := by
    have h9 : 9 * (V' * E') = 9 * B' ^ 2 := by
      calc
        9 * (V' * E') = (3 * V') * (3 * E') := by ring
        _ = V * E := by rw [← hV', ← hE']
        _ = B ^ 2 := hVE_mul
        _ = (3 * B') ^ 2 := by rw [hB']
        _ = 9 * B' ^ 2 := by ring
    omega
  have hcop_VE' : V'.Coprime E' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (3 * V') (3 * E') = 3 * Nat.gcd V' E' := Nat.gcd_mul_left 3 V' E'
    rw [← hV', ← hE', hgcd_VE3] at h1
    omega
  obtain ⟨p, q, hp_eq, hq_eq⟩ := b443_coprime_mul_eq_pow_both hcop_VE' hmul_VE'
  have hV_pos : 0 < V := Int.natAbs_pos.mpr hv_ne
  have hE_pos_nat : 0 < E := Int.natAbs_pos.mpr hE_ne
  have hp_pos : 0 < p := b443_sq_pos_of_pos_eq (by omega) hp_eq
  have hq_pos : 0 < q := b443_sq_pos_of_pos_eq (by omega) hq_eq
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h0 : q % 2 = 0 := by omega
    have : E % 2 = 0 := by rw [hE', hq_eq]; simp [Nat.mul_mod, Nat.pow_mod, h0]
    omega
  have hv_eq : v = 3 * (p : ℤ) ^ 2 := by
    have hVc : (V : ℤ) = v := Int.natAbs_of_nonneg hv_pos.le
    rw [← hVc, hV', hp_eq]; norm_cast
  have hE_eq : 3 * u ^ 2 - v ^ 2 = 3 * (q : ℤ) ^ 2 := by
    rw [← hEc, hE', hq_eq]; norm_cast
  exact ⟨p, q, hp_pos, hq_pos, hq_odd, hv_eq, hE_eq⟩

private theorem b443_no_cubic_parts {A B : ℕ} {u v : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hA_odd : A % 2 = 1) (hB_even : B % 2 = 0)
    (hAu : (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2))
    (hBv : (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2)) : False := by
  have hcop_uv : u.natAbs.Coprime v.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpu hpv
    have hpuZ : (p : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpu) (Int.natAbs_dvd.mpr (dvd_refl u))
    have hpvZ : (p : ℤ) ∣ v :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpv) (Int.natAbs_dvd.mpr (dvd_refl v))
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by rw [hAu]; exact dvd_mul_of_dvd_left hpuZ _
    have hpB2 : (p : ℤ) ∣ (B : ℤ) ^ 2 := by rw [hBv]; exact dvd_mul_of_dvd_left hpvZ _
    have hpA : p ∣ A := hp.dvd_of_dvd_pow (by exact_mod_cast hpA2)
    have hpB : p ∣ B := hp.dvd_of_dvd_pow (by exact_mod_cast hpB2)
    have hg := Nat.dvd_gcd hpA hpB
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have hA2_odd : ((A : ℤ) ^ 2) % 2 = 1 := by
    exact_mod_cast (show A ^ 2 % 2 = 1 by simp [Nat.pow_mod, hA_odd])
  have hu_odd : u % 2 = 1 := by
    by_contra h
    have h0 : u % 2 = 0 := by omega
    have hA2_even : ((A : ℤ) ^ 2) % 2 = 0 := by rw [hAu, Int.mul_emod, h0]; norm_num
    omega
  have hv_even : v % 2 = 0 := by
    by_contra h
    have h1 : v % 2 = 1 := by omega
    have hD_even : (u ^ 2 - 3 * v ^ 2) % 2 = 0 := by
      have hu2 : u ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hu_odd]; norm_num
      have hv2 : v ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, h1]; norm_num
      omega
    have hA2_even : ((A : ℤ) ^ 2) % 2 = 0 := by rw [hAu, Int.mul_emod, hD_even]; norm_num
    omega
  have hE_odd : (3 * u ^ 2 - v ^ 2) % 2 = 1 := by
    have hu2 : u ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hu_odd]; norm_num
    have hv2 : v ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hv_even]; norm_num
    omega
  have hv4 : (4 : ℤ) ∣ v := by
    have hB4 : (4 : ℤ) ∣ (B : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (B : ℤ) = 2 * k := ⟨(B / 2 : ℕ), by omega⟩
      rw [hk]; exact ⟨k ^ 2, by ring⟩
    have hB4' : (4 : ℤ) ∣ v * (3 * u ^ 2 - v ^ 2) := hBv ▸ hB4
    have hcop4 : IsCoprime (4 : ℤ) (3 * u ^ 2 - v ^ 2) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : Int.gcd 4 (3 * u ^ 2 - v ^ 2) ∣ 4 :=
        Int.ofNat_dvd.mp (Int.gcd_dvd_left 4 (3 * u ^ 2 - v ^ 2))
      have h2 : ¬ 2 ∣ Int.gcd 4 (3 * u ^ 2 - v ^ 2) := by
        intro hd
        have hdZ : (2 : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
          dvd_trans (Int.ofNat_dvd.mpr hd) (Int.gcd_dvd_right _ _)
        omega
      have hle : Int.gcd 4 (3 * u ^ 2 - v ^ 2) ≤ 4 := Nat.le_of_dvd (by decide) h1
      have hpos : 0 < Int.gcd 4 (3 * u ^ 2 - v ^ 2) := Nat.gcd_pos_of_pos_left _ (by decide)
      have hcases : Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 1 ∨ Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 2 ∨
          Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 3 ∨ Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 4 := by omega
      rcases hcases with h | h | h | h
      · exact h
      · rw [h] at h2; exact absurd (dvd_refl 2) h2
      · rw [h] at h1; exact absurd h1 (by decide)
      · rw [h] at h2; exact absurd (by decide : 2 ∣ 4) h2
    exact hcop4.dvd_of_dvd_mul_right hB4'
  have hu2_mod8 : u ^ 2 % 8 = 1 := by
    have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases hu8 with h | h | h | h <;> (rw [pow_two, Int.mul_emod, h]; norm_num)
  have hv2_mod8 : v ^ 2 % 8 = 0 := by
    obtain ⟨k, rfl⟩ := hv4
    have h1 : (4 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
    rw [h1]; omega
  have hD_mod8 : (u ^ 2 - 3 * v ^ 2) % 8 = 1 := by omega
  have hE_mod8 : (3 * u ^ 2 - v ^ 2) % 8 = 3 := by omega
  have hu_mod8 : u % 8 = 1 := by
    have hA8 : ((A : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast b443_mod8_sq_odd hA_odd
    have h1 : (u * (u ^ 2 - 3 * v ^ 2)) % 8 = 1 := hAu ▸ hA8
    rw [Int.mul_emod, hD_mod8] at h1
    omega
  obtain ⟨r, s, hr_pos, hs_pos, hr_odd, hs_odd, hr3, hu_eq, hD_eq⟩ :=
    b443_extract_u_r_s hA hA_odd hcop_uv hu_mod8 hD_mod8 hAu
  have hE_pos : 0 < 3 * u ^ 2 - v ^ 2 := by
    have hs2 : 0 < (s : ℤ) ^ 2 := pow_pos (by omega) 2
    nlinarith only [hD_eq, hs2, sq_nonneg v]
  have hv_pos : 0 < v := by
    have hB2_pos : 0 < (B : ℤ) ^ 2 := pow_pos (by omega) 2
    nlinarith only [hBv, hB2_pos, hE_pos]
  obtain ⟨p, q, hp_pos, hq_pos, hq_odd, hv_eq, hE_eq⟩ :=
    b443_extract_v_p_q hB hcop_uv hv_pos hE_pos hE_mod8 hBv
  have hcop_rp : r.Coprime p := by
    have hrU : r ∣ u.natAbs := by
      have h1 : u.natAbs = r ^ 2 := by
        have := congrArg Int.natAbs hu_eq
        simpa using this
      rw [h1]; exact dvd_pow_self r (by decide : 2 ≠ 0)
    have hpV : p ∣ v.natAbs := by
      have h1 : v.natAbs = 3 * p ^ 2 := by
        have := congrArg Int.natAbs hv_eq
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) 3
    exact (hcop_uv.coprime_dvd_left hrU).coprime_dvd_right hpV
  have hsys1 : s ^ 2 + 27 * p ^ 4 = r ^ 4 := by
    have hZ : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by
      rw [hu_eq, hv_eq] at hD_eq
      have hring : ((r : ℤ) ^ 2) ^ 2 - 3 * (3 * (p : ℤ) ^ 2) ^ 2 =
          (r : ℤ) ^ 4 - 27 * (p : ℤ) ^ 4 := by ring
      linarith only [hD_eq, hring]
    exact_mod_cast hZ
  have hsys2 : q ^ 2 + 3 * p ^ 4 = r ^ 4 := by
    have hZ : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by
      rw [hu_eq, hv_eq] at hE_eq
      have hring : 3 * ((r : ℤ) ^ 2) ^ 2 - (3 * (p : ℤ) ^ 2) ^ 2 =
          3 * ((r : ℤ) ^ 4 - 3 * (p : ℤ) ^ 4) := by ring
      linarith only [hE_eq, hring]
    exact_mod_cast hZ
  exact b443_no_simultaneous_system hr_pos hp_pos hq_pos hs_pos hr_odd hq_odd hs_odd hr3 hcop_rp
    hsys1 hsys2

-- Step 2: Gaussian integer factorization for `A ^ 4 + B ^ 4 = C ^ 3`.

private theorem b443_g_norm_mul (x y : GaussianInt) :
    (x * y).re ^ 2 + (x * y).im ^ 2 = (x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2) := by
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem b443_g_unit_is_cube (e : GaussianInt) (he : IsUnit e) :
    ∃ w : GaussianInt, w ^ 3 = e := by
  obtain ⟨y, hy⟩ := he.exists_right_inv
  have h1 := b443_g_norm_mul e y
  rw [hy] at h1
  have hnorm1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h1' : (e.re ^ 2 + e.im ^ 2) * (y.re ^ 2 + y.im ^ 2) = 1 := by
      rw [← h1, Zsqrtd.re_one, Zsqrtd.im_one]; norm_num
    have ha : 0 ≤ e.re ^ 2 + e.im ^ 2 := by nlinarith only [sq_nonneg e.re, sq_nonneg e.im]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hre_le : e.re ^ 2 ≤ 1 := by linarith only [hnorm1, sq_nonneg e.im]
  have him_le : e.im ^ 2 ≤ 1 := by linarith only [hnorm1, sq_nonneg e.re]
  have hre : e.re = -1 ∨ e.re = 0 ∨ e.re = 1 := by
    have h1 : -1 ≤ e.re := by nlinarith only [hre_le]
    have h2 : e.re ≤ 1 := by nlinarith only [hre_le]
    omega
  have him : e.im = -1 ∨ e.im = 0 ∨ e.im = 1 := by
    have h1 : -1 ≤ e.im := by nlinarith only [him_le]
    have h2 : e.im ≤ 1 := by nlinarith only [him_le]
    omega
  have hcases : (e.re = 1 ∧ e.im = 0) ∨ (e.re = -1 ∧ e.im = 0) ∨
      (e.re = 0 ∧ e.im = 1) ∨ (e.re = 0 ∧ e.im = -1) := by
    rcases hre with h | h | h <;> rcases him with k | k | k
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inl ⟨h, k⟩)
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inr (Or.inr ⟨h, k⟩))
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inl ⟨h, k⟩
    · rw [h, k] at hnorm1; norm_num at hnorm1
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨1, 0⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨-1, 0⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨0, -1⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨0, 1⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]

private theorem b443_gaussian_cube_parts {A B C : ℕ} (hcop : A.Coprime B)
    (hC_odd : C % 2 = 1) (heq : A ^ 4 + B ^ 4 = C ^ 3) :
    ∃ u v : ℤ, (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) ∧
      (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  set α : GaussianInt := ⟨(A : ℤ) ^ 2, (B : ℤ) ^ 2⟩
  set β : GaussianInt := ⟨(A : ℤ) ^ 2, -((B : ℤ) ^ 2)⟩
  have hprod : α * β = ((C : ℤ) : GaussianInt) ^ 3 := by
    ext
    · simp only [α, β, Zsqrtd.re_mul, pow_succ, pow_zero, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
        Zsqrtd.re_one, Zsqrtd.im_one]
      have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = (C : ℤ) ^ 3 := by exact_mod_cast heq
      have hring : (A : ℤ) ^ 2 * (A : ℤ) ^ 2 + -1 * (B : ℤ) ^ 2 * -(B : ℤ) ^ 2 =
          (A : ℤ) ^ 4 + (B : ℤ) ^ 4 := by ring
      have hringC : ((1 * (C : ℤ) + -1 * 0 * 0) * (C : ℤ) + -1 * (1 * 0 + 0 * (C : ℤ)) * 0) *
          (C : ℤ) + -1 * ((1 * (C : ℤ) + -1 * 0 * 0) * 0 + (1 * 0 + 0 * (C : ℤ)) * (C : ℤ)) * 0 =
          (C : ℤ) ^ 3 := by ring
      linarith only [heqZ, hring, hringC]
    · simp only [α, β, Zsqrtd.im_mul, Zsqrtd.re_mul, pow_succ, pow_zero, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast, Zsqrtd.re_one, Zsqrtd.im_one]
      ring
  have hrel : ∀ d : GaussianInt, d ∣ α → d ∣ β → IsUnit d := by
    intro d hdα hdβ
    have hd_add : d ∣ α + β := dvd_add hdα hdβ
    have hd_sub : d ∣ α - β := dvd_sub hdα hdβ
    have hd_C : d ∣ ((C : ℤ) : GaussianInt) ^ 3 := hprod ▸ dvd_mul_of_dvd_left hdα β
    set N : ℕ := (d.re ^ 2 + d.im ^ 2).natAbs
    have hNc : (N : ℤ) = d.re ^ 2 + d.im ^ 2 :=
      Int.natAbs_of_nonneg (by nlinarith only [sq_nonneg d.re, sq_nonneg d.im])
    have hN_dvd_A : N ∣ 4 * A ^ 4 := by
      obtain ⟨k, hk⟩ := hd_add
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (α + β).re ^ 2 + (α + β).im ^ 2 = 4 * (A : ℤ) ^ 4 := by
        simp only [α, β, Zsqrtd.re_add, Zsqrtd.im_add]; ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((4 * A ^ 4 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd_B : N ∣ 4 * B ^ 4 := by
      obtain ⟨k, hk⟩ := hd_sub
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (α - β).re ^ 2 + (α - β).im ^ 2 = 4 * (B : ℤ) ^ 4 := by
        simp only [α, β, Zsqrtd.re_sub, Zsqrtd.im_sub]; ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((4 * B ^ 4 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd_C : N ∣ C ^ 6 := by
      obtain ⟨k, hk⟩ := hd_C
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (((C : ℤ) : GaussianInt) ^ 3).re ^ 2 + (((C : ℤ) : GaussianInt) ^ 3).im ^ 2 =
          (C : ℤ) ^ 6 := by
        simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
          Zsqrtd.im_intCast, Zsqrtd.re_one, Zsqrtd.im_one]
        ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((C ^ 6 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd4 : N ∣ 4 := by
      have hg : N ∣ Nat.gcd (4 * A ^ 4) (4 * B ^ 4) := Nat.dvd_gcd hN_dvd_A hN_dvd_B
      rw [Nat.gcd_mul_left, ((hcop.pow_left 4).pow_right 4).gcd_eq_one, mul_one] at hg
      exact hg
    have hN_odd : N % 2 = 1 := by
      by_contra h
      have h2N : 2 ∣ N := by omega
      have h2C : 2 ∣ C ^ 6 := dvd_trans h2N hN_dvd_C
      have hC6_odd : C ^ 6 % 2 = 1 := by simp [Nat.pow_mod, hC_odd]
      omega
    have hN1 : N = 1 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hN_dvd4
      have hcases : N = 1 ∨ N = 3 := by omega
      rcases hcases with h1 | h3
      · exact h1
      · rw [h3] at hN_dvd4; exact absurd hN_dvd4 (by decide)
    have hnorm1 : d.re ^ 2 + d.im ^ 2 = 1 := by rw [← hNc, hN1]; rfl
    refine isUnit_iff_exists_inv.mpr ⟨⟨d.re, -d.im⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linarith only [hnorm1]
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring
  have hgcd_unit : IsUnit (gcd α β) := hrel (gcd α β) (gcd_dvd_left α β) (gcd_dvd_right α β)
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hprod
  obtain ⟨e, he⟩ := hw
  obtain ⟨u0, hu0⟩ := b443_g_unit_is_cube (e : GaussianInt) e.isUnit
  set z : GaussianInt := w * u0
  have hz3 : z ^ 3 = α := by
    dsimp [z]
    rw [mul_pow, hu0, he]
  refine ⟨z.re, z.im, ?_, ?_⟩
  · have hre := congrArg Zsqrtd.re hz3
    simp only [α, pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.im_one] at hre
    linarith only [hre]
  · have him := congrArg Zsqrtd.im hz3
    simp only [α, pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.im_one] at him
    linarith only [him]

private theorem b443_beal_4_4_3_odd_even {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hA_odd : A % 2 = 1) (hB_even : B % 2 = 0)
    (heq : A ^ 4 + B ^ 4 = C ^ 3) : False := by
  have hC_odd : C % 2 = 1 := by
    by_contra h
    have h0 : C % 2 = 0 := by omega
    have hC3 : C ^ 3 % 2 = 0 := by simp [Nat.pow_mod, h0]
    have hA4 : A ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hA_odd]
    have hB4 : B ^ 4 % 2 = 0 := by simp [Nat.pow_mod, hB_even]
    omega
  obtain ⟨u, v, hAu, hBv⟩ := b443_gaussian_cube_parts hcop hC_odd heq
  exact b443_no_cubic_parts hA hB hcop hA_odd hB_even hAu hBv

private theorem b443_beal_4_4_3 {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hcop : A.Coprime B) : A ^ 4 + B ^ 4 ≠ C ^ 3 := by
  have _ := hC
  intro heq
  have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hA2 with hA_even | hA_odd <;> rcases hB2 with hB_even | hB_odd
  · have hg : 2 ∣ Nat.gcd A B := Nat.dvd_gcd (by omega) (by omega)
    rw [hcop.gcd_eq_one] at hg
    omega
  · exact b443_beal_4_4_3_odd_even (C := C) hB hA hcop.symm hB_odd hA_even (by rw [add_comm]; exact heq)
  · exact b443_beal_4_4_3_odd_even (C := C) hA hB hcop hA_odd hB_even heq
  · have hA4 : A ^ 4 % 8 = 1 := b443_mod8_pow4_odd hA_odd
    have hB4 : B ^ 4 % 8 = 1 := b443_mod8_pow4_odd hB_odd
    have hC3 : C ^ 3 % 8 = 2 := by omega
    have hC8 : C % 8 = 0 ∨ C % 8 = 1 ∨ C % 8 = 2 ∨ C % 8 = 3 ∨
        C % 8 = 4 ∨ C % 8 = 5 ∨ C % 8 = 6 ∨ C % 8 = 7 := by omega
    rcases hC8 with h | h | h | h | h | h | h | h <;>
      (have : C ^ 3 % 8 = (C % 8) ^ 3 % 8 := Nat.pow_mod C 3 8; rw [h] at this; omega)

private theorem main_normalized (h1 : H1) (h2 : H2) (h3 : H3)
    {a b x y p k t : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 2 < x) (hy : 2 < y) (hk : 2 < k)
    (hab : Nat.Coprime a b) (hna : ¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j)
    (hnb : ¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) (hp2 : 2 < p) (hp : p.Prime) (hop : Odd p)
    (hgcd : Nat.gcd x y = 2 ^ t) (heva : Even a) (hoddb : Odd b)
    (heq : a ^ x + b ^ y = p ^ k) : False := by
  have ha6 : 6 ≤ a := by
    by_contra hlt
    obtain ⟨m, hm⟩ := heva
    have hcases : a = 2 ∨ a = 4 := by omega
    rcases hcases with rfl | rfl
    · exact hna ⟨1, by decide, by decide⟩
    · exact hna ⟨2, by decide, by decide⟩
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hap : a.Coprime p := coprime_left_of_pow_add_pow hab hx0 hk0 heq
  have hbp : b.Coprime p :=
    coprime_left_of_pow_add_pow hab.symm hy0 hk0 (by rw [add_comm]; exact heq)
  have hmod8 : b ^ y % 8 = p ^ k % 8 := by
    have ha8 : a ^ x % 8 = 0 := even_pow_mod_eight heva (by omega)
    have h := congrArg (fun n : ℕ => n % 8) heq
    rw [Nat.add_mod, ha8] at h
    omega
  cases t with
  | zero =>
    have hcop_xy : Nat.Coprime x y := by simpa [Nat.Coprime] using hgcd
    have hevy : Even y → p ^ k % 8 = 1 := by
      intro hy_ev
      have hb8 : b ^ y % 8 = 1 := even_pow_of_odd_mod_eight hoddb hy_ev
      omega
    have hevk_oddy : Even k → Odd y → b % 8 = 1 := by
      intro hk_ev hy_odd
      have hp8 : p ^ k % 8 = 1 := even_pow_of_odd_mod_eight hop hk_ev
      have hb8 : b ^ y % 8 = b % 8 := odd_pow_odd_mod_eight hoddb hy_odd
      omega
    have hoddk_oddy : Odd k → Odd y → b % 8 = p % 8 := by
      intro hk_odd hy_odd
      have hp8 : p ^ k % 8 = p % 8 := odd_pow_odd_mod_eight hop hk_odd
      have hb8 : b ^ y % 8 = b % 8 := odd_pow_odd_mod_eight hoddb hy_odd
      omega
    exact h3 ha hb hx hy hk heva hoddb ha6 hab hap hbp hna hnb hp2 hp hcop_xy
      hmod8 hevy hevk_oddy hoddk_oddy heq
  | succ t' =>
    cases t' with
    | zero =>
      have hgcd2 : Nat.gcd x y = 2 := by simpa using hgcd
      have h2x : 2 ∣ x := hgcd2 ▸ Nat.gcd_dvd_left x y
      have h2y : 2 ∣ y := hgcd2 ▸ Nat.gcd_dvd_right x y
      obtain ⟨x1, hx1⟩ := h2x
      obtain ⟨y1, hy1⟩ := h2y
      have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have hp_mod4 : p % 4 = 1 := by
        have hsq_eq : (a ^ x1) ^ 2 + (b ^ y1) ^ 2 = p ^ k := by
          rw [← pow_mul, ← pow_mul, mul_comm x1 2, mul_comm y1 2, ← hx1, ← hy1]
          exact heq
        have hp_dvd : p ∣ (a ^ x1) ^ 2 + (b ^ y1) ^ 2 := by
          rw [hsq_eq]
          exact dvd_pow_self p hk0
        have hbp_y1 : ¬ p ∣ b ^ y1 := by
          intro hd
          have hpb : p ∣ b := prime_dvd_of_dvd_pow hp hd
          have hpg : p ∣ b.gcd p := Nat.dvd_gcd hpb (dvd_refl p)
          rw [hbp.gcd_eq_one] at hpg
          exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
        exact sum_sq_prime_mod_four hp2 hp hbp_y1 hp_dvd
      have hpk8 : p ^ k % 8 = 1 := by
        have hy_ev : Even y := ⟨y1, by omega⟩
        have hb8 : b ^ y % 8 = 1 := even_pow_of_odd_mod_eight hoddb hy_ev
        omega
      have hoddk_p8 : Odd k → p % 8 = 1 := by
        intro hk_odd
        have hp8 : p ^ k % 8 = p % 8 := odd_pow_odd_mod_eight hop hk_odd
        omega
      exact h2 ha hb hx4 hy4 hk heva hoddb ha6 hab hap hbp hna hnb hp2 hp hgcd2
        hp_mod4 hpk8 hoddk_p8 heq
    | succ t'' =>
      have h4_dvd_gcd : 4 ∣ Nat.gcd x y := by
        rw [hgcd, pow_succ, pow_succ]
        exact ⟨2 ^ t'', by ring⟩
      obtain ⟨x1, hx1⟩ := dvd_trans h4_dvd_gcd (Nat.gcd_dvd_left x y)
      obtain ⟨y1, hy1⟩ := dvd_trans h4_dvd_gcd (Nat.gcd_dvd_right x y)
      have hx1_pos : 0 < x1 := by omega
      have hy1_pos : 0 < y1 := by omega
      let A : ℕ := a ^ x1
      let B : ℕ := b ^ y1
      have hAB_eq : A ^ 4 + B ^ 4 = p ^ k := by
        dsimp [A, B]
        rw [← pow_mul, ← pow_mul, mul_comm x1 4, mul_comm y1 4, ← hx1, ← hy1]
        exact heq
      have hA_pos : 0 < A := pow_pos ha x1
      have hB_pos : 0 < B := pow_pos hb y1
      have hA_ev : Even A := by
        have hA2 : A % 2 = 0 := by
          dsimp [A]
          rw [pow_mod_two a x1 hx1_pos]
          exact (even_iff_mod_two a).mp heva
        exact (even_iff_mod_two A).mpr hA2
      have hB_odd : Odd B := by
        have hB2 : B % 2 = 1 := by
          dsimp [B]
          rw [pow_mod_two b y1 hy1_pos]
          exact (odd_iff_mod_two b).mp hoddb
        exact (odd_iff_mod_two B).mpr hB2
      have hA6 : 6 ≤ A := by
        obtain ⟨x1', hx1'⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x1 by omega)
        have h1 : 1 ≤ a ^ x1' := pow_pos ha x1'
        have h2 : a * 1 ≤ a * a ^ x1' := Nat.mul_le_mul_left a h1
        have h3 : A = a * a ^ x1' := by
          dsimp [A]
          rw [hx1', pow_add, pow_one]
        omega
      have hAB_cop : A.Coprime B := hab.pow x1 y1
      have hAp_cop : A.Coprime p := hap.pow_left x1
      have hBp_cop : B.Coprime p := hbp.pow_left y1
      have hk_odd : Odd k := by
        by_contra hk_not
        have hk_even : k % 2 = 0 := by
          by_contra h1
          exact hk_not ((odd_iff_mod_two k).mpr (by omega))
        obtain ⟨k1, hk1⟩ : ∃ k1, k = 2 * k1 := ⟨k / 2, by omega⟩
        have hsq : A ^ 4 + B ^ 4 = (p ^ k1) ^ 2 := by
          rw [hAB_eq, hk1, mul_comm 2 k1, pow_mul]
        exact no_fourth_add_fourth_eq_sq (p ^ k1) A B hA_pos hB_pos hAB_cop hsq
      have hpk16 : p ^ k % 16 = 1 := by
        have hA16 : A ^ 4 % 16 = 0 := even_pow_mod_sixteen hA_ev (by decide)
        have hB16 : B ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hB_odd
        have h := congrArg (fun n : ℕ => n % 16) hAB_eq
        rw [Nat.add_mod, hA16, hB16] at h
        omega
      have hk_not_dvd3 : ¬ 3 ∣ k := by
        intro h3k
        obtain ⟨k1, hk1⟩ := h3k
        have hcube : A ^ 4 + B ^ 4 = (p ^ k1) ^ 3 := by
          rw [hAB_eq, hk1, mul_comm 3 k1, pow_mul]
        have hpk1_pos : 0 < p ^ k1 := pow_pos hp.pos k1
        exact b443_beal_4_4_3 hA_pos hB_pos hpk1_pos hAB_cop hcube
      have hk5 : 5 ≤ k := by
        obtain ⟨m, hm⟩ := hk_odd
        omega
      have hp16 : p % 16 = 1 := mod_sixteen_eq_one_of_odd_pow hop hk_odd hpk16
      have hp17 : 17 ≤ p := by omega
      exact h1 hA_pos hB_pos hk5 hA_ev hB_odd hA6 hAB_cop hAp_cop hBp_cop
        hp hk_odd hk_not_dvd3 hp16 hp17 hAB_eq

end

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 h3 a b x y p k t ha hb hx hy hk hab hna hnb hp2 hp hgcd heq
  have hop : Odd p := hp.odd_of_ne_two (by omega)
  have hmod2 : (a % 2 + b % 2) % 2 = 1 := by
    have hp_odd : p % 2 = 1 := (odd_iff_mod_two p).mp hop
    have hpk2 : p ^ k % 2 = 1 := by
      rw [pow_mod_two p k (by omega)]
      exact hp_odd
    have h := congrArg (fun n : ℕ => n % 2) heq
    rw [Nat.add_mod, pow_mod_two a x (by omega), pow_mod_two b y (by omega), hpk2] at h
    exact h
  by_cases ha2 : a % 2 = 0
  · have hb1 : b % 2 = 1 := by omega
    exact main_normalized h1 h2 h3 ha hb hx hy hk hab hna hnb hp2 hp hop hgcd
      ((even_iff_mod_two a).mpr ha2) ((odd_iff_mod_two b).mpr hb1) heq
  · have ha1 : a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 := by omega
    exact main_normalized h1 h2 h3 hb ha hy hx hk hab.symm hnb hna hp2 hp hop
      (by rw [Nat.gcd_comm]; exact hgcd)
      ((even_iff_mod_two b).mpr hb2) ((odd_iff_mod_two a).mpr ha1)
      (by rw [add_comm]; exact heq)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2
