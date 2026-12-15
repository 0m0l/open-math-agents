import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H3.R2
-- of step BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H3
-- Credit: @njridings
-- Structural arithmetic, quadratic-residue, mod-3, 16-adic, and p | k ramification reduction
-- of the remaining odd-prime Bennett-Skinner equation u^2 + d^p = 2^k (p >= 7 prime, d % 8 = 7,
-- u odd coprime to d, k >= 3 odd):
-- Proves unconditionally:
--   1. Universal quadratic-residue law: for every prime q | d, 2 is a square in ZMod q,
--      explicitly excluding 3, 5, 11, 13, 19, 29 from dividing d.
--   2. Universal lower bounds 7 <= d and 21 <= k (so 16 | 2^k), exact mod-3 coupling
--      (3 | u and d % 24 = 23, or 3 nmid u and d % 24 = 7), and exact 16-adic coupling
--      (d % 16 = 7 <-> u % 8 in {3, 5}, d % 16 = 15 <-> u % 8 in {1, 7}).
--   3. Splits cleanly into four disjoint primitive walls:
--      H1: p | k, unramified bounded case (37 <= p, 3 <= t odd, a odd coprime to d,
--          d + a^2 = 2^t < ((p-1).sqrt + 1) * 4^(p/2 + 1)).
--      H2: p | k, ramified case (17 <= p, p % 8 = 1, 5 <= t odd, a, z odd coprime to d,
--          d + p * a^2 = 2^t, u = p * a * z).
--      H3: p nmid k, 3 | u branch (23 <= d, d % 24 = 23, 33 <= k odd).
--      H4: p nmid k, 3 nmid u branch (7 <= d, d % 24 = 7, 21 <= k odd).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2

private theorem no_sq_two_zmod3 : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide
private theorem no_sq_two_zmod5 : ∀ x : ZMod 5, x ^ 2 ≠ 2 := by decide
private theorem no_sq_two_zmod11 : ∀ x : ZMod 11, x ^ 2 ≠ 2 := by decide
private theorem no_sq_two_zmod13 : ∀ x : ZMod 13, x ^ 2 ≠ 2 := by decide
private theorem no_sq_two_zmod19 : ∀ x : ZMod 19, x ^ 2 ≠ 2 := by decide
private theorem no_sq_two_zmod29 : ∀ x : ZMod 29, x ^ 2 ≠ 2 := by decide

private theorem two_is_sq_mod_prime_dvd_d {u d p k q : ℕ}
    (hd8 : d % 8 = 7) (hp : 0 < p) (hk_odd : k % 2 = 1)
    (heq : u ^ 2 + d ^ p = 2 ^ k) (hq : q.Prime) (hqd : q ∣ d) :
    ∃ x : ZMod q, x ^ 2 = 2 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hqd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd2 with h1 | h2'
    · exact hq.ne_one h1
    · exact hq2 h2'
  set m := k / 2
  have hk_eq : k = 2 * m + 1 := by omega
  have hZ : (u : ZMod q) ^ 2 + (d : ZMod q) ^ p = (2 : ZMod q) ^ k := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) heq
    push_cast at h
    exact h
  have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
  have h2k : (2 : ZMod q) ^ k = ((2 : ZMod q) ^ m) ^ 2 * 2 := by
    rw [hk_eq, pow_succ, mul_comm 2 m, pow_mul]
  rw [hd0, zero_pow hp.ne', add_zero, h2k] at hZ
  have h2m_ne : (2 : ZMod q) ^ m ≠ 0 := pow_ne_zero m h2_ne
  refine ⟨(u : ZMod q) / (2 : ZMod q) ^ m, ?_⟩
  rw [div_pow, hZ, mul_div_cancel_left₀ (2 : ZMod q) (pow_ne_zero 2 h2m_ne)]

private theorem two_pow_odd_mod3 {k : ℕ} (hk : k % 2 = 1) : 2 ^ k % 3 = 2 := by
  set m := k / 2
  have hk_eq : k = 2 * m + 1 := by omega
  have h4 : (2 ^ 2) ^ m % 3 = 1 := by
    rw [Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  rw [hk_eq, pow_succ, pow_mul, Nat.mul_mod, h4]

private theorem pow_odd_mod3 {d p : ℕ} (hp : p % 2 = 1) : d ^ p % 3 = d % 3 := by
  have h3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Nat.pow_mod, h0, zero_pow (by omega), Nat.zero_mod]
  · rw [Nat.pow_mod, h1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  · set m := p / 2
    have hp_eq : p = 2 * m + 1 := by omega
    have hd2 : d ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
    have hpow : (d ^ 2) ^ m % 3 = 1 := by
      rw [Nat.pow_mod, hd2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)]
    rw [hp_eq, pow_succ, pow_mul, Nat.mul_mod, hpow, h2]

private theorem pow_odd_mod16_of_mod8_seven {d p : ℕ} (hd : d % 8 = 7) (hp : p % 2 = 1) :
    d ^ p % 16 = d % 16 := by
  have hd2 : d ^ 2 % 16 = 1 := by
    have h16 : d % 16 = 7 ∨ d % 16 = 15 := by omega
    rcases h16 with h | h <;> rw [Nat.pow_mod, h]
  set m := p / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hpow : (d ^ 2) ^ m % 16 = 1 := by
    rw [Nat.pow_mod, hd2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 16)]
  rw [hp_eq, pow_succ, pow_mul, Nat.mul_mod, hpow, one_mul, Nat.mod_mod]

private theorem mod16_coupling {u d p k : ℕ} (hu : u % 2 = 1) (hd8 : d % 8 = 7)
    (hp_odd : p % 2 = 1) (hk4 : 4 ≤ k) (heq : u ^ 2 + d ^ p = 2 ^ k) :
    (d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7)) := by
  have h16_dvd : 16 ∣ 2 ^ k := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide]
    exact pow_dvd_pow 2 hk4
  obtain ⟨q, hq⟩ := h16_dvd
  have hdp : d ^ p % 16 = d % 16 := pow_odd_mod16_of_mod8_seven hd8 hp_odd
  have hd16 : d % 16 = 7 ∨ d % 16 = 15 := by omega
  have hu16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  rcases hu16 with h | h | h | h | h | h | h | h
  · have hu2 : u ^ 2 % 16 = 1 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 9 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 9 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 1 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 1 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 9 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 9 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega
  · have hu2 : u ^ 2 % 16 = 1 := by rw [Nat.pow_mod, h]
    rcases hd16 with hd | hd <;> omega

private theorem mod3_coupling {u d p k : ℕ} (hp_odd : p % 2 = 1) (hk_odd : k % 2 = 1)
    (hd8 : d % 8 = 7) (h3d : ¬ 3 ∣ d) (heq : u ^ 2 + d ^ p = 2 ^ k) :
    (3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7) := by
  have h2k : 2 ^ k % 3 = 2 := two_pow_odd_mod3 hk_odd
  have hdp : d ^ p % 3 = d % 3 := pow_odd_mod3 hp_odd
  have hu3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hu3 with h0 | h1 | h2
  · have hu2 : u ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h0]
    left
    exact ⟨⟨u / 3, by omega⟩, by omega⟩
  · have hu2 : u ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
    right
    exact ⟨by omega, by omega⟩
  · have hu2 : u ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
    right
    exact ⟨by omega, by omega⟩

private theorem prime_ge_37_of_gt_31 {p : ℕ} (hp : p.Prime) (h31 : 31 < p) : 37 ≤ p := by
  by_contra hlt
  have hle : p ≤ 36 := by omega
  interval_cases p <;> exact absurd hp (by decide)

private theorem prime_ge_17_of_mod8_one {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h8 : p % 8 = 1) :
    17 ≤ p := by
  by_contra hlt
  have h9 : p = 9 := by omega
  subst h9
  exact absurd hp (by decide)

/-- Unramified `p ∣ k` wall (`k = p * t`): forces `37 ≤ p`, `3 ≤ t` odd, odd `a` coprime to `d`
with `d + a ^ 2 = 2 ^ t < ((p - 1).sqrt + 1) * 4 ^ (p / 2 + 1)`, universal QR-2 prime support on
`d`, non-QR exclusions `3, 5, 11, 13, 19, 29`, and exact mod-3 and 16-adic couplings. -/
def H1 : Prop :=
  ∀ u d p t a : ℕ, u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 37 ≤ p → 3 ≤ t → t % 2 = 1 →
    0 < a → a % 2 = 1 → a.Coprime d →
    d + a ^ 2 = 2 ^ t → 2 ^ t < ((p - 1).sqrt + 1) * 4 ^ (p / 2 + 1) →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

/-- Ramified `p ∣ k` wall (`k = p * t`, `p % 8 = 1`): forces `17 ≤ p`, `5 ≤ t` odd, odd `a, z`
coprime to `d` with `d + p * a ^ 2 = 2 ^ t`, `u = p * a * z`, universal QR-2 prime support on `d`,
non-QR exclusions `3, 5, 11, 13, 19, 29`, and exact mod-3 and 16-adic couplings. -/
def H2 : Prop :=
  ∀ u d p t a z : ℕ, u % 2 = 1 → d % 8 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 17 ≤ p → p % 8 = 1 → 5 ≤ t → t % 2 = 1 →
    0 < a → 0 < z → a % 2 = 1 → z % 2 = 1 → a.Coprime d → z.Coprime d →
    d + p * a ^ 2 = 2 ^ t → u = p * a * z →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((3 ∣ u ∧ d % 24 = 23) ∨ (¬ 3 ∣ u ∧ d % 24 = 7)) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ (p * t)

/-- Non-divisible `¬ p ∣ k` wall with `3 ∣ u`: forces `23 ≤ d`, `d % 24 = 23`, `33 ≤ k` odd,
universal QR-2 prime support on `d`, non-QR exclusions `3, 5, 11, 13, 19, 29`, and exact 16-adic
coupling. -/
def H3 : Prop :=
  ∀ u d p k : ℕ, u % 2 = 1 → 3 ∣ u → d % 24 = 23 → 23 ≤ d → u.Coprime d →
    p.Prime → 7 ≤ p → 33 ≤ k → k % 2 = 1 → ¬ p ∣ k →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ k

/-- Non-divisible `¬ p ∣ k` wall with `¬ 3 ∣ u`: forces `7 ≤ d`, `d % 24 = 7`, `21 ≤ k` odd,
universal QR-2 prime support on `d`, non-QR exclusions `3, 5, 11, 13, 19, 29`, and exact 16-adic
coupling. -/
def H4 : Prop :=
  ∀ u d p k : ℕ, u % 2 = 1 → ¬ 3 ∣ u → d % 24 = 7 → 7 ≤ d → u.Coprime d →
    p.Prime → 7 ≤ p → 21 ≤ k → k % 2 = 1 → ¬ p ∣ k →
    ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 11 ∣ d → ¬ 13 ∣ d → ¬ 19 ∣ d → ¬ 29 ∣ d →
    (∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2) →
    ((d % 16 = 7 ∧ (u % 8 = 3 ∨ u % 8 = 5)) ∨ (d % 16 = 15 ∧ (u % 8 = 1 ∨ u % 8 = 7))) →
    u ^ 2 + d ^ p ≠ 2 ^ k

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 u d p k hu hd8 _hd1 hcop hp hp7 _hk2 hk_odd hdiv heq
  have hd7 : 7 ≤ d := by omega
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hne2
    omega
  have hqr : ∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ZMod q, x ^ 2 = 2 :=
    fun q hq hqd => two_is_sq_mod_prime_dvd_d hd8 (by omega) hk_odd heq hq hqd
  have h3d : ¬ 3 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 3 (by decide) h; exact no_sq_two_zmod3 x hx
  have h5d : ¬ 5 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 5 (by decide) h; exact no_sq_two_zmod5 x hx
  have h11d : ¬ 11 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 11 (by decide) h; exact no_sq_two_zmod11 x hx
  have h13d : ¬ 13 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 13 (by decide) h; exact no_sq_two_zmod13 x hx
  have h19d : ¬ 19 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 19 (by decide) h; exact no_sq_two_zmod19 x hx
  have h29d : ¬ 29 ∣ d := fun h => by obtain ⟨x, hx⟩ := hqr 29 (by decide) h; exact no_sq_two_zmod29 x hx
  have hk21 : 21 ≤ k := by
    by_contra hlt
    have hk19 : k ≤ 19 := by omega
    have hpow_lo : 7 ^ 7 ≤ d ^ p :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hp7) (Nat.pow_le_pow_left hd7 p)
    have hpow_hi : 2 ^ k ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide : 0 < 2) hk19
    norm_num at hpow_lo hpow_hi
    omega
  have hmod3 := mod3_coupling hp_odd hk_odd hd8 h3d heq
  have hmod16 := mod16_coupling hu hd8 hp_odd (by omega) heq
  by_cases hpk : p ∣ k
  · obtain ⟨t, rfl⟩ := hpk
    have ht_odd : t % 2 = 1 := by
      by_contra h
      have ht0 : t % 2 = 0 := by omega
      have hmul : (p * t) % 2 = 0 := by rw [Nat.mul_mod, ht0, mul_zero, Nat.zero_mod]
      omega
    rcases hdiv t rfl with ⟨hp31, a, hda, h2t_lt⟩ | ⟨hp8, a, z, hdpa, hu_eq⟩
    · have hp37 : 37 ≤ p := prime_ge_37_of_gt_31 hp hp31
      have ht3 : 3 ≤ t := by
        by_contra hlt
        have ht2 : t ≤ 2 := by omega
        have h2t : 2 ^ t ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) ht2
        norm_num at h2t
        omega
      have ha_odd : a % 2 = 1 := by
        have h8 : 8 ∣ 2 ^ t := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide]
          exact pow_dvd_pow 2 ht3
        obtain ⟨m, hm⟩ := h8
        by_contra h
        have ha0 : a % 2 = 0 := by omega
        have ha2 : a ^ 2 % 2 = 0 := by
          rw [Nat.pow_mod, ha0, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
        omega
      have hapos : 0 < a := by omega
      have had : a.Coprime d := by
        refine Nat.coprime_of_dvd ?_
        intro q hq hqa hqd
        have hq2t : q ∣ 2 ^ t := by
          rw [← hda]
          exact dvd_add hqd (dvd_pow hqa (by decide : 2 ≠ 0))
        have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2t)
        subst hq2
        obtain ⟨m, hm⟩ := hqd
        omega
      exact h1 u d p t a hu hd8 hd7 hcop hp hp37 ht3 ht_odd hapos ha_odd had hda h2t_lt
        h3d h5d h11d h13d h19d h29d hqr hmod3 hmod16 heq
    · have hp17 : 17 ≤ p := prime_ge_17_of_mod8_one hp hp7 hp8
      have hapos : 0 < a := by
        by_contra h
        have ha0 : a = 0 := by omega
        rw [ha0, mul_zero, zero_mul] at hu_eq
        omega
      have hzpos : 0 < z := by
        by_contra h
        have hz0 : z = 0 := by omega
        rw [hz0, mul_zero] at hu_eq
        omega
      have ha_odd : a % 2 = 1 := by
        by_contra h
        have ha0 : a % 2 = 0 := by omega
        have h2u : 2 ∣ u := by
          rw [hu_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨a / 2, by omega⟩ p) z
        obtain ⟨m, hm⟩ := h2u
        omega
      have hz_odd : z % 2 = 1 := by
        by_contra h
        have hz0 : z % 2 = 0 := by omega
        have h2u : 2 ∣ u := by
          rw [hu_eq]
          exact dvd_mul_of_dvd_right ⟨z / 2, by omega⟩ (p * a)
        obtain ⟨m, hm⟩ := h2u
        omega
      have had : a.Coprime d := by
        rw [hu_eq] at hcop
        exact hcop.coprime_dvd_left ⟨p * z, by ring⟩
      have hzd : z.Coprime d := by
        rw [hu_eq] at hcop
        exact hcop.coprime_dvd_left ⟨p * a, by ring⟩
      have ht5 : 5 ≤ t := by
        by_contra hlt
        have ht4 : t ≤ 4 := by omega
        have h2t : 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) ht4
        have ha2 : 1 ≤ a ^ 2 := pow_pos hapos 2
        have hpa2 : 17 ≤ p * a ^ 2 := by
          have h1' : 17 * 1 ≤ p * a ^ 2 := Nat.mul_le_mul hp17 ha2
          omega
        norm_num at h2t
        omega
      exact h2 u d p t a z hu hd8 hd7 hcop hp hp17 hp8 ht5 ht_odd hapos hzpos ha_odd hz_odd
        had hzd hdpa hu_eq h3d h5d h11d h13d h19d h29d hqr hmod3 hmod16 heq
  · rcases hmod3 with ⟨h3u, hd24⟩ | ⟨h3u, hd24⟩
    · have hd23 : 23 ≤ d := by omega
      have hk33 : 33 ≤ k := by
        by_contra hlt
        have hk31 : k ≤ 31 := by omega
        have hpow_lo : 23 ^ 7 ≤ d ^ p :=
          le_trans (Nat.pow_le_pow_right (by decide : 0 < 23) hp7) (Nat.pow_le_pow_left hd23 p)
        have hpow_hi : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide : 0 < 2) hk31
        norm_num at hpow_lo hpow_hi
        omega
      exact h3 u d p k hu h3u hd24 hd23 hcop hp hp7 hk33 hk_odd hpk
        h3d h5d h11d h13d h19d h29d hqr hmod16 heq
    · exact h4 u d p k hu h3u hd24 hd7 hcop hp hp7 hk21 hk_odd hpk
        h3d h5d h11d h13d h19d h29d hqr hmod16 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2
