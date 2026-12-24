import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1

-- Credit: @Cylonyx

/-!
A power-of-two gap between odd powers with coprime exponents determines
a common residue parameter through the first nonzero binary digit of the gap.
We separate square and twice-a-square gaps, keeping the local constraints of
the parent step. The parameter is constructed by a Bézout identity in the
unit group.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H3_R1

private theorem common_root {G : Type*} [CommGroup G] {p r : ℕ}
    (hc : p.Coprime r) {b c : G} (he : b ^ p = c ^ r) :
    ∃ w : G, w ^ r = b ∧ w ^ p = c := by
  let u := Nat.gcdA p r
  let v := Nat.gcdB p r
  have hbez : (p : ℤ) * u + (r : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab p r
    rw [hc.gcd_eq_one] at h
    exact h.symm
  refine ⟨b ^ v * c ^ u, ?_, ?_⟩
  · calc
      (b ^ v * c ^ u) ^ r = b ^ ((r : ℤ) * v) * (c ^ r) ^ u := by
        simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
        rw [mul_comm v, mul_comm u]
      _ = b := by rw [← he, ← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, hbez, zpow_one]
  · calc
      (b ^ v * c ^ u) ^ p = (b ^ p) ^ v * c ^ ((p : ℤ) * u) := by
        simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
        rw [mul_comm v, mul_comm u]
      _ = c := by rw [he, ← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, hbez, zpow_one]

private theorem first_lift {b c p r k : ℕ}
    (hk : 0 < k) (hb : Odd b) (hc : Odd c) (hr : Odd r) (hpr : p.Coprime r)
    (he : 2 ^ k + b ^ p = c ^ r) :
    ∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ r = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p + (2 : ZMod (2 ^ (k + 1))) ^ k = c := by
  let M := 2 ^ (k + 1)
  let s : ZMod M := 2 ^ k
  let y : ZMod M := b
  let z : ZMod M := c
  have hM : (2 : ZMod M) ^ (k + 1) = 0 := by
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self M
  have h2 : 2 * s = 0 := by
    change 2 * (2 : ZMod M) ^ k = 0
    rwa [← pow_succ']
  have hs : s ^ 2 = 0 := by
    change ((2 : ZMod M) ^ k) ^ 2 = 0
    rw [← pow_mul, show k * 2 = k + 1 + (k - 1) by omega, pow_add, hM, zero_mul]
  have hsign : (1 + s) ^ 2 = 1 := by
    linear_combination hs + h2
  have hodd (a : ℕ) (ha : Odd a) : (a : ZMod M) * s = s := by
    obtain ⟨j, hj⟩ := ha
    rw [hj]
    push_cast
    linear_combination (j : ZMod M) * h2
  have hz : z * s = s := hodd c hc
  have hzr : z ^ r * s = s := by
    simpa only [Nat.cast_pow, z] using hodd (c ^ r) hc.pow
  have hpar : (1 + s) ^ r = 1 + s := by
    obtain ⟨j, hj⟩ := hr
    rw [hj, pow_succ, pow_mul, hsign, one_pow, one_mul]
  have he' : s + y ^ p = z ^ r := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, s, y, z] using
      congrArg (fun a : ℕ => (a : ZMod M)) he
  have hshift : z * (1 + s) = z + s := by linear_combination hz
  have hpow : y ^ p = (z + s) ^ r := by
    rw [← hshift, mul_pow, hpar]
    linear_combination he' - hzr - h2
  have unit (a : ℕ) (ha : Odd a) : IsUnit (a : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr ha).pow_right _
  obtain ⟨Y, hY⟩ := unit b hb
  have hc' : Odd (c + 2 ^ k) := hc.add_even ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega))
  obtain ⟨Z, hZ⟩ := unit (c + 2 ^ k) hc'
  have hZ' : (Z : ZMod M) = z + s := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, z, s] using hZ
  have hG : Y ^ p = Z ^ r := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hY, hZ', y] using hpow
  obtain ⟨w, hw₁, hw₂⟩ := common_root hpr hG
  refine ⟨w, ?_, ?_⟩
  · simpa only [Units.val_pow_eq_pow_val, hY] using congrArg (fun a : (ZMod M)ˣ => (a : ZMod M)) hw₁
  · have hw := congrArg (fun a : (ZMod M)ˣ => (a : ZMod M)) hw₂
    simp only [Units.val_pow_eq_pow_val, hZ'] at hw
    change (w : ZMod M) ^ p + s = z
    linear_combination hw + h2

/-- Even gap exponent, so the power of two is a square. -/
def H1 : Prop :=
  ∀ b c p r m : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    p.Prime → 3 ≤ p → r.Prime → 3 ≤ r → p ≠ r → ¬ IsSquare b →
    3 ≤ b → 3 ≤ c → 2 ≤ m →
    (p ≠ 3 ∨ r ≠ 23) → (p ≠ 23 ∨ r ≠ 3) →
    b % 8 = c % 8 →
    ((3 ∣ b ∧ c % 3 = 2 ^ (2 * m) % 3) ∨
      (3 ∣ c ∧ (2 ^ (2 * m) + b) % 3 = 0) ∨ (b % 3 = 1 ∧ c % 3 = 2)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    (let k := 2 * m
     ∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ r = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p + (2 : ZMod (2 ^ (k + 1))) ^ k = c) → (2 ^ m) ^ 2 + b ^ p ≠ c ^ r

/-- Odd gap exponent, so the power of two is twice a square. -/
def H2 : Prop :=
  ∀ b c p r m : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    p.Prime → 3 ≤ p → r.Prime → 3 ≤ r → p ≠ r → ¬ IsSquare b →
    3 ≤ b → 3 ≤ c → 1 ≤ m →
    (p ≠ 3 ∨ r ≠ 23) → (p ≠ 23 ∨ r ≠ 3) →
    b % 8 = c % 8 →
    ((3 ∣ b ∧ c % 3 = 2 ^ (2 * m + 1) % 3) ∨
      (3 ∣ c ∧ (2 ^ (2 * m + 1) + b) % 3 = 0) ∨ (b % 3 = 2 ∧ c % 3 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    (let k := 2 * m + 1
     ∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ r = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p + (2 : ZMod (2 ^ (k + 1))) ^ k = c) → 2 * (2 ^ m) ^ 2 + b ^ p ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 b c p r k hb hc hbc hpr hp hp3 hr hr3 hne hns hb3 hc3 hk h323 h233 h8 h3 hcs hsc he
  have hw := first_lift (by omega) (Nat.odd_iff.mpr hb) (Nat.odd_iff.mpr hc)
    (hr.odd_of_ne_two (by omega)) hpr he
  rcases Nat.even_or_odd' k with ⟨l, hl | hl⟩
  · subst k
    have hmod : (3 ∣ b ∧ c % 3 = 2 ^ (2 * l) % 3) ∨
        (3 ∣ c ∧ (2 ^ (2 * l) + b) % 3 = 0) ∨ (b % 3 = 1 ∧ c % 3 = 2) := by
      rcases h3 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.2.1, h.2.2⟩)
      · omega
    apply h1 b c p r l hb hc hbc hpr hp hp3 hr hr3 hne hns hb3 hc3 (by omega)
      h323 h233 h8 hmod hcs hsc hw
    simpa only [← pow_mul, Nat.mul_comm l 2] using he
  · subst k
    have hmod : (3 ∣ b ∧ c % 3 = 2 ^ (2 * l + 1) % 3) ∨
        (3 ∣ c ∧ (2 ^ (2 * l + 1) + b) % 3 = 0) ∨ (b % 3 = 2 ∧ c % 3 = 1) := by
      rcases h3 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · omega
      · exact Or.inr (Or.inr ⟨h.2.1, h.2.2⟩)
    apply h2 b c p r l hb hc hbc hpr hp hp3 hr hr3 hne hns hb3 hc3 (by omega)
      h323 h233 h8 hmod hcs hsc hw
    rw [← pow_mul, Nat.mul_comm l 2, ← pow_succ']
    exact he

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H3_R1
