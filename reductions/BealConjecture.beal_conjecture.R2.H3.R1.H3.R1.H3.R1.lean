import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H3.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H3
-- Credit: @njridings
-- Performs the exact 2-adic structural decomposition of the Poonen-Schaefer-Stoll equation
-- X^2 + Y^3 = Z^7 (gcd(X, Y) = 1) outside the classified Z in {-1, 0, 1 (|Y| <= 2), 2, 17, 65, 113}:
-- normalizes x = X.natAbs : N, establishes full pairwise coprimality (x.Coprime Y.natAbs,
-- x.Coprime Z.natAbs, Y.natAbs.Coprime Z.natAbs), and splits cleanly into the three 2-adic branches:
--   H1: 2 | Z (forcing x odd, Y odd, Y % 8 = 7, 128 | x^2 + Y^3, Z != 0, Z != 2).
--   H2: Z odd and 2 | Y (forcing x odd, 8 | Y^3, Z % 8 = 1, Z not in {17, 65, 113}).
--   H3: Z odd and 2 | x (forcing Y odd, 4 | x^2, Y % 4 = Z % 4, Z not in {-1, 17, 65, 113}).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1

private theorem int_eight_dvd_sq_sub_one {x : ℤ} (hx : x % 2 = 1) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  have h4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases h4 with h | h
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, x = 4 * q + 1 := ⟨x / 4, by omega⟩
    refine ⟨2 * q ^ 2 + q, ?_⟩
    rw [hq]
    ring
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, x = 4 * q + 3 := ⟨x / 4, by omega⟩
    refine ⟨2 * q ^ 2 + 3 * q + 1, ?_⟩
    rw [hq]
    ring

private theorem int_eight_dvd_cube_sub {x : ℤ} (hx : x % 2 = 1) : (8 : ℤ) ∣ x ^ 3 - x := by
  have h : x ^ 3 - x = (x ^ 2 - 1) * x := by ring
  rw [h]
  exact dvd_mul_of_dvd_left (int_eight_dvd_sq_sub_one hx) x

private theorem int_eight_dvd_pow7_sub {x : ℤ} (hx : x % 2 = 1) : (8 : ℤ) ∣ x ^ 7 - x := by
  have h : x ^ 7 - x = (x ^ 2 - 1) * (x ^ 5 + x ^ 3 + x) := by ring
  rw [h]
  exact dvd_mul_of_dvd_left (int_eight_dvd_sq_sub_one hx) (x ^ 5 + x ^ 3 + x)

private theorem int_odd_pow_mod2 {x : ℤ} (hx : x % 2 = 1) : ∀ n : ℕ, x ^ n % 2 = 1
  | 0 => by simp
  | n + 1 => by
    have ih := int_odd_pow_mod2 hx n
    simp [pow_succ, Int.mul_emod, ih, hx]

private theorem int_even_pow_mod2 {x : ℤ} (hx : x % 2 = 0) {n : ℕ} (hn : 0 < n) :
    x ^ n % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pow_succ, Int.mul_emod, hx]

private theorem coprime_xz {x : ℕ} {Y Z : ℤ} (hxy : x.Coprime Y.natAbs)
    (heq : (x : ℤ) ^ 2 + Y ^ 3 = Z ^ 7) : x.Coprime Z.natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpx hpz
  have hpy3 : (p : ℤ) ∣ Y ^ 3 := by
    have hsub : Y ^ 3 = Z ^ 7 - (x : ℤ) ^ 2 := by linarith
    rw [hsub]
    exact dvd_sub
      (dvd_pow (Int.natCast_dvd.mpr hpz) (by decide : 7 ≠ 0))
      (dvd_pow (Int.natCast_dvd.mpr (by simpa only [Int.natAbs_natCast] using hpx)) (by decide : 2 ≠ 0))
  have hpy3N : p ∣ Y.natAbs ^ 3 := by
    simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpy3
  have hpy : p ∣ Y.natAbs := hp.dvd_of_dvd_pow hpy3N
  have hpg : p ∣ x.gcd Y.natAbs := Nat.dvd_gcd hpx hpy
  rw [hxy.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem coprime_yz {x : ℕ} {Y Z : ℤ} (hxy : x.Coprime Y.natAbs)
    (heq : (x : ℤ) ^ 2 + Y ^ 3 = Z ^ 7) : Y.natAbs.Coprime Z.natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpy hpz
  have hpx2 : (p : ℤ) ∣ (x : ℤ) ^ 2 := by
    have hsub : (x : ℤ) ^ 2 = Z ^ 7 - Y ^ 3 := by linarith
    rw [hsub]
    exact dvd_sub
      (dvd_pow (Int.natCast_dvd.mpr hpz) (by decide : 7 ≠ 0))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide : 3 ≠ 0))
  have hpx2N : p ∣ x ^ 2 := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natCast_dvd.mp hpx2
  have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx2N
  have hpg : p ∣ x.gcd Y.natAbs := Nat.dvd_gcd hpx hpy
  rw [hxy.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

def H1 : Prop :=
  ∀ (x : ℕ) (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 1 → Y % 2 = 1 → Z % 2 = 0 →
    Y % 8 = 7 → (128 : ℤ) ∣ (x : ℤ) ^ 2 + Y ^ 3 →
    Z ≠ 0 → Z ≠ 2 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

def H2 : Prop :=
  ∀ (x : ℕ) (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 1 → Y % 2 = 0 → Z % 2 = 1 →
    Z % 8 = 1 → (8 : ℤ) ∣ Y ^ 3 →
    (Z = 1 → 2 < Y.natAbs) → Z ≠ 17 → Z ≠ 65 → Z ≠ 113 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

def H3 : Prop :=
  ∀ (x : ℕ) (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 0 → Y % 2 = 1 → Z % 2 = 1 →
    Y % 4 = Z % 4 → (4 : ℤ) ∣ (x : ℤ) ^ 2 →
    Z ≠ -1 → (Z = 1 → 2 < Y.natAbs) → Z ≠ 17 → Z ≠ 65 → Z ≠ 113 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 X Y Z hcop hEq
  by_contra hnot
  have hZneg1 : Z ≠ -1 := fun h => hnot (Or.inl h)
  have hZ0 : Z ≠ 0 := fun h => hnot (Or.inr (Or.inl h))
  have hZ1 : Z = 1 → 2 < Y.natAbs := by
    intro hz1
    by_contra hle
    exact hnot (Or.inr (Or.inr (Or.inl ⟨hz1, by omega⟩)))
  have hZ2 : Z ≠ 2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hZ17 : Z ≠ 17 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hZ65 : Z ≠ 65 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hZ113 : Z ≠ 113 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  set x : ℕ := X.natAbs
  have heq : (x : ℤ) ^ 2 + Y ^ 3 = Z ^ 7 := by
    have hsq : (x : ℤ) ^ 2 = X ^ 2 := Int.natAbs_sq X
    rw [hsq]
    exact hEq
  have hxz : x.Coprime Z.natAbs := coprime_xz hcop heq
  have hyz : Y.natAbs.Coprime Z.natAbs := coprime_yz hcop heq
  rcases Int.emod_two_eq_zero_or_one Z with hZeven | hZodd
  · have h2Z : 2 ∣ Z.natAbs := by
      have h2Z' : ((2 : ℕ) : ℤ) ∣ Z := ⟨Z / 2, by omega⟩
      exact Int.natCast_dvd.mp h2Z'
    have hxodd : x % 2 = 1 := by
      by_contra hxe
      have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ x.gcd Z.natAbs := Nat.dvd_gcd h2x h2Z
      rw [hxz.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have hYodd : Y % 2 = 1 := by
      by_contra hYe
      have h2Y' : ((2 : ℕ) : ℤ) ∣ Y := ⟨Y / 2, by omega⟩
      have h2Y : 2 ∣ Y.natAbs := Int.natCast_dvd.mp h2Y'
      have h2g : 2 ∣ Y.natAbs.gcd Z.natAbs := Nat.dvd_gcd h2Y h2Z
      rw [hyz.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, Z = 2 * z1 := ⟨Z / 2, by omega⟩
    have h128 : (128 : ℤ) ∣ (x : ℤ) ^ 2 + Y ^ 3 := by
      refine ⟨z1 ^ 7, ?_⟩
      rw [heq, hz1]
      ring
    have h8sum : (8 : ℤ) ∣ (x : ℤ) ^ 2 + Y ^ 3 := dvd_trans (by decide : (8 : ℤ) ∣ 128) h128
    have hxZ_odd : (x : ℤ) % 2 = 1 := by omega
    have h8x : (8 : ℤ) ∣ (x : ℤ) ^ 2 - 1 := int_eight_dvd_sq_sub_one hxZ_odd
    have h8Y : (8 : ℤ) ∣ Y ^ 3 - Y := int_eight_dvd_cube_sub hYodd
    have h8Y1 : (8 : ℤ) ∣ Y + 1 := by
      have hid : Y + 1 = ((x : ℤ) ^ 2 + Y ^ 3) - ((x : ℤ) ^ 2 - 1) - (Y ^ 3 - Y) := by ring
      rw [hid]
      exact dvd_sub (dvd_sub h8sum h8x) h8Y
    obtain ⟨k, hk⟩ := h8Y1
    have hY8 : Y % 8 = 7 := by omega
    exact h1 x Y Z hcop hxz hyz hxodd hYodd hZeven hY8 h128 hZ0 hZ2 heq
  · have hZ7_2 : Z ^ 7 % 2 = 1 := int_odd_pow_mod2 hZodd 7
    rcases Int.emod_two_eq_zero_or_one Y with hYeven | hYodd
    · have hY3_2 : Y ^ 3 % 2 = 0 := int_even_pow_mod2 hYeven (by decide : 0 < 3)
      have hxodd : x % 2 = 1 := by
        by_contra hxe
        have hx0 : (x : ℤ) % 2 = 0 := by omega
        have hx2_2 : (x : ℤ) ^ 2 % 2 = 0 := int_even_pow_mod2 hx0 (by decide : 0 < 2)
        have h2 := congrArg (· % 2) heq
        rw [Int.add_emod, hx2_2, hY3_2, hZ7_2] at h2
        omega
      obtain ⟨y1, hy1⟩ : ∃ y1 : ℤ, Y = 2 * y1 := ⟨Y / 2, by omega⟩
      have h8Y3 : (8 : ℤ) ∣ Y ^ 3 := by
        refine ⟨y1 ^ 3, ?_⟩
        rw [hy1]
        ring
      have hxZ_odd : (x : ℤ) % 2 = 1 := by omega
      have h8x : (8 : ℤ) ∣ (x : ℤ) ^ 2 - 1 := int_eight_dvd_sq_sub_one hxZ_odd
      have h8Z : (8 : ℤ) ∣ Z ^ 7 - Z := int_eight_dvd_pow7_sub hZodd
      have h8Z1 : (8 : ℤ) ∣ Z - 1 := by
        have hid : Z - 1 = ((x : ℤ) ^ 2 - 1) + Y ^ 3 - (Z ^ 7 - Z) := by linear_combination -heq
        rw [hid]
        exact dvd_sub (dvd_add h8x h8Y3) h8Z
      obtain ⟨k, hk⟩ := h8Z1
      have hZ8 : Z % 8 = 1 := by omega
      exact h2 x Y Z hcop hxz hyz hxodd hYeven hZodd hZ8 h8Y3 hZ1 hZ17 hZ65 hZ113 heq
    · have hY3_2 : Y ^ 3 % 2 = 1 := int_odd_pow_mod2 hYodd 3
      have hxeven : x % 2 = 0 := by
        by_contra hxo
        have hx1 : (x : ℤ) % 2 = 1 := by omega
        have hx2_2 : (x : ℤ) ^ 2 % 2 = 1 := int_odd_pow_mod2 hx1 2
        have h2 := congrArg (· % 2) heq
        rw [Int.add_emod, hx2_2, hY3_2, hZ7_2] at h2
        omega
      obtain ⟨x1, hx1⟩ : ∃ x1 : ℤ, (x : ℤ) = 2 * x1 := ⟨(x / 2 : ℕ), by omega⟩
      have h4x2 : (4 : ℤ) ∣ (x : ℤ) ^ 2 := by
        refine ⟨x1 ^ 2, ?_⟩
        rw [hx1]
        ring
      have h4Y : (4 : ℤ) ∣ Y ^ 3 - Y :=
        dvd_trans (by decide : (4 : ℤ) ∣ 8) (int_eight_dvd_cube_sub hYodd)
      have h4Z : (4 : ℤ) ∣ Z ^ 7 - Z :=
        dvd_trans (by decide : (4 : ℤ) ∣ 8) (int_eight_dvd_pow7_sub hZodd)
      have h4YZ : (4 : ℤ) ∣ Z - Y := by
        have hid : Z - Y = (x : ℤ) ^ 2 + (Y ^ 3 - Y) - (Z ^ 7 - Z) := by linear_combination -heq
        rw [hid]
        exact dvd_sub (dvd_add h4x2 h4Y) h4Z
      obtain ⟨k, hk⟩ := h4YZ
      have hYZ4 : Y % 4 = Z % 4 := by omega
      exact h3 x Y Z hcop hxz hyz hxeven hYodd hZodd hYZ4 h4x2 hZneg1 hZ1 hZ17 hZ65 hZ113 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1
