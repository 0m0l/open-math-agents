import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H2
-- Credit: @njridings
-- Reduces the asymmetric Brown cubic-fifth equation u^3 + 2 * v^3 = z^5 (u odd, gcd(u, v) = 1):
-- eliminates z = 0 (mod 2), v = 0 (since |u| = 1 gives |2*v^3 - u^3| = 1 <= 3), and
-- |u| = |v| = 1 (giving |2*v^3 - u^3| <= 3); normalizes z > 0 via negation symmetry
-- (u, v, z) |-> (-u, -v, -z); establishes z % 2 = 1 and full pairwise coprimality
-- (u.natAbs.Coprime z, v.natAbs.Coprime z); and splits cleanly by the parity of v:
--   H1: 2 | v (forcing 16 | z^5 - u^3 and u % 8 = z % 8).
--   H2: v odd (forcing (u + 2 * v) % 8 = z % 8 and not (|u| = 1 and |v| = 1)).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1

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

private theorem int_eight_dvd_pow5_sub {x : ℤ} (hx : x % 2 = 1) : (8 : ℤ) ∣ x ^ 5 - x := by
  have h : x ^ 5 - x = (x ^ 2 - 1) * (x ^ 3 + x) := by ring
  rw [h]
  exact dvd_mul_of_dvd_left (int_eight_dvd_sq_sub_one hx) (x ^ 3 + x)

private theorem int_odd_pow_mod2 {x : ℤ} (hx : x % 2 = 1) : ∀ n : ℕ, x ^ n % 2 = 1
  | 0 => by simp
  | n + 1 => by
    have ih := int_odd_pow_mod2 hx n
    simp [pow_succ, Int.mul_emod, ih, hx]

private theorem int_even_pow_mod2 {x : ℤ} (hx : x % 2 = 0) {n : ℕ} (hn : 0 < n) :
    x ^ n % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pow_succ, Int.mul_emod, hx]

private theorem natAbs_eq_one_iff {a : ℤ} : a.natAbs = 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    omega
  · rintro (rfl | rfl) <;> decide

private theorem small_bound_of_abs_one {u v : ℤ} (hu : u.natAbs = 1) (hv : v.natAbs = 1) :
    (2 * v ^ 3 - u ^ 3).natAbs ≤ 3 := by
  rcases natAbs_eq_one_iff.mp hu with rfl | rfl <;>
    rcases natAbs_eq_one_iff.mp hv with rfl | rfl <;> decide

private theorem odd_z_of_eq {u v z : ℤ} (hu : u % 2 = 1) (heq : u ^ 3 + 2 * v ^ 3 = z ^ 5) :
    z % 2 = 1 := by
  by_contra hze
  have hz0 : z % 2 = 0 := by omega
  have hz5 : z ^ 5 % 2 = 0 := int_even_pow_mod2 hz0 (by decide : 0 < 5)
  have hu3 : u ^ 3 % 2 = 1 := int_odd_pow_mod2 hu 3
  have h2 := congrArg (· % 2) heq
  rw [Int.add_emod, hu3, hz5] at h2
  omega

private theorem coprime_uz {u v : ℤ} {z : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (hu : u % 2 = 1) (heq : u ^ 3 + 2 * v ^ 3 = (z : ℤ) ^ 5) :
    u.natAbs.Coprime z := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpu hpz
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have h2u : (2 : ℤ) ∣ u := Int.natCast_dvd.mpr hpu
    obtain ⟨k, hk⟩ := h2u
    omega
  have hp2v3 : (p : ℤ) ∣ 2 * v ^ 3 := by
    have hsub : 2 * v ^ 3 = (z : ℤ) ^ 5 - u ^ 3 := by linarith
    rw [hsub]
    exact dvd_sub
      (dvd_pow (Int.natCast_dvd.mpr (by simpa only [Int.natAbs_natCast] using hpz)) (by decide : 5 ≠ 0))
      (dvd_pow (Int.natCast_dvd.mpr hpu) (by decide : 3 ≠ 0))
  have hp2v3N : p ∣ 2 * v.natAbs ^ 3 := by
    have h1 := Int.natCast_dvd.mp hp2v3
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide] using h1
  have hpv3 : p ∣ v.natAbs ^ 3 :=
    (hp.dvd_mul.mp hp2v3N).resolve_left
      (fun h => hpne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hpv : p ∣ v.natAbs := hp.dvd_of_dvd_pow hpv3
  have hpg : p ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd hpu hpv
  rw [huv.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem coprime_vz {u v : ℤ} {z : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (heq : u ^ 3 + 2 * v ^ 3 = (z : ℤ) ^ 5) :
    v.natAbs.Coprime z := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpv hpz
  have hpu3 : (p : ℤ) ∣ u ^ 3 := by
    have hsub : u ^ 3 = (z : ℤ) ^ 5 - 2 * v ^ 3 := by linarith
    rw [hsub]
    exact dvd_sub
      (dvd_pow (Int.natCast_dvd.mpr (by simpa only [Int.natAbs_natCast] using hpz)) (by decide : 5 ≠ 0))
      (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd.mpr hpv) (by decide : 3 ≠ 0)) 2)
  have hpu3N : p ∣ u.natAbs ^ 3 := by
    simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpu3
  have hpu : p ∣ u.natAbs := hp.dvd_of_dvd_pow hpu3N
  have hpg : p ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd hpu hpv
  rw [huv.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem normalize_pos_z {u v z : ℤ} (huv : u.natAbs.Coprime v.natAbs)
    (hu : u % 2 = 1) (heq : u ^ 3 + 2 * v ^ 3 = z ^ 5)
    (hbig : ¬ (2 * v ^ 3 - u ^ 3).natAbs ≤ 3) :
    ∃ (u' v' : ℤ) (z' : ℕ),
      u' ≠ 0 ∧ v' ≠ 0 ∧ 0 < z' ∧
      ¬ (u'.natAbs = 1 ∧ v'.natAbs = 1) ∧
      u'.natAbs.Coprime v'.natAbs ∧ u' % 2 = 1 ∧ z' % 2 = 1 ∧
      u' ^ 3 + 2 * v' ^ 3 = (z' : ℤ) ^ 5 := by
  have hz_odd : z % 2 = 1 := odd_z_of_eq hu heq
  have hzne : z ≠ 0 := by omega
  have hcase : ∀ (a b c : ℤ), a.natAbs.Coprime b.natAbs → a % 2 = 1 →
      a ^ 3 + 2 * b ^ 3 = c ^ 5 → 0 < c → ¬ (2 * b ^ 3 - a ^ 3).natAbs ≤ 3 →
      ∃ (u' v' : ℤ) (z' : ℕ),
        u' ≠ 0 ∧ v' ≠ 0 ∧ 0 < z' ∧
        ¬ (u'.natAbs = 1 ∧ v'.natAbs = 1) ∧
        u'.natAbs.Coprime v'.natAbs ∧ u' % 2 = 1 ∧ z' % 2 = 1 ∧
        u' ^ 3 + 2 * v' ^ 3 = (z' : ℤ) ^ 5 := by
    intro a b c hab ha habc hcpos habbig
    have hane : a ≠ 0 := by omega
    have hbne : b ≠ 0 := by
      intro hb0
      rw [hb0] at hab habbig
      have ha1 : a.natAbs = 1 := by simpa using hab
      rcases natAbs_eq_one_iff.mp ha1 with rfl | rfl <;> exact habbig (by decide)
    have hnot11 : ¬ (a.natAbs = 1 ∧ b.natAbs = 1) := fun h =>
      habbig (small_bound_of_abs_one h.1 h.2)
    have hc_odd : c % 2 = 1 := odd_z_of_eq ha habc
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hcpos)
    refine ⟨a, b, c.toNat, hane, hbne, by omega, hnot11, hab, ha, by omega, ?_⟩
    rw [hc_eq]
    exact habc
  rcases lt_or_gt_of_ne hzne with hzneg | hzpos
  · apply hcase (-u) (-v) (-z)
    · simpa only [Int.natAbs_neg] using huv
    · omega
    · linear_combination -heq
    · omega
    · have heqabs : (2 * (-v) ^ 3 - (-u) ^ 3).natAbs = (2 * v ^ 3 - u ^ 3).natAbs := by
        have hneg : 2 * (-v) ^ 3 - (-u) ^ 3 = -(2 * v ^ 3 - u ^ 3) := by ring
        rw [hneg, Int.natAbs_neg]
      rw [heqabs]
      exact hbig
  · exact hcase u v z huv hu heq hzpos hbig

def H1 : Prop :=
  ∀ (u v : ℤ) (z : ℕ),
    u ≠ 0 → v ≠ 0 → 0 < z →
    u.natAbs.Coprime v.natAbs → u.natAbs.Coprime z → v.natAbs.Coprime z →
    u % 2 = 1 → v % 2 = 0 → z % 2 = 1 →
    u % 8 = (z : ℤ) % 8 → (16 : ℤ) ∣ (z : ℤ) ^ 5 - u ^ 3 →
    u ^ 3 + 2 * v ^ 3 ≠ (z : ℤ) ^ 5

def H2 : Prop :=
  ∀ (u v : ℤ) (z : ℕ),
    u ≠ 0 → v ≠ 0 → 0 < z → ¬ (u.natAbs = 1 ∧ v.natAbs = 1) →
    u.natAbs.Coprime v.natAbs → u.natAbs.Coprime z → v.natAbs.Coprime z →
    u % 2 = 1 → v % 2 = 1 → z % 2 = 1 →
    (u + 2 * v) % 8 = (z : ℤ) % 8 →
    u ^ 3 + 2 * v ^ 3 ≠ (z : ℤ) ^ 5

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 u0 v0 z0 huv0 hu0 heq0
  by_contra hbig
  obtain ⟨u, v, z, hune, hvne, hzpos, hnot11, huv, hu, hz, heq⟩ :=
    normalize_pos_z huv0 hu0 heq0 hbig
  have huz : u.natAbs.Coprime z := coprime_uz huv hu heq
  have hvz : v.natAbs.Coprime z := coprime_vz huv heq
  have hzZ_odd : (z : ℤ) % 2 = 1 := by omega
  have hu3_8 : (8 : ℤ) ∣ u ^ 3 - u := int_eight_dvd_cube_sub hu
  have hz5_8 : (8 : ℤ) ∣ (z : ℤ) ^ 5 - (z : ℤ) := int_eight_dvd_pow5_sub hzZ_odd
  rcases Int.emod_two_eq_zero_or_one v with hv0 | hv1
  · obtain ⟨v1, hv1eq⟩ : ∃ v1 : ℤ, v = 2 * v1 := ⟨v / 2, by omega⟩
    have h16 : (16 : ℤ) ∣ (z : ℤ) ^ 5 - u ^ 3 := by
      refine ⟨v1 ^ 3, ?_⟩
      have hsub : (z : ℤ) ^ 5 - u ^ 3 = 2 * v ^ 3 := by linarith
      rw [hsub, hv1eq]
      ring
    have h8diff : (8 : ℤ) ∣ (z : ℤ) - u := by
      have h8zu : (8 : ℤ) ∣ (z : ℤ) ^ 5 - u ^ 3 := dvd_trans (by decide : (8 : ℤ) ∣ 16) h16
      have hid : (z : ℤ) - u = ((z : ℤ) ^ 5 - u ^ 3) - ((z : ℤ) ^ 5 - (z : ℤ)) + (u ^ 3 - u) := by
        ring
      rw [hid]
      exact dvd_add (dvd_sub h8zu hz5_8) hu3_8
    obtain ⟨k, hk⟩ := h8diff
    have hu8z : u % 8 = (z : ℤ) % 8 := by omega
    exact h1 u v z hune hvne hzpos huv huz hvz hu hv0 hz hu8z h16 heq
  · have hv3_8 : (8 : ℤ) ∣ 2 * (v ^ 3 - v) :=
      dvd_mul_of_dvd_right (int_eight_dvd_cube_sub hv1) 2
    have h8diff : (8 : ℤ) ∣ (z : ℤ) - (u + 2 * v) := by
      have hid : (z : ℤ) - (u + 2 * v) =
          (u ^ 3 - u) + 2 * (v ^ 3 - v) - ((z : ℤ) ^ 5 - (z : ℤ)) := by
        linear_combination -heq
      rw [hid]
      exact dvd_sub (dvd_add hu3_8 hv3_8) hz5_8
    obtain ⟨k, hk⟩ := h8diff
    have huv8z : (u + 2 * v) % 8 = (z : ℤ) % 8 := by omega
    exact h2 u v z hune hvne hzpos hnot11 huv huz hvz hu hv1 hz huv8z heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1
