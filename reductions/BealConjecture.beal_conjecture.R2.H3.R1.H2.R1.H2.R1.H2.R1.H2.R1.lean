import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @njridings
-- Cancels the common factor of 5 from the second Poonen equation (13) branch (d = 25 * s^3) to obtain
-- the exact 5-free equation v^4 + 50*s^3*v^3 + 1250*s^6*v^2 + 15625*s^9*v + 78125*s^12 = t^3.
-- Upgrades the 25-adic congruence to the exact 125-adic congruence
-- t^3 % 125 = (v^4 + 50*s^3*v^3) % 125, establishes full pairwise coprimality (s.Coprime v,
-- t.Coprime s, t.Coprime v, not 5 | v), and resolves the 3-adic dichotomy on s unconditionally:
--   H1: 3 | s (forcing v % 9 in {1, 8}, t^3 % 9 = 1, t % 30 = 1, and 31 <= t).
--   H2: not 3 | s (forcing v % 9 = 3*s^3 % 9 or 9 | v + s^3, t^3 % 9 = 8, and t % 30 = 11).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem zmod_eq_of_mod {m n r : ℕ} (h : n % m = r) :
    (n : ZMod m) = (r : ZMod m) := by
  rw [← ZMod.natCast_mod n m, h]

private theorem cube_mod_nine_eq_one {t : ℕ} (h : t ^ 3 % 9 = 1) : t % 3 = 1 := by
  have h9 : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨
      t % 9 = 5 ∨ t % 9 = 6 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
  rcases h9 with ht | ht | ht | ht | ht | ht | ht | ht | ht <;>
    (rw [Nat.pow_mod, ht] at h; omega)

private theorem cube_mod_nine_eq_eight {t : ℕ} (h : t ^ 3 % 9 = 8) : t % 3 = 2 := by
  have h9 : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨
      t % 9 = 5 ∨ t % 9 = 6 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
  rcases h9 with ht | ht | ht | ht | ht | ht | ht | ht | ht <;>
    (rw [Nat.pow_mod, ht] at h; omega)

private theorem not_dvd3_cube_mod9 {s : ℕ} (hs : s % 3 ≠ 0) :
    s ^ 3 % 9 = 1 ∨ s ^ 3 % 9 = 8 := by
  have h9 : s % 9 = 1 ∨ s % 9 = 2 ∨ s % 9 = 4 ∨ s % 9 = 5 ∨ s % 9 = 7 ∨ s % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]

private theorem h2_poly_mod9_eval {v c rv rc : ℕ} (hv : v % 9 = rv) (hc : c % 9 = rc)
    (heval : (((rv : ℕ) : ZMod 9) ^ 4 + 50 * ((rc : ℕ) : ZMod 9) * ((rv : ℕ) : ZMod 9) ^ 3 +
      1250 * ((rc : ℕ) : ZMod 9) ^ 2 * ((rv : ℕ) : ZMod 9) ^ 2 +
      15625 * ((rc : ℕ) : ZMod 9) ^ 3 * ((rv : ℕ) : ZMod 9) +
      78125 * ((rc : ℕ) : ZMod 9) ^ 4) = (8 : ZMod 9)) :
    (v ^ 4 + 50 * c * v ^ 3 + 1250 * c ^ 2 * v ^ 2 +
      15625 * c ^ 3 * v + 78125 * c ^ 4) % 9 = 8 := by
  have hcast : ((v ^ 4 + 50 * c * v ^ 3 + 1250 * c ^ 2 * v ^ 2 +
      15625 * c ^ 3 * v + 78125 * c ^ 4 : ℕ) : ZMod 9) = (8 : ZMod 9) := by
    calc ((v ^ 4 + 50 * c * v ^ 3 + 1250 * c ^ 2 * v ^ 2 +
            15625 * c ^ 3 * v + 78125 * c ^ 4 : ℕ) : ZMod 9)
        = (v : ZMod 9) ^ 4 + 50 * (c : ZMod 9) * (v : ZMod 9) ^ 3 +
          1250 * (c : ZMod 9) ^ 2 * (v : ZMod 9) ^ 2 +
          15625 * (c : ZMod 9) ^ 3 * (v : ZMod 9) +
          78125 * (c : ZMod 9) ^ 4 := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = ((rv : ℕ) : ZMod 9) ^ 4 + 50 * ((rc : ℕ) : ZMod 9) * ((rv : ℕ) : ZMod 9) ^ 3 +
          1250 * ((rc : ℕ) : ZMod 9) ^ 2 * ((rv : ℕ) : ZMod 9) ^ 2 +
          15625 * ((rc : ℕ) : ZMod 9) ^ 3 * ((rv : ℕ) : ZMod 9) +
          78125 * ((rc : ℕ) : ZMod 9) ^ 4 := by
          rw [zmod_eq_of_mod hv, zmod_eq_of_mod hc]
      _ = (8 : ZMod 9) := heval
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hval
  exact hval

private theorem h2_poly_mod9 {v c : ℕ} (hc : c % 9 = 1 ∨ c % 9 = 8)
    (hv : v % 9 = 3 * c % 9 ∨ (v + c) % 9 = 0) :
    (v ^ 4 + 50 * c * v ^ 3 + 1250 * c ^ 2 * v ^ 2 +
      15625 * c ^ 3 * v + 78125 * c ^ 4) % 9 = 8 := by
  have hvc : (v % 9 = 3 ∧ c % 9 = 1) ∨ (v % 9 = 8 ∧ c % 9 = 1) ∨
      (v % 9 = 6 ∧ c % 9 = 8) ∨ (v % 9 = 1 ∧ c % 9 = 8) := by omega
  rcases hvc with ⟨hv9, hc9⟩ | ⟨hv9, hc9⟩ | ⟨hv9, hc9⟩ | ⟨hv9, hc9⟩
  · exact h2_poly_mod9_eval hv9 hc9 (by decide)
  · exact h2_poly_mod9_eval hv9 hc9 (by decide)
  · exact h2_poly_mod9_eval hv9 hc9 (by decide)
  · exact h2_poly_mod9_eval hv9 hc9 (by decide)

def H1 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 31 ≤ t → 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (v % 9 = 1 ∨ v % 9 = 8) →
    t ^ 3 % 125 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) % 125 →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 1 →
    v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12 ≠ t ^ 3

def H2 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 11 ≤ t → ¬ 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ v → ¬ 5 ∣ t →
    (v % 9 = 3 * s ^ 3 % 9 ∨ (v + s ^ 3) % 9 = 0) →
    t ^ 3 % 125 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) % 125 →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 11 →
    v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12 ≠ t ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 v s t hv hs _ht hcop h5t hmod _h25 hp5 ht10 ht11
  dsimp only
  intro heq
  have hdiv5 : v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12 = t ^ 3 := by
    apply Nat.mul_left_cancel (by decide : 0 < 5)
    calc 5 * (v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
            15625 * s ^ 9 * v + 78125 * s ^ 12)
        = 5 * v ^ 4 + 25 * s ^ 3 * (10 * v ^ 3 + 10 * v ^ 2 * (25 * s ^ 3) +
            5 * v * (25 * s ^ 3) ^ 2 + (25 * s ^ 3) ^ 3) := by ring
      _ = 5 * t ^ 3 := heq
  have hsv : s.Coprime v :=
    hcop.coprime_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 3 ≠ 0)) 25)
  have h5v : ¬ 5 ∣ v := by
    intro h5
    have h5d : 5 ∣ (25 * s ^ 3).gcd v :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (by decide : 5 ∣ 25) (s ^ 3)) h5
    rw [hcop.gcd_eq_one] at h5d
    exact (by decide : ¬ 5 ∣ 1) h5d
  have hts : t.Coprime s := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpt hps
    have hpv4 : p ∣ v ^ 4 := by
      have htail : p ∣ 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
          15625 * s ^ 9 * v + 78125 * s ^ 12 := by
        have hfac : 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
            15625 * s ^ 9 * v + 78125 * s ^ 12 =
            s * (50 * s ^ 2 * v ^ 3 + 1250 * s ^ 5 * v ^ 2 +
            15625 * s ^ 8 * v + 78125 * s ^ 11) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hps _
      have hsum : p ∣ v ^ 4 + (50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
          15625 * s ^ 9 * v + 78125 * s ^ 12) := by
        have hre : v ^ 4 + (50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
            15625 * s ^ 9 * v + 78125 * s ^ 12) = t ^ 3 := by linarith
        rw [hre]
        exact dvd_pow hpt (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_left htail).mp hsum
    have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv4
    have hpg : p ∣ s.gcd v := Nat.dvd_gcd hps hpv
    rw [hsv.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have htv : t.Coprime v := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpt hpv
    have hpne5 : p ≠ 5 := by
      rintro rfl
      exact h5t hpt
    have hp78125 : p ∣ 78125 * s ^ 12 := by
      have hhead : p ∣ v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
          15625 * s ^ 9 * v := by
        have hfac : v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
            15625 * s ^ 9 * v =
            v * (v ^ 3 + 50 * s ^ 3 * v ^ 2 + 1250 * s ^ 6 * v + 15625 * s ^ 9) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hpv _
      have hsum : p ∣ (v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
          15625 * s ^ 9 * v) + 78125 * s ^ 12 := by
        rw [hdiv5]
        exact dvd_pow hpt (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_right hhead).mp hsum
    have hps12 : p ∣ s ^ 12 := by
      rcases hp.dvd_mul.mp hp78125 with hp5p | hps12
      · exfalso
        have hp57 : p ∣ 5 ^ 7 := by
          rw [show (78125 : ℕ) = 5 ^ 7 by decide] at hp5p
          exact hp5p
        have hp5d : p ∣ 5 := hp.dvd_of_dvd_pow hp57
        exact hpne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hp5d)
      · exact hps12
    have hps : p ∣ s := hp.dvd_of_dvd_pow hps12
    have hpg : p ∣ s.gcd v := Nat.dvd_gcd hps hpv
    rw [hsv.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have h125 : t ^ 3 % 125 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) % 125 := by
    have hsplit : t ^ 3 = (v ^ 4 + 50 * s ^ 3 * v ^ 3) +
        125 * (10 * s ^ 6 * v ^ 2 + 125 * s ^ 9 * v + 625 * s ^ 12) := by
      rw [← hdiv5]
      ring
    omega
  by_cases hs0 : s % 3 = 0
  · rw [if_pos hs0] at hmod
    have h3s : 3 ∣ s := Nat.dvd_of_mod_eq_zero hs0
    obtain ⟨s1, hs1⟩ := h3s
    have ht3_9 : t ^ 3 % 9 = 1 := by
      have hsplit : t ^ 3 = v ^ 4 +
          9 * (150 * s1 ^ 3 * v ^ 3 + 101250 * s1 ^ 6 * v ^ 2 +
            34171875 * s1 ^ 9 * v + 4613203125 * s1 ^ 12) := by
        rw [← hdiv5, hs1]
        ring
      have hv4 : v ^ 4 % 9 = 1 := by
        rcases hmod with hv1 | hv8
        · rw [Nat.pow_mod, hv1]
        · rw [Nat.pow_mod, hv8]
      omega
    have ht3 : t % 3 = 1 := cube_mod_nine_eq_one ht3_9
    have ht30 : t % 30 = 1 := by omega
    have ht31 : 31 ≤ t := by omega
    exact h1 hv hs ht31 ⟨s1, hs1⟩ hsv hts htv h5v h5t hmod h125 hp5 ht30 hdiv5
  · rw [if_neg hs0] at hmod
    have hnot3s : ¬ 3 ∣ s := fun h => hs0 (Nat.mod_eq_zero_of_dvd h)
    have hs3_9 : s ^ 3 % 9 = 1 ∨ s ^ 3 % 9 = 8 := not_dvd3_cube_mod9 hs0
    have ht3_9 : t ^ 3 % 9 = 8 := by
      have hre : t ^ 3 = v ^ 4 + 50 * (s ^ 3) * v ^ 3 + 1250 * (s ^ 3) ^ 2 * v ^ 2 +
          15625 * (s ^ 3) ^ 3 * v + 78125 * (s ^ 3) ^ 4 := by
        rw [← hdiv5]
        ring
      rw [hre]
      exact h2_poly_mod9 hs3_9 hmod
    have ht3 : t % 3 = 2 := cube_mod_nine_eq_eight ht3_9
    have ht30 : t % 30 = 11 := by omega
    exact h2 hv hs ht11 hnot3s hsv hts htv h5v h5t hmod h125 hp5 ht30 hdiv5

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
