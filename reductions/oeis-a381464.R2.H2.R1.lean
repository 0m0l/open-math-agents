-- Credit: @MBimrose
import OMAReductions.R_oeis_a381464_R2

/-!
# `oeis-a381464.R2.H2.R1` — H2 reduced to its forced-`v` case

`reductions/oeis-a381464.R2.lean` carries the strong-induction hypothesis
`st (v-2) v = 0 → a v < v + 3` at `v`.  This file DISCHARGES the free-`v` case
(cubic inequality, no cross relation, no elliptic input) and leaves only the
forced-`v` case, split by the status of `q`.  So `R2.H2` follows from
`H1 ∧ H2`, and the free-`v` obligation is removed.
-/

namespace OMA.R_oeis_a381464_R2_H2_R1

open OMA.S_oeis_a381464
open OMA.R_oeis_a381464_R2

/-- Forced `v`, and `q` is a free index. -/
def H1 : Prop :=
  ∀ v q r t d : ℕ, 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 →
    (st (v-2) v = 0 → a v < v + 3) →
    st (v-2) v ≠ 0 → st (q-2) q = 0 →
    v ≠ d*(r/r.gcd t)^2

/-- Forced `v`, and `q` is a forced index. -/
def H2 : Prop :=
  ∀ v q r t d : ℕ, 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 →
    (st (v-2) v = 0 → a v < v + 3) →
    st (v-2) v ≠ 0 → st (q-2) q ≠ 0 →
    v ≠ d*(r/r.gcd t)^2

/-! ## The free-`v` case, discharged here -/

theorem H2_free {v q r t d : ℕ}
    (hq : 2 ≤ q) (qr : q < r) (rt : r < t) (hv : 2 ≤ v) (vt : v < t)
    (aq : a q = r) (ar : a r = q * r) (av : a v = t) (atv : a t = v * t)
    (lt : v * t < q * r) (hd : 0 < d)
    (hqeq : q = d * (t / r.gcd t) ^ 2) (hveq : v = d * (r / r.gcd t) ^ 2)
    (hfree : st (v - 2) v = 0) (hbound : t < v + 3) : False := by
  let g := r.gcd t
  let R := r / g
  let T := t / g
  have hRg : R * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have hTg : T * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, zero_mul] at hRg
      omega
    · exact h
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, zero_mul] at hTg
      omega
    · exact h
  have hRT : R < T := by
    by_contra h
    have hTR : T ≤ R := by omega
    have : T * g ≤ R * g := Nat.mul_le_mul_right g hTR
    rw [hTg, hRg] at this
    omega
  have hqT : q = d * T ^ 2 := by simpa only [T, g] using hqeq
  have hvR : v = d * R ^ 2 := by simpa only [R, g] using hveq
  -- the free choice at `v`
  obtain ⟨u, hu1, _, hpick, _⟩ := choice_free_spec hfree
  have hav : a v = v + u := (choice_eq_a hv).symm.trans hpick
  have htu : t = v + u := av.symm.trans hav
  have hu2 : u ≤ 2 := by omega
  -- `g*T = t = d*R^2 + u`
  have hgt : g * T = d * R ^ 2 + u := by
    rw [mul_comm g T]
    rw [hTg, htu, hvR]
  -- `q < r` at scale `T`
  have hqtr : d * T ^ 2 < g * R := by
    rw [mul_comm g R, hRg, ← hqT]
    exact qr
  have hmul : d * T ^ 2 * T < g * R * T := Nat.mul_lt_mul_of_pos_right hqtr hTpos
  have hrhs : g * R * T = R * (d * R ^ 2 + u) := by
    rw [show g * R * T = R * (g * T) by ring, hgt]
  have hmain : d * T ^ 3 < d * R ^ 3 + u * R := by
    have hl : d * T ^ 2 * T = d * T ^ 3 := by ring
    have hexp : R * (d * R ^ 2 + u) = d * R ^ 3 + u * R := by ring
    rw [hl, hrhs, hexp] at hmul
    exact hmul
  -- lower bound for `d*T^3`
  have hTlb : R + 1 ≤ T := by omega
  have hT3 : R ^ 3 + (3 * R ^ 2 + 3 * R + 1) ≤ T ^ 3 := by
    have hcube : (R + 1) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hTlb 3
    have hexp : (R + 1) ^ 3 = R ^ 3 + (3 * R ^ 2 + 3 * R + 1) := by ring
    rwa [hexp] at hcube
  have hbig : d * R ^ 3 + (3 * R ^ 2 + 3 * R + 1) ≤ d * T ^ 3 := by
    have hmul2 : d * (R ^ 3 + (3 * R ^ 2 + 3 * R + 1)) ≤ d * T ^ 3 :=
      Nat.mul_le_mul_left d hT3
    rw [Nat.mul_add] at hmul2
    have hone : (3 * R ^ 2 + 3 * R + 1) ≤ d * (3 * R ^ 2 + 3 * R + 1) :=
      Nat.le_mul_of_pos_left _ hd
    omega
  have huR : u * R ≤ 3 * R ^ 2 + 3 * R + 1 := by
    have h1 : u * R ≤ 2 * R := Nat.mul_le_mul_right R hu2
    have hR1 : 1 ≤ R := hR
    have hRR : R ≤ R * R := by
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * R := Nat.mul_le_mul_left R hR1
    nlinarith
  omega

/-- Free-`v` case in the conclusion form of `H2`. -/
theorem H2_free_ne {v q r t d : ℕ}
    (hq : 2 ≤ q) (qr : q < r) (rt : r < t) (hv : 2 ≤ v) (vt : v < t)
    (aq : a q = r) (ar : a r = q * r) (av : a v = t) (atv : a t = v * t)
    (lt : v * t < q * r) (hd : 0 < d)
    (hqeq : q = d * (t / r.gcd t) ^ 2)
    (hbound : st (v - 2) v = 0 → a v < v + 3)
    (hfree : st (v - 2) v = 0) :
    v ≠ d * (r / r.gcd t) ^ 2 := by
  intro hveq
  exact H2_free hq qr rt hv vt aq ar av atv lt hd hqeq hveq hfree
    (show t < v + 3 by rw [← av]; exact hbound hfree)

/-- Assembly. -/
theorem main : H1 → H2 → OMA.R_oeis_a381464_R2.H2 := by
  intro h1 h2 v q r t d hq qr rt hv vt aq ar av atv cross hd hqeq hbound
  by_cases hfv : st (v - 2) v = 0
  · exact H2_free_ne hq qr rt hv vt aq ar av atv cross hd hqeq hbound hfv
  · by_cases hfq : st (q - 2) q = 0
    · exact h1 v q r t d hq qr rt hv vt aq ar av atv cross hd hqeq hbound hfv hfq
    · exact h2 v q r t d hq qr rt hv vt aq ar av atv cross hd hqeq hbound hfv hfq

end OMA.R_oeis_a381464_R2_H2_R1
