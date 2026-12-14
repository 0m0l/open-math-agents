import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1
import Mathlib

/-! Interpolate integer counts on power scales to a lower growth exponent. -/

namespace PowerScale
open Filter

theorem interpolate (F : ℕ → ℕ) (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 20)
    (mono : Monotone F)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ᶠ t : ℕ in atTop, t^(a*m-1) ≤ F (27*t^(24*m))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, (H:ℝ)^((a:ℝ)/24-ε) ≤ F H := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have he := (div_lt_iff₀ hε).mp hm
  have hm1 : 1 ≤ m := by
    by_contra! h
    rw [show m=0 by omega,Nat.cast_zero,zero_mul] at he
    linarith
  let d := 24*m
  let b := max 0 ((a:ℝ)/24-ε)
  have hd : 0 < d := by unfold d; omega
  have hb' : (d:ℝ)*b + b ≤ ((a*m-1 : ℕ):ℝ) := by
    have hl := Nat.mul_pos ha hm1
    have hu : (a:ℝ) ≤ 20 := by exact_mod_cast hb
    unfold b d
    rcases le_total ((a:ℝ)/24-ε) 0 with hlo|hhi
    · rw [max_eq_left hlo,mul_zero,zero_add]; positivity
    · rw [max_eq_right hhi,Nat.cast_sub (show 1 ≤ a*m from hl)]
      push_cast
      nlinarith
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h m hm1)
  let N := T+27*2^d+1
  filter_upwards [eventually_ge_atTop (27*N^d)] with H hH
  have hex : ∃ t : ℕ, H < 27*(t+1)^d := by
    refine ⟨H,?_⟩
    have := Nat.le_self_pow hd.ne' (H+1)
    omega
  let t := Nat.find hex
  have hi : H < 27*(t+1)^d := Nat.find_spec hex
  have hnt : N ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ N from h) d
    omega
  have ht : 1 ≤ t := by unfold N at hnt; omega
  have hl : 27*t^d ≤ H := by
    have hh := Nat.find_min hex (m := t-1) (show t-1 < t by omega)
    rw [Nat.sub_add_cancel ht] at hh
    exact le_of_not_gt hh
  have hu : H ≤ t^(d+1) := by
    calc
      _ ≤ 27*(2*t)^d := hi.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
      _ = 27*2^d*t^d := by rw [mul_pow,mul_assoc]
      _ ≤ t*t^d := Nat.mul_le_mul_right _ (by unfold N at hnt; omega)
      _ = _ := (pow_succ' ..).symm
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hH' : (1:ℝ) ≤ H := by
    have hpos : 0 < t^d := pow_pos ht _
    exact_mod_cast (show 1 ≤ H by omega)
  calc
    _ ≤ (H:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hH' (le_max_right ..)
    _ ≤ ((t:ℝ)^(d+1))^b := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (le_max_left ..)
    _ = (t:ℝ)^(((d+1:ℕ):ℝ)*b) := (Real.rpow_natCast_mul (by positivity) _ _).symm
    _ ≤ (t:ℝ)^((a*m-1:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht' (by push_cast; linarith)
    _ = (t:ℝ)^(a*m-1) := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast (hT t (by unfold N at hnt; omega)).trans (mono hl)

end PowerScale

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1.H2 := PowerScale.interpolate
