import OMAReductions.R_oeis_a282561_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

-- Divide the slope a/w by its gcd. Coprimality then forces the
-- reduced numerator to divide that gcd, giving a common scale.
private lemma square_rays (a b w : ℕ) (h : a*b = w^2) :
    ∃ r s g : ℕ, a = g*r^2 ∧ b = g*s^2 ∧ w = g*r*s := by
  by_cases ha : a = 0
  · subst a
    have hw : w = 0 := by simpa using h.symm
    exact ⟨0, 1, b, by simp [hw]⟩
  let d := Nat.gcd a w
  let r := a/d
  let s := w/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left w (Nat.pos_of_ne_zero ha)
  have hr : a = d*r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a w)).symm
  have hs : w = d*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a w)).symm
  have hc : r.Coprime s := Nat.coprime_div_gcd_div_gcd hd
  have hrp : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hr0
    exact ha (by rw [hr, hr0, mul_zero])
  have he : r*b = d*s^2 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← mul_assoc, ← hr, h, hs]
    ring
  obtain ⟨g, hg⟩ : r ∣ d :=
    (hc.pow_right 2).dvd_of_dvd_mul_right ⟨b, he.symm⟩
  refine ⟨r, s, g, ?_, ?_, ?_⟩
  · rw [hr, hg]
    ring
  · apply Nat.eq_of_mul_eq_mul_left hrp
    rw [he, hg, mul_assoc]
  · rw [hs, hg, mul_comm r g]

private theorem rays (u v w : ℕ) :
    u*v = 8190*w^2 ↔ ∃ A B r s g : ℕ, A*B = 8190 ∧ u = g*A*r^2 ∧ v = g*B*s^2 ∧ w = g*r*s := by
  constructor
  · intro h
    obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hAB⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (show 8190 ∣ u*v from ⟨w^2, h⟩)
    have hab : a*b = w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 8190 by decide)
      rw [← h, ha, hb, hAB]
      ring
    obtain ⟨r, s, g, hr, hs, hw⟩ := square_rays a b w hab
    refine ⟨A, B, r, s, g, hAB.symm, ?_, ?_, hw⟩
    · rw [ha, hr]
      ring
    · rw [hb, hs]
      ring
  · rintro ⟨A, B, r, s, g, hAB, rfl, rfl, rfl⟩
    rw [← hAB]
    ring

theorem OMA.solution : OMA.R_oeis_a282561_R1_H1_R1.H3 :=
  rays
