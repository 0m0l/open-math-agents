import OMAReductions.R_mo_501888_R1_H2_R3
import Mathlib

open Finset

private lemma positiveRep {n : ℕ} (a U : ℕ) (d : U ∣ 4*n^2)
    (h : 5^a ≡ 1 [MOD U]) (ne : 5^a % (4*n^2) ≠ 1) :
    ∃ x : ℕ, 0 < x ∧ 5^a % (4*n^2) = 1+U*x := by
  have hh := ((Nat.mod_modEq (5^a) (4*n^2)).of_dvd d).trans h
  have h4 := ((Nat.mod_modEq (5^a) (4*n^2)).of_dvd (dvd_mul_right 4 (n^2))).trans
    ((show 5 ≡ 1 [MOD 4] by decide).pow a)
  rw [one_pow] at h4
  change _ % 4 = 1 % 4 at h4
  have ge : 1 ≤ 5^a % (4*n^2) := by omega
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' ge).mp hh.symm
  exact ⟨x,Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hx; omega),by omega⟩

theorem OMA.solution : OMA.R_mo_501888_R1_H2_R3.H2 := by
  intro n hn orbit D U V a b du dv dd ha hb na nb
  obtain ⟨x,hx,ax⟩ := positiveRep a U du ha na
  obtain ⟨y,hy,byy⟩ := positiveRep b V dv hb nb
  have coeff : D ∣ U*V*(x*y) := dvd_mul_of_dvd_left dd _
  have lt : 1+U*x+V*y < D := by
    have := orbit a
    have := orbit b
    unfold D
    omega
  refine ⟨x,y,hx,hy,?_⟩
  unfold D at *
  rw [pow_add,Nat.mul_mod,ax,byy,
    show (1+U*x)*(1+V*y) = 1+U*x+V*y+U*V*(x*y) by ring,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd coeff,add_zero, Nat.mod_mod,Nat.mod_eq_of_lt lt]
