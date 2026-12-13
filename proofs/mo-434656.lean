import OMAStatements.S_mo_434656
import Mathlib

open Polynomial

private lemma fold_congr {P Q D : ℂ[X]} (h : D.Monic) :
    P %ₘ D = Q %ₘ D ↔ D ∣ P - Q := by
  rw [← modByMonic_eq_zero_iff_dvd h, sub_modByMonic, sub_eq_zero]

private lemma fold_coprime (n : ℕ) (s : ℂ) (hs : s ≠ 0) :
    IsCoprime (X ^ n + C s) (X ^ n - C s) := by
  refine ⟨C ((2*s)⁻¹), -C ((2*s)⁻¹), ?_⟩
  calc
    _ = C ((2*s)⁻¹) * (C s + C s) := by ring
    _ = C ((2*s)⁻¹ * (2*s)) := by rw [two_mul, map_mul, map_add]
    _ = 1 := by grind

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h₁ h₂
  apply (fold_congr (monic_X_pow_sub_C _ (by omega))).2
  have h := (fold_coprime n s hs).mul_dvd ((fold_congr (monic_X_pow_add_C s hn.ne')).1 h₁) ((fold_congr (monic_X_pow_sub_C s hn.ne')).1 h₂)
  convert h using 1 <;> rw [two_mul, pow_add, map_pow] <;> ring
