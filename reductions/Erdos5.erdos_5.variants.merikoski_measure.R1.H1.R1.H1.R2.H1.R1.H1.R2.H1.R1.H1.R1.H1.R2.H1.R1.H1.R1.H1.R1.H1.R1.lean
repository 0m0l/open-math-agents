import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the Landau bound for the log derivative of a nonprincipal
L-function to primitive characters.
H1: the Landau bound for primitive nonprincipal characters (Hadamard product
and functional equation; Davenport, Chapter 16).
H2: the elementary Euler factor comparison: if a character of level d' is
lifted to level d, the log derivatives of the two L-functions differ by at
most log d on the half plane Re s > 1. The finitely many Euler factors
1 - ψ(p) p^(-s) for p dividing d each have log derivative of size at most
log p / (p - 1) ≤ log p there.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound for primitive nonprincipal characters.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Euler factor comparison under change of level.
def H2 : Prop :=
  ∀ (d' d : ℕ) [NeZero d'] [NeZero d] (hdd : d' ∣ d) (ψ : DirichletCharacter ℂ d'),
    ∀ σ t : ℝ, 1 < σ →
      ‖logDeriv (DirichletCharacter.changeLevel hdd ψ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) -
        logDeriv ψ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Real.log d

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C, hC, h1⟩ h2
  refine ⟨C + 1, by linarith, ?_⟩
  intro d _ hd χ hχ σ t hσ hσ2
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hc1' : χ.conductor ≠ 1 := fun h =>
    hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
  have hc1 : 1 < χ.conductor := by omega
  have hcle : χ.conductor ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hP := h1 χ.conductor hc1 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    σ t hσ hσ2
  have hD := h2 χ.conductor d χ.conductor_dvd_level χ.primitiveCharacter σ t hσ
  rw [χ.changeLevel_primitiveCharacter] at hD
  set a := logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)
  set b := logDeriv χ.primitiveCharacter.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hre : -a.re ≤ -b.re + ‖a - b‖ := by
    have h := Complex.re_le_norm (b - a)
    rw [Complex.sub_re, norm_sub_rev] at h
    linarith
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ht : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hcR : (χ.conductor : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcle
  have hc1R : (1 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast hc1
  have hlog1 : Real.log ((χ.conductor : ℝ) * (|t| + 2)) ≤ Real.log ((d : ℝ) * (|t| + 2)) :=
    Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_right hcR (by linarith))
  have hlog2 : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) * (|t| + 2)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog3 : Real.log ((χ.conductor : ℝ) * (|t| + 2)) ≤ Real.log ((d : ℝ) * (|t| + 2)) :=
    hlog1
  have hCm : C * Real.log ((χ.conductor : ℝ) * (|t| + 2)) ≤ C * Real.log ((d : ℝ) * (|t| + 2)) :=
    mul_le_mul_of_nonneg_left hlog3 hC.le
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
