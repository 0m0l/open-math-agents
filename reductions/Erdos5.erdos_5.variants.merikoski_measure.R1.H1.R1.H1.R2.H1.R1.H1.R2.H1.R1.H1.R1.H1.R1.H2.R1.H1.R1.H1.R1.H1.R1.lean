import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the truncated explicit formula (Davenport, Multiplicative Number
Theory, ch. 17 and ch. 19) into its two classical steps, with the Perron line
integral J(y, T) = (1 / 2 pi i) * integral over [c - iT, c + iT] of
-(L'/L)(s, chi) y^s / s ds, where c = 1 + 1 / log y:
- H1: truncated Perron formula (ch. 17): the twisted von Mangoldt sum up to y
  differs from J(y, T) by at most A (y (log dy)^2 / T + y^(1/2) (log dy)^2).
- H2: contour shift (ch. 19, needs the Hadamard product of L): J(y, T) plus the
  sum of y^rho / rho over the zeros up to height T is at most the same error plus
  the sum of 1 / |rho| over the low-lying zeros.
The main proof is the triangle inequality.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Truncated Perron formula for the twisted von Mangoldt sum.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ) - (((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
            -(deriv χ.LFunction (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                χ.LFunction (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (y : ℂ) ^ (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          A * (y * (log ((d : ℝ) * y)) ^ 2 / T +
            y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2)

-- Contour shift of the Perron integral past the zeros up to height T.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        ∃ Z : Multiset ℂ,
          (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
          (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
          ‖(((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
            -(deriv χ.LFunction (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                χ.LFunction (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (y : ℂ) ^ (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum‖ ≤
            A * (y * (log ((d : ℝ) * y)) ^ 2 / T +
              y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2) +
            ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum

lemma glue (S J Sz : ℂ) (E F A₁ A₂ : ℝ) (h1 : ‖S - J‖ ≤ A₁ * E)
    (h2 : ‖J + Sz‖ ≤ A₂ * E + F) : ‖S + Sz‖ ≤ (A₁ + A₂) * E + F := by
  have h : S + Sz = (S - J) + (J + Sz) := by ring
  have htri : ‖S + Sz‖ ≤ ‖S - J‖ + ‖J + Sz‖ := h ▸ norm_add_le _ _
  have h3 : A₁ * E + (A₂ * E + F) = (A₁ + A₂) * E + F := by ring
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A₁, hA₁, hP⟩ ⟨A₂, hA₂, hC⟩
  refine ⟨A₁ + A₂, by positivity, ?_⟩
  intro d hNZ hd χ hprim hreal y hy T hT2 hTy
  obtain ⟨Z, hZ, hcnt, hCb⟩ := hC d hd χ hprim hreal y hy T hT2 hTy
  refine ⟨Z, hZ, hcnt, ?_⟩
  exact glue _ _ _ _ _ _ _ (hP d hd χ hprim hreal y hy T hT2 hTy) hCb

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
