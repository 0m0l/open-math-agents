import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the contour shift (Davenport, Multiplicative Number Theory, ch. 19).
Let J(y, T) be the Perron line integral on Re s = c = 1 + 1 / log y and V(y, T) the
same integral on the pole-free line Re s = -1/2.
- H1: rectangle contour shift from Re s = c to Re s = -1/2: J + (sum of y^rho / rho over
  the zeros up to height T) - V is bounded by the error plus the low-zero sum. This
  part contains the residue at s = 0 and the two horizontal integrals.
- H2: left-line bound: |V| <= A sqrt(y) (log dy)^2. On Re s = -1/2 the functional
  equation gives |L'/L| << log(d(|t| + 2)) and |y^s / s| <= 2 / sqrt(y).
The main proof is the triangle inequality.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Contour shift of the Perron integral to the line Re s = -1/2.
def H1 : Prop :=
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
              (((1 + 1 / log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
            (((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
            -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            A * (y * (log ((d : ℝ) * y)) ^ 2 / T +
              y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2) +
            ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum

-- The Perron integral on the line Re s = -1/2 is small.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
            -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          A * (y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2)

lemma glue (J Sz V : ℂ) (E₁ E₂ F A₁ A₂ : ℝ) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hA₂ : 0 < A₂) (h1 : ‖J + Sz - V‖ ≤ A₁ * (E₁ + E₂) + F)
    (h2 : ‖V‖ ≤ A₂ * E₂) : ‖J + Sz‖ ≤ (A₁ + A₂) * (E₁ + E₂) + F := by
  have htri : ‖J + Sz‖ ≤ ‖J + Sz - V‖ + ‖V‖ := by
    calc ‖J + Sz‖ = ‖(J + Sz - V) + V‖ := by rw [sub_add_cancel]
      _ ≤ ‖J + Sz - V‖ + ‖V‖ := norm_add_le _ _
  have h3 : A₂ * E₂ ≤ A₂ * (E₁ + E₂) := mul_le_mul_of_nonneg_left (by linarith) hA₂.le
  have h4 : A₁ * (E₁ + E₂) + F + A₂ * (E₁ + E₂) = (A₁ + A₂) * (E₁ + E₂) + F := by ring
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A₁, hA₁, hS⟩ ⟨A₂, hA₂, hV⟩
  refine ⟨A₁ + A₂, by positivity, ?_⟩
  intro d hNZ hd χ hprim hreal y hy T hT2 hTy
  obtain ⟨Z, hZ, hcnt, hSb⟩ := hS d hd χ hprim hreal y hy T hT2 hTy
  refine ⟨Z, hZ, hcnt, ?_⟩
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hE₁ : 0 ≤ y * (log ((d : ℝ) * y)) ^ 2 / T := by positivity
  have hE₂ : 0 ≤ y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2 := by positivity
  exact glue _ _ _ _ _ _ _ _ hE₁ hE₂ hA₂ hSb (hV d hd χ hprim hreal y hy T hT2 hTy)

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
