import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Rationality, functional equation, and Euler product of the zeta function of a curve

Source: https://mathoverflow.net/questions/138007 (CC BY-SA 3.0).

Classical divisor-class proof (F. K. Schmidt, 1931; Weil, 1948) of the first two parts of the
Weil conjectures for a smooth projective curve of genus `g` over `𝔽_q` with class number `h`:
1. From Riemann-Roch for divisor classes of each degree, the effective-divisor zeta series
   `Z(T) = ∑ A_n T^n` satisfies `(1 - T)(1 - qT) Z(T) = P(T)` for a polynomial `P ∈ ℤ[T]` of
   degree `2g` with `P(0) = 1`, `P(1) = h`, leading coefficient `q^g`, and functional equation
   `q^m P_{2g - m} = q^g P_m` (i.e. `q^g T^{2g} P(1 / (qT)) = P(T)`).
2. For any closed-point counts `c d` by degree `d ≥ 1`, the truncated Euler product
   `∏_{d=1}^{M} (1 - T^d)^{-c_d}` satisfies the logarithmic-derivative identity
   `T Z'(T) = Z(T) ∑_{k ≥ 1} N_k T^k` up to degree `M`, where `N_k = ∑_{d ∣ k} d c_d`.
-/

namespace OMA.S_mo_138007

/-- Number of effective divisors of degree `n` on a curve over `𝔽_q` with `h` divisor classes
in each degree and Riemann-Roch dimensions `dimL n c`. Each class `c` contributes
`(q ^ (dimL n c) - 1) / (q - 1) = ∑_{j < dimL n c} q^j` effective divisors. -/
def effDivCount (q h : ℕ) (dimL : ℕ → Fin h → ℕ) (n : ℕ) : ℕ :=
  ∑ c : Fin h, ∑ j ∈ Finset.range (dimL n c), q ^ j

/-- The formal zeta series `Z(T) = ∑_{n ≥ 0} A_n T^n ∈ ℤ[[T]]` counting effective divisors
by degree. -/
noncomputable def zetaSeries (q h : ℕ) (dimL : ℕ → Fin h → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (effDivCount q h dimL n : ℤ)

/-- Local Euler factor `(1 - T^d)⁻¹ = ∑_{k ≥ 0} T^{d k} ∈ ℤ[[T]]` for a closed point of
degree `d ≥ 1`. -/
noncomputable def eulerFactor (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

/-- Truncated Euler product `∏_{d = 1}^{M} (1 - T^d)^{-c_d} ∈ ℤ[[T]]` for closed-point
counts `c d`. -/
noncomputable def eulerProduct (c : ℕ → ℕ) (M : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Finset.Icc 1 M, eulerFactor d ^ c d

/-- Number of `𝔽_{q^m}`-rational points `N_m = ∑_{d ∣ m} d c_d` reconstructed from the
closed-point counts `c d`. -/
def pointCount (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 m, if d ∣ m then d * c d else 0

theorem main :
    (∀ (q g h : ℕ) (dimL : ℕ → Fin h → ℕ),
      2 ≤ q → 1 ≤ h →
      (∃ c0 : Fin h, dimL 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → dimL 0 c = 0) →
      (∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g) →
      (∀ n : ℕ, n + 2 ≤ 2 * g →
        ∃ dual : Fin h ≃ Fin h,
          ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1) →
      ∃ P : Polynomial ℤ,
        (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
            zetaSeries q h dimL = (P : PowerSeries ℤ) ∧
        P.natDegree = 2 * g ∧
        P.coeff 0 = 1 ∧
        P.coeff (2 * g) = (q : ℤ) ^ g ∧
        P.eval 1 = (h : ℤ) ∧
        ∀ m : ℕ, m ≤ 2 * g →
          (q : ℤ) ^ m * P.coeff (2 * g - m) = (q : ℤ) ^ g * P.coeff m) ∧
    (∀ (c : ℕ → ℕ) (M m : ℕ), m ≤ M →
      PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℤ (eulerProduct c M)) =
      PowerSeries.coeff m
        (eulerProduct c M * PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ))) := by
  sorry

end OMA.S_mo_138007
