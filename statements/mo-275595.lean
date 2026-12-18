import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Plancherel Expansion for Spin(n-1, 1)

MathOverflow 275595 asks for the explicit Plancherel measure for the unitary principal series
representations of Spin(n-1, 1), generalizing the known cases Spin(2, 1) ≅ SL(2, ℝ) and
Spin(3, 1) ≅ SL(2, ℂ), and specifically requesting the general formula as well as Spin(5, 1)
and Spin(7, 1).

By Harish-Chandra (1966), Hirai (1966), and Miatello (1979), the unitary principal series of
G = Spin(n-1, 1) are parametrized by a continuous spectral parameter t > 0 and the highest
weight a of an irreducible unitary representation φ of the compact subgroup M:
- For G = Spin(2m, 1) (m ≥ 1), M = Spin(2m-1) has root system B_{m-1} with half-sum of
  positive roots ρ_i = m - 1 - i - 1/2 (0 ≤ i < m-1). The Plancherel density has a tanh(π t)
  factor for integral weights and a coth(π t) = (tanh(π t))⁻¹ factor for half-integral
  (spinor) weights.
- For G = Spin(2m-1, 1) (m ≥ 2), M = Spin(2m-2) has root system D_{m-1} with half-sum of
  positive roots ρ_i = m - 2 - i (0 ≤ i < m-1). There are no discrete series, and the
  Plancherel density is a pure even polynomial in t.
-/

namespace OMA.S_mo_275595

/-- Half-sum of positive roots ρ of M = Spin(2m-1) (type B_{m-1}) in 0-indexed coordinates. -/
noncomputable def rhoB (m : ℕ) (i : Fin (m - 1)) : ℝ :=
  ((m - 1 - i.1 : ℕ) : ℝ) - 1 / 2

/-- Half-sum of positive roots ρ of M = Spin(2m-2) (type D_{m-1}) in 0-indexed coordinates. -/
noncomputable def rhoD (m : ℕ) (i : Fin (m - 1)) : ℝ :=
  ((m - 2 - i.1 : ℕ) : ℝ)

/-- Weyl dimension formula for M = Spin(2m-1) (type B_{m-1}) at highest weight a. -/
noncomputable def weylDimB (m : ℕ) (a : Fin (m - 1) → ℝ) : ℝ :=
  (∏ i : Fin (m - 1), (a i + rhoB m i) / rhoB m i) *
    ∏ i : Fin (m - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i < j),
      ((a i + rhoB m i) ^ 2 - (a j + rhoB m j) ^ 2) /
        ((rhoB m i) ^ 2 - (rhoB m j) ^ 2)

/-- Weyl dimension formula for M = Spin(2m-2) (type D_{m-1}) at highest weight a. -/
noncomputable def weylDimD (m : ℕ) (a : Fin (m - 1) → ℝ) : ℝ :=
  ∏ i : Fin (m - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i < j),
    ((a i + rhoD m i) ^ 2 - (a j + rhoD m j) ^ 2) /
      ((rhoD m i) ^ 2 - (rhoD m j) ^ 2)

/-- Dominance condition a_0 ≥ a_1 ≥ ⋯ ≥ a_{m-2} ≥ 0 for M = Spin(2m-1) (type B_{m-1}). -/
def IsDominantB (m : ℕ) (a : Fin (m - 1) → ℝ) : Prop :=
  (∀ i : Fin (m - 1), 0 ≤ a i) ∧ (∀ i j : Fin (m - 1), i < j → a j ≤ a i)

/-- Dominance condition a_0 ≥ a_1 ≥ ⋯ ≥ a_{m-3} ≥ |a_{m-2}| for M = Spin(2m-2) (type D_{m-1}). -/
def IsDominantD (m : ℕ) (a : Fin (m - 1) → ℝ) : Prop :=
  ∀ i j : Fin (m - 1), i < j → |a j| ≤ a i

/-- Plancherel density dν_φ(t)/dt for the unitary principal series of Spin(2m, 1) (m ≥ 1),
with isHalfInt = false for integral weights (tanh) and true for spinor weights (coth). -/
noncomputable def plancherelEven (m : ℕ) (isHalfInt : Bool) (a : Fin (m - 1) → ℝ) (t : ℝ) : ℝ :=
  (if isHalfInt then (Real.tanh (Real.pi * t))⁻¹ else Real.tanh (Real.pi * t)) *
    (t * weylDimB m a / (Real.pi ^ m * Real.Gamma (m : ℝ))) *
    ∏ i : Fin (m - 1), (t ^ 2 + (a i + rhoB m i) ^ 2)

/-- Plancherel density dν_φ(t)/dt for the unitary principal series of Spin(2m-1, 1) (m ≥ 2). -/
noncomputable def plancherelOdd (m : ℕ) (a : Fin (m - 1) → ℝ) (t : ℝ) : ℝ :=
  (weylDimD m a / (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2))) *
    ∏ i : Fin (m - 1), (t ^ 2 + (a i + rhoD m i) ^ 2)

/-- Complete characterization of the Plancherel density for Spin(n-1, 1):
1. Harish-Chandra Gamma-ratio identities explaining the polynomial and tanh/coth factors.
2. Exact agreement of plancherelEven and plancherelOdd with the Harish-Chandra Gamma ratios
   at spherical (a = 0) and fundamental spinor (a = 1/2) parameters.
3. Positivity, evenness in t, and Weyl-reflection invariance (a_{m-2} ↦ -a_{m-2}).
4. Explicit closed-form Plancherel densities for Spin(2, 1), Spin(3, 1), Spin(5, 1), Spin(7, 1). -/
theorem main :
    (∀ (m : ℕ) (t : ℝ), 1 ≤ m → t ≠ 0 →
      ‖Complex.Gamma (((m - 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
        ∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2) ∧
      ‖Complex.Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
        t * Real.tanh (Real.pi * t) *
          ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) ∧
      ‖Complex.Gamma ((m : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
        t * (Real.tanh (Real.pi * t))⁻¹ *
          ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2)) ∧
    (∀ (m : ℕ) (t : ℝ), 1 ≤ m → t ≠ 0 →
      plancherelEven m false (fun _ => 0) t =
        ‖Complex.Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          (Real.pi ^ m * Real.Gamma (m : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) ∧
      plancherelEven m true (fun _ => 1 / 2) t =
        weylDimB m (fun _ => 1 / 2) *
          ‖Complex.Gamma ((m : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          (Real.pi ^ m * Real.Gamma (m : ℝ) *
            ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ∧
      plancherelOdd m (fun _ => 0) t =
        ‖Complex.Gamma (((m - 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) *
            ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2)) ∧
    ((∀ (m : ℕ) (a : Fin (m - 1) → ℝ), IsDominantB m a → 0 < weylDimB m a) ∧
     (∀ (m : ℕ) (a : Fin (m - 1) → ℝ), IsDominantD m a → 0 < weylDimD m a) ∧
     (∀ (m : ℕ) (isHalfInt : Bool) (a : Fin (m - 1) → ℝ) (t : ℝ),
       1 ≤ m → IsDominantB m a → 0 < t → 0 < plancherelEven m isHalfInt a t) ∧
     (∀ (m : ℕ) (isHalfInt : Bool) (a : Fin (m - 1) → ℝ) (t : ℝ),
       plancherelEven m isHalfInt a (-t) = plancherelEven m isHalfInt a t) ∧
     (∀ (m : ℕ) (a : Fin (m - 1) → ℝ) (t : ℝ),
       1 ≤ m → IsDominantD m a → 0 < t → 0 < plancherelOdd m a t) ∧
     (∀ (m : ℕ) (a : Fin (m - 1) → ℝ) (t : ℝ),
       plancherelOdd m a (-t) = plancherelOdd m a t) ∧
     (∀ (m : ℕ) (a : Fin (m - 1) → ℝ) (t : ℝ),
       let a' : Fin (m - 1) → ℝ := fun i => if i.1 + 1 = m - 1 then -a i else a i
       weylDimD m a' = weylDimD m a ∧ plancherelOdd m a' t = plancherelOdd m a t)) ∧
    ((∀ (a : Fin 0 → ℝ) (t : ℝ),
       plancherelEven 1 false a t = t * Real.tanh (Real.pi * t) / Real.pi ∧
       plancherelEven 1 true a t = t * (Real.tanh (Real.pi * t))⁻¹ / Real.pi) ∧
     (∀ (a : Fin 1 → ℝ) (t : ℝ),
       plancherelOdd 2 a t = 2 / Real.pi ^ 2 * (t ^ 2 + (a 0) ^ 2)) ∧
     (∀ (a : Fin 2 → ℝ) (t : ℝ),
       plancherelOdd 3 a t =
         4 / (3 * Real.pi ^ 3) * ((a 0 + 1) ^ 2 - (a 1) ^ 2) *
           (t ^ 2 + (a 0 + 1) ^ 2) * (t ^ 2 + (a 1) ^ 2)) ∧
     (∀ (a : Fin 3 → ℝ) (t : ℝ),
       plancherelOdd 4 a t =
         2 / (45 * Real.pi ^ 4) *
           (((a 0 + 2) ^ 2 - (a 1 + 1) ^ 2) *
            ((a 0 + 2) ^ 2 - (a 2) ^ 2) *
            ((a 1 + 1) ^ 2 - (a 2) ^ 2)) *
           (t ^ 2 + (a 0 + 2) ^ 2) * (t ^ 2 + (a 1 + 1) ^ 2) * (t ^ 2 + (a 2) ^ 2))) := by
  sorry

end OMA.S_mo_275595
