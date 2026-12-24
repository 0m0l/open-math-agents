import Mathlib

open scoped Real
open Complex Matrix

namespace OMA.S_mo_111132

/-- Canonical parameterization of symmetric `g × g` complex matrices by their
upper-triangular entries. -/
def symmOfUpper {g : ℕ} (u : {p : Fin g × Fin g // p.1 ≤ p.2} → ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  fun i j => if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩

/-- The Siegel upper half-space `ℍ_g` of symmetric `g × g` complex matrices with
positive definite imaginary part. -/
def SiegelUpperHalfSpace (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

/-- The standard symplectic form `J_g = [[0, I_g], [-I_g, 0]]` of rank `2 g`. -/
def symplecticJ (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The full Siegel modular group `Γ_g = Sp_{2g}(ℤ)`. -/
def SiegelModularGroup (g : ℕ) : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  {M | M.transpose * symplecticJ g * M = symplecticJ g}

/-- The automorphy matrix `C Z + D` for `M = [[A, B], [C, D]] ∈ Γ_g` and `Z ∈ ℍ_g`. -/
noncomputable def siegelAut {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  M.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * Z + M.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

/-- The fractional-linear action `M · Z = (A Z + B) (C Z + D)⁻¹` of `Γ_g` on `ℍ_g`. -/
noncomputable def siegelAct {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (M.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * Z + M.toBlocks₁₂.map (Int.cast : ℤ → ℂ)) *
    (siegelAut M Z)⁻¹

/-- The set of even symmetric positive semidefinite `g × g` integer matrices. -/
def EvenPosSemidef (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℤ) :=
  {T | T.IsSymm ∧ (∀ i : Fin g, Even (T i i)) ∧ (T.map (Int.cast : ℤ → ℝ)).PosSemidef}

/-- A holomorphic Siegel modular form of genus `g` and weight `k` for `Γ_g` with
Fourier expansion `f(Z) = ∑_T a(T) exp(i π tr(T Z))` over `EvenPosSemidef g`. -/
def IsSiegelModularForm (g k : ℕ) (f : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (a : EvenPosSemidef g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun u => f (symmOfUpper u))
      {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} ∧
    (∀ M ∈ SiegelModularGroup g, ∀ Z ∈ SiegelUpperHalfSpace g,
      f (siegelAct M Z) = (siegelAut M Z).det ^ k * f Z) ∧
    (∀ Z ∈ SiegelUpperHalfSpace g,
      HasSum (fun T : EvenPosSemidef g =>
        a T * Complex.exp (Complex.I * (Real.pi : ℂ) *
          (T.1.map (Int.cast : ℤ → ℂ) * Z).trace)) (f Z))

/-- The vanishing order `v(f) = (1/2) min_{x ∈ ℤ^g \ {0}} {xᵀ T x | a(T) ≠ 0}` of a
Siegel modular form with Fourier coefficients `a`. -/
noncomputable def vanishingOrder {g : ℕ} (a : EvenPosSemidef g → ℂ) : ℚ :=
  (1 / 2 : ℚ) *
    ((sInf {n : ℕ | ∃ T : EvenPosSemidef g, a T ≠ 0 ∧
      ∃ x : Fin g → ℤ, x ≠ 0 ∧ dotProduct x (T.1.mulVec x) = (n : ℤ)} : ℕ) : ℚ)

/-- A Siegel modular cusp form of genus `g` and weight `k`: a nonzero Siegel modular form
with strictly positive vanishing order `v(f) > 0`. -/
def IsSiegelCuspForm (g k : ℕ) (f : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (a : EvenPosSemidef g → ℂ) : Prop :=
  IsSiegelModularForm g k f a ∧ (∃ T : EvenPosSemidef g, a T ≠ 0) ∧ 0 < vanishingOrder a

/-- The slope `sl(f) = k / v(f)` of a Siegel modular cusp form of weight `k`. -/
noncomputable def slope {g : ℕ} (k : ℕ) (a : EvenPosSemidef g → ℂ) : ℚ :=
  (k : ℚ) / vanishingOrder a

/-- For every fixed genus `g ≥ 1`, does there exist `q̄ ∈ ℚ` such that for every rational
number `q > q̄`, there exists a Siegel modular cusp form of genus `g` and positive weight `k`
with slope `q`? -/
theorem main :
    ∀ g : ℕ, 1 ≤ g →
      ∃ qBar : ℚ, ∀ q : ℚ, qBar < q →
        ∃ (k : ℕ) (f : Matrix (Fin g) (Fin g) ℂ → ℂ) (a : EvenPosSemidef g → ℂ),
          0 < k ∧ IsSiegelCuspForm g k f a ∧ slope k a = q := by
  sorry

end OMA.S_mo_111132
