import Mathlib.Logic.Basic

namespace OMA.S_mo_208468

/-- An integral weight in the character lattice `Z^2` of a compact Cartan
    subgroup `T ⊂ U(2) ⊂ Sp_4(R)`. -/
structure Weight where
  w1 : Int
  w2 : Int

/-- Componentwise addition of integral weights. -/
def Weight.add (x y : Weight) : Weight :=
  ⟨x.w1 + y.w1, x.w2 + y.w2⟩

/-- An element of the Weyl group `W(C_2)` of order 8, represented by a
    coordinate swap and independent sign flips on the two coordinates. -/
structure WeylC2 where
  swap : Bool
  s1 : Bool
  s2 : Bool

/-- The standard action of `W(C_2)` on the weight lattice `Z^2`. -/
def WeylC2.act (w : WeylC2) (x : Weight) : Weight :=
  let p1 := match w.swap with | true => x.w2 | false => x.w1
  let p2 := match w.swap with | true => x.w1 | false => x.w2
  ⟨match w.s1 with | true => -p1 | false => p1,
   match w.s2 with | true => -p2 | false => p2⟩

/-- Half-sum of positive roots for `C_2`: `ρ = (2, 1)`. -/
def rho : Weight := ⟨2, 1⟩

/-- The Blattner shift `ρ_n - ρ_c = (3/2, 3/2) - (1/2, -1/2) = (1, 2)`
    for the holomorphic discrete series of `Sp_4(R)`. -/
def rhoNMinusRhoC : Weight := ⟨1, 2⟩

/-- Highest weight condition `μ_1 ≥ μ_2 ≥ 0` for an irreducible
    finite-dimensional algebraic representation `F_μ` of `Sp_4`. -/
def IsDominantAlgebraic (μ : Weight) : Prop :=
  μ.w1 ≥ μ.w2 ∧ μ.w2 ≥ 0

/-- Regularity with respect to the root system `C_2`: not orthogonal to any
    root in `{e_1 ± e_2, 2 e_1, 2 e_2}`. -/
def IsRegularC2 (lam : Weight) : Prop :=
  lam.w1 ≠ lam.w2 ∧ lam.w1 ≠ -lam.w2 ∧ lam.w1 ≠ 0 ∧ lam.w2 ≠ 0

/-- Harish-Chandra parameter for a discrete series representation of `Sp_4(R)`:
    `C_2`-regular and `K`-dominant for `Δ_c^+ = {e_1 - e_2}`. -/
def IsDiscreteSeriesParam (lam : Weight) : Prop :=
  IsRegularC2 lam ∧ lam.w1 > lam.w2

/-- Holomorphic discrete series condition: `lam` lies in the dominant `C_2`
    Weyl chamber `lam_1 > lam_2 > 0`. -/
def IsHolomorphicDS (lam : Weight) : Prop :=
  IsDiscreteSeriesParam lam ∧ lam.w2 > 0

/-- Vogan-Zuckerman cohomological condition with respect to `F_μ`: the
    infinitesimal character of `π_lam` lies in the `W(C_2)`-orbit of `μ + ρ`. -/
def IsCohomological (μ lam : Weight) : Prop :=
  IsDiscreteSeriesParam lam ∧ ∃ w : WeylC2, w.act lam = Weight.add μ rho

/-- The Blattner parameter (minimal `K`-type) `Λ = lam + ρ_n - ρ_c` of a
    holomorphic discrete series representation of `Sp_4(R)`. -/
def blattnerParam (lam : Weight) : Weight :=
  Weight.add lam rhoNMinusRhoC

/-- MathOverflow 208468:
    For `Sp_4(R)` and any irreducible finite-dimensional algebraic
    representation `F_μ` of dominant highest weight `μ = (μ_1, μ_2)`:
    1. There exists a unique Harish-Chandra parameter `lam` that is both
       cohomological for `F_μ` and a holomorphic discrete series representation.
    2. That unique representation has Harish-Chandra parameter `lam = μ + ρ`
       and Blattner parameter (minimal `K`-type) `Λ = (μ_1 + 3, μ_2 + 3)`.
    3. For trivial coefficients `μ = (0, 0)`, the unique representation has
       Harish-Chandra parameter `(2, 1)` and Blattner parameter `(3, 3)`. -/
theorem main :
    (∀ μ : Weight, IsDominantAlgebraic μ →
      ∃ lam : Weight,
        (IsCohomological μ lam ∧ IsHolomorphicDS lam) ∧
        ∀ lam' : Weight, IsCohomological μ lam' ∧ IsHolomorphicDS lam' → lam' = lam) ∧
    (∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam →
      lam = Weight.add μ rho ∧ blattnerParam lam = ⟨μ.w1 + 3, μ.w2 + 3⟩) ∧
    (∀ lam : Weight, IsCohomological ⟨0, 0⟩ lam → IsHolomorphicDS lam →
      lam = ⟨2, 1⟩ ∧ blattnerParam lam = ⟨3, 3⟩) := by
  sorry

end OMA.S_mo_208468
