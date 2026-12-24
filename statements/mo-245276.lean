import Mathlib

/-!
# Asymptotic formula for the 2-torsion subgroup of class groups of real quadratic orders

Source: https://mathoverflow.net/questions/245276

For each positive quadratic discriminant `D` (meaning `D > 0`, `D ≡ 0` or `1 (mod 4)`, and `D` is
not a perfect square), let `R_D` be the unique quadratic order of discriminant `D`, let `Cl(R_D)`
be its Picard group (group of equivalence classes of invertible fractional ideals of `R_D`), let
`h₂(D)` be the size of the 2-torsion subgroup of `Cl(R_D)`, and let `ε_D = (u + v √D) / 2` be the
fundamental unit attached to the smallest positive integer solution `(u, v)` of `u² - D v² = ±4`.

The question asks whether there is an asymptotic formula for `∑_{D < x} h₂(D) log ε_D` analogous
to Siegel's formula `∑_{D < x} h(D) log ε_D = (π² / 36) x^{3/2} + O(x)`.

Formalization notes:
* We construct `R_D` concretely as `ℤ[ω_D] ⊂ ℝ`, where `ω_D = ((D % 2) + √D) / 2`, and define
  `Cl(R_D)` as the quotient of the group of invertible fractional ideals of `R_D` in
  `FractionRing R_D` by the subgroup of principal invertible fractional ideals.
* The post writes `ε_D = u + v√D` for `u² - Dv² = ±4`; we use the standard normalization
  `(u + v√D) / 2`, which differs by a constant factor `2` (an additive `log 2` inside `log ε_D`).
* We state the existence of a polynomial-logarithmic leading asymptotic `c x^α (log x)^β` with
  `c > 0`, avoiding fixing unstated exponents.
-/

namespace OMA.S_mo_245276

open Filter
open scoped BigOperators Topology nonZeroDivisors

noncomputable section

/-- Positive real quadratic discriminants: `D > 0`, `D ≡ 0, 1 (mod 4)`, not a square. -/
def IsQuadDisc (D : ℕ) : Prop :=
  0 < D ∧ (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D

/-- The generator `ω_D = ((D % 2) + √D) / 2` of the quadratic order `R_D` of discriminant `D`. -/
def quadGen (D : ℕ) : ℝ :=
  (((D % 2 : ℕ) : ℝ) + Real.sqrt (D : ℝ)) / 2

/-- The unique quadratic order `R_D = ℤ[ω_D]` of discriminant `D` embedded in `ℝ`. -/
def quadOrder (D : ℕ) : Subring ℝ :=
  (Algebra.adjoin ℤ ({quadGen D} : Set ℝ)).toSubring

/-- The group of invertible fractional ideals of `R_D` inside `FractionRing R_D`. -/
abbrev InvFracIdeal (D : ℕ) :=
  (FractionalIdeal (quadOrder D)⁰ (FractionRing (quadOrder D)))ˣ

/-- The homomorphism sending a nonzero element of `FractionRing R_D` to its principal
invertible fractional ideal. -/
def principalFracIdealHom (D : ℕ) :
    (FractionRing (quadOrder D))ˣ →* InvFracIdeal D where
  toFun x :=
    { val := FractionalIdeal.spanSingleton (quadOrder D)⁰ (x : FractionRing (quadOrder D))
      inv := FractionalIdeal.spanSingleton (quadOrder D)⁰ (↑x⁻¹ : FractionRing (quadOrder D))
      val_inv := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv,
          FractionalIdeal.spanSingleton_one]
      inv_val := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.inv_mul,
          FractionalIdeal.spanSingleton_one] }
  map_one' := by
    ext1
    simp [FractionalIdeal.spanSingleton_one]
  map_mul' x y := by
    ext1
    simp [FractionalIdeal.spanSingleton_mul_spanSingleton]

/-- The Picard (ideal class) group `Cl(R_D)` of the quadratic order `R_D`. -/
abbrev OrderPicardGroup (D : ℕ) :=
  InvFracIdeal D ⧸ (principalFracIdealHom D).range

/-- Size `h₂(D)` of the 2-torsion subgroup of `Cl(R_D)`. -/
def h2 (D : ℕ) : ℕ :=
  Nat.card {c : OrderPicardGroup D // c ^ 2 = 1}

/-- The fundamental unit `ε_D = (u + v√D) / 2` from the smallest positive solution `(u, v)`
of `u² - D v² = ±4`. -/
def eps (D : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨ (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4) ∧
    t = ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2}

/-- Weighted sum `∑_{1 ≤ D < x, D quadratic discriminant} h₂(D) log ε_D`. -/
def weightedH2Sum (x : ℕ) : ℝ := by
  classical
  exact ∑ D ∈ (Finset.Ico 1 x).filter (fun D => IsQuadDisc D), (h2 D : ℝ) * Real.log (eps D)

theorem main :
    ∃ c α β : ℝ, 0 < c ∧
      Tendsto
        (fun x : ℕ => weightedH2Sum x / ((x : ℝ) ^ α * (Real.log (x : ℝ)) ^ β))
        atTop (𝓝 c) := by
  sorry

end

end OMA.S_mo_245276
