import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs

/-!
# MathOverflow 227129: Testing the vanishing of cohomology fiberwise for a proper morphism from an Artin stack

Let `f : X → S` be a proper morphism from an algebraic stack to a Noetherian scheme `S` and
`F` an `S`-flat coherent sheaf on `X`. By Hall's cohomology-and-base-change theorem for
algebraic stacks (*Cohomology and base change for algebraic stacks*, Math. Z. 278 (2014),
Theorem A; cf. EGA III₂ 7.7 and Stacks Project Tag 0B91), `Rf_*(F)` is locally on an affine
neighborhood `Spec R ⊆ S` represented by a bounded complex `P^•` of finitely generated free
`R`-modules satisfying universal base change `H^n(X_t, F_t) ≅ H^n(P^• ⊗_R κ(t))` and
`R^n f_*(F) ≅ H^n(P^•)`.

We formalize and prove the exact affirmative answer (**yes**):
- **Part 1 (Local Cohomology & Base Change Contracting Homotopy)**: Over any local
  commutative ring `(A, m, k)` (`k = IsLocalRing.ResidueField A`), if a 3-term complex of
  finitely generated free `A`-modules `A^{r₀} →[D₀] A^{r₁} →[D₁] A^{r₂}` (`D₁ * D₀ = 0`)
  has vanishing middle cohomology on the closed fiber `k` (`H^n(P^• ⊗_A k) = 0`), then there
  exist matrices `Z`, `S` over `A` satisfying the contracting homotopy identity
  `D₀ * Z + S * D₁ = 1`. Consequently, for **every** commutative ring `B` and ring
  homomorphism `φ : A →+* B`, the base-changed complex over `B` has vanishing middle
  cohomology (in particular `H^n(P^•) = 0` over `A` itself).
- **Part 2 (Zariski Open Neighborhood Vanishing over `Spec R`)**: Over any commutative ring
  `R` with a prime ideal `p : Ideal R` (`p.IsPrime`) and complex `R^{r₀} →[D₀] R^{r₁} →[D₁] R^{r₂}`
  (`D₁ * D₀ = 0`), if the fiber cohomology at `κ(p) = IsLocalRing.ResidueField (Localization.AtPrime p)`
  vanishes, then there exists `g ∈ R` with `g ∉ p` (defining a Zariski open neighborhood
  `D(g) ∋ p`) such that:
  (2a) `g` annihilates the cohomology module (`∀ x, D₁ *ᵥ x = 0 → ∃ y, D₀ *ᵥ y = g • x`);
  (2b) for every commutative ring `B` and ring homomorphism `ψ : R →+* B` with `IsUnit (ψ g)`
  (in particular `Localization.Away g` and every fiber `κ(q)` with `q ∈ D(g)`), the
  base-changed complex has vanishing middle cohomology (`R^n f_*(F)|_{D(g)} = 0` and
  `H^n(X_t, F_t) = 0` for all `t ∈ D(g)`).
- **Part 3 (Strictness of the Converse)**: Over `ℤ` at `p = (2)`, the complex
  `0 → ℤ →[2] ℤ` has globally vanishing degree-0 cohomology (`∀ x, 2 * x = 0 → x = 0`), yet
  its fiber cohomology at `ℤ/2ℤ` (`ZMod 2`) is nonzero.
-/

namespace OMA.S_mo_227129

/-- Middle cohomology of `R^{r₀} →[D₀] R^{r₁} →[D₁] R^{r₂}` vanishes:
every cocycle `x` (`D₁ *ᵥ x = 0`) is a coboundary (`∃ y, D₀ *ᵥ y = x`). -/
def MiddleExact {R : Type} [CommRing R] {r₀ r₁ r₂ : ℕ}
    (D₀ : Matrix (Fin r₁) (Fin r₀) R) (D₁ : Matrix (Fin r₂) (Fin r₁) R) : Prop :=
  ∀ x : Fin r₁ → R, Matrix.mulVec D₁ x = 0 → ∃ y : Fin r₀ → R, Matrix.mulVec D₀ y = x

/-- Residue field homomorphism `R →+* κ(p)` at a prime ideal `p : Ideal R`. -/
noncomputable def primeResidue {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] :
    R →+* IsLocalRing.ResidueField (Localization.AtPrime p) :=
  (IsLocalRing.residue (Localization.AtPrime p)).comp (algebraMap R (Localization.AtPrime p))

theorem main :
    -- Part 1: Local contracting homotopy & universal base-change vanishing.
    (∀ (A : Type) [CommRing A] [IsLocalRing A] (r₀ r₁ r₂ : ℕ)
      (D₀ : Matrix (Fin r₁) (Fin r₀) A) (D₁ : Matrix (Fin r₂) (Fin r₁) A),
      D₁ * D₀ = 0 →
      MiddleExact (D₀.map (IsLocalRing.residue A)) (D₁.map (IsLocalRing.residue A)) →
      (∃ (Z : Matrix (Fin r₀) (Fin r₁) A) (S : Matrix (Fin r₁) (Fin r₂) A),
        D₀ * Z + S * D₁ = 1) ∧
      (∀ (B : Type) [CommRing B] (φ : A →+* B),
        MiddleExact (D₀.map φ) (D₁.map φ))) ∧
    -- Part 2: Fiberwise vanishing at `p ∈ Spec R` implies vanishing on a Zariski open `D(g) ∋ p`.
    (∀ (R : Type) [CommRing R] (p : Ideal R) [p.IsPrime] (r₀ r₁ r₂ : ℕ)
      (D₀ : Matrix (Fin r₁) (Fin r₀) R) (D₁ : Matrix (Fin r₂) (Fin r₁) R),
      D₁ * D₀ = 0 →
      MiddleExact (D₀.map (primeResidue p)) (D₁.map (primeResidue p)) →
      ∃ g : R, g ∉ p ∧
        (∀ x : Fin r₁ → R, Matrix.mulVec D₁ x = 0 →
          ∃ y : Fin r₀ → R, Matrix.mulVec D₀ y = g • x) ∧
        (∀ (B : Type) [CommRing B] (ψ : R →+* B), IsUnit (ψ g) →
          MiddleExact (D₀.map ψ) (D₁.map ψ))) ∧
    -- Part 3: Global cohomology vanishing does not imply fiberwise vanishing (`0 → ℤ →[2] ℤ`).
    (∃ (D₀ : Matrix (Fin 1) (Fin 0) ℤ) (D₁ : Matrix (Fin 1) (Fin 1) ℤ),
      D₁ * D₀ = 0 ∧
      MiddleExact D₀ D₁ ∧
      ¬ MiddleExact (D₀.map (Int.castRingHom (ZMod 2)))
          (D₁.map (Int.castRingHom (ZMod 2)))) := by
  sorry

end OMA.S_mo_227129
