import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Computability.Primrec.Basic

/-!
# Primitive Recursive and Feasible Presentations for Nonstandard Models of Arithmetic (`mo-315615`)

We formalize the core model-theoretic, algebraic, and computability structure behind
nonstandard models of `PA⁻` and `IOpen` and their primitive recursive / feasible presentations:

1. **Shepherdson's Theorem (Sufficiency of Real-Closed Integer Parts for `IOpen`)**:
   If `K` is an ordered field satisfying the polynomial intermediate value property
   (`HasPolyIVP K`) and `ι : R →+* K` embeds a discretely ordered commutative ring `R`
   as an integer part of `K` (`IsIntegerPart ι`), then `R` satisfies full open induction
   (`SatisfiesIOpen R`) for all quantifier-free formulas in `(0, 1, +, ·, <)`.
2. **Shepherdson's Necessity Criteria (`IOpen` Forces Euclidean Division and Sign-Change Bracketing)**:
   Every discretely ordered commutative ring `R` satisfying `IOpen` obeys polynomial
   sign-change bracketing and Euclidean division by every standard positive integer `d > 0`.
3. **Strict Separation Hierarchy for Nonstandard Models**:
   - There exists a nonstandard discretely ordered ring (`ℤ[t]`) admitting a primitive recursive
     presentation on `ℕ` that fails Euclidean division and `IOpen`.
   - There exists a nonstandard discretely ordered ring (`ℤ + t ℚ[t]`) satisfying Euclidean
     division by every standard `d > 0` that still fails `IOpen` (obstructed by `√2 ∉ ℚ`).
4. **Feasible Presentation of Standard Arithmetic and Transport Invariance**:
   - Standard arithmetic (`ℤ_{\ge 0} ≃ ℕ`) admits a feasible (primitive recursive, polynomial
     bit-length) presentation.
   - Primitive recursive and feasible presentations are invariant under bijections `ℕ ≃ ℕ`
     that are primitive recursive (and of polynomial bit-length growth in both directions).
-/

namespace OMA.S_mo_315615

/-- Quantifier-free (open) formulas in one variable over `(0, 1, +, ·, <)` with parameters in `R`. -/
inductive QFFormula (R : Type*) [CommRing R] where
  | polyLe : Polynomial R → QFFormula R
  | polyLt : Polynomial R → QFFormula R
  | polyEq : Polynomial R → QFFormula R
  | neg : QFFormula R → QFFormula R
  | and : QFFormula R → QFFormula R → QFFormula R
  | or : QFFormula R → QFFormula R → QFFormula R

/-- Semantics of a quantifier-free formula evaluated at `x : R`. -/
def evalQF {R : Type*} [CommRing R] [LinearOrder R] : QFFormula R → R → Prop
  | .polyLe p, x => p.eval x ≤ 0
  | .polyLt p, x => p.eval x < 0
  | .polyEq p, x => p.eval x = 0
  | .neg φ, x => ¬ evalQF φ x
  | .and φ ψ, x => evalQF φ x ∧ evalQF ψ x
  | .or φ ψ, x => evalQF φ x ∨ evalQF ψ x

/-- A discretely ordered commutative ring has no element strictly between `0` and `1`. -/
def IsDiscretelyOrderedRing (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : Prop :=
  ∀ x : R, 0 < x → 1 ≤ x

/-- Open (quantifier-free) induction `IOpen` on the nonnegative part of `R`. -/
def SatisfiesIOpen (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∀ φ : QFFormula R,
    evalQF φ 0 →
    (∀ x : R, 0 ≤ x → evalQF φ x → evalQF φ (x + 1)) →
    ∀ x : R, 0 ≤ x → evalQF φ x

/-- Polynomial intermediate value property characterizing real closed ordered fields. -/
def HasPolyIVP (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ (p : Polynomial K) (a b : K),
    a < b → p.eval a * p.eval b ≤ 0 →
    ∃ ξ : K, a ≤ ξ ∧ ξ ≤ b ∧ p.eval ξ = 0

/-- `ι : R →+* K` makes `R` an integer part of the ordered field `K`. -/
def IsIntegerPart {R K : Type*} [CommRing R] [LinearOrder R] [Field K] [LinearOrder K]
    (ι : R →+* K) : Prop :=
  (∀ a b : R, a ≤ b ↔ ι a ≤ ι b) ∧
  (∀ x : K, ∃ r : R, ι r ≤ x ∧ x < ι r + 1)

/-- `R` is nonstandard if it contains an element exceeding every standard natural number. -/
def IsNonstandardRing (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∃ ω : R, ∀ n : ℕ, (n : R) < ω

/-- Euclidean division by every standard positive integer `d > 0` on `R_{\ge 0}`. -/
def HasEuclideanDivNat (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∀ y : R, 0 ≤ y → ∀ d : ℕ, 0 < d →
    ∃ q : R, 0 ≤ q ∧ ∃ r : ℕ, r < d ∧ y = (d : R) * q + (r : R)

/-- Base-2 bit length of a natural number `n`. -/
def bitLen (n : ℕ) : ℕ :=
  Nat.log2 n + 1

/-- Raw data of an arithmetic presentation on `ℕ`. -/
structure ArithPresentation where
  addM : ℕ → ℕ → ℕ
  mulM : ℕ → ℕ → ℕ
  ltM : ℕ → ℕ → Prop
  zeroM : ℕ
  oneM : ℕ

/-- A presentation is primitive recursive if both `addM` and `mulM` are primitive recursive. -/
def IsPrimrecPresentation (P : ArithPresentation) : Prop :=
  Primrec₂ P.addM ∧ Primrec₂ P.mulM

/-- A presentation is feasible if it is primitive recursive with polynomial base-2 bit-length growth. -/
def IsFeasiblePresentation (P : ArithPresentation) : Prop :=
  IsPrimrecPresentation P ∧
  ∃ c d : ℕ, ∀ a b : ℕ,
    bitLen (P.addM a b) ≤ c * (bitLen a + bitLen b + 1) ^ d ∧
    bitLen (P.mulM a b) ≤ c * (bitLen a + bitLen b + 1) ^ d

/-- `P` presents the nonnegative part `{x : R // 0 ≤ x}` of an ordered commutative ring `R`. -/
def IsPresentationOf (P : ArithPresentation) (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∃ e : ℕ ≃ {x : R // 0 ≤ x},
    (e P.zeroM).1 = 0 ∧
    (e P.oneM).1 = 1 ∧
    (∀ a b : ℕ, (e (P.addM a b)).1 = (e a).1 + (e b).1) ∧
    (∀ a b : ℕ, (e (P.mulM a b)).1 = (e a).1 * (e b).1) ∧
    (∀ a b : ℕ, P.ltM a b ↔ (e a).1 < (e b).1)

/-- Transport an arithmetic presentation along a bijection `f : ℕ ≃ ℕ`. -/
def transportPresentation (P : ArithPresentation) (f : ℕ ≃ ℕ) : ArithPresentation where
  addM a b := f (P.addM (f.symm a) (f.symm b))
  mulM a b := f (P.mulM (f.symm a) (f.symm b))
  ltM a b := P.ltM (f.symm a) (f.symm b)
  zeroM := f P.zeroM
  oneM := f P.oneM

/--
**Main Theorem (`mo-315615`: Primitive Recursive and Feasible Presentations for Nonstandard Models
of Arithmetic and `IOpen`).**

1. **Shepherdson Sufficiency**: Every discretely ordered integer part `R` of a real closed
   ordered field `K` (`HasPolyIVP K`) satisfies `SatisfiesIOpen R`.
2. **Shepherdson Necessity**: Every discretely ordered ring `R` satisfying `IOpen` obeys
   polynomial sign-change bracketing and `HasEuclideanDivNat R`.
3. **Nonstandard Separation Hierarchy**:
   (a) There exists a nonstandard discretely ordered ring `R₁` admitting a primitive recursive
       presentation that fails `HasEuclideanDivNat R₁` and `SatisfiesIOpen R₁`.
   (b) There exists a nonstandard discretely ordered ring `R₂` satisfying `HasEuclideanDivNat R₂`
       that still fails `SatisfiesIOpen R₂`.
4. **Feasible Standard Presentation & Transport Invariance**:
   (a) `ℤ` admits a feasible presentation on `ℕ`.
   (b) Primitive recursive (resp. feasible) presentations are preserved under primitive recursive
       bijections `f : ℕ ≃ ℕ` (with polynomial bit-length growth in both directions for feasibility).
-/
theorem main :
    -- Part 1: Shepherdson sufficiency (real-closed integer parts satisfy IOpen)
    (∀ (R K : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (ι : R →+* K),
        IsDiscretelyOrderedRing R → HasPolyIVP K → IsIntegerPart ι →
        SatisfiesIOpen R) ∧
    -- Part 2: Shepherdson necessity (IOpen forces sign-change bracketing and Euclidean division)
    (∀ (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R],
        IsDiscretelyOrderedRing R → SatisfiesIOpen R →
        HasEuclideanDivNat R ∧
        (∀ (p : Polynomial R) (a b : R),
          0 ≤ a → a ≤ b → p.eval a ≤ 0 → 0 < p.eval b →
          ∃ r : R, a ≤ r ∧ r < b ∧ p.eval r ≤ 0 ∧ 0 < p.eval (r + 1))) ∧
    -- Part 3: Strict nonstandard separation hierarchy
    ((∃ (R₁ : Type) (_ : CommRing R₁) (_ : LinearOrder R₁) (_ : IsStrictOrderedRing R₁),
        IsDiscretelyOrderedRing R₁ ∧ IsNonstandardRing R₁ ∧
        (∃ P : ArithPresentation, IsPrimrecPresentation P ∧ IsPresentationOf P R₁) ∧
        ¬ HasEuclideanDivNat R₁ ∧ ¬ SatisfiesIOpen R₁) ∧
     (∃ (R₂ : Type) (_ : CommRing R₂) (_ : LinearOrder R₂) (_ : IsStrictOrderedRing R₂),
        IsDiscretelyOrderedRing R₂ ∧ IsNonstandardRing R₂ ∧
        HasEuclideanDivNat R₂ ∧ ¬ SatisfiesIOpen R₂)) ∧
    -- Part 4: Feasible presentation of standard arithmetic and transport invariance
    ((∃ P : ArithPresentation, IsFeasiblePresentation P ∧ IsPresentationOf P ℤ) ∧
     (∀ (R : Type) [CommRing R] [LinearOrder R] (P : ArithPresentation) (f : ℕ ≃ ℕ),
        IsPresentationOf P R →
        Primrec f → Primrec f.symm →
        (IsPrimrecPresentation P →
          IsPrimrecPresentation (transportPresentation P f) ∧
          IsPresentationOf (transportPresentation P f) R) ∧
        (IsFeasiblePresentation P →
          (∃ c d : ℕ, ∀ n : ℕ,
            bitLen (f n) ≤ c * (bitLen n + 1) ^ d ∧
            bitLen (f.symm n) ≤ c * (bitLen n + 1) ^ d) →
          IsFeasiblePresentation (transportPresentation P f) ∧
          IsPresentationOf (transportPresentation P f) R))) := by
  sorry

end OMA.S_mo_315615
