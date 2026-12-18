import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod

namespace OMA.S_mo_83329

/-!
# Invertible Hasse-Witt map for relative curves (`mo-83329`)

For a relative curve `f : X → S` over a base `S` in characteristic `p > 0`, locally on an affine
open `Spec R ⊆ S` where `E = R^n f_* O_X` is locally free of rank `g` and commutes with base change
(in particular for `n = 1` on a smooth proper relative curve of genus `g`, where `R^2 f_* O_X = 0`),
the Frobenius action on `E` is a `p`-semilinear endomorphism `φ : E → E` represented by a
Hasse-Witt matrix `A ∈ M_g(R)`, and its linearization is the Hasse-Witt map
`h : F^* E → E` given by `v ↦ A *ᵥ v`.

We formalize:
1. **Main answer for `n = 1` (Nakayama / base-change equivalence)**: Over any commutative
   `𝔽_p`-algebra `R`, `h : F^* E → E` is an isomorphism if and only if `det A` is a unit in `R`,
   if and only if every closed fiber `R / m` (`m` maximal) is ordinary, if and only if every
   field-valued fiber `s : R →+* κ` is ordinary. Hence there is NO case with a non-ordinary fiber
   in which `h` is an isomorphism on `R^1 f_* O_X`.
2. **Single-fiber characterization**: Over a field `κ` of prime characteristic `p`, `h` is an
   isomorphism iff `det A ≠ 0` iff `h` is injective (which implies `φ` is injective);
   over a perfect field `κ`, this is equivalent to injectivity/bijectivity of `φ` and of every iterate
   `φ^[m]` (maximal `p`-rank).
3. **Degree `n = 0` contrast**: On `R^0 f_* O_X ≅ O_S` (rank 1, `A = [1]`), `h` is always an
   isomorphism regardless of whether fibers are ordinary.
4. **Explicit characteristic-3 relative elliptic curve family**: For
   `E_t : y^2 = x^3 + t x^2 - x`, we prove the exact cohomological Frobenius identity
   `(y / x)^3 = y + a (y / x) + b (y / x^2) + c (y / x^3)` in characteristic 3 (yielding
   Hasse-Witt matrix `[t]`), and show that over the smooth base
   `S_1 = Spec 𝔽_3[t, (t^2 + 1)⁻¹]`, `E_t` has both a smooth supersingular fiber (`t = 0`) and a
   smooth ordinary fiber (`t = 1`) so `h` fails to be an isomorphism on `S_1`, whereas on the
   ordinary locus `S_1^ord = Spec 𝔽_3[t, (t (t^2 + 1))⁻¹]`, `h` is an isomorphism.
-/

/-- The `R`-linearized Hasse-Witt map `h : F^* E → E` on a rank-`g` free `R`-module,
represented in a basis by the Hasse-Witt matrix `A ∈ M_g(R)`. -/
def hwLinearMap {R : Type*} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) : (Fin g → R) → (Fin g → R) :=
  A.mulVec

/-- The `p`-semilinear Frobenius / Hasse-Witt operator `φ : E → E` on `R^g`
associated to the Hasse-Witt matrix `A ∈ M_g(R)`, defined by `φ(v) = A *ᵥ v^(p)`. -/
def hwFrobOp {R : Type*} [CommRing R] (p : ℕ) {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) : (Fin g → R) → (Fin g → R) :=
  fun v => A.mulVec (fun j => v j ^ p)

/-- Base change of a Hasse-Witt matrix along a ring homomorphism `s : R →+* S`. -/
def hwSpec {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}
    (s : R →+* S) (A : Matrix (Fin g) (Fin g) R) : Matrix (Fin g) (Fin g) S :=
  A.map s

/-- A fiber at a field-valued point `s : R →+* κ` is ordinary iff the specialized
Hasse-Witt map `h_s : F^* E_s → E_s` is bijective. -/
def IsFiberOrdinary {R κ : Type*} [CommRing R] [Field κ] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) (s : R →+* κ) : Prop :=
  Function.Bijective (hwLinearMap (hwSpec s A))

/-- The `1 × 1` Hasse-Witt matrix `[a]` for a rank-1 sheaf (such as `R^0 f_* O_X` or
`R^1 f_* O_X` of a relative elliptic curve). -/
def hwMat1 {R : Type*} (a : R) : Matrix (Fin 1) (Fin 1) R :=
  Matrix.of fun _ _ => a

/-- The smooth base ring `𝔽_3[t, (t^2 + 1)⁻¹]` for the characteristic-3 elliptic family
`E_t : y^2 = x^3 + t x^2 - x`. -/
abbrev SmoothBaseF3 : Type :=
  Localization.Away ((Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)))

/-- The ordinary locus ring `𝔽_3[t, (t (t^2 + 1))⁻¹]` for `E_t : y^2 = x^3 + t x^2 - x`. -/
abbrev OrdinaryBaseF3 : Type :=
  Localization.Away ((Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial (ZMod 3)))

/-- The parameter `t` in `SmoothBaseF3`. -/
noncomputable def paramSmooth : SmoothBaseF3 :=
  algebraMap (Polynomial (ZMod 3)) SmoothBaseF3 Polynomial.X

/-- The parameter `t` in `OrdinaryBaseF3`. -/
noncomputable def paramOrdinary : OrdinaryBaseF3 :=
  algebraMap (Polynomial (ZMod 3)) OrdinaryBaseF3 Polynomial.X

theorem main :
    -- Part 1: Main negative answer for n = 1 (semilinearity + Nakayama/base-change equivalence)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p]
        (g : ℕ) (A : Matrix (Fin g) (Fin g) R),
      -- (1a) Genuine p-semilinearity of the Frobenius operator
      (∀ v w : Fin g → R, hwFrobOp p A (v + w) = hwFrobOp p A v + hwFrobOp p A w) ∧
      (∀ (r : R) (v : Fin g → R), hwFrobOp p A (r • v) = (r ^ p) • hwFrobOp p A v) ∧
      -- (1b) Global invertibility of h ⇔ unit determinant ⇔ all maximal-ideal fibers ordinary
      --      ⇔ all field-valued fibers ordinary
      (Function.Bijective (hwLinearMap A) ↔ IsUnit A.det) ∧
      (Function.Bijective (hwLinearMap A) ↔
        ∀ (m : Ideal R) [m.IsMaximal],
          Function.Bijective (hwLinearMap (hwSpec (Ideal.Quotient.mk m) A))) ∧
      (Function.Bijective (hwLinearMap A) ↔
        ∀ (κ : Type) [Field κ] (s : R →+* κ), IsFiberOrdinary A s)) ∧
    -- Part 2: Single-fiber characterization over a field of prime characteristic p
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (κ : Type) [Field κ] [CharP κ p]
        (g : ℕ) (A : Matrix (Fin g) (Fin g) κ),
      (Function.Bijective (hwLinearMap A) ↔ A.det ≠ 0) ∧
      (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A)) ∧
      (Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A)) ∧
      ((∀ c : κ, ∃ d : κ, d ^ p = c) →
        (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A)) ∧
        (Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A)) ∧
        (Function.Bijective (hwLinearMap A) ↔
          ∀ m : ℕ, Function.Bijective ((hwFrobOp p A)^[m])))) ∧
    -- Part 3: Degree n = 0 contrast (R^0 f_* O_X ≅ O_S always has invertible Hasse-Witt map)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p],
      Function.Bijective (hwLinearMap (hwMat1 (1 : R))) ∧
      ∀ v : Fin 1 → R, hwFrobOp p (hwMat1 (1 : R)) v = fun i => (v i) ^ p) ∧
    -- Part 4: Explicit characteristic-3 elliptic family E_t : y^2 = x^3 + t x^2 - x
    -- (4a) Exact Čech-cohomological Frobenius identity in characteristic 3
    (∀ (R : Type) [CommRing R] [CharP R 3] (a b c x y xinv : R),
      y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c →
      x * xinv = 1 →
      (y * xinv) ^ 3 = y + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3)) ∧
    -- (4b) Smooth family over S_1 = Spec 𝔽_3[t, (t^2 + 1)⁻¹] vs ordinary locus S_1^ord
    (IsUnit (paramSmooth ^ 2 + 1) ∧
      (∃ s₀ : SmoothBaseF3 →+* ZMod 3,
        s₀ paramSmooth = 0 ∧ ¬ IsFiberOrdinary (hwMat1 paramSmooth) s₀) ∧
      (∃ s₁ : SmoothBaseF3 →+* ZMod 3,
        s₁ paramSmooth = 1 ∧ IsFiberOrdinary (hwMat1 paramSmooth) s₁) ∧
      ¬ Function.Bijective (hwLinearMap (hwMat1 paramSmooth)) ∧
      IsUnit (paramOrdinary ^ 2 + 1) ∧
      Function.Bijective (hwLinearMap (hwMat1 paramOrdinary))) := by
  sorry

end OMA.S_mo_83329
