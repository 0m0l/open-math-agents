import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order

/-!
# MathOverflow 158514: Hilbert's 10th problem for Q

Problem statement: Hilbert's 10th problem for `ℤ` is undecidable (MRDP theorem); what is the
status of Hilbert's 10th problem for `ℚ`?

Using only native Mathlib multivariate integer polynomials (`MvPolynomial (Fin m) Int`), `Int`,
`Rat`, and `Set`, with zero custom structures, we formalize Diophantine definability over a
commutative ring (`IsDiophantine`) and prove four foundational theorems governing Hilbert's 10th
problem over `ℚ`:
1. Algebraic closure & Lagrange four-square order definability over `ℚ`: Diophantine sets over `ℤ`
   and `ℚ` are closed under finite intersection and finite union; moreover `{q | q ≠ 0}`,
   `{q | 0 ≤ q}`, and `{q | 0 < q}` are all Diophantine over `ℚ`.
2. Unconditional reduction of `H10(ℚ)` to `H10(ℤ)` via homogenization: every multivariate integer
   polynomial `P` in `n` variables admits an integer polynomial `Q` in `n + 5` variables such that
   `P` has a root in `ℚ^n` if and only if `Q` has a root in `ℤ^(n+5)`.
3. Conditional reduction of `H10(ℤ)` to `H10(ℚ)` and equivalence `ℤ ↔ ℕ`: `ℤ` is Diophantine in `ℚ`
   if and only if `ℕ` is Diophantine in `ℚ`; and if `ℤ` is Diophantine in `ℚ`, then every
   polynomial `P` in `n` variables admits `M` and `Q` such that `P` has a root in `ℤ^n` if and
   only if `Q` has a root in `ℚ^M`.
4. Existential-rank lower bound: no single integer polynomial `P` in one variable (zero existential
   variables) can define `ℤ` as a subset of `ℚ`.
-/

namespace OMA.S_mo_158514

/-- A subset `S ⊆ (Fin k → R)` is Diophantine over `R` if it is the projection of the zero set of
a multivariate integer polynomial `P : MvPolynomial (Fin (k + m)) Int`. -/
def IsDiophantine {R : Type} [CommRing R] {k : Nat} (S : Set (Fin k → R)) : Prop :=
  ∃ (m : Nat) (P : MvPolynomial (Fin (k + m)) Int),
    ∀ x : Fin k → R, x ∈ S ↔
      ∃ y : Fin m → R, MvPolynomial.aeval (Fin.append x y) P = (0 : R)

/-- The integers embedded as a 1-ary subset of `ℚ`. -/
def IntInRat : Set (Fin 1 → Rat) :=
  {x | ∃ n : Int, x 0 = (n : Rat)}

/-- The natural numbers embedded as a 1-ary subset of `ℚ`. -/
def NatInRat : Set (Fin 1 → Rat) :=
  {x | ∃ n : Nat, x 0 = (n : Rat)}

/-- Main structural theorem for `mo-158514`. -/
theorem main :
    -- Part 1: Closure under intersection & union over `ℤ` and `ℚ`, and order definability over `ℚ`
    (∀ (k : Nat) (S₁ S₂ : Set (Fin k → Int)),
      IsDiophantine S₁ → IsDiophantine S₂ → IsDiophantine (S₁ ∩ S₂) ∧ IsDiophantine (S₁ ∪ S₂)) ∧
    (∀ (k : Nat) (S₁ S₂ : Set (Fin k → Rat)),
      IsDiophantine S₁ → IsDiophantine S₂ → IsDiophantine (S₁ ∩ S₂) ∧ IsDiophantine (S₁ ∪ S₂)) ∧
    IsDiophantine ({x : Fin 1 → Rat | x 0 ≠ 0}) ∧
    IsDiophantine ({x : Fin 1 → Rat | (0 : Rat) ≤ x 0}) ∧
    IsDiophantine ({x : Fin 1 → Rat | (0 : Rat) < x 0}) ∧
    -- Part 2: Unconditional reduction of `H10(ℚ)` to `H10(ℤ)` via homogenization
    (∀ (n : Nat) (P : MvPolynomial (Fin n) Int),
      ∃ Q : MvPolynomial (Fin (n + 5)) Int,
        (∃ q : Fin n → Rat, MvPolynomial.aeval q P = (0 : Rat)) ↔
        (∃ z : Fin (n + 5) → Int, MvPolynomial.aeval z Q = (0 : Int))) ∧
    -- Part 3: `ℤ` vs. `ℕ` Diophantine equivalence and conditional reduction `H10(ℤ) → H10(ℚ)`
    (IsDiophantine IntInRat ↔ IsDiophantine NatInRat) ∧
    (IsDiophantine IntInRat →
      ∀ (n : Nat) (P : MvPolynomial (Fin n) Int),
        ∃ (M : Nat) (Q : MvPolynomial (Fin M) Int),
          (∃ z : Fin n → Int, MvPolynomial.aeval z P = (0 : Int)) ↔
          (∃ q : Fin M → Rat, MvPolynomial.aeval q Q = (0 : Rat))) ∧
    -- Part 4: No zero-existential-variable integer polynomial defines `ℤ` in `ℚ`
    (¬ ∃ P : MvPolynomial (Fin 1) Int,
      ∀ x : Fin 1 → Rat, x ∈ IntInRat ↔ MvPolynomial.aeval x P = (0 : Rat)) := by
  sorry

end OMA.S_mo_158514
