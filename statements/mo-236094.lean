import Mathlib

/-!
# Quantifier elimination of pp-subgroups of modules

MathOverflow question 236094,
https://mathoverflow.net/questions/236094.

Let `M` be a left `R`-module in the standard first-order language of `R`-modules
(the language of abelian groups together with a unary function symbol for each `r : R`).
Assuming `M` has quantifier elimination, is every pp-definable subgroup of `M^n` which
is definable by a quantifier-free formula already definable by a finite conjunction of
homogeneous linear equations (equivalently, the kernel of a finite `R`-matrix)?
-/

namespace OMA.S_mo_236094

/-- Function symbols for the standard first-order language of left `R`-modules:
`0` (nullary), `-` (unary), scalar multiplication by each `r : R` (unary), and `+` (binary). -/
inductive ModuleFunc (R : Type) : ℕ → Type
  | zero : ModuleFunc R 0
  | neg : ModuleFunc R 1
  | smul (r : R) : ModuleFunc R 1
  | add : ModuleFunc R 2

/-- The standard first-order language of left `R`-modules. -/
def moduleLanguage (R : Type) : FirstOrder.Language where
  Functions := ModuleFunc R
  Relations := fun _ => Empty

/-- The canonical structure of a left `R`-module `M` in `moduleLanguage R`. -/
abbrev moduleStructure (R M : Type) [Ring R] [AddCommGroup M] [Module R M] :
    (moduleLanguage R).Structure M where
  funMap := fun {_} f x =>
    match f with
    | .zero => 0
    | .neg => -(x 0)
    | .smul r => r • (x 0)
    | .add => x 0 + x 1
  RelMap := fun r => Empty.elim r

/-- A left `R`-module `M` has quantifier elimination if every first-order formula in
`moduleLanguage R` with `n` free variables is equivalent in `M` (equivalently, modulo
its complete theory) to a quantifier-free formula. -/
def HasQuantifierElimination (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  letI : (moduleLanguage R).Structure M := moduleStructure R M
  ∀ (n : ℕ) (φ : (moduleLanguage R).Formula (Fin n)),
    ∃ ψ : (moduleLanguage R).Formula (Fin n),
      ψ.IsQF ∧ ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v

/-- A subgroup `H` of `M^n` is pp-definable if it is defined by an existentially
quantified finite conjunction of homogeneous `R`-linear equations. -/
def IsPPDefinable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (n : ℕ) (H : AddSubgroup (Fin n → M)) : Prop :=
  ∃ (k m : ℕ) (A : Matrix (Fin k) (Fin n) R) (B : Matrix (Fin k) (Fin m) R),
    ∀ x : Fin n → M, x ∈ H ↔
      ∃ y : Fin m → M, ∀ i : Fin k,
        (∑ j : Fin n, A i j • x j) + (∑ l : Fin m, B i l • y l) = 0

/-- A subgroup `H` of `M^n` is quantifier-free definable if it is defined by a
quantifier-free formula in `moduleLanguage R`. -/
def IsQFDefinable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (n : ℕ) (H : AddSubgroup (Fin n → M)) : Prop :=
  letI : (moduleLanguage R).Structure M := moduleStructure R M
  ∃ ψ : (moduleLanguage R).Formula (Fin n),
    ψ.IsQF ∧ ∀ x : Fin n → M, x ∈ H ↔ ψ.Realize x

/-- A subgroup `H` of `M^n` is definable by a conjunction of equations if it is the
solution set of a finite system of homogeneous `R`-linear equations. -/
def IsConjunctionOfEquations (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (n : ℕ) (H : AddSubgroup (Fin n → M)) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) R),
    ∀ x : Fin n → M, x ∈ H ↔ ∀ i : Fin k, ∑ j : Fin n, A i j • x j = 0

/-- Does every quantifier-free definable pp-subgroup of `M^n`, where `M` is an `R`-module
with quantifier elimination, admit a definition as a finite conjunction of homogeneous
`R`-linear equations? -/
theorem main :
    ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M],
      HasQuantifierElimination R M →
      ∀ (n : ℕ) (H : AddSubgroup (Fin n → M)),
        IsPPDefinable R M n H →
        IsQFDefinable R M n H →
        IsConjunctionOfEquations R M n H := by
  sorry

end OMA.S_mo_236094
