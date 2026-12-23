import Mathlib

/-!
# Number of tautologies of a given size?

Source: https://mathoverflow.net/questions/421707
Question by Sprotte.
Credit: @lisenko

We formalize the question about the limiting proportion of irreducible tautologies.
Variables label leaves, and the connective set consists of distinct positive-arity
Boolean operations. Variable names are identified up to bijection.
-/

open scoped BigOperators

namespace OMA.S_mo_421707

/-- A formula over variables `V` and connectives `C` of the specified arities. -/
inductive Formula (C : Type) (arity : C → ℕ) (V : Type) where
  | var : V → Formula C arity V
  | app (op : C) : (Fin (arity op) → Formula C arity V) → Formula C arity V

variable {C V W : Type} {arity : C → ℕ}

noncomputable def Formula.size : Formula C arity V → ℕ :=
  Formula.rec (motive := fun _ => ℕ)
    (fun _ => 1)
    (fun _ _ sizes => 1 + ∑ i, sizes i)

noncomputable def Formula.eval (sem : (op : C) → (Fin (arity op) → Bool) → Bool)
    (valuation : V → Bool) : Formula C arity V → Bool :=
  Formula.rec (motive := fun _ => Bool)
    valuation
    (fun op _ values => sem op values)

noncomputable def Formula.subst (replace : V → Formula C arity W) :
    Formula C arity V → Formula C arity W :=
  Formula.rec (motive := fun _ => Formula C arity W)
    replace
    (fun op _ formulas => Formula.app op formulas)

/-- Completeness means representing every Boolean function of positive arity. -/
def Complete (sem : (op : C) → (Fin (arity op) → Bool) → Bool) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : (Fin n → Bool) → Bool,
    ∃ φ : Formula C arity (Fin n), ∀ valuation, φ.eval sem valuation = f valuation

def IsTautology (sem : (op : C) → (Fin (arity op) → Bool) → Bool)
    (φ : Formula C arity ℕ) : Prop :=
  ∀ valuation, φ.eval sem valuation = true

def IsIrreducible (sem : (op : C) → (Fin (arity op) → Bool) → Bool)
    (φ : Formula C arity ℕ) : Prop :=
  ¬ ∃ (ψ : Formula C arity ℕ) (replace : ℕ → Formula C arity ℕ),
    IsTautology sem ψ ∧ ψ.size < φ.size ∧ ψ.subst replace = φ

/-- The orbit implements the source's identification by bijective variable renaming. -/
def renamingOrbit (φ : Formula C arity ℕ) : Set (Formula C arity ℕ) :=
  Set.range fun rename : Equiv.Perm ℕ => φ.subst (fun x => Formula.var (rename x))

noncomputable def countOrbits (P : Formula C arity ℕ → Prop) (n : ℕ) : ℕ :=
  (renamingOrbit '' {φ | φ.size = n ∧ P φ}).ncard

/-- The asymptotic question in MathOverflow 421707. Count exact-size formulas and take
the limit through sizes at which there are tautologies, since some signatures omit
infinitely many formula sizes. Source https://mathoverflow.net/questions/421707 -/
theorem main :
    ∀ (C : Type) [Fintype C] (arity : C → ℕ)
      (sem : (op : C) → (Fin (arity op) → Bool) → Bool),
    (∀ op, 0 < arity op) →
      Function.Injective (fun op => (⟨arity op, sem op⟩ : Σ n : ℕ, (Fin n → Bool) → Bool)) →
      Complete sem →
      Filter.Tendsto
        (fun n : ℕ =>
          (countOrbits (fun φ => IsTautology sem φ ∧ IsIrreducible sem φ) n : ℝ) /
            countOrbits (IsTautology sem) n)
        (Filter.atTop ⊓ Filter.principal {n | 0 < countOrbits (IsTautology sem) n})
        (nhds 1) := by
  sorry

end OMA.S_mo_421707
