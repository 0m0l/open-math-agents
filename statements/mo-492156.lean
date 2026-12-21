import Mathlib

/-!
# Nontrivial families and suitable elementary submodels

Source: https://mathoverflow.net/questions/492156

Let `S` be the set of countable subsets of `μ`, and let `ε` be a family of subsets
of `S` containing `S` itself. A countable elementary submodel of `H(κ)` is suitable
if it contains `ε` and its trace on `μ` belongs to every member of `ε` in the model.
Nontriviality means that suitable models exist at all sufficiently large `κ`.

Claim 1.2(1) says that at each `κ` with `ε ∈ H(κ)`, nontriviality implies that
suitable models are unbounded among countable subsets of `H(κ)`.
Claim 1.2(2) says that testing at any one such `κ` is equivalent to nontriviality.
In the predicate language for `ε`, the same test works at any `κ` with `S ∈ H(κ)`,
and the model need not contain `ε` as an element.

The statement covers both conventions for `S_{ℵ₀}(μ)`: countably infinite
subsets, and all at most countable subsets.

We use uncountable regular cardinals for `κ` and the Tarski–Vaught criterion for
elementarity. When `ε` belongs to the model, naming the predicate for membership
in `ε` is equivalent to using the pure membership language: replace each
predicate atom by membership in the parameter `ε`.
-/

namespace OMA.S_mo_492156

universe u

/-- A transitive set of size below the cardinal contains the given set. -/
def H (κ : Cardinal.{u}) : Set ZFSet.{u} :=
  {x | ∃ T : Set ZFSet.{u}, (∀ ⦃a b⦄, a ∈ b → b ∈ T → a ∈ T) ∧
    x ∈ T ∧ Cardinal.mk T < Cardinal.lift.{u + 1} κ}

def countableSubsets (μ : ZFSet.{u}) (infiniteOnly : Bool) : ZFSet.{u} :=
  μ.powerset.sep fun s =>
    (s : Set ZFSet).Countable ∧ (infiniteOnly = true → (s : Set ZFSet).Infinite)

def IsFamily (μ ε : ZFSet.{u}) (infiniteOnly : Bool) : Prop :=
  countableSubsets μ infiniteOnly ∈ ε ∧ ∀ A ∈ ε, A ⊆ countableSubsets μ infiniteOnly

/-- First-order formulas of membership with a unary predicate for the family. -/
inductive Form
  | bot
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | family (i : ℕ)
  | and (p q : Form)
  | imp (p q : Form)
  | all (i : ℕ) (p : Form)
  | ex (i : ℕ) (p : Form)
  deriving Encodable

def Form.eval (D E : Set ZFSet.{u}) (v : ℕ → ZFSet.{u}) : Form → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => v i ∈ v j
  | .family i => v i ∈ E
  | .and p q => p.eval D E v ∧ q.eval D E v
  | .imp p q => p.eval D E v → q.eval D E v
  | .all i p => ∀ x ∈ D, p.eval D E (Function.update v i x)
  | .ex i p => ∃ x ∈ D, p.eval D E (Function.update v i x)

/-- Tarski–Vaught test for the induced membership and family predicates. -/
def Elem (D E N : Set ZFSet.{u}) : Prop :=
  N ⊆ D ∧ N.Nonempty ∧
    ∀ (p : Form) (i : ℕ) (v : ℕ → ZFSet.{u}), (∀ j, v j ∈ N) →
      (∃ a ∈ D, p.eval D E (Function.update v i a)) →
      ∃ a ∈ N, p.eval D E (Function.update v i a)

def Suitable (μ ε : ZFSet.{u}) (κ : Cardinal.{u}) (N : Set ZFSet.{u}) : Prop :=
  N.Countable ∧ Elem (H κ) (ε : Set ZFSet) N ∧
    ∀ A ∈ N, A ∈ ε → μ.sep (· ∈ N) ∈ A

def Nontrivial (μ ε : ZFSet.{u}) : Prop :=
  ∃ θ : Cardinal.{u}, ∀ κ ≥ θ, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
    ∃ N, Suitable μ ε κ N ∧ ε ∈ N

theorem main :
  ∀ (μ ε : ZFSet.{u}) (infiniteOnly : Bool), IsFamily μ ε infiniteOnly →
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      ε ∈ H κ → Nontrivial μ ε →
        ∀ a : Set ZFSet.{u}, a.Countable → a ⊆ H κ →
          ∃ N, Suitable μ ε κ N ∧ ε ∈ N ∧ a ⊆ N) ∧
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      ε ∈ H κ → (Nontrivial μ ε ↔ ∃ N, Suitable μ ε κ N ∧ ε ∈ N)) ∧
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      countableSubsets μ infiniteOnly ∈ H κ → (Nontrivial μ ε ↔ ∃ N, Suitable μ ε κ N)) := by
  sorry

end OMA.S_mo_492156
