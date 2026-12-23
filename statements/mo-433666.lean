import Mathlib

/-!
Source: https://mathoverflow.net/questions/433666

Claim as posted: a ring of finite representation type has a decidable theory of modules.
In the usual first-order language of right modules, each ring element has its own unary
scalar symbol. Decidability means that a total algorithm on finite sentence codes decides
which sentences hold in every right module. The claim in the post imposes no effectiveness
hypothesis on the ring. Prest's chapter 17 imposes such a hypothesis.

We use left modules over the opposite ring to express right modules. Finite representation
type means that every module is a direct sum of copies of a finite list of indecomposables.
The follow-up request for references about syntactic completeness makes no assertion.
-/

namespace OMA.S_mo_433666

def IndecomposableModule (R : Type) [Ring R] (M : ModuleCat.{0} R) : Prop :=
  Nontrivial M ∧
    ∀ U V : Submodule R M, IsCompl U V → U = ⊥ ∨ V = ⊥

def FiniteRepresentationType (R : Type) [Ring R] : Prop :=
  ∃ (n : ℕ) (A : Fin n → ModuleCat.{0} R),
    (∀ k, IndecomposableModule R (A k)) ∧
    ∀ M : ModuleCat.{0} R, ∃ (I : Type) (kind : I → Fin n),
      Nonempty (M ≃ₗ[R] (Π₀ i : I, A (kind i)))

/-- Terms in the module language, in a context of size `n`. -/
inductive ModuleTerm (R : Type) (n : ℕ) : Type
  | var : Fin n → ModuleTerm R n
  | zero : ModuleTerm R n
  | add : ModuleTerm R n → ModuleTerm R n → ModuleTerm R n
  | neg : ModuleTerm R n → ModuleTerm R n
  | scalar : R → ModuleTerm R n → ModuleTerm R n

/-- Equality, falsity, implication, and universal quantification generate all formulas. -/
inductive ModuleFormula (R : Type) : ℕ → Type
  | falsum {n} : ModuleFormula R n
  | equal {n} : ModuleTerm R n → ModuleTerm R n → ModuleFormula R n
  | imp {n} : ModuleFormula R n → ModuleFormula R n → ModuleFormula R n
  | all {n} : ModuleFormula R (n + 1) → ModuleFormula R n

def ModuleTerm.eval {R : Type} [Ring R] (M : ModuleCat.{0} R) {n : ℕ}
    (v : Fin n → M) : ModuleTerm R n → M
  | .var i => v i
  | .zero => 0
  | .add a b => a.eval M v + b.eval M v
  | .neg a => -a.eval M v
  | .scalar r a => r • a.eval M v

def ModuleFormula.holds {R : Type} [Ring R] (M : ModuleCat.{0} R) :
    {n : ℕ} → (Fin n → M) → ModuleFormula R n → Prop
  | _, _, .falsum => False
  | _, v, .equal a b => a.eval M v = b.eval M v
  | _, v, .imp a b => a.holds M v → b.holds M v
  | _, v, .all a => ∀ x : M, a.holds M (Fin.snoc v x)

/-- Prefix codes with disjoint node tags and a numeric payload for each scalar or variable. -/
def ModuleTerm.code {R : Type} (number : R ↪ ℕ) {n : ℕ} : ModuleTerm R n → List ℕ
  | .var i => [0, i.val]
  | .zero => [1]
  | .add a b => 2 :: (a.code number ++ b.code number)
  | .neg a => 3 :: a.code number
  | .scalar r a => 4 :: number r :: a.code number

def ModuleFormula.code {R : Type} (number : R ↪ ℕ) :
    {n : ℕ} → ModuleFormula R n → List ℕ
  | _, .falsum => [5]
  | _, .equal a b => 6 :: (a.code number ++ b.code number)
  | _, .imp a b => 7 :: (a.code number ++ b.code number)
  | _, .all a => 8 :: a.code number

def DecidableModuleTheory (R : Type) [Ring R] : Prop :=
  ∃ (number : R ↪ ℕ) (test : List ℕ → Bool), Computable test ∧
    ∀ sentence : ModuleFormula R 0,
      test (sentence.code number) = true ↔
        ∀ M : ModuleCat.{0} R, sentence.holds M Fin.elim0

theorem main :
    ∀ (R : Type) [Ring R],
      FiniteRepresentationType Rᵐᵒᵖ → DecidableModuleTheory Rᵐᵒᵖ := by
  sorry

end OMA.S_mo_433666
