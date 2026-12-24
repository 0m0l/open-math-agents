import Mathlib

namespace OMA.S_mo_506971

/-- Interpretations of a finite list of relation symbols with the given arities. -/
abbrev Relations (M : Type) (arity : List ℕ) :=
  (i : Fin arity.length) → (Fin (arity.get i) → M) → Prop

def pushRelation {M : Type} {arity : List ℕ} {a : ℕ}
    (r : (Fin a → M) → Prop) (rs : Relations M arity) : Relations M (a :: arity) :=
  fun i => Fin.cases (motive := fun j => (Fin ((a :: arity).get j) → M) → Prop) r rs i

/-- Second-order formulas in a finite relational language. The indices record
the number of individual variables and the arities of relation variables. -/
inductive Formula (language : List ℕ) : ℕ → List ℕ → Type
  | falsum {n : ℕ} {arity : List ℕ} : Formula language n arity
  | equal {n : ℕ} {arity : List ℕ} : Fin n → Fin n → Formula language n arity
  | namedRelation {n : ℕ} {arity : List ℕ} (i : Fin language.length) :
      (Fin (language.get i) → Fin n) → Formula language n arity
  | boundRelation {n : ℕ} {arity : List ℕ} (i : Fin arity.length) :
      (Fin (arity.get i) → Fin n) → Formula language n arity
  | implies {n : ℕ} {arity : List ℕ} :
      Formula language n arity → Formula language n arity → Formula language n arity
  | allIndividuals {n : ℕ} {arity : List ℕ} :
      Formula language (n + 1) arity → Formula language n arity
  | allRelations {n : ℕ} {arity : List ℕ} (a : ℕ) :
      Formula language n (a :: arity) → Formula language n arity

/-- Full semantics: a relation quantifier ranges over every relation on the
domain of the prescribed arity. -/
def Formula.holds {M : Type} {language : List ℕ} (structureRel : Relations M language) :
    {n : ℕ} → {arity : List ℕ} → Formula language n arity →
      (Fin n → M) → Relations M arity → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal i j, env, _ => env i = env j
  | _, _, .namedRelation i args, env, _ => structureRel i (env ∘ args)
  | _, _, .boundRelation i args, env, rs => rs i (env ∘ args)
  | _, _, .implies f g, env, rs => f.holds structureRel env rs → g.holds structureRel env rs
  | _, _, .allIndividuals f, env, rs => ∀ x, f.holds structureRel (Fin.cons x env) rs
  | _, _, .allRelations a f, env, rs =>
    ∀ r : (Fin a → M) → Prop, f.holds structureRel env (pushRelation r rs)

def PreservesRelations {M N : Type} {language : List ℕ}
    (R : Relations M language) (S : Relations N language) (e : M ≃ N) : Prop :=
  ∀ (i : Fin language.length) (x : Fin (language.get i) → M), R i x ↔ S i (e ∘ x)

def Leibnizianity : Prop :=
  ∀ (language : List ℕ) (M : Type) [Countable M] [Nonempty M] (R : Relations M language),
    (∀ e : M ≃ M, PreservesRelations R R e → ∀ x, e x = x) →
    ∀ a b : M, a ≠ b → ∃ f : Formula language 1 [],
      f.holds R (fun _ => a) (fun i => Fin.elim0 i) ∧
        ¬ f.holds R (fun _ => b) (fun i => Fin.elim0 i)

def Carnap : Prop :=
  ∀ (language : List ℕ) (M N : Type) [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    (R : Relations M language) (S : Relations N language),
    (∀ f : Formula language 0 [], f.holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
      f.holds S Fin.elim0 (fun i => Fin.elim0 i)) →
    ∃ e : M ≃ N, PreservesRelations R S e

/-- Question 2 of https://mathoverflow.net/questions/506971. Finite
vocabularies may be relationalized by taking graphs of the functions
and singleton predicates for constants. -/
theorem main : Leibnizianity → Carnap := by
  sorry

end OMA.S_mo_506971
