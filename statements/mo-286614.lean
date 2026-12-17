import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Ill-founded models of a prescribed uncountable size in L_{ω₁,ω}

Source: https://mathoverflow.net/questions/286614
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Let a sentence in infinitary logic L_{ω₁,ω} require a distinguished binary
relation to be a strict linear order on the whole model. If the order is
ill-founded in some model and the sentence has a model of uncountable
cardinality κ, the conjecture asks for an ill-founded order in a model of
cardinality κ. The uncountable case and the domain of the order follow the
clarifications in the discussion of the question.
-/

namespace OMA.S_mo_286614

open FirstOrder

/-- Formulas with finitely many variables in scope and countable conjunctions.
The first-order constructor supplies atomic formulas and finite connectives. -/
inductive InfFormula (L : Language) : ℕ → Type _ where
  | firstOrder {n : ℕ} (φ : L.BoundedFormula Empty n) : InfFormula L n
  | neg {n : ℕ} (φ : InfFormula L n) : InfFormula L n
  | all {n : ℕ} (φ : InfFormula L (n + 1)) : InfFormula L n
  | conj {n : ℕ} (φ : ℕ → InfFormula L n) : InfFormula L n

/-- Truth in a structure under an assignment of the finitely many variables. -/
def InfFormula.realize {L : Language} {M : Type*} [L.Structure M] :
    {n : ℕ} → InfFormula L n → (Fin n → M) → Prop
  | _, .firstOrder φ, v => φ.Realize Empty.elim v
  | _, .neg φ, v => ¬ φ.realize v
  | _, .all φ, v => ∀ x : M, φ.realize (Fin.snoc v x)
  | _, .conj φ, v => ∀ i : ℕ, (φ i).realize v

/-- The relation in a structure interpreting the distinguished binary symbol. -/
def orderRelation {L : Language} (r : L.Relations 2) {M : Type*}
    [L.Structure M] (a b : M) : Prop :=
  FirstOrder.Language.Structure.RelMap r ![a, b]

universe u v w

theorem main :
    ∀ (L : Language.{u, v}) (r : L.Relations 2) (ψ : InfFormula L 0),
      (∀ (M : Type w) [L.Structure M], ψ.realize (M := M) Fin.elim0 →
        IsStrictTotalOrder M (orderRelation r)) →
      (∃ (M : Type w) (s : L.Structure M),
        letI := s
        ψ.realize (M := M) Fin.elim0 ∧ ¬ WellFounded (orderRelation (M := M) r)) →
      ∀ (κ : Cardinal.{w}), Cardinal.aleph0 < κ →
        (∃ (M : Type w) (s : L.Structure M),
          letI := s
          ψ.realize (M := M) Fin.elim0 ∧ Cardinal.mk M = κ) →
        ∃ (N : Type w) (s : L.Structure N),
          letI := s
          ψ.realize (M := N) Fin.elim0 ∧ Cardinal.mk N = κ ∧
            ¬ WellFounded (orderRelation (M := N) r) := by
  sorry

end OMA.S_mo_286614
