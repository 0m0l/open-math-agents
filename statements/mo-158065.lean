import Mathlib

/-!
# Quantifier rank and number of variables as complexity measures (MathOverflow 158065)

MathOverflow question 158065 asks whether there is a property of finite structures
expressible by a first-order sentence using only 2 variables and quantifier rank `n`,
but not expressible by any first-order sentence (with arbitrarily many variables) of
quantifier rank less than `n`.

We formalize the universal-in-`n` statement over the first-order language of directed
graphs (a single binary relation): for every `n ≥ 1`, there exists a sentence `φ` of
quantifier rank `n` using at most 2 variables (with variable reuse allowed, i.e., `FO^2`)
such that no sentence `ψ` of quantifier rank `< n` agrees with `φ` on all nonempty finite
directed graphs.
-/

namespace OMA.S_mo_158065

open FirstOrder

/-- The first-order language of directed graphs: a single binary relation symbol and no
function or constant symbols. -/
def digraphLanguage : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The quantifier rank (maximum nesting depth of quantifiers) of a first-order
bounded formula. -/
def quantifierRank {L : FirstOrder.Language} {α : Type*} :
    ∀ {l : ℕ}, L.BoundedFormula α l → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

/-- The finite set of bound variable indices occurring in a term with no free parameters. -/
def termBoundVars {L : FirstOrder.Language} {l : ℕ} :
    L.Term (Empty ⊕ Fin l) → Finset (Fin l)
  | .var (.inl e) => e.elim
  | .var (.inr i) => {i}
  | .func _ ts => Finset.univ.biUnion fun j => termBoundVars (ts j)

/-- The finite set of bound variable indices occurring free in a bounded formula with no
free parameters. -/
def formulaBoundVars {L : FirstOrder.Language} :
    ∀ {l : ℕ}, L.BoundedFormula Empty l → Finset (Fin l)
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => termBoundVars t₁ ∪ termBoundVars t₂
  | _, .rel _ ts => Finset.univ.biUnion fun j => termBoundVars (ts j)
  | _, .imp φ ψ => formulaBoundVars φ ∪ formulaBoundVars ψ
  | _, .all φ => Finset.univ.filter fun i => Fin.castSucc i ∈ formulaBoundVars φ

/-- A bounded formula uses at most `k` variables (allowing variable reuse, i.e., belongs to
the `k`-variable fragment `FO^k`) if every subformula has at most `k` live variables, and
under every quantifier the newly bound variable together with the live variables of the
body totals at most `k` variables. -/
def usesAtMostVars (k : ℕ) {L : FirstOrder.Language} :
    ∀ {l : ℕ}, L.BoundedFormula Empty l → Prop
  | _, .falsum => True
  | _, .equal t₁ t₂ => (termBoundVars t₁ ∪ termBoundVars t₂).card ≤ k
  | _, .rel _ ts => (Finset.univ.biUnion fun j => termBoundVars (ts j)).card ≤ k
  | _, .imp φ ψ =>
      (formulaBoundVars φ ∪ formulaBoundVars ψ).card ≤ k ∧
      usesAtMostVars k φ ∧ usesAtMostVars k ψ
  | _, .all φ =>
      (insert (Fin.last _) (formulaBoundVars φ)).card ≤ k ∧
      usesAtMostVars k φ

/-- For every `n ≥ 1`, there is a 2-variable first-order sentence `φ` of quantifier rank `n`
in the language of directed graphs such that no first-order sentence `ψ` (with arbitrarily
many variables) of quantifier rank `< n` agrees with `φ` on all nonempty finite directed
graphs. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ φ : digraphLanguage.Sentence,
        quantifierRank φ = n ∧
        usesAtMostVars 2 φ ∧
        ∀ ψ : digraphLanguage.Sentence,
          quantifierRank ψ < n →
          ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (_ : digraphLanguage.Structure M),
            ¬ (M ⊨ φ ↔ M ⊨ ψ) := by
  sorry

end OMA.S_mo_158065
