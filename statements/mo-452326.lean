import Mathlib

/-!
# Decidable expansions and finite axiomatizability over induction

Source: https://mathoverflow.net/questions/452326 (Noah Schweber, 2023-08-08; CC BY-SA).
Credit: @Toolbloxindex

For every natural number $n$ and relation $A$ on $n$-tuples of natural numbers,
Question 1 reads as follows. If $\mathfrak{N}_A$ is decidable, must there be some finite $\{+,A\}$-theory $T$ such that $T$ + the full induction scheme for $\{+,A\}$-formulas axiomatizes $Th(\mathfrak{N}_A$)?

Conventions: The domain is Lean's natural numbers, including zero, and arities include zero.
Tuples are functions from `Fin n` to the domain. The Mathlib first-order language has equality,
one binary function symbol interpreted as natural-number addition, and one relation symbol
of arity `n` interpreted by `A`. Zero and one are defined in the induction formulas as an
additive left identity and a nonzero element indecomposable under addition, respectively.
The successor term adds one, and induction ranges over all first-order formulas with a
distinguished induction variable and any finite list of universally quantified parameters.
Decidability is `ComputablePred` on the natural-number codes of true sentences obtained from
Mathlib's first-order syntax encoding. The finite theory is a `Finset` of sentences, and
axiomatization means that its union with the induction scheme has precisely the sentences of
Mathlib's `completeTheory` of the expansion as semantic consequences over nonempty models.

Not stated here: The introductory decidability and axiomatizability examples, and Question 2
about strong representability of the characteristic function of `A`, and the proposed
counterexample construction in the comments.
-/

namespace OMA.S_mo_452326

open FirstOrder

/-- The first-order language with binary addition and one relation symbol of arity `n`. -/
def expansionLanguage (n : ℕ) : FirstOrder.Language where
  Functions k := { _symbol : Unit // k = 2 }
  Relations k := { _symbol : Unit // k = n }

/-- The interpretation on the natural numbers with ordinary addition and relation `A`. -/
abbrev natExpansion {n : ℕ} (A : Set (Fin n → ℕ)) :
    (expansionLanguage n).Structure ℕ where
  funMap f args := args (f.2.symm ▸ (0 : Fin 2)) + args (f.2.symm ▸ (1 : Fin 2))
  RelMap r args := (r.2 ▸ args) ∈ A

/-- The complete first-order theory of the standard expansion by `A`. -/
def expansionTheory {n : ℕ} (A : Set (Fin n → ℕ)) : (expansionLanguage n).Theory :=
  letI := natExpansion A
  (expansionLanguage n).completeTheory ℕ

/-- The natural-number code of a sentence, using Mathlib's first-order syntax encoding. -/
def sentenceCode {n : ℕ} (φ : (expansionLanguage n).Sentence) : ℕ :=
  letI : Encodable (Σ k, (expansionLanguage n).Functions k) :=
    inferInstanceAs (Encodable (Σ k : ℕ, { _symbol : Unit // k = 2 }))
  letI : Encodable (Σ k, (expansionLanguage n).Relations k) :=
    inferInstanceAs (Encodable (Σ k : ℕ, { _symbol : Unit // k = n }))
  Encodable.encode φ.listEncode

/-- The term for the sum of two terms in the expansion language. -/
def addTerm {n : ℕ} {α : Type} (x y : (expansionLanguage n).Term α) :
    (expansionLanguage n).Term α :=
  .func (l := 2) ⟨(), rfl⟩ ![x, y]

/-- The formula saying that the term is a left identity for addition. -/
noncomputable def isZero {n : ℕ} {α : Type} (t : (expansionLanguage n).Term α) :
    (expansionLanguage n).Formula α :=
  Language.Formula.iAlls Unit <|
    let y : (expansionLanguage n).Term (α ⊕ Unit) := .var (Sum.inr ())
    (addTerm (t.relabel Sum.inl) y).equal y

/-- The formula saying that the term is nonzero and cannot be a sum of two nonzero elements. -/
noncomputable def isOne {n : ℕ} {α : Type} (t : (expansionLanguage n).Term α) :
    (expansionLanguage n).Formula α :=
  (isZero t).not ⊓
    (Language.Formula.iAlls (Fin 2) <|
      let x : (expansionLanguage n).Term (α ⊕ Fin 2) := .var (Sum.inr 0)
      let y : (expansionLanguage n).Term (α ⊕ Fin 2) := .var (Sum.inr 1)
      ((addTerm x y).equal (t.relabel Sum.inl)).imp (isZero x ⊔ isZero y))

/-- The universally closed induction instance for a formula with `k` parameters. -/
noncomputable def inductionAxiom {n k : ℕ} (φ : (expansionLanguage n).Formula (Fin k ⊕ Unit)) :
    (expansionLanguage n).Sentence :=
  let instantiate {α : Type} (p : Fin k → α) (t : (expansionLanguage n).Term α) :
      (expansionLanguage n).Formula α :=
    φ.subst (fun
      | Sum.inl i => .var (p i)
      | Sum.inr _ => t)
  Language.Formula.iAlls (Fin k) <|
    Language.Formula.iAlls (Fin 2) <|
      let params : Fin k → (Empty ⊕ Fin k) ⊕ Fin 2 := fun i => Sum.inl (Sum.inr i)
      let zero : (expansionLanguage n).Term ((Empty ⊕ Fin k) ⊕ Fin 2) := .var (Sum.inr 0)
      let one : (expansionLanguage n).Term ((Empty ⊕ Fin k) ⊕ Fin 2) := .var (Sum.inr 1)
      let step := Language.Formula.iAlls Unit <|
        let x := Language.Term.var (L := expansionLanguage n) (Sum.inr ())
        ((instantiate (Sum.inl ∘ params) x).imp
          (instantiate (Sum.inl ∘ params) (addTerm x (one.relabel Sum.inl))))
      let conclusion := Language.Formula.iAlls Unit <|
        instantiate (Sum.inl ∘ params) (.var (Sum.inr ()))
      ((isZero zero ⊓ isOne one).imp (((instantiate params zero) ⊓ step).imp conclusion))

/-- All induction instances for formulas in the expansion language, with parameters allowed. -/
def inductionTheory (n : ℕ) : (expansionLanguage n).Theory :=
  {σ | ∃ (k : ℕ) (φ : (expansionLanguage n).Formula (Fin k ⊕ Unit)), σ = inductionAxiom φ}

theorem main :
  ∀ (n : ℕ) (A : Set (Fin n → ℕ)),
    (ComputablePred (fun c : ℕ => ∃ φ ∈ expansionTheory A, sentenceCode φ = c) →
      ∃ T : Finset (expansionLanguage n).Sentence,
        ∀ φ : (expansionLanguage n).Sentence,
          (((↑T : (expansionLanguage n).Theory) ∪ inductionTheory n) ⊨ᵇ φ ↔
            φ ∈ expansionTheory A)) := by
  sorry

end OMA.S_mo_452326
