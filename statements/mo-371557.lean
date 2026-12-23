import Mathlib

/-!
# Is the collection scheme provable in ZF-Regularity?

Source https://mathoverflow.net/questions/371557, asked by Zuhair Al-Johar.
Credit @evnsnclr
-/

namespace OMA.S_mo_371557

open FirstOrder
open scoped FirstOrder

inductive SetRelation : ℕ → Type
  | mem : SetRelation 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := SetRelation

-- Bound variables are numbered in the order their quantifiers are introduced.
def mem {α : Type} {k : ℕ} (x y : Fin k) : setLanguage.BoundedFormula α k :=
  Language.Relations.boundedFormula₂ SetRelation.mem (.var (.inr x)) (.var (.inr y))

def equal {α : Type} {k : ℕ} (x y : Fin k) : setLanguage.BoundedFormula α k :=
  .equal (.var (.inr x)) (.var (.inr y))

def extensionality : setLanguage.Sentence :=
  ∀' ∀' ((∀' (mem 2 0 ⇔ mem 2 1)) ⟹ equal 0 1)

def emptySet : setLanguage.Sentence :=
  ∃' ∀' (mem 1 0).not

def pairing : setLanguage.Sentence :=
  ∀' ∀' ∃' ∀' (mem 3 2 ⇔ (equal 3 0 ⊔ equal 3 1))

def union : setLanguage.Sentence :=
  ∀' ∃' ∀' (mem 2 1 ⇔ (∃' (mem 3 0 ⊓ mem 2 3)))

def powerSet : setLanguage.Sentence :=
  ∀' ∃' ∀' (mem 2 1 ⇔ (∀' (mem 3 2 ⟹ mem 3 0)))

def infinity : setLanguage.Sentence :=
  ∃' ((∃' (mem 1 0 ⊓ (∀' (mem 2 1).not))) ⊓
    (∀' (mem 1 0 ⟹ ∃' (mem 2 0 ⊓ (∀' (mem 3 2 ⇔ (mem 3 1 ⊔ equal 3 1)))))))

/-- Insert the displayed arguments in the surrounding scope, leaving the parameters free. -/
def withArguments {n r k : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin r))
    (args : Fin r → Fin k) : setLanguage.BoundedFormula (Fin n) k :=
  Language.BoundedFormula.relabel (Sum.map id args) φ

def closeParameters {n : ℕ} (φ : setLanguage.Formula (Fin n)) : setLanguage.Sentence :=
  (Language.BoundedFormula.relabel Sum.inr φ).alls

def separationInstance {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 1)) :
    setLanguage.Sentence :=
  closeParameters (∀' ∃' ∀' (mem 2 1 ⇔ (mem 2 0 ⊓ withArguments φ ![2])))

def replacementInstance {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2)) :
    setLanguage.Sentence :=
  closeParameters (∀'
    ((∀' (mem 1 0 ⟹ ∃'
      (withArguments φ ![1, 2] ⊓ (∀' (withArguments φ ![1, 3] ⟹ equal 3 2))))) ⟹
    (∃' ∀' (mem 2 1 ⇔ (∃' (mem 3 0 ⊓ withArguments φ ![3, 2]))))))

def collectionInstance {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2)) :
    setLanguage.Sentence :=
  closeParameters (∀' ∃' ∀' (mem 2 0 ⟹
    (∃' withArguments φ ![2, 3]) ⟹ (∃' (mem 3 1 ⊓ withArguments φ ![2, 3]))))

def zfWithoutRegularity : setLanguage.Theory :=
  {extensionality, emptySet, pairing, union, powerSet, infinity} ∪
    {σ | ∃ (n : ℕ) (φ : setLanguage.Formula (Fin n ⊕ Fin 1)), σ = separationInstance φ} ∪
    {σ | ∃ (n : ℕ) (φ : setLanguage.Formula (Fin n ⊕ Fin 2)), σ = replacementInstance φ}

/--
Does every model of ZF with Regularity omitted satisfy every instance of Collection?
This uses the model formulation in the final sentence of Zuhair Al-Johar’s question
at https://mathoverflow.net/questions/371557. First-order completeness identifies
the entailment of each sentence with its provability. Mathlib's sentence entailment
applies to nonempty models in any universe.

The title specifies ZF minus Regularity. The theory consists of Extensionality, Empty
Set, Pairing, Union, Power Set, Infinity, Separation, and Replacement. The second
paragraph specifies Replacement in the unique-output form. Membership is the only
nonlogical symbol, and equality is logical. The first paragraph quantifies over every
formula that does not use the collecting set variable. The two displayed arguments
are x and y, and any finite tuple of additional set parameters is universally closed
outside the quantifiers over A and B. A parameter can take the value of A. An x in A
with no witness imposes no requirement on B.

Lean checks matched the six individual axioms and the three scheme encodings to
their ordinary quantified semantics for arbitrary membership interpretations.
Finite controls compared the displayed Collection quantifiers with the condition that
some B meets every nonempty witness set for x in A. Exhaustive enumeration agreed
for all 4 membership and predicate table pairs on one element and all 256 on two.
-/
theorem main :
    ∀ (n : ℕ) (φ : setLanguage.Formula (Fin n ⊕ Fin 2)),
      zfWithoutRegularity ⊨ᵇ collectionInstance φ := by
  sorry

end OMA.S_mo_371557
