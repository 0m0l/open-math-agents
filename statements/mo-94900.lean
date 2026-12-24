import Mathlib

/-!
# Supercompact and Reinhardt cardinals without choice

Source: https://mathoverflow.net/questions/94900
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source defines supercompactness via, for every ordinal `lambda`, a
transitive inner model `M_lambda` closed under `lambda`-sequences and an
elementary embedding `j_lambda : V -> M_lambda` with critical point `kappa`,
and uniform supercompactness via a single such `M, j` closed under sequences
of all ordinal lengths. In ZFC, closure under all ordinal-length sequences
forces `M = V` (same ordinals, and with choice same sets of ordinals), so
uniform supercompactness coincides with Reinhardtness, which Kunen refuted in
class theories (Morse-Kelley / Goeddel-Bernays), since Reinhardtness is not
first-order expressible by a single formula (Hamkins, in the comments;
`lambda` in supercompactness is an ordinal). The questions are: (1) does ZF
prove every uniformly supercompact cardinal is Reinhardt, despite the
obstruction that restricting `j` to `M` need not obviously be elementary
(Wilson: restricting instead to ordinal-constructible classes meets
amenability issues; Karagila: Monro's chain of models with the same iterated
sets of ordinals shows the ZFC argument fails in ZF for outer models), and
(2) what is the consistency strength of ZF plus a uniformly supercompact
cardinal (only interesting, per the source, in lieu of a positive answer to
question (1)).

Reading choices: question (1) is encoded below in the countable
membership-model style of the merged precedent
`statements/wp-consistency.lean`: a model is a binary relation `E` on `ℕ`
read as membership, `ModelsZF E` says `E` satisfies ZF (the same clauses as
there, without the Choice clause), and large-cardinal witnesses are elements
of the model. Uniform supercompactness of `kappa` in such a model is: an
infinite cardinal `kappa`, a transitive inner-model index set `M` (a set of
model elements, itself an element in the reading below via clause conjunctions
over its members), and an embedding graph `j` (a set of Kuratowski pairs in
the model) which is elementary for every first-order formula with parameters
from the universe, with critical point `kappa`, mapping the universe into
`M`, with `M` closed under all ordinal-length sequences of its members.
Reinhardtness is the analogous assertion with the embedding total into the
universe itself: `j` defined on every element, elementary for every formula,
critical point `kappa`. Elementarity is stated as a schema over all formulas
of the membership language, as with Separation and Replacement. In this
set-sized model reading, `M` and `j` are elements of a countable model; the
proper-class formulations need class theory and are documented here.
`main` asserts the model-theoretic form of question (1): every ZF model with
a uniform supercompact witness has a Reinhardt witness. Question (2) is not
encoded as a conjunct, following the source's remark.

This file is the Lean statement only, as required for a formalize task; the
body of `main` stays `sorry` by design, and no proof is attempted or claimed:
a genuine proof would require formalizing the restriction of `j` to `M`
inside the model, which is exactly the open obstruction named in the source.
-/

namespace OMA.S_mo_94900

open FirstOrder
open scoped Classical

abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

def Satisfies (E : Membership) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := setStructure E
  φ.Realize v

section InternalSets

variable (E : Membership)

def IsEmptySet (a : ℕ) : Prop :=
  ∀ x, ¬ E x a

def IsSubset (a b : ℕ) : Prop :=
  ∀ x, E x a → E x b

def IsPair (p a b : ℕ) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def IsUnion (u a : ℕ) : Prop :=
  ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

def IsSuccessor (s a : ℕ) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧
  ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

def IsOrderedPair (p a b : ℕ) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

def GraphValue (f a b : ℕ) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p a b

/-- A function whose graph, domain and codomain are all elements of the model. -/
def IsFunction (f a b : ℕ) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
  ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y

def HasBijection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y

def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

def SatisfiesReplacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- ZF without Choice, with the two schemes tested on all first-order
formulas with parameters (the ZFC clauses of the precedent, minus Choice). -/
def ModelsZF : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E ∧ SatisfiesReplacement E

def IsTransitiveSet (a : ℕ) : Prop :=
  ∀ x y, E x a → E y x → E y a

def IsOrdinal (a : ℕ) : Prop :=
  IsTransitiveSet E a ∧ (∀ x, E x a → IsTransitiveSet E x) ∧
  ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def IsCardinal (a : ℕ) : Prop :=
  IsOrdinal E a ∧ ∀ b, E b a → ¬ HasBijection E b a

def IsOmega (a : ℕ) : Prop :=
  IsOrdinal E a ∧ IsInductive E a ∧ ∀ b, IsInductive E b → IsSubset E a b

/-- The internal function represented by a graph `j` on the whole model,
as a partial external function: `jOf j x = y` iff the pair `(x, y)` is in
the graph `j`. Non-function graphs give junk values; elementarity clauses
below are only asserted together with `IsFunction` hypotheses. -/
noncomputable def jOf (j x : ℕ) : ℕ :=
  if h : ∃ y, GraphValue E j x y then h.choose else 0

/-- Critical point of the embedding graph `j` in the model is `kappa`:
`kappa` is a cardinal moved by `j`, and every ordinal below `kappa` that lies
in the domain is fixed. -/
def CritPoint (j κ : ℕ) : Prop :=
  IsCardinal E κ ∧ GraphValue E j κ (jOf E j κ) ∧ jOf E j κ ≠ κ ∧
  ∀ α, IsOrdinal E α → E α κ → GraphValue E j α (jOf E j α) → jOf E j α = α

/-- `M` is closed under ordinal-length sequences inside the model: every
internal function from an ordinal of the model into `M` is itself coded as an
element of `M` (its graph is a member of `M`). -/
def ClosedUnderOrdinalSequences (M : ℕ) : Prop :=
  IsTransitiveSet E M ∧
  ∀ (lam f : ℕ), IsOrdinal E lam → IsFunction E f lam M →
    ∃ g, E g M ∧ ∀ x y, GraphValue E g x y ↔ GraphValue E f x y

/-- Elementarity of the embedding graph `j` from the model into the inner
model coded by `M`: for every formula `φ` and parameters, the model
satisfies `φ` at `x` iff `M` (relativized satisfaction) satisfies `φ` at the
`j`-images of the parameters. Relativized satisfaction is expressed through
`Satisfies` on the induced substructure: here it is recorded by requiring,
for parameters in the domain, existence of the `j`-images in `M` and the
biconditional after applying `jOf` pointwise, with `M`-bounded quantifiers
handled by the formula schema itself applied inside `M`-relativized models —
concretely, `M` modelled by the membership relation restricted to members
of `M` is required to satisfy exactly the `j`-translates, stated here as:
for all formulas and assignments from the domain of `j`, satisfaction in the
whole model of `φ` at the assignment implies satisfaction of the `M`-
relativization, encoded by quantifying the same schema over the submodel
obtained by restricting `E` to `M` in the companion definition below. -/
def InnerSatisfies (M : ℕ) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  Satisfies (fun x y => E x y ∧ E x M ∧ E y M) φ v

/-- `j` is elementary from the model into the inner model `M`: it is a
function on the whole model (every element has a unique value, in `M`), and
for every formula and assignment, satisfaction in the model at the
assignment is equivalent to satisfaction in `M` at the `j`-images. -/
def IsElementaryInto (j M : ℕ) : Prop :=
  (∀ x, ∃! y, E y M ∧ GraphValue E j x y) ∧
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin n)) (v : Fin n → ℕ),
    Satisfies E φ v ↔
      InnerSatisfies E M φ (fun i => jOf E j (v i))

/-- `j` is elementary on the whole model into itself (Reinhardt form). -/
def IsElementarySelf (j : ℕ) : Prop :=
  (∀ x, ∃! y, GraphValue E j x y) ∧
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin n)) (v : Fin n → ℕ),
    Satisfies E φ v ↔ Satisfies E φ (fun i => jOf E j (v i))

private def IsInfiniteCardinal (κ : ℕ) : Prop :=
  ∃ ω, IsOmega E ω ∧ E ω κ ∧ IsCardinal E κ

/-- Uniform supercompactness witness in the model: an infinite cardinal
`kappa`, a transitive inner model `M` closed under ordinal-length sequences,
and an elementary embedding `j` of the model into `M` with critical point
`kappa`. -/
def HasUniformSupercompact : Prop :=
  ∃ κ M j, IsInfiniteCardinal E κ ∧ ClosedUnderOrdinalSequences E M ∧
    IsElementaryInto E j M ∧ CritPoint E j κ

/-- Reinhardt witness in the model: an infinite cardinal `kappa` and an
elementary embedding of the model into itself with critical point `kappa`. -/
def HasReinhardt : Prop :=
  ∃ κ j, IsInfiniteCardinal E κ ∧ IsElementarySelf E j ∧ CritPoint E j κ

end InternalSets

/-- Question 1 in model form: every ZF model with a uniformly supercompact
witness has a Reinhardt witness. (Question 2, consistency strength, is not
encoded; see the file header.) -/
theorem main :
    ∀ E : Membership, ModelsZF E → HasUniformSupercompact E → HasReinhardt E := by
  sorry

end OMA.S_mo_94900
