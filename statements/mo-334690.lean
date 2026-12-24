import Mathlib

/-!
Source: https://mathoverflow.net/questions/334690

The question asks whether replacing separation and replacement in first-order ZFC by single
second-order axioms adds first-order theorems, whether proofs can be translated effectively,
and whether the same construction works for PA and more general theories. In comment 836144 the
author selects the NBG-like version with predicative comprehension. We allow formulas with
relation parameters and individual parameters in comprehension, with quantification over
individuals only. Second-order quantifiers have Henkin semantics. No global choice is added.

More generally, start with an arbitrary first-order theory of unchanged axioms and a family of
elementary matrices with relation placeholders. The first-order schemata consist of the
universal closures of all simultaneous first-order formula substitutions into the matrices.
The second-order axioms universally quantify over the corresponding relation variables.
The two theories have exactly the same first-order consequences. In particular, the set
matrices below express separation and replacement, and the arithmetic matrix expresses
induction. The general construction permits finite families, including these two examples.

The consequence claim is stated in model semantics. For proofs, first-order completeness
identifies the first-order consequences with the theorems of a complete first-order calculus,
and soundness of the predicative Henkin calculus puts its first-order theorems among the
Henkin consequences. We state these proof-calculus contracts explicitly for the algorithm.
The source's conversion question asks for an effective algorithm. The theorem supplies a
partial recursive search which halts on every valid second-order proof of a first-order
sentence and returns a valid first-order proof of that sentence. The input may use any
computable proof presentation satisfying the stated soundness and completeness conditions.
For ZFC and PA one can use certified finite first-order derivations, with each schema step
carrying the substituted formula and a finite list of its parameters. Choosing a different
order for the universal closure of parameters preserves its truth in every model.
-/

namespace OMA.S_mo_334690

open FirstOrder FirstOrder.Language

/-- The ordinary symbols of `L` and a supply of relation placeholders of each arity. -/
def WithPreds (L : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  ⟨L.Functions, fun n => L.Relations n ⊕ ℕ⟩

abbrev RelAssignment (M : Type) := ∀ n : ℕ, ℕ → Set (Fin n → M)

/-- Interpret the extra relation symbols using the designated relations. -/
abbrev expand {L : FirstOrder.Language.{0, 0}} {M : Type} (s : L.Structure M) (R : RelAssignment M) :
    (WithPreds L).Structure M where
  funMap := s.funMap
  RelMap := fun {n} r => Sum.elim s.RelMap (fun j xs => xs ∈ R n j) r

def lowerTerm {L : FirstOrder.Language.{0, 0}} {α : Type} : (WithPreds L).Term α → L.Term α
  | .var x => .var x
  | .func f ts => .func f fun i => lowerTerm (ts i)

def translatedTerm {L : FirstOrder.Language.{0, 0}} {α β : Type} {n : ℕ}
    (t : (WithPreds L).Term (β ⊕ Fin n)) : L.Term ((α ⊕ β) ⊕ Fin n) :=
  (lowerTerm t).relabel (Sum.map Sum.inr id)

/-- The substitution formulas have parameter variables in `α` and arguments in `Fin k`.
Original free variables stay in `β`. The relabel at a placeholder atom restores the
surrounding bound variables after capture-avoiding substitution of the argument terms. -/
def replace {L : FirstOrder.Language.{0, 0}} {α β : Type}
    (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) :
    ∀ {n}, (WithPreds L).BoundedFormula β n → L.BoundedFormula (α ⊕ β) n
  | _, .falsum => .falsum
  | _, .equal t u => .equal (translatedTerm t) (translatedTerm u)
  | _, .rel (.inl r) ts => .rel r fun i => translatedTerm (ts i)
  | _, .rel (.inr j) ts =>
      BoundedFormula.relabel id
        ((σ _ j).subst (Sum.elim (Term.var ∘ Sum.inl ∘ Sum.inl)
          (fun i => translatedTerm (ts i))))
  | _, .imp p q => (replace σ p).imp (replace σ q)
  | _, .all p => (replace σ p).all

/-- Close all the free individual variables that occur. -/
noncomputable def close {L : FirstOrder.Language.{0, 0}} {α : Type} (φ : L.Formula α) :
    L.Sentence := by
  classical
  exact (Formula.relabel Sum.inr (φ.restrictFreeVar id)).iAlls φ.freeVarFinset

/-- The unchanged axioms and every first-order formula instance of each schema. -/
def firstTheory {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (S : (WithPreds L).Theory) :
    L.Theory :=
  T ∪ { ψ | ∃ φ ∈ S, ∃ (α : Type) (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)),
    ψ = close (replace σ φ) }

/-- An allowed relation domain at each arity. -/
abbrev RelationDomains (M : Type) := ∀ n : ℕ, Set (Set (Fin n → M))

def Allowed {M : Type} (D : RelationDomains M) (R : RelAssignment M) : Prop :=
  ∀ n j, R n j ∈ D n

/-- Predicative comprehension. The matrix is first order in the expanded language.
Its extra predicates are parameters from the Henkin domains. -/
def PredComprehension {L : FirstOrder.Language.{0, 0}} {M : Type} (s : L.Structure M)
    (D : RelationDomains M) : Prop :=
  ∀ (R : RelAssignment M), Allowed D R →
    ∀ (α : Type) (k : ℕ) (φ : (WithPreds L).Formula (α ⊕ Fin k)) (a : α → M),
      {xs | @Formula.Realize (WithPreds L) M (expand s R) _ φ (Sum.elim a xs)} ∈ D k

/-- Each relation sort is nonempty, comprehension holds, and the matrices hold under
every assignment from the relation sorts. Set or arithmetic axioms in `T` are unchanged. -/
def HenkinModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (S : (WithPreds L).Theory)
    {M : Type} (s : L.Structure M) (D : RelationDomains M) : Prop :=
  (∀ φ ∈ T, @Sentence.Realize L M s φ) ∧
  (∀ k, (D k).Nonempty) ∧ PredComprehension s D ∧
  ∀ R : RelAssignment M, Allowed D R →
    ∀ φ ∈ S, @Sentence.Realize (WithPreds L) M (expand s R) φ

def HenkinConsequence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (S : (WithPreds L).Theory)
    (ψ : L.Sentence) : Prop :=
  ∀ (M : Type) (_ : Nonempty M) (s : L.Structure M) (D : RelationDomains M),
    HenkinModel T S s D → @Sentence.Realize L M s ψ

/-- The translator only needs a computable checker for first-order proof codes and a
computable extraction of the sentence code from a second-order proof. For an accepted
second-order proof with a first-order conclusion, the extraction returns that conclusion.
The first-order presentation is sound and complete, and the second-order presentation is
sound for Henkin models. -/
def EffectiveTranslation {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (S : (WithPreds L).Theory) :
    Prop :=
  ∀ (sentence : ℕ → L.Sentence) (check : ℕ → ℕ → Bool) (conclusion : ℕ → Option ℕ),
    Computable₂ check → Computable conclusion →
    (∀ c, (∃ q, check c q = true) ↔ firstTheory T S ⊨ᵇ sentence c) →
    (∀ p c, conclusion p = some c → HenkinConsequence T S (sentence c)) →
    ∃ translate : ℕ →. ℕ, Partrec translate ∧
      ∀ p c, conclusion p = some c →
        (translate p).Dom ∧ ∀ q ∈ translate p, check c q = true

inductive SetRel : ℕ → Type where
  | mem : SetRel 2

def setLanguage : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, SetRel⟩

def bound {L : FirstOrder.Language.{0, 0}} {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) :=
  .var (.inr i)

def member {L : FirstOrder.Language.{0, 0}} (r : L.Relations 2) {n : ℕ} (i j : Fin n) :
    L.BoundedFormula Empty n :=
  r.boundedFormula₂ (bound i) (bound j)

abbrev inSet {n : ℕ} (i j : Fin n) : setLanguage.BoundedFormula Empty n :=
  member (L := setLanguage) SetRel.mem i j

abbrev inMatrix {n : ℕ} (i j : Fin n) : (WithPreds setLanguage).BoundedFormula Empty n :=
  member (L := WithPreds setLanguage) (Sum.inl SetRel.mem) i j

def same {L : FirstOrder.Language.{0, 0}} {n : ℕ} (i j : Fin n) : L.BoundedFormula Empty n :=
  .equal (bound i) (bound j)

/-- Extensionality, empty set, pairing, union, power set, infinity, foundation, and choice.
Choice is given in its disjoint-family form. -/
def setCore : setLanguage.Theory := {
  (((inSet (n := 3) 2 0).iff (inSet 2 1)).all.imp (same 0 1)).all.all,
  ((inSet (n := 2) 1 0).not.all).ex,
  (((inSet (n := 4) 3 2).iff (same 3 0 ⊔ same 3 1)).all.ex).all.all,
  (((inSet (n := 3) 2 1).iff ((inSet (n := 4) 3 0 ⊓ inSet 2 3).ex)).all.ex).all,
  (((inSet (n := 3) 2 1).iff (((inSet (n := 4) 3 2).imp (inSet 3 0)).all)).all.ex).all,
  (((inSet (n := 2) 1 0 ⊓ (inSet (n := 3) 2 1).not.all).ex) ⊓
    (((inSet (n := 2) 1 0).imp
      ((inSet (n := 3) 2 0) ⊓
        ((inSet (n := 4) 3 2).iff (inSet 3 1 ⊔ same 3 1)).all).ex).all)).ex,
  (((inSet (n := 2) 1 0).ex).imp
    (inSet (n := 2) 1 0 ⊓ ((inSet (n := 3) 2 0).imp (inSet 2 1).not).all).ex).all,
  (((((inSet (n := 2) 1 0).imp (inSet (n := 3) 2 1).ex).all) ⊓
    (((inSet (n := 4) 1 0 ⊓ inSet 2 0 ⊓ inSet 3 1 ⊓ inSet 3 2).imp
      (same 1 2)).all.all.all)).imp
    (((inSet (n := 3) 2 0).imp
      (inSet (n := 4) 3 2 ⊓ inSet 3 1 ⊓
        ((inSet (n := 5) 4 2 ⊓ inSet 4 1).imp (same 4 3)).all).ex).all.ex)).all
}

def separation : (WithPreds setLanguage).Sentence :=
  (((inMatrix (n := 3) 2 1).iff
    (inMatrix 2 0 ⊓ Relations.boundedFormula₁ (L := WithPreds setLanguage) (Sum.inr 0) (bound 2))).all.ex).all

def repGraph {n : ℕ} (i j : Fin n) : (WithPreds setLanguage).BoundedFormula Empty n :=
  member (L := WithPreds setLanguage) (Sum.inr 0) i j

def replacement : (WithPreds setLanguage).Sentence :=
  (((inMatrix (n := 2) 1 0).imp
    (repGraph (n := 3) 1 2 ⊓
      ((repGraph (n := 4) 1 3).imp (same 3 2)).all).ex).all.imp
    (((inMatrix (n := 3) 2 1).iff
      ((inMatrix (n := 4) 3 0 ⊓ repGraph 3 2).ex)).all.ex)).all

def setMatrices : (WithPreds setLanguage).Theory := {separation, replacement}

inductive ArithFun : ℕ → Type where
  | zero : ArithFun 0
  | succ : ArithFun 1
  | add : ArithFun 2
  | mul : ArithFun 2

def arithLanguage : FirstOrder.Language.{0, 0} := ⟨ArithFun, fun _ => Empty⟩

def zeroTerm {α : Type} : arithLanguage.Term α := .func .zero finZeroElim

def succTerm {α : Type} (x : arithLanguage.Term α) : arithLanguage.Term α :=
  .func .succ ![x]

def addTerm {α : Type} (x y : arithLanguage.Term α) : arithLanguage.Term α :=
  .func .add ![x, y]

def mulTerm {α : Type} (x y : arithLanguage.Term α) : arithLanguage.Term α :=
  .func .mul ![x, y]

def arithCore : arithLanguage.Theory := {
  ((BoundedFormula.equal (succTerm (bound (n := 1) 0)) zeroTerm).not).all,
  ((BoundedFormula.equal (succTerm (bound (n := 2) 0)) (succTerm (bound 1))).imp
    (same 0 1)).all.all,
  (BoundedFormula.equal (addTerm (bound (n := 1) 0) zeroTerm) (bound 0)).all,
  (BoundedFormula.equal (addTerm (bound (n := 2) 0) (succTerm (bound 1)))
    (succTerm (addTerm (bound 0) (bound 1)))).all.all,
  (BoundedFormula.equal (mulTerm (bound (n := 1) 0) zeroTerm) zeroTerm).all,
  (BoundedFormula.equal (mulTerm (bound (n := 2) 0) (succTerm (bound 1)))
    (addTerm (mulTerm (bound 0) (bound 1)) (bound 0))).all.all
}

def indPred {n : ℕ} (t : (WithPreds arithLanguage).Term (Empty ⊕ Fin n)) :
    (WithPreds arithLanguage).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (L := WithPreds arithLanguage) (Sum.inr 0) t

def inductionMatrix : (WithPreds arithLanguage).Sentence :=
  ((indPred (.func ArithFun.zero finZeroElim)) ⊓ ((indPred (bound (n := 1) 0)).imp
    (indPred (.func ArithFun.succ ![bound 0]))).all).imp (indPred (bound (n := 1) 0)).all

def arithMatrices : (WithPreds arithLanguage).Theory := {inductionMatrix}

def Conservative {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (S : (WithPreds L).Theory) : Prop :=
  ∀ ψ : L.Sentence, HenkinConsequence T S ψ ↔ firstTheory T S ⊨ᵇ ψ

theorem main :
    (Conservative setCore setMatrices ∧ EffectiveTranslation setCore setMatrices) ∧
    (Conservative arithCore arithMatrices ∧ EffectiveTranslation arithCore arithMatrices) ∧
    ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (S : (WithPreds L).Theory),
      Conservative T S ∧ EffectiveTranslation T S := by
  sorry

end OMA.S_mo_334690
