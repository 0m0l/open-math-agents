import Mathlib.Data.Finset.Basic

/-!
# MathOverflow 430719: Characterizing finiteness via countable choice and small sets

Given an infinite set `X`, an `X`-small sequence is an `ω`-indexed sequence of nonempty sets
`(A_i)_{i ∈ ω}` such that for some finite `n ∈ ω`, no `A_i` surjects onto `X^n`. The theorem
states that the first-order theory `ZF` together with the existence of an infinite
Dedekind-finite set `X` such that every `X`-small sequence has a choice function is consistent.
-/

namespace OMA.S_mo_430719

/-- First-order formulas in the language `{∈}` of set theory with equality and variables `ℕ`. -/
inductive Formula : Type
  | bot : Formula
  | eq : ℕ → ℕ → Formula
  | mem : ℕ → ℕ → Formula
  | imp : Formula → Formula → Formula
  | all : ℕ → Formula → Formula

/-- Negation `¬ φ`. -/
def fnot (φ : Formula) : Formula :=
  Formula.imp φ Formula.bot

/-- Disjunction `φ ∨ ψ`. -/
def for_ (φ ψ : Formula) : Formula :=
  Formula.imp (fnot φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
def fand (φ ψ : Formula) : Formula :=
  fnot (Formula.imp φ (fnot ψ))

/-- Biconditional `φ ↔ ψ`. -/
def fiff (φ ψ : Formula) : Formula :=
  fand (Formula.imp φ ψ) (Formula.imp ψ φ)

/-- Existential quantifier `∃ x, φ`. -/
def fex (x : ℕ) (φ : Formula) : Formula :=
  fnot (Formula.all x (fnot φ))

/-- Finite set of free variables of a formula. -/
def freeVars : Formula → Finset ℕ
  | Formula.bot => ∅
  | Formula.eq x y => {x, y}
  | Formula.mem x y => {x, y}
  | Formula.imp φ ψ => freeVars φ ∪ freeVars ψ
  | Formula.all x φ => (freeVars φ).erase x

/-- A first-order sentence is a formula with no free variables. -/
def IsSentence (φ : Formula) : Prop :=
  freeVars φ = ∅

/-- Whether variable `y` is free for (substitutable for) `x` in `φ`. -/
def FreeFor (x y : ℕ) : Formula → Prop
  | Formula.bot => True
  | Formula.eq _ _ => True
  | Formula.mem _ _ => True
  | Formula.imp φ ψ => FreeFor x y φ ∧ FreeFor x y ψ
  | Formula.all z φ => x = z ∨ x ∉ freeVars φ ∨ (y ≠ z ∧ FreeFor x y φ)

/-- Substitution of variable `y` for free occurrences of variable `x` in `φ`. -/
def substVar (x y : ℕ) : Formula → Formula
  | Formula.bot => Formula.bot
  | Formula.eq u v => Formula.eq (if u = x then y else u) (if v = x then y else v)
  | Formula.mem u v => Formula.mem (if u = x then y else u) (if v = x then y else v)
  | Formula.imp φ ψ => Formula.imp (substVar x y φ) (substVar x y ψ)
  | Formula.all z φ => if z = x then Formula.all z φ else Formula.all z (substVar x y φ)

/-- Universal closure of a formula over a list of variables. -/
def closeList : List ℕ → Formula → Formula
  | [], φ => φ
  | x :: xs, φ => Formula.all x (closeList xs φ)

/-- Complete Hilbert-style classical first-order derivability with equality from `T`. -/
inductive Provable (T : Set Formula) : Formula → Prop
  | ax {φ : Formula} : φ ∈ T → Provable T φ
  | kAx (φ ψ : Formula) : Provable T (Formula.imp φ (Formula.imp ψ φ))
  | sAx (φ ψ χ : Formula) :
      Provable T (Formula.imp (Formula.imp φ (Formula.imp ψ χ))
        (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)))
  | dne (φ : Formula) : Provable T (Formula.imp (fnot (fnot φ)) φ)
  | allImp (x : ℕ) (φ ψ : Formula) :
      Provable T (Formula.imp (Formula.all x (Formula.imp φ ψ))
        (Formula.imp (Formula.all x φ) (Formula.all x ψ)))
  | allIntro (x : ℕ) (φ : Formula) :
      x ∉ freeVars φ → Provable T (Formula.imp φ (Formula.all x φ))
  | allElim (x y : ℕ) (φ : Formula) :
      FreeFor x y φ → Provable T (Formula.imp (Formula.all x φ) (substVar x y φ))
  | eqRefl (x : ℕ) : Provable T (Formula.eq x x)
  | eqSubstEqL (x y z : ℕ) :
      Provable T (Formula.imp (Formula.eq x y) (Formula.imp (Formula.eq x z) (Formula.eq y z)))
  | eqSubstEqR (x y z : ℕ) :
      Provable T (Formula.imp (Formula.eq x y) (Formula.imp (Formula.eq z x) (Formula.eq z y)))
  | eqSubstMemL (x y z : ℕ) :
      Provable T (Formula.imp (Formula.eq x y) (Formula.imp (Formula.mem x z) (Formula.mem y z)))
  | eqSubstMemR (x y z : ℕ) :
      Provable T (Formula.imp (Formula.eq x y) (Formula.imp (Formula.mem z x) (Formula.mem z y)))
  | mp {φ ψ : Formula} : Provable T (Formula.imp φ ψ) → Provable T φ → Provable T ψ
  | gen (x : ℕ) {φ : Formula} : Provable T φ → Provable T (Formula.all x φ)

/-- Syntactic first-order consistency of a theory `T`. -/
def IsConsistent (T : Set Formula) : Prop :=
  ¬ Provable T Formula.bot

/-- Predicate `e = ∅`, using bound variable `b`. -/
def isEmptyF (e b : ℕ) : Formula :=
  Formula.all b (fnot (Formula.mem b e))

/-- Predicate `s = a ∪ {a}`, using bound variable `b`. -/
def isSuccF (a s b : ℕ) : Formula :=
  Formula.all b (fiff (Formula.mem b s) (for_ (Formula.mem b a) (Formula.eq b a)))

/-- Predicate that `i` is inductive (`∅ ∈ i` and `∀ a ∈ i, a ∪ {a} ∈ i`). -/
def isInductiveF (i b : ℕ) : Formula :=
  fand
    (fex b (fand (isEmptyF b (b + 1)) (Formula.mem b i)))
    (Formula.all b (Formula.imp (Formula.mem b i)
      (fex (b + 1) (fand (isSuccF b (b + 1) (b + 2)) (Formula.mem (b + 1) i)))))

/-- Predicate that `w` is the set `ω` of finite von Neumann ordinals (smallest inductive set). -/
def isOmegaF (w b : ℕ) : Formula :=
  fand (isInductiveF w b)
    (Formula.all b (Formula.imp (Formula.mem b w)
      (Formula.all (b + 1) (Formula.imp (isInductiveF (b + 1) (b + 2))
        (Formula.mem b (b + 1))))))

/-- Axiom of Extensionality. -/
def axExt : Formula :=
  Formula.all 0 (Formula.all 1
    (Formula.imp (Formula.all 2 (fiff (Formula.mem 2 0) (Formula.mem 2 1))) (Formula.eq 0 1)))

/-- Axiom of Empty Set. -/
def axEmpty : Formula :=
  fex 0 (isEmptyF 0 1)

/-- Axiom of Pairing. -/
def axPair : Formula :=
  Formula.all 0 (Formula.all 1 (fex 2 (Formula.all 3
    (fiff (Formula.mem 3 2) (for_ (Formula.eq 3 0) (Formula.eq 3 1))))))

/-- Axiom of Union. -/
def axUnion : Formula :=
  Formula.all 0 (fex 1 (Formula.all 2
    (fiff (Formula.mem 2 1) (fex 3 (fand (Formula.mem 3 0) (Formula.mem 2 3))))))

/-- Axiom of Power Set. -/
def axPow : Formula :=
  Formula.all 0 (fex 1 (Formula.all 2
    (fiff (Formula.mem 2 1)
      (Formula.all 3 (Formula.imp (Formula.mem 3 2) (Formula.mem 3 0))))))

/-- Axiom of Infinity. -/
def axInf : Formula :=
  fex 0 (isInductiveF 0 1)

/-- Axiom of Regularity (Foundation). -/
def axReg : Formula :=
  Formula.all 0 (Formula.imp (fex 1 (Formula.mem 1 0))
    (fex 1 (fand (Formula.mem 1 0)
      (fnot (fex 2 (fand (Formula.mem 2 0) (Formula.mem 2 1)))))))

/-- Instance of the Axiom Schema of Separation. -/
def axSep (φ : Formula) (x y z : ℕ) (ps : List ℕ) : Formula :=
  closeList ps (Formula.all x (fex y (Formula.all z
    (fiff (Formula.mem z y) (fand (Formula.mem z x) φ)))))

/-- Instance of the Axiom Schema of Replacement. -/
def axRep (φ : Formula) (x u v v' y : ℕ) (ps : List ℕ) : Formula :=
  closeList ps (Formula.all x (Formula.imp
    (Formula.all u (Formula.imp (Formula.mem u x)
      (Formula.all v (Formula.all v'
        (Formula.imp (fand φ (substVar v v' φ)) (Formula.eq v v'))))))
    (fex y (Formula.all v
      (fiff (Formula.mem v y) (fex u (fand (Formula.mem u x) φ)))))))

/-- Full first-order Zermelo-Fraenkel set theory `ZF` without Choice. -/
def zfTheory : Set Formula :=
  {axExt, axEmpty, axPair, axUnion, axPow, axInf, axReg} ∪
  {σ | ∃ (φ : Formula) (x y z : ℕ) (ps : List ℕ),
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ y ∉ freeVars φ ∧ IsSentence (axSep φ x y z ps) ∧
    σ = axSep φ x y z ps} ∪
  {σ | ∃ (φ : Formula) (x u v v' y : ℕ) (ps : List ℕ),
    x ≠ u ∧ x ≠ v ∧ x ≠ v' ∧ x ≠ y ∧ u ≠ v ∧ u ≠ v' ∧ u ≠ y ∧ v ≠ v' ∧ v ≠ y ∧ v' ≠ y ∧
    v' ∉ freeVars φ ∧ y ∉ freeVars φ ∧ FreeFor v v' φ ∧
    IsSentence (axRep φ x u v v' y ps) ∧ σ = axRep φ x u v v' y ps}

/-- Unordered pair predicate `p = {a, c}`. -/
def isUPairF (a c p b0 : ℕ) : Formula :=
  Formula.all b0 (fiff (Formula.mem b0 p) (for_ (Formula.eq b0 a) (Formula.eq b0 c)))

/-- Kuratowski ordered pair predicate `p = {{a}, {a, c}}`. -/
def isOPairF (a c p b0 : ℕ) : Formula :=
  fex b0 (fex (b0 + 1) (fand (isUPairF a a b0 (b0 + 2))
    (fand (isUPairF a c (b0 + 1) (b0 + 2)) (isUPairF b0 (b0 + 1) p (b0 + 2)))))

/-- Membership of an ordered pair `(a, c) ∈ f`. -/
def mapsToF (f a c b0 : ℕ) : Formula :=
  fex b0 (fand (isOPairF a c b0 (b0 + 1)) (Formula.mem b0 f))

/-- Predicate that `f` is a function with domain `d`. -/
def isFuncDomF (f d b0 : ℕ) : Formula :=
  fand
    (Formula.all b0 (Formula.imp (Formula.mem b0 f)
      (fex (b0 + 1) (fex (b0 + 2) (fand (Formula.mem (b0 + 1) d)
        (isOPairF (b0 + 1) (b0 + 2) b0 (b0 + 3)))))))
    (Formula.all b0 (Formula.imp (Formula.mem b0 d)
      (fex (b0 + 1) (fand (mapsToF f b0 (b0 + 1) (b0 + 3))
        (Formula.all (b0 + 2) (Formula.imp (mapsToF f b0 (b0 + 2) (b0 + 3))
          (Formula.eq (b0 + 2) (b0 + 1))))))))

/-- Predicate that `f` is a function from `d` to `c`. -/
def isFuncF (f d c b0 : ℕ) : Formula :=
  fand (isFuncDomF f d b0)
    (Formula.all b0 (Formula.all (b0 + 1)
      (Formula.imp (fand (Formula.mem b0 d) (mapsToF f b0 (b0 + 1) (b0 + 2)))
        (Formula.mem (b0 + 1) c))))

/-- Predicate that `f` is an injective function from `d` to `c`. -/
def isInjF (f d c b0 : ℕ) : Formula :=
  fand (isFuncF f d c b0)
    (Formula.all b0 (Formula.all (b0 + 1) (Formula.all (b0 + 2)
      (Formula.imp
        (fand (Formula.mem b0 d) (fand (Formula.mem (b0 + 1) d)
          (fand (mapsToF f b0 (b0 + 2) (b0 + 3)) (mapsToF f (b0 + 1) (b0 + 2) (b0 + 3)))))
        (Formula.eq b0 (b0 + 1))))))

/-- Predicate that `f` is a surjective function from `d` onto `c`. -/
def isSurjF (f d c b0 : ℕ) : Formula :=
  fand (isFuncF f d c b0)
    (Formula.all (b0 + 1) (Formula.imp (Formula.mem (b0 + 1) c)
      (fex b0 (fand (Formula.mem b0 d) (mapsToF f b0 (b0 + 1) (b0 + 2))))))

/-- Predicate that `f` is a bijection from `d` onto `c`. -/
def isBijF (f d c b0 : ℕ) : Formula :=
  fand (isInjF f d c b0)
    (Formula.all (b0 + 1) (Formula.imp (Formula.mem (b0 + 1) c)
      (fex b0 (fand (Formula.mem b0 d) (mapsToF f b0 (b0 + 1) (b0 + 2))))))

/-- Predicate that `x` is infinite (not in bijection with any `n ∈ w`, where `w = ω`). -/
def isInfiniteF (x w b0 : ℕ) : Formula :=
  fnot (fex b0 (fand (Formula.mem b0 w) (fex (b0 + 1) (isBijF (b0 + 1) b0 x (b0 + 2)))))

/-- Predicate that `x` is Dedekind-finite (admits no injection from `w = ω` into `x`). -/
def isDedekindFiniteF (x w b0 : ℕ) : Formula :=
  fnot (fex b0 (isInjF b0 w x (b0 + 1)))

/-- Predicate that `p = x^n`, the set of all functions from `n` to `x`. -/
def isCartPowF (p x n b0 : ℕ) : Formula :=
  Formula.all b0 (fiff (Formula.mem b0 p) (isFuncF b0 n x (b0 + 1)))

/-- Predicate that `a` is an `x`-small sequence: an `ω`-indexed sequence of nonempty sets
`(A_i)_{i ∈ ω}` such that for some finite `n ∈ ω`, no `A_i` surjects onto `x^n`. -/
def isXSmallSeqF (a x w b0 : ℕ) : Formula :=
  fand
    (fand (isFuncDomF a w b0)
      (Formula.all b0 (Formula.all (b0 + 1)
        (Formula.imp (fand (Formula.mem b0 w) (mapsToF a b0 (b0 + 1) (b0 + 3)))
          (fex (b0 + 2) (Formula.mem (b0 + 2) (b0 + 1)))))))
    (fex b0 (fand (Formula.mem b0 w)
      (fex (b0 + 1) (fand (isCartPowF (b0 + 1) x b0 (b0 + 5))
        (Formula.all (b0 + 2) (Formula.all (b0 + 3)
          (Formula.imp (fand (Formula.mem (b0 + 2) w) (mapsToF a (b0 + 2) (b0 + 3) (b0 + 5)))
            (fnot (fex (b0 + 4) (isSurjF (b0 + 4) (b0 + 3) (b0 + 1) (b0 + 5)))))))))))

/-- Predicate that the `ω`-indexed sequence `a` has a choice function. -/
def hasChoiceFuncF (a w b0 : ℕ) : Formula :=
  fex b0 (fand (isFuncDomF b0 w (b0 + 4))
    (Formula.all (b0 + 1) (Formula.all (b0 + 2) (Formula.all (b0 + 3)
      (Formula.imp
        (fand (Formula.mem (b0 + 1) w)
          (fand (mapsToF a (b0 + 1) (b0 + 2) (b0 + 4))
            (mapsToF b0 (b0 + 1) (b0 + 3) (b0 + 4))))
        (Formula.mem (b0 + 3) (b0 + 2)))))))

/-- Sentence asserting the existence of an infinite Dedekind-finite set `X` such that every
`X`-small sequence has a choice function. -/
def smallSeqChoiceSentence : Formula :=
  fex 0 (fand (isOmegaF 0 10)
    (fex 1 (fand (isInfiniteF 1 0 10)
      (fand (isDedekindFiniteF 1 0 10)
        (Formula.all 2 (Formula.imp (isXSmallSeqF 2 1 0 10) (hasChoiceFuncF 2 0 10)))))))

/-- The first-order theory `ZF` together with `smallSeqChoiceSentence`. -/
def zfWithSmallSeqChoiceTheory : Set Formula :=
  zfTheory ∪ {smallSeqChoiceSentence}

/-- Consistency of `ZF` with an infinite Dedekind-finite set `X` such that every `X`-small
sequence has a choice function. -/
theorem main : IsConsistent zfWithSmallSeqChoiceTheory := by
  sorry

end OMA.S_mo_430719
