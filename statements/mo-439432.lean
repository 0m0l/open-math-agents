import Mathlib

/-!
# MO 439432: Expressibility of set-theoretic definability of classes in NBG

Source: https://mathoverflow.net/questions/439432
-/

namespace OMA.S_mo_439432

open FirstOrder FirstOrder.Language

/-- The first-order language `{∈}` of class theory (one binary relation, no functions). -/
def L_in : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The membership relation of an `L_in`-structure. -/
def memRel {C : Type*} [L_in.Structure C] (x y : C) : Prop :=
  Structure.RelMap (L := L_in) (n := 2) () ![x, y]

/-- A class `x` is a set if it is an element of some class. -/
def IsSet (C : Type*) [L_in.Structure C] (x : C) : Prop :=
  ∃ Y : C, memRel x Y

/-- The set universe `V` of an `L_in`-structure `C`, consisting of all sets in `C`. -/
def SetUniverse (C : Type*) [L_in.Structure C] : Type _ :=
  {x : C // IsSet C x}

/-- The induced `{∈}`-structure on the set universe `V = SetUniverse C`. -/
instance instStructureSetUniverse (C : Type*) [L_in.Structure C] :
    L_in.Structure (SetUniverse C) where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 2, () => memRel (xs 0).1 (xs 1).1

/-- Bounded formula asserting that term `t` is a set (`∃ Y, t ∈ Y`). -/
def isSetBounded {α : Type*} {k : ℕ} (t : L_in.Term (α ⊕ Fin k)) :
    L_in.BoundedFormula α k :=
  (BoundedFormula.rel (L := L_in) (l := 2) () ![t.liftAt 1 k, Term.var (Sum.inr (Fin.last k))]).ex

/-- Relativization of a bounded `{∈}`-formula so that all bound quantifiers range over sets. -/
def relativizeToSets {α : Type*} :
    ∀ {k : ℕ}, L_in.BoundedFormula α k → L_in.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .imp (relativizeToSets φ) (relativizeToSets ψ)
  | k, .all φ =>
      .all (.imp (isSetBounded (Term.var (Sum.inr (Fin.last k))))
        (relativizeToSets φ))

/-- `p` is the Kuratowski ordered pair `{{a}, {a, b}}` in `C`. -/
def IsKuratowskiPair (C : Type*) [L_in.Structure C] (p a b : C) : Prop :=
  IsSet C a ∧ IsSet C b ∧ IsSet C p ∧
    ∃ s₁ s₂ : C,
      (∀ z : C, memRel z s₁ ↔ z = a) ∧
      (∀ z : C, memRel z s₂ ↔ z = a ∨ z = b) ∧
      (∀ z : C, memRel z p ↔ z = s₁ ∨ z = s₂)

/-- `F` is a class function (a class of Kuratowski pairs with unique outputs). -/
def IsClassFunction (C : Type*) [L_in.Structure C] (F : C) : Prop :=
  (∀ p : C, memRel p F → ∃ a b : C, IsKuratowskiPair C p a b) ∧
  (∀ a b b' p p' : C, memRel p F → memRel p' F →
    IsKuratowskiPair C p a b → IsKuratowskiPair C p' a b' → b = b')

/-- Standard axioms of von Neumann-Bernays-Gödel class theory (NBG) with Global Choice:
Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation,
Predicative Class Comprehension, Class Replacement, and Global Choice. -/
structure ModelsNBG (C : Type*) [L_in.Structure C] : Prop where
  extensionality : ∀ X Y : C, (∀ z : C, memRel z X ↔ memRel z Y) → X = Y
  emptySet : ∃ e : C, IsSet C e ∧ ∀ x : C, ¬ memRel x e
  pairing : ∀ x y : C, IsSet C x → IsSet C y →
    ∃ p : C, IsSet C p ∧ ∀ z : C, memRel z p ↔ z = x ∨ z = y
  union : ∀ x : C, IsSet C x →
    ∃ u : C, IsSet C u ∧ ∀ z : C, memRel z u ↔ ∃ y : C, memRel y x ∧ memRel z y
  powerset : ∀ x : C, IsSet C x →
    ∃ p : C, IsSet C p ∧ ∀ z : C, memRel z p ↔ IsSet C z ∧ ∀ w : C, memRel w z → memRel w x
  infinity : ∃ ω : C, IsSet C ω ∧
    (∃ e : C, memRel e ω ∧ ∀ x : C, ¬ memRel x e) ∧
    (∀ x : C, memRel x ω → ∃ s : C, memRel s ω ∧ ∀ z : C, memRel z s ↔ z = x ∨ memRel z x)
  foundation : ∀ X : C, (∃ y : C, memRel y X) →
    ∃ y : C, memRel y X ∧ ∀ z : C, memRel z y → ¬ memRel z X
  predicativeComprehension : ∀ (n : ℕ) (φ : L_in.Formula (Fin (n + 1))) (params : Fin n → C),
    ∃ Y : C, ∀ x : C, memRel x Y ↔
      IsSet C x ∧ Formula.Realize (relativizeToSets φ) (Fin.cons x params)
  replacement : ∀ F x : C, IsClassFunction C F → IsSet C x →
    ∃ y : C, IsSet C y ∧ ∀ b : C, memRel b y ↔
      ∃ a p : C, memRel a x ∧ memRel p F ∧ IsKuratowskiPair C p a b
  globalChoice : ∃ F : C, IsClassFunction C F ∧
    ∀ x : C, IsSet C x → (∃ y : C, memRel y x) →
      ∃ y p : C, memRel y x ∧ memRel p F ∧ IsKuratowskiPair C p x y

/-- A class `X` is set-theoretically definable (`std(X)` in MO 439432) if there exist a
first-order `{∈}`-formula `φ` and set parameters `x₁, ..., xₙ ∈ V` such that
`X = {y ∈ V | V ⊨ φ(y, x₁, ..., xₙ)}`. -/
def IsSetDefinable (C : Type*) [L_in.Structure C] (X : C) : Prop :=
  ∃ (n : ℕ) (φ : L_in.Formula (Fin (n + 1))) (params : Fin n → SetUniverse C),
    ∀ y : SetUniverse C, memRel y.1 X ↔ φ.Realize (Fin.cons y params)

/-- Main question of MO 439432: in NBG, is `IsSetDefinable` expressible by a single first-order
formula in the class language `{∈}`? -/
theorem main :
    ∃ ψ : L_in.Formula (Fin 1),
      ∀ (C : Type) [L_in.Structure C], ModelsNBG C →
        ∀ X : C, ψ.Realize ![X] ↔ IsSetDefinable C X := by
  sorry

end OMA.S_mo_439432
