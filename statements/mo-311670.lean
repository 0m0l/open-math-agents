import Mathlib

/-!
# Is there anything against this function j being injective?

Source: https://mathoverflow.net/questions/311670

Formalization of the first-order theory in the language of equality, membership (`mem`),
and a constant symbol `j`, asserting the existence of a nonempty set `A` on which `j`
codes a function `A → P(A)` closed under singletons, complements in `A`, binary unions,
set unions, and unordered relative products, together with injectivity of `j` on `A`.

Non-emptiness of `A` is explicitly required to exclude the vacuous model `A = ∅`, and
ordered pairs `⟨a, b⟩` are encoded as Kuratowski pairs `{{a}, {a, b}}`. The statement
formalizes the positive consistency question that nothing prevents `j` from being
injective on `A`.
-/

namespace OMA.S_mo_311670

/-- Kuratowski ordered pair predicate `x = ⟨a, b⟩` in `(M, mem)`. -/
def IsPair {M : Type} (mem : M → M → Prop) (x a b : M) : Prop :=
  ∃ u v : M,
    (∀ t : M, mem t x ↔ t = u ∨ t = v) ∧
    (∀ t : M, mem t u ↔ t = a) ∧
    (∀ t : M, mem t v ↔ t = a ∨ t = b)

/-- Defined function-application relation `j(a) = b ↔ ∃ x ∈ j, x = ⟨a, b⟩`. -/
def JApp {M : Type} (mem : M → M → Prop) (j a b : M) : Prop :=
  ∃ x : M, mem x j ∧ IsPair mem x a b

/-- Field condition: every member of `j` is an ordered pair `⟨a, b⟩` with `a ∈ A` and `b ⊆ A`. -/
def FieldProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ x : M, mem x j →
    ∃ a : M, mem a A ∧ ∃ b : M, (∀ t : M, mem t b → mem t A) ∧ IsPair mem x a b

/-- Extensionality on values `j(a)` for `a ∈ A`. -/
def ExtProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a b : M, mem a A → mem b A →
    ∀ ja jb : M, JApp mem j a ja → JApp mem j b jb →
      (∀ x : M, mem x ja ↔ mem x jb) → ja = jb

/-- Functionality of `j` on `A`: every `a ∈ A` has a unique `b` with `j(a) = b`. -/
def FuncProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a : M, mem a A → ∃! b : M, JApp mem j a b

/-- Functional singletons: for every `a ∈ A`, `{a}` is in the image of `A` under `j`. -/
def SingletonsProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a : M, mem a A →
    ∃ b : M, (∀ x : M, mem x b ↔ x = a) ∧ ∃ k : M, mem k A ∧ JApp mem j k b

/-- Functional complements: for every `a ∈ A`, `A \ j(a)` is in the image of `A` under `j`. -/
def ComplementsProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a : M, mem a A →
    ∃ comp : M,
      (∀ x : M, mem x comp ↔ mem x A ∧ ∃ ja : M, JApp mem j a ja ∧ ¬ mem x ja) ∧
      ∃ k : M, mem k A ∧ JApp mem j k comp

/-- Functional binary union: for `a, b ∈ A`, `j(a) ∪ j(b)` is in the image of `A` under `j`. -/
def BinUnionProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a b : M, mem a A → mem b A →
    ∃ u : M,
      (∀ x : M, mem x u ↔
        (∃ ja : M, JApp mem j a ja ∧ mem x ja) ∨
        (∃ jb : M, JApp mem j b jb ∧ mem x jb)) ∧
      ∃ k : M, mem k A ∧ JApp mem j k u

/-- Functional set union: for `x ∈ A`, `⋃_{m ∈ j(x)} j(m)` is in the image of `A` under `j`. -/
def SetUnionProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ x : M, mem x A →
    ∃ y : M,
      (∀ z : M, mem z y ↔
        ∃ m jx jm : M, JApp mem j x jx ∧ mem m jx ∧ JApp mem j m jm ∧ mem z jm) ∧
      ∃ k : M, mem k A ∧ JApp mem j k y

/-- Functional unordered relative products for `x, y ∈ A`. -/
def UnordRelProdProp {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ x y : M, mem x A → mem y A →
    ∃ z : M,
      (∀ m : M, mem m z ↔
        ∃ k l a b c jx jy jk jl jm : M,
          JApp mem j x jx ∧
          JApp mem j y jy ∧
          mem k jx ∧
          mem l jy ∧
          JApp mem j k jk ∧
          (∀ t : M, mem t jk ↔ t = a ∨ t = c) ∧
          JApp mem j l jl ∧
          (∀ t : M, mem t jl ↔ t = c ∨ t = b) ∧
          JApp mem j m jm ∧
          (∀ t : M, mem t jm ↔ t = a ∨ t = b)) ∧
      ∃ r : M, mem r A ∧ JApp mem j r z

/-- Injectivity of `j` on `A`. -/
def InjectiveOnA {M : Type} (mem : M → M → Prop) (j A : M) : Prop :=
  ∀ a b : M, mem a A → mem b A →
    ∀ ja jb : M, JApp mem j a ja → JApp mem j b jb → ja = jb → a = b

theorem main :
    ∃ (M : Type) (mem : M → M → Prop) (j A : M),
      (∃ a : M, mem a A) ∧
      FieldProp mem j A ∧
      ExtProp mem j A ∧
      FuncProp mem j A ∧
      SingletonsProp mem j A ∧
      ComplementsProp mem j A ∧
      BinUnionProp mem j A ∧
      SetUnionProp mem j A ∧
      UnordRelProdProp mem j A ∧
      InjectiveOnA mem j A := by
  sorry

end OMA.S_mo_311670