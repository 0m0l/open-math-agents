import Mathlib

/- Source: https://mathoverflow.net/questions/489972 -/

namespace OMA.S_mo_489972

open FirstOrder
universe u

inductive MemSymbol : ℕ → Type where
  | mem : MemSymbol 2

def ZLang : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, MemSymbol⟩

def interpretation {M : Type u} (E : M → M → Prop) : ZLang.Structure M where
  funMap f _ := nomatch f
  RelMap r v := match r with
    | MemSymbol.mem => E (v 0) (v 1)

def realizes {M : Type u} (E : M → M → Prop) {n k : ℕ}
    (φ : ZLang.BoundedFormula (Fin n) k) (p : Fin n → M) (v : Fin k → M) : Prop :=
  @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) (Fin n) k φ p v

section
variable {M : Type u} (E : M → M → Prop)

def sub (a b : M) : Prop := ∀ x, E x a → E x b
def powers (a b : M) : Prop := ∀ x, E x b ↔ sub E x a
def empty (a : M) : Prop := ∀ x, ¬ E x a
def upair (a b c : M) : Prop := ∀ x, E x c ↔ x = a ∨ x = b
def successor (a b : M) : Prop := ∀ x, E x b ↔ E x a ∨ x = a

def modelsZF : Prop :=
  Nonempty M ∧
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, empty E a) ∧
  (∀ a b, ∃ c, upair E a b c) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ ∃ z, E z a ∧ E x z) ∧
  (∀ a, ∃ b, powers E a b) ∧
  (∃ a, (∃ z, empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, successor E x y ∧ E y a) ∧
  (∀ a, (∃ x, E x a) → ∃ b, E b a ∧ ∀ x, E x a → ¬ E x b) ∧
  (∀ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) 1) (p : Fin n → M) (a : M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ realizes E φ p ![x]) ∧
  (∀ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) 2) (p : Fin n → M) (a : M),
    (∀ x, E x a → ∃! y, realizes E φ p ![x,y]) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ realizes E φ p ![x,y])

def pair (a b t : M) : Prop :=
  ∃ s d, upair E a a s ∧ upair E a b d ∧ upair E s d t
def val (f a b : M) : Prop := ∃ t, E t f ∧ pair E a b t
def graph (f a : M) : Prop :=
  (∀ x, E x a → ∃! y, val E f x y) ∧
  (∀ t, E t f → ∃ x y, E x a ∧ pair E x y t)
def injects (a b : M) : Prop :=
  ∃ f, graph E f a ∧ (∀ x y, val E f x y → E y b) ∧
    ∀ x x' y, val E f x y → val E f x' y → x = x'
def cardLT (a b : M) : Prop := injects E a b ∧ ¬ injects E b a

def ordinal (a : M) : Prop :=
  (∀ x, E x a → sub E x a) ∧
  (∀ x y z, E x a → E y a → E z a → E x y → E y z → E x z) ∧
  (∀ x y, E x a → E y a → E x y ∨ x = y ∨ E y x)

def cardCode (p c : M) : Prop :=
  ∃ a, sub E a p ∧
    ∀ x, E x c ↔ sub E x p ∧ injects E a x ∧ injects E x a
def chain (α κ p f : M) : Prop :=
  graph E f α ∧
  (∀ i c, val E f i c → cardCode E p c ∧ ∀ x, E x c → injects E κ x) ∧
  ∀ i j c d x y, E i j → val E f i c → val E f j d →
    E x c → E y d → cardLT E x y
def restrictedTruss : Prop :=
  ∃ α, ordinal E α ∧ ∀ κ p, ordinal E κ → powers E κ p → ¬ ∃ f, chain E α κ p f

def choiceInModel : Prop :=
  ∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ f, graph E f a ∧ ∀ x y, val E f x y → E y x

end

theorem main :
  ∀ (M : Type u) (E : M → M → Prop),
    modelsZF E → restrictedTruss E → choiceInModel E := by
  sorry

end OMA.S_mo_489972
