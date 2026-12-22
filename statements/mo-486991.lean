import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.ByContra

/-!
# Equal-cardinality partial transversals do not imply Choice
Source: https://mathoverflow.net/questions/486991/can-this-at-most-selection-principle-be-equivalent-to-ac
Credit: @Cameron-Lyons

Relative consistency, by a model transfer. The base construction is
OpenAI, The Partition Principle does not imply Choice, September 24,
2026. Use its symmetric model W and the local support facts in the
proof of its exact-fibers lemma, *before* the arbitrary bijections are
chosen. See the proof header for the precise verification of the inputs.

The conclusion concerns every partition of every set in the model.
The selected subset and the bijection to it must belong to the model.
All wellordering tests are internal too. Nothing assumes transitivity
of the model, correctness of its ordinals, or closure under external
choices. The Lean metatheory may have choice throughout.
-/

namespace OMA.S_mo_486991

open Function
open scoped Classical

noncomputable section

variable {M : Type}

/-- Pure membership with operations definable in ZF. -/
structure World (M : Type) where
  e : M → M → Prop
  pair : M → M → M
  prod : M → M → M
  pow : M → M

variable (v : World M)

def World.op (x y : M) := v.pair (v.pair x x) (v.pair x y)

def World.hit (g x y : M) : Prop := v.e (v.op x y) g

def World.sub (a b : M) : Prop := ∀ x, v.e x a → v.e x b

/-- Terms with parameters, in a stack of first-order variables. -/
inductive Term : {Z : Type} → (Z → M) → Prop where
  | param {Z} (x : M) : Term (fun _ : Z => x)
  | top {Z : Type} : Term (fun z : Z × M => z.2)
  | prev {Z} {s : Z → M} : Term s → Term (fun z : Z × M => s z.1)
  | pair {Z} {s t : Z → M} : Term s → Term t → Term (fun z => v.pair (s z) (t z))
  | prod {Z} {s t : Z → M} : Term s → Term t → Term (fun z => v.prod (s z) (t z))
  | pow {Z} {s : Z → M} : Term s → Term (fun z => v.pow (s z))

/-- The meaning of a first-order formula with parameters. -/
inductive Form : {Z : Type} → (Z → Prop) → Prop where
  | mem {Z} {s t : Z → M} :
      Term v s → Term v t → Form (fun z => v.e (s z) (t z))
  | eq {Z} {s t : Z → M} :
      Term v s → Term v t → Form (fun z => s z = t z)
  | neg {Z} {p : Z → Prop} : Form p → Form (fun z => ¬p z)
  | and {Z} {p q : Z → Prop} : Form p → Form q → Form (fun z => p z ∧ q z)
  | or {Z} {p q : Z → Prop} : Form p → Form q → Form (fun z => p z ∨ q z)
  | imp {Z} {p q : Z → Prop} : Form p → Form q → Form (fun z => p z → q z)
  | iff {Z} {p q : Z → Prop} : Form p → Form q → Form (fun z => p z ↔ q z)
  | ex {Z} {p : Z → M → Prop} :
      Form (fun z : Z × M => p z.1 z.2) → Form (fun z => ∃ x, p z x)
  | all {Z} {p : Z → M → Prop} :
      Form (fun z : Z × M => p z.1 z.2) → Form (fun z => ∀ x, p z x)

structure ZF : Prop where
  ext : ∀ a b, (∀ x, v.e x a ↔ v.e x b) → a = b
  pair : ∀ a b x, v.e x (v.pair a b) ↔ x = a ∨ x = b
  power : ∀ a x, v.e x (v.pow a) ↔ v.sub x a
  product : ∀ a b t, v.e t (v.prod a b) ↔ ∃ x y, v.e x a ∧ v.e y b ∧ t = v.op x y
  union : ∀ a, ∃ b, ∀ x, v.e x b ↔ ∃ y, v.e y a ∧ v.e x y
  regular : ∀ a, (∃ x, v.e x a) → ∃ x, v.e x a ∧ ∀ y, v.e y x → ¬v.e y a
  infinite : ∃ z i, (∀ x, ¬v.e x z) ∧ v.e z i ∧ ∀ x, v.e x i →
    ∃ y, v.e y i ∧ ∀ t, v.e t y ↔ v.e t x ∨ t = x
  sep : ∀ p : Unit × M → Prop, Form v p → ∀ a, ∃ b, ∀ x, v.e x b ↔ v.e x a ∧ p ((),x)
  repl : ∀ p : (Unit × M) × M → Prop, Form v p → ∀ a,
    (∀ x, v.e x a → ∃! y, p (((),x),y)) →
    ∃ b, ∀ y, v.e y b ↔ ∃ x, v.e x a ∧ p (((),x),y)

/-- Graphs are read on the indicated rectangle. -/
def single (a b f : M) : Prop :=
  ∀ x, v.e x a → ∀ y z, v.e y b → v.e z b → v.hit f x y → v.hit f x z → y = z

def total (a b f : M) : Prop :=
  ∀ x, v.e x a → ∃ y, v.e y b ∧ v.hit f x y

def maps (a b f : M) : Prop := total v a b f ∧ single v a b f

def onto (a b f : M) : Prop :=
  maps v a b f ∧ ∀ y, v.e y b → ∃ x, v.e x a ∧ v.hit f x y

def inj (a b f : M) : Prop :=
  ∀ x y z, v.e x a → v.e y a → v.e z b → v.hit f x z → v.hit f y z → x = y

def bij (a b f : M) : Prop := onto v a b f ∧ inj v a b f

def minimum (s r x : M) : Prop := v.e x s ∧ ∀ y, v.e y s → v.hit r x y

def ordered (a r : M) : Prop :=
  (∀ x y z, v.e x a → v.e y a → v.e z a → v.hit r x y → v.hit r y z → v.hit r x z) ∧
  (∀ s, v.sub s a → (∃ x, v.e x s) → ∃! x, minimum v s r x)

def small (s : M) : Prop := ∃ r, ordered v s r

def choiceOn (i : M) : Prop :=
  ∀ b g, total v i b g →
    ∃ c, maps v i b c ∧ ∀ x y, v.e x i → v.e y b → v.hit c x y → v.hit g x y

def AC : Prop := ∀ i, choiceOn v i

def partition (a p : M) : Prop :=
  (∀ b, v.e b p → v.sub b a ∧ ∃ x, v.e x b) ∧
  (∀ x, v.e x a → ∃! b, v.e b p ∧ v.e x b)

def selection : Prop :=
  ∀ a p, partition v a p →
    ∃ s f, v.sub s a ∧ bij v p s f ∧
      ∀ b x y, v.e b p → v.e x s → v.e y s → v.e x b → v.e y b → x = y

/-- The labels in the diagram indexed by r are the x with v.hit c r x.
The matrix w records a wellordering within each diagram. -/
def meetAt (a c s t p : M) : Prop :=
  ∀ x, v.e x a → (v.hit c s x ∧ v.hit c t x ↔ v.hit c p x)

def narrow (a c p q r s : M) : Prop :=
  v.hit c r s ∧ v.hit c s p ∧
  ∀ u, v.e u a → v.hit c r u → v.hit c u q → u ≠ r → meetAt v a c u s p

structure Diagrams (a c w : M) : Prop where
  refl : ∀ r, v.e r a → v.hit c r r
  trans : ∀ r s t, v.e r a → v.e s a → v.e t a → v.hit c r s → v.hit c s t → v.hit c r t
  anti : ∀ r s, v.e r a → v.e s a → v.hit c r s → v.hit c s r → r = s
  common : ∀ r s, v.e r a → v.e s a → ∃ t, v.e t a ∧ v.hit c t r ∧ v.hit c t s
  inter : ∀ r s q, v.e r a → v.e s a → v.e q a → v.hit c r q → v.hit c s q →
    ∃ t, v.e t a ∧ meetAt v a c r s t
  unbounded : ∀ r, v.e r a → ∃ x, v.e x a ∧ ¬v.hit c r x
  bound : ∀ i, v.sub i a → small v i → ∃ r, v.e r a ∧ ∀ x, v.e x i → v.hit c r x
  localMin : ∀ r i, v.e r a → v.sub i a → (∀ x, v.e x i → v.hit c r x) →
    (∃ x, v.e x i) → ∃! x, v.e x i ∧ ∀ y, v.e y i → v.hit w (v.op r x) y

/-- The common-root descent and probe facts of the symmetric model.
For a large quotient there is a small list n of values supported at p.
Independent copies can agree only on this list. Every extension of q
contains a probe whose range meets the other indicated subdiagrams
exactly at p, carrying a value outside the list. -/
def supportFacts (a c : M) : Prop :=
  ∀ d b g, v.sub d a → onto v d b g → ¬small v b →
    ∃ p q n, v.e p a ∧ v.e q a ∧ v.hit c q p ∧ small v n ∧
      (∀ s t, v.e s a → v.e t a → meetAt v a c s t p →
        ∀ x y z, v.e x d → v.e y d → v.e z b → v.hit c s x → v.hit c t y →
          v.hit g x z → v.hit g y z → v.e z n) ∧
      (∀ r, v.e r a → v.hit c r q →
        ∃ s, v.e s a ∧ narrow v a c p q r s ∧
          ∃ x z, v.e x d ∧ v.e z b ∧ v.hit c s x ∧ v.hit g x z ∧ ¬v.e z n)

/-- Presentation, ordinal choice and quotient classification of W
(Propositions 3.6 and 3.7, Theorem 6.3), with its diagram system. -/
structure Background (a c w : M) : Prop where
  diagrams : Diagrams v a c w
  supports : supportFacts v a c
  ordinalChoice : ∀ i, small v i → choiceOn v i
  present : ∀ x, ∃ i l f, ordered v i l ∧ onto v (v.prod i a) x f
  classify : ∀ d b f, v.sub d a → onto v d b f → ¬small v b → ∃ k, bij v a b k

theorem main :
    (∀ (U : Type) (V : World U) (a c w : U),
      ZF V → Background V a c w → selection V) ∧
    ((∃ (U : Type) (V : World U) (a c w : U), ZF V ∧ Background V a c w ∧ ¬AC V) →
     ∃ (U : Type) (V : World U), ZF V ∧ selection V ∧ ¬AC V) := by
  sorry

end

end OMA.S_mo_486991
