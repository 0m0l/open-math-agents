import Mathlib

namespace OMA.S_mo_501642
namespace PrikryCollapse

variable {K L : Type} [LinearOrder K]

-- K is the initial ordinal κ. Use Bool × L as the set of κ⁺ labels.
-- Bounded partial functions are precisely the functions of size < κ.
structure Col (K L : Type) [LinearOrder K] where
  val : K → Option (Bool × L)
  bounded : ∃ a : K, ∀ x, a ≤ x → val x = none

instance : LE (Col K L) :=
  ⟨fun d c => ∀ x v, c.val x = some v → d.val x = some v⟩

def emptyCol [Nonempty K] : Col K L :=
  ⟨fun _ => none, ⟨Classical.arbitrary K, fun _ _ => rfl⟩⟩

-- Normality via diagonal intersections. Together with final segments
-- this includes κ-completeness.
structure Measure (K : Type) [LinearOrder K] where
  big : Set K → Prop
  proper : ¬ big ∅
  tails : ∀ a, big {x | a < x}
  up : ∀ A B, big A → A ⊆ B → big B
  meet : ∀ A B, big A → big B → big (A ∩ B)
  ultra : ∀ A, big A ∨ big Aᶜ
  diag : ∀ F : K → Set K, (∀ i, big (F i)) → big {x | ∀ i < x, x ∈ F i}

-- A subset name is represented by its forcing relation for membership.
abbrev Name (K L : Type) [LinearOrder K] := Col K L → K → Prop

def RegularName (A : Name K L) : Prop :=
  ∀ c x, A c x ↔ ∀ d ≤ c, ∃ e ≤ d, A e x

def ground (A : Set K) : Name K L := fun _ x => x ∈ A

def negName (A : Name K L) : Name K L := fun c x => ∀ d ≤ c, ¬ A d x

-- big c A means c forces A ∈ U'. The laws are local to each cone.
structure Extension (U : Measure K) (L : Type) where
  big : Col K L → Name K L → Prop
  regular : ∀ c A, big c A ↔ ∀ d ≤ c, ∃ e ≤ d, big e A
  proper : ∀ c, ¬ big c (ground ∅)
  extendsU : ∀ c A, U.big A → big c (ground A)
  up : ∀ c A B, RegularName A → RegularName B → big c A →
    (∀ d ≤ c, ∀ x, A d x → B d x) → big c B
  meet : ∀ c A B, RegularName A → RegularName B → big c A → big c B →
    big c (fun d x => A d x ∧ B d x)
  ultra : ∀ c A, RegularName A → ∃ d ≤ c, big d A ∨ big d (negName A)
  diag : ∀ c (F : K → Name K L), (∀ i, RegularName (F i)) →
    (∀ i, big c (F i)) → big c (fun d x => ∀ i < x, F i d x)

-- Finite increasing stems identified with their ranges.
def EndExt (t s : Finset K) (A : K → Prop) : Prop :=
  s ⊆ t ∧ ∀ x ∈ t, x ∉ s → A x ∧ ∀ y ∈ s, y < x

structure P (U : Measure K) where
  stem : Finset K
  tail : Set K
  large : U.big tail
  above : ∀ x ∈ tail, ∀ y ∈ stem, y < x

variable {U : Measure K}

instance : LE (P U) :=
  ⟨fun r p => EndExt r.stem p.stem (· ∈ p.tail) ∧ r.tail ⊆ p.tail⟩

-- A name for a finite stem is given by a dense system of decisions.
-- This allows undecided stems in the full two-step iteration.
structure Iter (W : Extension U L) where
  base : Col K L
  stem : Col K L → Finset K → Prop
  dense : ∀ c ≤ base, ∃ d ≤ c, ∃ s, stem d s
  mono : ∀ c ≤ base, ∀ d ≤ c, ∀ s, stem c s → stem d s
  unique : ∀ c ≤ base, ∀ s t, stem c s → stem c t → s = t
  tail : Name K L
  reg : RegularName tail
  large : W.big base tail
  above : ∀ c ≤ base, ∀ s, stem c s → ∀ x, tail c x → ∀ y ∈ s, y < x

variable {W : Extension U L}

instance : LE (Iter W) :=
  ⟨fun r q => r.base ≤ q.base ∧ ∀ c ≤ r.base, ∀ t s, r.stem c t → q.stem c s →
    EndExt t s (q.tail c) ∧ ∀ x, r.tail c x → q.tail c x⟩

def fixed (W : Extension U L) (c : Col K L) (s : Finset K) (A : Name K L)
    (h : RegularName A) (b : W.big c A)
    (a : ∀ d ≤ c, ∀ x, A d x → ∀ y ∈ s, y < x) : Iter W where
  base := c
  stem := fun _ t => t = s
  dense := fun d _ => ⟨d, fun _ _ h => h, s, rfl⟩
  mono := fun _ _ _ _ _ h => h
  unique := fun _ _ _ _ h g => h.trans g.symm
  tail := A
  reg := h
  large := b
  above := by rintro d hd t rfl; exact a d hd

def embed [Nonempty K] (W : Extension U L) (p : P U) : Iter W :=
  fixed W emptyCol p.stem (ground p.tail) (by
    intro c x
    exact ⟨fun h d _ => ⟨d, fun _ _ e => e, h⟩,
      fun h => (h c (fun _ _ e => e)).choose_spec.2⟩) (W.extendsU _ _ p.large)
    (fun _ _ => p.above)

def Compatible (q r : Iter W) : Prop := ∃ w, w ≤ q ∧ w ≤ r

-- Ground-model forcing semantics for the quotient. A P-condition forces
-- q into the quotient iff every stronger condition has image compatible with q.
def InQuot [Nonempty K] (p : P U) (q : Iter W) : Prop :=
  ∀ r ≤ p, Compatible q (embed W r)

-- Dense possible choices for each index are equivalent to a forced
-- refinement: in H choose any witnessed value per index. Conversely take
-- all decisions of a name. Below (c,1) just means base ≤ c. No P-condition
-- can force a common lower bound to belong to the quotient.
def Refines [Nonempty K] (W : Extension U L) (enum : L → Col K L) : Prop :=
  ∃ D : L → P U → Iter W → Prop,
    (∀ i p, ∃ r ≤ p, ∃ q, D i r q) ∧
    (∀ i p q, D i p q → q.base ≤ enum i ∧ InQuot p q) ∧
    ∀ i j, i ≠ j → ∀ p q r t, D i p q → D j r t →
      ∀ h ≤ p, h ≤ r → ∀ w ≤ q, w ≤ t → ¬ InQuot h w

end PrikryCollapse

open PrikryCollapse Cardinal

theorem main : ∀ (K L : Type) [LinearOrder K] [WellFoundedLT K] [Nonempty K],
    ℵ₀ < #K → (∀ a : K, #(Set.Iio a) < #K) →
    2 ^ #K = Order.succ (#K) → #L = Order.succ (#K) →
    ∀ (U : Measure K) (W : Extension U L) (enum : L → Col K L),
      Function.Surjective enum → Refines W enum := by sorry

end OMA.S_mo_501642
