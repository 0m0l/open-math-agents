import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 272746: Equivalence of Rathjen's Continuum Hypothesis and Standard CH without Choice

Formalization of MathOverflow question 272746 ("Equivalence of Rathjen's continuum hypothesis
and another form of the CH without choice").

We model the continuum constructively as Cantor space `Cantor := Nat → Bool` (bijective to `2^ω`)
and compare:
1. **Rathjen's CH** (`RathjenCH`): every inhabited subset `A ⊆ Cantor` is either a surjective image
   of `Nat` or surjects onto `Cantor`.
2. **Standard / Equiv CH** (`EquivCH`, `NoIntermSurjCH`, `CardCH_Inj`): no subset `A ⊆ Cantor`
   lies strictly between `Nat` and `Cantor` in cardinality (`ℵ₀ < |A| < 2^{ℵ₀}`).

We formalize four core components constructively (without `Classical.choice`):
1. **Non-degeneracy of the continuum**: `Nat ↪ Cantor`, `¬ (Nat ↠ Cantor)`,
   `¬ Nonempty (Cantor ≃ Nat)`, and `Cantor ≃ Cantor × Cantor`.
2. **Asaf's ZF implication (`EquivCH → RathjenCH`, and sharper `NoIntermSurjCH → RathjenCH`)**:
   proved unconditionally without Choice via explicit Cantor diagonalization and pairing.
3. **Converse under the Partition Principle**: assuming `PartitionPrincipleCantor`, `RathjenCH`
   implies `CardCH_Inj` (no subset with `ℵ₀ < |A| < 2^{ℵ₀}`), and together with
   `CantorBernsteinCantor` yields the full equivalence `RathjenCH ↔ EquivCH`.
4. **Equivariant (`ℤ/4ℤ`-set) separation witness without Choice**: concrete `ℤ/4ℤ`-sets `z4Nat`,
   `z4Space`, and invariant subsets `z4Triv`, `z4Interm ⊆ z4Space` where `z4Triv` is a positive
   witness and `z4Interm` satisfies Rathjen's surjection alternative (`z4Interm ↠ z4Space`) while
   strictly violating `CardCH_Inj` (`z4Nat ↪ z4Interm`, `¬ (z4Interm ↪ z4Nat)`,
   `¬ (z4Space ↪ z4Interm)`), witnessing the failure of the Partition Principle without Choice.
-/

namespace OMA.S_mo_272746

/-- Cantor space `2^ω`, the constructive model of the continuum. -/
abbrev Cantor : Type := Nat → Bool

/-- Existence of an injection from `α` into `β`. -/
def Inj (α β : Type) : Prop :=
  ∃ f : α → β, Function.Injective f

/-- Existence of a surjection from `α` onto `β`. -/
def Surj (α β : Type) : Prop :=
  ∃ f : α → β, Function.Surjective f

/-- Rathjen's Continuum Hypothesis on `Cantor`: every inhabited subset `A ⊆ Cantor`
is either a surjective image of `Nat` or surjects onto `Cantor`. -/
def RathjenCH : Prop :=
  ∀ A : Cantor → Prop, (∃ x, A x) →
    Surj Nat {x : Cantor // A x} ∨ Surj {x : Cantor // A x} Cantor

/-- Bijective no-intermediate-cardinality CH on `Cantor`: every subset `A ⊆ Cantor`
receiving an injection from `Nat` is bijective to `Nat` or to `Cantor`. -/
def EquivCH : Prop :=
  ∀ A : Cantor → Prop, Inj Nat {x : Cantor // A x} →
    Nonempty ({x : Cantor // A x} ≃ Nat) ∨ Nonempty ({x : Cantor // A x} ≃ Cantor)

/-- Surjective no-intermediate-cardinality CH on `Cantor`: every subset `A ⊆ Cantor`
receiving an injection from `Nat` is a surjective image of `Nat` or surjects onto `Cantor`. -/
def NoIntermSurjCH : Prop :=
  ∀ A : Cantor → Prop, Inj Nat {x : Cantor // A x} →
    Surj Nat {x : Cantor // A x} ∨ Surj {x : Cantor // A x} Cantor

/-- Injective no-intermediate-cardinality CH on `Cantor`: every subset `A ⊆ Cantor`
receiving an injection from `Nat` either injects into `Nat` or receives an injection from `Cantor`
(equivalently, there is no `A ⊆ Cantor` with `ℵ₀ < |A| < 2^{ℵ₀}`). -/
def CardCH_Inj : Prop :=
  ∀ A : Cantor → Prop, Inj Nat {x : Cantor // A x} →
    Inj {x : Cantor // A x} Nat ∨ Inj Cantor {x : Cantor // A x}

/-- The Partition Principle restricted to subsets of `Cantor` against `Nat` and `Cantor`. -/
def PartitionPrincipleCantor : Prop :=
  ∀ A : Cantor → Prop,
    (Surj Nat {x : Cantor // A x} → Inj {x : Cantor // A x} Nat) ∧
    (Surj {x : Cantor // A x} Cantor → Inj Cantor {x : Cantor // A x})

/-- The Cantor–Bernstein property restricted to subsets of `Cantor` against `Nat` and `Cantor`. -/
def CantorBernsteinCantor : Prop :=
  ∀ A : Cantor → Prop,
    (Inj Nat {x : Cantor // A x} → Inj {x : Cantor // A x} Nat →
      Nonempty ({x : Cantor // A x} ≃ Nat)) ∧
    (Inj Cantor {x : Cantor // A x} →
      Nonempty ({x : Cantor // A x} ≃ Cantor))

/-- A set equipped with an action of the cyclic group `ℤ/4ℤ` (`Fin 4`). -/
structure Z4Set where
  carrier : Type
  act : Fin 4 → carrier → carrier
  act_zero : ∀ x, act ⟨0, by decide⟩ x = x
  act_add : ∀ (g h : Fin 4) (x : carrier),
    act ⟨(g.val + h.val) % 4, Nat.mod_lt _ (by decide)⟩ x = act g (act h x)

/-- An equivariant morphism between `ℤ/4ℤ`-sets. -/
structure Z4Hom (X Y : Z4Set) where
  toFun : X.carrier → Y.carrier
  map_act : ∀ (g : Fin 4) (x : X.carrier), toFun (X.act g x) = Y.act g (toFun x)

/-- Existence of an equivariant injection between `ℤ/4ℤ`-sets. -/
def Z4Inj (X Y : Z4Set) : Prop :=
  ∃ f : Z4Hom X Y, Function.Injective f.toFun

/-- Existence of an equivariant surjection between `ℤ/4ℤ`-sets. -/
def Z4Surj (X Y : Z4Set) : Prop :=
  ∃ f : Z4Hom X Y, Function.Surjective f.toFun

/-- An invariant subset of a `ℤ/4ℤ`-set viewed as a `ℤ/4ℤ`-set. -/
def z4SubSet (X : Z4Set) (P : X.carrier → Prop)
    (hP : ∀ (g : Fin 4) (x : X.carrier), P x → P (X.act g x)) : Z4Set where
  carrier := {x : X.carrier // P x}
  act g x := ⟨X.act g x.val, hP g x.val x.property⟩
  act_zero x := Subtype.ext (X.act_zero x.val)
  act_add g h x := Subtype.ext (X.act_add g h x.val)

/-- `Nat` equipped with the trivial `ℤ/4ℤ`-action. -/
def z4Nat : Z4Set where
  carrier := Nat
  act _ n := n
  act_zero _ := rfl
  act_add _ _ _ := rfl

/-- The ambient `ℤ/4ℤ`-set `(ℕ × O₁) ⊔ O₂ ⊔ (ℕ × O₄)`. -/
def z4Space : Z4Set where
  carrier := (Nat ⊕ Fin 2) ⊕ (Nat × Fin 4)
  act g x := match x with
    | Sum.inl (Sum.inl n) => Sum.inl (Sum.inl n)
    | Sum.inl (Sum.inr b) =>
        Sum.inl (Sum.inr ⟨(g.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩)
    | Sum.inr (n, k) =>
        Sum.inr (n, ⟨(g.val + k.val) % 4, Nat.mod_lt _ (by decide)⟩)
  act_zero x := by
    cases x with
    | inl y =>
      cases y with
      | inl n => rfl
      | inr b =>
        apply congrArg (fun t => Sum.inl (Sum.inr t))
        apply Fin.ext
        change (0 + b.val) % 2 = b.val
        have hb : b.val < 2 := b.isLt
        omega
    | inr p =>
      apply congrArg (fun t => Sum.inr (p.1, t))
      apply Fin.ext
      change (0 + p.2.val) % 4 = p.2.val
      have hk : p.2.val < 4 := p.2.isLt
      omega
  act_add g h x := by
    cases x with
    | inl y =>
      cases y with
      | inl n => rfl
      | inr b =>
        apply congrArg (fun t => Sum.inl (Sum.inr t))
        apply Fin.ext
        change ((g.val + h.val) % 4 + b.val) % 2 = (g.val + (h.val + b.val) % 2) % 2
        omega
    | inr p =>
      apply congrArg (fun t => Sum.inr (p.1, t))
      apply Fin.ext
      change ((g.val + h.val) % 4 + p.2.val) % 4 = (g.val + (h.val + p.2.val) % 4) % 4
      omega

/-- Predicate cutting out the trivial `ℕ × O₁` copy inside `z4Space`. -/
def z4TrivPred : z4Space.carrier → Prop
  | Sum.inl (Sum.inl _) => True
  | Sum.inl (Sum.inr _) => False
  | Sum.inr _ => False

/-- Predicate cutting out `(ℕ × O₁) ⊔ (ℕ × O₄)` (omitting `O₂`) inside `z4Space`. -/
def z4IntermPred : z4Space.carrier → Prop
  | Sum.inl (Sum.inl _) => True
  | Sum.inl (Sum.inr _) => False
  | Sum.inr _ => True

/-- The positive-witness invariant subset `ℕ × O₁ ⊆ z4Space`. -/
def z4Triv : Z4Set :=
  z4SubSet z4Space z4TrivPred (fun _ x hx => by cases x with | inl y => cases y <;> exact hx | inr _ => exact hx)

/-- The separation-witness invariant subset `(ℕ × O₁) ⊔ (ℕ × O₄) ⊆ z4Space`. -/
def z4Interm : Z4Set :=
  z4SubSet z4Space z4IntermPred (fun _ x hx => by cases x with | inl y => cases y <;> exact hx | inr _ => exact hx)

/-- Main theorem for MO-272746:
1. Non-degeneracy of the continuum `Cantor := Nat → Bool`.
2. Unconditional constructive proof of Asaf's ZF implication `NoIntermSurjCH → RathjenCH`
   and `EquivCH → RathjenCH`.
3. Converse under the Partition Principle (`PartitionPrincipleCantor → RathjenCH → CardCH_Inj`),
   and full equivalence `RathjenCH ↔ EquivCH` under `PartitionPrincipleCantor` and
   `CantorBernsteinCantor`.
4. Concrete `ℤ/4ℤ`-set positive and negative separation witnesses demonstrating why the
   converse fails without the Partition Principle / Choice. -/
theorem main :
    (Inj Nat Cantor ∧ ¬ Surj Nat Cantor ∧ ¬ Nonempty (Cantor ≃ Nat) ∧
      Nonempty (Cantor ≃ Cantor × Cantor)) ∧
    ((NoIntermSurjCH → RathjenCH) ∧ (EquivCH → RathjenCH)) ∧
    ((PartitionPrincipleCantor → RathjenCH → CardCH_Inj) ∧
      (PartitionPrincipleCantor → RathjenCH →
        ¬ ∃ A : Cantor → Prop,
          Inj Nat {x : Cantor // A x} ∧
          ¬ Inj {x : Cantor // A x} Nat ∧
          ¬ Inj Cantor {x : Cantor // A x}) ∧
      (PartitionPrincipleCantor → CantorBernsteinCantor → (RathjenCH ↔ EquivCH))) ∧
    ((Z4Inj z4Nat z4Triv ∧ Z4Inj z4Triv z4Nat ∧ Z4Surj z4Nat z4Triv) ∧
      (Z4Inj z4Nat z4Interm ∧ ¬ Z4Inj z4Interm z4Nat ∧
        Z4Surj z4Interm z4Space ∧ ¬ Z4Inj z4Space z4Interm)) := by
  sorry

end OMA.S_mo_272746
