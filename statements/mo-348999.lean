import Mathlib

/-!
# Preservation of κ-c.c. posets under κ-strategically closed forcing

Source: https://mathoverflow.net/questions/348999
Where the claim lives: question body (background theorem explicitly stated in the opening paragraph).

The question states:
  "It is well-known that κ-closed forcing preserves κ-c.c. posets. The same argument works for
   κ-strategically closed forcing. Here is the definition: A poset P is κ-strategically closed if
   Player II has a winning strategy in the following game. Player I chooses an element p_0 in P.
   Given p_α, the next player chooses p_{α+1} <= p_α. If λ < κ is a limit ordinal, Player II must
   choose a lower bound p_λ to the descending sequence <p_α : α < λ>. If the sequence fails to
   have a lower bound at some λ < κ, then Player I wins, and otherwise Player II wins."

This formalizes that background theorem for every regular cardinal κ (in Mathlib,
`Cardinal.IsRegular` entails `ℵ₀ ≤ κ`):
1. Every κ-closed poset P (every descending sequence indexed by an ordinal α < κ.ord has a lower
   bound) is κ-limit-strategically closed (Player II responds only at nonzero limit ordinals
   α < κ.ord).
2. Every κ-limit-strategically closed poset P is κ-strategically closed in the standard weaker
   alternating game (Player II responds at all nonzero even ordinals α < κ.ord, including limits,
   while Player I chooses p_0 and all odd successors).
3. Every κ-strategically closed poset P preserves κ-c.c. posets Q, in both:
   (a) ground-model forcing-decision form: no condition p_0 in P and family `decides` that is
       downward-closed, dense below p_0 for every α < κ.ord, and forces pairwise incompatibility
       of decided values in Q can exist when Q is κ-c.c.;
   (b) complete Boolean algebra forcing form: for any complete Boolean algebra B with a dense
       order embedding e : P → B avoiding ⊥, no p_0 in P and Boolean-valued function
       v : (α : Ordinal) → α < κ.ord → Q → B forcing a total function κ -> Q with pairwise
       incompatible values can exist when Q is κ-c.c.

What is not stated: the open-ended question in the post asking whether α-strategically closed for
all α < κ suffices to preserve κ-c.c. posets (which depends on large-cardinal / square assumptions
as noted in the comment on the question).

Credit: @yhay81
-/

namespace OMA.S_mo_348999

universe u

/-- Ordinal parity: `0` and limit ordinals are even, and successors flip parity. -/
noncomputable def IsEvenOrd (o : Ordinal.{u}) : Prop :=
  Ordinal.limitRecOn o (motive := fun _ => Prop) True (fun _ p => ¬ p) (fun _ _ _ => True)

/-- Two elements of a preorder are incompatible if they have no common lower bound. -/
def Incompatible (Q : Type u) [Preorder Q] (q₁ q₂ : Q) : Prop :=
  ¬ ∃ r : Q, r ≤ q₁ ∧ r ≤ q₂

/-- A subset of a preorder is an antichain if distinct elements are incompatible. -/
def IsAntichain (Q : Type u) [Preorder Q] (A : Set Q) : Prop :=
  ∀ q₁ ∈ A, ∀ q₂ ∈ A, q₁ ≠ q₂ → Incompatible Q q₁ q₂

/-- A preorder satisfies the κ-chain condition if every antichain has cardinality `< κ`. -/
def IsKappaCC (Q : Type u) [Preorder Q] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set Q, IsAntichain Q A → Cardinal.mk A < κ

/-- A preorder is κ-closed if it is nonempty and every descending sequence of length `< κ.ord`
has a lower bound. -/
def IsKappaClosed (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  Nonempty P ∧
    ∀ α : Ordinal.{u}, α < κ.ord →
      ∀ f : (β : Ordinal.{u}) → β < α → P,
        (∀ β γ (hβ : β < γ) (hγ : γ < α), f γ hγ ≤ f β (lt_trans hβ hγ)) →
        ∃ p : P, ∀ β (hβ : β < α), p ≤ f β hβ

/-- A partial play `f` of length `α` conforms to strategy `σ` at every nonzero limit ordinal. -/
def LimitConforms {P : Type u} [Preorder P]
    (σ : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → P) → P)
    {α : Ordinal.{u}} (f : (β : Ordinal.{u}) → β < α → P) : Prop :=
  ∀ (γ : Ordinal.{u}) (hγ : γ < α), Order.IsSuccLimit γ →
    f γ hγ = σ γ (fun β hβ => f β (lt_trans hβ hγ))

/-- Stronger game (literal phrasing in MO 348999): Player II plays only at nonzero limit ordinals
`< κ.ord` and wins by always producing a lower bound along plays conforming to `σ`. -/
def IsKappaLimitStrategicallyClosed (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∃ σ : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → P) → P,
    ∀ (α : Ordinal.{u}), α < κ.ord → Order.IsSuccLimit α →
      ∀ (f : (β : Ordinal.{u}) → β < α → P),
        (∀ β γ (hβ : β < γ) (hγ : γ < α), f γ hγ ≤ f β (lt_trans hβ hγ)) →
        LimitConforms σ f →
        ∀ β (hβ : β < α), σ α f ≤ f β hβ

/-- A partial play `f` of length `α` conforms to strategy `σ` at every nonzero even ordinal
(including all nonzero limit ordinals). -/
def Conforms {P : Type u} [Preorder P]
    (σ : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → P) → P)
    {α : Ordinal.{u}} (f : (β : Ordinal.{u}) → β < α → P) : Prop :=
  ∀ (γ : Ordinal.{u}) (hγ : γ < α), γ ≠ 0 → IsEvenOrd γ →
    f γ hγ = σ γ (fun β hβ => f β (lt_trans hβ hγ))

/-- Standard alternating game: Player I chooses `p_0` and odd successors; Player II chooses at
nonzero even ordinals (including limits) `< κ.ord` and wins by producing lower bounds. -/
def IsKappaStrategicallyClosed (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∃ σ : (α : Ordinal.{u}) → ((β : Ordinal.{u}) → β < α → P) → P,
    ∀ (α : Ordinal.{u}), α < κ.ord → α ≠ 0 → IsEvenOrd α →
      ∀ (f : (β : Ordinal.{u}) → β < α → P),
        (∀ β γ (hβ : β < γ) (hγ : γ < α), f γ hγ ≤ f β (lt_trans hβ hγ)) →
        Conforms σ f →
        ∀ β (hβ : β < α), σ α f ≤ f β hβ

theorem main : ∀ (κ : Cardinal.{u}) (P : Type u) [Preorder P] (Q : Type u) [Preorder Q], κ.IsRegular → (IsKappaClosed P κ → IsKappaLimitStrategicallyClosed P κ) ∧ (IsKappaLimitStrategicallyClosed P κ → IsKappaStrategicallyClosed P κ) ∧ (IsKappaStrategicallyClosed P κ → IsKappaCC Q κ → ∀ (p₀ : P) (decides : P → (α : Ordinal.{u}) → α < κ.ord → Q → Prop), (∀ p' p α hα q, p' ≤ p → decides p α hα q → decides p' α hα q) → (∀ α (hα : α < κ.ord) p, p ≤ p₀ → ∃ p' ≤ p, ∃ q : Q, decides p' α hα q) → (∀ α (hα : α < κ.ord) β (hβ : β < κ.ord), α ≠ β → ∀ p ≤ p₀, ∀ q₁ q₂ : Q, decides p α hα q₁ → decides p β hβ q₂ → Incompatible Q q₁ q₂) → False) ∧ (IsKappaStrategicallyClosed P κ → IsKappaCC Q κ → ∀ (B : Type u) [CompleteBooleanAlgebra B] (e : P → B), (∀ p, e p ≠ ⊥) → (∀ p₁ p₂, e p₁ ≤ e p₂ ↔ p₁ ≤ p₂) → (∀ b : B, b ≠ ⊥ → ∃ p : P, e p ≤ b) → ∀ (p₀ : P) (v : (α : Ordinal.{u}) → α < κ.ord → Q → B), (∀ α (hα : α < κ.ord), e p₀ ≤ ⨆ q : Q, v α hα q) → (∀ α (hα : α < κ.ord) q₁ q₂, q₁ ≠ q₂ → v α hα q₁ ⊓ v α hα q₂ = ⊥) → (∀ α (hα : α < κ.ord) β (hβ : β < κ.ord), α ≠ β → ∀ q₁ q₂, ¬ Incompatible Q q₁ q₂ → e p₀ ⊓ v α hα q₁ ⊓ v β hβ q₂ = ⊥) → False) := by sorry

end OMA.S_mo_348999
