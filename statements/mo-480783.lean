import Mathlib.Logic.Basic

/-!
# Weak Quasideterminacy and Supercompactness of omega_1 (MO 480783)

Formalization from first principles of the core theorems in MathOverflow 480783
(A version of determinacy for all sets), working without the Axiom of Choice
(using Dependent Choice explicitly where required):

1. Determinacy of all length-2 games is equivalent to the Axiom of Choice
   (assuming the Law of Excluded Middle).
2. Under Dependent Choice, at most one player has a winning weak quasistrategy
   in any length-omega two-player perfect-information game.
3. Under Dependent Choice, Weak Quasideterminacy on Nat implies the Axiom of
   Determinacy (AD).
4. Under Dependent Choice and Weak Quasideterminacy on countable subsets of X,
   the family of sets S of countable subsets of X for which Player 1 has a
   winning weak quasistrategy in the union game forms a normal, fine, countably
   complete ultrafilter on P_{omega_1}(X) (supercompactness of omega_1).
-/

namespace OMA.S_mo_480783

universe u v

/-- Law of Excluded Middle. -/
def LEM : Prop :=
  ∀ P : Prop, P ∨ ¬ P

/-- Axiom of Choice at universe u. -/
def AxiomOfChoice : Prop :=
  ∀ (I X : Type u) (P : I → X → Prop),
    (∀ i : I, ∃ x : X, P i x) → ∃ f : I → X, ∀ i : I, P i (f i)

/-- Determinacy of all two-move games (Player 1 plays i : I, Player 2 plays x : X). -/
def Length2Det : Prop :=
  ∀ (I X : Type u) (W : I → X → Prop),
    (∃ i : I, ∀ x : X, ¬ W i x) ∨ (∃ f : I → X, ∀ i : I, W i (f i))

/-- Principle of Dependent Choice at universe u. -/
def DependentChoice : Prop :=
  ∀ (α : Type u) (R : α → α → Prop),
    (∀ a : α, ∃ b : α, R a b) →
    ∀ a₀ : α, ∃ f : Nat → α, f 0 = a₀ ∧ ∀ n : Nat, R (f n) (f (n + 1))

/-- Ordinary Player 1 strategy on move space X: maps P2's prior moves to P1's next move. -/
abbrev P1Strategy (X : Type u) : Type u := List X → X

/-- A play p : Nat → X is consistent with ordinary P1 strategy s. -/
def P1Consistent {X : Type u} (s : P1Strategy X) (p : Nat → X) : Prop :=
  ∀ n : Nat, p (2 * n) = s (List.ofFn (fun k : Fin n => p (2 * k.val + 1)))

/-- Ordinary Player 2 strategy on move space X: maps P1's moves so far to P2's next move. -/
abbrev P2Strategy (X : Type u) : Type u := List X → X

/-- A play p : Nat → X is consistent with ordinary P2 strategy t. -/
def P2Consistent {X : Type u} (t : P2Strategy X) (p : Nat → X) : Prop :=
  ∀ n : Nat, p (2 * n + 1) = t (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val)))

/-- The Axiom of Determinacy (AD): every length-omega game on Nat is determined. -/
def AxiomOfDeterminacy : Prop :=
  ∀ W : (Nat → Nat) → Prop,
    (∃ s : P1Strategy Nat, ∀ p : Nat → Nat, P1Consistent s p → W p) ∨
    (∃ t : P2Strategy Nat, ∀ p : Nat → Nat, P2Consistent t p → ¬ W p)

/-- A Player 1 weak quasistrategy on move space X with auxiliary referee domain Aux.
    Before each move, Player 1 submits a nonempty subset of Aux to the referee,
    receives an element r of that subset, and chooses a move depending on history and r. -/
structure P1WeakQuasistrategy (X : Type u) (Aux : Type v) where
  ask : List (Aux × X × X) → (Aux → Prop)
  ask_nonempty : ∀ h : List (Aux × X × X), ∃ r : Aux, ask h r
  move : List (Aux × X × X) → Aux → X

/-- A Player 2 weak quasistrategy on move space X with auxiliary referee domain Aux. -/
structure P2WeakQuasistrategy (X : Type u) (Aux : Type v) where
  ask : List (X × Aux × X) → X → (Aux → Prop)
  ask_nonempty : ∀ (h : List (X × Aux × X)) (x : X), ∃ r : Aux, ask h x r
  move : List (X × Aux × X) → X → Aux → X

/-- Finite P1 history of length n extracted from referee answers r and play p. -/
def p1Hist {X : Type u} {Aux : Type v} (r : Nat → Aux) (p : Nat → X) (n : Nat) :
    List (Aux × X × X) :=
  List.ofFn (fun k : Fin n => (r k.val, p (2 * k.val), p (2 * k.val + 1)))

/-- A play p is consistent with P1 weak quasistrategy σ if some referee sequence r
    satisfies σ's queries and yields all of P1's moves. -/
def P1WQConsistent {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) (p : Nat → X) : Prop :=
  ∃ r : Nat → Aux, ∀ n : Nat,
    σ.ask (p1Hist r p n) (r n) ∧ p (2 * n) = σ.move (p1Hist r p n) (r n)

/-- σ is a winning P1 weak quasistrategy for payoff W. -/
def P1WQWinning {X : Type u} {Aux : Type v}
    (W : (Nat → X) → Prop) (σ : P1WeakQuasistrategy X Aux) : Prop :=
  ∀ p : Nat → X, P1WQConsistent σ p → W p

/-- Finite P2 history of length n extracted from referee answers r and play p. -/
def p2Hist {X : Type u} {Aux : Type v} (r : Nat → Aux) (p : Nat → X) (n : Nat) :
    List (X × Aux × X) :=
  List.ofFn (fun k : Fin n => (p (2 * k.val), r k.val, p (2 * k.val + 1)))

/-- A play p is consistent with P2 weak quasistrategy τ. -/
def P2WQConsistent {X : Type u} {Aux : Type v}
    (τ : P2WeakQuasistrategy X Aux) (p : Nat → X) : Prop :=
  ∃ r : Nat → Aux, ∀ n : Nat,
    τ.ask (p2Hist r p n) (p (2 * n)) (r n) ∧
    p (2 * n + 1) = τ.move (p2Hist r p n) (p (2 * n)) (r n)

/-- τ is a winning P2 weak quasistrategy for payoff W (meaning P1 does not win). -/
def P2WQWinning {X : Type u} {Aux : Type v}
    (W : (Nat → X) → Prop) (τ : P2WeakQuasistrategy X Aux) : Prop :=
  ∀ p : Nat → X, P2WQConsistent τ p → ¬ W p

/-- Weak Quasideterminacy on move space X (with referee domains in universe v). -/
def WeakQuasidetOn (X : Type u) : Prop :=
  ∀ W : (Nat → X) → Prop,
    (∃ (Aux : Type v) (σ : P1WeakQuasistrategy X Aux), P1WQWinning W σ) ∨
    (∃ (Aux : Type v) (τ : P2WeakQuasistrategy X Aux), P2WQWinning W τ)

/-- Enumeration of a countable subset of X. -/
abbrev CountableEnum (X : Type u) : Type u := Nat → Option X

/-- Membership of x in the countable subset enumerated by c. -/
def memCountable {X : Type u} (x : X) (c : CountableEnum X) : Prop :=
  ∃ n : Nat, c n = some x

/-- A subset A of X is countable if it is the range of some CountableEnum X. -/
def IsCountableSub {X : Type u} (A : X → Prop) : Prop :=
  ∃ c : CountableEnum X, ∀ x : X, A x ↔ memCountable x c

/-- The union of all countable subsets played during a length-omega play p. -/
def playUnion {X : Type u} (p : Nat → CountableEnum X) : X → Prop :=
  fun x => ∃ n : Nat, memCountable x (p n)

/-- Payoff of the union game associated to a family S of subsets of X. -/
def UnionPayoff {X : Type u} (S : (X → Prop) → Prop) : (Nat → CountableEnum X) → Prop :=
  fun p => S (playUnion p)

/-- The ultrafilter on P_{omega_1}(X) induced by Weak Quasideterminacy:
    S belongs to U iff Player 1 has a winning weak quasistrategy in the union game for S. -/
def WQUltrafilter (X : Type u) (S : (X → Prop) → Prop) : Prop :=
  ∃ (Aux : Type v) (σ : P1WeakQuasistrategy (CountableEnum X) Aux),
    P1WQWinning (UnionPayoff S) σ

/-- Main theorem of MO 480783:
    (1) AC is equivalent to determinacy of length-2 games (under LEM);
    (2) Under DC, at most one player has a winning weak quasistrategy;
    (3) Under DC, Weak Quasideterminacy on Nat implies AD;
    (4) Under DC and Weak Quasideterminacy on countable subsets of X,
        WQUltrafilter X is a normal, fine, countably complete ultrafilter on P_{omega_1}(X). -/
theorem main :
    (LEM → (AxiomOfChoice.{u} ↔ Length2Det.{u})) ∧
    (DependentChoice.{max u v} →
      ∀ (X : Type u) (W : (Nat → X) → Prop)
        (Aux₁ Aux₂ : Type v)
        (σ : P1WeakQuasistrategy X Aux₁) (τ : P2WeakQuasistrategy X Aux₂),
        P1WQWinning W σ → P2WQWinning W τ → False) ∧
    (DependentChoice.{v} → WeakQuasidetOn.{0, v} Nat → AxiomOfDeterminacy) ∧
    (∀ (X : Type u),
      DependentChoice.{max u (v + 1)} →
      WeakQuasidetOn.{u, v} (CountableEnum X) →
      let U := WQUltrafilter.{u, v} X
      (¬ U (fun _ => False) ∧ U (fun _ => True)) ∧
      (∀ S T : (X → Prop) → Prop,
        (∀ A : X → Prop, IsCountableSub A → S A → T A) → U S → U T) ∧
      (∀ S : (X → Prop) → Prop,
        (U S ∨ U (fun A => ¬ S A)) ∧ ¬ (U S ∧ U (fun A => ¬ S A))) ∧
      (∀ x : X, U (fun A => A x)) ∧
      (∀ S : Nat → (X → Prop) → Prop,
        (∀ k : Nat, U (S k)) → U (fun A => ∀ k : Nat, S k A)) ∧
      (∀ S : X → (X → Prop) → Prop,
        (∀ x : X, U (S x)) → U (fun A => ∀ x : X, A x → S x A))) := by
  sorry

end OMA.S_mo_480783
