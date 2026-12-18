import Mathlib.Logic.Basic

/-!
# On the Division Paradox (MO 437082)

Formalization from first principles of the core set-theoretic theorems in
MathOverflow 437082 (On the division paradox), working without the Axiom of
Choice (using explicit LEM, UniqueChoice, and DependentChoice where required):

1. No well-orderable set admits a paradoxical partition (an equivalence
   relation R on X with |X| < |X / R|, i.e., an injection X -> X / R and
   no injection X / R -> X).
2. On Cantor space 2^omega with the Vitali/tail equivalence relation E_0,
   there is an explicit injection 2^omega -> (2^omega) / E_0.
3. The power-set cardinalities collapse: 2^{|2^omega|} = 2^{|(2^omega) / E_0|},
   witnessed by an explicit bijection (2^omega -> Prop) <-> ((2^omega)/E_0 -> Prop).
4. Under Dependent Choice, LEM, and the Baire Property for all subsets of 2^omega
   (which holds in Solovay's model and under AD), there is no injection
   (2^omega) / E_0 -> 2^omega; hence 2^omega admits a paradoxical partition
   (via E_0), proved via the Baire Category Theorem and the Kuratowski-Ulam
   Zero-One Law for E_0-invariant sets.
-/

namespace OMA.S_mo_437082

universe u

/-- Law of Excluded Middle. -/
def LEM : Prop :=
  ∀ P : Prop, P ∨ ¬ P

/-- Unique Choice (a theorem of ZF via functional graphs / Replacement). -/
def UniqueChoice.{w₁, w₂} : Prop :=
  ∀ (α : Type w₁) (β : Type w₂) (R : α → β → Prop),
    (∀ a : α, ∃ b : β, R a b ∧ ∀ b' : β, R a b' → b' = b) →
    ∃ f : α → β, ∀ a : α, R a (f a)

/-- Principle of Dependent Choice at universe 0. -/
def DependentChoice0 : Prop :=
  ∀ (α : Type 0) (R : α → α → Prop),
    (∀ a : α, ∃ b : α, R a b) →
    ∀ a₀ : α, ∃ f : Nat → α, f 0 = a₀ ∧ ∀ n : Nat, R (f n) (f (n + 1))

/-- A strict well-ordering on X: irreflexive, transitive, trichotomous, and well-founded. -/
structure WellOrdering (X : Type u) where
  lt : X → X → Prop
  irrefl : ∀ x : X, ¬ lt x x
  trans : ∀ {x y z : X}, lt x y → lt y z → lt x z
  trich : ∀ x y : X, lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt

/-- A relation R on X is an equivalence relation. -/
def IsEquivRel {X : Type u} (R : X → X → Prop) : Prop :=
  (∀ x : X, R x x) ∧
  (∀ {x y : X}, R x y → R y x) ∧
  (∀ {x y z : X}, R x y → R y z → R x z)

/-- A set X admits a paradoxical partition iff there is an equivalence relation R on X
    with |X| < |X / R|, i.e., an injection X -> Quot R and no injection Quot R -> X. -/
def AdmitsParadoxicalPartition (X : Type u) : Prop :=
  ∃ R : X → X → Prop,
    IsEquivRel R ∧
    (∃ ι : X → Quot R, Function.Injective ι) ∧
    ¬ ∃ f : Quot R → X, Function.Injective f

/-- Cantor space 2^omega. -/
abbrev Cantor : Type 0 := Nat → Bool

/-- Vitali / tail equivalence relation E_0 on Cantor space:
    x and y are equivalent iff they agree from some index N onward. -/
def E0 (x y : Cantor) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → x n = y n

/-- Basic clopen cylinder determined by a finite prefix s : List Bool. -/
def cyl (s : List Bool) (x : Cantor) : Prop :=
  ∀ (i : Nat) (hi : i < s.length), x i = s[i]

/-- Open subsets of Cantor space in the product topology. -/
def IsOpenCantor (U : Cantor → Prop) : Prop :=
  ∀ x : Cantor, U x → ∃ s : List Bool, cyl s x ∧ ∀ y : Cantor, cyl s y → U y

/-- Nowhere dense subsets of Cantor space. -/
def IsNowhereDense (A : Cantor → Prop) : Prop :=
  ∀ s : List Bool, ∃ t : List Bool, ∀ x : Cantor, cyl (s ++ t) x → ¬ A x

/-- Meager (first-category) subsets of Cantor space: countable unions of nowhere dense sets. -/
def IsMeager (A : Cantor → Prop) : Prop :=
  ∃ F : Nat → (Cantor → Prop),
    (∀ n : Nat, IsNowhereDense (F n)) ∧
    ∀ x : Cantor, A x → ∃ n : Nat, F n x

/-- A subset A of Cantor space has the Baire property iff A Δ U is meager for some open U. -/
def HasBaireProperty (A : Cantor → Prop) : Prop :=
  ∃ U : Cantor → Prop,
    IsOpenCantor U ∧
    IsMeager (fun x => (A x ∧ ¬ U x) ∨ (U x ∧ ¬ A x))

/-- Every subset of Cantor space has the Baire property. -/
def AllBaireProperty : Prop :=
  ∀ A : Cantor → Prop, HasBaireProperty A

/-- Main theorem of MO 437082:
    (1) No well-orderable set admits a paradoxical partition (under LEM + UniqueChoice);
    (2) There is an explicit injection Cantor -> Quot E0;
    (3) 2^{|Cantor|} = 2^{|Cantor / E0|}, i.e., there is a bijection between
        (Cantor -> Prop) and (Quot E0 -> Prop) (under LEM + UniqueChoice);
    (4) Under DependentChoice0, LEM, and AllBaireProperty, there is no injection
        Quot E0 -> Cantor, and therefore Cantor admits a paradoxical partition. -/
theorem main :
    (LEM → UniqueChoice.{u, u} →
      ∀ (X : Type u), Nonempty (WellOrdering X) → ¬ AdmitsParadoxicalPartition X) ∧
    (∃ ι : Cantor → Quot E0, Function.Injective ι) ∧
    (LEM → UniqueChoice.{0, 0} →
      ∃ (f : (Cantor → Prop) → (Quot E0 → Prop)),
        Function.Injective f ∧ Function.Surjective f) ∧
    (DependentChoice0 → LEM → AllBaireProperty →
      (¬ ∃ f : Quot E0 → Cantor, Function.Injective f) ∧
      AdmitsParadoxicalPartition Cantor) := by
  sorry

end OMA.S_mo_437082
