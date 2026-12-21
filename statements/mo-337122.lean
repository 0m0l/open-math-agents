import Mathlib.Logic.Basic

namespace OMA.S_mo_337122

universe u

/-!
# Problem mo-337122: Regularity Properties of Turing-Invariant and Arbitrary Sets of Reals

We formalize the descriptive set theory of Turing-invariant and tail-invariant sets
in Cantor space `2^ω` over `ZF + DC` (modeled via explicit `LEM` and `DependentChoice0`,
with zero `Classical.choice`), directly addressing MathOverflow 337122:

1. Baire Category Theorem on Cantor space `2^ω` and the theorem that every comeager
   set contains a perfect subset (and every set with a perfect subset is uncountable).
2. Baire 0-1 law for tail-invariant (`E_0`-invariant) and Turing-invariant sets:
   every such set with the Baire property is either meager or comeager (and not both),
   so every non-meager Turing-invariant set with the Baire property has a perfect subset.
3. Degree-theoretic structure in any Turing degree preorder extending `E_0`: every
   lower cone and every single Turing degree is countable and meager, every upper cone
   is Turing-invariant, and `PSP` implies `TPSP` (the Turing-invariant perfect set
   property).
4. Vitali / `E_0`-transversal obstruction: every `E_0`-transversal fails the Baire
   property, so regularity of all sets of reals (`AllSetsBP`) refutes the existence
   of an `E_0`-transversal.
-/

/-- Explicit Law of Excluded Middle (avoiding `Classical.choice`). -/
def LEM : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Explicit Axiom of Dependent Choice on a type `α`. -/
def DependentChoice0 : Prop :=
  ∀ (α : Type) (R : α → α → Prop),
    (∀ x : α, ∃ y : α, R x y) →
    ∀ x₀ : α, ∃ f : Nat → α, f 0 = x₀ ∧ ∀ n : Nat, R (f n) (f (n + 1))

/-- Cantor space `2^ω`. -/
abbrev Cantor : Type := Nat → Bool

/-- Basic clopen cylinder `N_s = { x : Cantor | ∀ i < s.length, x i = s[i] }`. -/
def cylinder (s : List Bool) (x : Cantor) : Prop :=
  ∀ (i : Nat) (hi : i < s.length), x i = s[i]

/-- Open sets in Cantor space: unions of basic clopen cylinders. -/
def IsOpenCantor (U : Cantor → Prop) : Prop :=
  ∀ x : Cantor, U x → ∃ s : List Bool, cylinder s x ∧ ∀ y : Cantor, cylinder s y → U y

/-- A set `F ⊆ 2^ω` is nowhere dense if every basic cylinder contains a subcylinder
    disjoint from `F`. -/
def IsNowhereDense (F : Cantor → Prop) : Prop :=
  ∀ s : List Bool, ∃ t : List Bool, ∀ x : Cantor, cylinder (s ++ t) x → ¬ F x

/-- A set `A ⊆ 2^ω` is meager if it is covered by a countable union of nowhere-dense sets. -/
def IsMeager (A : Cantor → Prop) : Prop :=
  ∃ F : Nat → Cantor → Prop,
    (∀ n : Nat, IsNowhereDense (F n)) ∧
    ∀ x : Cantor, A x → ∃ n : Nat, F n x

/-- A set `A ⊆ 2^ω` is comeager if its complement is meager. -/
def IsComeager (A : Cantor → Prop) : Prop :=
  IsMeager (fun x => ¬ A x)

/-- Symmetric difference of two subsets of Cantor space. -/
def symmDiff (A B : Cantor → Prop) (x : Cantor) : Prop :=
  (A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)

/-- The Baire property: `A` differs from an open set by a meager set. -/
def HasBaireProperty (A : Cantor → Prop) : Prop :=
  ∃ U : Cantor → Prop, IsOpenCantor U ∧ IsMeager (symmDiff A U)

/-- Tail equivalence (`E_0`): two reals agree from some index onward. -/
def TailEquiv (x y : Cantor) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → x n = y n

/-- A subset of Cantor space is tail-invariant (`E_0`-invariant). -/
def IsTailInvariant (A : Cantor → Prop) : Prop :=
  ∀ x y : Cantor, TailEquiv x y → (A x ↔ A y)

/-- A transversal (Vitali selector) for `E_0`: meets every `E_0`-class in a unique point. -/
def IsE0Transversal (V : Cantor → Prop) : Prop :=
  (∀ x : Cantor, ∃ y : Cantor, TailEquiv x y ∧ V y) ∧
  (∀ x y : Cantor, V x → V y → TailEquiv x y → x = y)

/-- A set `A ⊆ 2^ω` is countable if it is contained in the range of a sequence `Nat → Cantor`. -/
def IsCountable (A : Cantor → Prop) : Prop :=
  ∃ f : Nat → Cantor, ∀ x : Cantor, A x → ∃ n : Nat, f n = x

/-- A set `A ⊆ 2^ω` has a perfect subset if there is a continuous embedding of `2^ω` into `A`,
    witnessed by a strictly extending, splitting binary tree of prefixes whose branch limits
    all lie in `A`. -/
def HasPerfectSubset (A : Cantor → Prop) : Prop :=
  ∃ f : Cantor → Cantor,
    Function.Injective f ∧
    (∀ x : Cantor, A (f x)) ∧
    (∀ (x : Cantor) (n : Nat), ∃ m : Nat,
      ∀ y : Cantor, (∀ i : Nat, i < m → y i = x i) →
        ∀ j : Nat, j < n → f y j = f x j)

/-- A Turing-type degree preorder on Cantor space: reflexive, transitive, extending
    tail equivalence `E_0`, and having countable lower cones. -/
structure DegreePreorder where
  leT : Cantor → Cantor → Prop
  leT_refl : ∀ x : Cantor, leT x x
  leT_trans : ∀ x y z : Cantor, leT x y → leT y z → leT x z
  leT_of_tail : ∀ x y : Cantor, TailEquiv x y → leT x y
  lower_countable : ∀ y : Cantor, IsCountable (fun x => leT x y)

/-- Degree equivalence induced by a degree preorder. -/
def DegreePreorder.equivT (D : DegreePreorder) (x y : Cantor) : Prop :=
  D.leT x y ∧ D.leT y x

/-- A set of reals is degree-invariant (Turing-invariant) for `D`. -/
def IsDegInvariant (D : DegreePreorder) (A : Cantor → Prop) : Prop :=
  ∀ x y : Cantor, D.equivT x y → (A x ↔ A y)

/-- Perfect Set Property (`PSP`): every uncountable set of reals has a perfect subset. -/
def PSP : Prop :=
  ∀ A : Cantor → Prop, ¬ IsCountable A → HasPerfectSubset A

/-- Turing-invariant Perfect Set Property (`TPSP`): every uncountable degree-invariant
    set of reals has a perfect subset. -/
def TPSP (D : DegreePreorder) : Prop :=
  ∀ A : Cantor → Prop, IsDegInvariant D A → ¬ IsCountable A → HasPerfectSubset A

/-- All sets of reals have the Baire property. -/
def AllSetsBP : Prop :=
  ∀ A : Cantor → Prop, HasBaireProperty A

theorem main :
    -- Part 1: Baire Category Theorem and Comeager => Perfect Subset => Uncountable
    (DependentChoice0 → LEM →
      (∀ s : List Bool, ¬ IsMeager (cylinder s)) ∧
      (∀ A : Cantor → Prop, ¬ (IsMeager A ∧ IsComeager A)) ∧
      (∀ A : Cantor → Prop, IsComeager A → HasPerfectSubset A) ∧
      (∀ A : Cantor → Prop, HasPerfectSubset A → ¬ IsCountable A)) ∧
    -- Part 2: Baire 0-1 law for tail-invariant and Turing-invariant sets
    (DependentChoice0 → LEM →
      (∀ A : Cantor → Prop, IsTailInvariant A → HasBaireProperty A →
        IsMeager A ∨ IsComeager A) ∧
      (∀ (D : DegreePreorder) (A : Cantor → Prop),
        IsDegInvariant D A → HasBaireProperty A →
        (IsMeager A ∨ IsComeager A) ∧ (¬ IsMeager A → HasPerfectSubset A))) ∧
    -- Part 3: Degree-theoretic cones, degrees are meager, and PSP => TPSP
    (LEM → ∀ D : DegreePreorder,
      (∀ a : Cantor, IsMeager (fun x => D.leT x a)) ∧
      (∀ a : Cantor, IsMeager (fun x => D.equivT x a)) ∧
      (∀ a : Cantor, IsDegInvariant D (fun x => D.leT a x)) ∧
      (PSP → TPSP D)) ∧
    -- Part 4: Vitali / E_0-transversal obstruction to AllSetsBP
    (DependentChoice0 → LEM →
      (∀ V : Cantor → Prop, IsE0Transversal V → ¬ HasBaireProperty V) ∧
      (AllSetsBP → ¬ ∃ V : Cantor → Prop, IsE0Transversal V)) := by
  sorry

end OMA.S_mo_337122
