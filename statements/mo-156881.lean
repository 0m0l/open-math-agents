import Mathlib

/-!
# An internal independent factors theorem

Source: https://mathoverflow.net/questions/156881 (Henrique de Oliveira, CC BY-SA 3.0).
Credit: @sturdy4days

The question requests a categorical analogue, in particular an explanation for the
third factor. Following the question's suggested algebraic approach, assume preferences
are already represented by an ordered score object, and impose unrestricted solvability
on at least three coordinates. This is a stronger solvability hypothesis than an
intermediate-value condition. It requires every score to be attainable by changing
each such coordinate alone, with the others fixed, including for families of inputs.
There are no topological assumptions.

Use any category with finite products and take arbitrary generalized elements at
a test object T. Natural operations on these elements are morphisms, by Yoneda.
The distinguished baseline is a global profile. Comparisons are induced by the score
and hence form a total preorder on global profiles. On families the score order may
be partial, as with pointwise orders. Independence says varying the common
background outside a set of factors leaves comparisons unchanged.

We ask for a unique internal ordered abelian group law on scores with the baseline
as zero. The split identity means that the utility of a profile is the sum of the
utilities of its individual factors, by successive splitting. Existence and uniqueness
of inverses pointwise make inversion natural as well. When the score order is a real
line we also ask for a real additive representation and uniqueness up to a positive
affine change, with the scale defined by the split identity allowing a constant.
Finally two factors alone, even in sets with real scores and unrestricted solvability
in both arguments, need not have an additive representation.
-/

namespace OMA.S_mo_156881

def goodPair (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, StrictMono (f x) ∧ Function.Surjective (f x)) ∧
  (∀ y, StrictMono (fun x => f x y) ∧ Function.Surjective (fun x => f x y))

def obstruction : Prop :=
  ∃ f : ℝ → ℝ → ℝ, goodPair f ∧ ¬ ∃ u v : ℝ → ℝ,
    ∀ x y x' y', f x y ≤ f x' y' ↔ u x + v y ≤ u x' + v y'

open CategoryTheory CategoryTheory.Limits

/-- Keep the coordinates in s from x and the remaining ones from y. -/
def mix {n : ℕ} {Y : Fin n → Type} (s : Finset (Fin n)) (x y : ∀ i, Y i) : ∀ i, Y i :=
  fun i => if i ∈ s then x i else y i

/-- A score morphism on a finite product in generalized-element notation.
    The order is stable under substitution, and is total on global scores. -/
structure Model (n : ℕ) (C : Type 1) [Category.{0} C] where
  X : Fin n → C
  S : C
  base : ∀ T : C, (i : Fin n) → (T ⟶ X i)
  eval : ∀ T : C, ((i : Fin n) → (T ⟶ X i)) → (T ⟶ S)
  ord : ∀ T : C, PartialOrder (T ⟶ S)
  base_nat : ∀ T U (f : U ⟶ T) i, f ≫ base T i = base U i
  eval_nat : ∀ T U (f : U ⟶ T) x, f ≫ eval T x = eval U (fun i => f ≫ x i)
  ord_nat : ∀ T U (f : U ⟶ T) a b, (ord T).le a b → (ord U).le (f ≫ a) (f ≫ b)
  total : ∀ T, IsTerminal T → ∀ a b, (ord T).le a b ∨ (ord T).le b a

namespace Model

variable {n : ℕ} {C : Type 1} [Category.{0} C] (D : Model n C)

abbrev Profile (T : C) := (i : Fin n) → (T ⟶ D.X i)

def zeroScore (T : C) : T ⟶ D.S := D.eval T (D.base T)

def Independent : Prop :=
  ∀ T (s : Finset (Fin n)) (x y z w : D.Profile T),
    (D.ord T).le (D.eval T (mix s x z)) (D.eval T (mix s y z)) ↔
    (D.ord T).le (D.eval T (mix s x w)) (D.eval T (mix s y w))

/-- Any target is achievable by varying just i, with arbitrary other inputs. -/
def Solvable (i : Fin n) : Prop :=
  ∀ T (y : D.Profile T) (a : T ⟶ D.S), ∃ x : D.Profile T, D.eval T (mix {i} x y) = a

def Three : Prop :=
  ∃ i j k, D.Solvable i ∧ D.Solvable j ∧ D.Solvable k ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i

abbrev Op := ∀ T : C, (T ⟶ D.S) → (T ⟶ D.S) → (T ⟶ D.S)

/-- A natural, ordered commutative group law with the prescribed origin.
    Splitting a profile at any set of factors adds its two scores. -/
structure Represents (m : D.Op) : Prop where
  natural : ∀ T U (f : U ⟶ T) a b, f ≫ m T a b = m U (f ≫ a) (f ≫ b)
  unit : ∀ T a, m T a (D.zeroScore T) = a
  comm : ∀ T a b, m T a b = m T b a
  assoc : ∀ T a b c, m T (m T a b) c = m T a (m T b c)
  inverse : ∀ T a, ∃ b, m T a b = D.zeroScore T
  ordered : ∀ T a b c, (D.ord T).le (m T a c) (m T b c) ↔ (D.ord T).le a b
  split : ∀ T (s : Finset (Fin n)) (x y : D.Profile T),
    m T (D.eval T (mix s x (D.base T))) (D.eval T (mix s (D.base T) y)) =
      D.eval T (mix s x y)

end Model

namespace Model

variable {n : ℕ} {C : Type 1} [Category.{0} C] (D : Model n C)

/-- An additive real representation of the preferences on scores, allowing an offset. -/
def RealScale (T : C) (u : (T ⟶ D.S) → ℝ) : Prop :=
  (∀ a b, (D.ord T).le a b ↔ u a ≤ u b) ∧
    ∀ (s : Finset (Fin n)) (x y : D.Profile T),
      u (D.eval T (mix s x y)) + u (D.zeroScore T) =
        u (D.eval T (mix s x (D.base T))) + u (D.eval T (mix s (D.base T) y))

def RealRepresentation (T : C) : Prop :=
  ∃ u : (T ⟶ D.S) → ℝ, Function.Bijective u ∧ D.RealScale T u ∧
    (∀ x : D.Profile T, u (D.eval T x) =
      ∑ i : Fin n, u (D.eval T (mix {i} x (D.base T)))) ∧
    ∀ v, D.RealScale T v → ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * u x + b

end Model

theorem main :
    (∀ (n : ℕ) (C : Type 1) [Category.{0} C] [HasFiniteProducts C] (D : Model n C),
      D.Independent → D.Three →
      (∃! m : D.Op, D.Represents m) ∧
      ∀ T : C, (∃ u : (T ⟶ D.S) → ℝ, Function.Bijective u ∧
        ∀ a b, (D.ord T).le a b ↔ u a ≤ u b) → D.RealRepresentation T) ∧
    obstruction := by
  sorry

end OMA.S_mo_156881
