import Mathlib

/-!
https://mathoverflow.net/questions/241827

In the full set-theoretic model of the simply typed lambda calculus, can a
full functional submodel avoid an infinite coinfinite set of base elements?
Must every maximal functional submodel avoiding that set be full?
Both answers are negative. Over the real base, a single infinite coinfinite
set rules out all full functional submodels avoiding it and admits a maximal
functional submodel that is non-full.
Types are tagged, so elements at different types never collide. The carrier
at an arrow type in the ambient model is the entire function space. At each
type the submodel contains the actual ambient S and K combinators; restriction
of application must be injective for functionality and surjective for fullness.
Maximality is inclusion among functional submodels with the same avoidance
requirement. There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_241827

inductive Ty where
 | o
 | arr (a b : Ty)
 deriving Countable

def Val (A : Type) : Ty → Type
 | .o => A
 | .arr a b => Val A a → Val A b

structure Model (A : Type) where
  car : (t : Ty) → Set (Val A t)
  app {s t} {f : Val A (.arr s t)} {x : Val A s} :
    f ∈ car (.arr s t) → x ∈ car s → f x ∈ car t
  k (s t) : (fun (x : Val A s) (_ : Val A t) => x) ∈ car (.arr s (.arr t s))
  sub (a b c) : (fun (f : Val A (.arr a (.arr b c))) (g : Val A (.arr a b)) x => f x (g x)) ∈
    car (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))

def Model.restrict {A} (M : Model A) (a b) (f : M.car (.arr a b)) :
    M.car a → M.car b := fun x => ⟨f.val x.val,M.app f.property x.property⟩

def Functional {A} (M : Model A) := ∀ a b, Function.Injective (M.restrict a b)
def Full {A} (M : Model A) := ∀ a b, Function.Surjective (M.restrict a b)
def Avoids {A} (M : Model A) (X : Set A) := Disjoint (M.car .o) X
def Extends {A} (M N : Model A) := ∀ t, M.car t ⊆ N.car t
def MaximalAvoiding {A} (X : Set A) (M : Model A) :=
  Functional M ∧ Avoids M X ∧ ∀ N : Model A, Functional N → Avoids N X → Extends M N → Extends N M

theorem main :
    ∃ X : Set ℝ, X.Infinite ∧ Xᶜ.Infinite ∧
      (¬ ∃ M : Model ℝ, Functional M ∧ Full M ∧ Avoids M X) ∧
      (∃ M : Model ℝ, MaximalAvoiding X M ∧ ¬ Full M) := by
  sorry

end OMA.S_mo_241827

