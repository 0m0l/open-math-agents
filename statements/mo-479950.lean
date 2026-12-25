/-
Etale descent of etale motives for algebraic spaces: Cech equalizer vs simplicial cocycle descent

Source: https://mathoverflow.net/questions/479950
The question asks whether for an etale surjective morphism U -> X of algebraic
spaces one has an exact sequence
  0 -> DA(X) -> DA(U) -> DA(U x_X U).
A comment notes that descent involves simplicial limits rather than just
equalizers (though for 0-truncated sheaves / conservative exact sequences the
equalizer holds).

We formalize the exact algebraic descent mechanism and the simplicial-cocycle
distinction:
1. Exact equalizer sequence for conservative descent (additive groups):
   If f : X ->+ A is injective (conservativity / faithfulness), p1, p2 : A ->+ B
   satisfy p1 o f = p2 o f, and every a in ker(p1 - p2) lies in range f, then
   0 -> X ->[f] A ->[p1 - p2] B is exact (ker f = bot and range f = ker (p1 - p2)).
2. Exact Cech 0-skeleton descent for sheaves of sets:
   For ANY surjective map u : U -> X and ANY function f : U -> Y satisfying the
   descent condition (forall a b : U, u a = u b -> f a = f b), there exists a
   UNIQUE g : X -> Y such that g o u = f!
3. Simplicial 1-cocycle vs coboundary on a trivial cover (why full descent
   requires the 2-simplex cocycle condition beyond equalizers):
   - Every 1-cocycle g : Fin n x Fin n -> G (into any Group G, with n >= 1)
     satisfying g i j * g j k = g i k automatically satisfies g i i = 1,
     g j i = (g i j)⁻¹, and is a coboundary g i j = (h i)⁻¹ * h j (with h i = g 0 i)!
   - Non-cocycle sharpness: for g : Fin 3 x Fin 3 -> Z with g(0,1)=1, g(1,2)=1,
     g(0,2)=0, there exists NO 0-cochain h : Fin 3 -> Z with g i j = h j - h i
     (showing the 2-simplex condition cannot be dropped when gluing objects!).

Not formalized: infinity-categorical sheaf condition for DA(-, Q) on algebraic
spaces with the six-functor formalism.

Conventions: groups and sets live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_479950

theorem main : (∀ (X A B : Type) [AddCommGroup X] [AddCommGroup A] [AddCommGroup B] (f : X →+ A) (p1 p2 : A →+ B), Function.Injective f → (∀ x : X, p1 (f x) = p2 (f x)) → (∀ a : A, p1 a = p2 a → ∃ x : X, f x = a) → f.ker = ⊥ ∧ f.range = (p1 - p2).ker) ∧ (∀ (U X Y : Type) (u : U → X) (f : U → Y), Function.Surjective u → (∀ a b : U, u a = u b → f a = f b) → ∃! g : X → Y, ∀ a : U, g (u a) = f a) ∧ (∀ (G : Type) [Group G] (n : ℕ), 1 ≤ n → ∀ g : Fin n → Fin n → G, (∀ i j k : Fin n, g i j * g j k = g i k) → (∀ i : Fin n, g i i = 1) ∧ (∀ i j : Fin n, g j i = (g i j)⁻¹) ∧ (∃ h : Fin n → G, ∀ i j : Fin n, g i j = (h i)⁻¹ * h j)) ∧ (∃ g : Fin 3 → Fin 3 → ℤ, ¬ ∃ h : Fin 3 → ℤ, ∀ i j : Fin 3, g i j = h j - h i) := by sorry

end OMA.S_mo_479950
