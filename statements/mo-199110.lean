import Mathlib.Init
/-!
The algebraic quotient question has a negative answer on every nonempty
scheme, in every characteristic. Base change a putative fppf quotient
to a geometric point. It is onto on algebraically closed points by
finite type and the Nullstellensatz. Its kernel is a closed subset
of the affine line by separatedness, hence either everything or a
finite list of points.

Use two standard facts about an elliptic curve over an algebraically
closed field. There is a nonidentity torsion point (take any prime
different from the characteristic), and no positive integer kills
all the points ([n] is finite of degree n²). We formulate these in
terms of iterated addition. Lifting the torsion point and repeating
its period produces an orbit in the kernel. A repetition forces a
positive multiple of the lift to vanish. Field multiplication then
forces this same multiple to vanish on the whole affine line. This
argument also rules out quotients by the relative additive group of
a line bundle, by trivializing at the same geometric point.
-/
namespace OMA.S_mo_199110
open Lean.Grind

def rep {A : Type} (add : A → A → A) (e a : A) : Nat → A
  | 0 => e
  | n+1 => add (rep add e a n) a

theorem main : ∀ {K E : Type} [Field K] (add : E → E → E) (e : E)
    (f : K → E), f 0 = e → (∀ x y, f (x+y) = add (f x) (f y)) →
    (∀ a, add e a = a) →
    ((∀ x, f x = e) ∨ ∃ l : List K, ∀ x, f x = e → x ∈ l) →
    (∃ a n, a ≠ e ∧ 0 < n ∧ rep add e a n = e) →
    (∀ n, 0 < n → ∃ b, rep add e b n ≠ e) →
    ¬ ∀ a, ∃ x, f x = a := by
  sorry
end OMA.S_mo_199110
