import Mathlib.Data.Bool.Basic

/-!
# Is this formula a shortest axiom for implication with a constant "true"?

Source: https://fitelson.org/new_shortest_single_axioms.pdf
Problem: https://lefttosolve.com/cs/p/single-axiom-implication-verum-19
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_single_axiom_implication_verum_19

inductive F | v (n : Nat) | k | C (a b : F)
open F
def F.sub (s : Nat → F) : F → F
  | v n => s n | k => k | C a b => C (a.sub s) (b.sub s)
/-- Theorems of the calculus whose only axiom is `A`, with substitution and modus ponens
(same theorems up to substitution as condensed detachment). -/
inductive Thm (A : F) : F → Prop
  | ax (s : Nat → F) : Thm A (A.sub s)
  | mp {a b : F} : Thm A (C a b) → Thm A a → Thm A b
def F.val (e : Nat → Bool) : F → Bool
  | v n => e n | k => true | C a b => !(a.val e) || b.val e

def O4 : F := C (C (C (v 0) (v 1)) (C k (v 2))) (C (v 3) (C (C (v 2) (v 0)) (C (v 4) (v 0))))

theorem main : ∀ a : F, (∀ e, a.val e = true) → Thm O4 a := by
  sorry

end OMA.S_single_axiom_implication_verum_19
