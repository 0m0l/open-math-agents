import Mathlib.Logic.Relation

/-!
# A one-rule string rewriting system that is non-terminating but non-looping?

Source: https://www.numdam.org/item/ITA_1999__33_3_279_0/
Problem: https://lefttosolve.com/cs/p/one-rule-srs-nonlooping
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_one_rule_srs_nonlooping

variable {k : Nat}


def srsStep (l r : List (Fin k)) (s t : List (Fin k)) : Prop :=
  ∃ x y : List (Fin k), s = x ++ l ++ y ∧ t = x ++ r ++ y

def Terminating (l r : List (Fin k)) : Prop :=
  ¬ ∃ f : Nat → List (Fin k), ∀ n, srsStep l r (f n) (f (n+1))

def Looping (l r : List (Fin k)) : Prop :=
  ∃ w x y : List (Fin k), Relation.TransGen (srsStep l r) w (x ++ w ++ y)

theorem main :
    ∃ (k : Nat) (l r : List (Fin k)), l ≠ [] ∧ ¬ Terminating l r ∧ ¬ Looping l r := by
  sorry

end OMA.S_one_rule_srs_nonlooping
