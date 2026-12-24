import Mathlib.Data.Nat.Notation

/-!
# A three-letter tag system that nobody can decide

Problem: https://lefttosolve.com/cs/p/tag-system-11111-20-1
Source: https://wiki.bbchallenge.org/wiki/Post_Tag_System
Credit: @thatoneguy006

The first two zeros are deleted together and the first selects the five ones. Both the empty word and a singleton halt immediately. The original tag system is used directly.
-/

namespace OMA.S_tag_system_11111_20_1

inductive Letter where
  | zero | one | two

def production : Letter → List Letter
  | .zero => [.one, .one, .one, .one, .one]
  | .one => [.two, .zero]
  | .two => [.one]

def step (x : List Letter) : Option (List Letter) :=
  match x with
  | a :: _ :: rest => some (rest ++ production a)
  | _ => none

def run : ℕ → Option (List Letter)
  | 0 => some ([.zero, .zero])
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_tag_system_11111_20_1
