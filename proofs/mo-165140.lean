import OMAStatements.S_mo_165140
import Mathlib.Tactic.Ring

open OMA.S_mo_165140

namespace OMA.P_mo_165140

lemma sign_xor (x y : Bool) : sign (xor x y) = sign x * sign y := by
  cases x <;> cases y <;> decide

lemma product_eq {V : Type} (D : Data V) (c : Loop V) :
    localProduct D c = sign (xor (parity (opposing D) c) (parity (leaves D) c)) := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    simp only [localProduct, parity, ih]
    generalize opposing D a = x, leaves D a = y
    generalize parity (opposing D) t = z, parity (leaves D) t = w
    cases x <;> cases y <;> cases z <;> cases w <;> decide

lemma handle (x y : Bool) :
    1 - sign x - sign y - sign x * sign y =
      sign (xor true x && xor true y) * 2 := by
  cases x <;> cases y <;> decide

end OMA.P_mo_165140

open OMA.P_mo_165140

theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  induction cycles with
  | nil => rfl
  | cons ab t ih =>
    obtain ⟨a, b⟩ := ab
    simp only [stateSum, arf, List.length_cons, ih, sign_xor, pow_succ]
    rw [product_eq D a, product_eq D b, handle]
    unfold q
    ring
