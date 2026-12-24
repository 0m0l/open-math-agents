import OMAStatements.S_mo_27763
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_27763
theorem dispatch_eq (k : ℕ) : ∀ b : Bool, dispatch k b =
    (k / 2 + (if b then 0 else k % 2), k / 2 + (if b then k % 2 else 0),
      if k % 2 = 0 then b else !b) := by
  induction k with
  | zero => intro b; simp [dispatch]
  | succ k ih =>
    intro b
    simp only [dispatch, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases b <;> simp [h] <;> omega
theorem main_aux (fresh : Bool) (coin : ℕ → Dir) (c : Conf) (d : Dir) (t : ℕ) :
    routed fresh coin c d t = split fresh coin c d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [routed, split, ih, dispatch_eq]

end OMA.S_mo_27763
theorem OMA.solution : type_of% @OMA.S_mo_27763.main := OMA.S_mo_27763.main_aux
