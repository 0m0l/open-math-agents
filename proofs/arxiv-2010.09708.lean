import OMAStatements.S_arxiv_2010_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have key : ∀ k, q ^ (k % n) = q ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  have hshift : ∑ a ∈ A, q ^ (a + m).val = ∑ a ∈ A, q ^ a.val :=
    Finset.sum_equiv (Equiv.addRight m) (fun a => by simp [hA]) (fun a _ => rfl)
  have hsplit : ∑ a ∈ A, q ^ (a + m).val = (∑ a ∈ A, q ^ a.val) * q ^ m.val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ZMod.val_add, key, pow_add]
  have hne : q ^ m.val ≠ 1 :=
    hq.pow_ne_one_of_pos_of_lt (by simpa [ZMod.val_eq_zero] using hm) (ZMod.val_lt m)
  have h : (∑ a ∈ A, q ^ a.val) * (q ^ m.val - 1) = 0 := by
    rw [mul_sub, ← hsplit, hshift]; ring
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hne
