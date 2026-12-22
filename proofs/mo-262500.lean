import OMAStatements.S_mo_262500
import Mathlib

namespace P262500

theorem key (a b : ℕ) : (a+1).choose 2 + (b+1).choose 2 ≤ (a+b+1).choose 2 := by
  have h1 := Nat.add_one_mul_choose_eq a 1
  have h2 := Nat.add_one_mul_choose_eq b 1
  have h3 := Nat.add_one_mul_choose_eq (a+b) 1
  simp only [Nat.choose_one_right, Nat.succ_eq_add_one] at h1 h2 h3
  nlinarith

theorem gen {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    ∑ j ∈ s, (k j + 1).choose 2 ≤ (∑ j ∈ s, k j + 1).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc _ ≤ (k a + 1).choose 2 + (∑ j ∈ s, k j + 1).choose 2 := Nat.add_le_add_left ih _
      _ ≤ _ := key _ _

end P262500

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hs
  have hk : ∀ j, i j = (i j - 1) + 1 := fun j => by have := hi j; omega
  have hsum : n - q + 1 = ∑ j, (i j - 1) + 1 := by
    have h2 : ∑ j, i j = ∑ j, (i j - 1) + q := by
      conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hk j)]
      rw [Finset.sum_add_distrib]; simp
    omega
  rw [hsum]
  calc ∑ j, (i j).choose 2 = ∑ j, ((i j - 1) + 1).choose 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [← hk j])
    _ ≤ _ := P262500.gen _ _
