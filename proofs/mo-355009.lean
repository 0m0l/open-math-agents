import OMAStatements.S_mo_355009

namespace OMA.P_mo_355009

open Finset

noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem assemble (m : ℕ) (β π : ℕ → ℕ) (hβ : β.Injective) (hπ : π.Injective)
    (hsum : ∑ k ∈ range m, (-1 : ℤ) ^ (2 - k % 2) * (P (β k) : ℤ) * (P (π k) : ℤ) = 1) :
    ∃ p b i : Fin m → ℕ, (∀ k, (p k).Prime) ∧ Function.Injective p ∧
      (∀ k, (b k).Prime) ∧ Function.Injective b ∧ (∀ k, i k = 1 ∨ i k = 2) ∧
      ∑ k, (-1 : ℤ) ^ (i k) * (b k : ℤ) * (p k : ℤ) = 1 :=
  ⟨fun k => P (π k), fun k => P (β k), fun k => 2 - k % 2, fun _ => Nat.prime_nth_prime _,
    ((Nat.nth_injective Nat.infinite_setOfPred_prime).comp hπ).comp Fin.val_injective,
    fun _ => Nat.prime_nth_prime _,
    ((Nat.nth_injective Nat.infinite_setOfPred_prime).comp hβ).comp Fin.val_injective,
    fun k => by beta_reduce; omega, (Fin.sum_univ_eq_sum_range (fun n => _) m).trans hsum⟩

def βe (k : ℕ) : ℕ := if k < 2 then k else k + 1
def πe (k : ℕ) : ℕ := if k < 2 then 2 - k else k + 2 - 2 * (k % 2)
def πo (k : ℕ) : ℕ := if k < 3 then (k + 1) % 3 else if k % 2 = 0 then k - 1 else k + 1

theorem even_sum (t : ℕ) :
    ∑ k ∈ range (2 * t + 2), (-1 : ℤ) ^ (2 - k % 2) * (P (βe k) : ℤ) * (P (πe k) : ℤ) = 1 := by
  induction t with
  | zero => simp [sum_range_succ, βe, πe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ t ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, ih]
    simp [βe, πe, Nat.add_mod]
    ring_nf

theorem odd_sum (t : ℕ) :
    ∑ k ∈ range (2 * t + 3), (-1 : ℤ) ^ (2 - k % 2) * (P k : ℤ) * (P (πo k) : ℤ) = 1 := by
  induction t with
  | zero => simp [sum_range_succ, πo, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ t ih =>
    rw [mul_add_one, add_right_comm, sum_range_succ, sum_range_succ, ih]
    simp +arith [πo, Nat.add_mod]
    ring_nf

end OMA.P_mo_355009

open OMA.P_mo_355009 in
theorem OMA.solution : type_of% @OMA.S_mo_355009.main := by
  intro m hm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 2 ∨ m = 2 * t + 3 := ⟨m / 2 - 1, by omega⟩
  · exact assemble _ βe πe (fun x y h => by simp only [βe] at h; split_ifs at h <;> omega)
      (fun x y h => by simp only [πe] at h; split_ifs at h <;> omega) (even_sum t)
  · exact assemble _ id πo Function.injective_id
      (fun x y h => by simp only [πo] at h; split_ifs at h <;> omega) (odd_sum t)
