import OMAReductions.R_oeis_a109732_R1_H2_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a109732_R1_H2_R1.H2`:
Among candidate cycle minima `m ≤ 17` with `m % 4 = 1` and `¬ 3 ∣ m`,
only `1`, `5`, and `17` are periodic (`13` enters the 5-cycle at step 9).
-/

namespace OMA.Proof_oeis_a109732_R1_H2_R1_H2

lemma five_cycle_inv (x : ℕ) (hx : x ∈ ({5, 14, 7, 20, 10} : Finset ℕ)) :
    (fun y : ℕ => if Even y then y / 2 else 3 * y - 1) x ∈ ({5, 14, 7, 20, 10} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

lemma thirteen_enters_five_cycle (i : ℕ) (hi : 9 ≤ i) :
    (fun y : ℕ => if Even y then y / 2 else 3 * y - 1)^[i] 13 ∈ ({5, 14, 7, 20, 10} : Finset ℕ) := by
  set f : ℕ → ℕ := fun y => if Even y then y / 2 else 3 * y - 1
  have hbase : f^[9] 13 = 5 := by decide
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, hbase]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact five_cycle_inv _ (ih (by omega))

end OMA.Proof_oeis_a109732_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a109732_R1_H2_R1.H2 := by
  intro m k hm hk hle hmod hndiv3 hcyc
  have hcases : m = 1 ∨ m = 5 ∨ m = 13 ∨ m = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso
    set f : ℕ → ℕ := fun y => if Even y then y / 2 else 3 * y - 1
    have hmul : ∀ q : ℕ, f^[q * k] 13 = 13 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hcyc, ih]
    have h9 : 9 ≤ 9 * k := Nat.le_mul_of_pos_right 9 hk
    have hmem := OMA.Proof_oeis_a109732_R1_H2_R1_H2.thirteen_enters_five_cycle (9 * k) h9
    rw [hmul 9] at hmem
    simp at hmem
  · exact Or.inr (Or.inr rfl)
