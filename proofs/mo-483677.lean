import OMAStatements.S_mo_483677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483677.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hbij : ∑ i : Fin n, ((n : ℚ) - 1 - (i : ℚ)) = ∑ i : Fin n, (i : ℚ) := by
      have h := Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ (i : ℚ))
      have hrev : ∀ i : Fin n, ((Fin.revPerm i : Fin n) : ℚ) = (n : ℚ) - 1 - (i : ℚ) := by
        intro i
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have hi : i.val + 1 ≤ n := i.isLt
        have : ((n - (i.val + 1) : ℕ) : ℚ) = (n : ℚ) - ((i.val + 1 : ℕ) : ℚ) := Nat.cast_sub hi
        rw [this]; push_cast; ring
      rw [← h]; exact Finset.sum_congr rfl fun i _ ↦ (hrev i).symm
    have hsum : ∑ i : Fin n, ((n : ℚ) - 1 - 2 * (i : ℚ)) = 0 := by
      have : ∀ i : Fin n, (n : ℚ) - 1 - 2 * (i : ℚ) = ((n : ℚ) - 1 - (i : ℚ)) - (i : ℚ) := fun _ ↦ by ring
      simp_rw [this]; rw [Finset.sum_sub_distrib, hbij, sub_self]
    rw [← Finset.sum_div, hsum, zero_div]
  · intro n hn
    constructor
    · intro hall
      obtain ⟨k, hk⟩ := hall ⟨0, by omega⟩
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hk
      have h2 : (n : ℤ) - 1 = 2 * k := by
        have : (n : ℚ) - 1 = 2 * (k : ℚ) := by linarith
        exact_mod_cast this
      exact ⟨k.toNat, by omega⟩
    · rintro ⟨m, rfl⟩ i
      refine ⟨m - (i : ℤ), ?_⟩
      push_cast; ring
  · intro n ⟨m, hm⟩ i
    refine ⟨m - 1 - (i : ℤ), ?_⟩
    have hmQ : (n : ℚ) = (m : ℚ) + (m : ℚ) := by exact_mod_cast hm
    rw [hmQ]; push_cast; ring
  · intro n lam ⟨m, hm⟩ hn hlam i ⟨k, hk⟩
    obtain ⟨a, ha⟩ := hlam i
    have hmQ : (n : ℚ) = (m : ℚ) + (m : ℚ) := by exact_mod_cast hm
    rw [ha, hmQ] at hk
    have h2 : 2 * (a : ℤ) - (2 * (m : ℤ) - 1 - 2 * (i : ℤ)) = 2 * k := by
      have hq : 2 * (a : ℚ) - (2 * (m : ℚ) - 1 - 2 * (i : ℚ)) = 2 * (k : ℚ) := by
        push_cast at hk; linarith
      exact_mod_cast hq
    omega
