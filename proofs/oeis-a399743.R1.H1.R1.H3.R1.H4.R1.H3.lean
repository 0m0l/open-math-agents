import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1

-- Credit: @vavo

open Finset

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro m hm cut q e u
  have hc : 2 ≤ cut ∧ cut ≤ m := by unfold cut; omega
  let n := 2 * m - 2
  have pascal (k : ℕ) (hk : 0 < k) :
      ((2*m-1).choose k : ℤ) = n.choose (k-1) + (n.choose k : ℤ) := by
    have h := Nat.choose_succ_succ' n (k-1)
    rw [show n+1 = 2*m-1 by unfold n; omega, Nat.sub_add_cancel hk] at h
    rw [h, Nat.cast_add]
  have adj (k : ℕ) (hk : k < m) : u k + u (k+1) = q k := by
    dsimp only [u]
    rw [sum_eq_sum_Ico_succ_bot hk, Nat.sub_self, pow_zero, one_mul, add_assoc,
      ← sum_add_distrib]
    suffices (∑ j ∈ Ico (k+1) m, ((-1 : ℤ) ^ (j-k) * q j +
        (-1 : ℤ) ^ (j-(k+1)) * q j)) = 0 by rw [this, add_zero]
    apply sum_eq_zero
    intro j hj
    have := (mem_Ico.mp hj).1
    rw [show j-k = j-(k+1)+1 by omega, pow_succ]
    ring
  let F := fun i : ℕ => u i * (n.choose (i-1) : ℤ)
  have tel : (∑ i ∈ Ico cut m, (q i * (n.choose i : ℤ) -
      u i * ((2*m-1).choose i : ℤ))) = F m - F cut := by
    rw [← sum_Ico_sub F hc.2]
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    dsimp only [F]
    rw [← adj i b, pascal i (by omega), Nat.add_sub_cancel]
    ring
  rw [sum_sub_distrib, show F m = 0 by simp [F,u]] at tel
  rw [pascal (cut-1) (by omega), show cut-1-1 = cut-2 by omega]
  dsimp only [F,n] at tel ⊢
  linear_combination -tel
