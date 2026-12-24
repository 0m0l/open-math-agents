import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1

-- Credit: @vavo

open Finset

private def alt (m : ℕ) (q : ℕ → ℤ) (r : ℕ) :=
  ∑ j ∈ Ico r m, (-1 : ℤ) ^ (j-r) * q j

private theorem adj (m : ℕ) (q : ℕ → ℤ) (k : ℕ) (hk : k < m) :
    alt m q k + alt m q (k+1) = q k := by
    unfold alt
    rw [sum_eq_sum_Ico_succ_bot hk, Nat.sub_self, pow_zero, one_mul, add_assoc,
      ← sum_add_distrib]
    suffices (∑ j ∈ Ico (k+1) m, ((-1 : ℤ) ^ (j-k) * q j +
        (-1 : ℤ) ^ (j-(k+1)) * q j)) = 0 by rw [this, add_zero]
    apply sum_eq_zero
    intro j hj
    have := (mem_Ico.mp hj).1
    rw [show j-k = j-(k+1)+1 by omega, pow_succ]
    ring

private theorem twice (m : ℕ) (q : ℕ → ℤ) (k : ℕ) :
    alt m (alt m q) k =
    ∑ j ∈ Ico k m, (-1 : ℤ) ^ (j-k) * (((j-k+1 : ℕ) : ℤ) * q j) := by
  simp only [alt, mul_sum]
  rw [sum_Ico_Ico_comm k m (fun i j => (-1 : ℤ) ^ (i-k) * ((-1 : ℤ) ^ (j-i) * q j))]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Ico.mp hj).1
  have eq : (∑ i ∈ Ico k (j+1), (-1 : ℤ) ^ (i-k) * ((-1 : ℤ) ^ (j-i) * q j)) =
      ∑ _i ∈ Ico k (j+1), (-1 : ℤ) ^ (j-k) * q j := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [← mul_assoc, ← pow_add, show i-k+(j-i) = j-k by omega]
  rw [eq, sum_const, Nat.card_Ico, show j+1-k = j-k+1 by omega, nsmul_eq_mul]
  ring

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro m hm cut
  constructor
  · intro q c u e
    have eq (i : ℕ) (hi : i < m) :
        e i = alt m u i + (-1 : ℤ) ^ (m-i) * (2*c) := by
      dsimp only [e]
      rw [if_pos hi, ← twice]
      rfl
    constructor
    · have h : cut+1 < m := by unfold cut; omega
      rw [eq cut (by omega), eq (cut+1) h, show m-cut = m-(cut+1)+1 by omega, pow_succ]
      linear_combination -adj m u cut (by omega)
    · intro k hk
      by_cases h : k < m
      · rw [if_pos h, eq k h]
        rfl
      · dsimp only [e]
        rw [if_neg h, if_neg h]
  · intro u q r hr
    change alt m q r = u r
    generalize hx : m-r = d
    induction d generalizing r with
    | zero => omega
    | succ d ih =>
      have h := adj m q r hr
      by_cases last : r+1 = m
      · have z : alt m q (r+1) = 0 := by simp [alt,last]
        have a : q r = u r := by simp only [q, if_pos last, show m-1 = r by omega]
        rw [z,add_zero,a] at h
        exact h
      · rw [ih (r+1) (by omega) (by omega)] at h
        dsimp only [q] at h
        rw [if_neg last] at h
        exact add_right_cancel h
