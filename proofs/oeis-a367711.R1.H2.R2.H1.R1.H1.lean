import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1

namespace A367711Q32
open OMA.S_oeis_a367711

theorem next_eq (l : List ℕ) (v : ℕ) (hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v (sopfr (l.headD 0)))
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0)))) : next l = v := by
  unfold next
  refine le_antisymm (Nat.sInf_le hv) ?_
  by_contra h
  rw [not_le] at h
  have hm := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0))}) ⟨v, hv⟩
  exact hmin _ h hm

theorem s2 : sopfr 2 = 2 := by simp [sopfr]
theorem s4 : sopfr 4 = 4 := by simp [sopfr]
theorem s6 : sopfr 6 = 5 := by simp [sopfr]
theorem s5 : sopfr 5 = 5 := by simp [sopfr]
theorem s10 : sopfr 10 = 7 := by simp [sopfr]
theorem s7 : sopfr 7 = 7 := by simp [sopfr]

theorem t1 : terms 1 = [4, 2] := by
  show next [2] :: [2] = _
  rw [next_eq [2] 4 (by simp only [List.headD, s2]; decide) (by simp only [List.headD, s2]; decide)]
theorem t2 : terms 2 = [6, 4, 2] := by
  show next (terms 1) :: terms 1 = _
  rw [t1, next_eq [4, 2] 6 (by simp only [List.headD, s4]; decide) (by simp only [List.headD, s4]; decide)]
theorem t3 : terms 3 = [5, 6, 4, 2] := by
  show next (terms 2) :: terms 2 = _
  rw [t2, next_eq _ 5 (by simp only [List.headD, s6]; decide) (by simp only [List.headD, s6]; decide)]
theorem t4 : terms 4 = [10, 5, 6, 4, 2] := by
  show next (terms 3) :: terms 3 = _
  rw [t3, next_eq _ 10 (by simp only [List.headD, s5]; decide) (by simp only [List.headD, s5]; decide)]
theorem t5 : terms 5 = [7, 10, 5, 6, 4, 2] := by
  show next (terms 4) :: terms 4 = _
  rw [t4, next_eq _ 7 (by simp only [List.headD, s10]; decide) (by simp only [List.headD, s10]; decide)]
theorem t6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] := by
  show next (terms 5) :: terms 5 = _
  rw [t5, next_eq _ 14 (by simp only [List.headD, s7]; decide) (by simp only [List.headD, s7]; decide)]

theorem H1 : ∀ n : ℕ, 1 ≤ n → n < 8 → n < a n := by
  intro n h1 h8
  have h7 : terms 7 = next (terms 6) :: terms 6 := rfl
  interval_cases n <;> simp [a, h7, t6, t1, t2, t3, t4, t5]
end A367711Q32

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 :=
  A367711Q32.H1
