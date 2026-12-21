import OMAReductions.R_oeis_a203526_R1

-- Credit: @albenweeks
open OMA.S_oeis_a203526

private def p (i : ℕ) : ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233][i]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem counts : ∀ i : Fin 51, (p i.val).Prime ∧ Nat.count Nat.Prime (p i.val) = i.val := by
  decide +kernel

private theorem prime_entry (i : ℕ) (hi : i ≤ 50) : f i = p i := by
  obtain ⟨hp,hc⟩ := counts ⟨i,by omega⟩
  change Nat.count Nat.Prime (p i) = i at hc
  calc
    f i = Nat.nth Nat.Prime (Nat.count Nat.Prime (p i)) := congrArg (Nat.nth Nat.Prime) hc.symm
    _ = p i := Nat.nth_count hp

private def num (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (p k + p j)

private theorem numerator_eq {n : ℕ} (hn : n ≤ 50) : v n = num n := by
  unfold v num
  apply Finset.prod_congr rfl
  intro k hk
  apply Finset.prod_congr rfl
  intro j hj
  have hk' := (Finset.mem_Icc.mp hk).2
  have hj' := (Finset.mem_Ico.mp hj).2
  rw [prime_entry k (by omega), prime_entry j (by omega)]

private def Row (i : Fin 10) : Prop := ∀ j : Fin 5,
  let n := 5*i.val+j.val+1
  num n % d n = 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row0 : Row 0 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row1 : Row 1 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row2 : Row 2 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row3 : Row 3 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row4 : Row 4 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row5 : Row 5 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row6 : Row 6 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row7 : Row 7 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row8 : Row 8 := by unfold Row; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem row9 : Row 9 := by unfold Row; decide +kernel

private theorem rows (i : Fin 10) : Row i := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n hn hmax
  let i : Fin 10 := ⟨(n-1)/5, by omega⟩
  let j : Fin 5 := ⟨(n-1)%5, by omega⟩
  have h := rows i j
  have he : 5*i.val+j.val+1 = n := by dsimp [i,j]; omega
  dsimp only at h
  rw [he] at h
  rw [numerator_eq hmax]
  exact Nat.dvd_of_mod_eq_zero h
