import OMAStatements.S_oeis_a007306

namespace OMA.S_oeis_a007306

private theorem stern_even (m : ℕ) : stern (2*m) = stern m := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num [stern]
  · rw [show 2*m=(2*m-2)+2 by omega, stern]
    simp [show ((2*m-2)+2)%2=0 by omega, show ((2*m-2)+2)/2=m by omega]

private theorem stern_odd (m : ℕ) : stern (2*m+1) = stern m+stern (m+1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num [stern]
  · rw [show 2*m+1=(2*m-1)+2 by omega, stern]
    simp [show (2*m-1)%2≠0 by omega, show ((2*m-1)+2)/2=m by omega]

private theorem stern_pos (n : ℕ) (hn : 0 < n) : 0 < stern n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
    · rw [stern_even]
      exact ih m (by omega) (by omega)
    · rw [stern_odd]
      rcases m with _|m
      · simp [stern]
      have := ih (m+1) (by omega) (by omega)
      omega

private theorem advance (n : ℕ) (hn : 0 < n) :
    (stern (n+1):ℤ) = stern (n-1)+stern n-2*((stern (n-1):ℤ)%stern n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
    · have := ih m (by omega) (by omega)
      rw [show 2*m-1=2*(m-1)+1 by omega, stern_odd (m-1), show m-1+1=m by omega, stern_odd m, stern_even m]
      push_cast
      rw [Int.add_emod_right]
      linarith
    · rw [show 2*m+1+1=2*(m+1) by omega, Nat.add_sub_cancel, stern_even, stern_even, stern_odd]
      have := stern_pos (m+1) (by omega)
      push_cast
      rw [Int.emod_eq_of_lt (by positivity) (by omega)]
      ring

private theorem ab_values (k : ℕ) : ab k = ((stern k:ℤ)+stern (k+1), (stern (k+1):ℤ)) := by
  induction k with
  | zero => norm_num [ab,stern]
  | succ k ih =>
    rw [ab, ih]
    have h := advance (k+1) (by omega)
    simp only [Nat.add_sub_cancel, Int.add_emod_right] at h ⊢
    exact Prod.ext (by linarith) (by linarith)

end OMA.S_oeis_a007306

open OMA.S_oeis_a007306

theorem OMA.solution : type_of% @OMA.S_oeis_a007306.main := by
  intro n hn
  rw [ab_values, a, if_neg (by omega), show 2*n-1=2*(n-1)+1 by omega, stern_odd]
  simp
