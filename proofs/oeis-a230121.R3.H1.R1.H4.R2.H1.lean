import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

-- Credit: @sashaMSU
-- Put r = 2s + u. The unshifted indices X,Y,Z sum to m times the
-- Eisenstein norm. The shifts (-1,0,1) and (0,-1,-2) change the sum
-- by 0 and -3 respectively and make the triangular identity exact.

open OMA.R_oeis_a230121_R3_H1_R1_H4_R2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H1 := by
  intro n r s hn hs hr hd
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℕ, 0 < u ∧ r = 2*s+u := ⟨r-2*s, by omega, by omega⟩
  let Q := (2*s+u)*(2*s+u)+(2*s+u)*s+s*s
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = Q*m ∨ n+3 = Q*m := by
    rcases hd with ⟨m,h⟩ | ⟨m,h⟩
    · exact ⟨m, Or.inl h⟩
    · exact ⟨m, Or.inr h⟩
  have hmpos : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, mul_zero] at hm
    omega
  let X := m*s*u
  let Y := X + 3*m*s*s
  let Z := Y + m*(s+u)^2
  let T := Z + m*s*s
  have hx : 0 < X := by unfold X; positivity
  have hy : X < Y := Nat.lt_add_of_pos_right (by positivity)
  have hz : Y < Z := Nat.lt_add_of_pos_right (by positivity)
  have ht : Z < T := Nat.lt_add_of_pos_right (by positivity)
  have hsum : X + Y + Z = Q*m := by unfold Z Y X Q; ring
  rcases hm with he | he
  · have hx2 : 2 ≤ X := by
      have hm' : m ≤ X := Nat.le_trans (Nat.le_mul_of_pos_right m hs)
        (Nat.le_mul_of_pos_right _ hu)
      have hs' : s ≤ X := Nat.le_trans (Nat.le_mul_of_pos_left s hmpos)
        (Nat.le_mul_of_pos_right _ hu)
      have hu' : u ≤ X := Nat.le_mul_of_pos_left u (by positivity)
      by_contra! h
      have em : m = 1 := by omega
      have es : s = 1 := by omega
      have eu : u = 1 := by omega
      unfold Q at he
      rw [em, es, eu] at he
      omega
    have hpoly : X*X + Y*(Y+1) + (Z+1)*(Z+2) = (T+1)*(T+2) + X := by
      unfold T Z Y X
      ring
    obtain ⟨x, ex⟩ : ∃ x : ℕ, X = x+1 := ⟨X-1, by omega⟩
    refine ⟨x,Y,Z+1,T+1,by omega,by omega,by omega,by omega,halves _ _ _ _ ?_⟩
    rw [ex] at hpoly
    grind only
  · have hpoly : X*(X+1) + Y*Y + Z*Z + 3*T = T*T + Y + 3*Z := by
      unfold T Z Y X
      ring
    obtain ⟨y, ey⟩ : ∃ y : ℕ, Y = y+1 := ⟨Y-1, by omega⟩
    obtain ⟨z, ez⟩ : ∃ z : ℕ, Z = z+2 := ⟨Z-2, by omega⟩
    obtain ⟨t, et⟩ : ∃ t : ℕ, T = t+2 := ⟨T-2, by omega⟩
    refine ⟨X,y,z,t,hx,by omega,by omega,by omega,halves _ _ _ _ ?_⟩
    rw [ey,ez,et] at hpoly
    grind only
