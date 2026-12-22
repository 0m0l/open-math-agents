import OMAReductions.R_oeis_a145017_R1

open OMA.S_oeis_a145017

private theorem close (x y m : ℕ) (he : x^2+y^2 = m) (h : y^4 ≤ m) :
    IsSquare (r m) := by
  by_cases hx0 : x = 0
  · rw [hx0,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    rw [← he]
    unfold r
    rw [pow_two, Nat.sqrt_eq, pow_two, Nat.sub_self]
    exact ⟨0,rfl⟩
  have small : y^2 ≤ 2*x := by
    by_contra! h'
    have h1 : 0 < x := by omega
    have hh := Nat.mul_le_mul_right (y^2) (show 2*x+1 ≤ y^2 by omega)
    have h2 := Nat.mul_le_mul_left x (show 2*x+1 ≤ y^2 by omega)
    nlinarith
  have hx : m.sqrt = x := by
    have h1 := Nat.sqrt_le m
    have h2 := Nat.lt_succ_sqrt' m
    apply le_antisymm
    · by_contra! h'
      nlinarith [Nat.pow_le_pow_left (show x+1 ≤ m.sqrt by omega) 2]
    · by_contra! h'
      have := Nat.pow_le_pow_left (show m.sqrt.succ ≤ x by omega) 2
      omega
  unfold r
  rw [hx]
  exact ⟨y,by rw [← pow_two];omega⟩

theorem OMA.solution : OMA.R_oeis_a145017_R1.H2 := by
  intro a b c d ha hdir h
  have eq : (a*c+b*d)^2+(a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) := by
    have he := Nat.sub_add_cancel hdir
    have hsq := congrArg (fun x : ℕ => x^2) he
    have hl := congrArg (fun x : ℕ => x*(b*c)) he
    linarith only [hsq,hl]
  apply close _ _ _ eq
  exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))
