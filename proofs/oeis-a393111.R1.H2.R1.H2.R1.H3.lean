import OMAReductions.R_oeis_a393111_R1_H2_R1_H2_R1

-- Credit: @pankajarm. Uniform bounds on both sides of a perfect power, with a common error term.
-- Shorter proof by KoaOkano.
theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1_H2_R1.H3 := by
  intro u c k hu hc hk
  have shift (x : ℕ) (hx : x ≤ u) (n : ℕ) :
      (x+c)^(n+1) ≤ x^(n+1) + ((c+1)^(n+1)-1)*u^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let A := (c+1)^(n+1) - 1
      have ha : (c+1)^(n+1+1) - 1 = c + A*(c+1) := by
        have he : A+1 = (c+1)^(n+1) := Nat.sub_add_cancel (by change 0 < (c+1)^(n+1); positivity)
        rw [pow_succ (c+1) (n+1),← he,add_mul,one_mul]
        omega
      have hb : x+c ≤ (c+1)*u := by nlinarith
      rw [ha,pow_succ (x+c) (n+1),pow_succ x (n+1)]
      calc
        _ ≤ (x^(n+1) + A*u^n)*(x+c) := Nat.mul_le_mul_right _ ih
        _ = x^(n+1)*x + c*x^(n+1) + A*u^n*(x+c) := by ring
        _ ≤ x^(n+1)*x + c*u^(n+1) + A*u^n*((c+1)*u) :=
          Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)))
            (Nat.mul_le_mul_left _ hb)
        _ = _ := by ring
  obtain _|n := k
  · omega
  exact ⟨shift u le_rfl n,by simpa only [Nat.sub_add_cancel hc,Nat.add_sub_cancel] using (shift (u-c) (Nat.sub_le u c) n)⟩
