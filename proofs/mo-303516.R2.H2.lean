import OMAReductions.R_mo_303516_R2

/- Use n = g((p−1)b/d − a). This n is a multiple of p, so its
totient supplies the missing factor p−1. -/
theorem OMA.solution : OMA.R_mo_303516_R2.H2 := by
  intro a b g d p hg hd db pr dp big
  let w := (p-1)*(b/d)-a
  have pos : 0 < w := Nat.sub_pos_of_lt big
  have eq : a+w = (p-1)*(b/d) := Nat.add_sub_of_le big.le
  have prod : p*(b/d) = a+b/d+w := by
    have h : (p-1)*(b/d) = p*(b/d)-b/d := by rw [Nat.sub_mul,one_mul]
    omega
  have pw : p ∣ w := (Nat.dvd_add_right dp).mp (prod ▸ dvd_mul_right _ _)
  have phi := Nat.totient_dvd_of_dvd (pw.trans (dvd_mul_left w g))
  rw [Nat.totient_prime pr] at phi
  refine ⟨g*w,Nat.mul_pos hg pos,?_⟩
  rw [← mul_add,eq,mul_comm (p-1),mul_assoc g b]
  apply Nat.mul_dvd_mul_left
  exact Nat.mul_dvd_mul (Nat.div_dvd_of_dvd db) phi
