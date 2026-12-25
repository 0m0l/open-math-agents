import OMAReductions.R_oeis_a301891_R1_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
theorem OMA.solution : OMA.R_oeis_a301891_R1_H2_R1.H2 := by
  intro n hn
  let j := Nat.clog 16 (2*n^2)
  have hb : 1 < 2*n^2 := by nlinarith
  have hp : 0 < j := Nat.clog_pos (by decide) hb
  have hl : 2*n^2 ≤ 16^j := Nat.le_pow_clog (by decide) _
  have hu : 16^j < 32*n^2 := by
    have ht : 16^(j-1) < 2*n^2 := Nat.pow_pred_clog_lt_self (by decide) hb
    calc
      16^j = 16^(j-1)*16 := by rw [← pow_succ,Nat.sub_add_cancel hp]
      _ < _ := by omega
  refine ⟨j,hl,hu,?_⟩
  rintro k ⟨x,y,z,w,he,hk⟩
  have heq : 16^k = (x+3*y+5*z+15*w)^2 := by
    rw [hk,← pow_mul,mul_comm k, pow_mul]
    rfl
  have lower : 2*n^2 ≤ 16^k := by
    rw [heq,he]
    nlinarith
  have upper : 16^k ≤ 520*n^2 := by
    rw [heq, show 520*n^2 = 260*(2*n^2) by ring, he]
    zify
    nlinarith only [sq_nonneg (3*(x:ℤ)-y),sq_nonneg (5*(x:ℤ)-z),sq_nonneg (15*(x:ℤ)-w),
      sq_nonneg (5*(y:ℤ)-3*z),sq_nonneg (15*(y:ℤ)-3*w),sq_nonneg (15*(z:ℤ)-5*w)]
  refine ⟨⟨Nat.clog_le_of_le_pow lower,?_⟩,upper⟩
  by_contra! h
  have ht := Nat.pow_le_pow_right (show 0 < 16 by decide) (show j+3 ≤ k by omega)
  rw [pow_add] at ht
  omega
