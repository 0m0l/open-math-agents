import OMAReductions.R_mo_513120_R3

-- Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/81ea3c4bb8a4681858622140f4b7494a9699292f/proofs/mo-513120.R3.H3.lean
-- A shorter arithmetic proof using the factorization n = p*k and the exact gap identity.

theorem OMA.solution : OMA.R_mo_513120_R3.H3 := by
  rintro n p q s w v hp hq ⟨k,rfl⟩ dq h7 lt hs ew ev
  have kq := Nat.le_of_dvd (show 0 < k by by_contra! h; simp [show k = 0 by omega] at ew; omega)
    ((hq.dvd_mul.mp dq).resolve_left fun h =>
      lt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have pk := Nat.mul_le_mul_left p kq
  have qq := Nat.mul_lt_mul_of_pos_right lt hq.pos
  have hv := congrArg (· * v) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  simp only [add_mul,one_mul] at hv
  have he := congrArg (k * ·) (show w+p=v+q by omega)
  rw [mul_add,mul_add,mul_comm k p,← hv] at he
  have h := Nat.mul_le_mul_right q (show 7 ≤ k by omega)
  exact ⟨k,rfl,kq,by omega,by omega,by omega,by omega,by omega⟩
