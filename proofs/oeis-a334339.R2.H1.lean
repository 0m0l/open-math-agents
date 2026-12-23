import OMAReductions.R_oeis_a334339_R2

open ArithmeticFunction

private theorem score {p : ℕ} (h : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) h

private theorem triple (R a A : ℕ) (hR : 0 < R)
    (h : ∃ p q r t : ℕ, R < p ∧ p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        (p+1)*(q+1)*(r+1) = a*A*t^3) :
    ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧ sigma 1 x = a*A*t^3 := by
  obtain ⟨p,q,r,t,lp,lq,lr,hp,hq,hr,he⟩ := h
  have pq := (Nat.coprime_primes hp hq).mpr lq.ne
  have pr := (Nat.coprime_primes hp hr).mpr (lq.trans lr).ne
  have qr := (Nat.coprime_primes hq hr).mpr lr.ne
  refine ⟨p*q*r,t,Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos,?_,?_⟩
  · exact ((Nat.coprime_of_lt_prime hR.ne' lp hp).symm.mul_right
      (Nat.coprime_of_lt_prime hR.ne' (lp.trans lq) hq).symm).mul_right
        (Nat.coprime_of_lt_prime hR.ne' ((lp.trans lq).trans lr) hr).symm
  · rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),
      isMultiplicative_sigma.map_mul_of_coprime pq,score hp,score hq,score hr,he]

theorem OMA.solution : OMA.R_oeis_a334339_R2.H1 := by
  intro clusters f hf
  obtain ⟨i,j,A,lt,h⟩ := clusters f hf
  refine ⟨i,j,lt,?_⟩
  intro R hR
  obtain ⟨x,u,px,cx,sx⟩ := triple R (f i) A hR (h _ _ (.inl rfl))
  obtain ⟨y,v,py,cy,sy⟩ := triple (R*x) (f j) A (by positivity) (h _ _ (.inr rfl))
  obtain ⟨z,w,pz,cz,sz⟩ := triple (R*(x*y)) (f j) A (by positivity) (h _ _ (.inr rfl))
  obtain ⟨ry,xy⟩ := Nat.coprime_mul_iff_left.mp cy
  obtain ⟨rz,xyz⟩ := Nat.coprime_mul_iff_left.mp cz
  refine ⟨x*y*z,A*u*v*w,by positivity,(cx.mul_right ry).mul_right rz,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime xyz,
    isMultiplicative_sigma.map_mul_of_coprime xy,sx,sy,sz]
  ring
