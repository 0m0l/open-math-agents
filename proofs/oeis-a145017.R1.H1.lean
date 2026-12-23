import OMAReductions.R_oeis_a145017_R1

open OMA.S_oeis_a145017

private theorem splitNorm (m : ℕ) (hm : IsSquare (r m)) :
    ∃ x y : ℕ, x^2+y^2 = m ∧ x^2 ≤ m ∧ y^4 ≤ 4*m := by
  obtain ⟨y,hy⟩ := hm.exists_sq
  unfold r at hy
  have hx := Nat.sqrt_le m
  rw [← pow_two] at hx
  have e : m.sqrt^2+y^2 = m := by omega
  have le : y^2 ≤ 2*m.sqrt := by
    have := Nat.lt_succ_sqrt' m
    rw [Nat.succ_eq_add_one] at this
    nlinarith
  exact ⟨m.sqrt,y,e,hx,by nlinarith [Nat.pow_le_pow_left le 2]⟩

private theorem crossBound (x v k p : ℕ) (hp : 0 < p) (h : 64*k^3 < p)
    (hx : x^2 ≤ k*p) (hv : v^4 ≤ 4*(k*p)) : 2*(x*v) < p := by
  have h4 : (2*(x*v))^4 < p^4 := calc
    _ = 16*((x^2)^2*v^4) := by ring
    _ ≤ 16*((k*p)^2*(4*(k*p))) :=
      Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.pow_le_pow_left hx 2) hv)
    _ = 64*k^3*p^3 := by ring
    _ < p*p^3 := (Nat.mul_lt_mul_right (by positivity : 0 < p^3)).mpr h
    _ = p^4 := by ring
  exact lt_of_not_ge (fun he => h4.not_ge (Nat.pow_le_pow_left he 4))

private theorem smallRoots (a b p : ℕ) (hp : p.Prime) (ha : 2*a < p) (hb : 2*b < p)
    (e : (a : ZMod p)^2 = (b : ZMod p)^2) : a = b := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ((ZMod.natCast_eq_natCast_iff a b p).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have hs : ((a+b : ℕ) : ZMod p) = (↑(0:ℕ) : ZMod p) := by
      rw [Nat.cast_add,h,neg_add_cancel,Nat.cast_zero]
    have := ((ZMod.natCast_eq_natCast_iff _ _ p).mp hs).eq_of_lt_of_lt (by omega) hp.pos
    omega

theorem OMA.solution : OMA.R_oeis_a145017_R1.H1 := by
  intro k s p hp hlarge hs hk hr
  obtain ⟨x,y,e,hx,hy⟩ := splitNorm _ hk
  obtain ⟨u,v,f,hu,hv⟩ := splitNorm _ hr
  have le := Nat.mul_le_mul_right p hs
  have b1 := crossBound x v k p hp.pos hlarge hx (hv.trans (Nat.mul_le_mul_left 4 le))
  have b2 := crossBound u y k p hp.pos hlarge (hu.trans le) hy
  have E : (x:ZMod p)^2 + (y:ZMod p)^2 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_pow] using (show ((x^2+y^2:ℕ):ZMod p) = 0 by rw [e,Nat.cast_mul,ZMod.natCast_self,mul_zero])
  have F : (u:ZMod p)^2 + (v:ZMod p)^2 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_pow] using (show ((u^2+v^2:ℕ):ZMod p) = 0 by rw [f,Nat.cast_mul,ZMod.natCast_self,mul_zero])
  have eq : x*v = u*y := by
    apply smallRoots _ _ _ hp b1 b2
    rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,eq_neg_of_add_eq_zero_left E,
      eq_neg_of_add_eq_zero_left F]
    ring
  have dot : (x*u+y*v)^2 = k*s*p^2 := by
    have L : (x*u+y*v)^2+(x*v)^2+(u*y)^2 =
        (x^2+y^2)*(u^2+v^2)+2*(x*v)*(u*y) := by ring
    rw [eq,e,f] at L
    linarith only [L]
  have hp0 := hp.pos
  obtain ⟨t,ht⟩ := hp.dvd_of_dvd_pow (show p ∣ (x*u+y*v)^2 by
    rw [dot]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  rw [ht,mul_pow,mul_comm (p^2)] at dot
  exact ⟨t,by rw [← pow_two]; exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < p^2) dot.symm⟩
