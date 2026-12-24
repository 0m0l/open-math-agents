import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1

/-! A denominator divisible by three would force an infinite descent in the ellipse. -/

namespace QuarticDescent

private lemma dropThree (x : ℤ) (h : 3 * (x : ZMod 9) = 0) : 3 ∣ x := by
  have hd : (9 : ℤ) ∣ 3*x := by
    rw [← show ((9 : ℕ) : ℤ) = 9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  obtain ⟨k,hk⟩ := hd
  exact ⟨k, by omega⟩

private lemma descent (A d : ℤ) (ha : ¬ 3 ∣ A) (hd : 3 ∣ d)
    (e : ℕ) (he : 0 < e) (x y : ℤ)
    (ell : x^2 + x*y + y^2 = 3*(e:ℤ)^2)
    (prod : A*(e:ℤ)^3 = |x*y*(x+y)| * d^3) : False := by
  induction e using Nat.strong_induction_on generalizing x y with
  | h e ih =>
    have p : Prime (3 : ℤ) := by norm_num
    have dv : (3 : ℤ) ∣ A*(e:ℤ)^3 := by rw [prod]; exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
    have de : 3 ∣ e := by
      exact_mod_cast p.dvd_of_dvd_pow ((p.dvd_mul.mp dv).resolve_left ha)
    obtain ⟨f,rfl⟩ := de
    have eq := congrArg (fun z : ℤ => (z : ZMod 9)) ell
    simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      Nat.cast_mul,Nat.cast_ofNat] at eq
    have rule : ∀ u v w : ZMod 9, u^2 + u*v + v^2 = 3*(3*w)^2 →
        3*u = 0 ∧ 3*v = 0 := by decide +kernel
    obtain ⟨hx,hy⟩ := rule x y f eq
    obtain ⟨u,rfl⟩ := dropThree x hx
    obtain ⟨v,rfl⟩ := dropThree y hy
    push_cast at ell prod
    apply ih f (by omega) (by omega) u v
    · linarith
    · rw [show 3*u*(3*v)*(3*u+3*v) = 27*(u*v*(u+v)) by ring, abs_mul,
        abs_of_pos (by decide : (0:ℤ) < 27)] at prod
      linarith

end QuarticDescent

theorem OMA.solution : OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨d,hd,_,_,a,b,c,_,_,_,_,_,_,_,sphere,prim,e,x,y,he,_,ell,_,prod⟩
  have hs := congrArg (fun z : ℕ => (z : ZMod 3)) sphere
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hs
  have rule : ∀ u v w t : ZMod 3, u^2+v^2+w^2 = 3*t^2 →
      2*u*v*w = 0 → u = 0 ∧ v = 0 ∧ w = 0 := by decide +kernel
  have unit : ¬ 3 ∣ 2*a*b*c := by
    intro h
    rw [← ZMod.natCast_eq_zero_iff] at h
    push_cast at h
    obtain ⟨ha,hb,hc⟩ := rule a b c d hs h
    rw [ZMod.natCast_eq_zero_iff] at ha hb hc
    have bad := Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
    rw [prim] at bad
    omega
  exact QuarticDescent.descent (2*(a:ℤ)*b*c) d (by exact_mod_cast unit)
    (by exact_mod_cast hd) e he x y ell prod
