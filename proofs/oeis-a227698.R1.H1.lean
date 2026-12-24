import OMAReductions.R_oeis_a227698_R1

open Finset

private theorem primPair {a b m : ℕ} (ht : b ≤ a*m) (hs : a ≤ b*m)
    (cop : a.Coprime b) (dv : a^2+b^2 ∣ m) :
    (a*m-b).Coprime (a+b*m) ∧ (a*m+b).Coprime (b*m-a) := by
  have contra (p : ℕ) (hp : Nat.Prime p) (x : p ∣ a) (y : p ∣ b) : False := by
    have d := Nat.dvd_gcd x y
    rw [cop] at d
    exact hp.not_dvd_one d
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp l r
    have eq : a*(a+b*m) = b*(a*m-b)+(a^2+b^2) := by
      have e := congrArg (b * ·) (Nat.sub_add_cancel ht)
      nlinarith
    have d : p ∣ a^2+b^2 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right l b)).mpr
      (eq ▸ dvd_mul_of_dvd_right r a)
    have pm := d.trans dv
    have pa := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right pm b)).mpr r
    have pb := (Nat.dvd_add_iff_right l).mpr
      (by rw [Nat.sub_add_cancel ht];exact dvd_mul_of_dvd_right pm a)
    exact contra p hp pa pb
  · apply Nat.coprime_of_dvd
    intro p hp l r
    have eq : b*(a*m+b) = a*(b*m-a)+(a^2+b^2) := by
      have e := congrArg (a * ·) (Nat.sub_add_cancel hs)
      nlinarith
    have d : p ∣ a^2+b^2 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right r a)).mpr
      (eq ▸ dvd_mul_of_dvd_right l b)
    have pm := d.trans dv
    have pb := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pm a)).mpr l
    have pa := (Nat.dvd_add_iff_right r).mpr
      (by rw [Nat.sub_add_cancel hs];exact dvd_mul_of_dvd_right pm b)
    exact contra p hp pa pb

private theorem multN {a b m : ℕ} (ht : b ≤ a*m) (hs : a ≤ b*m) :
    (a*m-b)^2+(a+b*m)^2 = (a^2+b^2)*(m^2+1) ∧
    (a*m+b)^2+(b*m-a)^2 = (a^2+b^2)*(m^2+1) := by
  have e := Nat.sub_add_cancel ht
  have f := Nat.sub_add_cancel hs
  constructor
  · linear_combination ((a*m-b)+a*m)*e - b*e
  · linear_combination ((b*m-a)+b*m)*f - a*f

private theorem inject {x y : ℕ} (hx : 0 < x)
    {a b c d : ℕ} (hab : b*y ≤ a*x) (hcd : d*y ≤ c*x)
    (e : a*x-b*y = c*x-d*y) (f : a*y+b*x = c*y+d*x) : a = c ∧ b = d := by
  have g : a*x+d*y = c*x+b*y := by omega
  have ne : 0 < x^2+y^2 := by positivity
  constructor
  · apply Nat.eq_of_mul_eq_mul_left ne
    linear_combination x*g + y*f
  · apply Nat.eq_of_mul_eq_mul_left ne
    linear_combination x*f - y*g

theorem OMA.solution : OMA.R_oeis_a227698_R1.H1 := by
  intro k L
  induction k with
  | zero =>
    let b := L.factorial
    refine ⟨{(1+2*b,b)},(1+2*b)^2+b^2,by simp,?_⟩
    intro z hz
    obtain rfl := mem_singleton.mp hz
    refine ⟨Nat.factorial_pos _,by simp, rfl,?_,fun p hp le => Or.inr (Nat.dvd_factorial hp.pos le)⟩
    exact Nat.Coprime.symm ((Nat.coprime_add_mul_right_right b 1 2).mpr (Nat.coprime_one_right _))
  | succ k ih =>
    obtain ⟨S,N,cs,h⟩ := ih
    obtain ⟨w,hw,maxi⟩ := S.exists_max_image Prod.fst (card_pos.mp (by omega))
    have nw := h w hw
    have pos : 0 < N := by rw [← nw.2.2.1];have := nw.1;positivity
    let m := N * L.factorial * (3*w.1 + 1)
    have dn : N ∣ m := by unfold m;exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have dl (p : ℕ) (hp : Nat.Prime p) (le : p ≤ L) : p ∣ m :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) N) _
    have big : 3*w.1 < m := Nat.lt_of_succ_le
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (Nat.factorial_pos _)))
    have mp : 0 < m := by omega
    let g (z : ℕ × ℕ) := (z.1*m-z.2,z.1+z.2*m)
    let y := (w.1*m+w.2,w.2*m-w.1)
    have sizes (z : ℕ × ℕ) (hz : z ∈ S) :
        z.2 ≤ z.1*m ∧ z.1 < z.2*m ∧ 2*(z.1+z.2*m) < z.1*m-z.2 := by
      obtain ⟨b,a,_⟩ := h z hz
      have u := maxi z hz
      have v := Nat.le_mul_of_pos_left m b
      have t := Nat.mul_le_mul_right m (show 2*z.2+1 ≤ z.1 by omega)
      rw [add_mul,one_mul,mul_assoc] at t
      omega
    have inj : Set.InjOn g S := by
      intro z hz t ht e
      obtain ⟨u,v⟩ := Prod.mk.inj e
      obtain ⟨l,r⟩ := inject (y:=1) mp (by simpa using (sizes z hz).1 : z.2*1 ≤ z.1*m)
        (by simpa using (sizes t ht).1 : t.2*1 ≤ t.1*m)
        (by simpa using u) (by simpa using v)
      exact Prod.ext l r
    have ny : y ∉ S.image g := by
      intro mem
      obtain ⟨z,hz,eq⟩ := mem_image.mp mem
      have le := Nat.mul_le_mul_right m (maxi z hz)
      have e := (Prod.mk.inj eq).1
      have := nw.1
      omega
    refine ⟨insert y (S.image g),N*(m^2+1),by rw [card_insert_of_notMem ny,card_image_of_injOn inj,cs],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|mem
    · obtain ⟨b,a,n,c,res⟩ := nw
      obtain ⟨l,r,_⟩ := sizes w hw
      have le := Nat.mul_lt_mul_of_pos_right a mp
      dsimp [y]
      refine ⟨by omega,by rw [mul_assoc] at le;omega,by rw [← n];exact (multN l r.le).2,
        (primPair l r.le c (n.symm ▸ dn)).2,?_⟩
      intro p hp small
      rcases res p hp small with u|u
      · exact Or.inr (Nat.dvd_sub (dvd_mul_of_dvd_right (dl p hp small) _) u)
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_right (dl p hp small) _) u)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
      obtain ⟨b,a,n,c,res⟩ := h t ht
      obtain ⟨l,r,f⟩ := sizes t ht
      dsimp [g]
      refine ⟨by positivity,f,by rw [← n];exact (multN l r.le).1,
        (primPair l r.le c (n.symm ▸ dn)).1,?_⟩
      intro p hp small
      rcases res p hp small with u|u
      · exact Or.inr (dvd_add u (dvd_mul_of_dvd_right (dl p hp small) _))
      · exact Or.inl (Nat.dvd_sub (dvd_mul_of_dvd_right (dl p hp small) _) u)
