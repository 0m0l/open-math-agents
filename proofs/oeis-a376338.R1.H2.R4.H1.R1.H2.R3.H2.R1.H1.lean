import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1

-- Credit: @HelpfulEngineer. Source: https://oeis.org/A376338


private theorem shortSide (p S A m : ℕ) (ps : p ≤ S) (mm : 0 < m)
    (ha : p < 17*A^4) (bound : A*p ≤ 128*m*S) :
    p^7 ≤ 17*(128*m)^4*S^6 ∧ p^6 ≤ 81*(128*m)^6*S^5 := by
  constructor
  · calc
      p^7 = p*p^4*p^2 := by ring
      _ ≤ 17*A^4*p^4*p^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha.le)
      _ = 17*(A*p)^4*p^2 := by ring
      _ ≤ 17*(128*m*S)^4*S^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left bound 4))
          (Nat.pow_le_pow_left ps 2)
      _ = _ := by ring
  · calc
      p^6 = p*p^4*p := by ring
      _ ≤ 17*A^4*p^4*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha.le)
      _ = 17*(A*p)^4*p := by ring
      _ ≤ 17*(128*m*S)^4*S := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 4)) ps
      _ = 17*(128*m)^4*S^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (by positivity) (by decide)))

private theorem gapScale (p x y z b : ℕ) (hp : 6143 ≤ p) (px : p < x)
    (xu : x < 3*p) (yz : y ≤ z) (bs : b = y+z)
    (e : 2*x*(x-1)*b+(p^4+1)=x*(p^3+1+2*x)) (m : 2*x*y*z=p^4+1) :
    (2*x+2*y-2)*(x-p) ≤ 26*p^2 := by
  have p0 : 0 < p := by omega
  have g : (x-p)*p^3 ≤ 2*x*x*b := by
    nlinarith only [e,congrArg (fun v : ℕ => v*p^3) (show x-p+p=x by omega),
      Nat.mul_le_mul_right b (Nat.mul_le_mul_left (2*x) (show x-1 ≤ x by omega)),
      px,hp,Nat.zero_le (x^2)]
  have byz : b*y ≤ 2*y*z := by
    nlinarith only [Nat.mul_le_mul_left y yz,congrArg (fun w : ℕ => w*y) bs]
  have q : y*(x-p) ≤ 7*p^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
    nlinarith only [Nat.mul_le_mul_right y g,Nat.mul_le_mul_left (2*x*x) byz,
      congrArg (fun v : ℕ => 2*x*v) m,Nat.mul_le_mul_right (p^4+1) xu.le,
      Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp 4),p0]
  nlinarith only [q,Nat.mul_le_mul xu.le (show x-p ≤ 2*p by omega),
    Nat.mul_le_mul_right (x-p) (show 2*x+2*y-2 ≤ 2*x+2*y by omega)]

-- The quotient J and v have a common leading term after rescaling.
-- The positive remainder is divisible by 64.
set_option maxHeartbeats 5000000 in
private theorem cancellation (p N l h K T v : ℤ)
    (hp : 0 < p) (hn : 0 < N) (hl : 4*N ≤ l) (low : l*N < h)
    (onN : 128 ∣ N) (dh : 4 ∣ h) (dv : 16 ∣ v)
    (ek : K = h*l^2+(2*N^2-l*N)*(2*N^2+l^2))
    (et : T = h*(4*N^2-N*l)+N*(l-2*N)*l*(N+l))
    (ev : v = N*l*h+N*l^3-h^2)
    (poly : K+p*T = p^2*v) (kp : 0 < K) (vp : 0 < v)
    (vb : p*v ≤ 2*N*l^3) :
    3*p ≤ N^3*l*h := by
  let J := p*v-T
  let D := h*v-N*(l-2*N)*J
  let B := N^3*l*h
  have l0 : 0 < l := by omega
  have h0 : 0 < h := lt_trans (mul_pos l0 hn) low
  have b0 : 0 < B := by unfold B; positivity
  have kj : p*J = K := by unfold J; linear_combination -poly
  have j0 : 0 < J := pos_of_mul_pos_right (kj.symm ▸ kp : 0 < p*J) hp.le
  have id : p*D = h*J + 2*B + 6*N^4*l^2 - 8*N^5*l + 8*N^6 + (N*l-4*N^2)*v := by
    have t : h*T-N*(l-2*N)*K =
        2*B + 6*N^4*l^2 - 8*N^5*l + 8*N^6 + (N*l-4*N^2)*v := by
      rw [et,ek,ev]
      unfold B
      ring
    have e : p*v = J+T := by unfold J; ring
    unfold D
    linear_combination h*e - N*(l-2*N)*kj + t
  have ll : 4*N^2 ≤ N*l := by nlinarith only [mul_le_mul_of_nonneg_left hl hn.le]
  have pd : 0 < D := by
    apply pos_of_mul_pos_right _ hp.le
    nlinarith only [id,mul_pos h0 j0,b0,show 0 < N^6 by positivity,
      mul_nonneg (sub_nonneg.mpr ll) vp.le,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ N^4*l by positivity),show 0 < N^5*l by positivity]
  have dm : 64 ∣ D := by
    unfold D
    exact dvd_sub (show 64 ∣ h*v from mul_dvd_mul dh dv)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _)
  have dl := Int.le_of_dvd pd dm
  have small : l*h ≤ B := by
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ N^3 by exact one_le_pow₀ (by omega))
      (mul_pos l0 h0).le]
  have hj : p*(h*J) ≤ B^2 := by
    have ku : K ≤ h*l^2 := by
      rw [ek]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith only [ll,sq_nonneg N]) (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left ku h0.le,
      congrArg (fun u : ℤ => h*u) kj, mul_self_le_mul_self (mul_pos l0 h0).le small]
  have vv : p*((N*l-4*N^2)*v) ≤ 2*B^2 := by
    have low' : N*l^2 ≤ B := by
      nlinarith only [small,mul_le_mul_of_nonneg_left low.le l0.le]
    nlinarith only [mul_le_mul_of_nonneg_left vb (mul_pos hn l0).le,
      mul_self_le_mul_self (by positivity) low',show 0 < p*N^2*v by positivity]
  have upper : p*D ≤ h*J+8*B+(N*l-4*N^2)*v := by
    unfold B at id ⊢
    nlinarith only [id,mul_le_mul_of_nonneg_left low.le (show 0 ≤ N^3*l by positivity),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ N^5 by positivity),sq_nonneg (N^3)]
  change 3*p ≤ B
  by_contra! bad
  nlinarith only [hj,vv,mul_le_mul_of_nonneg_left upper hp.le,
    mul_le_mul_of_nonneg_left dl (sq_nonneg p),mul_lt_mul_of_pos_left bad hp,
    mul_self_le_mul_self b0.le bad.le,sq_nonneg p]

-- Eliminating a produces a factor p(p+1). The remaining quadratic
-- in p has positive constant and linear terms, so its leading integer
-- coefficient is at most -112 by parity.
set_option maxHeartbeats 5000000 in
private theorem thirdCoefficient (p S r N a l : ℤ)
    (hp : 6 ≤ p) (hs : 4*p ≤ S) (hn : 0 < N) (hl : 4*N ≤ l)
    (ha : a = N*S+l) (hu : a+N ≤ N*p^2) (hu' : a+N ≤ l*p)
    (hu2 : a+N ≤ 3*N*S)
    (hr : N*r = a+p*l+2*N)
    (small : l*p^2 ≤ 9*N*S^2)
    (op : p%8=7) (onN : 128 ∣ N) (oa : a%4=2)
    (eq : ((p+1)*a+N)*(p*a+l)-2*N^2 = N^2*r*p^3) :
    p^7 ≤ 17*N^4*S^6 ∧ p^6 ≤ 81*N^6*S^5 := by
  have p0 : 0 < p := by omega
  have s0 : 0 < S := by omega
  have l0 : 0 < l := by omega
  let h := N^2*r*p^2-p*a^2-a*(a+N+l)
  have eh : l*(a+N)-2*N^2 = p*h := by
    unfold h
    linear_combination eq
  let U := 2*N^2-l*N
  let K := h*l^2+U*(2*N^2+l^2)
  let T := h*(4*N^2-N*l)+N*(l-2*N)*l*(N+l)
  let V := h^2-N*l*h-N*l^3
  have poly : K+p*T+p^2*V = 0 := by
    have el : a*l = U+p*h := by unfold U; linear_combination eh
    have w : ((p+1)*(a*l)+N*l)*(p*(a*l)+l^2)-2*N^2*l^2 =
        N*l*(a*l+p*l^2+2*N*l)*p^3 := by
      linear_combination l^2*eq + N*l^2*p^3*hr
    rw [el] at w
    apply mul_left_cancel₀ (show p*(p+1) ≠ 0 by positivity)
    unfold K T V
    unfold U at w ⊢
    linear_combination w
  have low : l*N < h := by
    apply lt_of_mul_lt_mul_left _ p0.le
    rw [← eh,ha]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_pos l0 hn).le,
      mul_le_mul_of_nonneg_left (show N ≤ l by omega) hn.le,
      mul_self_le_mul_self hn.le (show N ≤ l by omega),mul_pos p0 (mul_pos l0 hn)]
  have kp : 0 < K := by
    unfold K U
    nlinarith only [mul_lt_mul_of_pos_right low (show 0 < l^2 by positivity),
      mul_nonneg (show 0 ≤ l-N by omega) (show 0 ≤ l*N^2 by positivity),
      show 0 < N^4 by positivity]
  have top : h ≤ l^2 := by
    apply le_of_mul_le_mul_left _ p0
    nlinarith only [eh,mul_le_mul_of_nonneg_left hu' l0.le,sq_nonneg N]
  have neg : 4*N^2-N*l ≤ 0 := by nlinarith only [mul_le_mul_of_nonneg_left hl hn.le]
  have tp : 0 < T := by
    unfold T
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr top) neg,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ N^2*l by positivity),
      show 0 < N^3*l by positivity]
  have eh8 : h%8 = 4 := by
    have dN : 4 ∣ N*S := dvd_mul_of_dvd_left (by omega) _
    have ol : l%4=2 := by omega
    have e8 := congrArg (fun w : ℤ => w%8) eh
    change (l*(a+N)-2*N^2)%8 = p*h%8 at e8
    have d8 : 8 ∣ 2*N^2 := by
      rw [sq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega) _) _
    obtain ⟨v,ev⟩ := (show ∃ v : ℤ, l=4*v+2 from ⟨l/4,by omega⟩)
    obtain ⟨w,ew⟩ := (show ∃ w : ℤ, a+N=4*w+2 from ⟨(a+N)/4,by omega⟩)
    rw [ev,ew,show (4*v+2)*(4*w+2) = 8*(2*v*w+v+w)+4 by ring,
      Int.mul_emod p h,op] at e8
    omega
  have vn : V ≤ -112 := by
    have : V < 0 := by
      by_contra! hv
      nlinarith only [poly,kp,mul_pos p0 tp,mul_nonneg (sq_nonneg p) hv]
    have q : h^2%128 = 16 := by
      rcases (show h=16*(h/16)+4 ∨ h=16*(h/16)+12 by omega) with e|e
      · rw [show h^2=128*(2*(h/16)^2+h/16)+16 by nth_rw 1 [e]; ring]
        omega
      · rw [show h^2=128*(2*(h/16)^2+3*(h/16)+1)+16 by nth_rw 1 [e]; ring]
        omega
    have d1 : 128 ∣ N*l*h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left onN _) _
    have d2 : 128 ∣ N*l^3 := dvd_mul_of_dvd_left onN _
    unfold V at this ⊢
    omega
  have ku : K ≤ p*N*l^3 := by
    have hh : h ≤ p*N*l := by
      apply le_of_mul_le_mul_left _ p0
      nlinarith only [eh,mul_le_mul_of_nonneg_left hu l0.le,sq_nonneg N]
    have nu : U ≤ 0 := by unfold U; nlinarith only [neg,sq_nonneg N]
    unfold K
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg nu (show 0 ≤ 2*N^2+l^2 by positivity),
      mul_le_mul_of_nonneg_right hh (sq_nonneg l)]
  have tu : T ≤ N*l^3 := by
    unfold T
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h by nlinarith only [low,mul_pos l0 hn]) neg,
      show 0 < N^2*l^2 by positivity,show 0 < N^3*l by positivity]
  have bound : 112*p ≤ 2*N*l^3 := by
    apply le_of_mul_le_mul_left _ p0
    nlinarith only [poly,ku,mul_le_mul_of_nonneg_left tu p0.le,mul_le_mul_of_nonneg_left vn (sq_nonneg p)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ p^6 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 3) hn.le,
      show 0 < N^4*S^6 by positivity]
  have dv : 16 ∣ -V := by
    have dh : 4 ∣ h := by omega
    unfold V
    apply dvd_neg.mpr
    rw [sq]
    exact dvd_sub (dvd_sub (mul_dvd_mul dh dh) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (show 16 ∣ N by omega) _) _)) (dvd_mul_of_dvd_left (by omega) _)
  have vb : p*(-V) ≤ 2*N*l^3 := by
    apply le_of_mul_le_mul_left _ p0
    nlinarith only [poly,ku,mul_le_mul_of_nonneg_left tu p0.le]
  have cb := cancellation p N l h K T (-V) p0 hn hl low onN (by omega) dv rfl rfl
    (by unfold V; ring) (by linarith only [poly]) kp (by omega) vb
  have hh : p*h ≤ 3*l*N*S := by
    nlinarith only [eh,mul_le_mul_of_nonneg_left hu2 l0.le,sq_nonneg N]
  nlinarith only [mul_le_mul_of_nonneg_right cb (show 0 ≤ p^5 by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ N^3*l*p^4 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 2)
      (show 0 ≤ N^4*S by positivity)]

set_option maxHeartbeats 5000000 in
private theorem shareBound (p x y z N D : ℕ)
    (hp : 6143 ≤ p) (zz : p+1 < z) (xx : p+1 < x) (yy : p+1 < y) (x3 : x < 3*p)
    (hn : 0 < N) (m : 2*x*y*z = p^4+1)
    (sym : 2*(x*y+x*z+y*z)=p^3+1+2*(x+y+z))
    (op : p%8=7) (ox : x%2=1) (oy : y%2=1) (onN : 128 ∣ N) (od : D%2=1)
    (split : N*z = N+D*(p+1)) :
    p^7 ≤ 17*N^4*(2*x+2*y-2)^6 ∧ p^6 ≤ 81*N^6*(2*x+2*y-2)^5 := by
  zify [show 2 ≤ 2*x+2*y by omega] at hp zz xx yy x3 hn m sym split ⊢
  let P := 2*(x:ℤ)*y
  let S := 2*(x:ℤ)+2*y-2
  let r := P-p*S
  let a := (N:ℤ)*(p-1)*(p^2+1)-P*D
  let l := a-N*S
  have p0 : 0 < (p:ℤ) := by omega
  have hs : 4*(p:ℤ) ≤ S := by unfold S; omega
  have s0 : 0 < S := by omega
  have ps : S+3 ≤ P := by
    unfold S P
    nlinarith only [xx,yy,hp,mul_nonneg (show 0 ≤ (x:ℤ)-2 by omega) (show 0 ≤ (y:ℤ)-2 by omega)]
  have pp : 0 < P := by omega
  have pu : P ≤ 3*p*S := by
    unfold P S
    nlinarith only [mul_le_mul_of_nonneg_right x3.le (show 0 ≤ (y:ℤ) by omega),
      mul_nonneg p0.le (show 0 ≤ (x:ℤ)-1 by omega)]
  have e : (P-1)*(P-S-2)-2 = r*p^3 := by
    unfold r P S
    linear_combination (2*(x:ℤ)*y)*sym - (2*(x:ℤ)+2*y-2)*m
  have rp : 0 < r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (p:ℤ)^3 by positivity)
    nlinarith only [e,mul_nonneg pp.le (show 0 ≤ P-S-3 by omega),s0]
  have rl : 3*S ≤ r := by
    have high : 3*(p:ℤ)^2+1 ≤ P-S-2 := by
      have t : (p:ℤ)*S < P := by unfold r at rp; omega
      nlinarith only [t,mul_le_mul_of_nonneg_left hs (show 0 ≤ (p:ℤ)-1 by omega),hp,
        mul_le_mul_of_nonneg_right hp p0.le]
    have low : (p:ℤ)*S ≤ P-1 := by unfold r at rp; omega
    apply le_of_mul_le_mul_right _ (show 0 < (p:ℤ)^3 by positivity)
    nlinarith only [e,mul_le_mul low high (by positivity) (by omega),
      mul_le_mul_of_nonneg_right hs p0.le,
      hp,mul_le_mul_of_nonneg_right hp p0.le]
  have ea : ((p:ℤ)+1)*a = N*(P-2) := by
    unfold a P
    linear_combination (2*(x:ℤ)*y)*split - (N:ℤ)*m
  have el : ((p:ℤ)+1)*l = N*(r-S-2) := by
    unfold l r
    linear_combination ea
  have hl : 4*(N:ℤ) ≤ l := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)+1 by omega)
    nlinarith only [el,mul_le_mul_of_nonneg_left (show 4*((p:ℤ)+1) ≤ r-S-2 by omega) hn.le]
  have hu' : a+(N:ℤ) ≤ l*p := by
    have u : (N:ℤ)*(S+1) ≤ (p-1)*l := by
      apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)+1 by omega)
      have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show 2*S-2 ≤ r-S-2 by omega) hn.le)
        (show 0 ≤ (p:ℤ)-1 by omega)
      have j : ((p:ℤ)+1)*(S+1) ≤ (p-1)*(2*S-2) := by
        nlinarith only [mul_nonneg (show 0 ≤ (p:ℤ)-4 by omega) (show 0 ≤ S-4 by omega),hp,hs]
      nlinarith only [v,mul_le_mul_of_nonneg_left j hn.le,
        congrArg (fun w : ℤ => ((p:ℤ)-1)*w) el]
    unfold l at u ⊢
    linarith only [u]
  have hu : a+(N:ℤ) ≤ N*p^2 := by
    have pq : P ≤ (p:ℤ)^3 := by
      have z2 : 2 ≤ (z:ℤ) := by omega
      unfold P
      unfold S at s0 hs
      nlinarith only [sym,mul_nonneg (show 0 ≤ (z:ℤ)-2 by omega) s0.le,hs,hp]
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)+1 by omega)
    nlinarith only [ea,mul_le_mul_of_nonneg_left pq hn.le,
      mul_le_mul_of_nonneg_left (show (p:ℤ) ≤ (p:ℤ)^2 by nlinarith) hn.le,hn]
  have ru : r*p^3 ≤ (3*p*S)^2 := by
    nlinarith only [e,mul_self_le_mul_self pp.le pu,mul_nonneg pp.le s0.le,ps,s0]
  have small : l*p^2 ≤ 9*N*S^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (p:ℤ)^2 by positivity)
    have tl : l*(p:ℤ) ≤ N*r := by
      nlinarith only [el,hl,hn,mul_pos hn s0]
    nlinarith only [mul_le_mul_of_nonneg_left ru hn.le,
      mul_le_mul_of_nonneg_right tl (show 0 ≤ (p:ℤ)^3 by positivity)]
  have hr : (N:ℤ)*r = a+p*l+2*N := by unfold l at el ⊢; linear_combination -el
  have odA : a%4 = 2 := by
    obtain ⟨u,eu⟩ := (show ∃ u : ℤ, (x:ℤ) = 2*u+1 from ⟨x/2,by omega⟩)
    obtain ⟨v,ev⟩ := (show ∃ v : ℤ, (y:ℤ) = 2*v+1 from ⟨y/2,by omega⟩)
    obtain ⟨w,ew⟩ := (show ∃ w : ℤ, (D:ℤ) = 2*w+1 from ⟨D/2,by omega⟩)
    have m4 : 4 ∣ (N:ℤ)*(p-1)*(p^2+1) := by
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      omega
    unfold a P
    rw [eu,ev,ew]
    have t4 : 2*(2*u+1)*(2*v+1)*(2*w+1) =
        4*(4*u*v*w+2*u*v+2*u*w+2*v*w+u+v+w)+2 := by ring
    rw [t4]
    omega
  have hu2 : a+(N:ℤ) ≤ 3*N*S := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)+1 by omega)
    nlinarith only [ea,mul_le_mul_of_nonneg_left pu hn.le,
      mul_le_mul_of_nonneg_left hs hn.le,hn,mul_pos hn p0]
  apply thirdCoefficient p S r N a l (by omega) hs hn hl (by unfold l; ring) hu hu' hu2 hr small (by omega) (by omega) odA
  rw [show ((p:ℤ)+1)*a+N = N*(P-1) by linarith only [ea],
    show (p:ℤ)*a+l = N*(P-S-2) by unfold l; linarith only [ea]]
  linear_combination (N:ℤ)^2*e

private theorem octic (p : ℕ) (hp : p%4 = 3) (q : ℕ) (dq : 2*q ∣ p^4+1) :
    q % 8 = 1 := by
  induction q using Nat.recOnMul with
  | zero => simp at dq
  | one => decide
  | prime q hq =>
    have l : 2 < q := by
      have e : p^4%4 = 1 := by rw [Nat.pow_mod,hp]
      have := hq.two_le
      by_contra! h
      have : q = 2 := by omega
      subst q
      omega
    have := OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.eight p q hq l (dvd_trans (dvd_mul_left _ _) dq)
    omega
  | mul a b ha hb =>
    have da : 2*a ∣ p^4+1 := dvd_trans (by exact ⟨b,by ring⟩) dq
    have db : 2*b ∣ p^4+1 := dvd_trans (by exact ⟨a,by ring⟩) dq
    rw [Nat.mul_mod,ha da,hb db]

-- If q−1 = dA and p+1 = dk, then Ap ≡ −(A+k) modulo q.
private theorem sizable (p q A d : ℕ) (big : p+1 < q) (h : q = 8*(A*d)+1)
    (hd : 8*d ∣ p+1) (dv : q ∣ p^4+1) : p < 17*A^4 := by
  obtain ⟨k,hk⟩ := hd
  have da : 0 < 8*d := by
    by_contra! z
    have : d = 0 := by omega
    simp [this] at h
    omega
  have small : k ≤ A := by
    apply le_of_mul_le_mul_left _ da
    nlinarith only [big,h,hk]
  have pa : 0 < A := by
    by_contra! z
    have : A = 0 := by omega
    simp [this] at h
    omega
  have e : A*p+(A+k) = q*k := by
    rw [h]
    nlinarith only [congrArg (fun i : ℕ => A*i) hk]
  have a := congrArg (Nat.cast : ℕ → ZMod q) e
  push_cast at a
  rw [ZMod.natCast_self,zero_mul] at a
  have m := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at m
  have dd : q ∣ (A+k)^4+A^4 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    rw [eq_neg_of_add_eq_zero_right a]
    linear_combination (A : ZMod q)^4*m
  have le := Nat.le_of_dvd (by positivity) dd
  nlinarith only [big,le,Nat.pow_le_pow_left (show A+k ≤ 2*A by omega) 4]

set_option maxHeartbeats 5000000 in
private theorem cubic (p x b c : ℕ) (hd : 6144 ∣ p+1) (px : p < x) (x3 : x < 3*p)
    (hg : 8*x < (x-p)^2) (e : 2*x*(x-1)*b+(p^4+1)=x*(p^3+1+2*x))
    (f : x*b^2=x*c^2+2*(p^4+1)) :
    ∃ A B D : ℕ, p*(p-1)^2+(p-2) = A*B*D ∧ 8*A < 3*p ∧
      p < 17*A^4 ∧ p < 17*B^4 ∧ p < 17*D^4 ∧
      64*A < p^2 ∧ 64*B < p^2 ∧ 64*D < p^2 ∧
      ∃ i j k : ℕ, p+1 = 1024*(i*j*k) ∧ x = 8*(A*i)+1 ∧
        b = (8*(B*j)+1)+(8*(D*k)+1) ∧
        p^7 ≤ 17*(128*i*j)^4*(2*x+b-c-2)^6 ∧
        ∀ l m : ℕ, l.Prime → p+1 = 1024*(l*m) →
          (x-p)^6 ≤ 17*(128*m)^4*26^6*p^5 ∧
          (x-p)^5 ≤ 81*(128*m)^6*26^5*p^4 := by
  have hp : 6143 ≤ p := by omega
  have p0 : 0 < p := by omega
  have x0 : 0 < x := by omega
  have xx : p+1 < x := by
    by_contra! h
    rw [show x-p = 1 by omega] at hg
    norm_num at hg
    omega
  have cb : c < b := by
    by_contra! h
    nlinarith only [f,Nat.mul_le_mul_left x (Nat.pow_le_pow_left h 2),Nat.zero_le (p^4)]
  have par : b%2 = c%2 := by
    have odd : x%2 = 1 := by
      by_contra! z
      obtain ⟨i,hi⟩ := (show 2 ∣ x by omega)
      have t : p^4%4 = 1 := by rw [Nat.pow_mod,show p%4=3 by omega]
      have o : p^3%2 = 1 := by rw [Nat.pow_mod,show p%2=1 by omega]
      obtain ⟨j,hj⟩ := (show 2 ∣ p^3+1+2*x by omega)
      have l : 4 ∣ 2*x*(x-1)*b := ⟨i*(x-1)*b,by rw [hi]; ring⟩
      have r : 4 ∣ x*(p^3+1+2*x) := ⟨i*j,by rw [hj,hi];ring⟩
      omega
    have m := congrArg (fun v : ℕ => v%2) f
    change x*b^2%2 = (x*c^2+2*(p^4+1))%2 at m
    rw [Nat.add_mod,Nat.mul_mod x,Nat.mul_mod x,odd,one_mul,one_mul,
      Nat.mul_mod 2,Nat.pow_mod b,Nat.pow_mod c] at m
    rcases (show b%2=0 ∨ b%2=1 by omega) with i|i <;>
      rcases (show c%2=0 ∨ c%2=1 by omega) with j|j <;> norm_num [i,j] at m <;> omega
  let y := (b-c)/2
  let z := y+c
  have bs : b = y+z := by unfold z y; omega
  have cs : z = y+c := rfl
  have m : 2*x*y*z = p^4+1 := by
    rw [bs] at f
    unfold z at f ⊢
    nlinarith only [f]
  have a : 2*(x-1)*b*x + p^4+1 = x*p^3+x+2*x^2 := by nlinarith only [e]
  have ub : 8*b ≤ p^2+2*p := by
    have coef : p^2+2*p+8*x+4 ≤ 2*p*x := by
      nlinarith only [Nat.mul_le_mul_left p px.le,x3,hp,Nat.mul_le_mul_left p hp]
    apply le_of_mul_le_mul_right _ (show 0 < x*(x-1) from Nat.mul_pos x0 (by omega))
    have sq : 4*x*p ≤ x^2+4*p^2 := by
      zify
      nlinarith only [sq_nonneg ((x:ℤ)-2*p)]
    nlinarith only [a,Nat.mul_le_mul_left x coef,Nat.mul_le_mul_left (p^2) sq,
      congrArg (fun w : ℕ => (p^2+2*p)*x*w) (show x-1+1=x by omega)]
  have lb : (p+1)*b < y*z := by
    by_contra! h
    have v := Nat.mul_le_mul_left (2*x) h
    have k := Nat.mul_le_mul_left (p+1) ub
    have t := Nat.mul_le_mul_left (6*p) k
    nlinarith only [m,v,t,Nat.mul_le_mul_right ((p+1)*b) x3.le,
      Nat.mul_le_mul_left (p^3) hp,Nat.mul_le_mul_left (p^2) hp,Nat.zero_le (p^2)]
  have yy : p+1 < y := by
    by_contra! h
    nlinarith only [lb,Nat.mul_le_mul h (show z ≤ b by omega)]
  have zz : p+1 < z := by omega
  have dx : 2*x ∣ p^4+1 := ⟨y*z,by rw [← m];ring⟩
  have dy : 2*y ∣ p^4+1 := ⟨x*z,by rw [← m];ring⟩
  have dz : 2*z ∣ p^4+1 := ⟨x*y,by rw [← m];ring⟩
  obtain ⟨X,ex⟩ := (show ∃ X : ℕ, x = 8*X+1 from ⟨x/8,by have := octic p (by omega) x dx; omega⟩)
  obtain ⟨Y,ey⟩ := (show ∃ Y : ℕ, y = 8*Y+1 from ⟨y/8,by have := octic p (by omega) y dy; omega⟩)
  obtain ⟨Z,ez⟩ := (show ∃ Z : ℕ, z = 8*Z+1 from ⟨z/8,by have := octic p (by omega) z dz; omega⟩)
  let C := p*(p-1)^2+(p-2)
  have fc : (p+1)*C+2+p^3 = p^4 := by
    unfold C
    zify [show 1 ≤ p by omega,show 2 ≤ p by omega]
    ring
  have sym : 2*(x*y+x*z+y*z)=p^3+1+2*(x+y+z) := by
    apply Nat.eq_of_mul_eq_mul_left x0
    nlinarith only [e,m,congrArg (fun w : ℕ => 2*x*w*b) (show x-1+1=x by omega),
      congrArg (fun w : ℕ => 2*x*x*w) bs,congrArg (fun w : ℕ => 2*x*w) bs]
  obtain ⟨t,ht⟩ := (show 1024 ∣ p+1 by omega)
  have fact : X*Y*Z = C*t := by
    rw [ex,ey,ez] at m sym
    rw [ht] at fc
    nlinarith only [m,sym,fc]
  have cp : 0 < C := by unfold C; omega
  obtain ⟨L,D,l,d,hc⟩ := exists_dvd_and_dvd_of_dvd_mul (show C ∣ X*Y*Z from ⟨t,fact⟩)
  obtain ⟨A,B,a1,b1,hl⟩ := exists_dvd_and_dvd_of_dvd_mul l
  rw [hl] at hc
  obtain ⟨i,hi⟩ := a1
  obtain ⟨j,hj⟩ := b1
  obtain ⟨k,hk⟩ := d
  have tij : t = i*j*k := by
    apply Nat.eq_of_mul_eq_mul_left cp
    rw [← fact,hi,hj,hk,hc]
    ring
  rw [tij] at ht
  rw [hi] at ex
  rw [hj] at ey
  rw [hk] at ez
  have ai : A ≤ X := Nat.le_of_dvd (by omega) ⟨i,hi⟩
  have bj : B ≤ Y := Nat.le_of_dvd (by omega) ⟨j,hj⟩
  have dk : D ≤ Z := Nat.le_of_dvd (by omega) ⟨k,hk⟩
  have ax := sizable p x A i xx ex (by exact ⟨128*j*k,by rw [ht];ring⟩)
    (dvd_trans (dvd_mul_left _ _) dx)
  have byy := sizable p y B j yy ey (by exact ⟨128*i*k,by rw [ht];ring⟩)
    (dvd_trans (dvd_mul_left _ _) dy)
  have dz' := sizable p z D k zz ez (by exact ⟨128*i*j,by rw [ht];ring⟩)
    (dvd_trans (dvd_mul_left _ _) dz)
  have large : 6143*p ≤ p^2 := by nlinarith only [Nat.mul_le_mul_left p hp]
  refine ⟨A,B,D,hc,by omega,ax,byy,dz',?_,?_,?_,i,j,k,ht,ex,by rw [bs,ey,ez],?_⟩
  · omega
  · omega
  · omega
  have nn : 0 < 128*i*j := by
    by_contra! h
    nlinarith only [ht,Nat.mul_le_mul_right k h,hp]
  have v := shareBound p x y z (128*i*j) D hp zz xx yy x3 nn m sym
    (by omega) (by omega) (by omega) (by exact ⟨i*j,by ring⟩)
    (by
      by_contra! bad
      have d2 : 2 ∣ D := by omega
      have c2 : 2 ∣ C := by rw [hc]; exact dvd_mul_of_dvd_right d2 (A*B)
      have t2 : 2 ∣ p*(p-1)^2 :=
        dvd_mul_of_dvd_right (dvd_trans (show 2 ∣ p-1 by omega) (dvd_pow_self _ (by decide : 2 ≠ 0))) _
      unfold C at c2
      omega)
    (by rw [ez,ht];ring)
  rw [show 2*x+b-c-2 = 2*x+2*y-2 by omega]
  refine ⟨v.1,?_⟩
  intro l m' prime fac
  let S := 2*x+2*y-2
  have ps : p ≤ S := by unfold S; omega
  have mp : 0 < m' := by
    by_contra! h
    rw [show m' = 0 by omega] at fac
    simp at fac
  have fs : i*j*k = l*m' := by omega
  have u : p^7 ≤ 17*(128*m')^4*S^6 ∧ p^6 ≤ 81*(128*m')^6*S^5 := by
    have dd : l ∣ i*j*k := ⟨m',fs⟩
    rcases prime.dvd_mul.mp dd with d1|d1
    · rcases prime.dvd_mul.mp d1 with di|dj
      · obtain ⟨w,hw⟩ := di
        have fm : m' = w*j*k := by
          apply Nat.eq_of_mul_eq_mul_left prime.pos
          rw [← fs,hw];ring
        have ml : j*k ≤ m' := Nat.le_of_dvd mp ⟨w,by rw [fm];ring⟩
        apply shortSide p S A m' ps mp ax
        have h : A*(p+1) = 128*(j*k)*(x-1) := by
          rw [ht,ex,Nat.add_sub_cancel]; ring
        exact le_trans (Nat.mul_le_mul_left A (by omega : p ≤ p+1))
          (h.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 ml) (by unfold S; omega)))
      · obtain ⟨w,hw⟩ := dj
        have fm : m' = i*w*k := by
          apply Nat.eq_of_mul_eq_mul_left prime.pos
          rw [← fs,hw];ring
        have ml : i*k ≤ m' := Nat.le_of_dvd mp ⟨w,by rw [fm];ring⟩
        apply shortSide p S B m' ps mp byy
        have h : B*(p+1) = 128*(i*k)*(y-1) := by
          rw [ht,ey,Nat.add_sub_cancel]; ring
        exact le_trans (Nat.mul_le_mul_left B (by omega : p ≤ p+1))
          (h.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 ml) (by unfold S; omega)))
    · obtain ⟨w,hw⟩ := d1
      have fm : m' = i*j*w := by
        apply Nat.eq_of_mul_eq_mul_left prime.pos
        rw [← fs,hw];ring
      have ml : i*j ≤ m' := Nat.le_of_dvd mp ⟨w,fm⟩
      constructor
      · exact v.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 17
          (Nat.pow_le_pow_left (by nlinarith only [ml]) 4)))
      · exact v.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 81
          (Nat.pow_le_pow_left (by nlinarith only [ml]) 6)))
  have g : S*(x-p) ≤ 26*p^2 := gapScale p x y z b hp px x3 (by omega) bs e m
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < p^7 by positivity)
    calc
      p^7*(x-p)^6 ≤ 17*(128*m')^4*S^6*(x-p)^6 := Nat.mul_le_mul_right _ u.1
      _ = 17*(128*m')^4*(S*(x-p))^6 := by ring
      _ ≤ 17*(128*m')^4*(26*p^2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 6)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (show 0 < p^6 by positivity)
    calc
      p^6*(x-p)^5 ≤ 81*(128*m')^6*S^5*(x-p)^5 := Nat.mul_le_mul_right _ u.2
      _ = 81*(128*m')^6*(S*(x-p))^5 := by ring
      _ ≤ 81*(128*m')^6*(26*p^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 5)
      _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1.H1 := by
  refine ⟨?_,cubic⟩
  intro p x b c hx hp e f
  have test : ∀ i : ZMod 49, i.val % 7 = 1 → ∀ j s : ZMod 49,
      2*j*(j-1)*s + (i^4+1) = j*(i^3+1+2*j) → ∀ t : ZMod 49,
      j*s^2 = j*t^2 + 2*(i^4+1) → i = 8 := by decide +kernel
  have h : (p : ZMod 49).val % 7 = 1 := by
    change p%49%7 = 1
    rwa [Nat.mod_mod_of_dvd p (by decide : 7 ∣ 49)]
  have a := congrArg (Nat.cast : ℕ → ZMod 49) e
  have d := congrArg (Nat.cast : ℕ → ZMod 49) f
  push_cast [Nat.cast_sub hx] at a d
  exact congrArg ZMod.val (test p h x b a c d)


