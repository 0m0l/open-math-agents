import OMAReductions.R_oeis_a399970_R1_H4_R1
import Mathlib
namespace QuadPair
variable {d x y : ℕ}
private lemma diff (lo : 1 < x) (hx : (x:ZMod d)^2=1) : d ∣ x^2-1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have le : 1 ≤ x^2 := by nlinarith
  rw [Nat.cast_sub le,Nat.cast_pow,hx,Nat.cast_one,sub_self]

private lemma oddlift (lo : 1 < x) (hx : (x:ZMod d)^2=1) (ev : 2∣d) :
    x%2=1 := by
  have z := ev.trans (diff lo hx)
  obtain ⟨k,hk⟩ := z
  have le : 1 ≤ x^2 := by nlinarith
  have e : x^2%2=1 := by omega
  rw [sq,Nat.mul_mod] at e
  have : x%2=0 ∨ x%2=1 := by omega
  rcases this with h|h
  · rw [h] at e;contradiction
  exact h

private lemma force {r v : ℕ} (hd : 0 < d)
    (ve : x*y+v=r*d) (f : x^2+y^2+v^2+2*x*y*v=d^2+1)
    (e : 1+x+y=v) : d=2*r*(x+y) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [←e] at f ve
  nlinarith only [f,congrArg (fun w => 2*w*(x+y)) ve]

private theorem pair [NeZero d] {v r : ℕ}
    (lo : 1 < x) (lt : x < y) (hi : x+y < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1)
    (vl : 1 < v) (ve : x*y+v=r*d) (f : x^2+y^2+v^2+2*x*y*v=d^2+1) :
    ((1+(x:ZMod d))*(1+y) = 0 → d=2*r*(x+y)) ∧
    (¬4∣d → (1+(x:ZMod d))*(1+y) ≠ 0 ∧ (1+(x:ZMod d))*(1-y) ≠ 0) ∧
    (1-(x:ZMod d))*(1+y) ≠ 0 ∧ (1-(x:ZMod d))*(1-y) ≠ 0 := by
  have hd : 0 < d := by omega
  have ly : 1 < y := by omega
  have ub : x+y+v ≤ d := by
    have pos : 0 < (v-1)*(x-1)*(y-1) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h : (x+y+v-1)^2 < d^2 := by
      zify [vl.le,lo.le,ly.le,show 1 ≤ x+y+v by omega] at pos f ⊢
      linarith only [pos,f]
    have := lt_of_not_ge (fun u => (not_le_of_gt h) (Nat.pow_le_pow_left u _))
    omega
  have modv : (x:ZMod d)*y+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ve,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have inj (a b : ℕ) (u : a < d) (t : b < d) (h : (a:ZMod d)=(b:ZMod d)) : a=b := by
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt u,ZMod.val_natCast_of_lt t] at e
  have plus (h : (1+(x:ZMod d))*(1+y)=0) : d=2*r*(x+y) := by
    apply force hd ve f
    apply inj _ _ (by omega) (by omega)
    push_cast
    linear_combination h-modv
  have four (m : ℕ) (hm : m=x+y ∨ x+m=y) (eq : d=2*r*m) : 4∣d := by
    have ev : 2∣d := ⟨r*m,by rw [eq];ring⟩
    have ox := oddlift lo hx ev
    have oy := oddlift ly hy ev
    obtain ⟨k,hk⟩ : 2∣m := by omega
    exact ⟨r*k,by rw [eq,hk];ring⟩
  refine ⟨plus,?_,?_,?_⟩
  · intro n4
    refine ⟨fun h => n4 (four _ (Or.inl rfl) (plus h)),?_⟩
    intro h
    have eq : 1+x+v=y := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination h+modv
    apply n4
    apply four (1+v) (Or.inr (by omega))
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [←eq] at f ve
    nlinarith only [f,congrArg (fun w => 2*w*(1+v)) ve]
  · intro h
    have eq : 1+y+v=x := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination h+modv
    omega
  · intro h
    have eq : x+y+v-1=0 := by
      apply inj _ _ (by omega) (by omega)
      rw [Nat.cast_sub (by omega)]
      push_cast
      linear_combination modv-h
    omega

end QuadPair
namespace QuadFace
variable {d x y z a b : ℕ}
private lemma entry (lo : 1 < x) (hx : (x:ZMod d)^2=1) :
    ∃ a : ℕ, 0 < a ∧ x^2=a*d+1 := by
  obtain ⟨a,ha⟩ := QuadPair.diff lo hx
  have e : x^2=a*d+1 := by
    have := Nat.pow_lt_pow_left lo (by decide : 2≠0)
    rw [mul_comm] at ha
    omega
  refine ⟨a,?_,e⟩
  by_contra! h
  nlinarith only [e,Nat.pow_lt_pow_left lo (by decide : 2≠0),show a*d=0 by rw [show a=0 by omega,zero_mul]]

private lemma root (hd : 0 < d) (ex : x^2=a*d+1) (ey : y^2=b*d+1)
    (edge : IsSquare ((x^2-1)*(y^2-1)+d^2)) : ∃ r : ℕ, r^2=a*b+1 := by
  obtain ⟨w,hw⟩ := edge
  rw [ex,ey,Nat.add_sub_cancel,Nat.add_sub_cancel,←sq] at hw
  have e : w^2=d^2*(a*b+1) := by rw [←hw];ring
  obtain ⟨r,hr⟩ : d∣w := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨_,e⟩
  rw [hr,mul_pow] at e
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) e⟩

private theorem lower {b c d t y z : ℕ} (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (et : t^2=b*c+1) (ey : y^2=b*d+1) (ez : z^2=c*d+1) :
    b+c+2*t ≤ d := by
  have hd : 0 < d := by omega
  have ht : b < t := by nlinarith only [et,Nat.mul_lt_mul_of_pos_left hbc hb]
  have u : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
  have low : b+c < d := by
    by_contra! h
    have e : (t*d)^2  <  (y*z)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d h]
    have gt : t*d < y*z := by exact lt_of_not_ge (fun w => (not_le_of_gt e) (Nat.pow_le_pow_left w _))
    have g := Nat.pow_le_pow_left gt 2
    have l : b+c < d+2*t := by omega
    nlinarith only [u,g,Nat.mul_lt_mul_of_pos_right l hd,congrArg (fun w => w*d^2) et]
  have gt : y*z < t*d := by
    have h : (y*z)^2  <  (t*d)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d (show b+c+1 ≤ d by omega),show 1 < d by omega]
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (Nat.pow_le_pow_left w _))
  have lower : b+c+2*t ≤ d := by
    have e := Nat.pow_le_pow_left (show y*z ≤ t*d-1 by omega) 2
    have extra : t*d-1+1=t*d := by omega
    have e' : (y*z)^2+2*(t*d)  ≤  (t*d)^2+1 := by
      nlinarith only [e,congrArg (fun w : ℕ => w^2) extra,extra]
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [e',u,congrArg (fun w => w*d^2) et]
  exact lower

private lemma aux {s : ℕ} (lo : 1 < x) (lt : x < y) (hi : x+y < d)
    (ex : x^2=a*d+1) (ey : y^2=b*d+1) (es : s^2=a*b+1) :
    ∃ u : ℕ, 1 < u ∧ x*y+u=s*d ∧ x^2+y^2+u^2+2*x*y*u=d^2+1 ∧
       u+2*s*u < d+2*u := by
  have hd : 0 < d := by omega
  have f : (s*d)^2+x^2+y^2=(x*y)^2+1+d^2 := by rw [mul_pow,mul_pow,es,ex,ey];ring
  have vw : x*y+1 < s*d := by
    have e : (x*y+1)^2 < (s*d)^2 := by
      nlinarith only [f,Nat.pow_lt_pow_left hi (by decide : 2≠0)]
    exact lt_of_not_ge (fun h => (not_le_of_gt e) (Nat.pow_le_pow_left h _))
  let u := s*d-x*y
  have ve : x*y+u=s*d := by unfold u;omega
  have vl : 1 < u := by unfold u;omega
  rw [←ve] at f
  have rel : x^2+y^2+u^2+2*x*y*u=d^2+1 := by linarith only [f]
  have lt' : u < d := by
    have h : u^2 < d^2 := by
      nlinarith only [rel,Nat.pow_lt_pow_left lo (by decide : 2≠0),
        Nat.zero_le (2*x*y*u),Nat.zero_le (y^2)]
    exact lt_of_not_ge (fun e => (not_le_of_gt h) (Nat.pow_le_pow_left e _))
  refine ⟨u,vl,ve,rel,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (show d*(u+2*s*u)<d*(d+2*u) from ?_)
  nlinarith only [rel,congrArg (fun z => 2*u*z) ve,Nat.mul_lt_mul_of_pos_left lt' (by omega : 0<u),
      Nat.pow_lt_pow_left lo (by decide : 2≠0),Nat.zero_le (y^2)]
end QuadFace
namespace QuadFace
private theorem like {d x y z u v : ℕ} (lo : 1 < x) (lt : x < y) (lz : 1 < z)
    (a : x^2+z^2+u^2+2*x*z*u=d^2+1)
    (b : y^2+z^2+v^2+2*y*z*v=d^2+1) :
    v < u ∧ (x+y=u+v → v=x) ∧ (x+u=y+v → v=x) := by
  have vu : v < u := by
    by_contra! h
    have le : 2*x*z*u ≤ 2*y*z*v := by gcongr
    nlinarith only [a,b,le,Nat.pow_le_pow_left h 2,Nat.pow_lt_pow_left lt (by decide : 2≠0)]
  refine ⟨vu,?_,?_⟩
  · intro h
    have e : x^2+u^2+2*y*v = y^2+v^2+2*x*u := by
      zify at h ⊢
      linear_combination ((x:ℤ)-u+v-y)*h
    have eq : x*u=y*v := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*(z+1) by omega)
      linarith only [e,a,b]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x+y by omega)
    nlinarith only [eq,congrArg (fun w => x*w) h]
  · intro h
    have e : x^2+u^2+2*x*u = y^2+v^2+2*y*v := by
      linarith only [congrArg (fun w : ℕ => w^2) h]
    have eq : x*u=y*v := by
      zify at a b e ⊢
      have nz : 2*((z:ℤ)-1) ≠ 0 := by omega
      apply mul_left_cancel₀ nz
      linarith only [a,b,e]
    by_contra ne
    have t : (x:ℤ)*u=y*(v:ℤ) := by exact_mod_cast eq
    have w : (x:ℤ)+u=y+(v:ℤ) := by exact_mod_cast h
    have r : ((y:ℤ)-x)*(v-x)=0 := by
      linear_combination ((x:ℤ)*w)-t
    rcases mul_eq_zero.mp r with hh|hh <;> omega
private def rich {d : ℕ} (F x y : ZMod d) : Prop :=
  (F*(1+x)≠0 ∧ F*(1-x)≠0) ∧ (F*(1+y)≠0 ∧ F*(1-y)≠0)
variable {d x y z : ℕ}
theorem faces [NeZero d] (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1))
    (e1 : IsSquare ((x^2-1)*(y^2-1)+d^2)) (e2 : IsSquare ((x^2-1)*(z^2-1)+d^2))
    (e3 : IsSquare ((y^2-1)*(z^2-1)+d^2)) :
    (((rich (1+(z:ZMod d)) x y ∧ rich (1-(z:ZMod d)) x y) ∨
      (4∣d ∧ (rich (1+(z:ZMod d)) x y ∨ rich (1-(z:ZMod d)) x y)))) ∧
    (1+(z:ZMod d))*(x+y) ≠ 0 ∧ (1+(z:ZMod d))*(x-y) ≠ 0 ∧
    (1-(z:ZMod d))*(x+y) ≠ 0 ∧ (1-(z:ZMod d))*(x-y) ≠ 0 := by
  have hd : 0 < d := by omega
  obtain ⟨a,ha,ex⟩ := entry lo hx
  obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
  obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
    have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
    omega)
  have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
    have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
    omega)
  obtain ⟨r,er⟩ := root hd ex ey e1
  obtain ⟨s,es⟩ := root hd ex ez e2
  obtain ⟨t,et⟩ := root hd ey ez e3
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have bb : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega,show a=1 by omega] at er
    nlinarith
  have cg := lower ha ab bc er es et
  have cc : 8 ≤ c := by omega
  have hs : 3 ≤ s := by nlinarith only [es,Nat.mul_le_mul (show 1 ≤ a from ha) cc]
  have ht : 5 ≤ t := by nlinarith only [et,Nat.mul_le_mul bb cc]
  obtain ⟨w,lw,ew,rw',hw⟩ := aux lo xy (by omega) ex ey er
  have sz : x+y<z := by
    have e : (x+y)^2 < z^2 := by nlinarith only [ex,ey,ez,ew,lw,Nat.mul_le_mul_right d cg]
    exact lt_of_not_ge (fun e' => (not_le_of_gt e) (Nat.pow_le_pow_left e' _))
  obtain ⟨u,lu,eu,ru,hu⟩ := aux lo (xy.trans yz) (by omega) ex ez es
  obtain ⟨v,lv,ev,rv,hv⟩ := aux (lo.trans xy) yz hi ey ez et
  have su : 5*u < d := by nlinarith only [hu,Nat.mul_le_mul_right u hs]
  have tv : 9*v < d := by nlinarith only [hv,Nat.mul_le_mul_right v ht]
  have ub : x+y+u+v < d := by omega
  have mu : (x:ZMod d)*z+u=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,eu,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have mv : (y:ZMod d)*z+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ev,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have nv : v ≠ x := by
    intro e
    rw [e] at mv
    apply h
    right
    linear_combination (x:ZMod d)*mv - hx
  obtain ⟨vu,one,two⟩ := like lo xy (by omega) ru rv
  have inj (a b : ℕ) (u : a < d) (t : b < d) (h : (a:ZMod d)=(b:ZMod d)) : a=b := by
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt u,ZMod.val_natCast_of_lt t] at e
  have px := QuadPair.pair lo (xy.trans yz) (by omega) hx hz lu eu ru
  have py := QuadPair.pair (lo.trans xy) yz hi hy hz lv ev rv
  refine ⟨?_,?_,?_,?_,?_⟩
  · have fullp (a : (1+(x:ZMod d))*(1+z)≠0) (b : (1+(y:ZMod d))*(1+z)≠0) :
        rich (1+(z:ZMod d)) x y :=
      ⟨⟨by rwa [mul_comm],by rw [mul_comm];exact px.2.2.1⟩,
       ⟨by rwa [mul_comm],by rw [mul_comm];exact py.2.2.1⟩⟩
    have fullm (a : (1+(x:ZMod d))*(1-z)≠0) (b : (1+(y:ZMod d))*(1-z)≠0) :
        rich (1-(z:ZMod d)) x y :=
      ⟨⟨by rwa [mul_comm],by rw [mul_comm];exact px.2.2.2⟩,
       ⟨by rwa [mul_comm],by rw [mul_comm];exact py.2.2.2⟩⟩
    by_cases four : 4∣d
    · right
      refine ⟨four,?_⟩
      by_contra! h
      have a : (1+(x:ZMod d))*(1+z)=0 ∨ (1+(y:ZMod d))*(1+z)=0 := by
        by_contra! h';exact h.1 (fullp h'.1 h'.2)
      have b : (1+(x:ZMod d))*(1-z)=0 ∨ (1+(y:ZMod d))*(1-z)=0 := by
        by_contra! h';exact h.2 (fullm h'.1 h'.2)
      have big : 2*r*(x+y)<d := by
        rcases a with t1|t1
        · rw [px.1 t1]
          have rs : r < s := by nlinarith only [er,es,Nat.mul_lt_mul_of_pos_left bc ha]
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 2*r < 2*s by omega) (by omega : 0 < x+y)) (Nat.mul_le_mul_left _ (by omega))
        rw [py.1 t1]
        have rt : r < t := by
          nlinarith only [er,et,Nat.mul_lt_mul_of_pos_left (ab.trans bc) hb]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 2*r < 2*t by omega) (by omega : 0 < x+y)) (Nat.mul_le_mul_left _ (by omega))
      have m1 : (1+(x:ZMod d))*(1+y)*(1+z)=0 := by
        rcases a with e|e
        · linear_combination (1+(y:ZMod d))*e
        linear_combination (1+(x:ZMod d))*e
      have m2 : (1+(x:ZMod d))*(1+y)*(1-z)=0 := by
        rcases b with e|e
        · linear_combination (1+(y:ZMod d))*e
        linear_combination (1+(x:ZMod d))*e
      have mw : (x:ZMod d)*y+w=0 := by
        rw [←Nat.cast_mul,←Nat.cast_add,ew,Nat.cast_mul,ZMod.natCast_self,mul_zero]
      have sw : 3*w < d := by nlinarith only [hw,Nat.mul_le_mul_right w hr]
      have ss : 2*(1+x+y)<d := by nlinarith only [big,Nat.mul_le_mul_right (x+y) hr,lo,xy]
      have eq : 2*(1+x+y)=2*w := by
        apply inj _ _ ss (by omega)
        push_cast
        linear_combination m1+m2-2*mw
      exact (ne_of_lt big) (QuadPair.force hd ew rw' (by omega)).symm
    left
    exact ⟨fullp (px.2.1 four).1 (py.2.1 four).1,fullm (px.2.1 four).2 (py.2.1 four).2⟩
  · intro p
    apply nv
    apply one
    apply inj _ _ (by omega) (by omega)
    push_cast
    linear_combination p-mu-mv
  · intro p
    have eq : x+v=y+u := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination p-mu+mv
    omega
  · intro p
    have eq : x+y+u+v=0 := by
      apply inj _ _ ub (by omega)
      push_cast
      linear_combination p+mu+mv
    omega
  · intro p
    apply nv
    apply two
    apply inj _ _ (by omega) (by omega)
    push_cast
    linear_combination p+mu-mv

end QuadFace
namespace QuadOpp
private theorem jump {a b c r s t : ℕ} (ha : 0 < a) (ab : a < b)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (cg : a+b+2*r<c) : 4*a*b<c := by
  let L := a+b+c+2*a*b*c
  let R := 2*r*s*t
  have hc : 0 < c := by omega
  have e : L^2+2*c*(a+b)+4*r^2=R^2+c^2+(a+b)^2 := by
    unfold L R
    rw [mul_pow (2*r*s),mul_pow (2*r),mul_pow 2,er,es,et]
    ring
  have h : R < L := by
    by_contra! h
    obtain ⟨k,hk⟩ : ∃ k, c=a+b+2*r+k+1 := ⟨c-(a+b+2*r)-1,by omega⟩
    rw [hk] at e
    nlinarith only [e,Nat.pow_le_pow_left h 2,Nat.zero_le k,Nat.zero_le r,
      Nat.zero_le (r*k),Nat.zero_le (k^2)]
  have l : (a+b)^2 < 2*c*(a+b) := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_right (show 4*a*b*c < c*c from ?_)
  have g : R^2 + 2*L ≤ L^2+1 := by
    obtain ⟨j,hj⟩ : ∃ j, L=R+1+j := ⟨L-(R+1),by omega⟩
    rw [hj]
    nlinarith only [Nat.zero_le (R*j),Nat.zero_le (j^2)]
  have ll : L=a+b+c+2*a*b*c := rfl
  nlinarith only [g,e,l,ll,ha,ab,hc,Nat.zero_le (r^2)]

private theorem bounds {a b c d r s t u v w : ℕ} (ha : 0 < a) (ab : a < b)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (cg : a+b+2*r<c) (dg : 4*b*c<d)
    (hu : d≤a+b+2*r*u) (hv : v+2*s*v<d+2*v) (hw : w+2*t*w<d+2*w) :
    1+v+w < u := by
  have hb : 0 < b := by omega
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have ar : a+1≤r := by nlinarith [Nat.mul_lt_mul_of_pos_left ab ha]
  have ba : a+2≤b := by
    by_contra! h
    nlinarith only [er,Nat.pow_le_pow_left ar 2,Nat.mul_le_mul_left a (show b≤a+1 by omega),ha]
  have rb : r < b := by
    nlinarith only [er,Nat.mul_le_mul_right b ba,hb]
  have ac := jump ha ab er es et cg
  have c4 : 4*a*b < c := ac
  have c4b : 4*b < c := by
    nlinarith only [c4,Nat.mul_le_mul_right b ha]
  have d16 : 16*(a+b+2*r)<d := by
    have e : 16*b*b < d := by nlinarith only [dg,Nat.mul_lt_mul_of_pos_left c4b hb]
    have h : 0 < (b:ℤ)-2 := by omega
    have ge : 4*b < b*b+4 := by
      zify
      nlinarith only [mul_pos h h]
    nlinarith only [e,ge,ba,rb]
  have hs : 2*r ≤ s := by
    by_contra! bad
    have se : 2 ≤ s := by nlinarith only [es,Nat.mul_pos ha (show 0<c by omega)]
    nlinarith only [es,c4,er,Nat.mul_le_mul_right c ha,se,
      Nat.pow_le_pow_left (show s+1≤2*r by omega) 2]
  have ht : 3*r ≤ t := by
    by_contra! bad
    nlinarith only [et,c4,er,Nat.mul_le_mul_right c (show 3≤b by omega),
      Nat.pow_le_pow_left bad.le 2,Nat.pow_le_pow_left hr 2]
  have sv : 7*(2*r*v) < 4*d := by
    nlinarith only [hv,Nat.mul_le_mul_right v hs,Nat.mul_le_mul_right v hr]
  have tw : 11*(2*r*w) < 4*d := by
    nlinarith only [hw,Nat.mul_le_mul_right w ht,Nat.mul_le_mul_right w hr]
  apply Nat.lt_of_mul_lt_mul_left (show (2*r)*(1+v+w)<(2*r)*u from ?_)
  nlinarith only [hu,sv,tw,d16,show 0 < d by omega]
end QuadOpp
namespace QuadFace
variable {d x y z : ℕ}
theorem opposite [NeZero d] (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1))
    (e1 : IsSquare ((x^2-1)*(y^2-1)+d^2)) (e2 : IsSquare ((x^2-1)*(z^2-1)+d^2))
    (e3 : IsSquare ((y^2-1)*(z^2-1)+d^2)) :
    (1-(x:ZMod d)*y-(x:ZMod d)*z+(y:ZMod d)*z) ≠ 0 ∧
    (1-(x:ZMod d)*y+(x:ZMod d)*z-(y:ZMod d)*z) ≠ 0 ∧
    (1+(x:ZMod d)*y-(x:ZMod d)*z-(y:ZMod d)*z) ≠ 0 ∧
    (1+(x:ZMod d)*y+(x:ZMod d)*z+(y:ZMod d)*z) ≠ 0 := by
  have hd : 0 < d := by omega
  obtain ⟨a,ha,ex⟩ := entry lo hx
  obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
  obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
    have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
    omega)
  have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
    have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
    omega)
  obtain ⟨r,er⟩ := root hd ex ey e1
  obtain ⟨s,es⟩ := root hd ex ez e2
  obtain ⟨t,et⟩ := root hd ey ez e3
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have bb : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega,show a=1 by omega] at er
    nlinarith
  have cg := lower ha ab bc er es et
  have cc : 8 ≤ c := by omega
  have hs : 3 ≤ s := by nlinarith only [es,Nat.mul_le_mul (show 1 ≤ a from ha) cc]
  have ht : 5 ≤ t := by nlinarith only [et,Nat.mul_le_mul bb cc]
  obtain ⟨w,lw,ew,rw',hw⟩ := aux lo xy (by omega) ex ey er
  have sz : x+y<z := by
    have e : (x+y)^2 < z^2 := by nlinarith only [ex,ey,ez,ew,lw,Nat.mul_le_mul_right d cg]
    exact lt_of_not_ge (fun e' => (not_le_of_gt e) (Nat.pow_le_pow_left e' _))
  obtain ⟨u,lu,eu,ru,hu⟩ := aux lo (xy.trans yz) (by omega) ex ez es
  obtain ⟨v,lv,ev,rv,hv⟩ := aux (lo.trans xy) yz hi ey ez et
  have su : 5*u < d := by nlinarith only [hu,Nat.mul_le_mul_right u hs]
  have tv : 9*v < d := by nlinarith only [hv,Nat.mul_le_mul_right v ht]
  have ub : x+y+u+v < d := by omega
  have mu : (x:ZMod d)*z+u=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,eu,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have mv : (y:ZMod d)*z+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ev,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  obtain ⟨vu,_,_⟩ := like lo xy (by omega) ru rv
  have inj (a b : ℕ) (u : a < d) (t : b < d) (h : (a:ZMod d)=(b:ZMod d)) : a=b := by
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt u,ZMod.val_natCast_of_lt t] at e
  have mw : (x:ZMod d)*y+w=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ew,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have uw := (like (lo.trans xy) yz lo (by linarith only [rw'] :
    y^2+x^2+w^2+2*y*x*w=d^2+1) (by linarith only [ru] :
    z^2+x^2+u^2+2*z*x*u=d^2+1)).1
  have sw : 3*w<d := by nlinarith only [hw,Nat.mul_le_mul_right w hr]
  have ub' : w+u+v+1<d := by omega
  have cd : c < d := Nat.lt_of_mul_lt_mul_right (show c*d < d*d by
    nlinarith only [ez,Nat.pow_lt_pow_left (show z<d by omega) (by decide : 2≠0)])
  have strict : b+c+2*t < d := by
    have le := lower hb bc cd et ey ez
    by_contra! h'
    have f : (y*z)^2+2*t*d=(t*d)^2+1 := by
      have e : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
      nlinarith only [e,congrArg (fun w : ℕ => w*d^2) et,
        congrArg (fun w : ℕ => w*d) (show b+c+2*t=d by omega)]
    rw [←ev] at f
    nlinarith only [f,ev,Nat.mul_le_mul_left v (show 2≤v by omega),
      Nat.mul_le_mul_left (y*z) (show 2≤v by omega),Nat.zero_le (y*z)]
  have d4 := QuadOpp.jump hb bc et ey ez strict
  have wr : d≤a+b+2*r*w := by
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [ex,ey,rw',congrArg (fun t => 2*t*w) ew,
      Nat.pow_lt_pow_left lw (by decide : 2≠0)]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have e : 1+w+u=v := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination j+mw+mu-mv
    omega
  · intro j
    have e : 1+w+v=u := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination j+mw-mu+mv
    omega
  · intro j
    have e : 1+u+v=w := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination j-mw+mu+mv
    rcases cg.eq_or_lt with q|q
    · have a1 : a+r=s := by
        apply (Nat.pow_left_inj (by decide : 2≠0)).mp
        rw [es,←q]
        nlinarith only [er]
      have a2 : b+r=t := by
        apply (Nat.pow_left_inj (by decide : 2≠0)).mp
        rw [et,←q]
        nlinarith only [er]
      have eq : z=x+y+1 := by
        rw [←a1] at eu
        rw [←a2] at ev
        rw [←q] at ez
        have g : (z-(x+y))^2=1^2 := by
          zify [sz.le] at eu ev ez ⊢
          zify at ex ey ew e
          linarith only [eu,ev,ez,ex,ey,ew,e]
        have := (Nat.pow_left_inj (by decide : 2≠0)).mp g
        omega
      have eq' : w=z := by
        rw [←q,eq] at ez
        nlinarith only [ex,ey,ew,ez,eq]
      rw [eq'] at mw
      apply h
      right
      linear_combination (z:ZMod d)*mw - hz
    exact (ne_of_lt (QuadOpp.bounds ha ab er es et q d4 wr hu hv)) e
  · intro j
    have e : 1=w+u+v := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination j-mw-mu-mv
    omega

end QuadFace
namespace QuadFace
private theorem faceAux {d x y z u v : ℕ} (lo : 1 < x) (xy : x < y) (lz : 1 < z)
    (ru : x^2+z^2+u^2+2*x*z*u=d^2+1)
    (rv : y^2+z^2+v^2+2*y*z*v=d^2+1)
    (mu : (x:ZMod d)*z+u=0) (mv : (y:ZMod d)*z+v=0)
    (nv : v≠x) (ub : x+y+u+v < d) :
    (1+(z:ZMod d))*(x+y) ≠ 0 ∧ (1+(z:ZMod d))*(x-y) ≠ 0 ∧
    (1-(z:ZMod d))*(x+y) ≠ 0 ∧ (1-(z:ZMod d))*(x-y) ≠ 0 := by
  obtain ⟨vu,one,two⟩ := like lo xy lz ru rv
  have inj (a b : ℕ) (u : a < d) (t : b < d) (h : (a:ZMod d)=(b:ZMod d)) : a=b := by
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt u,ZMod.val_natCast_of_lt t] at e
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    apply nv
    apply one
    apply inj _ _ (by omega) (by omega)
    push_cast
    linear_combination p-mu-mv
  · intro p
    have eq : x+v=y+u := by
      apply inj _ _ (by omega) (by omega)
      push_cast
      linear_combination p-mu+mv
    omega
  · intro p
    have eq : x+y+u+v=0 := by
      apply inj _ _ ub (by omega)
      push_cast
      linear_combination p+mu+mv
    omega
  · intro p
    apply nv
    apply two
    apply inj _ _ (by omega) (by omega)
    push_cast
    linear_combination p+mu-mv

private lemma small {d x y w r : ℕ} (lo : 1<x)
    (e : x*y+w=r*d) (rel : x^2+y^2+w^2+2*x*y*w=d^2+1)
    (lt : 3*w < d) : 6*r*w < 3*d+w := by
  apply Nat.lt_of_mul_lt_mul_left (show d*(6*r*w)<d*(3*d+w) from ?_)
  nlinarith only [rel,congrArg (fun z => 6*w*z) e,Nat.mul_le_mul_right w lt.le,
    Nat.pow_lt_pow_left lo (by decide : 2≠0),Nat.zero_le (y^2)]

private lemma large {d t v b c y z : ℕ}
    (bb : 3 ≤ b) (cc : 8 ≤ c) (ht : 5 ≤ t)
    (ey : y^2=b*d+1) (ez : z^2=c*d+1) (et : t^2=b*c+1)
    (hv : v+2*t*v<d+2*v) (vv : d<v^2) :
    3*z<d ∧ 5*y<d := by
  have t9 : 9*t*v<5*d := by nlinarith only [hv,Nat.mul_le_mul_right v ht]
  have k : 81*t^2<25*d := by
    apply Nat.lt_of_mul_lt_mul_right (show 81*t^2*d<25*d*d from ?_)
    nlinarith only [Nat.pow_lt_pow_left t9 (by decide : 2≠0),Nat.mul_le_mul_left (t^2) vv.le]
  have g : 9*c+1≤d := by nlinarith only [et,k,Nat.mul_le_mul_right c bb,cc]
  have f : 25*b+1≤d := by nlinarith only [et,k,Nat.mul_le_mul_left b cc,bb]
  constructor
  · by_contra! h
    nlinarith only [ez,Nat.mul_le_mul_right d g,Nat.pow_le_pow_left h 2,show 9<d by omega]
  · by_contra! h
    nlinarith only [ey,Nat.mul_le_mul_right d f,Nat.pow_le_pow_left h 2,show 25<d by omega]
variable {d x y z : ℕ}
theorem others [NeZero d] (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1))
    (e1 : IsSquare ((x^2-1)*(y^2-1)+d^2)) (e2 : IsSquare ((x^2-1)*(z^2-1)+d^2))
    (e3 : IsSquare ((y^2-1)*(z^2-1)+d^2)) :
    ((1+(x:ZMod d))*(y+z) ≠ 0 ∧ (1+(x:ZMod d))*(y-z) ≠ 0 ∧
     (1-(x:ZMod d))*(y+z) ≠ 0 ∧ (1-(x:ZMod d))*(y-z) ≠ 0) ∧
    ((1+(y:ZMod d))*(x+z) ≠ 0 ∧ (1+(y:ZMod d))*(x-z) ≠ 0 ∧
     (1-(y:ZMod d))*(x+z) ≠ 0 ∧ (1-(y:ZMod d))*(x-z) ≠ 0) := by
  have hd : 0 < d := by omega
  obtain ⟨a,ha,ex⟩ := entry lo hx
  obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
  obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
    have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
    omega)
  have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
    have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
    omega)
  obtain ⟨r,er⟩ := root hd ex ey e1
  obtain ⟨s,es⟩ := root hd ex ez e2
  obtain ⟨t,et⟩ := root hd ey ez e3
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have bb : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega,show a=1 by omega] at er
    nlinarith
  have cg := lower ha ab bc er es et
  have cc : 8 ≤ c := by omega
  have hs : 3 ≤ s := by nlinarith only [es,Nat.mul_le_mul (show 1 ≤ a from ha) cc]
  have ht : 5 ≤ t := by nlinarith only [et,Nat.mul_le_mul bb cc]
  obtain ⟨w,lw,ew,rw0,hw⟩ := aux lo xy (by omega) ex ey er
  obtain ⟨u,lu,eu,ru,hu⟩ := aux lo (xy.trans yz) (by omega) ex ez es
  obtain ⟨v,lv,ev,rv,hv⟩ := aux (lo.trans xy) yz hi ey ez et
  have su : 5*u < d := by nlinarith only [hu,Nat.mul_le_mul_right u hs]
  have tv : 9*v < d := by nlinarith only [hv,Nat.mul_le_mul_right v ht]
  have mu : (x:ZMod d)*z+u=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,eu,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have mv : (y:ZMod d)*z+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ev,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have nv : v ≠ x := by
    intro e
    rw [e] at mv
    apply h
    right
    linear_combination (x:ZMod d)*mv - hx
  have mw : (x:ZMod d)*y+w=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ew,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have vv : d<v^2 := by
    have e : (v:ZMod d)^2=1 := by
      rw [show (v:ZMod d)= -(y*z:ZMod d) by linear_combination mv,neg_sq,mul_pow,hy,hz,mul_one]
    have := Nat.le_of_dvd (show 0<v^2-1 by have := Nat.pow_lt_pow_left lv (by decide : 2≠0);omega)
      (QuadPair.diff lv e)
    omega
  obtain ⟨z3,y5⟩ := large bb cc ht ey ez et hv vv
  have wt : 3*w < d := by nlinarith only [hw,Nat.mul_le_mul_right w hr]
  have ww : 11*w < 3*d := by
    nlinarith only [small lo ew rw0 wt,Nat.mul_le_mul_right w hr]
  have uu : 17*u < 3*d := by
    nlinarith only [small lo eu ru (by omega),Nat.mul_le_mul_right u hs]
  have nu : u ≠ y := by
    intro e
    rw [e] at mu
    apply h
    right
    linear_combination (y:ZMod d)*mu - hy
  exact ⟨faceAux (u:=w) (v:=u) (lo.trans xy) yz lo (by linarith only [rw0]) (by linarith only [ru])
    (by rw [mul_comm];exact mw) (by rw [mul_comm];exact mu) nu (by omega),
    faceAux (u:=w) (v:=v) lo (xy.trans yz) (lo.trans xy) rw0 (by linarith only [rv])
      mw (by rw [mul_comm];exact mv) nv (by omega)⟩

end QuadFace
namespace QuadFace
variable {d x y z : ℕ}

private lemma removeTwo {v : ℕ} (a : 6*(1+x)<d) (b : 3*y<d) (c : 3*v<d)
    (e : (x:ZMod d)*y+v=0) :
    (2*(1+(x:ZMod d))*(1+y)=0 → (1+(x:ZMod d))*(1+y)=0) ∧
    (2*(1+(x:ZMod d))*(1-y)=0 → (1+(x:ZMod d))*(1-y)=0) := by
  have inj (i j : ℕ) (u : 2*i<d) (t : 2*j<d)
      (h : ((2*i:ℕ):ZMod d)=((2*j:ℕ):ZMod d)) : (i:ZMod d)=j := by
    have H := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt u,ZMod.val_natCast_of_lt t] at H
    rw [show i=j by omega]
  constructor
  · intro h
    have l := inj (1+x+y) v (by omega) (by omega) (by push_cast;linear_combination h-2*e)
    push_cast at l
    linear_combination l+e
  · intro h
    have l := inj (1+x+v) y (by omega) (by omega) (by push_cast;linear_combination h+2*e)
    push_cast at l
    linear_combination l-e

private lemma combine {x y z : ZMod d}
    (a : (1-x)*(1+y) ≠ 0 ∧ (1-x)*(1-y) ≠ 0)
    (b : (1-x)*(1+z) ≠ 0 ∧ (1-x)*(1-z) ≠ 0)
    (c : (1-y)*(1+z) ≠ 0 ∧ (1-y)*(1-z) ≠ 0)
    (sx : (1+x)*(y+z) ≠ 0 ∧ (1+x)*(y-z) ≠ 0)
    (sy : (1+y)*(x+z) ≠ 0 ∧ (1+y)*(x-z) ≠ 0)
    (sz : (1+z)*(x-y) ≠ 0 ∧ (1-z)*(x-y) ≠ 0)
    (p : 2*(1+x)*(1+y)=0 → (1+x)*(1+y)=0)
    (q : 2*(1+x)*(1+z)=0 → (1+x)*(1+z)=0)
    (r : 2*(1+x)*(1-z)=0 → (1+x)*(1-z)=0) :
    (rich (1+z) x y ∧ rich (1-z) x y) ∨ (rich (1+y) x z ∧ rich (1-y) x z) ∨
    (rich (1+x) y z ∧ rich (1-x) y z) := by
  let A := (1+x)*(1+y)=0 ∨ (1+x)*(1-y)=0
  let B := (1+x)*(1+z)=0 ∨ (1+x)*(1-z)=0
  let C := (1+y)*(1+z)=0 ∨ (1+y)*(1-z)=0
  have ab : A → B → False := by
    rintro (u|u) (v|v)
    · apply sx.2;linear_combination u-v
    · apply sx.1;linear_combination u-v
    · apply sx.1;linear_combination v-u
    · apply sx.2;linear_combination v-u
  have ac : A → C → False := by
    rintro h (v|v) <;> rcases h with u|u
    · apply sy.2;linear_combination u-v
    · apply ab (Or.inr u) (Or.inl (q ?_))
      linear_combination (1+z)*u+(1+x)*v
    · apply sy.1;linear_combination u-v
    · apply ab (Or.inr u) (Or.inr (r ?_))
      linear_combination (1-z)*u+(1+x)*v
  have bc : B → C → False := by
    rintro (u|u) (v|v)
    · apply sz.1;linear_combination u-v
    · apply ab (Or.inl (p ?_)) (Or.inl u)
      linear_combination (1+y)*u+(1+x)*v
    · apply ab (Or.inl (p ?_)) (Or.inr u)
      linear_combination (1+y)*u+(1+x)*v
    · apply sz.2;linear_combination u-v
  by_cases ha : A
  · have hb : ¬B := ab ha
    have hc : ¬C := ac ha
    unfold B at hb
    unfold C at hc
    left
    unfold rich
    simp only [not_or] at hb hc
    exact ⟨⟨⟨by rw [mul_comm];exact hb.1,by rw [mul_comm];exact b.1⟩,
      ⟨by rw [mul_comm];exact hc.1,by rw [mul_comm];exact c.1⟩⟩,
      ⟨⟨by rw [mul_comm];exact hb.2,by rw [mul_comm];exact b.2⟩,
      ⟨by rw [mul_comm];exact hc.2,by rw [mul_comm];exact c.2⟩⟩⟩
  unfold A at ha
  simp only [not_or] at ha
  by_cases hb : B
  · have hc : ¬C := bc hb
    unfold C at hc
    simp only [not_or] at hc
    exact Or.inr (Or.inl ⟨⟨⟨by rw [mul_comm];exact ha.1,by rw [mul_comm];exact a.1⟩,hc⟩,
      ⟨⟨by rw [mul_comm];exact ha.2,by rw [mul_comm];exact a.2⟩,c⟩⟩)
  unfold B at hb
  simp only [not_or] at hb
  exact Or.inr (Or.inr ⟨⟨ha,hb⟩,a,b⟩)
theorem good [NeZero d] (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1))
    (e1 : IsSquare ((x^2-1)*(y^2-1)+d^2)) (e2 : IsSquare ((x^2-1)*(z^2-1)+d^2))
    (e3 : IsSquare ((y^2-1)*(z^2-1)+d^2)) :
    (rich (1+(z:ZMod d)) x y ∧ rich (1-(z:ZMod d)) x y) ∨
    (rich (1+(y:ZMod d)) x z ∧ rich (1-(y:ZMod d)) x z) ∨
    (rich (1+(x:ZMod d)) y z ∧ rich (1-(x:ZMod d)) y z) := by
  have hd : 0 < d := by omega
  obtain ⟨a,ha,ex⟩ := entry lo hx
  obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
  obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
    have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
    omega)
  have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
    have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
    omega)
  obtain ⟨r,er⟩ := root hd ex ey e1
  obtain ⟨s,es⟩ := root hd ex ez e2
  obtain ⟨t,et⟩ := root hd ey ez e3
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have bb : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega,show a=1 by omega] at er
    nlinarith
  have cg := lower ha ab bc er es et
  have cc : 8 ≤ c := by omega
  have hs : 3 ≤ s := by nlinarith only [es,Nat.mul_le_mul (show 1 ≤ a from ha) cc]
  have ht : 5 ≤ t := by nlinarith only [et,Nat.mul_le_mul bb cc]
  obtain ⟨w,lw,ew,rw0,hw⟩ := aux lo xy (by omega) ex ey er
  obtain ⟨u,lu,eu,ru,hu⟩ := aux lo (xy.trans yz) (by omega) ex ez es
  obtain ⟨v,lv,ev,rv,hv⟩ := aux (lo.trans xy) yz hi ey ez et
  have su : 5*u < d := by nlinarith only [hu,Nat.mul_le_mul_right u hs]
  have tv : 9*v < d := by nlinarith only [hv,Nat.mul_le_mul_right v ht]
  have mu : (x:ZMod d)*z+u=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,eu,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have mv : (y:ZMod d)*z+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ev,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have nv : v ≠ x := by
    intro e
    rw [e] at mv
    apply h
    right
    linear_combination (x:ZMod d)*mv - hx
  have mw : (x:ZMod d)*y+w=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ew,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have vv : d<v^2 := by
    have e : (v:ZMod d)^2=1 := by
      rw [show (v:ZMod d)= -(y*z:ZMod d) by linear_combination mv,neg_sq,mul_pow,hy,hz,mul_one]
    have := Nat.le_of_dvd (show 0<v^2-1 by have := Nat.pow_lt_pow_left lv (by decide : 2≠0);omega)
      (QuadPair.diff lv e)
    omega
  obtain ⟨z3,y5⟩ := large bb cc ht ey ez et hv vv
  have wt : 3*w < d := by nlinarith only [hw,Nat.mul_le_mul_right w hr]
  have sz : x+y<z := by
    have e : (x+y)^2 < z^2 := by nlinarith only [ex,ey,ez,ew,lw,Nat.mul_le_mul_right d cg]
    exact lt_of_not_ge (fun e' => (not_le_of_gt e) (Nat.pow_le_pow_left e' _))
  have x6 : 6*(1+x) < d := by omega
  have P := (QuadPair.pair lo xy (by omega) hx hy lw ew rw0).2.2
  have Q := (QuadPair.pair lo (xy.trans yz) (by omega) hx hz lu eu ru).2.2
  have R := (QuadPair.pair (lo.trans xy) yz hi hy hz lv ev rv).2.2
  obtain ⟨fx,fy⟩ := others lo xy yz hi hx hy hz h e1 e2 e3
  have fz := (faces lo xy yz hi hx hy hz h e1 e2 e3).2
  have p := removeTwo x6 (by omega : 3*y<d) wt mw
  have q := removeTwo x6 z3 (by omega : 3*u<d) mu
  exact combine P Q R ⟨fx.1,fx.2.1⟩ ⟨fy.1,fy.2.1⟩ ⟨fz.2.1,fz.2.2.2⟩ p.1 q.1 q.2

end QuadFace
namespace QuadPell

set_option maxHeartbeats 600000 in
private lemma first {a c d s x z : ℕ} (ha : 0<a) (ac : a<c)
    (es : s^2=a*c+1) (ex : x^2=a*d+1) (ez : z^2=c*d+1)
    {m n : ℕ}
    (top : z≤4*a*c*m) (bot : 2*c^2≤z*n) :
    ∃ u, s*x=a*z+u ∧ 2*c*u<z+n ∧ z<2*c*u+m := by
  have hc : 0<c := by omega
  have zp : 0<z := by nlinarith
  have u : a*z ≤ s*x := by
    have e : (s*x)^2=(a*c+1)*(a*d+1) := by rw [mul_pow,es,ex]
    by_contra! h
    have f : (a*z)^2=a^2*(c*d+1) := by rw [mul_pow,ez]
    nlinarith only [e,f,Nat.pow_le_pow_left h.le 2,Nat.mul_le_mul_left a ac.le,
      Nat.zero_le (a*d)]
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le u
  have e : ((2*a*c+1)*z)^2+4*c^2*(a*c+1)=(2*c*(s*x))^2+z^2+4*a*c*(a*c+1) := by
    rw [mul_pow,mul_pow (2*c),mul_pow s,es,ex,ez]
    ring
  refine ⟨u,eu,?_,?_⟩
  · by_contra! h
    have g : (2*a*c+1)*z+n≤2*c*(s*x) := by nlinarith only [h,congrArg (fun w => 2*c*w) eu]
    have l : 4*c^2*(a*c+1)≤2*((2*a*c+1)*z)*n := by
      nlinarith only [Nat.mul_le_mul_left (2*(2*a*c+1)) bot,Nat.zero_le (a*c^3)]
    nlinarith only [l,e,Nat.pow_le_pow_left g 2,Nat.zero_le (n^2),Nat.zero_le (z^2),
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) ha) hc) (Nat.succ_pos (a*c))]
  · by_contra! h
    have g : 2*c*(s*x)+m≤(2*a*c+1)*z := by nlinarith only [h,congrArg (fun w => 2*c*w) eu]
    have zf : 4*a*c*z≤(2*a*c+1)*z+2*c*(s*x) := by
      nlinarith only [congrArg (fun w => 2*c*w) eu,Nat.zero_le (c*u),zp]
    have f := Nat.mul_le_mul_right ((2*a*c+1)*z+2*c*(s*x)) g
    nlinarith only [e,f,Nat.mul_le_mul_left m zf,Nat.mul_le_mul_right z top,
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ac hc) (Nat.succ_pos (a*c))]

private theorem find {a b c d s t x y z : ℕ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (cd : 4*c<d) (es : s^2=a*c+1) (ex : x^2=a*d+1) (ez : z^2=c*d+1)
    (et : t^2=b*c+1) (ey : y^2=b*d+1) (top : d≤64*a^2*c^3) :
    ∃ u, s*x=a*z+u ∧ t*y=b*z+u := by
  have hc : 0<c := by omega
  obtain ⟨m,n,_,_,hi,lo,span⟩ :
      ∃ m n : ℕ, 0 < m ∧ 0<n ∧ z≤4*a*c*m ∧ 2*c^2≤z*n ∧ m+n≤2*c+1 := by
    by_cases h : z≤4*a*c^2
    · have l : 2*c≤z := by nlinarith [Nat.mul_le_mul_left c cd.le]
      exact ⟨c,c,hc,hc,by nlinarith only [h],by nlinarith only [Nat.mul_le_mul_right c l],by omega⟩
    · have zz : z≤8*a*c^2 := by
        by_contra! bad
        nlinarith only [ez,Nat.pow_le_pow_left (show 8*a*c^2+1≤z by omega) 2,
          Nat.mul_le_mul_left c top,Nat.mul_pos ha (pow_pos hc 2)]
      exact ⟨2*c,1,by omega,by omega,by nlinarith only [zz],
        by nlinarith only [h,Nat.mul_le_mul_right (c^2) ha,Nat.zero_le (c^2)],by omega⟩
  obtain ⟨u,eu,ul,uh⟩ := first ha (ab.trans bc) es ex ez hi lo
  obtain ⟨w,ew,wl,wh⟩ := first (ha.trans ab) bc et ey ez (le_trans hi (by gcongr)) lo
  have wu : w=u := by
    have g : 2*c*u<2*c*(w+1) := by rw [mul_add,mul_one];omega
    have l : 2*c*w<2*c*(u+1) := by rw [mul_add,mul_one];omega
    have := Nat.lt_of_mul_lt_mul_left g
    have := Nat.lt_of_mul_lt_mul_left l
    omega
  exact ⟨u,eu,by rwa [←wu]⟩

private lemma equal {a b c d s t u x y z : ℕ} (ab : a<b)
    (es : s^2=a*c+1) (ex : x^2=a*d+1) (ez : z^2=c*d+1)
    (et : t^2=b*c+1) (ey : y^2=b*d+1)
    (sx : s*x=a*z+u) (ty : t*y=b*z+u) :
    2*u*z+a+b=c+d ∧ u^2=a*b+1 := by
  have p : 2*a*u*z+u^2+a^2=a*c+a*d+1 := by
    have e : (a*z+u)^2=(a*c+1)*(a*d+1) := by rw [←sx,mul_pow,es,ex]
    nlinarith only [e,congrArg (fun w => a^2*w) ez]
  have q : 2*b*u*z+u^2+b^2=b*c+b*d+1 := by
    have e : (b*z+u)^2=(b*c+1)*(b*d+1) := by rw [←ty,mul_pow,et,ey]
    nlinarith only [e,congrArg (fun w => b^2*w) ez]
  have e : 2*u*z+a+b=c+d := by
    zify at ab p q ⊢
    apply mul_left_cancel₀ (show (b:ℤ)-a≠0 by omega)
    linarith only [p,q]
  exact ⟨e,by nlinarith only [p,congrArg (fun w => a*w) e]⟩
end QuadPell
namespace QuadFace
variable {d x y z : ℕ}
set_option maxHeartbeats 500000 in
theorem wide [NeZero d] (lo : 1 < x) (xy : x < y) (yz : y < z) (hi : y+z < d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1) (hz : (z:ZMod d)^2=1)
    (h : ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1))
    (e1 : IsSquare ((x^2-1)*(y^2-1)+d^2)) (e2 : IsSquare ((x^2-1)*(z^2-1)+d^2))
    (e3 : IsSquare ((y^2-1)*(z^2-1)+d^2)) :
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d := by
  have hd : 0 < d := by omega
  obtain ⟨a,ha,ex⟩ := entry lo hx
  obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
  obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
    have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
    omega)
  have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
    have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
    omega)
  obtain ⟨r,er⟩ := root hd ex ey e1
  obtain ⟨s,es⟩ := root hd ex ez e2
  obtain ⟨t,et⟩ := root hd ey ez e3
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have bb : 3 ≤ b := by
    by_contra! h'
    rw [show b=2 by omega,show a=1 by omega] at er
    nlinarith
  have cg := lower ha ab bc er es et
  have cc : 8 ≤ c := by omega
  have ht : 5 ≤ t := by nlinarith only [et,Nat.mul_le_mul bb cc]
  obtain ⟨v,lv,ev,_,hv⟩ := aux (lo.trans xy) yz hi ey ez et
  have mv : (y:ZMod d)*z+v=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,ev,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have vv : d<v^2 := by
    have e : (v:ZMod d)^2=1 := by
      rw [show (v:ZMod d)= -(y*z:ZMod d) by linear_combination mv,neg_sq,mul_pow,hy,hz,mul_one]
    have := Nat.le_of_dvd (show 0<v^2-1 by have := Nat.pow_lt_pow_left lv (by decide : 2≠0);omega)
      (QuadPair.diff lv e)
    omega
  obtain ⟨z3,y5⟩ := large bb cc ht ey ez et hv vv
  have cd : 4*c<d := by
    by_contra! h'
    nlinarith only [ez,Nat.mul_le_mul_right d h',Nat.pow_le_pow_left z3.le 2,Nat.zero_le (c*d)]
  rw [ex,ez,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel _ hd,Nat.mul_div_cancel _ hd]
  by_contra! top
  obtain ⟨u,eu,ew⟩ := QuadPell.find ha ab bc cd es ex ez et ey top
  obtain ⟨f,g⟩ := QuadPell.equal ab es ex ez et ey eu ew
  have e : (x*y+z)=u*d := by
    have q : (x*y)^2=(a*d+1)*(b*d+1) := by rw [mul_pow,ex,ey]
    have p : (u*d)^2=(a*b+1)*d^2 := by rw [mul_pow,g]
    have up : 1≤u := by
      by_contra! h'
      rw [show u=0 by omega] at g
      omega
    have j : z≤u*d := by have := Nat.mul_le_mul_right d up;omega
    have l : (u*d-z)^2=(x*y)^2 := by
      zify [j] at p q f ez ⊢
      linear_combination p - q - (d:ℤ)*f + ez
    have := (Nat.pow_left_inj (by decide : 2≠0)).mp l
    omega
  have n : (x:ZMod d)*y+z=0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,e,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  apply h
  right
  linear_combination (z:ZMod d)*n - hz

end QuadFace
namespace QuadFace
private theorem line {d x y : ℕ} [NeZero d] (n4 : ¬4∣d) (lo : 1 < x) (lt : x < y) (hi : x+y<d)
    (hx : (x:ZMod d)^2=1) (hy : (y:ZMod d)^2=1)
    (edge : IsSquare ((x^2-1)*(y^2-1)+d^2)) :
    (1+(x:ZMod d))*(1+y) ≠ 0 ∧ (1+(x:ZMod d))*(1-y) ≠ 0 ∧
    (1-(x:ZMod d))*(1+y) ≠ 0 ∧ (1-(x:ZMod d))*(1-y) ≠ 0 := by
  obtain ⟨a,_,ex⟩ := entry lo hx
  obtain ⟨b,_,ey⟩ := entry (lo.trans lt) hy
  obtain ⟨r,er⟩ := root (by omega : 0<d) ex ey edge
  obtain ⟨w,lw,ew,rw',_⟩ := aux lo lt hi ex ey er
  have p := QuadPair.pair lo lt hi hx hy lw ew rw'
  exact ⟨(p.2.1 n4).1,(p.2.1 n4).2,p.2.2⟩

theorem geometry :
  ∀ (d x y z : ℕ) [NeZero d],
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    F X Y Z ∧ F Y X Z ∧ F Z X Y ∧
    (1-X*Y-X*Z+Y*Z≠0 ∧ 1-X*Y+X*Z-Y*Z≠0 ∧
      1+X*Y-X*Z-Y*Z≠0 ∧ 1+X*Y+X*Z+Y*Z≠0) ∧
    (¬4∣d → L X Y ∧ L X Z ∧ L Y Z) ∧
    ((L Z X ∧ L Z Y) ∨ (L Y X ∧ L Y Z) ∨ (L X Y ∧ L X Z)) ∧
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d := by
  intro d x y z hd lo xy yz hi hx hy hz e1 e2 e3 h
  obtain ⟨fx,fy⟩ := others lo xy yz hi hx hy hz h e1 e2 e3
  have fz := (faces lo xy yz hi hx hy hz h e1 e2 e3).2
  have o := opposite lo xy yz hi hx hy hz h e1 e2 e3
  have wide' := wide lo xy yz hi hx hy hz h e1 e2 e3
  have G := good lo xy yz hi hx hy hz h e1 e2 e3
  refine ⟨fx,fy,fz,o,?_,?_,wide'⟩
  · intro n4
    exact ⟨line n4 lo xy (by omega) hx hy e1,line n4 lo (xy.trans yz) (by omega) hx hz e2,
      line n4 (lo.trans xy) yz hi hy hz e3⟩
  have link (a b c : ZMod d) (p : rich (1+c) a b ∧ rich (1-c) a b) :
      ((1+c)*(1+a)≠0 ∧ (1+c)*(1-a)≠0 ∧ (1-c)*(1+a)≠0 ∧ (1-c)*(1-a)≠0) ∧
      ((1+c)*(1+b)≠0 ∧ (1+c)*(1-b)≠0 ∧ (1-c)*(1+b)≠0 ∧ (1-c)*(1-b)≠0) :=
    ⟨⟨p.1.1.1,p.1.1.2,p.2.1⟩,⟨p.1.2.1,p.1.2.2,p.2.2⟩⟩
  exact G.imp (link _ _ _) (Or.imp (link _ _ _) (link _ _ _))

end QuadFace

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1.H1 := QuadFace.geometry
