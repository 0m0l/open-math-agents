import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1
import Mathlib
/-!
The argument at the smaller modulus needs the sign and size tests for an arbitrary ordered
quadruple. We include the earlier proofs locally so that this induction step is self-contained.
The final two lemmas use those tests at the fixed smaller modulus and remove the ordering
restriction on its other three entries.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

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

namespace QuadPair
theorem half {d x : ℕ} (lo : 1 < x) (hx : (x:ZMod d)^2=1) :
    ∃ a : ZMod d, 2*a=1-x := by
  by_cases ev : 2∣d
  · have ox := oddlift lo hx ev
    obtain ⟨k,hk⟩ : ∃ k, x=2*k+1 := ⟨x/2, by omega⟩
    refine ⟨-(k:ZMod d),?_⟩
    rw [hk]
    push_cast
    ring
  obtain ⟨k,hk⟩ : ∃ k, 2*k=d+1 := ⟨(d+1)/2,by omega⟩
  have u : (2:ZMod d)*k=1 := by simpa using congrArg (fun w : ℕ => (w:ZMod d)) hk
  exact ⟨k*(1-x),by rw [←mul_assoc,u,one_mul]⟩

end QuadPair

namespace QuadSigns
open Finset
variable {d : ℕ}

private theorem factor (h : ¬4∣d) : ∃ m : ZMod d, 4*m=2 := by
  obtain ⟨k,j,e⟩ : ∃ k j : ℕ, 4*k=j*d+2 := by
    by_cases b : 2∣d
    · exact ⟨(d+2)/4,1,by omega⟩
    exact ⟨(d+1)/2,2,by omega⟩
  refine ⟨k,?_⟩
  simpa using congrArg (fun w : ℕ => (w:ZMod d)) e

private theorem elements {I : Type} [DecidableEq I] [NeZero d] (S : Finset I)
    (m : ZMod d) (hm : 4*m=2) (P : I → ZMod d)
    (ne : ∀ i ∈ S, 2*P i ≠ 0)
    (sqP : ∀ i, P i ^ 2 = 8*P i)
    (orth : ∀ i j, i ≠ j → P i * P j = 0) :
    2^S.card ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let U := fun i => 1-m^2*P i
  have two : m^2*8=2 := by linear_combination (2*m+1)*hm
  have sqU (i : I) : U i ^ 2=1 := by
    unfold U
    linear_combination m^4*sqP i+m^2*P i*two
  have same (i : I) : P i*U i= -(P i) := by
    unfold U
    linear_combination -(m^2*sqP i)-P i*two
  have diff (i j : I) (h : i ≠ j) : P i*U j=P i := by
    unfold U
    linear_combination -(m^2*orth i j h)
  let A := fun s : Finset I => ∏ i ∈ s, U i
  have eval (i : I) (s : Finset I) : P i*A s = if i ∈ s then -(P i) else P i := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | @insert j s hj ih =>
      have ins : A (insert j s) = U j*A s := prod_insert hj
      rw [ins,←mul_assoc]
      by_cases h : i=j
      · subst i
        rw [same,neg_mul,ih,if_neg hj,if_pos (mem_insert_self _ _)]
      rw [diff _ _ h,ih]
      simp only [mem_insert,h,false_or]
  have inj : Set.InjOn A ↑S.powerset := by
    intro s hs t ht e
    ext i
    have q : (if i ∈ s then -(P i) else P i) = if i ∈ t then -(P i) else P i := by
      rw [←eval,←eval,e]
    by_cases h : i ∈ s
    · rw [if_pos h] at q
      simp only [h,true_iff]
      by_contra n
      rw [if_neg n] at q
      apply ne _ (mem_powerset.mp hs h)
      linear_combination -q
    rw [if_neg h] at q
    simp only [h,false_iff]
    intro n
    rw [if_pos n] at q
    apply ne _ (mem_powerset.mp ht n)
    linear_combination q
  rw [←card_powerset,←card_image_of_injOn inj]
  apply card_le_card
  intro u hu
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold A
  rw [←prod_pow]
  simp [sqU]

end QuadSigns
namespace QuadSigns
open Finset
variable {d : ℕ}

private def sign (a : ZMod d) (i : Bool) := if i then a else -a
private abbrev Index := Bool × Bool × Bool
private def block (x y z : ZMod d) (i : Index) :=
  (1+sign x i.1)*(1+sign y i.2.1)*(1+sign z i.2.2)

private lemma signs {x : ZMod d} (hx : x^2=1) (i : Bool) :
    (1+sign x i)^2=2*(1+sign x i) := by
  cases i <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;> linear_combination hx

private lemma separated {x : ZMod d} (hx : x^2=1) (i j : Bool) (ne : i≠j) :
    (1+sign x i)*(1+sign x j)=0 := by
  cases i <;> cases j <;> simp_all only [sign,if_true,Bool.false_eq_true,if_false,ne_eq,
    not_true_eq_false,not_false_eq_true] <;> linear_combination -hx

private lemma count [NeZero d] {x y z m : ZMod d} (hm : 4*m=2)
    (hx : x^2=1) (hy : y^2=1) (hz : z^2=1)
    (nz : ∀ i j, 2*block x y z i=0 → 2*block x y z j=0 → i=j) :
    128 ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let P := block x y z
  let S := univ.filter (fun i => 2*P i≠0)
  have size : 7 ≤ S.card := by
    let B := univ.filter (fun i => ¬2*P i≠0)
    have one : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact nz i j (not_not.mp (mem_filter.mp hi).2) (not_not.mp (mem_filter.mp hj).2)
    have all : S.card+B.card=8 := by
      rw [show (8:ℕ)=(univ : Finset Index).card by decide]
      exact card_filter_add_card_filter_not ..
    omega
  have sqP (i : Index) : P i ^ 2 = 8*P i := by
    unfold P block
    rw [mul_pow,mul_pow,signs hx,signs hy,signs hz]
    ring
  have orth (i j : Index) (e : i≠j) : P i*P j=0 := by
    unfold P block
    rw [mul_mul_mul_comm,mul_mul_mul_comm (1+sign x i.1)]
    by_cases h : i.1=j.1
    · by_cases g : i.2.1=j.2.1
      · have u : i.2.2≠j.2.2 := fun w => e (Prod.ext h (Prod.ext g w))
        rw [separated hz _ _ u,mul_zero]
      rw [separated hy _ _ g,mul_zero,zero_mul]
    rw [separated hx _ _ h,zero_mul,zero_mul]
  have r := elements S m hm P (fun _ hi => (mem_filter.mp hi).2) sqP orth
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) size) r

end QuadSigns
namespace QuadSigns
variable {d : ℕ}

private def line (x y : ZMod d) : Prop :=
  ∀ i j, (1+sign x i)*(1+sign y j)≠0
private def side (x y z : ZMod d) : Prop :=
  ∀ i j k, (1+sign x i)*(sign y j+sign z k)≠0
private def opp (x y z : ZMod d) : Prop :=
  ∀ i j k, 1+sign x i*sign y j+sign x i*sign z k+sign y j*sign z k≠0

private lemma halfsign {x : ZMod d} (ax : ∃ t,2*t=1-x) (i : Bool) :
    ∃ t, 2*t=1+sign x i := by
  obtain ⟨t,ht⟩ := ax
  cases i
  · exact ⟨t,by simpa [sign,sub_eq_add_neg] using ht⟩
  exact ⟨1-t,by simp only [sign,if_true];linear_combination -ht⟩

private lemma flip {x : ZMod d} {i j : Bool} (ne : i≠j) : sign x j = -sign x i := by
  cases i <;> cases j <;> simp_all [sign]

private lemma unique {x y z m : ZMod d} (hm : 4*m=2)
    (ax : ∃ t,2*t=1-x) (ay : ∃ t,2*t=1-y) (az : ∃ t,2*t=1-z)
    (lxy : line x y) (lxz : line x z) (lyz : line y z)
    (fx : side x y z) (fy : side y x z) (fz : side z x y) (op : opp x y z) :
    ∀ i j, 2*block x y z i=0 → 2*block x y z j=0 → i=j := by
  have forbid (a b : ZMod d) (nz : a ≠ 0) (e : 2*b=a) (q : 4*a=0) : False := by
    have two : m^2*8=2 := by linear_combination (2*m+1)*hm
    apply nz
    linear_combination m^2*q-b*two+(4*m^2-1)*e
  have mul {a b : ZMod d} (p : ∃ t,2*t=1+a) (nz : (1+a)*b≠0) (q : 4*((1+a)*b)=0) : False := by
    obtain ⟨t,ht⟩ := p
    exact forbid _ (t*b) nz (by linear_combination b*ht) q
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ p q
  change 2*((1+sign x i)*(1+sign y j)*(1+sign z k))=0 at p
  change 2*((1+sign x u)*(1+sign y v)*(1+sign z w))=0 at q
  by_cases a : i=u
  · subst u
    by_cases b : j=v
    · subst v
      by_cases c : k=w
      · rw [c]
      rw [flip c] at q
      exfalso
      apply mul (halfsign ax i) (lxy i j)
      linear_combination p+q
    rw [flip b] at q
    exfalso
    by_cases c : k=w
    · subst w
      apply mul (halfsign ax i) (lxz i k)
      linear_combination p+q
    rw [flip c] at q
    apply mul (halfsign ax i) (fx i j k)
    linear_combination p-q
  rw [flip a] at q
  exfalso
  by_cases b : j=v
  · subst v
    by_cases c : k=w
    · subst w
      apply mul (halfsign ay j) (lyz j k)
      linear_combination p+q
    rw [flip c] at q
    apply mul (halfsign ay j) (fy j i k)
    linear_combination p-q
  rw [flip b] at q
  by_cases c : k=w
  · subst w
    apply mul (halfsign az k) (fz k i j)
    linear_combination p-q
  rw [flip c] at q
  obtain ⟨r,hr⟩ := halfsign ax i
  obtain ⟨s,hs⟩ := az
  obtain ⟨t,ht⟩ : ∃ t,2*t=1-sign z k := by
    cases k
    · exact ⟨1-s,by simp only [sign,Bool.false_eq_true,if_false];linear_combination -hs⟩
    exact ⟨s,by simp only [sign,if_true];exact hs⟩
  apply forbid _ (r*(1+sign y j)-t*(sign x i+sign y j)) (op i j k)
  · linear_combination (1+sign y j)*hr - (sign x i+sign y j)*ht
  linear_combination p+q

end QuadSigns
namespace QuadSigns
theorem many :
  ∀ (d x y z : ℕ) [NeZero d], ¬4∣d → 1<x → 1<y → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L X Y → L X Z → L Y Z →
    F X Y Z → F Y X Z → F Z X Y →
    (1-X*Y-X*Z+Y*Z≠0 ∧ 1-X*Y+X*Z-Y*Z≠0 ∧
      1+X*Y-X*Z-Y*Z≠0 ∧ 1+X*Y+X*Z+Y*Z≠0) →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card := by
  intro d x y z hd n4 lx ly lz hx hy hz
  dsimp only
  intro a b c f g h op
  obtain ⟨m,hm⟩ := factor n4
  apply count hm hx hy hz
  have asLine (u v : ZMod d)
      (w : (1+u)*(1+v)≠0 ∧ (1+u)*(1-v)≠0 ∧ (1-u)*(1+v)≠0 ∧ (1-u)*(1-v)≠0) :
      line u v := by
    intro i j
    cases i <;> cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,←sub_eq_add_neg]
    · exact w.2.2.2
    · exact w.2.2.1
    · exact w.2.1
    exact w.1
  have asSide (u v w : ZMod d)
      (q : (1+u)*(v+w)≠0 ∧ (1+u)*(v-w)≠0 ∧ (1-u)*(v+w)≠0 ∧ (1-u)*(v-w)≠0) :
      side u v w := by
    intro i j k
    cases i <;> cases j <;> cases k <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> intro e
    · apply q.2.2.1;linear_combination -e
    · apply q.2.2.2;linear_combination -e
    · apply q.2.2.2;linear_combination e
    · apply q.2.2.1;linear_combination e
    · apply q.1;linear_combination -e
    · apply q.2.1;linear_combination -e
    · apply q.2.1;linear_combination e
    · apply q.1;linear_combination e
  have o : opp (x:ZMod d) y z := by
    obtain ⟨p,q,r,s⟩ := op
    intro i j k
    cases i <;> cases j <;> cases k <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> intro e
    · apply s;linear_combination e
    · apply r;linear_combination e
    · apply q;linear_combination e
    · apply p;linear_combination e
    · apply p;linear_combination e
    · apply q;linear_combination e
    · apply r;linear_combination e
    · apply s;linear_combination e
  exact unique hm (QuadPair.half lx hx) (QuadPair.half ly hy) (QuadPair.half lz hz)
    (asLine _ _ a) (asLine _ _ b) (asLine _ _ c) (asSide _ _ _ f)
    (asSide _ _ _ g) (asSide _ _ _ h) o

end QuadSigns

namespace QuadCount
open Finset
variable {d : ℕ}

private def closed (S : Finset (ZMod d)) : Prop :=
  (∀ a ∈ S, a^2=1) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)

private def grow (S : Finset (ZMod d)) (u : ZMod d) :=
  S ∪ S.image (fun a => u*a)

private theorem enlarge {S : Finset (ZMod d)} {u : ZMod d}
    (c : closed S) (hu : u^2=1) (out : u ∉ S) :
    closed (grow S u) ∧ (grow S u).card = 2*S.card := by
  have inv (a : ZMod d) : u*(u*a)=a := by rw [←mul_assoc,←sq,hu,one_mul]
  have inj : Function.Injective (fun a => u*a) := by
    intro x y he
    simpa only [inv] using congrArg (fun z => u*z) he
  have disj : Disjoint S (S.image (fun a => u*a)) := by
    apply disjoint_left.mpr
    intro x hx z
    obtain ⟨a,ha,rfl⟩ := mem_image.mp z
    have := c.2 _ hx _ ha
    rw [mul_assoc,←sq,c.1 _ ha,mul_one] at this
    exact out this
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact c.1 _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [mul_pow,hu,c.1 _ hx,mul_one]
  · have mem (a) (ha : a ∈ S) : u*a ∈ grow S u := mem_union_right _ (mem_image_of_mem _ ha)
    intro a ha b hb
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp hb with t|t
      · exact mem_union_left _ (c.2 _ h _ t)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp t
      rw [mul_left_comm]
      exact mem _ (c.2 _ h _ hy)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hb with t|t
    · rw [mul_assoc]
      exact mem _ (c.2 _ hx _ t)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    rw [mul_mul_mul_comm,←sq,hu,one_mul]
    exact mem_union_left _ (c.2 _ hx _ hy)
  · unfold grow
    rw [card_union_of_disjoint disj,card_image_of_injective _ inj,two_mul]

private theorem avoid {S : Finset (ZMod d)} {u v : ZMod d} (hu : u^2=1)
    (a : v ∉ S) (b : u*v ∉ S) : v ∉ grow S u := by
  intro h
  rcases mem_union.mp h with t|t
  · exact a t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  rw [←mul_assoc,←sq,hu,one_mul] at b
  exact b hx

private theorem sep {x y : ℕ} (a : 0 < x) (b : x < y) (c : x+y < d)
    (hx : (x:ZMod d)^2=1) :
    (x:ZMod d)*y ∉ ({1,-1} : Finset (ZMod d)) := by
  simp only [mem_insert,mem_singleton]
  intro h
  rcases h with h|h
  · have eq : (y:ZMod d) = x := by linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega : y < d),ZMod.val_natCast_of_lt (by omega : x < d)] at e
    omega
  · have eq : ((x+y:ℕ):ZMod d)=0 := by
      rw [Nat.cast_add]
      linear_combination (x:ZMod d)*h - (y:ZMod d)*hx
    exact (not_le_of_gt c) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp eq))

private lemma mix {x y a b : ZMod d}
    (hx : x^2=1) (hy : y^2=1)
    (ax : 2*a=1-x) (by' : 2*b=1-y) :
    ∃ u : ZMod d, u^2=1 ∧ (1+x)*u=1+x ∧ (1-x)*u=(1-x)*y := by
  let u := 1-2*a*b
  have xx : 4*a^2=4*a := by
    have e := congrArg (fun w : ZMod d => (1-w)^2) ax
    linear_combination e + hx
  have yy : 4*b^2=4*b := by
    have e := congrArg (fun w : ZMod d => (1-w)^2) by'
    linear_combination e + hy
  have uu : u^2=1 := by unfold u;linear_combination b^2*xx+a*yy
  have p : (1+x)*u=1+x := by
    unfold u
    linear_combination -((1+x)*b)*ax + b*hx
  have m : (1-x)*u=(1-x)*y := by
    have eq : (1-x)*a*2=2*(1-x) := by
      linear_combination (1-x)*ax + hx
    unfold u
    linear_combination -(b*eq) - (1-x)*by'
  exact ⟨u,uu,p,m⟩

private def halfOK (S : Finset (ZMod d)) : Prop :=
  ∀ x ∈ S, ∃ t, 2*t=1-x

private lemma halfGrow {S : Finset (ZMod d)} {x : ZMod d} (h : halfOK S)
    (e : ∃ t, 2*t=1-x) : halfOK (grow S x) := by
  intro u hu
  rcases mem_union.mp hu with a|a
  · exact h u a
  obtain ⟨v,hv,rfl⟩ := mem_image.mp a
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := h v hv
  exact ⟨i+x*j,by linear_combination hi + x*hj⟩

private lemma survives {x y F : ZMod d} (hx : x^2=1) (xx : ∃ j,2*j=1-x)
    (fx : F*(1+x)≠0 ∧ F*(1-x)≠0)
    (fy : F*(1+y)≠0 ∧ F*(1-y)≠0)
    (fxy : F*(x+y)≠0 ∧ F*(x-y)≠0) :
    ∀ a ∈ grow (grow {1,-1} x) y, F*a=F → a=1 := by
  intro a ha e
  have n : F*(-1)≠F := by
    intro w
    obtain ⟨j,hj⟩ := xx
    apply fx.2
    linear_combination -(j*w) - F*hj
  have m (v : ZMod d) (p : F*(1+v)≠0 ∧ F*(1-v)≠0) :
      F*(v*1)≠F ∧ F*(v*(-1))≠F := by
    constructor
    · intro w; apply p.2;linear_combination -w
    · intro w; apply p.1;linear_combination -w
  have i : F*(1+y*x)≠0 ∧ F*(1-y*x)≠0 := by
    constructor
    · intro w; apply fxy.1; linear_combination x*w-F*y*hx
    · intro w; apply fxy.2; linear_combination x*w+F*y*hx
  rcases mem_union.mp ha with a1|a1
  · rcases mem_union.mp a1 with a2|a2
    · simp only [mem_insert,mem_singleton] at a2
      rcases a2 with rfl|rfl
      · rfl
      exact (n e).elim
    obtain ⟨b,hb,rfl⟩ := mem_image.mp a2
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact ((m _ fx).1 e).elim
    exact ((m _ fx).2 e).elim
  obtain ⟨b,hb,rfl⟩ := mem_image.mp a1
  rcases mem_union.mp hb with a2|a2
  · simp only [mem_insert,mem_singleton] at a2
    rcases a2 with rfl|rfl
    · exact ((m _ fy).1 e).elim
    exact ((m _ fy).2 e).elim
  obtain ⟨u,hu,rfl⟩ := mem_image.mp a2
  rw [←mul_assoc y] at e
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ((m _ i).1 e).elim
  exact ((m _ i).2 e).elim

private lemma proj {S : Finset (ZMod d)} {F : ZMod d} (c : closed S)
    (a : ∀ t ∈ S, F*t=F → t=1) : Set.InjOn (fun t => F*t) ↑S := by
  intro x hx y hy e
  change F*x=F*y at e
  have t : x*y=1 := a _ (c.2 x hx y hy) (by linear_combination y*e + F*(c.1 y hy))
  linear_combination y*(c.1 x hx) - x*t

private theorem double [NeZero d] {S : Finset (ZMod d)} {z : ZMod d} (c : closed S)
    (t : halfOK S) (hz : z^2=1) (az : ∃ k,2*k=1-z)
    :
    (S.image (fun a => (1+z)*a)).card * (S.image (fun b => (1-z)*b)).card ≤
    ((univ.filter fun v : ZMod d => v^2=1).image (fun v => ((1+z)*v,(1-z)*v))).card := by
  let L := S.image (fun a => (1+z)*a)
  let R := S.image (fun b => (1-z)*b)
  let T := univ.filter fun v : ZMod d => v^2=1
  have sub : L ×ˢ R ⊆ T.image (fun v => ((1+z)*v,(1-z)*v)) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x,hx,ex⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := mem_image.mp hb
    change (1+z)*x=a at ex
    change (1-z)*y=b at ey
    subst a b
    obtain ⟨k,hk⟩ := az
    have xy := c.2 x hx y hy
    obtain ⟨j,hj⟩ := t _ xy
    obtain ⟨u,hu,pu,mu⟩ := mix hz (c.1 _ xy) hk hj
    refine mem_image.mpr ⟨x*u,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext ?_ ?_⟩
    · rw [mul_pow,c.1 _ hx,hu,mul_one]
    · change (1+z)*(x*u)=(1+z)*x
      linear_combination x*pu
    · change (1-z)*(x*u)=(1-z)*y
      linear_combination x*mu+(1-z)*y*(c.1 _ hx)
  rw [← card_product]
  exact card_le_card sub

end QuadCount
namespace QuadFiber
open Finset
theorem multiplicity {d z : ℕ} [NeZero d] (h4 : 4∣d) (lo : 1 < z) (hz : (z:ZMod d)^2=1) :
    2*((univ.filter fun v : ZMod d => v^2=1).image
      (fun v => ((1+(z:ZMod d))*v,(1-(z:ZMod d))*v))).card ≤
    (univ.filter fun v : ZMod d => v^2=1).card := by
  obtain ⟨k,hk⟩ := h4
  let m := 2*k
  have ed : d=2*m := by unfold m;omega
  have hd := NeZero.pos d
  have ev : 2∣d := ⟨m,ed⟩
  have odd := QuadPair.oddlift lo hz ev
  let u := (m:ZMod d)
  have ne : u ≠ 0 := by
    intro e
    have := Nat.le_of_dvd (by omega : 0 < m) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    omega
  have twice : 2*u=0 := by
    change 2*(m:ZMod d)=0
    rw [← Nat.cast_ofNat (R:=ZMod d) (n:=2),←Nat.cast_mul,←ed,ZMod.natCast_self]
  have uu : u^2=0 := by
    have t : u=2*(k:ZMod d) := by simp [u,m]
    linear_combination u*t + (k:ZMod d)*twice
  have zu : (z:ZMod d)*u=u := by
    obtain ⟨r,hr⟩ : ∃ r, z=2*r+1 := ⟨z/2,by omega⟩
    rw [hr]
    push_cast
    linear_combination (r:ZMod d)*twice
  let S := univ.filter fun v : ZMod d => v^2=1
  let F := fun v : ZMod d => ((1+(z:ZMod d))*v,(1-(z:ZMod d))*v)
  change 2*(S.image F).card ≤ S.card
  calc
    _ = ∑ _w ∈ S.image F, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ w ∈ S.image F, (S.filter fun v => F v = w).card := by
      apply sum_le_sum
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have hv' := (mem_filter.mp hv).2
      have h : v+u ∈ S := mem_filter.mpr ⟨mem_univ _, by
        linear_combination hv' + v*twice + uu⟩
      have t : F (v+u) = F v := by
        apply Prod.ext
        · change (1+(z:ZMod d))*(v+u)=(1+(z:ZMod d))*v
          linear_combination zu + twice
        · change (1-(z:ZMod d))*(v+u)=(1-(z:ZMod d))*v
          linear_combination -zu
      have sub : ({v+u,v}:Finset (ZMod d)) ⊆ S.filter fun a => F a = F v := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact mem_filter.mpr ⟨h,t⟩
        · exact mem_filter.mpr ⟨hv,rfl⟩
      simpa [ne] using card_le_card sub
    _ = S.card := by
      simpa using sum_fiberwise_of_maps_to (s:=S) (t:=S.image F) (g:=F)
        (fun v hv => mem_image_of_mem F hv) (fun _ => (1:ℕ))

end QuadFiber

namespace QuadCount
open Finset
variable {d : ℕ}
theorem many :
  ∀ (d x y z : ℕ) [NeZero d], 4∣d → 1<x → x<y → x+y<d → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L Z X → L Z Y → F Z X Y →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card := by
  intro d x y z hd d4 lo xy hi lz hx hy hz
  dsimp only
  intro px py f
  let S : Finset (ZMod d) := {1,-1}
  have c : closed S := by
    constructor
    · intro a ha
      simp only [S,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp
    intro a ha b hb
    simp only [S,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [S]
  have n : (1:ZMod d) ≠ -1 := by
    intro t
    have z : ((2:ℕ):ZMod d)=0 := by push_cast;linear_combination t
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have s : S.card=2 := by simp [S,n]
  have out (u : ℕ) (l : 1 < u) (b : 1+u < d) : (u:ZMod d) ∉ S := by
    simpa [S] using (sep (by decide : 0 < 1) l b (by simp))
  obtain ⟨cx,sx⟩ := enlarge c hx (out x lo (by omega))
  obtain ⟨cy,sy⟩ := enlarge cx hy (avoid hx (out y (by omega) (by omega))
    (sep (by omega) xy (by omega) hx))
  obtain ⟨pp,pm,mp,mm⟩ := f
  have halfx := QuadPair.half lo hx
  have halfy := QuadPair.half (lo.trans xy) hy
  have halfz := QuadPair.half lz hz
  have ok : halfOK S := by
    intro w hw
    simp only [S,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨0,by ring⟩
    exact ⟨1,by ring⟩
  have r := double cy (halfGrow (halfGrow ok halfx) halfy) hz halfz
  let L := grow (grow S (x:ZMod d)) (y:ZMod d)
  change (L.image (fun a => (1+(z:ZMod d))*a)).card *
    (L.image (fun a => (1-(z:ZMod d))*a)).card ≤ _ at r
  have size : L.card=8 := by unfold L;rw [sy,sx,s]
  have projSize (F : ZMod d) (p : (F*(1+x)≠0 ∧ F*(1-x)≠0) ∧ (F*(1+y)≠0 ∧ F*(1-y)≠0))
      (w : F*(x+y)≠0 ∧ F*(x-y)≠0) : (L.image (fun a => F*a)).card=8 := by
    exact (card_image_of_injOn (proj cy (survives hx halfx p.1 p.2 w))).trans size
  have p := fun w => projSize (1+(z:ZMod d)) w ⟨pp,pm⟩
  have m := fun w => projSize (1-(z:ZMod d)) w ⟨mp,mm⟩
  have f' := QuadFiber.multiplicity d4 lz hz
  apply le_trans _ f'
  apply le_trans _ (Nat.mul_le_mul_left 2 r)
  rw [p ⟨⟨px.1,px.2.1⟩,⟨py.1,py.2.1⟩⟩,m ⟨px.2.2,py.2.2⟩]

end QuadCount

namespace QuadGap
theorem gap
    {a b c d r s t x y z : ℕ}
    (ha : 0  <  a) (hab : a  <  b) (hbc : b  <  c) (hcd : c  <  d)
    (er : r^2 = a*b+1) (es : s^2 = a*c+1) (et : t^2 = b*c+1)
    (ex : x^2 = a*d+1) (ey : y^2 = b*d+1) (ez : z^2 = c*d+1) :
    b+c+2*t  <  d ∧ y+z  <  d := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have ht : b < t := by nlinarith only [et,Nat.mul_lt_mul_of_pos_left hbc hb]
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have hs : 1 ≤ s := by nlinarith only [es]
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
  have strict : b+c+2*t < d := by
    refine lt_of_le_of_ne lower ?_
    intro eq
    have rt : (a*t)^2  <  (r*s)^2 := by
      rw [mul_pow,mul_pow,et,er,es]
      nlinarith only [Nat.mul_lt_mul_of_pos_left hab ha,Nat.mul_pos ha hc]
    have l : a*t < r*s := by exact lt_of_not_ge (fun w => (not_le_of_gt rt) (Nat.pow_le_pow_left w _))
    have lt : r*s  <  a*t+s := by
      have u : (r*s)^2 + s^2  <  (a*t)^2 + 2*r*s^2 := by
        rw [mul_pow,mul_pow,et,er,es]
        nlinarith only [Nat.mul_lt_mul_of_pos_left hbc ha,
          Nat.mul_le_mul_right (a*c+1) hr,Nat.mul_pos ha hc,sq_nonneg a]
      by_contra! h
      have h' : (a*t)^2  ≤  (r*s-s)^2 := Nat.pow_le_pow_left (by omega) _
      have v : r*s-s+s=r*s := by omega
      nlinarith only [u,h',congrArg (fun w : ℕ => w^2) v,congrArg (fun w => w*s) v]
    have sum : x^2=a*(b+c+2*t)+1 := by rw [eq,ex]
    have small : x < r+s := by nlinarith only [sum,l,er,es]
    have pred : (x+1)^2 ≤ (r+s)^2 := Nat.pow_le_pow_left (show x+1 ≤ r+s by omega) _
    nlinarith only [sum,lt,er,es,pred,small,hr,
      Nat.pow_le_pow_left (show x ≤ r+s-1 by omega) 2,
      congrArg (fun w : ℕ => w^2) (show r+s-1+1=r+s by omega),show r+s-1+1=r+s by omega]
  exact ⟨strict,by nlinarith only [gt,ey,ez,Nat.mul_lt_mul_of_pos_left strict hd]⟩

end QuadGap

namespace QuadGap
private theorem negative
    {a b c d r s t x y z : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (_er : r^2 = a*b+1) (_es : s^2 = a*c+1) (et : t^2 = b*c+1)
    (ex : x^2 = a*d+1) (ey : y^2 = b*d+1) (ez : z^2 = c*d+1)
    (gap : b+c+2*t < d)
    (same : (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) :
    (x:ZMod d)*y*z= -1 := by
  let _ : NeZero d := ⟨by omega⟩
  have hd : 0 < d := by omega
  have ht : 3 ≤ t := by
    have e := Nat.mul_le_mul (show 2 ≤ b by omega) (show 3 ≤ c by omega)
    nlinarith only [et,e]
  have u : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
  have l : y*z < t*d := by
    have h : (y*z)^2 < (t*d)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d (show b+c+1 ≤ d by omega),show 1 < d by omega]
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (Nat.pow_le_pow_left w _))
  let v := t*d-y*z
  have hv : v+y*z=t*d := by unfold v;omega
  have pv : 0 < v := by unfold v;omega
  have vs : 4*v < d := by
    have w : (4*t-1)^2 < 16*(b*c) := by
      have e : 4*t-1+1=4*t := by omega
      nlinarith only [congrArg (fun z : ℕ => z^2) e,e,et,ht]
    have small : (4*t-1)*d < 4*(y*z) := by
      have e : ((4*t-1)*d)^2 < (4*(y*z))^2 := by
        rw [mul_pow,mul_pow 4,u]
        nlinarith only [Nat.mul_lt_mul_of_pos_right w (pow_pos hd 2),
          Nat.zero_le (b*d),Nat.zero_le (c*d)]
      exact lt_of_not_ge (fun w => (not_le_of_gt e) (Nat.pow_le_pow_left w _))
    nlinarith only [small,hv,congrArg (fun z => z*d) (show 4*t-1+1=4*t by omega)]
  have xs : 4*x < 3*d := by
    have h : 2*(a*d+1) < d^2 := by
      nlinarith only [Nat.mul_le_mul_right d (show 2*a+2 ≤ d by omega),show 1 < d by omega]
    have u' : (4*x)^2 < (3*d)^2 := by nlinarith only [h,ex,sq_nonneg d]
    exact lt_of_not_ge (fun w => (not_le_of_gt u') (Nat.pow_le_pow_left w _))
  have vz : (v:ZMod d)+(y:ZMod d)*z=0 := by
    have z := congrArg (fun n : ℕ => (n:ZMod d)) hv
    simpa using z
  have xx : (x:ZMod d)^2=1 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod d)) ex
  rcases same with h|h
  · have a0 : ((x+v:ℕ):ZMod d)=0 := by
      rw [Nat.cast_add]
      linear_combination -(x:ZMod d)*h + (y:ZMod d)*z*xx + vz
    have := Nat.le_of_dvd (show 0 < x+v by omega) ((ZMod.natCast_eq_zero_iff _ _).mp a0)
    omega
  exact h
end QuadGap
namespace QuadSmall
private theorem ordered
    {a b c d r s t x y z : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (er : r^2 = a*b+1) (es : s^2 = a*c+1) (et : t^2 = b*c+1)
    (ex : x^2 = a*d+1) (ey : y^2 = b*d+1) (ez : z^2 = c*d+1)
    [NeZero d] (rest : ∀ x y z : ℕ,
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card →
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d →
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) : (x:ZMod d)*y*z= -1 := by
  have hd : 0 < d := by omega
  obtain ⟨big,hi⟩ := QuadGap.gap ha hab hbc hcd er es et ex ey ez
  have lo : 1 < x := by nlinarith only [ex,Nat.mul_pos ha hd]
  have xy : x < y := by nlinarith only [ex,ey,Nat.mul_lt_mul_of_pos_right hab hd]
  have yz : y < z := by nlinarith only [ey,ez,Nat.mul_lt_mul_of_pos_right hbc hd]
  have hx : (x:ZMod d)^2=1 := by simpa using congrArg (fun n : ℕ => (n:ZMod d)) ex
  have hy : (y:ZMod d)^2=1 := by simpa using congrArg (fun n : ℕ => (n:ZMod d)) ey
  have hz : (z:ZMod d)^2=1 := by simpa using congrArg (fun n : ℕ => (n:ZMod d)) ez
  have sqr {i j u v w : ℕ} (u1 : u^2=i*d+1) (v1 : v^2=j*d+1) (w1 : w^2=i*j+1) :
      IsSquare ((u^2-1)*(v^2-1)+d^2) := by
    refine ⟨w*d,?_⟩
    rw [u1,v1,Nat.add_sub_cancel,Nat.add_sub_cancel,←sq,mul_pow w,w1]
    ring
  apply QuadGap.negative ha hab hbc hcd er es et ex ey ez big
  by_contra h
  apply h
  have e1 := sqr ex ey er
  have e2 := sqr ex ez es
  have e3 := sqr ey ez et
  obtain ⟨fx,fy,fz,o,lines,good,gap⟩ := QuadFace.geometry d x y z lo xy yz hi hx hy hz e1 e2 e3 h
  refine rest x y z ?_ gap lo xy yz hi hx hy hz e1 e2 e3
  by_cases h4 : 4∣d
  · rcases good with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact QuadCount.many d x y z h4 lo xy (by omega) (by omega) hx hy hz u v fz
    · exact QuadCount.many d x z y h4 lo (by omega) (by omega) (by omega) hx hz hy u v fy
    exact QuadCount.many d y z x h4 (by omega) yz hi lo hy hz hx u v fx
  obtain ⟨u,v,w⟩ := lines h4
  exact QuadSigns.many d x y z h4 lo (by omega) (by omega) hx hy hz u v w fx fy fz o

end QuadSmall

namespace QuadSmall
theorem unsorted :
  ∀ (d : ℕ) [NeZero d],
    (∀ x y z : ℕ,
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card →
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d →
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) →
    ∀ a b e r s t u : ℕ, 0<a → a<b → b<d → 0<e → e<d →
    r^2=a*b+1 → s^2=a*d+1 → t^2=b*d+1 → u^2=e*d+1 →
    IsSquare (a*e+1) → IsSquare (b*e+1) →
    s*t+u=r*d := by
  intro d hd rest a b e r s t u ha ab bd he ed er es et eu p q
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  have ei : i^2=a*e+1 := by rw [sq,hi]
  have ej : j^2=b*e+1 := by rw [sq,hj]
  have diff {v w : ℕ} (p : 0<v) (ev : w^2=v*e+1) : e ≠ v := by
    intro eq
    rw [eq] at ev
    have le : v+1≤w := by nlinarith
    nlinarith only [ev,Nat.pow_le_pow_left le 2,p]
  have ne := diff ha ei
  have nf := diff (ha.trans ab) ej
  have same : (s:ZMod d)*t*u= -1 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := ordered he lt ab bd (show i^2=e*a+1 by rw [mul_comm e,ei])
        (show j^2=e*b+1 by rw [mul_comm e,ej]) er eu es et rest
      linear_combination h
    rcases lt_or_gt_of_ne nf with lt|gt'
    · have h := ordered ha gt lt bd ei er (show j^2=e*b+1 by rw [mul_comm e,ej]) es eu et rest
      linear_combination h
    exact ordered ha ab gt' ed er ei ej es et eu rest
  have esq : (u:ZMod d)^2=1 := by simpa using congrArg (fun n : ℕ => (n:ZMod d)) eu
  have mod : (s:ZMod d)*t+u=0 := by
    linear_combination (u:ZMod d)*same - (s:ZMod d)*t*esq
  have pos : 0<d := by omega
  have low := QuadFace.lower ha ab bd er es et
  have rp : 1≤r := by nlinarith
  have p : s*t < r*d := by
    have l : (s*t)^2 < (r*d)^2 := by
      rw [mul_pow,mul_pow,es,et,er]
      nlinarith only [Nat.mul_le_mul_right d (show a+b+2≤d by omega),pos]
    exact lt_of_not_ge (fun w => (not_le_of_gt l) (Nat.pow_le_pow_left w _))
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le p.le
  have v0 : 0<v := by omega
  have vsmall : v < d := by
    have g : (r*d)^2+s^2+t^2=(s*t)^2+1+d^2 := by
      rw [mul_pow,mul_pow,er,es,et]
      ring
    rw [hv] at g
    nlinarith only [g,es,et,Nat.zero_le (a*d),Nat.zero_le (b*d),Nat.zero_le (s*t*v)]
  have usmall : u < d := by
    nlinarith only [eu,Nat.mul_le_mul_right d (show e+1≤d by omega),show 1<d by omega]
  have mv := congrArg (fun n : ℕ => (n:ZMod d)) hv
  have e0 : (v:ZMod d)=u := by
    push_cast at mv
    rw [ZMod.natCast_self,mul_zero] at mv
    linear_combination -mv-mod
  have e' := congrArg ZMod.val e0
  rw [ZMod.val_natCast_of_lt vsmall,ZMod.val_natCast_of_lt usmall] at e'
  omega

end QuadSmall

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1.H3 := QuadSmall.unsorted
