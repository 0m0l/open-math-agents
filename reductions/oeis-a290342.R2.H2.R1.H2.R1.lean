import OMAReductions.R_oeis_a290342_R2_H2_R1
import Mathlib

-- Reduction oeis-a290342.R2.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A290342
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d2386fc793f2a2b2f7d3392038ab4fcd9bc94d7/reductions/oeis-a290342.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d2386fc793f2a2b2f7d3392038ab4fcd9bc94d7/reductions/oeis-a290342.R2.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d2386fc793f2a2b2f7d3392038ab4fcd9bc94d7/reductions/oeis-a290342.R2.H1.R1.H2.R1.lean

namespace OMA.R_oeis_a290342_R2_H2_R1_H2_R1

/-!
# Moving an integral point off the boundary of the ternary form

The finite rotation table of the other branch suggests looking at
denominators where -2(8n+1) is a nonzero square. We construct both
rotations for an arbitrary such prime, using a four-dimensional version
of the pigeonhole argument of PrimeRepresentation.thue.

The two directions bound a possible counterexample by 64n ≤ p⁴. On
the axis x = 0 we also get 4y ≤ p. The sieve below verifies the
small-prime condition for 1048576 ≤ n < 5248122880. An adaptation
of my earlier bitset certificate treats the initial interval.
The two unbounded prime-existence questions remain open.
-/

section
variable {p : ℕ} [hp : Fact p.Prime]

private theorem two_ne (lo : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have n : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h;omega
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp n

/-- Two linear congruences leave a nonzero vector of squared length
strictly smaller than 4p. -/
private theorem box (j k l m u v w t : ZMod p) :
    ∃ a b c d : ℤ, 0 < a^2+b^2+c^2+d^2 ∧ a^2+b^2+c^2+d^2 < 4*(p:ℤ) ∧
      j*a+k*b+l*c+m*d = 0 ∧ u*a+v*b+w*c+t*d = 0 := by
  let h := p.sqrt
  have small : h*h < p := by
    have le : h*h ≤ p := Nat.sqrt_le _
    by_contra! g
    have eq := le_antisymm g le
    have dv : h ∣ p := ⟨h,eq⟩
    rcases (Nat.dvd_prime hp.out).mp dv with e|e
    · rw [e] at eq
      exact hp.out.ne_one (by omega)
    · rw [e] at eq
      have := hp.out.two_le
      nlinarith
  let B := Fin (h+1) × Fin (h+1)
  let f := fun x : B × B =>
    let a := (x.1.1.val : ZMod p)
    let b := (x.1.2.val : ZMod p)
    let c := (x.2.1.val : ZMod p)
    let d := (x.2.2.val : ZMod p)
    (j*a+k*b+l*c+m*d,u*a+v*b+w*c+t*d)
  have sz : Fintype.card (ZMod p × ZMod p) < Fintype.card (B × B) := by
    simp only [B,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_sqrt p) (Nat.lt_succ_sqrt p)
  obtain ⟨x,y,ne,H⟩ := Fintype.exists_ne_map_eq_of_card_lt f sz
  let sub := fun i j : Fin (h+1) => (i.val:ℤ) - j.val
  have sq (i j : Fin (h+1)) : sub i j ^2 < (p:ℤ) := by
    have a : -(h:ℤ) ≤ sub i j := by unfold sub;omega
    have b : sub i j ≤ h := by unfold sub;omega
    have c : (h:ℤ)*h < p := by exact_mod_cast small
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have low : 0 < sub x.1.1 y.1.1 ^ 2 + sub x.1.2 y.1.2 ^ 2 +
      sub x.2.1 y.2.1 ^ 2 + sub x.2.2 y.2.2 ^ 2 := by
    by_contra! bad
    apply ne
    have z : ∀ a b c d : ℤ, a^2+b^2+c^2+d^2 ≤ 0 → a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
      intro a b c d hh
      have zero (x : ℤ) (e : x^2 ≤ 0) : x=0 :=
        by by_contra hx;exact (sq_pos_of_ne_zero hx).not_ge e
      exact ⟨zero _ (by nlinarith),zero _ (by nlinarith),zero _ (by nlinarith),zero _ (by nlinarith)⟩
    obtain ⟨a,b,c,d⟩ := z _ _ _ _ bad
    unfold sub at a b c d
    exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  refine ⟨_,_,_,_,low,?_,?_,?_⟩
  · linarith only [sq x.1.1 y.1.1,sq x.1.2 y.1.2,sq x.2.1 y.2.1,sq x.2.2 y.2.2]
  · have H₁ := congrArg Prod.fst H
    dsimp [f] at H₁
    unfold sub
    push_cast
    linear_combination H₁
  · have H₂ := congrArg Prod.snd H
    dsimp [f] at H₂
    unfold sub
    push_cast
    linear_combination H₂

private theorem pivot {r x a b : ZMod p}
    (nz : r^2+x^2 ≠ 0) (f : r*a-x*b=0) (g : x*a+r*b=0) :
    a=0 ∧ b=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (r^2+x^2)*a=0 by linear_combination r*f+x*g)).resolve_left nz
  · apply (mul_eq_zero.mp (show (r^2+x^2)*b=0 by linear_combination r*g-x*f)).resolve_left nz

/- The four entries of qV - rq satisfy two independent relations. -/
set_option maxHeartbeats 600000 in
private theorem raw (lo : 5 ≤ p) (x y z r : ZMod p) (nr : r ≠ 0)
    (root : r^2+x^2+y^2+z^2=0) :
    ∃ a b c d : ℤ, 0 < a^2+b^2+c^2+d^2 ∧ a^2+b^2+c^2+d^2 < 4*(p:ℤ) ∧
      -(r*a)-x*b-y*c-z*d=0 ∧ x*a-r*b+z*c-y*d=0 ∧
      y*a-z*b-r*c+x*d=0 ∧ z*a+y*b-x*c-r*d=0 := by
  have rel (a b c d : ZMod p) :
      let A := -(r*a)-x*b-y*c-z*d
      let B := x*a-r*b+z*c-y*d
      let C := y*a-z*b-r*c+x*d
      let D := z*a+y*b-x*c-r*d
      r*A-x*B-y*C-z*D=0 ∧ x*A+r*B+z*C-y*D=0 ∧
      y*A-z*B+r*C+x*D=0 ∧ z*A+y*B-x*C+r*D=0 := by
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination -a*root
    · linear_combination -b*root
    · linear_combination -c*root
    · linear_combination -d*root
  by_cases d₁ : r^2+x^2 ≠ 0
  · obtain ⟨a,b,c,d,low,hi,C,D⟩ := box y (-z) (-r) x z y (-x) (-r)
    simp only [neg_mul,← sub_eq_add_neg] at C D
    obtain ⟨f,g,_⟩ := rel a b c d
    rw [C,D] at f g
    obtain ⟨A,B⟩ := pivot d₁ (by simpa using f) (by simpa using g)
    exact ⟨a,b,c,d,low,hi,A,B,C,D⟩
  by_cases d₂ : r^2+y^2 ≠ 0
  · obtain ⟨a,b,c,d,low,hi,B,D⟩ := box x (-r) z (-y) z y (-x) (-r)
    simp only [neg_mul,← sub_eq_add_neg] at B D
    obtain ⟨f,_,g,_⟩ := rel a b c d
    rw [B,D] at f g
    obtain ⟨A,C⟩ := pivot d₂ (by simpa using f) (by simpa using g)
    exact ⟨a,b,c,d,low,hi,A,B,C,D⟩
  have d₃ : r^2+z^2 ≠ 0 := by
    simp only [ne_eq,not_not] at d₁ d₂
    intro dz
    apply mul_ne_zero (two_ne lo) (pow_ne_zero 2 nr)
    linear_combination d₁+d₂+dz-root
  obtain ⟨a,b,c,d,low,hi,B,C⟩ := box x (-r) z (-y) y (-z) (-r) x
  simp only [neg_mul,← sub_eq_add_neg] at B C
  obtain ⟨f,_,_,g⟩ := rel a b c d
  rw [B,C] at f g
  obtain ⟨A,D⟩ := pivot d₃ (by simpa using f) (by simpa using g)
  exact ⟨a,b,c,d,low,hi,A,B,C,D⟩

/-- For a squared length divisible by k = 1, 2 or 3, choose a left
multiplier of squared length k making every coordinate divisible by k. -/
private theorem trim {k a b c d : ℤ} (lo : 0 < k) (hi : k < 4)
    (dv : k ∣ a^2+b^2+c^2+d^2) :
    ∃ u v w t : ℤ, u^2+v^2+w^2+t^2=k ∧
      k ∣ u*a-v*b-w*c-t*d ∧ k ∣ v*a+u*b-t*c+w*d ∧
      k ∣ w*a+t*b+u*c-v*d ∧ k ∣ t*a-w*b+v*c+u*d := by
  let L : List ℤ := [0,1,-1]
  have table : ∀ i ∈ ([1,2,3] : List ℤ), ∀ a ∈ ([0,1,2] : List ℤ), ∀ b ∈ ([0,1,2] : List ℤ),
      ∀ c ∈ ([0,1,2] : List ℤ), ∀ d ∈ ([0,1,2] : List ℤ),
      i ∣ a^2+b^2+c^2+d^2 →
      ∃ u ∈ L, ∃ v ∈ L, ∃ w ∈ L, ∃ t ∈ L,
        u^2+v^2+w^2+t^2=i ∧ i ∣ u*a-v*b-w*c-t*d ∧ i ∣ v*a+u*b-t*c+w*d ∧
        i ∣ w*a+t*b+u*c-v*d ∧ i ∣ t*a-w*b+v*c+u*d := by
    decide +kernel
  have m (n : ℤ) : n%k ∈ ([0,1,2] : List ℤ) := by
    have := Int.emod_lt_of_pos n lo
    have := Int.emod_nonneg n lo.ne'
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have r (z : ℤ) := Int.mod_modEq z k
  have s (z : ℤ) := (r z).pow 2
  have zero := ((((s a).add (s b)).add (s c)).add (s d)).trans (Int.modEq_zero_iff_dvd.mpr dv)
  obtain ⟨u,_,v,_,w,_,t,_,n,h₀,h₁,h₂,h₃⟩ :=
    table k (by simp;omega) _ (m a) _ (m b) _ (m c) _ (m d) (Int.modEq_zero_iff_dvd.mp zero)
  have f (u a : ℤ) := (r a).symm.mul_left u
  refine ⟨u,v,w,t,n,?_,?_,?_,?_⟩ <;> rw [← Int.modEq_zero_iff_dvd]
  · exact ((((f u a).sub (f v b)).sub (f w c)).sub (f t d)).trans (Int.modEq_zero_iff_dvd.mpr h₀)
  · exact ((((f v a).add (f u b)).sub (f t c)).add (f w d)).trans (Int.modEq_zero_iff_dvd.mpr h₁)
  · exact ((((f w a).add (f t b)).add (f u c)).sub (f v d)).trans (Int.modEq_zero_iff_dvd.mpr h₂)
  · exact ((((f t a).sub (f w b)).add (f v c)).add (f u d)).trans (Int.modEq_zero_iff_dvd.mpr h₃)

/- Multiplication on the left preserves the right eigenvalue equation. -/
set_option maxHeartbeats 600000 in
private theorem rotateScale {K : Type} [Field K] {r x y z u v w t a b c d k A B C D : K}
    (nk : k ≠ 0)
    (e₀ : -(r*a)-x*b-y*c-z*d=0) (e₁ : x*a-r*b+z*c-y*d=0)
    (e₂ : y*a-z*b-r*c+x*d=0) (e₃ : z*a+y*b-x*c-r*d=0)
    (f₀ : u*a-v*b-w*c-t*d=k*A) (f₁ : v*a+u*b-t*c+w*d=k*B)
    (f₂ : w*a+t*b+u*c-v*d=k*C) (f₃ : t*a-w*b+v*c+u*d=k*D) :
    -(r*A)-x*B-y*C-z*D=0 ∧ x*A-r*B+z*C-y*D=0 ∧
    y*A-z*B-r*C+x*D=0 ∧ z*A+y*B-x*C-r*D=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ nk
  · linear_combination u*e₀-v*e₁-w*e₂-t*e₃+r*f₀+x*f₁+y*f₂+z*f₃
  · linear_combination v*e₀+u*e₁-t*e₂+w*e₃-x*f₀+r*f₁-z*f₂+y*f₃
  · linear_combination w*e₀+t*e₁+u*e₂-v*e₃-y*f₀+z*f₁+r*f₂-x*f₃
  · linear_combination t*e₀-w*e₁+v*e₂+u*e₃-z*f₀-y*f₁+x*f₂+r*f₃

set_option maxHeartbeats 780000 in
private theorem rotor (lo : 5 ≤ p) (x y z r : ZMod p) (nr : r ≠ 0)
    (root : r^2+x^2+y^2+z^2=0) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧
      -(r*a)-x*b-y*c-z*d=0 ∧ x*a-r*b+z*c-y*d=0 ∧
      y*a-z*b-r*c+x*d=0 ∧ z*a+y*b-x*c-r*d=0 := by
  obtain ⟨a,b,c,d,low,hi,e₀,e₁,e₂,e₃⟩ := raw lo x y z r nr root
  have dv : (p:ℤ) ∣ a^2+b^2+c^2+d^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ nr
    push_cast
    linear_combination -a*e₀-b*e₁-c*e₂-d*e₃
  obtain ⟨k,hk⟩ := dv
  have pos : (0:ℤ) < p := by omega
  have kl : 0 < k := by nlinarith
  have kh : k < 4 := by nlinarith
  obtain ⟨u,v,w,t,nt,⟨A,f₀⟩,⟨B,f₁⟩,⟨C,f₂⟩,⟨D,f₃⟩⟩ :=
    trim kl kh (a:=a) (b:=b) (c:=c) (d:=d) ⟨p,hk.trans (mul_comm _ _)⟩
  have kp : (k:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (show k < p by omega).not_ge (Int.le_of_dvd kl h)
  refine ⟨A,B,C,D,?_,?_⟩
  · apply mul_left_cancel₀ (show k^2 ≠ 0 by positivity)
    calc
      _ = (k*A)^2+(k*B)^2+(k*C)^2+(k*D)^2 := by ring
      _ = (u^2+v^2+w^2+t^2)*(a^2+b^2+c^2+d^2) := by
        rw [←f₀,←f₁,←f₂,←f₃];ring
      _ = _ := by rw [nt,hk];ring
  · apply rotateScale (u:=(u:ZMod p)) (v:=(v:ZMod p)) (w:=(w:ZMod p)) (t:=(t:ZMod p))
      kp e₀ e₁ e₂ e₃
    · have h := congrArg (fun i : ℤ => (i:ZMod p)) f₀
      push_cast at h
      exact h
    · have h := congrArg (fun i : ℤ => (i:ZMod p)) f₁
      push_cast at h
      exact h
    · have h := congrArg (fun i : ℤ => (i:ZMod p)) f₂
      push_cast at h
      exact h
    · have h := congrArg (fun i : ℤ => (i:ZMod p)) f₃
      push_cast at h
      exact h

set_option maxHeartbeats 600000 in
private theorem moved {K : Type} [Field K] {r x y z a b c d : K}
    (e₀ : -(r*a)-x*b-y*c-z*d=0) (e₁ : x*a-r*b+z*c-y*d=0)
    (e₂ : y*a-z*b-r*c+x*d=0) (e₃ : z*a+y*b-x*c-r*d=0) :
    let A := a^2+b^2-c^2-d^2
    let B := 2*(b*c-a*d)
    let C := 2*(b*d+a*c)
    let D := 2*(b*c+a*d)
    let E := a^2-b^2+c^2-d^2
    let F := 2*(c*d-a*b)
    let G := 2*(b*d-a*c)
    let H := 2*(c*d+a*b)
    let I := a^2-b^2-c^2+d^2
    A*x+B*y+C*z=0 ∧ D*x+E*y+F*z=0 ∧ G*x+H*y+I*z=0 ∧
    B*z-C*y=r*A ∧ C*x-A*z=r*B ∧ A*y-B*x=r*C ∧
    E*z-F*y=r*D ∧ F*x-D*z=r*E ∧ D*y-E*x=r*F := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination -b*e₀+a*e₁-d*e₂+c*e₃
  · linear_combination -c*e₀+d*e₁+a*e₂-b*e₃
  · linear_combination -d*e₀-c*e₁+b*e₂+a*e₃
  · linear_combination b*e₁+a*e₀-d*e₃-c*e₂
  · linear_combination b*e₂-a*e₃-d*e₀+c*e₁
  · linear_combination b*e₃+a*e₂+d*e₁+c*e₀
  · linear_combination c*e₁+d*e₀+a*e₃+b*e₂
  · linear_combination c*e₂-d*e₃+a*e₀-b*e₁
  · linear_combination c*e₃+d*e₂-a*e₁-b*e₀

private theorem nonzeroRows {a b c d : ℤ} (s : a^2+b^2+c^2+d^2=(p:ℤ)) (lo : 5 ≤ p) :
    let A := a^2+b^2-c^2-d^2
    let B := 2*(b*c-a*d)
    let C := 2*(b*d+a*c)
    let D := 2*(b*c+a*d)
    let E := a^2-b^2+c^2-d^2
    let F := 2*(c*d-a*b)
    ¬ ((A:ZMod p)=0 ∧ (B:ZMod p)=0 ∧ (C:ZMod p)=0 ∧
       (D:ZMod p)=0 ∧ (E:ZMod p)=0 ∧ (F:ZMod p)=0) := by
  dsimp only
  rintro ⟨A,B,_,D,E,_⟩
  have H := congrArg (fun i : ℤ => (i:ZMod p)) s
  push_cast at H A B D E
  rw [ZMod.natCast_self] at H
  have zero (v : ZMod p) (h : v^2=0) : v=0 := by
    by_contra ne
    exact pow_ne_zero 2 ne h
  have e₂ := two_ne lo
  have f : (a:ZMod p)^2+b^2=0 := by
    apply mul_left_cancel₀ e₂
    linear_combination H+A
  have g : (a:ZMod p)^2+c^2=0 := by
    apply mul_left_cancel₀ e₂
    linear_combination H+E
  have k : (b:ZMod p)*c=0 := by
    apply mul_left_cancel₀ (mul_ne_zero e₂ e₂)
    linear_combination B+D
  have m : (a:ZMod p)=0 := by
    rcases mul_eq_zero.mp k with h|h
    · apply zero;simpa [h] using f
    · apply zero;simpa [h] using g
  have n : (b:ZMod p)=0 := zero _ (by simpa [m] using f)
  have o : (c:ZMod p)=0 := zero _ (by simpa [m] using g)
  have l : (d:ZMod p)=0 := zero _ (by simpa [m,n,o] using H)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at m n o l
  obtain ⟨i,rfl⟩ := m
  obtain ⟨j,rfl⟩ := n
  obtain ⟨u,rfl⟩ := o
  obtain ⟨v,rfl⟩ := l
  have dv : (p:ℤ) ∣ 1 := by
    refine ⟨i^2+j^2+u^2+v^2,?_⟩
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    linear_combination -s
  have := Int.le_of_dvd (by decide) dv
  omega

/- A nonzero isotropic vector cannot be perpendicular to a
nondegenerate plane in three dimensions. -/
set_option maxHeartbeats 1000000 in
private theorem vanish {K : Type} [Field K] {a b c u v w x y z : K}
    (h : (u^2+v^2+w^2)*(x^2+y^2+z^2)-(u*x+v*y+w*z)^2 ≠ 0)
    (iso : a^2+b^2+c^2=0) (du : a*u+b*v+c*w=0) (dx : a*x+b*y+c*z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hit : a*(v*z-w*y)+b*(w*x-u*z)+c*(u*y-v*x)=0 := by
    by_contra ne
    apply pow_ne_zero 2 ne
    linear_combination ((u^2+v^2+w^2)*(x^2+y^2+z^2)-(u*x+v*y+w*z)^2)*iso
      - (x^2+y^2+z^2)*(a*u+b*v+c*w)*du
      - (u^2+v^2+w^2)*(a*x+b*y+c*z)*dx
      + 2*(u*x+v*y+w*z)*(a*x+b*y+c*z)*du
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ h
    linear_combination (v*z-w*y)*hit + (u*(x^2+y^2+z^2)-x*(u*x+v*y+w*z))*du +
      (x*(u^2+v^2+w^2)-u*(u*x+v*y+w*z))*dx
  · apply mul_left_cancel₀ h
    linear_combination (w*x-u*z)*hit + (v*(x^2+y^2+z^2)-y*(u*x+v*y+w*z))*du +
      (y*(u^2+v^2+w^2)-v*(u*x+v*y+w*z))*dx
  · apply mul_left_cancel₀ h
    linear_combination (u*y-v*x)*hit + (w*(x^2+y^2+z^2)-z*(u*x+v*y+w*z))*du +
      (z*(u^2+v^2+w^2)-w*(u*x+v*y+w*z))*dx

/- The short row cannot disappear modulo p. Otherwise the other
orthogonal row gives an isotropic vector perpendicular to two vectors
whose Gram determinant is either 4N or 4(N-1), both nonzero. -/
set_option maxHeartbeats 780000 in
private theorem survives {N x y z A B C D E F : ℤ}
    (lo : 5 ≤ p) (norm : x^2+y^2+z^2=2*N)
    (good : (N:ZMod p) ≠ 0) (extra : (N:ZMod p) ≠ 1)
    (eq : A^2+B^2+C^2=2*(p:ℤ)^2) (eq' : D^2+E^2+F^2=2*(p:ℤ)^2)
    (orth : A*D+B*E+C*F=0) (dv : (p:ℤ) ∣ D*x+E*y+F*z)
    (live : ¬ ((A:ZMod p)=0 ∧ (B:ZMod p)=0 ∧ (C:ZMod p)=0 ∧
      (D:ZMod p)=0 ∧ (E:ZMod p)=0 ∧ (F:ZMod p)=0))
    (edge : A*x+B*y+C*z=0 ∨ (A*x+B*y+C*z)^2=4*(p:ℤ)^2) :
    ¬ ((A:ZMod p)=0 ∧ (B:ZMod p)=0 ∧ (C:ZMod p)=0) := by
  rintro ⟨a,b,c⟩
  apply live
  refine ⟨a,b,c,?_⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at a b c
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  obtain ⟨w,rfl⟩ := c
  have pp : (p:ℤ) ≠ 0 := by omega
  have len : u^2+v^2+w^2=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pp)
    linear_combination eq
  have dot : D*u+E*v+F*w=0 := by
    apply mul_left_cancel₀ pp
    linear_combination orth
  have cases : (u*x+v*y+w*z)^2=0 ∨ (u*x+v*y+w*z)^2=4 := by
    rcases edge with h|h
    · left
      have : u*x+v*y+w*z=0 := by
        apply mul_left_cancel₀ pp
        linear_combination h
      rw [this];norm_num
    · right
      apply mul_left_cancel₀ (pow_ne_zero 2 pp)
      linear_combination h
  let f := fun i : ℤ => (i:ZMod p)
  have norm' := congrArg f norm
  have l := congrArg f len
  have d := congrArg f dot
  have e := congrArg f eq'
  have i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv
  dsimp [f] at norm' l d e
  push_cast at norm' l d e i
  rw [ZMod.natCast_self] at e
  have zero : (D:ZMod p)^2+E^2+F^2=0 := by simpa using e
  apply vanish _ zero d i
  rw [norm',l]
  have four : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2*2 by norm_num]
    exact mul_ne_zero (two_ne lo) (two_ne lo)
  rcases cases with h|h
  · have b := congrArg f h
    dsimp [f] at b
    push_cast at b
    rw [b,sub_zero,←mul_assoc,show (2:ZMod p)*2=4 by norm_num]
    exact mul_ne_zero four good
  · have b := congrArg f h
    dsimp [f] at b
    push_cast at b
    rw [b]
    intro eh
    apply extra
    apply mul_left_cancel₀ four
    linear_combination eh

/- On the plane orthogonal to (x,y,z), projection onto (A-B,C) is
injective because x+y is nonzero. The two eigenvalues are distinct. -/
set_option maxHeartbeats 800000 in
private theorem independent {K : Type} [Field K] {A B C D E F x y z r : K}
    (two : (2:K) ≠ 0) (rn : r ≠ 0) (sum : x+y ≠ 0)
    (nz : ¬ (A=0 ∧ B=0 ∧ C=0)) (nz' : ¬ (D=0 ∧ E=0 ∧ F=0))
    (t : A*x+B*y+C*z=0) (u : D*x+E*y+F*z=0)
    (a : B*z-C*y=r*A) (b : C*x-A*z=r*B) (c : A*y-B*x=r*C)
    (d : E*z-F*y=(-r)*D) (e : F*x-D*z=(-r)*E) (f : D*y-E*x=(-r)*F) :
    (A-B)*F-(D-E)*C ≠ 0 := by
  intro det
  have kill (m n : K) (mn : m*(A-B)=n*(D-E)) (cf : m*C=n*F) : m=0 := by
    have ad : m*A=n*D := by
      apply mul_left_cancel₀ sum
      linear_combination m*t-n*u+y*mn-z*cf
    have be : m*B=n*E := by linear_combination ad-mn
    by_contra hm
    have nn := mul_ne_zero (mul_ne_zero two rn) hm
    apply nz
    refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ nn
    · linear_combination -m*a+n*d+z*be-y*cf+r*ad
    · linear_combination -m*b+n*e+x*cf-z*ad+r*be
    · linear_combination -m*c+n*f+y*ad-x*be+r*cf
  have Z : F=0 := kill F C (by linear_combination det) (by ring)
  have de : D-E=0 := kill (D-E) (A-B) (by ring) (by linear_combination -det)
  apply nz'
  have zD : D=0 := by
    apply mul_left_cancel₀ sum
    linear_combination u+y*de-z*Z
  exact ⟨zD,by linear_combination zD-de,Z⟩

private theorem parities (a : ℤ) : a^2%8=0 ∧ a%4=0 ∨ a^2%8=1 ∧ a%2=1 ∨
    a^2%8=4 ∧ a%4=2 := by
  have h : a^2%8=(a%8)^2%8 := ((Int.mod_modEq a 8).pow 2).symm
  have b := Int.emod_nonneg a (by decide : (8:ℤ) ≠ 0)
  have e := Int.emod_lt_of_pos a (by decide : (0:ℤ)<8)
  interval_cases r : a%8 <;> norm_num at h <;> omega

/- The odd coordinates of a boundary point on the sphere differ
by zero or two in absolute value. -/
private theorem border {n : ℕ} {U V W : ℤ} (eq : U^2+V^2+W^2=2*(8*(n:ℤ)+1))
    (hU : U%2=1) (hV : V%2=1)
    (bad : ¬ ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n) :
    ∃ s : ℤ, s^2=1 ∧ (U+s*V=0 ∨ (U+s*V)^2=4) := by
  have ev : W%2=0 := by
    have := parities U
    have := parities V
    have := parities W
    omega
  obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero ev
  obtain ⟨s,t,u,v,hs,ht,hu,hv,ou⟩ :
      ∃ s t u v : ℤ, (s=1 ∨ s= -1) ∧ t= -s ∧ U+s*V=2*u ∧ U+t*V=2*v ∧ u%2=1 := by
    by_cases h : (U+V)%4=2
    · exact ⟨1,-1,(U+V)/2,(U-V)/2,by simp,by simp,by ring_nf;omega,by ring_nf;omega,by omega⟩
    · exact ⟨-1,1,(U-V)/2,(U+V)/2,by simp,by simp,by ring_nf;omega,by ring_nf;omega,by omega⟩
  have h : u^2+v^2+2*r^2=8*(n:ℤ)+1 := by
    have E : (2*u)^2+(2*v)^2=2*(U^2+V^2) := by
      rw [← hu,← hv,ht]
      rcases hs with rfl|rfl <;> ring
    rw [hr] at eq
    nlinarith only [eq,E]
  have sh : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  by_cases vz : v=0
  · exact ⟨t,by rw [ht,neg_sq,sh],Or.inl (by omega)⟩
  by_cases one : u^2=1
  · exact ⟨s,sh,Or.inr (by rw [hu,mul_pow,one];norm_num)⟩
  have hv4 : v%4=0 ∧ r%2=0 := by
    have := parities u
    have := parities v
    have := parities r
    omega
  have uu : u.natAbs=2*(u.natAbs/2)+1 := by omega
  have vv : v.natAbs=4*(v.natAbs/4) := by omega
  have rr : r.natAbs=2*(r.natAbs/2) := by omega
  have nn : u.natAbs^2+v.natAbs^2+2*r.natAbs^2=8*n+1 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [sq_abs] using h
  have big : 0 < u.natAbs/2 := by
    by_contra! l
    rcases (by omega : u=1 ∨ u= -1) with a|a <;> rw [a] at one <;> contradiction
  apply False.elim
  apply bad
  refine ⟨r.natAbs/2,v.natAbs/4,u.natAbs/2,by omega,big,?_⟩
  have rewritten : (2*(u.natAbs/2)+1)^2+(4*(v.natAbs/4))^2+2*(2*(r.natAbs/2))^2=8*n+1 := by
    rwa [←uu,←vv,←rr]
  have hh := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (u.natAbs/2))
  nlinarith only [rewritten,hh]

private theorem parityRows {a b c d x y z q U V : ℤ}
    (hs : a^2+b^2+c^2+d^2=q) (odd : q%2=1) (hx : x%2=1) (hy : y%2=1)
    (u : (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z=q*U)
    (v : 2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z=q*V) :
    U%2=1 ∧ V%2=1 := by
  have oddProd (X Y : ℤ) (o : X%2=1) (t : Y%2=1) : X*Y%2=1 := by
    rw [Int.mul_emod,o,t]; decide
  have force (t : ℤ) (h : q*t%2=1) : t%2=1 := by
    rwa [Int.mul_emod,odd,one_mul,Int.emod_emod] at h
  constructor
  · apply force
    rw [←u]
    ring_nf
    have := oddProd (a^2+b^2-c^2-d^2) x (by omega) hx
    ring_nf at this
    omega
  · apply force
    rw [←v]
    ring_nf
    have := oddProd (a^2-b^2+c^2-d^2) y (by omega) hy
    ring_nf at this
    omega

private theorem orthogonal {a b c d q : ℤ} (n : a^2+b^2+c^2+d^2=q) :
    let A := a^2+b^2-c^2-d^2
    let B := 2*(b*c-a*d)
    let C := 2*(b*d+a*c)
    let D := 2*(b*c+a*d)
    let E := a^2-b^2+c^2-d^2
    let F := 2*(c*d-a*b)
    let G := 2*(b*d-a*c)
    let H := 2*(c*d+a*b)
    let I := a^2-b^2-c^2+d^2
    A^2+B^2+C^2=q^2 ∧ D^2+E^2+F^2=q^2 ∧ A*D+B*E+C*F=0 ∧
    A^2+D^2+G^2=q^2 ∧ B^2+E^2+H^2=q^2 ∧ C^2+F^2+I^2=q^2 ∧
    A*B+D*E+G*H=0 ∧ A*C+D*F+G*I=0 ∧ B*C+E*F+H*I=0 := by
  dsimp only
  subst q
  repeat' first | constructor | ring

private theorem nonvanishing {K : Type} [Field K] (two : (2:K) ≠ 0)
    {s A B C D E F : K} (hs : s^2=1)
    (alive : ¬ (A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0)) :
    ¬ (A+s*D=0 ∧ B+s*E=0 ∧ C+s*F=0 ∧ A-s*D=0 ∧ B-s*E=0 ∧ C-s*F=0) := by
  have ns : s ≠ 0 := by intro h;rw [h] at hs;norm_num at hs
  have vanish (a b : K) (h : a+s*b=0) (k : a-s*b=0) : a=0 ∧ b=0 := by
    constructor
    · apply mul_left_cancel₀ two;linear_combination h+k
    · apply mul_left_cancel₀ (mul_ne_zero two ns);linear_combination h-k
  rintro ⟨a,b,c,d,e,f⟩
  obtain ⟨h,i⟩ := vanish _ _ a d
  obtain ⟨j,k⟩ := vanish _ _ b e
  obtain ⟨l,m⟩ := vanish _ _ c f
  exact alive ⟨h,j,l,i,k,m⟩

private theorem acts {a b c d r x y z A B C D E F : ZMod p}
    (e₀ : -(r*a)-x*b-y*c-z*d=0) (e₁ : x*a-r*b+z*c-y*d=0)
    (e₂ : y*a-z*b-r*c+x*d=0) (e₃ : z*a+y*b-x*c-r*d=0)
    (a₀ : A=a^2+b^2-c^2-d^2) (b₀ : B=2*(b*c-a*d)) (c₀ : C=2*(b*d+a*c))
    (d₀ : D=2*(b*c+a*d)) (e : E=a^2-b^2+c^2-d^2) (f : F=2*(c*d-a*b))
    (s : ZMod p) :
    let l := A+s*D
    let j := B+s*E
    let k := C+s*F
    l*x+j*y+k*z=0 ∧ j*z-k*y=r*l ∧ k*x-l*z=r*j ∧ l*y-j*x=r*k := by
  obtain ⟨m,n,_,a',b',c',d',e',f'⟩ := moved e₀ e₁ e₂ e₃
  subst A B C D E F
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination m+s*n
  · linear_combination a'+s*d'
  · linear_combination b'+s*e'
  · linear_combination c'+s*f'

set_option maxHeartbeats 800000 in
private theorem twin {N x y z A B C D E F s : ℤ}
    (lo : 5 ≤ p) (norm : x^2+y^2+z^2=2*N)
    (good : (N:ZMod p) ≠ 0) (extra : (N:ZMod p) ≠ 1)
    (eq : A^2+B^2+C^2=(p:ℤ)^2) (eq' : D^2+E^2+F^2=(p:ℤ)^2)
    (orth : A*D+B*E+C*F=0)
    (live : ¬ ((A:ZMod p)=0 ∧ (B:ZMod p)=0 ∧ (C:ZMod p)=0 ∧
      (D:ZMod p)=0 ∧ (E:ZMod p)=0 ∧ (F:ZMod p)=0))
    {U V : ℤ} (u : A*x+B*y+C*z=p*U) (v : D*x+E*y+F*z=p*V)
    (sgn : s^2=1) (short : U+s*V=0 ∨ (U+s*V)^2=4) :
    let a := A+s*D
    let b := B+s*E
    let c := C+s*F
    a^2+b^2+c^2=2*(p:ℤ)^2 ∧
    (a*x+b*y+c*z=0 ∨ (a*x+b*y+c*z)^2=4*(p:ℤ)^2) ∧
    ¬ ((a:ZMod p)=0 ∧ (b:ZMod p)=0 ∧ (c:ZMod p)=0) := by
  dsimp only
  have len (t : ℤ) (ht : t^2=1) :
      (A+t*D)^2+(B+t*E)^2+(C+t*F)^2=2*(p:ℤ)^2 := by
    linear_combination eq+t^2*eq'+2*t*orth+(p:ℤ)^2*ht
  have cross : (A+s*D)*(A-s*D)+(B+s*E)*(B-s*E)+(C+s*F)*(C-s*F)=0 := by
    linear_combination eq-s^2*eq'-(p:ℤ)^2*sgn
  have dot (t : ℤ) : (A+t*D)*x+(B+t*E)*y+(C+t*F)*z=p*(U+t*V) := by
    linear_combination u+t*v
  have small : (A+s*D)*x+(B+s*E)*y+(C+s*F)*z=0 ∨
      ((A+s*D)*x+(B+s*E)*y+(C+s*F)*z)^2=4*(p:ℤ)^2 := by
    rw [dot]
    rcases short with h|h
    · left;rw [h,mul_zero]
    · right;rw [mul_pow,h,mul_comm]
  refine ⟨len s sgn,small,survives lo norm good extra (len s sgn) ?_ cross ?_ ?_ small⟩
  · simpa only [neg_mul,←sub_eq_add_neg] using len (-s) (by rw [neg_sq,sgn])
  · exact ⟨U+(-s)*V,by simpa only [neg_mul,←sub_eq_add_neg] using dot (-s)⟩
  · have ss := congrArg (fun i : ℤ => (i:ZMod p)) sgn
    push_cast at ss ⊢
    exact nonvanishing (two_ne lo) ss live

set_option maxHeartbeats 1300000 in
private theorem edgeRow {n : ℕ} {x y z : ℤ} {r : ZMod p}
    (lo : 5 ≤ p) (norm : x^2+y^2+z^2=2*(8*(n:ℤ)+1))
    (hx : x%2=1) (hy : y%2=1)
    (nr : r ≠ 0) (root : r^2+x^2+y^2+z^2=0)
    (good : ((8*(n:ℤ)+1:ℤ):ZMod p) ≠ 0) (extra : ((8*(n:ℤ)+1:ℤ):ZMod p) ≠ 1)
    (bad : ¬ ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n) :
    ∃ l j k : ℤ, l^2+j^2+k^2=2*(p:ℤ)^2 ∧ k%2=0 ∧
      (l*x+j*y+k*z=0 ∨ (l*x+j*y+k*z)^2=4*(p:ℤ)^2) ∧
      ¬ ((l:ZMod p)=0 ∧ (j:ZMod p)=0 ∧ (k:ZMod p)=0) ∧
      (l:ZMod p)*x+j*y+k*z=0 ∧ (j:ZMod p)*z-k*y=r*l ∧
      (k:ZMod p)*x-l*z=r*j ∧ (l:ZMod p)*y-j*x=r*k := by
  obtain ⟨a,b,c,d,hs,e₀,e₁,e₂,e₃⟩ := rotor lo x y z r nr root
  let A := a^2+b^2-c^2-d^2
  let B := 2*(b*c-a*d)
  let C := 2*(b*d+a*c)
  let D := 2*(b*c+a*d)
  let E := a^2-b^2+c^2-d^2
  let F := 2*(c*d-a*b)
  let G := 2*(b*d-a*c)
  let H := 2*(c*d+a*b)
  let I := a^2-b^2-c^2+d^2
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := orthogonal hs
  obtain ⟨m₁,m₂,m₃,_⟩ := moved e₀ e₁ e₂ e₃
  have dm : (p:ℤ) ∣ A*x+B*y+C*z := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold A B C
    push_cast
    exact m₁
  have dn : (p:ℤ) ∣ D*x+E*y+F*z := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold D E F
    push_cast
    exact m₂
  have dw : (p:ℤ) ∣ G*x+H*y+I*z := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold G H I
    push_cast
    exact m₃
  obtain ⟨U,m⟩ := dm
  obtain ⟨V,t⟩ := dn
  obtain ⟨W,h⟩ := dw
  have nn : U^2+V^2+W^2=2*(8*(n:ℤ)+1) := by
    apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 by have := hp.out.pos;positivity)
    rw [←norm]
    calc
      _ = (p*U)^2+(p*V)^2+(p*W)^2 := by ring
      _ = _ := by
        rw [←m,←t,←h]
        unfold A B C D E F G H I
        linear_combination x^2*h₄+y^2*h₅+z^2*h₆+2*x*y*h₇+2*x*z*h₈+2*y*z*h₉
  have odd : (p:ℤ)%2=1 := by have := hp.out.eq_two_or_odd;omega
  obtain ⟨o₁,o₂⟩ := parityRows hs odd hx hy m t
  obtain ⟨s,sgn,edge⟩ := border nn o₁ o₂ bad
  obtain ⟨len,small,nz⟩ := twin lo norm good extra h₁ h₂ h₃ (nonzeroRows hs lo) m t sgn edge
  refine ⟨A+s*D,B+s*E,C+s*F,len,?_,small,nz,?_⟩
  · unfold C F
    rw [show 2*(b*d+a*c)+s*(2*(c*d-a*b))=2*(b*d+a*c+s*(c*d-a*b)) by ring]
    omega
  · unfold A B C D E F
    push_cast
    exact acts e₀ e₁ e₂ e₃ rfl rfl rfl rfl rfl rfl s

section

/- Normalize a short row by taking its half sum, half difference
and half last coordinate. A nonzero boundary value forces an extra
factor of two in both variable coefficients. -/
private theorem normalized {A B C X Y q : ℤ} (odd : q%2=1)
    (eq : A^2+B^2+C^2=2*q^2) (ev : C%2=0)
    (edge : A*(1+4*Y)+B*(1-4*Y)+C*(4*X)=0 ∨
      (A*(1+4*Y)+B*(1-4*Y)+C*(4*X))^2=4*q^2) :
    ∃ a b c m : ℤ, A-B=2*b ∧ C=2*c ∧ a^2+b^2+2*c^2=q^2 ∧
      m=a+4*(b*Y+c*X) ∧ 2 ∣ c ∧ (m=0 ∨ (m^2=q^2 ∧ 4 ∣ b ∧ 4 ∣ c)) := by
  have ab : A%2=1 ∧ B%2=1 ∧ C%4=0 := by
    have := parities q
    have := parities A
    have := parities B
    have := parities C
    omega
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero (show (A+B)%2=0 by omega)
  obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero (show (A-B)%2=0 by omega)
  obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero ev
  have norm : a^2+b^2+2*c^2=q^2 := by
    have h : A=a+b := by omega
    have g : B=a-b := by omega
    rw [h,g,hc] at eq
    nlinarith only [eq]
  let m := a+4*(b*Y+c*X)
  have v : A*(1+4*Y)+B*(1-4*Y)+C*(4*X)=2*m := by
    unfold m
    linear_combination ha+4*Y*hb+4*X*hc
  rw [v] at edge
  have ec : 2 ∣ c := by omega
  refine ⟨a,b,c,m,hb,hc,norm,rfl,ec,?_⟩
  rcases edge with h|h
  · exact Or.inl (by omega)
  have mq : m^2=q^2 := by nlinarith only [h]
  have eb : 4 ∣ b := by
    have mod : m%2=a%2 := by unfold m;omega
    have := parities m
    have := parities a
    have := parities b
    have := parities c
    have := parities q
    omega
  refine Or.inr ⟨mq,eb,?_⟩
  obtain ⟨u,bu⟩ := eb
  obtain ⟨t,ct⟩ := ec
  have dt : (2:ℤ) ∣ t^2 := by
    refine ⟨a*(2*u*Y+t*X)+4*(2*u*Y+t*X)^2-u^2,?_⟩
    unfold m at mq
    rw [bu,ct] at norm mq
    nlinarith only [norm,mq]
  obtain ⟨i,hi⟩ := Int.prime_two.dvd_of_dvd_pow dt
  exact ⟨i,by omega⟩

private theorem axis {a b c m q Y : ℤ} (pos : 0<q) (yp : 0<Y)
    (norm : a^2+b^2+2*c^2=q^2) (edge : m=a+4*(b*Y+c*0))
    (caseM : m=0 ∨ (m^2=q^2 ∧ 4 ∣ b ∧ 4 ∣ c))
    (nz : b ≠ 0) : 4*Y ≤ q := by
  have small : |a| ≤ q := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b,sq_nonneg c]
  have delta : |m-a|=4 * |b| * Y := by
    rw [show m-a=4*b*Y by rw [edge];ring,abs_mul,abs_mul,
      abs_of_pos yp,abs_of_pos (by decide : (0:ℤ)<4)]
  rcases caseM with h|⟨mq,dv,_⟩
  · rw [h,zero_sub,abs_neg] at delta
    have big : 1 ≤ |b| := by have := abs_pos.mpr nz;omega
    nlinarith only [small,delta,mul_le_mul_of_nonneg_right big yp.le]
  · have big : 4 ≤ |b| := by
      have := le_abs_self b
      have := neg_le_abs b
      omega
    have he : |m| ≤ q := by rw [abs_le];constructor <;> nlinarith
    nlinarith only [small,he,abs_sub m a,delta,mul_le_mul_of_nonneg_right big yp.le,yp]

private theorem weighted {x y u v q : ℤ}
    (h : x^2+2*y^2 ≤ q) (g : u^2+2*v^2 ≤ q) :
    (x+u)^2+2*(y+v)^2 ≤ 4*q := by
  nlinarith only [h,g,sq_nonneg (x-u),sq_nonneg (y-v)]

private theorem minor {a b c d e f q : ℤ}
    (n : a^2+b^2+2*c^2=q^2) (n' : d^2+e^2+2*f^2=q^2) :
    (a*e-b*d)^2+2*(c*d-a*f)^2 ≤ q^4 := by
  have gram : (a*e-b*d)^2+2*(c*d-a*f)^2+(a*d+b*e+2*c*f)^2+2*(b*f-c*e)^2=q^4 := by
    calc
      _ = (a^2+b^2+2*c^2)*(d^2+e^2+2*f^2) := by ring
      _ = _ := by rw [n,n'];ring
  nlinarith

private theorem term {a b c m q : ℤ}
    (n : a^2+b^2+2*c^2=q^2) (e : m^2=q^2) :
    (b*m)^2+2*(-(c*m))^2 ≤ q^4 := by
  have eq : (b*m)^2+2*(-(c*m))^2+(a*m)^2=q^4 := by
    calc
      _ = (a^2+b^2+2*c^2)*m^2 := by ring
      _ = _ := by rw [n,e];ring
  nlinarith

private theorem closeBound {X Y q d t : ℤ}
    (pos : 0<t) (nz : d ≠ 0) (dv : 2*t ∣ d)
    (upper : (4*d*X)^2+2*(4*d*Y)^2 ≤ t^2*q^4) :
    64*(X^2+2*Y^2) ≤ q^4 := by
  obtain ⟨m,rfl⟩ := dv
  have large : 1 ≤ m^2 := by
    have n : m ≠ 0 := by intro h;rw [h,mul_zero] at nz;contradiction
    rcases (by omega : m ≤ -1 ∨ 1 ≤ m) with h|h <;> nlinarith
  have tt : t^2 > 0 := by positivity
  apply le_of_mul_le_mul_left _ tt
  have cm : 0 ≤ t^2*(X^2+2*Y^2) := by positivity
  nlinarith only [upper,mul_le_mul_of_nonneg_right large cm]

set_option maxHeartbeats 1100000 in
private theorem geometry {X Y a b c d e f m r q : ℤ}
    (norm : a^2+b^2+2*c^2=q^2) (norm' : d^2+e^2+2*f^2=q^2)
    (h : m=a+4*(b*Y+c*X)) (h' : r=d+4*(e*Y+f*X))
    (ev : 2 ∣ c) (ev' : 2 ∣ f)
    (mode : m=0 ∨ (m^2=q^2 ∧ 4 ∣ b ∧ 4 ∣ c))
    (mode' : r=0 ∨ (r^2=q^2 ∧ 4 ∣ e ∧ 4 ∣ f))
    (nz : b*f-e*c ≠ 0) : 64*(X^2+2*Y^2) ≤ q^4 := by
  have ex : 4*(b*f-e*c)*X=(a*e-b*d)+b*r+ -(e*m) := by
    linear_combination e*h-b*h'
  have ey : 4*(b*f-e*c)*Y=(c*d-a*f)+ -(c*r)+f*m := by
    linear_combination c*h'-f*h
  have g := minor norm norm'
  rcases mode with hm|⟨hm,bb,cc⟩ <;> rcases mode' with hr|⟨hr,ee,ff⟩
  · apply closeBound (t:=1) (q:=q) (by decide) nz
    · simpa using dvd_sub (dvd_mul_of_dvd_right ev' b) (dvd_mul_of_dvd_right ev e)
    · rw [ex,ey,hm,hr]
      simpa using g
  · apply closeBound (t:=2) (q:=q) (by decide) nz
    · exact dvd_sub (dvd_mul_of_dvd_right ff b) (dvd_mul_of_dvd_left ee c)
    · rw [ex,ey,hm]
      simpa using weighted g (term norm hr)
  · have m' : (-(e*m))^2+2*(f*m)^2 ≤ q^4 := by simpa using term norm' hm
    apply closeBound (t:=2) (q:=q) (by decide) nz
    · exact dvd_sub (dvd_mul_of_dvd_left bb f) (dvd_mul_of_dvd_right cc e)
    · rw [ex,ey,hr]
      simpa using weighted g m'
  · have m' : (-(e*m))^2+2*(f*m)^2 ≤ 4*q^4 := by
      have small : (-(e*m))^2+2*(f*m)^2 ≤ q^4 := by simpa using term norm' hm
      nlinarith only [small,show 0 ≤ q^4 by positivity]
    apply closeBound (t:=4) (q:=q) (by decide) nz
    · apply dvd_trans (by decide : (2:ℤ)*4 ∣ 4*4)
      exact dvd_sub (mul_dvd_mul bb ff) (mul_dvd_mul ee cc)
    · rw [ex,ey]
      simpa [←mul_assoc] using weighted (weighted g (term norm hr)) m'

end

/- A missing interior representation forces an explicit lower
bound on every prime giving two distinct directions. -/
set_option maxHeartbeats 1300000 in
theorem largeDenominator {n X Y : ℕ}
    (hY : 0 < Y) (repr : n=X^2+2*Y^2)
    (lo : 5 ≤ p) (ex : ¬p ∣ n)
    (r : ZMod p) (nr : r ≠ 0) (hr : r^2+2*(8*(n:ZMod p)+1)=0)
    (bad : ¬ ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n) :
    64*n ≤ p^4 ∧ (X=0 → 4*Y ≤ p) := by
  let x := 1+4*(Y:ℤ)
  let y := 1-4*(Y:ℤ)
  let z := 4*(X:ℤ)
  have norm : x^2+y^2+z^2=2*(8*(n:ℤ)+1) := by
    rw [repr]
    unfold x y z
    push_cast
    ring
  have two := two_ne lo
  have neq : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp ex
  have good : ((8*(n:ℤ)+1:ℤ):ZMod p) ≠ 0 := by
    push_cast
    intro zero
    rw [zero,mul_zero,add_zero] at hr
    exact pow_ne_zero 2 nr hr
  have extra : ((8*(n:ℤ)+1:ℤ):ZMod p) ≠ 1 := by
    push_cast
    intro one
    have nz : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by norm_num];exact pow_ne_zero 3 two
    apply mul_ne_zero nz neq
    linear_combination one
  have xodd : x%2=1 := by unfold x;omega
  have yodd : y%2=1 := by unfold y;omega
  have root : r^2+(x:ZMod p)^2+y^2+z^2=0 := by
    have h := congrArg (fun v : ℤ => (v:ZMod p)) norm
    push_cast at h
    linear_combination hr+h
  obtain ⟨A,B,C,len,ev,edge,nz,t,a,b,c⟩ :=
    edgeRow lo norm xodd yodd nr root good extra bad
  obtain ⟨D,E,F,len',ev',edge',nz',u,d,e,f⟩ :=
    edgeRow lo norm xodd yodd (neg_ne_zero.mpr nr)
      (by rw [neg_sq];exact root) good extra bad
  have sm : (x:ZMod p)+y ≠ 0 := by
    unfold x y
    push_cast
    convert two using 2
    ring
  have det := independent two nr sm nz nz' t u a b c d e f
  have pos : (0:ℤ)<p := by omega
  have odd : (p:ℤ)%2=1 := by have := hp.out.eq_two_or_odd;omega
  obtain ⟨a₁,b₁,c₁,m₁,B₁,C₁,N₁,E₁,D₁,S₁⟩ :=
    normalized (X:=(X:ℤ)) (Y:=(Y:ℤ)) odd len ev edge
  obtain ⟨a₂,b₂,c₂,m₂,B₂,C₂,N₂,E₂,D₂,S₂⟩ :=
    normalized (X:=(X:ℤ)) (Y:=(Y:ℤ)) odd len' ev' edge'
  have ne : b₁*c₂-b₂*c₁ ≠ 0 := by
    intro h
    apply det
    have eq : (A-B)*F-(D-E)*C=0 := by
      rw [B₁,B₂,C₁,C₂]
      linear_combination 4*h
    have cut := congrArg (fun u : ℤ => (u:ZMod p)) eq
    push_cast at cut
    exact cut
  constructor
  · rw [repr]
    exact_mod_cast geometry N₁ N₂ E₁ E₂ D₁ D₂ S₁ S₂ ne
  · intro zero
    have h : 4*(Y:ℤ) ≤ p := by
      rw [zero,Nat.cast_zero] at E₁ E₂
      have yp : (0:ℤ) < Y := by omega
      by_cases e : b₁=0
      · exact axis pos yp N₂ E₂ S₂ (by intro h;apply ne;rw [h,e];ring)
      · exact axis pos yp N₁ E₁ S₁ e
    exact_mod_cast h

end

/- Read the modular sieve. Each large entry stores a prime p, the
inverse of 5005 modulo p, and a p-bit certificate for the classes
of t with n ≡ 5005t. The small entries act directly on n. -/
private theorem promote {p m n : ℕ} (h : m ≡ n [MOD p])
    (ok : m%p ≠ 0 ∧ ∃ s < p, 0 < s ∧ (s^2+2*(8*m+1))%p=0) :
    ¬ p ∣ n ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+2*(8*(n:ZMod p)+1)=0 := by
  obtain ⟨bad,s,hs,pos,e⟩ := ok
  have d : s^2+2*(8*n+1) ≡ 0 [MOD p] :=
    ((((h.symm.mul_left 8).add_right 1).mul_left 2).add_left (s^2)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero e))
  refine ⟨fun k => bad ((show m%p=n%p from h).trans (Nat.mod_eq_zero_of_dvd k)),s,?_,?_⟩
  · exact mt (ZMod.natCast_eq_zero_iff s p).mp (fun k => hs.not_ge (Nat.le_of_dvd pos k))
  · have t := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.modEq_zero_iff_dvd.mp d)
    push_cast at t
    exact t

private theorem testPrefix (a i : ℕ) :
    (((1:ℕ) <<< a)-1).testBit i = decide (i<a) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

private theorem tiled {p seed : ℕ} (small : seed < 1 <<< p)
    (l : List ℕ) (i : ℕ)
    (h : (l.foldl (fun a j => a ||| (a <<< (p*2^j))) seed).testBit i=true) :
    seed.testBit (i%p)=true := by
  induction l using List.reverseRecOn generalizing i with
  | nil =>
    have lt : i < p := by
      by_contra! b
      rw [Nat.shiftLeft_eq,one_mul] at small
      have f := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) b))
      simp only [List.foldl_nil,f] at h
      contradiction
    rwa [Nat.mod_eq_of_lt lt]
  | append_singleton l j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨lt,h⟩
    · exact ih _ h
    have eq : (i-p*2^j)%p=i%p := by
      have m := Nat.add_mul_mod_self_left (i-p*2^j) p (2^j)
      rw [Nat.sub_add_cancel lt] at m
      exact m.symm
    rw [←eq]
    exact ih _ h

private theorem unionBit {α : Type} (l : List α) (seed : ℕ) (f : α → ℕ) (i : ℕ)
    (h : (l.foldl (fun a u => a ||| f u) seed).testBit i=true) :
    seed.testBit i=true ∨ ∃ u ∈ l, (f u).testBit i=true := by
  induction l generalizing seed with
  | nil => exact Or.inl h
  | cons u l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h|⟨v,hv,g⟩
    · rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.imp_right (fun w => ⟨u,List.mem_cons_self,w⟩)
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,g⟩

private theorem align {p i j r k n : ℕ} (pos : 1 < p) (inv : 5005*j%p=1)
    (eq : n=5005*k+r) (idx : i=(r*j%p+k)%p) : 5005*i ≡ n [MOD p] := by
  have h : 5005*j ≡ 1 [MOD p] := by
    exact inv.trans (Nat.mod_eq_of_lt pos).symm
  rw [idx,eq]
  calc
    _ ≡ 5005*(r*j%p+k) [MOD p] := (Nat.mod_modEq _ _).mul_left 5005
    _ ≡ 5005*(r*j+k) [MOD p] := ((Nat.mod_modEq _ _).add_right k).mul_left 5005
    _ = 5005*k+(5005*j)*r := by ring
    _ ≡ 5005*k+1*r [MOD p] := (h.mul_right r).add_left _
    _ = _ := by ring

set_option maxHeartbeats 920000 in
private theorem fromTable (short : List (ℕ × ℕ)) (long : List (ℕ × ℕ × ℕ))
    (sm : ∀ d ∈ short, d.1.Prime ∧ 5 ≤ d.1 ∧ d.1 ≤ 13 ∧ d.1 ∣ 5005 ∧
      ∀ i < d.1, d.2.testBit i=true → i%d.1 ≠ 0 ∧
        ∃ s < d.1, 0 < s ∧ (s^2+2*(8*i+1))%d.1=0)
    (lg : ∀ d ∈ long, d.1.Prime ∧ 5 ≤ d.1 ∧ 5005*d.2.1%d.1=1 ∧
      d.2.2 < 1 <<< d.1 ∧
      ∀ i < d.1, d.2.2.testBit i=true → (5005*i)%d.1 ≠ 0 ∧
        ∃ s < d.1, 0 < s ∧ (s^2+2*(8*(5005*i)+1))%d.1=0)
    (table :
      let W := 1048576
      let K := 16
      let first := fun r : ℕ => short.any (fun d => d.2.testBit (r%d.1))
      let tile := fun p seed : ℕ => (List.range K).foldl
        (fun a j => a ||| (a <<< (p*2^j))) seed
      let bits := fun i : ℕ => ((1:ℕ) <<< i)-1
      let mask := bits W
      let usable := fun r : ℕ => long.foldl (fun a d =>
        let cut := d.1^4/(64*5005)+1
        let row := tile d.1 d.2.2 &&& bits (W+200)
        a ||| ((row >>> (r*d.2.1%d.1)) &&& (mask ^^^ bits cut))) (bits 209)
      ∀ j : ℕ, j < 13 →
        ((List.range 385).all (fun i =>
          let r := i+385*j
          first r || (usable r &&& mask == mask))) = true)
    (n : ℕ) (lo : 1048576 ≤ n) (hi : n < 5248122880) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ n ∧ p^4 < 64*n ∧
      ∃ s : ZMod p, s ≠ 0 ∧ s^2+2*(8*(n:ZMod p)+1)=0 := by
  let r := n%5005
  let k := n/5005
  have eq : n=5005*k+r := (Nat.div_add_mod n 5005).symm
  have l : r < 5005 := Nat.mod_lt _ (by decide)
  have low : 209 ≤ k := by omega
  have high : k < 1048576 := by omega
  have smallBit : (((1:ℕ) <<< 209)-1).testBit k = false := by
    rw [testPrefix,decide_eq_false_iff_not];omega
  have largeBit : (((1:ℕ) <<< 1048576)-1).testBit k = true := by
    rw [testPrefix,decide_eq_true_eq];exact high
  have all := List.all_eq_true.mp (table (r/385) (by omega)) (r%385)
    (List.mem_range.mpr (by omega))
  dsimp only at all
  rw [show r%385+385*(r/385)=r by omega,Bool.or_eq_true] at all
  rcases all with top|bottom
  · obtain ⟨d,mem,hit⟩ := List.any_eq_true.mp top
    obtain ⟨hp,low,up,dv,h⟩ := sm d mem
    have rem : r%d.1 ≡ n [MOD d.1] :=
      (Nat.mod_modEq _ d.1).trans ((Nat.mod_modEq n 5005).of_dvd dv)
    obtain ⟨e,w⟩ := promote rem (h _ (Nat.mod_lt _ hp.pos) hit)
    exact ⟨d.1,hp,low,e,(Nat.pow_le_pow_left up 4).trans_lt (by omega),w⟩
  · have same := congrArg (fun u : ℕ => u.testBit k) (eq_of_beq bottom)
    simp only [Nat.testBit_and,largeBit,Bool.and_true] at same
    let f := fun d : ℕ × ℕ × ℕ =>
      let cut := d.1^4/(64*5005)+1
      let tile := (List.range 16).foldl
        (fun a j => a ||| (a <<< (d.1*2^j))) d.2.2
      let row := tile &&& (((1:ℕ) <<< (1048576+200))-1)
      (row >>> (r*d.2.1%d.1)) &&&
        ((((1:ℕ) <<< 1048576)-1) ^^^ (((1:ℕ) <<< cut)-1))
    have get := unionBit long (((1:ℕ) <<< 209)-1) f k same
    obtain ⟨d,mem,h⟩ := get.resolve_left (by rw [smallBit];decide)
    obtain ⟨hp,p5,inv,sd,checked⟩ := lg d mem
    dsimp only [f] at h
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_xor,largeBit,
      Bool.and_eq_true,Bool.and_eq_true,Bool.true_xor] at h
    have t := tiled sd _ _ h.1.1
    have gate := h.2
    rw [testPrefix] at gate
    have size : d.1^4 < 64*n := by
      have enough : d.1^4/(64*5005)+1 ≤ k := by
        by_contra! g
        rw [decide_eq_true g] at gate
        contradiction
      omega
    have align' := align hp.one_lt inv eq (i:=(r*d.2.1%d.1+k)%d.1) rfl
    obtain ⟨e,w⟩ := promote align' (checked _ (Nat.mod_lt _ hp.pos) t)
    exact ⟨d.1,hp,p5,e,size,w⟩

/- For n = 5005k + r, test k in a million-bit column. Four small
primes remove 4417 of the 5005 columns. Every later bit is gated
by the fourth-power bound for the prime that certifies it. -/
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 16000 in
private theorem verifiedPrimes (n : ℕ) (lo : 1048576 ≤ n) (hi : n < 5248122880) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ n ∧ p^4 < 64*n ∧
      ∃ s : ZMod p, s ≠ 0 ∧ s^2+2*(8*(n:ZMod p)+1)=0 := by
  refine fromTable [(5, 20), (7, 52), (11, 1098), (13, 6832)]
    [(17, 5, 106680),
     (19, 12, 193120),
     (23, 5, 3366410),
     (29, 12, 463572014),
     (31, 20, 1460214648),
     (37, 26, 101070644908),
     (41, 14, 1206966015150),
     (43, 38, 2057675500324),
     (47, 45, 89826913017990),
     (53, 30, 1428018933786238),
     (59, 53, 407742146727052816),
     (61, 41, 1491787094651988288),
     (67, 10, 8311720283049391620),
     (71, 69, 528453977274920208562),
     (73, 57, 7905230642768917056890),
     (79, 48, 511420775988162180412604),
     (83, 10, 4364289122062836541043716),
     (89, 17, 473228443060686279503932850),
     (97, 92, 154448719677384661591951625096),
     (101, 92, 210860961323960322914040922956),
     (103, 76, 764726135730114318421084305234),
     (107, 49, 151678353826214428425596249082546),
     (109, 12, 8639457570697735666882136933808),
     (113, 24, 224705549686594414852727780098700),
     (127, 22, 159243465207053394060924446952870215064),
     (131, 34, 161436649010027618335324529065073468456),
     (137, 122, 24954765676615091823369801216935528406334),
     (139, 1, 283780913115878424692755197681477104422378),
     (149, 127, 218957207976960014644173841121702298325999290),
     (151, 103, 1343582270338887242167057204121669827833901622),
     (157, 33, 10145918498528660958464640035815727568633213234),
     (163, 146, 121051404243404451509911373834408387848473111440),
     (167, 100, 114219142436391212425081069698788984008325824964576)] ?_ ?_ ?_ n lo hi
  · decide +kernel
  · decide +kernel
  · dsimp only
    intro j hj
    interval_cases j <;> decide +kernel

private theorem unpack (l : List ℕ) (f : ℕ → ℕ) (b n : ℕ)
    (h : (l.foldr (fun i a => a ||| (b <<< f i)) 0).testBit n = true) :
    ∃ i ∈ l, ∃ t, b.testBit t = true ∧ n = t + f i := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,u⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,u⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨i,by simp,n-f i,h.2,(Nat.sub_add_cancel h.1).symm⟩

private theorem full_bit {n i : ℕ} (hi : i < n) :
    (((1:ℕ) <<< n)-1).testBit i = true := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/- The short interval requires neither a prime nor a binary norm. -/
theorem initial (n : ℕ) (lo : 2 < n) (hi : n ≤ 1048575) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2+2*y^2+z*(z+1)/2=n := by
  let X := (List.range 200).foldr (fun i m => m ||| ((1:ℕ) <<< (i^2))) 0
  let Y := (List.range 175).foldr (fun i m => m ||| (X <<< (2*(i+1)^2))) 0
  let Z := (List.range 1449).foldr (fun i m => m ||| (Y <<< ((i+1)*(i+2)/2))) 0
  let mask := ((1:ℕ) <<< 1048573)-1
  have cert : (Z >>> 3) &&& mask = mask := by decide +kernel
  have allBits : mask.testBit (n-3) = true := full_bit (by omega)
  have hit := congrArg (fun x : ℕ => x.testBit (n-3)) cert
  rw [Nat.testBit_and,Nat.testBit_shiftRight,allBits,Nat.add_sub_of_le (by omega : 3 ≤ n),
    Bool.and_true] at hit
  obtain ⟨z,_,u,hu,ez⟩ := unpack (List.range 1449) (fun i => (i+1)*(i+2)/2) Y n hit
  obtain ⟨y,_,v,hv,ey⟩ := unpack (List.range 175) (fun i => 2*(i+1)^2) X u hu
  obtain ⟨x,_,w,hw,ex⟩ := unpack (List.range 200) (fun i => i^2) 1 v hv
  have w0 : w = 0 := by
    rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow] at hw
    simpa [eq_comm] using hw
  exact ⟨x,y+1,z+1,by omega,by omega,by simp only [ez,ey,ex,w0,zero_add]⟩

/-- This interval result is unconditional for binary norms having
a representation with nonzero second coordinate. -/
theorem through {n x y : ℕ} (repr : n=x^2+2*y^2) (yp : 0 < y) (hn : 2 < n)
    (hi : n < 5248122880) :
    ∃ a b w : ℕ, 0 < b ∧ 0 < w ∧ a^2+2*b^2+w*(w+1)/2=n := by
  by_cases small : n ≤ 1048575
  · exact initial n hn small
  obtain ⟨p,hp,lo,ex,upper,r,rp,hr⟩ := verifiedPrimes n (by omega) hi
  let : Fact p.Prime := ⟨hp⟩
  by_contra bad
  exact upper.not_ge (largeDenominator yp repr lo ex r rp hr bad).1

/-- On the axis it suffices to find a prime below 4y where
-2(16y²+1) is a nonzero square. -/
def H1 : Prop :=
  ∀ y : ℕ, 5248122880 ≤ 2*y^2 → Odd y → ¬3 ∣ y → (16*y^2+1).Prime →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬p ∣ 2*y^2 ∧ p < 4*y ∧
      ∃ r : ZMod p, r ≠ 0 ∧ r^2+2*(8*((2*y^2:ℕ):ZMod p)+1)=0

/-- Away from the axis the required prime only needs to beat a
fourth-power threshold. Keep the extra hypotheses on the norm. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → Odd y → 3 ∣ x → ¬3 ∣ y →
    (8*x^2+1).Prime → (16*y^2+1).Prime →
    let n := x^2+2*y^2
    5248122880 ≤ n → Squarefree (8*n+1) →
    (∃ s z : ℕ, 0 < s ∧ 0 < z ∧ n = s*s+z*(z+1)/2 ∧
      ∀ q : ℕ, q.Prime → q ∣ s → ¬(q%8=1 ∨ q%8=3)) →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬p ∣ n ∧ p^4 < 64*n ∧
      ∃ r : ZMod p, r ≠ 0 ∧ r^2+2*(8*(n:ZMod p)+1)=0

theorem main : H1 → H2 → OMA.R_oeis_a290342_R2_H2_R1.H2 := by
  intro axisPrime mixedPrime x y lo odd dx dy px py sq extra
  have yp : 0 < y := by obtain ⟨k,hk⟩ := odd;omega
  by_cases small : x^2+2*y^2 < 5248122880
  · exact through rfl yp (by omega) small
  by_contra bad
  rcases px with zero|px
  · subst x
    simp only [show (0:ℕ)^2=0 by decide,zero_add] at small bad
    obtain ⟨p,hp,low,ex,up,r,rp,h⟩ := axisPrime y (by omega) odd dy py
    let : Fact p.Prime := ⟨hp⟩
    have e : 2*y^2=0^2+2*y^2 := by simp
    exact up.not_ge ((largeDenominator yp e low ex r rp h bad).2 rfl)
  · by_cases zero : x=0
    · exact px.ne_one (by rw [zero];norm_num)
    obtain ⟨p,hp,low,ex,up,r,rp,h⟩ :=
      mixedPrime x y (by omega) odd dx dy px py (by omega) sq extra
    let : Fact p.Prime := ⟨hp⟩
    exact up.not_ge (largeDenominator yp rfl low ex r rp h bad).1

end OMA.R_oeis_a290342_R2_H2_R1_H2_R1
