import OMAReductions.R_oeis_a377224_R1_H3_R1_H2_R1
import Mathlib

-- Reduction oeis-a377224.R1.H3.R1.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A377224
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/349940
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d727bce2bce264edbd6c89698217bd965a34169/reductions/oeis-a377224.R1.lean

/-!
# An equivalent one-variable search for the residue class n = 9r + 5

For all nonnegative r, criterion below proves the equivalence of

    20(9r+5)+2 = 25k²+y²+z²

with the existence of s,d,c in the natural numbers such that

    30r+17 = 2s²+3d²c,   s² ≠ 1 mod 5,

and no prime divisor of c is 2 modulo 3. Thus for each admissible
s one need only inspect the factorization of a single remainder.

To derive it, orient the three coordinates to be 1 modulo 3.
Their mean must be even and all their deviations from the mean
are multiples of three. The resulting binary form can always be
written as u²+3v². Conversely a sign choice in the inverse map
ensures a coordinate divisible by 5.

For the finite part I use the stronger condition s² = 4 modulo 5.
The starting point matters since r=2 would violate this restriction.
-/

namespace OMA.R_oeis_a377224_R1_H3_R1_H2_R1_H2_R1

/-- The finite range, using only s with s² congruent to 4 modulo 5. -/
def H1 : Prop :=
  ∀ r : ℕ, 155 ≤ r → r < 270954500 →
    ∃ s u v : ℕ, s^2%5=4 ∧ 2*s^2+3*u^2+9*v^2=30*r+17

/-- The tail as an arithmetic condition on one quadratic remainder.
The square d² absorbs all even powers of primes which are 2 modulo 3. -/
def H2 : Prop :=
  ∀ r : ℕ, 270954500 ≤ r → ∃ s d c : ℕ,
    s^2%5 ≠ 1 ∧ 2*s^2+3*d^2*c=30*r+17 ∧
    ∀ p : ℕ, p.Prime → p ∣ c → p%3 ≠ 2

theorem minus_three {p : ℕ} [hp : Fact p.Prime] (h : p%3=1) :
    ∃ z : ZMod p, z^2+3=0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units];omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u,e⟩ := exists_prime_orderOf_dvd_card 3 h3
  let a : ZMod p := u
  have cub : a^3=1 := by
    have eq : u^3=1 := by rw [←e,pow_orderOf_eq_one]
    simpa [a] using congrArg (fun v : (ZMod p)ˣ => (v:ZMod p)) eq
  have ne : a ≠ 1 := by
    intro k
    have u1 : u=1 := Units.ext k
    have := orderOf_eq_one_iff.mpr u1
    omega
  have zero : a^2+a+1=0 :=
    (mul_eq_zero.mp (show (a-1)*(a^2+a+1)=0 by linear_combination cub)).resolve_left
      (sub_ne_zero.mpr ne)
  exact ⟨2*a+1,by linear_combination 4*zero⟩

-- The two-dimensional pigeonhole argument is the specialization
-- of the box method in my norm-2 reduction.
private theorem small_pair {p : ℕ} [hp : Fact p.Prime] (r : ZMod p) :
    ∃ x y : ℤ, 0 < x^2+3*y^2 ∧ x^2+3*y^2 < 4*p ∧ (x : ZMod p)=r*y := by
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
  let f : B → ZMod p := fun x => (x.1.val : ZMod p) - r*x.2.val
  have sz : Fintype.card (ZMod p) < Fintype.card B := by
    simp only [B,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x,y,ne,H⟩ := Fintype.exists_ne_map_eq_of_card_lt f sz
  let sub := fun i j : Fin (h+1) => (i.val:ℤ)-j.val
  have sq (i j : Fin (h+1)) : sub i j ^2 < (p:ℤ) := by
    have a : -(h:ℤ) ≤ sub i j := by unfold sub;omega
    have b : sub i j ≤ h := by unfold sub;omega
    have c : (h:ℤ)*h < p := by exact_mod_cast small
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  refine ⟨sub x.1 y.1,sub x.2 y.2,?_,?_,?_⟩
  · by_contra! e
    apply ne
    have a : sub x.1 y.1=0 := by
      by_contra ha
      nlinarith [sq_pos_of_ne_zero ha,sq_nonneg (sub x.2 y.2)]
    have b : sub x.2 y.2=0 := by
      by_contra hb
      nlinarith [sq_pos_of_ne_zero hb]
    unfold sub at a b
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · linarith only [sq x.1 y.1,sq x.2 y.2]
  · unfold sub
    push_cast
    dsimp [f] at H
    linear_combination H

private theorem square_residue (z m : ℤ) (h : m=3 ∨ m=4) :
    z^2%m=0 ∨ z^2%m=1 := by
  have e : (z%m)^2%m=z^2%m := (Int.mod_modEq _ _).pow 2
  rw [←e]
  have h0 := Int.emod_nonneg z (by omega : m≠0)
  have h1 := Int.emod_lt_of_pos z (show 0 < m by omega)
  generalize z%m = i at *
  rcases h with rfl|rfl <;> interval_cases i <;> decide

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%3≠2) :
    ∃ x y : ℤ, x^2+3*y^2=p := by
  by_cases e : p=3
  · subst p;exact ⟨0,1,by decide⟩
  have po := hp.odd_of_ne_two (by omega)
  have one : p%3=1 := by
    by_contra n
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := minus_three one
  obtain ⟨a,b,lo,hi,ab⟩ := small_pair r
  have d : (p : ℤ) ∣ a^2+3*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ab]
    linear_combination (b:ZMod p)^2*hr
  obtain ⟨k,hk⟩ := d
  have pos : 0 < (p:ℤ) := by have := hp.pos;omega
  have k0 : 0 < k := pos_of_mul_pos_right (hk ▸ lo) pos.le
  have k4 : k < 4 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [←hk,mul_comm (p:ℤ) 4]
    exact hi
  interval_cases k
  · exact ⟨a,b,by simpa using hk⟩
  · have := Nat.odd_iff.mp po
    have e1 := square_residue a 4 (Or.inr rfl)
    have e2 := square_residue b 4 (Or.inr rfl)
    omega
  · have : a%3=0 := by
      have z : (a%3)^2%3=a^2%3 := (Int.mod_modEq _ _).pow 2
      by_contra h0
      rcases (show a%3=1 ∨ a%3=2 by omega) with h|h <;> rw [h] at z <;> norm_num at z <;> omega
    obtain ⟨c,rfl⟩ := Int.dvd_of_emod_eq_zero this
    refine ⟨b,c,?_⟩
    nlinarith

theorem split_norm (m : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ m → p%3≠2) :
    ∃ x y : ℤ, x^2+3*y^2=m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m=1
    · exact ⟨1,0,by simp [e]⟩
    have pm : 0 < m := by
      by_contra! h0
      exact h 2 Nat.prime_two (by omega) rfl
    obtain ⟨p,hp,q,eq⟩ := Nat.exists_prime_and_dvd e
    have less : q < m := by
      rw [eq] at pm ⊢
      exact lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left pm) hp.one_lt
    obtain ⟨a,b,fa⟩ := prime_norm hp (h p hp ⟨q,eq⟩)
    obtain ⟨c,d,fb⟩ := ih q less fun u hu ud => h u hu (ud.trans (by rw [eq];exact dvd_mul_left _ _))
    refine ⟨a*c-3*b*d,a*d+b*c,?_⟩
    rw [eq,Nat.cast_mul,←fa,←fb]
    ring

/-- For a primitive odd norm, no prime which is 2 modulo 3 can divide it. -/
theorem avoid_inert {u v : ℕ} (cop : u.Coprime v) (odd : Odd (u^2+3*v^2))
    (p : ℕ) (hp : p.Prime) (dvd : p ∣ u^2+3*v^2) : p%3 ≠ 2 := by
  intro bad
  have po := odd.of_dvd_nat dvd
  have gt : 3 < p := by have := Nat.odd_iff.mp po;omega
  have : Fact p.Prime := ⟨hp⟩
  have hn : (u:ZMod p)^2+3*(v:ZMod p)^2=0 := by
    have d := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
    push_cast at d
    exact d
  have vn : (v:ZMod p) ≠ 0 := by
    intro e
    rw [e] at hn
    have u0 : (u:ZMod p)=0 := by simpa using hn
    have one := Nat.eq_one_of_dvd_coprimes cop
      ((ZMod.natCast_eq_zero_iff _ _).mp u0) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    omega
  have t : (2:ZMod p)≠0 := by
    have : ¬ p ∣ 2 := fun e => (Nat.le_of_dvd (by decide) e).not_gt (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  let z : ZMod p := ((u:ZMod p)-v)/(2*v)
  have f : z^2+z+1=0 := by
    dsimp only [z]
    field_simp
    linear_combination hn
  have cub : z^3=1 := by linear_combination (z-1)*f
  have ne : z ≠ 0 := fun e => by simp [e] at cub
  have ff := ZMod.pow_card_sub_one_eq_one ne
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul,cub,one_pow,one_mul] at ff
  have abs : (3:ZMod p)=0 := by rw [ff] at f;linear_combination f
  have dv3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using abs)
  exact (Nat.le_of_dvd (by decide) dv3).not_gt gt

theorem norm_factor {m : ℕ} (h : Odd m) {x y : ℤ} (e : x^2+3*y^2=m) :
    ∃ d c : ℕ, m=d^2*c ∧ ∀ p : ℕ, p.Prime → p ∣ c → p%3≠2 := by
  let a := x.natAbs
  let b := y.natAbs
  have val : a^2+3*b^2=m := by
    apply Int.ofNat_inj.mp
    unfold a b
    push_cast
    simpa only [sq_abs] using e
  let d := a.gcd b
  have pos : 0<d := by
    by_contra! ne
    have g : a.gcd b=0 := by omega
    obtain ⟨aa,bb⟩ := Nat.gcd_eq_zero_iff.mp g
    rw [aa,bb] at val
    have := Nat.odd_iff.mp h
    norm_num at val
    omega
  have cop := Nat.coprime_div_gcd_div_gcd (m:=a) (n:=b) pos
  let u := a/d
  let v := b/d
  have ea : d*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb : d*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have res : m=d^2*(u^2+3*v^2) := by
    rw [←val,show d^2*(u^2+3*v^2)=(d*u)^2+3*(d*v)^2 by ring,ea,eb]
  exact ⟨d,_,res,avoid_inert cop (h.of_dvd_nat (by rw [res];exact dvd_mul_left _ _))⟩

set_option maxHeartbeats 1500000 in
private theorem divisible_coord {s u v : ℤ}
    (hs : s^2%5 ≠ 1) (hm : (2*s^2+3*u^2+9*v^2)%5=2) :
    5 ∣ 2*s+3*(u+v) ∨ 5 ∣ 2*s-3*(u+v) ∨
    5 ∣ 2*s-6*v ∨ 5 ∣ 2*s+6*v ∨
    5 ∣ 2*s-3*(u-v) ∨ 5 ∣ 2*s+3*(u-v) := by
  have tab : ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 5 → ∀ k : ℕ, k < 5 →
      let x := ((i:ℕ) : ℤ)
      let y := ((j:ℕ) : ℤ)
      let z := ((k:ℕ) : ℤ)
      x^2%5≠1 → (2*x^2+3*y^2+9*z^2)%5=2 →
      (5:ℤ) ∣ 2*x+3*(y+z) ∨ 5 ∣ 2*x-3*(y+z) ∨ 5 ∣ 2*x-6*z ∨
      5 ∣ 2*x+6*z ∨ 5 ∣ 2*x-3*(y-z) ∨ 5 ∣ 2*x+3*(y-z) := by
    intro i hi j hj k hk
    dsimp only
    interval_cases i <;> interval_cases j <;> interval_cases k <;> decide +kernel
  have sm (x : ℤ) : (x%5).toNat < 5 := by omega
  have cast (x : ℤ) : ((x%5).toNat:ℤ)=x%5 := by omega
  have sq := (Int.mod_modEq s 5).pow 2
  have all := ((sq.mul_left 2).add (((Int.mod_modEq u 5).pow 2).mul_left 3)).add
    (((Int.mod_modEq v 5).pow 2).mul_left 9)
  have f := tab _ (sm s) _ (sm u) _ (sm v)
  dsimp only at f
  rw [cast,cast,cast] at f
  have g := f (by rw [show (s%5)^2%5=s^2%5 from sq]; exact hs)
    ((show (2*(s%5)^2+3*(u%5)^2+9*(v%5)^2)%5=(2*s^2+3*u^2+9*v^2)%5 from all).trans hm)
  omega

private theorem turn {r : ℕ} {s u v : ℤ} (hs : s^2%5≠1)
    (e : 2*s^2+3*u^2+9*v^2=30*(r:ℤ)+17) :
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(9*(r:ℤ)+5)+2 := by
  have h := divisible_coord (u:=u) (v:=v) hs (by omega)
  rcases h with ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩|⟨k,h⟩|⟨k,h⟩|⟨k,h⟩
  · refine ⟨k,2*s-6*v,2*s-3*(u-v),?_⟩
    linear_combination 6*e - (2*s+3*(u+v)+5*k)*h
  · refine ⟨k,2*s+6*v,2*s+3*(u-v),?_⟩
    linear_combination 6*e - (2*s-3*(u+v)+5*k)*h
  · refine ⟨k,2*s+3*(u+v),2*s-3*(u-v),?_⟩
    linear_combination 6*e - (2*s-6*v+5*k)*h
  · refine ⟨k,2*s-3*(u+v),2*s+3*(u-v),?_⟩
    linear_combination 6*e - (2*s+6*v+5*k)*h
  · refine ⟨k,2*s+3*(u+v),2*s-6*v,?_⟩
    linear_combination 6*e - (2*s-3*(u-v)+5*k)*h
  · refine ⟨k,2*s-3*(u+v),2*s+6*v,?_⟩
    linear_combination 6*e - (2*s+3*(u-v)+5*k)*h

private theorem arithmetic_to_squares {r s d c : ℕ} (hs : s^2%5 ≠ 1)
    (e : 2*s^2+3*d^2*c=30*r+17) (factor : ∀ p : ℕ, p.Prime → p ∣ c → p%3≠2) :
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(9*(r:ℤ)+5)+2 := by
  obtain ⟨u,v,h⟩ := split_norm c factor
  have ns : (s:ℤ)^2%5≠1 := by exact_mod_cast hs
  apply turn (u:=d*u) (v:=d*v) ns
  have cast : 2*(s:ℤ)^2+3*(d:ℤ)^2*(c:ℤ)=30*(r:ℤ)+17 := by exact_mod_cast e
  linear_combination cast+3*(d:ℤ)^2*h

private theorem oriented {r : ℕ} (x y z : ℤ)
    (e : x^2+y^2+z^2=20*(9*(r:ℤ)+5)+2) :
    ∃ a b c : ℤ, (3*a+1)^2=x^2 ∧ (3*b+1)^2=y^2 ∧ (3*c+1)^2=z^2 := by
  have alt (i : ℤ) (h : i^2%3=0) : 3 ∣ i := by
    have z : (i%3)^2%3=i^2%3 := (Int.mod_modEq _ _).pow 2
    by_contra bad
    rcases (show i%3=1 ∨ i%3=2 by omega) with g|g <;> rw [g] at z <;> norm_num at z <;> omega
  have flip (i : ℤ) (h : i^2%3=1) : ∃ t : ℤ, (3*t+1)^2=i^2 := by
    have no : ¬(3:ℤ) ∣ i := by
      intro d
      have := Int.emod_eq_zero_of_dvd (dvd_pow d (by decide : 2≠0))
      omega
    rcases (show 3 ∣ i-1 ∨ 3 ∣ -i-1 by omega) with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨a,by rw [show 3*a+1=i by omega]⟩
    · exact ⟨a,by rw [show 3*a+1= -i by omega,neg_sq]⟩
  have a := square_residue x 3 (Or.inl rfl)
  have b := square_residue y 3 (Or.inl rfl)
  have c := square_residue z 3 (Or.inl rfl)
  have nz : x^2%3≠0 := by
    intro h
    obtain ⟨u,rfl⟩ := alt x h
    obtain ⟨v,rfl⟩ := alt y (by omega)
    obtain ⟨w,rfl⟩ := alt z (by omega)
    ring_nf at e
    omega
  obtain ⟨i,hi⟩ := flip x (by omega)
  obtain ⟨j,hj⟩ := flip y (by omega)
  obtain ⟨k,hk⟩ := flip z (by omega)
  exact ⟨i,j,k,hi,hj,hk⟩

private theorem eisenstein (a b : ℤ) :
    ∃ u v : ℤ, a^2+a*b+b^2=u^2+3*v^2 := by
  rcases (show 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ a+b by omega) with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,h⟩
  · exact ⟨t+b,t,by ring⟩
  · exact ⟨a+t,t,by ring⟩
  · exact ⟨a-t,t,by rw [show b=2*t-a by omega];ring⟩

private theorem right_residue {x y z s : ℤ} (e : (x^2+y^2+z^2)%5=2)
    (m : 5 ∣ x) (hs : x+y+z=6*s) : s^2%5≠1 := by
  have tab : ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 5 →
      ((i:ℤ)^2+(j:ℤ)^2)%5=2 → ((i:ℤ)+j)^2%5≠1 := by decide +kernel
  have sm (v : ℤ) : (v%5).toNat < 5 := by omega
  have cast (v : ℤ) : ((v%5).toNat:ℤ)=v%5 := by omega
  have h := tab _ (sm y) _ (sm z)
  rw [cast,cast] at h
  have xm := Int.emod_eq_zero_of_dvd (dvd_pow m (by decide : 2≠0))
  have rem : (y^2+z^2)%5=2 := by omega
  have f := ((Int.mod_modEq y 5).pow 2).add ((Int.mod_modEq z 5).pow 2)
  have g : y%5+z%5 ≡ s [ZMOD 5] := (Int.mod_modEq y 5).add (Int.mod_modEq z 5) |>.trans
    (show y+z ≡ s [ZMOD 5] from by unfold Int.ModEq;omega)
  rw [← show (y%5+z%5)^2%5=s^2%5 from g.pow 2]
  exact h ((show ((y%5)^2+(z%5)^2)%5=(y^2+z^2)%5 from f).trans rem)

private theorem recover {r : ℕ} {x y z : ℤ}
    (m : 5 ∣ x) (e : x^2+y^2+z^2=20*(9*(r:ℤ)+5)+2) :
    ∃ s u v : ℤ, s^2%5≠1 ∧ 2*s^2+3*u^2+9*v^2=30*(r:ℤ)+17 := by
  obtain ⟨a,b,c,ea,eb,ec⟩ := oriented x y z e
  have norm : (3*a+1)^2+(3*b+1)^2+(3*c+1)^2=20*(9*(r:ℤ)+5)+2 := by
    rwa [ea,eb,ec]
  have sum : 3 ∣ a+b+c := by
    have v := norm
    ring_nf at v
    omega
  obtain ⟨d,hd⟩ := sum
  let h := 3*d+1
  have f : 3*h^2+18*((a-d)^2+(a-d)*(b-d)+(b-d)^2)=20*(9*(r:ℤ)+5)+2 := by
    rw [show c=3*d-a-b by omega] at norm
    unfold h
    linear_combination norm
  have even : 2 ∣ h := by
    have t : (h%2)^2%2=h^2%2 := (Int.mod_modEq _ _).pow 2
    by_contra bad
    rw [show h%2=1 by omega] at t
    norm_num at t
    omega
  obtain ⟨s,hs⟩ := even
  obtain ⟨u,v,hq⟩ := eisenstein (a-d) (b-d)
  refine ⟨s,u,v,?_,?_⟩
  · have mx : (5:ℤ) ∣ 3*a+1 := by
      apply (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (n:=2)
      rw [ea]
      exact dvd_pow m (by decide)
    exact right_residue (x:=3*a+1) (y:=3*b+1) (z:=3*c+1) (by omega) mx
      (by unfold h at hs;omega)
  · rw [hs,hq] at f
    nlinarith

theorem criterion (r : ℕ) :
    (∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(9*(r:ℤ)+5)+2) ↔
    ∃ s d c : ℕ, s^2%5≠1 ∧ 2*s^2+3*d^2*c=30*r+17 ∧
      ∀ p : ℕ, p.Prime → p ∣ c → p%3≠2 := by
  constructor
  · rintro ⟨k,y,z,e⟩
    obtain ⟨s,u,v,hs,h⟩ := recover (r:=r) (x:=5*k) (y:=y) (z:=z) (dvd_mul_right _ _) (by
      linear_combination e)
    let m := u.natAbs^2+3*v.natAbs^2
    have hm : u^2+3*v^2=m := by
      unfold m
      push_cast
      rw [sq_abs,sq_abs]
    have en : 2*s.natAbs^2+3*m=30*r+17 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [sq_abs,←hm]
      linear_combination h
    obtain ⟨d,c,hc,ok⟩ := norm_factor (by rw [Nat.odd_iff];omega) hm
    have eq : (s.natAbs : ℤ)^2%5≠1 := by simpa using hs
    exact ⟨s.natAbs,d,c,by exact_mod_cast eq,by rw [hc] at en; nlinarith,ok⟩
  · rintro ⟨s,d,c,hs,h,pr⟩
    exact arithmetic_to_squares hs h pr

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1_H3_R1_H2_R1.H2 := by
  intro small large n hn h9
  let r := n/9
  have eg : n=9*r+5 := by unfold r;omega
  rw [eg]
  push_cast
  by_cases hr : r < 270954500
  · obtain ⟨s,u,v,res,h⟩ := small r (by omega) hr
    apply turn (s:=s) (u:=u) (v:=v)
    · exact_mod_cast (show s^2%5 ≠ 1 by omega)
    · exact_mod_cast h
  exact (criterion r).mpr (large r (Nat.le_of_not_lt hr))

end OMA.R_oeis_a377224_R1_H3_R1_H2_R1_H2_R1
