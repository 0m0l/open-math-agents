import OMAReductions.R_oeis_a375204_R2
import Mathlib.Data.Nat.Squarefree

/-! Integer rotations for the least coordinate in a sum of three squares.
Credit: @KishanBagaria. The parent coordinate bound is due to @Air-crypto (reduction R2).
The record-value conjecture is due to Chai Wah Wu (OEIS A375204). -/

namespace OMA.R_oeis_a375204_R2_H1_R1
open OMA.S_oeis_a375204

private theorem reflected {n m i j h : ℤ} (repr : n = i^2+j^2+h^2)
    (mn : 0 ≤ m) (mi : m≤ i) (mj : m≤j) (mh : m≤h)
    (bad : n<6*m^2) (dv : (i+j-h)%3=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  wlog ij : i≤j generalizing i j
  · exact this (by linarith [repr]) mj mi (by simpa [add_comm i j] using dv) (by omega)
  have upper (a b c : ℤ) (ab : m≤a) (bb : m≤b) (cc : m≤c) (e : n=a^2+b^2+c^2) : a<2*m := by
    by_contra! contra
    nlinarith [mul_nonneg (show 0≤a-2*m by omega) (show 0≤a+2*m by omega),
      mul_nonneg (show 0≤b-m by omega) (show 0≤b+m by omega),
      mul_nonneg (show 0≤c-m by omega) (show 0≤c+m by omega)]
  have iu := upper i j h mi mj mh repr
  have ju := upper j i h mj mi mh (by linarith [repr])
  have hu := upper h i j mh mi mj (by linarith [repr])
  let t := (i+j-h)/3
  have he : 3*t=i+j-h := by dsimp [t];omega
  have re : n = (i-2*t)^2+(j-2*t)^2+(-h-2*t)^2 := by
    nlinarith [congrArg (fun v : ℤ => v*t) he]
  have lo := least _ _ _ re
  rw [le_abs] at lo
  rcases lo with pos | neg <;> omega

private theorem signs {i j h : ℤ} (e : (i^2+j^2+h^2)%3=2) :
    (i+j-h)%3=0 ∨ (i+h-j)%3=0 ∨ (j+h-i)%3=0 := by
  have mod3 (x : ℤ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rw [Int.add_emod (i^2+j^2) (h^2), Int.add_emod (i^2) (j^2),
    sq i,sq j,sq h,Int.mul_emod i i, Int.mul_emod j j, Int.mul_emod h h] at e
  rcases mod3 i with hi|hi|hi <;> rcases mod3 j with hj|hj|hj <;>
    rcases mod3 h with hh|hh|hh <;> simp [hi,hj,hh] at e <;> omega

theorem small_coordinate (n m a b c : ℤ) (mn : 0 ≤ m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (repr : n=a^2+b^2+c^2) (res : n%3=2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : 6*m^2≤n := by
  by_contra! bad
  rcases signs (repr ▸ res) with h|h|h
  · exact reflected repr mn ma mb mc bad h least
  · exact reflected (by linarith [repr] : n=a^2+c^2+b^2) mn ma mc mb bad h least
  · exact reflected (by linarith [repr] : n=b^2+c^2+a^2) mn mb mc ma bad h least

private theorem rotate_five {n m a b c : ℤ} (mn : 0 ≤ m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (e : n=a^2+b^2+c^2) (bad : n<6*m^2) (hv : (3*a-4*b)%5=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  have upper (u v w : ℤ) (hu : m≤u) (hv : m≤v) (hw : m≤w) (he : n=u^2+v^2+w^2) : u<2*m := by
    by_contra! contra
    nlinarith [mul_nonneg (show 0≤u-2*m by omega) (show 0≤u+2*m by omega),
      mul_nonneg (show 0≤v-m by omega) (show 0≤v+m by omega),
      mul_nonneg (show 0≤w-m by omega) (show 0≤w+m by omega)]
  have au := upper a b c ma mb mc e
  have bu := upper b a c mb ma mc (by linarith only [e])
  let x := (3*a-4*b)/5
  let y := (4*a+3*b)/5
  have hx : 5*x=3*a-4*b := by dsimp [x];omega
  have hy : 5*y=4*a+3*b := by dsimp [y];omega
  have ex := congrArg (fun x : ℤ => x^2) hx
  have ey := congrArg (fun x : ℤ => x^2) hy
  have bound := least x y c (by nlinarith only [e,ex,ey])
  rw [le_abs] at bound
  rcases bound with h|h <;> omega

private theorem residue_five (a b c : ZMod 5)
    (h₂ : a^2+b^2+c^2 ≠ 2) (h₃ : a^2+b^2+c^2 ≠ 3) :
    3*a-4*b=0 ∨ 3*b-4*a=0 ∨ 3*b-4*c=0 ∨ 3*c-4*b=0 ∨ 3*c-4*a=0 ∨ 3*a-4*c=0 := by
  revert h₂ h₃ a b c
  decide

theorem small_coordinate_five (n m a b c : ℤ) (mn : 0 ≤ m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (e : n=a^2+b^2+c^2) (h₂ : n%5≠2) (h₃ : n%5≠3)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : 6*m^2≤n := by
  have cast_ne (r : ℤ) (small : 0 ≤ r) (big : r < 5) (ne : n%5≠r) : (n:ZMod 5) ≠ (r:ZMod 5) := by
    intro eq
    have hm := (ZMod.intCast_eq_intCast_iff n r 5).mp eq
    apply ne
    change n%5=r%5 at hm
    exact hm.trans (Int.emod_eq_of_lt small big)
  have e' : (n:ZMod 5)=(a:ZMod 5)^2+(b:ZMod 5)^2+(c:ZMod 5)^2 := by rw [e]; push_cast; rfl
  have h2 : (n:ZMod 5)≠2 := by simpa using cast_ne 2 (by decide) (by decide) h₂
  have h3 : (n:ZMod 5)≠3 := by simpa using cast_ne 3 (by decide) (by decide) h₃
  rw [e'] at h2 h3
  have lift (x y : ℤ) (h : 3*(x:ZMod 5)-4*(y:ZMod 5)=0) : (3*x-4*y)%5=0 := by
    have hh : ((3*x-4*y : ℤ):ZMod 5)=(0:ℤ) := by simpa using h
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hh
  by_contra! bad
  rcases residue_five _ _ _ h2 h3 with t|t|t|t|t|t
  · exact rotate_five mn ma mb mc e bad (lift _ _ t) least
  · exact rotate_five mn mb ma mc (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mb mc ma (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mc mb ma (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mc ma mb (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn ma mc mb (by linarith only [e]) bad (lift _ _ t) least

theorem congruence_bound (n : ℕ) (hn : n%3=2 ∨ (n%5≠2 ∧ n%5≠3)) : 6*(a n).toNat^2≤n := by
  classical
  unfold a
  split
  next h =>
    let m := Nat.find h
    obtain ⟨y,z,e⟩ := Nat.find_spec h
    have minimal (v w t : ℤ) (eqn : (n:ℤ)=v^2+w^2+t^2) : (m:ℤ)≤|v| := by
      have ev : (n:ℤ)=(v.natAbs:ℤ)^2+w^2+t^2 := by simpa [Int.natCast_natAbs] using eqn
      have small : m ≤ v.natAbs := Nat.find_min' h ⟨w,t,ev⟩
      simpa [Int.natCast_natAbs] using (show (m:ℤ)≤(v.natAbs:ℤ) by exact_mod_cast small)
    have ey : (m:ℤ)≤|y| := minimal y (Nat.find h : ℤ) z (by linarith only [e])
    have ez : (m:ℤ)≤|z| := minimal z y (Nat.find h : ℤ) (by linarith only [e])
    have ei : (n:ℤ)=(m:ℤ)^2+|y|^2+|z|^2 := by simpa [m] using e
    have bound : 6*(m:ℤ)^2≤(n:ℤ) := by
      rcases hn with three|⟨five,two⟩
      · exact small_coordinate _ _ _ _ _ (by positivity) le_rfl ey ez ei (by exact_mod_cast three) minimal
      · exact small_coordinate_five _ _ _ _ _ (by positivity) le_rfl ey ez ei (by exact_mod_cast five) (by exact_mod_cast two) minimal
    simpa [m] using (show 6*m^2≤n by exact_mod_cast bound)
  next _ => simp



private theorem square_mod_three (x : ℤ) :
    x^2%3 = if x%3=0 then 0 else 1 := by
  rw [sq,Int.mul_emod]
  have mod3 : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases mod3 with hv|hv|hv <;> simp [hv]

private theorem sign_one (x : ℤ) (hx : x%3≠0) : ∃ a : ℤ, a%3=1 ∧ a^2=x^2 := by
  by_cases h : x%3=1
  · exact ⟨x,h,rfl⟩
  · exact ⟨-x,by omega,by ring⟩

theorem descend_three (n a b c : ℤ) (e : 9*n=a^2+b^2+c^2) :
    ∃ x y z : ℤ, n=x^2+y^2+z^2 := by
  have en : (a^2+b^2+c^2)%3=0 := by rw [←e];omega
  rw [Int.add_emod (a^2+b^2) (c^2),Int.add_emod (a^2) (b^2),
    square_mod_three a,square_mod_three b,square_mod_three c] at en
  have cm : (a%3=0 ∧ b%3=0 ∧ c%3=0) ∨ (a%3≠0 ∧ b%3≠0 ∧ c%3≠0) := by
    split_ifs at en <;> simp_all
  have shrink (u v w : ℤ) (hu : u%3=0) (hv : v%3=0) (hw : w%3=0)
      (eqn : 9*n=u^2+v^2+w^2) : ∃ x y z : ℤ, n=x^2+y^2+z^2 := by
    refine ⟨u/3,v/3,w/3,?_⟩
    have qu : 3*(u/3)=u := by omega
    have qv : 3*(v/3)=v := by omega
    have qw : 3*(w/3)=w := by omega
    nlinarith only [eqn,congrArg (fun k : ℤ => k^2) qu,
      congrArg (fun k : ℤ => k^2) qv,congrArg (fun k : ℤ => k^2) qw]
  rcases cm with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact shrink a b c ha hb hc e
  obtain ⟨x,hx,ax⟩ := sign_one a ha
  obtain ⟨y,hy,by'⟩ := sign_one b hb
  obtain ⟨z,hz,cz⟩ := sign_one c hc
  rw [←ax,←by',←cz] at e
  let u := x/3; let v := y/3; let w := z/3
  have rx : 3*u+1=x := by dsimp [u];omega
  have ry : 3*v+1=y := by dsimp [v];omega
  have rz : 3*w+1=z := by dsimp [w];omega
  have expand : 9*n=9*(u^2+v^2+w^2)+6*(u+v+w)+3 := by rw [e,←rx,←ry,←rz];ring
  let t := 1+u+v+w
  have divt : t%3=2 := by dsimp [t];omega
  have et : 3*t=x+y+z := by dsimp [t];omega
  refine shrink (x-2*t) (y-2*t) (z-2*t) (by omega) (by omega) (by omega) ?_
  nlinarith only [e,congrArg (fun k : ℤ => k*t) et]



theorem nine_coordinate (n : ℕ) : (a (9*n)).toNat ≤ 3*(a n).toNat := by
  classical
  by_cases ex : ∃ x : ℕ, ∃ y z : ℤ, ((9*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2
  · obtain ⟨i,j,k,ijk⟩ := ex
    obtain ⟨x,y,z,xyz⟩ := descend_three n i j k (by exact_mod_cast ijk)
    have repr : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨x.natAbs,y,z,by simpa [Int.natCast_natAbs] using xyz⟩
    have amin : a n= Nat.find repr := by simp only [a,dif_pos repr]
    obtain ⟨v,w,e⟩ := Nat.find_spec repr
    have big : ((9*n:ℕ):ℤ)=((3*Nat.find repr:ℕ):ℤ)^2+(3*v)^2+(3*w)^2 := by
      push_cast
      nlinarith only [e]
    have ex' : ∃ x : ℕ, ∃ y z : ℤ, ((9*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨_,_,_,big⟩
    have cap : Nat.find ex' ≤ 3*Nat.find repr := Nat.find_min' ex' ⟨_,_,big⟩
    rw [amin,show a (9*n) = _ from dif_pos ex']
    simpa only [Int.toNat_natCast] using cap
  · rw [a,dif_neg ex];simp

theorem nine_propagation (n : ℕ) (hh : 6*(a n).toNat^2 ≤ n) :
    6*(a (9*n)).toNat^2 ≤ 9*n := by
  have cmp := Nat.pow_le_pow_left (nine_coordinate n) 2
  nlinarith only [cmp,hh]

theorem nine_powers (n j : ℕ) (good : n%3=2 ∨ (n%5≠2 ∧ n%5≠3)) :
    6*(a (9^j*n)).toNat^2 ≤ 9^j*n := by
  induction j with
  | zero => simpa using congruence_bound n good
  | succ j ih =>
    have eqn : 9^(j+1)*n=9*(9^j*n) := by ring
    rw [eqn]
    exact nine_propagation _ ih

private theorem seven_mod_eight (n : ℕ) (h : n%8=7) : (a n).toNat=0 := by
  classical
  have no8 : ∀ x y z : ZMod 8, x^2+y^2+z^2≠7 := by decide
  have no : ¬∃ x : ℕ, ∃ y z : ℤ, (n:ℤ)=(x:ℤ)^2+y^2+z^2 := by
    rintro ⟨x,y,z,eq⟩
    have eq' := congrArg (Int.cast (R:=ZMod 8)) eq
    have k : (n:ZMod 8)=7 := by
      have h7 : n≡7 [MOD 8] := h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h7
    push_cast at eq'
    exact no8 _ _ _ (eq'.symm.trans k)
  rw [a,dif_neg no];rfl

private theorem witnessed (n x y z : ℕ) (s : n=x^2+y^2+z^2) (good : 6*x^2≤n) :
    6*(a n).toNat^2≤n := by
  classical
  have e : (n:ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 := by exact_mod_cast s
  have ex : ∃ x' : ℕ, ∃ v w : ℤ, (n:ℤ)=(x':ℤ)^2+v^2+w^2 := ⟨_,_,_,e⟩
  have b := Nat.find_min' ex (show ∃ v w : ℤ, (n:ℤ)=(x:ℤ)^2+v^2+w^2 from ⟨_,_,e⟩)
  rw [a,dif_pos ex]
  simpa only [Int.toNat_natCast] using (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2)).trans good

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_nine (k : ℕ) (lo : 84≤k) (hi : k≤753) (div4 : ¬4∣k)
    (five : k%5=2 ∨ k%5=3) : 6*(a (9*k)).toNat^2≤9*k := by
  by_cases seven : k%8=7
  · rw [seven_mod_eight _ (by omega)];simp
  let ws : Array (ℕ × ℕ × ℕ) := #[(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,7,28),(0,0,0),(0,0,0),(0,0,0),(0,12,27),(0,21,21),(0,0,0),(0,0,0),(0,0,0),(2,17,25),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,24),(0,0,0),(0,0,0),(0,0,0),(0,18,27),(1,10,31),(0,0,0),(0,0,0),(0,0,0),(0,3,33),(3,3,33),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,13,32),(0,0,0),(0,0,0),(0,0,0),(0,12,33),(1,4,35),(0,0,0),(0,0,0),(0,0,0),(1,11,34),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,36),(0,0,0),(0,0,0),(0,0,0),(0,18,33),(1,14,35),(0,0,0),(0,0,0),(0,0,0),(0,27,27),(1,25,29),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,39),(0,0,0),(0,0,0),(0,0,0),(5,28,28),(0,9,39),(0,0,0),(0,0,0),(0,0,0),(1,26,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,36),(0,0,0),(0,0,0),(0,0,0),(0,3,42),(1,10,41),(0,0,0),(0,0,0),(0,0,0),(0,27,33),(3,27,33),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,8,43),(0,0,0),(0,0,0),(0,0,0),(1,4,44),(0,21,39),(0,0,0),(0,0,0),(0,0,0),(1,29,34),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,39),(0,0,0),(0,0,0),(0,0,0),(1,4,46),(1,5,46),(0,0,0),(0,0,0),(0,0,0),(0,33,33),(1,31,35),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,26,40),(0,0,0),(0,0,0),(0,0,0),(0,3,48),(3,3,48),(0,0,0),(0,0,0),(0,0,0),(1,26,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,12,48),(0,0,0),(0,0,0),(0,0,0),(0,27,42),(1,1,50),(0,0,0),(0,0,0),(0,0,0),(3,15,48),(5,11,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,51),(0,0,0),(0,0,0),(0,0,0),(2,13,50),(0,9,51),(0,0,0),(0,0,0),(0,0,0),(5,22,47),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,39),(0,0,0),(0,0,0),(0,0,0),(0,33,42),(1,19,50),(0,0,0),(0,0,0),(0,0,0),(1,31,44),(1,35,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,54),(0,0,0),(0,0,0),(0,0,0),(0,27,48),(0,21,51),(0,0,0),(0,0,0),(0,0,0),(1,26,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,33,45),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,51),(0,0,0),(0,0,0),(0,0,0),(2,20,53),(1,14,55),(0,0,0),(0,0,0),(0,0,0),(0,3,57),(3,3,57),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,54),(0,0,0),(0,0,0),(0,0,0),(0,12,57),(3,12,57),(0,0,0),(0,0,0),(0,0,0),(2,25,53),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,20,56),(0,0,0),(0,0,0),(0,0,0),(0,18,57),(1,10,59),(0,0,0),(0,0,0),(0,0,0),(1,41,44),(1,35,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,40,46),(0,0,0),(0,0,0),(0,0,0),(3,12,60),(1,25,56),(0,0,0),(0,0,0),(0,0,0),(1,41,46),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,11,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,51),(0,0,0),(0,0,0),(0,0,0),(2,35,52),(5,14,61),(0,0,0),(0,0,0),(0,0,0),(0,3,63),(1,31,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,37,52),(0,0,0),(0,0,0),(0,0,0),(0,12,63),(0,39,51),(0,0,0),(0,0,0),(0,0,0),(1,26,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,15,63),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,38,53),(0,0,0),(0,0,0),(0,0,0),(0,18,63),(3,18,63),(0,0,0),(0,0,0),(0,0,0),(0,33,57),(1,11,65),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,66),(0,0,0),(0,0,0),(0,0,0),(2,25,62),(1,16,65),(0,0,0),(0,0,0),(0,0,0),(1,46,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,29,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,46,50),(0,0,0),(0,0,0),(0,0,0),(2,5,68),(2,13,67),(0,0,0),(0,0,0),(0,0,0),(0,27,63),(1,35,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,69),(0,0,0),(0,0,0),(0,0,0),(4,41,56),(0,9,69),(0,0,0),(0,0,0),(0,0,0),(1,34,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(7,43,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,22,67),(0,0,0),(0,0,0),(0,0,0),(0,42,57),(1,11,70),(0,0,0),(0,0,0),(0,0,0),(0,33,63),(1,5,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,16,70),(0,0,0),(0,0,0),(0,0,0),(0,3,72),(0,21,69),(0,0,0),(0,0,0),(0,0,0),(1,14,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,45,57),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,69),(0,0,0),(0,0,0),(0,0,0),(3,42,60),(1,34,65),(0,0,0),(0,0,0),(0,0,0),(1,44,59),(1,49,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,51,54),(0,0,0),(0,0,0),(0,0,0),(0,48,57),(3,48,57),(0,0,0),(0,0,0),(0,0,0),(1,11,74),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,3,75),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,40,64),(0,0,0),(0,0,0),(0,0,0),(0,42,63),(1,29,70),(0,0,0),(0,0,0),(0,0,0),(1,1,76),(9,9,75),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,39,66),(0,0,0),(0,0,0),(0,0,0),(0,27,72),(3,27,72),(0,0,0),(0,0,0),(0,0,0),(2,5,77),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,31,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,69),(0,0,0),(0,0,0),(0,0,0),(0,3,78),(1,25,74),(0,0,0),(0,0,0),(0,0,0),(1,19,76),(5,49,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,12,78),(0,0,0),(0,0,0),(0,0,0),(0,33,72),(0,39,69),(0,0,0),(0,0,0),(0,0,0),(1,29,74),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,11,79),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,4,80),(0,0,0),(0,0,0),(0,0,0),(1,26,76),(2,23,77),(0,0,0),(0,0,0),(0,0,0),(0,57,57),(1,55,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,81),(0,0,0),(0,0,0),(0,0,0),(1,34,74),(0,9,81),(0,0,0),(0,0,0),(0,0,0),(5,53,62),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,41,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,7,82)]
  have check : ∀ t : Fin 754, 84 ≤ t.val → ¬4∣t.val → (t.val%5=2 ∨ t.val%5=3) → t.val%8≠7 →
      let v := ws[t.val]?.getD (0,0,0)
      9*t.val=v.1^2+v.2.1^2+v.2.2^2 ∧ 6*v.1^2≤9*t.val := by decide
  have h := check ⟨k,by omega⟩ lo div4 five seven
  exact witnessed _ _ _ _ h.1 h.2


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem residue_seven (a b c : ZMod 7)
    (h : a^2+b^2+c^2=3 ∨ a^2+b^2+c^2=5 ∨ a^2+b^2+c^2=6) :
    (a=b ∧ b=c) ∨
    6*a-3*b-2*c=0 ∨ 6*a-3*c-2*b=0 ∨ 6*b-3*a-2*c=0 ∨
    6*b-3*c-2*a=0 ∨ 6*c-3*a-2*b=0 ∨ 6*c-3*b-2*a=0 := by
  revert h a b c
  decide

theorem window {n m : ℤ} (hm : 0 ≤ m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    {a b c : ℤ} (ha : 0≤a) (e : n=a^2+b^2+c^2) : m≤a ∧ a<2*m := by
  have ma : m≤a := by simpa [abs_of_nonneg ha] using least a b c e
  have mb : m≤|b| := least b a c (by linarith only [e])
  have mc : m≤|c| := least c a b (by linarith only [e])
  refine ⟨ma,?_⟩
  by_contra! hi
  have bb := mul_nonneg (show 0≤|b|-m by omega) (show 0≤|b|+m by omega)
  have cc := mul_nonneg (show 0≤|c|-m by omega) (show 0≤|c|+m by omega)
  have b2 : m^2≤b^2 := by nlinarith only [bb,sq_abs b]
  have c2 : m^2≤c^2 := by nlinarith only [cc,sq_abs c]
  nlinarith only [b2,c2,e,bad,mul_nonneg (show 0≤a-2*m by omega) (show 0≤a+2*m by omega)]

private theorem block {n m a b c : ℤ}
    (ma : m≤a ∧ a<2*m) (mb : m≤b ∧ b<2*m) (mc : m≤c ∧ c<2*m)
    (e : n=a^2+b^2+c^2) (dv : (6*a-3*b-2*c)%7=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  let x := (6*a-3*b-2*c)/7
  let y := (-2*a-6*b+3*c)/7
  let z := (3*a+2*b+6*c)/7
  have hx : 7*x=6*a-3*b-2*c := by dsimp [x];omega
  have hy : 7*y= -2*a-6*b+3*c := by dsimp [y];omega
  have hz : 7*z=3*a+2*b+6*c := by dsimp [z];omega
  have eqn : n=x^2+y^2+z^2 := by
    nlinarith only [e,congrArg (fun k : ℤ => k^2) hx,congrArg (fun k : ℤ => k^2) hy,congrArg (fun k : ℤ => k^2) hz]
  have bound := least x y z eqn
  rw [le_abs] at bound
  rcases bound with pos|neg <;> omega

theorem diagonal_residue {n m : ℤ} (hm : 0 ≤ m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6)
    {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (e : n=a^2+b^2+c^2) : a%7=b%7 ∧ b%7=c%7 := by
  have ma := window hm bad least ha e
  have mb := window hm bad least hb (by linarith only [e] : n=b^2+a^2+c^2)
  have mc := window hm bad least hc (by linarith only [e] : n=c^2+a^2+b^2)
  have red (r : ℤ) (hr : 0≤r) (hu : r<7) (rem : n%7=r) :
      (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=(r:ZMod 7) := by
    have eq : (n:ZMod 7)=(r:ZMod 7) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by change n%7=r%7;rw [rem,Int.emod_eq_of_lt hr hu])
    rw [e] at eq
    simpa using eq
  have local_res : (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=3 ∨
      (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=5 ∨ (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=6 := by
    rcases res with h|h|h
    · exact Or.inl (by simpa using red 3 (by decide) (by decide) h)
    · exact Or.inr (Or.inl (by simpa using red 5 (by decide) (by decide) h))
    · exact Or.inr (Or.inr (by simpa using red 6 (by decide) (by decide) h))
  have lift (v w u : ℤ) (h : 6*(v:ZMod 7)-3*(w:ZMod 7)-2*(u:ZMod 7)=0) :
      (6*v-3*w-2*u)%7=0 := by
    have eq : ((6*v-3*w-2*u:ℤ):ZMod 7)=((0:ℤ):ZMod 7) := by simpa using h
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp eq
  rcases residue_seven _ _ _ local_res with ⟨x,y⟩|t|t|t|t|t|t
  · exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp x,(ZMod.intCast_eq_intCast_iff _ _ _).mp y⟩
  · exact (block ma mb mc e (lift _ _ _ t) least).elim
  · exact (block ma mc mb (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mb ma mc (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mb mc ma (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mc ma mb (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mc mb ma (by linarith only [e]) (lift _ _ _ t) least).elim

private theorem turn_pos {n m a b c : ℤ} (e : n=a^2+b^2+c^2)
    (ma : m≤a ∧ a<2*m) (mb : m≤b ∧ b<2*m) (mc : m≤c ∧ c<2*m)
    (ab : a%7=b%7) (bc : b%7=c%7) :
    ∃ u v w : ℤ, 7*u=6*a+3*b-2*c ∧ 7*v= -2*a+6*b+3*c ∧ 7*w=3*a-2*b+6*c ∧
      0≤u ∧ 0≤v ∧ 0≤w ∧ n=u^2+v^2+w^2 := by
  let u := (6*a+3*b-2*c)/7
  let v := (-2*a+6*b+3*c)/7
  let w := (3*a-2*b+6*c)/7
  have hu : 7*u=6*a+3*b-2*c := by dsimp [u];omega
  have hv : 7*v= -2*a+6*b+3*c := by dsimp [v];omega
  have hw : 7*w=3*a-2*b+6*c := by dsimp [w];omega
  refine ⟨u,v,w,hu,hv,hw,by omega,by omega,by omega,?_⟩
  nlinarith only [e,congrArg (fun k : ℤ => k^2) hu,
    congrArg (fun k : ℤ => k^2) hv,congrArg (fun k : ℤ => k^2) hw]

theorem all_differences {n m : ℤ} (hm : 0 ≤ m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6) (j : ℕ) :
    ∀ a b c : ℤ, 0≤a → 0≤b → 0≤c → n=a^2+b^2+c^2 → (7:ℤ)^j ∣ a-b := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro a b c ha hb hc e
    have ma := window hm bad least ha e
    have mb := window hm bad least hb (by linarith only [e] : n=b^2+a^2+c^2)
    have mc := window hm bad least hc (by linarith only [e] : n=c^2+a^2+b^2)
    obtain ⟨ab,bc⟩ := diagonal_residue hm bad least res ha hb hc e
    obtain ⟨u,v,w,eu,ev,ew,up,vp,wp,en⟩ := turn_pos e ma mb mc ab bc
    obtain ⟨U,V,W,eU,eV,eW,Up,Vp,Wp,eN⟩ :=
      turn_pos (by linarith only [e] : n=a^2+c^2+b^2) ma mc mb (ab.trans bc) bc.symm
    obtain ⟨A,hA⟩ := ih u v w up vp wp en
    obtain ⟨B,hB⟩ := ih U W V Up Wp Vp (by linarith only [eN])
    obtain ⟨C,hC⟩ := ih a b c ha hb hc e
    have eqn : 7*((u-v)+(U-W))=11*(a-b) := by omega
    rw [hA,hB,hC] at eqn
    have mult : (7:ℤ)^j*(7*(A+B)-11*C)=0 := by nlinarith only [eqn]
    have h : 7*(A+B)-11*C=0 := (mul_eq_zero.mp mult).resolve_left (pow_ne_zero _ (by decide))
    refine ⟨C/7,?_⟩
    have d : C=7*(C/7) := by omega
    calc a-b = (7:ℤ)^j*C := hC
         _ = 7^(j+1)*(C/7) := by rw [pow_succ,mul_assoc,←d]

theorem diagonal {n m : ℤ} (hm : 0 ≤ m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6)
    {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (e : n=a^2+b^2+c^2) :
    a=b ∧ b=c := by
  have same (u v w : ℤ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (eqn : n=u^2+v^2+w^2) : u=v := by
    by_contra ne
    let z := (u-v).natAbs
    have div := all_differences hm bad least res z u v w hu hv hw eqn
    have dvd : (7:ℕ)^z ∣ z := by
      simpa [z] using Int.natAbs_dvd_natAbs.mpr div
    have pos : 0<z := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
    have cap := Nat.le_of_dvd pos dvd
    exact ((show z<2^z from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤7) z)).not_ge cap
  exact ⟨same a b c ha hb hc e,same b c a hb hc ha (by linarith only [e])⟩

private theorem norm_with_cross (p : ℕ) (hp : p.Prime) :
    ∃ a b c d : ℕ, 0<a ∧ 0<c ∧ a^2+b^2+c^2+d^2=p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have nonsq (n : ℕ) : n^2≠p := by
    intro eq
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨n,by simpa only [pow_two] using eq.symm⟩
  by_cases ab : 0<a ∧ 0<b
  · exact ⟨a,c,b,d,ab.1,ab.2,by omega⟩
  by_cases ac : 0<a ∧ 0<c
  · exact ⟨a,b,c,d,ac.1,ac.2,h⟩
  by_cases ad : 0<a ∧ 0<d
  · exact ⟨a,b,d,c,ad.1,ad.2,by omega⟩
  by_cases bc : 0<b ∧ 0<c
  · exact ⟨b,a,c,d,bc.1,bc.2,by omega⟩
  by_cases bd : 0<b ∧ 0<d
  · exact ⟨b,a,d,c,bd.1,bd.2,by omega⟩
  by_cases cd : 0<c ∧ 0<d
  · exact ⟨c,a,d,b,cd.1,cd.2,by omega⟩
  exfalso
  rcases Nat.eq_zero_or_pos a with ha|ha
  · rcases Nat.eq_zero_or_pos b with hb|hb
    · rcases Nat.eq_zero_or_pos c with hc|hc
      · exact nonsq d (by simpa [ha,hb,hc] using h)
      · have hd : d=0 := by omega
        exact nonsq c (by simpa [ha,hb,hd] using h)
    · have hc : c=0 := by omega
      have hd : d=0 := by omega
      exact nonsq b (by simpa [ha,hc,hd] using h)
  · have hb : b=0 := by omega
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    exact nonsq a (by simpa [hb,hc,hd] using h)

private theorem rotation (a b c d : ℤ) (e : ℤ) (esq : e^2=1) :
    3*(a^2+b^2+c^2+d^2)^2 =
    (a^2+b^2-c^2-d^2+2*(b*c-a*d)+e*(2*(b*d+a*c)))^2+
    (2*(b*c+a*d)+(a^2-b^2+c^2-d^2)+e*(2*(c*d-a*b)))^2+
    (2*(b*d-a*c)+2*(c*d+a*b)+e*(a^2-b^2-c^2+d^2))^2 := by
  have cases : e=1 ∨ e= -1 := by
    have zero : (e-1)*(e+1)=0 := by nlinarith
    rcases mul_eq_zero.mp zero with h|h <;> omega
  rcases cases with rfl|rfl <;> ring

theorem non_diagonal_prime (p : ℕ) (hp : p.Prime) (odd : 2<p) :
    ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs ≠ p := by
  obtain ⟨a,b,c,d,ha,hc,hn⟩ := norm_with_cross p hp
  have nZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast hn
  let v : ℤ := (a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2+2*((b:ℤ)*c-(a:ℤ)*d)
  let w : ℤ := 2*((b:ℤ)*d+(a:ℤ)*c)
  have pos : 0<w := by
    dsimp [w]
    have ap : (0:ℤ)<a := by exact_mod_cast ha
    have cp : (0:ℤ)<c := by exact_mod_cast hc
    nlinarith [Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg d), mul_pos ap cp]
  have le : w≤p := by dsimp [w];nlinarith [sq_nonneg ((a:ℤ)-c), sq_nonneg ((b:ℤ)-d)]
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have ko : (p:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
  have lt : w<p := by dsimp [w] at le ⊢;omega
  have abs_cases (x : ℤ) (e : x.natAbs=p) : x=p ∨ x= -(p:ℤ) :=
    Int.natAbs_eq_natAbs_iff.mp (show x.natAbs=(p:ℤ).natAbs from e)
  have produce (e : ℤ) (esq : e^2=1) (neq : (v+e*w).natAbs≠p) :
      ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs≠p := by
    obtain id := rotation a b c d e esq
    rw [nZ] at id
    exact ⟨v+e*w,_,_,id,neq⟩
  by_cases eq : (v+w).natAbs=p
  · apply produce (-1) (by decide)
    intro bad
    have hp1 := abs_cases _ eq
    have hm1 := abs_cases _ bad
    omega
  · exact produce 1 (by decide) (by simpa using eq)

theorem short_of_prime_rotation
    (prime_rotation : ∀ p : ℕ, p.Prime → 2<p → ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs≠p)
    (n : ℕ) (lo : 3<n) (nod : ¬4∣n) (hr : n%7=3 ∨ n%7=5 ∨ n%7=6) : 6*(a n).toNat^2≤n := by
  classical
  unfold a
  split
  next h =>
    let m := Nat.find h
    change 6*m^2≤n
    obtain ⟨y,z,e⟩ := Nat.find_spec h
    have minimal (v w t : ℤ) (eqn : (n:ℤ)=v^2+w^2+t^2) : (m:ℤ)≤|v| := by
      have ev : (n:ℤ)=(v.natAbs:ℤ)^2+w^2+t^2 := by simpa [Int.natCast_natAbs] using eqn
      have small : m ≤ v.natAbs := Nat.find_min' h ⟨w,t,ev⟩
      simpa [Int.natCast_natAbs] using (show (m:ℤ)≤(v.natAbs:ℤ) by exact_mod_cast small)
    by_contra! neg
    have bad : (n:ℤ)<6*(m:ℤ)^2 := by exact_mod_cast neg
    have res : (n:ℤ)%7=3 ∨ (n:ℤ)%7=5 ∨ (n:ℤ)%7=6 := by exact_mod_cast hr
    have ei : (n:ℤ)=(m:ℤ)^2+|y|^2+|z|^2 := by simpa [m] using e
    obtain ⟨ay,az⟩ := diagonal (by positivity : 0≤(m:ℤ)) bad minimal res (by positivity) (abs_nonneg y) (abs_nonneg z) ei
    rw [←az,←ay] at ei
    have ni : n=3*m^2 := by exact_mod_cast (show (n:ℤ)=3*(m:ℤ)^2 by linarith only [ei])
    have mlo : 1 < m := by by_contra! small;interval_cases m <;> simp_all
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    change m=p*k at hk
    have pbig : 2<p := by
      have := hp.two_le
      by_contra! small
      have two : p=2 := by omega
      apply nod
      refine ⟨3*k^2,?_⟩
      rw [ni,hk,two];ring
    have kp : 0<k := by
      by_contra! t
      have kz : k=0 := by omega
      rw [kz,Nat.mul_zero] at hk
      omega
    obtain ⟨u,v,w,eu,une⟩ := prime_rotation p hp pbig
    have eqn : (n:ℤ)=|(k:ℤ)*u|^2+|(k:ℤ)*v|^2+|(k:ℤ)*w|^2 := by
      simp only [sq_abs]
      rw [ni,hk]
      push_cast
      nlinarith only [congrArg (fun s : ℤ => (k:ℤ)^2*s) eu]
    obtain ⟨uv,vw⟩ := diagonal (by positivity : 0≤(m:ℤ)) bad minimal res
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) eqn
    have ki : (0:ℤ)<k := by exact_mod_cast kp
    simp only [abs_mul,abs_of_pos ki] at uv vw
    have uv' : |u|=|v| := mul_left_cancel₀ (ne_of_gt ki) uv
    have vw' : |v|=|w| := mul_left_cancel₀ (ne_of_gt ki) vw
    have eu' : 3*(p:ℤ)^2=|u|^2+|v|^2+|w|^2 := by simpa using eu
    rw [←vw',←uv'] at eu'
    apply une
    have val : (u.natAbs:ℤ)=(p:ℤ) := by
      rw [Int.natCast_natAbs]
      nlinarith only [eu',abs_nonneg u,(show (0:ℤ)<p by exact_mod_cast (by omega : 0<p))]
    exact_mod_cast val
  next _ => simp

theorem seven_short (n : ℕ) (lo : 3<n) (nod : ¬4∣n)
    (hr : n%7=3 ∨ n%7=5 ∨ n%7=6) : 6*(a n).toNat^2≤n :=
  short_of_prime_rotation non_diagonal_prime n lo nod hr


end OMA.R_oeis_a375204_R2_H1_R1

/-! Square scaling of the least coordinate in a three-square representation.

The representability descent is the classical Aubry–Davenport–Cassels argument
specialized to the sum of three squares. See Pete L. Clark, *Euclidean quadratic
forms and ADC forms: I*, Theorem 1 (arXiv:1208.0974). The proof below works
directly with integer numerators and positive natural denominators. -/

namespace OMA.ThreeSquareAubry
open OMA.S_oeis_a375204

/-- Round x/d to an integer and retain the centered remainder. -/
private theorem nearest (x d : ℤ) (pos : 0<d) :
    ∃ a r : ℤ, x=d*a+r ∧ -d≤2*r ∧ 2*r≤d := by
  have rem := Int.emod_nonneg x pos.ne'
  have bound := Int.emod_lt_of_pos x pos
  have eq := Int.emod_add_mul_ediv x d
  by_cases h : 2*(x%d)≤d
  · exact ⟨x/d,x%d,by omega,by omega,h⟩
  · refine ⟨x/d+1,x%d-d,?_,by omega,by omega⟩
    rw [mul_add,mul_one];omega

/-- A rational three-square representation of an integer descends to an integral one. -/
theorem descend (n : ℤ) (d : ℕ) (pos : 0<d) (x y z : ℤ)
    (h : (d:ℤ)^2*n=x^2+y^2+z^2) : ∃ a b c : ℤ, n=a^2+b^2+c^2 := by
  induction d using Nat.strong_induction_on generalizing x y z with
  | h d ih =>
    have dp : 0<(d:ℤ) := by exact_mod_cast pos
    obtain ⟨u,r,xr,rl,rh⟩ := nearest x d dp
    obtain ⟨v,s,ys,sl,sh⟩ := nearest y d dp
    obtain ⟨w,t,zt,tl,th⟩ := nearest z d dp
    let U := u^2+v^2+w^2
    let C := u*r+v*s+w*t
    let R := r^2+s^2+t^2
    let e := (d:ℤ)*(n-U)-2*C
    have norm : (d:ℤ)*e=R := by
      rw [xr,ys,zt] at h
      dsimp [e,U,C,R]
      linarith only [h]
    have re : 0≤R := by dsimp [R];positivity
    by_cases rz : R=0
    · have r0 : r=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      have s0 : s=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      have t0 : t=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      rw [xr,ys,zt,r0,s0,t0] at h
      refine ⟨u,v,w,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 dp.ne')
      linear_combination h
    have ep : 0<e := by
      by_contra! zero
      have := mul_nonpos_of_nonneg_of_nonpos dp.le zero
      omega
    have lim (b : ℤ) (lo : -(d:ℤ)≤2*b) (hi : 2*b≤d) : 4*b^2≤(d:ℤ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(d:ℤ)-2*b by omega) (show 0≤(d:ℤ)+2*b by omega)]
    have lim3 : 4*R≤3*(d:ℤ)^2 := by
      dsimp [R]
      linarith only [lim _ rl rh,lim _ sl sh,lim _ tl th]
    have ed : e<d := by
      by_contra! ge
      have lo := mul_le_mul_of_nonneg_left ge dp.le
      nlinarith only [lo,lim3,norm,sq_pos_of_pos dp]
    have ez : (e.toNat:ℤ)=e := Int.toNat_of_nonneg ep.le
    have epN : 0<e.toNat := by omega
    have edN : e.toNat<d := by omega
    apply ih e.toNat edN epN (e*u+(U-n)*r) (e*v+(U-n)*s) (e*w+(U-n)*t)
    rw [ez]
    have expand :
        (e*u+(U-n)*r)^2+(e*v+(U-n)*s)^2+(e*w+(U-n)*t)^2 =
        e^2*U+2*e*(U-n)*C+(U-n)^2*R := by dsimp [U,C,R];ring
    rw [expand,←norm]
    dsimp only [e]
    ring

/-- Multiplying by a positive square gives the scaled-coordinate upper bound.
This uses the OEIS convention of taking the natural part of the integer height. -/
theorem square_coordinate (n t : ℕ) (pos : 0 < t) :
    (a (t^2*n)).toNat ≤ t*(a n).toNat := by
  classical
  by_cases ex : ∃ x : ℕ, ∃ y z : ℤ, ((t^2*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2
  · obtain ⟨i,j,k,ijk⟩ := ex
    obtain ⟨x,y,z,xyz⟩ := descend n t pos i j k (by exact_mod_cast ijk)
    have repr : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨x.natAbs,y,z,by simpa [Int.natCast_natAbs] using xyz⟩
    have amin : a n= Nat.find repr := by simp only [a,dif_pos repr]
    obtain ⟨v,w,e⟩ := Nat.find_spec repr
    have scaled : ((t^2*n:ℕ):ℤ)=((t*Nat.find repr:ℕ):ℤ)^2+(t*v)^2+(t*w)^2 := by
      push_cast
      linear_combination (t:ℤ)^2*e
    have ex' : ∃ x : ℕ, ∃ y z : ℤ, ((t^2*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨_,_,_,scaled⟩
    have cap : Nat.find ex' ≤ t*Nat.find repr := Nat.find_min' ex' ⟨_,_,scaled⟩
    rw [amin,show a (t^2*n) = _ from dif_pos ex']
    simpa only [Int.toNat_natCast] using cap
  · rw [a,dif_neg ex];simp

/-- Every proven short-coordinate inequality propagates to the entire square class. -/
theorem square_propagation (n t : ℕ) (pos : 0 < t) (C : ℕ) (h : C*(a n).toNat^2≤n) :
    C*(a (t^2*n)).toNat^2 ≤ t^2*n := by
  have le := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (square_coordinate n t pos) 2)
  have big := Nat.mul_le_mul_left (t^2) h
  rw [mul_pow] at le
  linarith only [le,big]

end OMA.ThreeSquareAubry

namespace OMA.ThreeSquareAubry
open OMA.S_oeis_a375204

-- Integer witnesses and the elementary obstruction modulo 8, as in the parent reduction.
private theorem seven_mod_eight (n : ℕ) (h : n%8=7) : (a n).toNat=0 := by
  classical
  have no8 : ∀ x y z : ZMod 8, x^2+y^2+z^2≠7 := by decide
  have no : ¬∃ x : ℕ, ∃ y z : ℤ, (n:ℤ)=(x:ℤ)^2+y^2+z^2 := by
    rintro ⟨x,y,z,eq⟩
    have eq' := congrArg (Int.cast (R:=ZMod 8)) eq
    have k : (n:ZMod 8)=7 := by
      have h7 : n≡7 [MOD 8] := h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h7
    push_cast at eq'
    exact no8 _ _ _ (eq'.symm.trans k)
  rw [a,dif_neg no];rfl

private theorem witnessed (n x y z : ℕ) (s : n=x^2+y^2+z^2) (good : 6*x^2≤n) :
    6*(a n).toNat^2≤n := by
  classical
  have e : (n:ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 := by exact_mod_cast s
  have ex : ∃ x' : ℕ, ∃ v w : ℤ, (n:ℤ)=(x':ℤ)^2+v^2+w^2 := ⟨_,_,_,e⟩
  have b := Nat.find_min' ex (show ∃ v w : ℤ, (n:ℤ)=(x:ℤ)^2+v^2+w^2 from ⟨_,_,e⟩)
  rw [a,dif_pos ex]
  simpa only [Int.toNat_natCast] using (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2)).trans good

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked_bound (n : ℕ) (cap : n≤753) (four : ¬4∣n)
    (h : ¬(n=3 ∨ n=22 ∨ n=43 ∨ n=142 ∨ n=427)) : 6*(a n).toNat^2≤n := by
  by_cases seven : n%8=7
  · rw [seven_mod_eight n seven];simp
  let ws : Array (ℕ × ℕ × ℕ) := #[
    (0,0,0),(0,0,1),(0,1,1),(0,0,0),(0,0,2),(0,1,2),(1,1,2),(0,0,0),(0,2,2),(0,0,3),(0,1,3),(1,1,3),
    (0,0,0),(0,2,3),(1,2,3),(0,0,0),(0,0,4),(0,1,4),(0,3,3),(1,3,3),(0,2,4),(1,2,4),(0,0,0),(0,0,0),
    (2,2,4),(0,0,5),(0,1,5),(1,1,5),(0,0,0),(0,2,5),(1,2,5),(0,0,0),(0,4,4),(1,4,4),(0,3,5),(1,3,5),
    (0,0,6),(0,1,6),(1,1,6),(0,0,0),(0,2,6),(0,4,5),(1,4,5),(0,0,0),(2,2,6),(0,3,6),(1,3,6),(0,0,0),
    (0,0,0),(0,0,7),(0,1,7),(1,1,7),(0,4,6),(0,2,7),(1,2,7),(0,0,0),(2,4,6),(2,2,7),(0,3,7),(1,3,7),
    (0,0,0),(0,5,6),(1,5,6),(0,0,0),(0,0,8),(0,1,8),(1,1,8),(3,3,7),(0,2,8),(1,2,8),(3,5,6),(0,0,0),
    (0,6,6),(0,3,8),(0,5,7),(1,5,7),(2,6,6),(2,3,8),(2,5,7),(0,0,0),(0,4,8),(0,0,9),(0,1,9),(1,1,9),
    (2,4,8),(0,2,9),(1,2,9),(0,0,0),(0,0,0),(0,5,8),(0,3,9),(1,3,9),(0,0,0),(2,5,8),(2,3,9),(0,0,0),
    (4,4,8),(0,4,9),(0,7,7),(1,7,7),(0,0,10),(0,1,10),(1,1,10),(0,0,0),(0,2,10),(1,2,10),(0,5,9),(1,5,9),
    (2,2,10),(0,3,10),(1,3,10),(0,0,0),(0,0,0),(0,7,8),(1,7,8),(3,5,9),(0,4,10),(0,6,9),(1,6,9),(0,0,0),
    (2,4,10),(0,0,11),(0,1,11),(1,1,11),(0,0,0),(0,2,11),(1,2,11),(0,0,0),(0,8,8),(1,8,8),(0,3,11),(1,3,11),
    (2,8,8),(4,6,9),(2,3,11),(0,0,0),(0,6,10),(0,4,11),(1,4,11),(3,3,11),(2,6,10),(2,4,11),(0,0,0),(0,0,0),
    (0,0,12),(0,1,12),(0,5,11),(1,5,11),(0,2,12),(0,7,10),(1,7,10),(0,0,0),(2,2,12),(0,3,12),(1,3,12),(3,5,11),
    (0,0,0),(0,6,11),(1,6,11),(0,0,0),(0,4,12),(1,4,12),(0,9,9),(1,9,9),(0,8,10),(1,8,10),(2,9,9),(0,0,0),
    (2,8,10),(0,0,13),(0,1,13),(1,1,13),(0,0,0),(0,2,13),(1,2,13),(0,0,0),(4,4,12),(2,2,13),(0,3,13),(1,3,13),
    (0,6,12),(0,9,10),(1,9,10),(0,0,0),(2,6,12),(0,4,13),(1,4,13),(3,3,13),(0,0,0),(2,4,13),(3,9,10),(0,0,0),
    (0,0,0),(0,7,12),(0,5,13),(1,5,13),(0,0,14),(0,1,14),(1,1,14),(0,0,0),(0,2,14),(1,2,14),(0,9,11),(1,9,11),
    (2,2,14),(0,3,14),(1,3,14),(0,0,0),(0,8,12),(1,8,12),(4,5,13),(3,9,11),(0,4,14),(1,4,14),(3,3,14),(0,0,0),
    (2,4,14),(3,8,12),(0,7,13),(1,7,13),(0,0,0),(0,5,14),(1,5,14),(0,0,0),(4,8,12),(0,0,15),(0,1,15),(1,1,15),
    (4,4,14),(0,2,15),(1,2,15),(0,0,0),(0,6,14),(0,8,13),(0,3,15),(1,3,15),(2,6,14),(2,8,13),(2,3,15),(0,0,0),
    (0,0,0),(0,4,15),(0,11,11),(1,11,11),(0,10,12),(0,7,14),(1,7,14),(0,0,0),(2,10,12),(2,7,14),(0,5,15),(1,5,15),
    (0,0,0),(3,10,12),(2,5,15),(0,0,0),(0,0,16),(0,1,16),(1,1,16),(3,5,15),(0,2,16),(0,6,15),(1,6,15),(0,0,0),
    (2,2,16),(0,3,16),(1,3,16),(5,11,11),(6,6,14),(0,10,13),(1,10,13),(0,0,0),(0,4,16),(1,4,16),(0,7,15),(1,7,15),
    (2,4,16),(0,9,14),(1,9,14),(0,0,0),(6,10,12),(0,5,16),(1,5,16),(3,7,15),(0,0,0),(2,5,16),(3,9,14),(0,0,0),
    (0,12,12),(0,0,17),(0,1,17),(1,1,17),(0,6,16),(0,2,17),(1,2,17),(0,0,0),(0,10,14),(1,10,14),(0,3,17),(1,3,17),
    (2,10,14),(3,6,16),(2,3,17),(0,0,0),(4,12,12),(0,4,17),(0,9,15),(1,9,15),(4,6,16),(2,4,17),(2,9,15),(0,0,0),
    (4,10,14),(0,12,13),(0,5,17),(1,5,17),(0,0,0),(0,11,14),(1,11,14),(0,0,0),(0,8,16),(1,8,16),(3,12,13),(3,5,17),
    (0,0,18),(0,1,18),(1,1,18),(0,0,0),(0,2,18),(1,2,18),(4,5,17),(5,9,15),(2,2,18),(0,3,18),(1,3,18),(0,0,0),
    (4,8,16),(0,9,16),(0,7,17),(1,7,17),(0,4,18),(1,4,18),(2,7,17),(0,0,0),(2,4,18),(5,8,16),(0,11,15),(1,11,15),
    (0,0,0),(0,5,18),(1,5,18),(0,0,0),(0,0,0),(0,8,17),(1,8,17),(3,11,15),(0,10,16),(1,10,16),(3,5,18),(0,0,0),
    (0,6,18),(0,0,19),(0,1,19),(1,1,19),(2,6,18),(0,2,19),(1,2,19),(0,0,0),(0,0,0),(0,12,15),(0,3,19),(1,3,19),
    (4,10,16),(0,7,18),(1,7,18),(0,0,0),(4,6,18),(0,4,19),(1,4,19),(3,3,19),(0,0,0),(2,4,19),(3,7,18),(0,0,0),
    (8,8,16),(4,12,15),(0,5,19),(1,5,19),(0,8,18),(0,10,17),(1,10,17),(0,0,0),(0,14,14),(1,14,14),(0,13,15),(1,13,15),
    (2,14,14),(0,6,19),(1,6,19),(0,0,0),(0,0,20),(0,1,20),(1,1,20),(3,13,15),(0,2,20),(0,9,18),(1,9,18),(0,0,0),
    (2,2,20),(0,3,20),(0,7,19),(1,7,19),(0,0,0),(2,3,20),(2,7,19),(0,0,0),(0,4,20),(1,4,20),(3,3,20),(3,7,19),
    (2,4,20),(0,14,15),(1,14,15),(0,0,0),(0,10,18),(0,5,20),(1,5,20),(0,0,0),(2,10,18),(2,5,20),(3,14,15),(0,0,0),
    (4,4,20),(0,12,17),(1,12,17),(5,7,19),(0,6,20),(1,6,20),(7,10,17),(0,0,0),(2,6,20),(0,0,21),(0,1,21),(1,1,21),
    (0,0,0),(0,2,21),(1,2,21),(0,0,0),(0,0,0),(0,7,20),(0,3,21),(1,3,21),(0,14,16),(1,14,16),(2,3,21),(0,0,0),
    (2,14,16),(0,4,21),(0,13,17),(1,13,17),(6,10,18),(0,10,19),(1,10,19),(0,0,0),(0,8,20),(1,8,20),(0,5,21),(1,5,21),
    (0,12,18),(1,12,18),(2,5,21),(0,0,0),(2,12,18),(3,8,20),(4,13,17),(3,5,21),(0,0,0),(0,6,21),(1,6,21),(0,0,0),
    (4,8,20),(0,9,20),(0,11,19),(1,11,19),(0,0,22),(0,1,22),(1,1,22),(0,0,0),(0,2,22),(1,2,22),(0,7,21),(1,7,21),
    (2,2,22),(0,3,22),(1,3,22),(0,0,0),(0,0,0),(2,3,22),(4,11,19),(3,7,21),(0,4,22),(1,4,22),(3,3,22),(0,0,0),
    (2,4,22),(0,8,21),(1,8,21),(5,11,19),(0,0,0),(0,5,22),(1,5,22),(0,0,0),(0,16,16),(1,16,16),(0,15,17),(1,15,17),
    (2,16,16),(6,9,20),(2,15,17),(0,0,0),(0,6,22),(0,11,20),(0,9,21),(1,9,21),(2,6,22),(2,11,20),(2,9,21),(0,0,0),
    (4,16,16),(0,0,23),(0,1,23),(1,1,23),(8,12,18),(0,2,23),(1,2,23),(0,0,0),(4,6,22),(2,2,23),(0,3,23),(1,3,23),
    (0,0,0),(0,10,21),(1,10,21),(0,0,0),(0,12,20),(0,4,23),(1,4,23),(3,3,23),(0,8,22),(0,15,18),(1,15,18),(0,0,0),
    (2,8,22),(2,15,18),(0,5,23),(1,5,23),(6,6,22),(0,14,19),(1,14,19),(0,0,0),(4,12,20),(2,14,19),(0,11,21),(1,11,21),
    (4,8,22),(0,6,23),(1,6,23),(0,0,0),(0,0,0),(0,13,20),(1,13,20),(3,11,21),(0,0,0),(2,13,20),(3,6,23),(0,0,0),
    (0,0,24),(0,1,24),(0,7,23),(1,7,23),(0,2,24),(1,2,24),(2,7,23),(0,0,0),(0,10,22),(0,3,24),(0,15,19),(1,15,19),
    (2,10,22),(2,3,24),(2,15,19),(0,0,0),(0,4,24),(0,8,23),(1,8,23),(3,15,19),(0,14,20),(1,14,20),(6,11,21),(0,0,0),
    (2,14,20),(0,5,24),(1,5,24),(5,7,23),(0,0,0),(0,11,22),(1,11,22),(0,0,0),(4,4,24),(2,11,22),(0,9,23),(1,9,23),
    (0,6,24),(0,17,18),(1,17,18),(0,0,0),(2,6,24),(0,16,19),(1,16,19),(3,9,23),(6,10,22),(2,16,19),(3,17,18),(0,0,0),
    (0,0,0),(0,0,25),(0,1,25),(1,1,25),(0,12,22),(0,2,25),(1,2,25),(0,0,0),(2,12,22),(2,2,25),(0,3,25),(1,3,25),
    (0,0,0),(0,14,21),(1,14,21),(0,0,0),(0,8,24),(0,4,25),(1,4,25),(3,3,25),(2,8,24),(2,4,25),(3,14,21),(0,0,0),
    (0,18,18),(1,18,18),(0,5,25),(1,5,25),(2,18,18),(0,13,22),(1,13,22),(0,0,0),(0,16,20),(0,9,24),(1,9,24),(3,5,25),
    (2,16,20),(0,6,25),(1,6,25),(0,0,0),(4,18,18),(2,6,25),(0,15,21),(1,15,21),(0,0,0),(4,13,22),(2,15,21),(0,0,0),
    (4,16,20),(0,12,23),(0,7,25),(1,7,25),(0,0,26),(0,1,26),(1,1,26),(0,0,0),(0,2,26),(1,2,26),(3,12,23),(3,7,25),
    (2,2,26),(0,3,26),(1,3,26),(0,0,0),(0,0,0),(0,8,25),(1,8,25),(5,15,21),(0,4,26),(1,4,26),(3,3,26),(0,0,0),
    (2,4,26),(0,11,24),(0,13,23),(1,13,23),(0,0,0),(0,5,26),(1,5,26),(0,0,0),(8,8,24),(2,5,26),(0,9,25),(1,9,25),
    (4,4,26),(0,15,22),(1,15,22),(0,0,0),(0,6,26),(1,6,26),(4,13,23),(3,9,25),(2,6,26),(4,5,26),(3,15,22),(0,0,0),
    (0,12,24),(1,12,24),(0,19,19),(1,19,19),(0,18,20),(0,7,26),(1,7,26),(0,0,0),(2,18,20),(0,0,27),(0,1,27),(1,1,27),
    (0,0,0),(0,2,27),(1,2,27),(0,0,0),(4,12,24),(2,2,27),(0,3,27),(1,3,27),(0,8,26),(1,8,26),(2,3,27),(0,0,0),
    (2,8,26),(0,4,27),(0,11,25),(1,11,25),(6,6,26),(2,4,27),(2,11,25),(0,0,0),(0,0,0),(8,8,25)]
  have all : ∀ i : Fin 754, ¬4∣i.val → i.val%8≠7 →
      ¬(i.val=3 ∨ i.val=22 ∨ i.val=43 ∨ i.val=142 ∨ i.val=427) →
      let v := ws[i.val]?.getD (0,0,0)
      i.val=v.1^2+v.2.1^2+v.2.2^2 ∧ 6*v.1^2 ≤ i.val := by decide +kernel
  have e := all ⟨n,by omega⟩ four seven h
  exact witnessed n _ _ _ e.1 e.2

private theorem checked_height (n k : ℕ) (cap : n<441)
    (rep : ∃ y z : ℤ, (n:ℤ)=(k:ℤ)^2+y^2+z^2)
    (scan : ∀ x : Fin k, ∀ y z : Fin 21, x.val^2+y.val^2+z.val^2≠n) : (a n).toNat=k := by
  classical
  have ex : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ)=(x:ℤ)^2+y^2+z^2 := ⟨k,rep⟩
  rw [a,dif_pos ex,Int.toNat_natCast]
  have hi := Nat.find_min' ex rep
  by_contra ne
  have low : Nat.find ex<k := by omega
  obtain ⟨y,z,e⟩ := Nat.find_spec ex
  have eq : (Nat.find ex)^2+y.natAbs^2+z.natAbs^2=n := by
    have h : ((Nat.find ex:ℕ):ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=(n:ℤ) := by
      simpa only [Int.natCast_natAbs,sq_abs] using e.symm
    exact_mod_cast h
  have lim (q : ℕ) (hq : q^2≤n) : q<21 := by
    by_contra! large
    have v := Nat.pow_le_pow_left large 2
    omega
  exact scan ⟨Nat.find ex,low⟩ ⟨y.natAbs,lim _ (by omega)⟩ ⟨z.natAbs,lim _ (by omega)⟩ eq

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
theorem five_heights : (a 3).toNat=1 ∧ (a 22).toNat=2 ∧ (a 43).toNat=3 ∧
    (a 142).toNat=5 ∧ (a 427).toNat=9 := by
  exact ⟨checked_height 3 1 (by decide) ⟨1,1,by norm_num⟩ (by decide +kernel),
    checked_height 22 2 (by decide) ⟨3,3,by norm_num⟩ (by decide +kernel),
    checked_height 43 3 (by decide) ⟨3,5,by norm_num⟩ (by decide +kernel),
    checked_height 142 5 (by decide) ⟨6,9,by norm_num⟩ (by decide +kernel),
    checked_height 427 9 (by decide) ⟨11,15,by norm_num⟩ (by decide +kernel)⟩

theorem finite_exceptions (n : ℕ) (hn : n≤753) (h4 : ¬4∣n) :
    n<6*(a n).toNat^2 ↔ n=3 ∨ n=22 ∨ n=43 ∨ n=142 ∨ n=427 := by
  constructor
  · intro bad
    by_contra no
    exact bad.not_ge (checked_bound n hn h4 no)
  · obtain ⟨v,w,x,y,z⟩ := five_heights
    rintro (rfl|rfl|rfl|rfl|rfl) <;> simp [v,w,x,y,z]

private theorem extract_kernel (n : ℕ) (np : 0<n) :
    ∃ u t : ℕ, Squarefree u ∧ 0 < t ∧ n=u*t^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sf : Squarefree n
    · exact ⟨n,1,sf,by decide,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p,hp,d,dv⟩ := sf
    have big := hp.two_le
    have dp : 0<d := by
      cases d with
      | zero => simp_all
      | succ d => omega
    have pp : 1<p*p := by nlinarith only [sq_nonneg (p-1:ℤ),big]
    have lt : d<n := by
      rw [dv]
      simpa using Nat.mul_lt_mul_of_pos_right pp dp
    obtain ⟨u,t,su,tp,h⟩ := ih d lt dp
    exact ⟨u,p*t,su,Nat.mul_pos hp.pos tp,by rw [dv,h];ring⟩

theorem kernel_alternatives (n : ℕ) (hn : 753<n) (h4 : ¬4∣n)
    (bad : n<6*(a n).toNat^2)
    (small_axes : ∀ t : ℕ, ¬(n=3*t^2 ∨ n=22*t^2 ∨ n=43*t^2)) :
    (∃ t : ℕ, n=142*t^2 ∨ n=427*t^2) ∨
      ∃ u t : ℕ, Squarefree u ∧ 753<u ∧ 0 < t ∧ n=u*t^2 ∧ u<6*(a u).toNat^2 := by
  obtain ⟨u,t,us,tp,nt⟩ := extract_kernel n (by omega)
  have nr : n=t^2*u := by rw [nt,mul_comm]
  have ubad : u<6*(a u).toNat^2 := by
    by_contra! good
    exact bad.not_ge (nr ▸ square_propagation u t tp 6 good)
  by_cases big : 753<u
  · exact Or.inr ⟨u,t,us,big,tp,nt,ubad⟩
  have u4 : ¬4∣u := by
    intro dv
    exact h4 (nt ▸ dvd_mul_of_dvd_left dv _)
  rcases (finite_exceptions u (by omega) u4).mp ubad with rfl|rfl|rfl|rfl|rfl
  · exact (small_axes t (Or.inl nt)).elim
  · exact (small_axes t (Or.inr (Or.inl nt))).elim
  · exact (small_axes t (Or.inr (Or.inr nt))).elim
  · exact Or.inl ⟨t,Or.inl nt⟩
  · exact Or.inl ⟨t,Or.inr nt⟩

end OMA.ThreeSquareAubry

namespace OMA.R_oeis_a375204_R2_H1_R1
open OMA.S_oeis_a375204

/-- Squarefree inputs in the residue classes left by the four rotation arguments. -/
def H1 : Prop := ∀ n : ℕ, 753<n → Squarefree n →
    (n%15=3 ∨ n%15=7 ∨ n%15=12 ∨ n%15=13) →
    (n%7≠3 ∧ n%7≠5 ∧ n%7≠6) → n%8≠7 →
    (∃ b : ℤ, (n:ℤ) ≡ b*b [ZMOD 23]) → 6*(a n).toNat^2≤n

/-- The small exceptional squarefree cores left by the rotations are 142 and 427.
Scaling reduces each core to prime multipliers, and explicit triples settle the primes through 199. -/
def H2 : Prop := ∀ d p : ℕ, (d=142 ∨ d=427) → p.Prime → 199<p →
    6*(a (d*p^2)).toNat^2≤d*p^2

/-- Exact exceptions in all eleven nonsquare residue classes modulo 23. -/
def H3 : Prop := ∀ n : ℕ, (∀ b : ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]) →
    (n<6*(a n).toNat^2 ↔ ∃ j : ℕ, n=22*4^j ∨ n=43*4^j)

theorem nonsquare_short (classified : H3) (n : ℕ) (big : 753<n) (h4 : ¬4∣n)
    (non : ∀ b : ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]) : 6*(a n).toNat^2≤n := by
  by_contra! bad
  obtain ⟨j,eq⟩ := (classified n non).mp bad
  cases j with
  | zero => simp at eq; omega
  | succ j =>
    apply h4
    rcases eq with rfl|rfl
    · exact ⟨22*4^j, by ring⟩
    · exact ⟨43*4^j, by ring⟩

private theorem small_axes_excluded (classified : H3) (n t : ℕ) (big : 753<n)
    (four : ¬4∣n) (bad : n<6*(a n).toNat^2) :
    ¬(n=3*t^2 ∨ n=22*t^2 ∨ n=43*t^2) := by
  intro e
  obtain ⟨d,hd,eq⟩ : ∃ d : ℕ, (d=3 ∨ d=22 ∨ d=43) ∧ n=d*t^2 := by
    rcases e with e|e|e
    · exact ⟨3,Or.inl rfl,e⟩
    · exact ⟨22,Or.inr (Or.inl rfl),e⟩
    · exact ⟨43,Or.inr (Or.inr rfl),e⟩
  have tp : 0 < t := by cases t <;> simp_all
  apply bad.not_ge
  rcases hd with rfl|hd
  · by_cases dv : 7∣t
    · obtain ⟨k,rfl⟩ := dv
      have kp : 0<k := Nat.pos_of_mul_pos_left tp
      have e : n=k^2*147 := by rw [eq];ring
      rw [e]
      exact OMA.ThreeSquareAubry.square_propagation 147 k kp 6
        (witnessed 147 1 5 11 (by decide) (by decide))
    · have residue : ((t:ZMod 7)^2*3=3 ∨ (t:ZMod 7)^2*3=5 ∨ (t:ZMod 7)^2*3=6) := by
        have table : ∀ u : ZMod 7, u≠0 → u^2*3=3 ∨ u^2*3=5 ∨ u^2*3=6 := by decide
        exact table _ (fun z => dv ((ZMod.natCast_eq_zero_iff _ _).mp z))
      have apply7 (k:ℕ) (hk:k<7) (r : (t:ZMod 7)^2*3=k) : n%7=k := by
        have cast : (n:ZMod 7)=k := by rw [eq];push_cast;simpa only [mul_comm] using r
        have modEq := (ZMod.natCast_eq_natCast_iff n k 7).mp cast
        simpa [Nat.ModEq,Nat.mod_eq_of_lt hk] using modEq
      apply seven_short n (by omega) four
      rcases residue with h|h|h
      · exact Or.inl (apply7 3 (by decide) h)
      · exact Or.inr (Or.inl (apply7 5 (by decide) h))
      · exact Or.inr (Or.inr (apply7 6 (by decide) h))
  · by_cases dv : 23∣t
    · obtain ⟨k,rfl⟩ := dv
      have kp : 0<k := Nat.pos_of_mul_pos_left tp
      have e : n=k^2*(529*d) := by rw [eq];ring
      rw [e]
      apply OMA.ThreeSquareAubry.square_propagation _ k kp 6
      rcases hd with rfl|rfl
      · exact witnessed _ 3 35 102 (by decide) (by decide)
      · exact witnessed _ 3 63 137 (by decide) (by decide)
    · apply nonsquare_short classified n big four
      intro b h
      have nt : (t:ZMod 23)≠0 := fun z => dv ((ZMod.natCast_eq_zero_iff _ _).mp z)
      have table : ∀ u v : ZMod 23, u≠0 → 22*u^2≠v*v ∧ 43*u^2≠v*v := by decide
      have cast := (ZMod.intCast_eq_intCast_iff _ _ 23).mpr h
      rw [eq] at cast
      push_cast at cast
      rcases hd with rfl|rfl
      · exact (table _ (b:ZMod 23) nt).1 (by simpa using cast)
      · exact (table _ (b:ZMod 23) nt).2 (by simpa using cast)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem small_primes (d p : ℕ) (hd : d=142 ∨ d=427) (hp : p.Prime) (odd : 2<p)
    (cap:p≤199) : 6*(a (d*p^2)).toNat^2≤d*p^2 := by
  rcases hd with rfl|rfl
  · let ws : Array (ℕ × ℕ × ℕ) := #[
      (0,0,0),(0,0,0),(0,0,0),(1,11,34),(0,0,0),(2,39,45),(0,0,0),(1,51,66),(0,0,0),(0,0,0),
      (0,0,0),(3,57,118),(0,0,0),(6,99,119),(0,0,0),(0,0,0),(0,0,0),(3,15,202),(0,0,0),(5,129,186),
      (0,0,0),(0,0,0),(0,0,0),(3,47,270),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,42,343),
      (0,0,0),(3,42,367),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(14,159,411),(0,0,0),(0,0,0),
      (0,0,0),(2,183,453),(0,0,0),(1,306,411),(0,0,0),(0,0,0),(0,0,0),(3,262,495),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(3,238,585),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(7,318,627),
      (0,0,0),(3,298,663),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,25,798),(0,0,0),(0,0,0),
      (0,0,0),(5,9,846),(0,0,0),(3,545,678),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(17,387,858),
      (0,0,0),(0,0,0),(0,0,0),(1,126,981),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,149,1050),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,126,1149),(0,0,0),(0,0,0),
      (0,0,0),(3,458,1113),(0,0,0),(3,570,1087),(0,0,0),(0,0,0),(0,0,0),(3,450,1193),(0,0,0),(3,258,1273),
      (0,0,0),(0,0,0),(0,0,0),(2,513,1245),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(5,222,1497),(0,0,0),(0,0,0),
      (0,0,0),(7,243,1542),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,1070,1233),(0,0,0),(6,385,1611),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,1083,1407),
      (0,0,0),(1,270,1779),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,57,1870),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(9,114,1939),(0,0,0),(0,0,0),(0,0,0),(2,855,1797),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(9,46,2061),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,1238,1737),
      (0,0,0),(5,111,2154),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
      (0,0,0),(10,1341,1839),(0,0,0),(3,582,2225),(0,0,0),(0,0,0),(0,0,0),(5,222,2337),(0,0,0),(13,402,2337)]
    have checked : ∀ i : Fin 200, i.val.Prime → 2 < i.val →
        let v := ws[i.val]?.getD (0,0,0)
        142*i.val^2=v.1^2+v.2.1^2+v.2.2^2 ∧ 6*v.1^2 ≤ 142*i.val^2 := by decide +kernel
    have e := checked ⟨p,by omega⟩ hp odd
    exact witnessed _ _ _ _ e.1 e.2
  · let ws : Array (ℕ × ℕ × ℕ) := #[
      (0,0,0),(0,0,0),(0,0,0),(1,11,61),(0,0,0),(1,45,93),(0,0,0),(3,85,117),(0,0,0),(0,0,0),
      (0,0,0),(9,31,225),(0,0,0),(15,163,213),(0,0,0),(0,0,0),(0,0,0),(9,11,351),(0,0,0),(3,237,313),
      (0,0,0),(0,0,0),(0,0,0),(9,309,361),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,303,517),
      (0,0,0),(1,45,639),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,281,711),(0,0,0),(0,0,0),
      (0,0,0),(1,165,831),(0,0,0),(9,561,689),(0,0,0),(0,0,0),(0,0,0),(3,555,797),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(9,421,1011),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,597,1063),
      (0,0,0),(13,93,1257),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,381,1331),(0,0,0),(0,0,0),
      (0,0,0),(9,349,1425),(0,0,0),(15,753,1307),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,603,1517),
      (0,0,0),(0,0,0),(0,0,0),(3,85,1713),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,781,1665),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,75,2003),(0,0,0),(0,0,0),
      (0,0,0),(3,1157,1737),(0,0,0),(15,773,1983),(0,0,0),(0,0,0),(0,0,0),(3,785,2067),(0,0,0),(11,279,2235),
      (0,0,0),(0,0,0),(0,0,0),(1,591,2259),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,349,2601),(0,0,0),(0,0,0),
      (0,0,0),(1,1755,2061),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,1065,2623),(0,0,0),(9,519,2825),
      (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,885,2949),
      (0,0,0),(5,1149,2901),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,2283,2305),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(9,249,3359),(0,0,0),(0,0,0),(0,0,0),(1,261,3441),(0,0,0),(0,0,0),
      (0,0,0),(0,0,0),(0,0,0),(5,237,3567),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,117,3697),
      (0,0,0),(3,1413,3463),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
      (0,0,0),(5,2589,2979),(0,0,0),(1,999,3861),(0,0,0),(0,0,0),(0,0,0),(3,1947,3575),(0,0,0),(9,1415,3861)]
    have checked : ∀ i : Fin 200, i.val.Prime → 2 < i.val →
        let v := ws[i.val]?.getD (0,0,0)
        427*i.val^2=v.1^2+v.2.1^2+v.2.2^2 ∧ 6*v.1^2 ≤ 427*i.val^2 := by decide +kernel
    have e := checked ⟨p,by omega⟩ hp odd
    exact witnessed _ _ _ _ e.1 e.2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375204_R2.H1 := by
  intro squarefree prime classified n big four
  by_contra! bad
  have alts := OMA.ThreeSquareAubry.kernel_alternatives n big four bad
    (fun t => small_axes_excluded classified n t big four bad)
  rcases alts with ⟨t,hd⟩|⟨u,t,sf,ub,tp,eq,bu⟩
  · obtain ⟨d,dx,nt⟩ : ∃ d : ℕ, (d=142 ∨ d=427) ∧ n=d*t^2 := by
      rcases hd with a|a
      · exact ⟨142,Or.inl rfl,a⟩
      · exact ⟨427,Or.inr rfl,a⟩
    have tn : t≠1 := by rintro rfl;simp at nt;omega
    have tp : 0 < t := by cases t <;> simp_all
    let p := t.minFac
    have pp : p.Prime := Nat.minFac_prime tn
    obtain ⟨s,hs⟩ : p∣t := Nat.minFac_dvd t
    have sp : 0 < s := by rw [hs] at tp;exact Nat.pos_of_mul_pos_left tp
    have nt' : n=s^2*(d*p^2) := by rw [nt,hs];ring
    have two : 2<p := by
      have lo := pp.two_le
      by_contra! hi
      have p2 : p=2 := by omega
      exact four ⟨s^2*d,by rw [nt',p2];ring⟩
    have good : 6*(a (d*p^2)).toNat^2≤d*p^2 := by
      by_cases hb : 199<p
      · exact prime d p dx pp hb
      · exact small_primes d p dx pp two (by omega)
    exact bad.not_ge (nt' ▸ OMA.ThreeSquareAubry.square_propagation _ _ sp 6 good)
  · have uf : ¬4∣u := (Nat.squarefree_iff_prime_squarefree.mp sf) 2 (by decide)
    by_cases seven : u%7=3 ∨ u%7=5 ∨ u%7=6
    · exact bu.not_ge (seven_short u (by omega) uf seven)
    by_cases non : ∀ b : ℤ, ¬ (u:ℤ) ≡ b*b [ZMOD 23]
    · exact bu.not_ge (nonsquare_short classified u ub uf non)
    push Not at non
    by_cases c : u%3=2 ∨ u%5≠2 ∧ u%5≠3
    · exact bu.not_ge (congruence_bound u c)
    by_cases eight : u%8=7
    · rw [seven_mod_eight u eight] at bu;simp at bu
    exact bu.not_ge (squarefree u ub sf (by omega) (by omega) eight non)

end OMA.R_oeis_a375204_R2_H1_R1
