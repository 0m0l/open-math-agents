import OMAReductions.R_oeis_a375580_R1_H1_R1

/-!
# A smaller residue-five tail for cube-product partitions

Felix Huber introduced OEIS A375580, and Charles R. Greathouse IV proposed
positivity above 176. @ceejcake formalized the sequence. @Mapika reduced the
problem to two prime classes using work of Zander, David E. Speyer and Will
Jagy. @goldjoshua81-dev split off the primes through 3000.

For primes nonsquare modulo 5, quadratic reciprocity and elementary reduction
give p = 2x² + xy + 2y² with 0 < x and |y| ≤ x. Two changes of variables
supply cube-product partitions outside the two sectors in H2. For primes
square modulo 5, H1 omits every represented by a positive-coefficient form
with cube coefficient product, integral Vieta reflections and outer
coefficients smaller than p. The open residue-five conclusion follows from
the two remaining hypotheses.

@follperson with OpenAI Codex formalized the discriminant -15 argument, the
sector certificates, and the general reflection argument. The descent extends
the symmetric case recorded by @xiaoyuzhao201-ops and uses the classical
Vieta method also present in Jagy's work. The positive definite form reduction
adapts the centering argument in @Mapika's CubeForms.reduced.

https://oeis.org/A375580
https://math.stackexchange.com/questions/158595
https://github.com/lefttosolve2/open-math-agents/pull/52557
https://github.com/lefttosolve2/open-math-agents/pull/136686
-/

namespace CubePartitionQR

/-- A prime in either remaining class splits in the discriminant -15 field
exactly when it is a nonsquare modulo 5. We use the forward construction here. -/
theorem minus_fifteen_root (p : ℕ) (hp : p.Prime) (hc : p%24=5 ∨ p%24=11)
    (h5 : ¬ IsSquare (p : ZMod 5)) : ∃ r : ℤ, (p:ℤ) ∣ r^2+15 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hn : p ≠ 2 := by omega
  have hp3 : (p : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p % 3 = 2 % 3 by omega)
  have h3 : legendreSym 3 p = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [hp3]
    decide
  have hneg : legendreSym p (-3) = -1 := by
    rw [legendreSym.at_neg hn]
    rcases hc with hc | hc
    · have hm : p%4=1 := by omega
      have hr := legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=3) hm (by decide)
      change legendreSym 3 p = legendreSym p 3 at hr
      rw [ZMod.χ₄_nat_one_mod_four hm, one_mul, ← hr, h3]
    · have hm : p%4=3 := by omega
      have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p) (by decide) hm
      change legendreSym p 3 = -legendreSym 3 p at hr
      rw [ZMod.χ₄_nat_three_mod_four hm, hr, h3]
      decide
  have hf : legendreSym p 5 = -1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) hn).trans
      ((legendreSym.eq_neg_one_iff' 5).mpr h5)
  have hh : legendreSym p (-15) = 1 := by
    rw [show (-15:ℤ)=(-3)*5 by decide, legendreSym.mul, hneg, hf]
    decide
  have sq : IsSquare (-15 : ZMod p) := by
    by_contra h
    have hbad : legendreSym p (-15) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using h)
    omega
  obtain ⟨r,hr⟩ := sq
  refine ⟨r.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination -hr
end CubePartitionQR

/-! Elementary discriminant -60 reduction. The shear/centering/minimal-leading-
coefficient method follows the credited CubeForms reduction in A375580.R1;
this positive-definite specialization and small-class elimination are new here. -/
namespace Minus15Clean

lemma shear {p a z c : ℤ} (h : (a*c=z^2+15 ∧ ∃ x y : ℤ, p=a*x^2+2*z*x*y+c*y^2)) (t : ℤ) :
    (a*(c+2*z*t+a*t^2)=(z+a*t)^2+15 ∧ ∃ x y : ℤ, p=a*x^2+2*(z+a*t)*x*y+(c+2*z*t+a*t^2)*y^2) := by
  obtain ⟨hd,x,y,hr⟩ := h
  constructor
  · linear_combination hd
  · refine ⟨x-t*y,y,?_⟩
    linear_combination hr

lemma center (a z : ℤ) (ha : 0<a) : ∃ t : ℤ, 2*|z+a*t|≤a := by
  have hz := Int.emod_add_mul_ediv z a
  have h₀ := Int.emod_nonneg z (ne_of_gt ha)
  have h₁ := Int.emod_lt_of_pos z ha
  by_cases he : 2*(z%a) ≤ a
  · refine ⟨-(z/a), ?_⟩
    rw [show z+a*-(z/a)=z%a by linarith, abs_of_nonneg h₀]
    exact he
  · refine ⟨-(z/a)-1, ?_⟩
    rw [show z+a*(-(z/a)-1)=z%a-a by linarith, abs_of_nonpos (by omega)]
    omega

lemma reduced (p : ℕ) (hp : 0<p) (hroot : ∃r:ℤ,(p:ℤ)∣r^2+15) :
    ∃ a : ℕ, ∃ z c : ℤ, 0<a ∧ a≤4 ∧ 2*|z|≤a ∧ (a:ℤ)≤c ∧ ((a:ℤ)*c=z^2+15 ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*z*x*y+c*y^2) := by
  classical
  let Active (a : ℕ) : Prop := 0<a ∧ ∃ z c : ℤ, ((a:ℤ)*c=z^2+15 ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*z*x*y+c*y^2)
  have ex : ∃ a, Active a := by
    obtain ⟨r,c,hc⟩ := hroot
    exact ⟨p,hp,r,c,hc.symm,1,0,by ring⟩
  let a := Nat.find ex
  obtain ⟨ha,z,c,hr⟩ := (Nat.find_spec ex : Active a)
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  obtain ⟨t,ht⟩ := center a z ha'
  let b := z+(a:ℤ)*t
  let e := c+2*z*t+(a:ℤ)*t^2
  have hs : ((a:ℤ)*e=b^2+15 ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*b*x*y+e*y^2) := shear hr t
  have he : 0<e := by
    have hh : (0:ℤ)<a*e := by nlinarith [sq_nonneg b,hs.1]
    exact (mul_pos_iff_of_pos_left ha').mp hh
  have hmin : (a:ℤ)≤e := by
    have hh : Active e.toNat := by
      refine ⟨by omega,b,a,?_⟩
      rw [Int.toNat_of_nonneg he.le]
      obtain ⟨hd,x,y,hr⟩ := hs
      exact ⟨by nlinarith, y,x,by linear_combination hr⟩
    have hnat := Nat.find_min' ex hh
    omega
  have hab : a≤4 := by
    have hb : 2*|b|≤(a:ℤ) := ht
    have hprod := mul_nonneg (show 0≤(a:ℤ)-2*|b| by omega)
      (show 0≤(a:ℤ)+2*|b| by positivity)
    have hmul := mul_nonneg ha'.le (sub_nonneg.mpr hmin)
    have hsquare : |b|^2=b^2 := sq_abs b
    have bound : (a:ℤ)≤4 := by nlinarith [hs.1]
    exact_mod_cast bound
  exact ⟨a,b,e,ha,hab,ht,hmin,hs⟩

lemma reduced_cases (a : ℕ) (z c : ℤ) (ha : 0<a) (hb:a≤4)
    (hz:2*|z|≤a) (hd:(a:ℤ)*c=z^2+15) :
    (a=1 ∧ z=0 ∧ c=15) ∨ (a=2 ∧ z= -1 ∧ c=8) ∨
    (a=2 ∧ z=1 ∧ c=8) ∨ (a=3 ∧ z=0 ∧ c=5) ∨
    (a=4 ∧ z= -1 ∧ c=4) ∨ (a=4 ∧ z=1 ∧ c=4) := by
  obtain ⟨hzlo,hzhi⟩ := abs_le.mp (show |z|≤2 by omega)
  interval_cases a <;> interval_cases z <;> norm_num at * <;> omega

lemma normalize {p x y : ℤ} (hp:0<p) (he:p=2*x^2+x*y+2*y^2) :
    ∃ u v : ℤ, p=2*u^2+u*v+2*v^2 ∧ 0<u ∧ |v|≤u := by
  have step (a b : ℤ) (hr:p=2*a^2+a*b+2*b^2) (h:|b|≤|a|) :
      ∃ u v : ℤ, p=2*u^2+u*v+2*v^2 ∧ 0<u ∧ |v|≤u := by
    have ha:a≠0 := by
      intro ha
      have hb:b=0 := by simpa [ha] using h
      simp [ha,hb] at hr
      omega
    by_cases ha':0<a
    · exact ⟨a,b,hr,ha',by simpa [abs_of_pos ha'] using h⟩
    · have han:a<0 := by omega
      refine ⟨-a,-b,?_,by omega,?_⟩
      · linear_combination hr
      · simpa [abs_neg,abs_of_neg han] using h
  rcases le_total |y| |x| with h|h
  · exact step x y he h
  · exact step y x (by linear_combination he) h

theorem represent_of_root (p : ℕ) (hp:p.Prime) (hmod:p%3=2) (hne:p≠2)
    (hroot:∃r:ℤ,(p:ℤ)∣r^2+15) :
    ∃ x y : ℤ, (p:ℤ)=2*x^2+x*y+2*y^2 ∧ 0<x ∧ |y|≤x := by
  have hodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  have even_bad (t : ℤ) (ht:(p:ℤ)=2*t) : False := by
    have hd : 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨t,ht⟩
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  obtain ⟨a,z,c,ha,hb,hz,hc,hd,x,y,hr⟩ := reduced p hp.pos hroot
  have cases := reduced_cases a z c ha hb hz hd
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hm:(p:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p%3=2%3 by omega)
    have hh:=congrArg (Int.castRingHom (ZMod 3)) hr
    norm_num at hh
    have h15 : (15:ZMod 3)=0 := by decide
    rw [hm,h15] at hh
    simp only [zero_mul,add_zero] at hh
    have impossible : ∀ t : ZMod 3, t^2≠2 := by decide
    exact (impossible _ hh.symm).elim
  · exfalso
    apply even_bad (x^2-x*y+4*y^2)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (x^2+x*y+4*y^2)
    norm_num at hr
    linear_combination hr
  · apply normalize (show (0:ℤ)<p by exact_mod_cast hp.pos)
      (x:=x+y) (y:=y-x)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (2*x^2-x*y+2*y^2)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (2*x^2+x*y+2*y^2)
    norm_num at hr
    linear_combination hr

end Minus15Clean

/-! Integral Vieta positivity with arbitrary positive coefficients.
@xiaoyuzhao201-ops recorded the special A=C=1 argument; Jagy's earlier
positive-parameter descents motivated the extension. This proof treats
arbitrary positive A,B,C with A|B and C|B by a minimum mixed-sign pair. -/
namespace VietaPositive

lemma mixed_positive (A B C p : ℤ) (hA : 0<A) (_hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p)
    (noA : ∀ t : ℤ, p≠A*t^2) (noC : ∀ t : ℤ, p≠C*t^2)
    (hrep : ∃ X Y : ℤ, 0<X ∧ 0<Y ∧ p=A*X^2-B*X*Y+C*Y^2) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=A*u^2+B*u*v+C*v^2 := by
  classical
  have ex : ∃ N : ℕ, ∃ X Y : ℤ, 0<X ∧ 0<Y ∧
      p=A*X^2-B*X*Y+C*Y^2 ∧ X.toNat+Y.toNat=N := by
    obtain ⟨X,Y,hX,hY,he⟩ := hrep
    exact ⟨_,X,Y,hX,hY,he,rfl⟩
  obtain ⟨X,Y,hX,hY,he,hsize⟩ := Nat.find_spec ex
  have minimal (U V : ℤ) (hU : 0<U) (hV : 0<V)
      (huv : p=A*U^2-B*U*V+C*V^2) : Nat.find ex ≤ U.toNat+V.toNat :=
    Nat.find_min' ex ⟨U,V,hU,hV,huv,rfl⟩
  by_cases h1 : B*Y < 2*A*X
  · obtain ⟨k,hk⟩ := hAB
    let U := k*Y-X
    have hu : p=A*U^2-B*U*Y+C*Y^2 := by
      calc
        p=A*X^2-B*X*Y+C*Y^2 := he
        _=A*U^2-B*U*Y+C*Y^2 := by dsimp only [U]; rw [hk]; ring
    have hlt : U<X := by
      have hh : A*U<A*X := by dsimp only [U]; rw [hk] at h1; nlinarith
      exact (mul_lt_mul_iff_right₀ hA).mp (by simpa [mul_comm] using hh)
    have hn : U≠0 := by
      intro hz
      exact noC Y (by simpa [hz] using hu)
    by_cases hU : 0<U
    · have hm := minimal U Y hU hY hu
      exfalso
      omega
    · refine ⟨-U,Y,by omega,hY,?_⟩
      convert hu using 1
      ring
  · have h2 : B*X < 2*C*Y := by
      by_contra hh
      have ha : 2*A*X≤B*Y := by omega
      have hc : 2*C*Y≤B*X := by omega
      have hx := mul_le_mul_of_nonneg_right ha hX.le
      have hy := mul_le_mul_of_nonneg_right hc hY.le
      nlinarith
    obtain ⟨k,hk⟩ := hCB
    let V := k*X-Y
    have hv : p=A*X^2-B*X*V+C*V^2 := by
      calc
        p=A*X^2-B*X*Y+C*Y^2 := he
        _=A*X^2-B*X*V+C*V^2 := by dsimp only [V]; rw [hk]; ring
    have hlt : V<Y := by
      have hh : C*V<C*Y := by dsimp only [V]; rw [hk] at h2; nlinarith
      exact (mul_lt_mul_iff_right₀ hC).mp (by simpa [mul_comm] using hh)
    have hn : V≠0 := by
      intro hz
      exact noA X (by simpa [hz] using hv)
    by_cases hV : 0<V
    · have hm := minimal X V hX hV hv
      exfalso
      omega
    · refine ⟨X,-V,hX,by omega,?_⟩
      convert hv using 1
      ring

/-- Every signed representation away from the two axes has a positive one. -/
theorem positive_representation (A B C p : ℤ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p)
    (noA : ∀ t : ℤ, p≠A*t^2) (noC : ∀ t : ℤ, p≠C*t^2)
    (hrep : ∃ x y : ℤ, p=A*x^2+B*x*y+C*y^2) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=A*u^2+B*u*v+C*v^2 := by
  obtain ⟨x,y,he⟩ := hrep
  have hx : x≠0 := by intro h; exact noC y (by simpa [h] using he)
  have hy : y≠0 := by intro h; exact noA x (by simpa [h] using he)
  by_cases hxp : 0<x
  · by_cases hyp : 0<y
    · exact ⟨x,y,hxp,hyp,he⟩
    · apply mixed_positive A B C p hA hB hC hAB hCB hp noA noC
      refine ⟨x,-y,hxp,by omega,?_⟩
      convert he using 1
      ring
  · by_cases hyp : 0<y
    · apply mixed_positive A B C p hA hB hC hAB hCB hp noA noC
      refine ⟨-x,y,by omega,hyp,?_⟩
      convert he using 1
      ring
    · refine ⟨-x,-y,by omega,by omega,?_⟩
      convert he using 1
      ring
end VietaPositive

namespace VietaPositive
open OMA.S_oeis_a375580

/-- Positive integer coefficients with cube product yield an actual cube partition. -/
theorem cube_partition (A B C p d : ℕ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p) (hprod : A*B*C=d^3)
    (noA : ∀ t : ℤ, (p:ℤ)≠(A:ℤ)*t^2)
    (noC : ∀ t : ℤ, (p:ℤ)≠(C:ℤ)*t^2)
    (hrep : ∃ x y : ℤ, (p:ℤ)=(A:ℤ)*x^2+(B:ℤ)*x*y+(C:ℤ)*y^2) :
    0<a p := by
  obtain ⟨u,v,hu,hv,he⟩ := positive_representation (A:ℤ) (B:ℤ) (C:ℤ) (p:ℤ)
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast hC)
    (by exact_mod_cast hAB) (by exact_mod_cast hCB) (by exact_mod_cast hp) noA noC hrep
  have hu' : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hu.le
  have hv' : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hv.le
  have huN : 0<u.toNat := by omega
  have hvN : 0<v.toNat := by omega
  have heN : p=A*u.toNat^2+B*u.toNat*v.toNat+C*v.toNat^2 := by
    rw [←hu',←hv'] at he
    exact_mod_cast he
  apply CubeParts.of_parts (x:=A*u.toNat^2) (y:=B*u.toNat*v.toNat)
    (z:=C*v.toNat^2) (k:=d*u.toNat*v.toNat)
  · positivity
  · positivity
  · positivity
  · exact heN.symm
  · calc
      (A*u.toNat^2)*(B*u.toNat*v.toNat)*(C*v.toNat^2) =
          (A*B*C)*(u.toNat*v.toNat)^3 := by ring
      _ = (d*u.toNat*v.toNat)^3 := by rw [hprod]; ring
end VietaPositive

namespace CubeSectors
open OMA.S_oeis_a375580

/-- Positive parameters in any cube-product coefficient form give cube partitions. -/
lemma positive_form (A B C p d : ℕ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hprod : A*B*C=d^3) (u v : ℤ) (hu : 0<u) (hv : 0<v)
    (he : (p:ℤ)=(A:ℤ)*u^2+(B:ℤ)*u*v+(C:ℤ)*v^2) : 0<a p := by
  have hu' : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hu.le
  have hv' : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hv.le
  have huN : 0<u.toNat := by omega
  have hvN : 0<v.toNat := by omega
  have heN : p=A*u.toNat^2+B*u.toNat*v.toNat+C*v.toNat^2 := by
    rw [←hu',←hv'] at he
    exact_mod_cast he
  apply CubeParts.of_parts (x:=A*u.toNat^2) (y:=B*u.toNat*v.toNat)
    (z:=C*v.toNat^2) (k:=d*u.toNat*v.toNat)
  · positivity
  · positivity
  · positivity
  · exact heN.symm
  · calc
      (A*u.toNat^2)*(B*u.toNat*v.toNat)*(C*v.toNat^2) =
          (A*B*C)*(u.toNat*v.toNat)^3 := by ring
      _ = (d*u.toNat*v.toNat)^3 := by rw [hprod]; ring

/-- Q(u+2v,v)=2u²+9uv+12v². -/
theorem positive_sector (p : ℕ) (x y : ℤ) (hy : 0<y) (hx : 2*y<x)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) : 0<a p := by
  apply positive_form 2 9 12 p 6 (by decide) (by decide) (by decide) (by decide)
    (x-2*y) y (by omega) hy
  calc
    (p:ℤ)=2*x^2+x*y+2*y^2 := he
    _=2*(x-2*y)^2+9*(x-2*y)*y+12*y^2 := by ring

/-- Q(u+2v,−u−v)=3u²+9uv+8v². -/
theorem negative_sector (p : ℕ) (x y : ℤ) (hl : -y<x) (hr : x< -2*y)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) : 0<a p := by
  apply positive_form 3 9 8 p 6 (by decide) (by decide) (by decide) (by decide)
    (-x-2*y) (x+y) (by omega) (by omega)
  calc
    (p:ℤ)=2*x^2+x*y+2*y^2 := he
    _=3*(-x-2*y)^2+9*(-x-2*y)*(x+y)+8*(x+y)^2 := by ring

lemma prime_not_coefficient_square (p c : ℕ) (hp : p.Prime)
    (hc : 1<c) (hcp : c<p) (t : ℤ) : (p:ℤ)≠(c:ℤ)*t^2 := by
  intro he
  have hd : (c:ℤ)∣(p:ℤ) := ⟨t^2,he⟩
  have hdN : c∣p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp hdN with h | h <;> omega

/-- The axes and all sector boundary rays force a small proper divisor of p. -/
theorem boundaries_excluded (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) :
    y≠0 ∧ x≠y ∧ x≠ -y ∧ x≠2*y ∧ x≠ -2*y := by
  have hn (c : ℕ) (hc : 1<c) (hb : c≤12) (t : ℤ) : (p:ℤ)≠(c:ℤ)*t^2 :=
    prime_not_coefficient_square p c hp hc (by omega) t
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h; apply hn 2 (by decide) (by decide) x; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 5 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 3 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 12 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 8 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith

/-- Outside the two stated surviving sectors, every reduced representation suffices. -/
theorem outside_sectors (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (hx : 0<x) (hred : |y|≤x) (he : (p:ℤ)=2*x^2+x*y+2*y^2)
    (hout : ¬((0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y))) : 0<a p := by
  obtain ⟨hy0,hxy,hxny,hx2y,hxn2y⟩ := boundaries_excluded p hp hlarge x y he
  have hr := abs_le.mp hred
  by_cases hy : 0<y
  · apply positive_sector p x y hy (by omega) he
  · apply negative_sector p x y (by omega) (by omega) he

/-- Equivalent disjunctive form convenient for a registered reduction. -/
theorem partition_or_sector (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (hx : 0<x) (hred : |y|≤x) (he : (p:ℤ)=2*x^2+x*y+2*y^2) :
    0<a p ∨ (0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y) := by
  by_cases h : (0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y)
  · exact Or.inr h
  · exact Or.inl (outside_sectors p hp hlarge x y hx hred he h)
end CubeSectors

open OMA.S_oeis_a375580

namespace CubePrimeForms

lemma excludes_axis {p A : ℕ} (hp : p.Prime) (hA : A < p) (t : ℤ) :
    (p:ℤ) ≠ (A:ℤ)*t^2 := by
  intro e
  have hd : (A:ℤ) ∣ (p:ℤ) := ⟨t^2,e⟩
  have had : A ∣ p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp had with ha | ha
  · subst A
    have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact pi.not_isSquare ⟨t,by simpa [pow_two] using e⟩
  · omega

theorem signed_form_suffices (p A B C d : ℕ) (hp : p.Prime)
    (hA : 0<A) (hAp : A<p) (hB : 0<B) (hC : 0<C) (hCp : C<p)
    (hab : A ∣ B) (hcb : C ∣ B) (hprod : A*B*C = d^3)
    (x y : ℤ) (h : (p:ℤ) = (A:ℤ)*x^2+(B:ℤ)*x*y+(C:ℤ)*y^2) : 0 < a p :=
  VietaPositive.cube_partition A B C p d hA hB hC hab hcb hp.pos hprod
    (excludes_axis hp hAp) (excludes_axis hp hCp) ⟨x,y,h⟩

/-- Both unresolved prime classes admit the same normalized discriminant -15
representation whenever their residue modulo five is a nonsquare. -/
theorem normalized_fifteen (p : ℕ) (hp : p.Prime) (hc : p%24=5 ∨ p%24=11)
    (h5 : ¬ IsSquare (p:ZMod 5)) :
    ∃ x y : ℤ, (p:ℤ)=2*x^2+x*y+2*y^2 ∧ 0<x ∧ |y|≤x :=
  Minus15Clean.represent_of_root p hp (by omega) (by omega)
    (CubePartitionQR.minus_fifteen_root p hp hc h5)

end CubePrimeForms

namespace OMA.R_oeis_a375580_R1_H1_R1_H2_R1

/-- Among primes square modulo 5, it remains to find a partition for those
outside all the signed cube-product forms admitting integral Vieta reflections. -/
def H1 : Prop := ∀ p : ℕ, 3000 < p → p.Prime → p%24=5 →
  IsSquare (p:ZMod 5) → ¬ IsSquare (p:ZMod 11) →
  (∀ A B C d : ℕ, 0<A → A<p → 0<B → 0<C → C<p → A∣B → C∣B → A*B*C=d^3 →
    ∀ x y : ℤ, (p:ℤ) ≠ (A:ℤ)*x^2+(B:ℤ)*x*y+(C:ℤ)*y^2) → 0 < a p

/-- In the other class it remains to handle just the two sectors of the
reduced quadratic form left after the explicit changes of variables. -/
def H2 : Prop := ∀ (p : ℕ) (x y : ℤ), 3000 < p → p.Prime → p%24=5 →
  (p:ℤ)=2*x^2+x*y+2*y^2 → 0<x → |y|≤x →
  ((0<y ∧ x<2*y) ∨ (y<0 ∧ x > -2*y)) → 0 < a p

theorem main : H1 → H2 → OMA.R_oeis_a375580_R1_H1_R1.H2 := by
  intro h1 h2 p hlarge hp _ hmod hchar
  by_cases h5 : IsSquare (p:ZMod 5)
  · have h11 := hchar.resolve_left (not_not.mpr h5)
    by_contra hn
    apply hn
    apply h1 p hlarge hp hmod h5 h11
    intro A B C d hA hAp hB hC hCp hab hcb hprod x y he
    exact hn (CubePrimeForms.signed_form_suffices p A B C d hp hA hAp hB hC hCp hab hcb hprod x y he)
  · obtain ⟨x,y,he,hx,hy⟩ := CubePrimeForms.normalized_fifteen p hp (Or.inl hmod) h5
    rcases CubeSectors.partition_or_sector p hp hlarge x y hx hy he with h | remain
    · exact h
    · exact h2 p x y hlarge hp hmod he hx hy remain
end OMA.R_oeis_a375580_R1_H1_R1_H2_R1
