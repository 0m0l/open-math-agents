import OMAReductions.R_oeis_a290342_R2_H1_R1

-- Reduction oeis-a290342.R2.H1.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A290342

/-!
# A prime-coordinate obstruction to the triangular shift

The finite interval lemma verifies the full positive-y, positive-z
conjecture through 1000000. The bit extraction step is adapted from
https://github.com/lefttosolve2/open-math-agents/pull/323287

On the family n = a² + 2b² it suffices to handle simultaneous primes
8a² + 1 and 16b² + 1 with a,b both positive. In particular, the two
coordinate axes are dealt with unconditionally.

The main tool is to factor 1 + d t² (d = 1 or 2) in a binary norm
and change the sign of one coordinate of the second factor. Its product
then has an odd first coordinate of absolute value greater than one.
We track the vanishing second coordinate separately.
-/

namespace OMA.R_oeis_a290342_R2_H1_R1_H2_R1

open OMA.R_oeis_a290342_R2

/-- Both factors of the norm are nontrivial, so changing a sign
cannot leave the first coordinate at absolute value one. -/
private theorem sign_change {d a b r s : ℤ} (hd : 0 < d)
    (h : a*r-d*b*s = 1) (left : 1 < a^2+d*b^2) (right : 1 < r^2+d*s^2) :
    1 < (a*r+d*b*s).natAbs := by
  by_contra! bad
  rcases (by omega : a*r = 1 ∧ d*b*s = 0 ∨ a*r = 0 ∧ d*b*s = -1) with ⟨u,v⟩|⟨u,v⟩
  · have z : b = 0 ∨ s = 0 := by
      rw [mul_assoc] at v
      exact mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left hd.ne')
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases z with rfl|rfl <;> norm_num at *
  · have e : d*(b*(-s)) = 1 := by rw [← mul_assoc,mul_neg,v]; norm_num
    have dz : d = 1 := (Int.eq_one_or_neg_one_of_mul_eq_one e).resolve_right (by omega)
    rw [dz,one_mul] at e
    have E : b^2 = 1 ∧ s^2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
        have : s = 1 ∨ s = -1 := by omega
      all_goals rcases this with rfl|rfl <;> norm_num
    rw [dz,E.1] at left
    rw [dz,E.2] at right
    rcases mul_eq_zero.mp u with rfl|rfl <;> norm_num at *

/-- Move a prime factor across the conjugation in the norm
X² + dY². If the second coordinate vanishes, the original norm is
the square of that prime and its own two coordinates differ in norm by one. -/
private theorem rotate {d p t : ℕ} (hd : 0 < d) (hp : p.Prime)
    (div : p ∣ 1+d*t^2) (proper : p < 1+d*t^2)
    (rep : ∃ a b : ℤ, (p:ℤ) = a^2+d*b^2) :
    ∃ U V : ℕ, 1 < U ∧ Odd U ∧ 1+d*t^2 = U^2+d*V^2 ∧
      (V = 0 → 1+d*t^2=p^2 ∧ ∃ k : ℕ, p=2*d*k^2+1 ∨ p+1=2*d*k^2) := by
  obtain ⟨a,b,hab⟩ := rep
  have hdiv : (p:ℤ) ∣ 1+(d:ℤ)*t^2 := by exact_mod_cast div
  have pz := Nat.prime_iff_prime_int.mp hp
  have dst : (p:ℤ) ∣ (a+d*b*t)*(a-d*b*t) := by
    rw [show (a+(d:ℤ)*b*t)*(a-d*b*t) = p-d*b^2*(1+d*t^2) by
      rw [hab]; ring]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hdiv _)
  obtain ⟨v,hpval,du⟩ : ∃ v : ℤ, (p:ℤ)=a^2+d*v^2 ∧ (p:ℤ) ∣ a+d*v*t := by
    rcases pz.dvd_or_dvd dst with e|e
    · exact ⟨b,hab,e⟩
    · exact ⟨-b,by simpa using hab,by simpa [sub_eq_add_neg] using e⟩
  have dv : (p:ℤ) ∣ a*t-v := by
    rw [show a*(t:ℤ)-v = (a+d*v*t)*t-v*(1+d*t^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_right hdiv _)
  obtain ⟨r,er⟩ := du
  obtain ⟨s,es⟩ := dv
  have one : a*r-d*v*s=1 := by
    apply mul_left_cancel₀ pz.ne_zero
    linear_combination -a*er + (d:ℤ)*v*es - hpval
  have second : v*r+a*s=(t:ℤ) := by
    apply mul_left_cancel₀ pz.ne_zero
    linear_combination -v*er - a*es - (t:ℤ)*hpval
  let U := a*r+d*v*s
  let V := a*s-v*r
  have prod : 1+(d:ℤ)*t^2 = p*(r^2+d*s^2) := by
    rw [hpval,← second]
    linear_combination -(a*r-d*v*s+1)*one
  have big : 1 < r^2+(d:ℤ)*s^2 := by
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg p)
    rw [mul_one,←prod]
    exact_mod_cast proper
  have left : 1 < a^2+(d:ℤ)*v^2 := by rw [←hpval]; exact_mod_cast hp.one_lt
  refine ⟨U.natAbs,V.natAbs,sign_change (by exact_mod_cast hd) one left big,?_,?_,?_⟩
  · have odd : Odd U := ⟨d*v*s,by unfold U; omega⟩
    exact odd.natAbs
  · have h : 1+(d:ℤ)*t^2 = (U.natAbs:ℤ)^2+d*(V.natAbs:ℤ)^2 := by
      rw [Int.natAbs_pow_two, Int.natAbs_pow_two, prod, hpval]
      unfold U V
      ring
    exact_mod_cast h
  · intro zero
    have eq : a*s-v*r=0 := Int.natAbs_eq_zero.mp zero
    have unit : (a^2-(d:ℤ)*v^2)*(r^2-d*s^2)=1 := by
      linear_combination (a*r-d*v*s+1)*one - (d:ℤ)*(a*s-v*r)*eq
    have step := Int.eq_one_or_neg_one_of_mul_eq_one unit
    have h₁ : (a^2-(d:ℤ)*v^2)*r=a := by
      linear_combination a*one+(d:ℤ)*v*eq
    have h₂ : (a^2-(d:ℤ)*v^2)*s=v := by
      linear_combination v*one+a*eq
    constructor
    · have same : r^2+(d:ℤ)*s^2=p := by
        rw [hpval]
        rcases step with e|e <;> rw [e] at h₁ h₂ <;> rw [← h₁,← h₂] <;> ring
      rw [same, ← sq] at prod
      exact_mod_cast prod
    · refine ⟨v.natAbs,?_⟩
      have h : (v.natAbs:ℤ)^2 = v^2 := Int.natAbs_pow_two v
      have claim : (p:ℤ)=2*d*(v.natAbs:ℤ)^2+1 ∨ (p:ℤ)+1=2*d*(v.natAbs:ℤ)^2 := by
        rw [h]
        rcases step with e|e
        · left; linarith
        · right; linarith
      exact_mod_cast claim

/-- Three elementary conversions between a norm and a triangular shift. -/
private theorem triangular {u : ℕ} (hu : 1 < u) (odd : Odd u) :
    ∃ z : ℕ, 0 < z ∧ u^2 = 1 + 8 * (z*(z+1)/2) := by
  obtain ⟨z,rfl⟩ := odd
  refine ⟨z, by omega, ?_⟩
  have he : Even (z*(z+1)) := by
    rcases Nat.even_or_odd z with h|h
    · exact h.mul_right _
    · exact (h.add_one).mul_left _
  obtain ⟨r,hr⟩ := he
  rw [hr,show (r+r)/2=r by omega]
  nlinarith

private theorem as_two {n u v : ℕ} (e : 1+8*n = u^2+2*v^2) :
    Odd u ∧ ∃ y : ℕ, v=2*y ∧ 1+8*n=u^2+8*y^2 := by
  have h : (u%8)^2%8 + (2*((v%8)^2))%8 = 1 ∨
      (u%8)^2%8 + (2*((v%8)^2))%8 = 9 := by
    rw [← Nat.pow_mod u 2 8,Nat.mul_mod,← Nat.pow_mod v 2 8,← Nat.mul_mod]
    omega
  have good : ∀ i < 8, ∀ j < 8, i^2%8+(2*j^2)%8 = 1 ∨ i^2%8+(2*j^2)%8 = 9 →
      i%2=1 ∧ j%2=0 := by decide +kernel
  have := good _ (Nat.mod_lt u (by decide)) _ (Nat.mod_lt v (by decide)) h
  refine ⟨Nat.odd_iff.mpr (by omega),v/2,by omega,?_⟩
  rw [e,show v=2*(v/2) by omega]
  have e' : 2*(v/2)/2 = v/2 := by omega
  rw [e']
  ring

private theorem as_one {n u v : ℕ} (e : 1+8*n = u^2+v^2) (odd : Odd u) :
    ∃ y : ℕ, v=4*y ∧ 1+8*n=u^2+16*y^2 := by
  have h : (u%8)^2%8+(v%8)^2%8=1 ∨ (u%8)^2%8+(v%8)^2%8=9 := by
    rw [← Nat.pow_mod u 2 8,← Nat.pow_mod v 2 8]
    omega
  have good : ∀ i < 8, ∀ j < 8, i%2=1 → i^2%8+j^2%8=1 ∨ i^2%8+j^2%8=9 →
      j%4=0 := by decide +kernel
  have ou := Nat.odd_iff.mp odd
  have := good _ (Nat.mod_lt u (by decide)) _ (Nat.mod_lt v (by decide)) (by omega) h
  refine ⟨v/4,by omega,?_⟩
  conv_lhs => rw [e,show v=4*(v/4) by omega]
  ring

private theorem not_twice {a b : ℕ} (hb : 0 < b) (e : a^2 = 2*b^2) : False := by
  have t := congrArg (fun n => Nat.factorization n 2) e
  rw [Nat.factorization_mul (by decide) (by positivity)] at t
  simp [Nat.factorization_pow,Nat.prime_two.factorization] at t
  omega

private theorem prime_pair {p : ℕ} (hp : p.Prime) (mod : p%4 ≠ 3) :
    ∃ a b : ℤ, (p:ℤ) = a^2+1*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (p:=p) mod
  exact ⟨a,b,by rw [one_mul]; exact_mod_cast e.symm⟩

private theorem no_square {p u : ℕ} (hp : p.Prime) (e : p = u^2) : False := by
  have d : u ∣ p := by rw [e,sq]; exact dvd_mul_right _ _
  have h := hp.one_lt
  rcases (Nat.dvd_prime hp).mp d with hm|hm <;> nlinarith

private theorem proper_prime {n : ℕ} (hn : 1 < n) (h : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < n := by
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact ⟨p,pr,dv,lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv)
    (fun e => h (e ▸ pr))⟩

private theorem from_two {n u v : ℕ} (e : 1+8*n = u^2+2*v^2) (big : 1 < u) :
    ∃ x z : ℕ, 0 < z ∧ x^2+z*(z+1)/2 = n ∧ v=2*x := by
  obtain ⟨odd,x,hx,h⟩ := as_two e
  obtain ⟨z,hz,uz⟩ := triangular big odd
  exact ⟨x,z,hz,by omega,hx⟩

private theorem from_one {n u v : ℕ} (e : 1+8*n = u^2+v^2) (big : 1 < u)
    (odd : Odd u) (pos : v ≠ 0) :
    ∃ y z : ℕ, 0 < z ∧ 0 < y ∧ 2*y^2+z*(z+1)/2 = n := by
  obtain ⟨y,hy,h⟩ := as_one e odd
  obtain ⟨z,hz,uz⟩ := triangular big odd
  exact ⟨y,z,hz,by omega,by omega⟩

/-- When the doubled-square coordinate alone is nonzero and its associated
number is prime, change the type of norm from one square pair to X²+2Y². -/
private theorem axis_double {b : ℕ} (hb : 0 < b) (prime : (1+16*b^2).Prime) :
    ∃ x z : ℕ, 0 < z ∧ 0 < x ∧ x^2+z*(z+1)/2 = 2*b^2 := by
  obtain ⟨u,v,e⟩ := split_prime prime (Or.inl (by omega))
  obtain ⟨u,v,e⟩ : ∃ u v : ℕ, 1+16*b^2 = u^2+2*v^2 := ⟨_,_,nat_coordinates e⟩
  have eq : 1+8*(2*b^2) = u^2+2*v^2 := by omega
  have ou := (as_two eq).1
  have big : 1 < u := by
    by_contra! le
    have h := Nat.odd_iff.mp ou
    have hu : u=1 := by omega
    apply not_twice (a:=v) (b:=2*b) (by omega)
    rw [hu] at e
    nlinarith
  obtain ⟨x,z,hz,h,vx⟩ := from_two eq big
  refine ⟨x,z,hz,?_,h⟩
  by_contra! h0
  apply no_square (u:=u) prime
  have hv : v = 0 := by omega
  simpa [hv] using e

/-- The analogous change of norm on the square axis. -/
private theorem axis_square {a : ℕ} (ha : 0 < a) (prime : (1+8*a^2).Prime) :
    ∃ y z : ℕ, 0 < z ∧ 0 < y ∧ 2*y^2+z*(z+1)/2 = a^2 := by
  let : Fact (1+8*a^2).Prime := ⟨prime⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (p:=1+8*a^2) (by omega)
  obtain ⟨u,v,ou,h⟩ : ∃ u v : ℕ, Odd u ∧ 1+8*a^2 = u^2+v^2 := by
    by_cases o : Odd u
    · exact ⟨u,v,o,e.symm⟩
    · refine ⟨v,u,?_,by omega⟩
      by_contra ov
      obtain ⟨i,rfl⟩ := Nat.not_odd_iff_even.mp o
      obtain ⟨j,rfl⟩ := Nat.not_odd_iff_even.mp ov
      ring_nf at e
      omega
  have big : 1 < u := by
    by_contra! le
    have := Nat.odd_iff.mp ou
    rw [show u=1 by omega] at h
    exact not_twice (a:=v) (b:=2*a) (by omega) (by nlinarith)
  apply from_one h big ou
  rintro rfl
  exact no_square (u:=u) prime (by simpa using h)

/-- The Gaussian norm cannot land on its horizontal axis here,
because 1 + (4b)² lies strictly between two squares. -/
private theorem composite_double {b : ℕ} (hb : 0 < b) (np : ¬ (1+16*b^2).Prime) :
    ∃ y z : ℕ, 0 < z ∧ 0 < y ∧ 2*y^2+z*(z+1)/2 = 2*b^2 := by
  obtain ⟨p,pr,dv,lt⟩ := proper_prime (by nlinarith) np
  let : Fact p.Prime := ⟨pr⟩
  have mod : p%4 ≠ 3 := by
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr dv
    push_cast at e
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=4*(b : ZMod p))
    linear_combination e
  have e : 1+1*(4*b)^2 = 1+16*b^2 := by ring
  obtain ⟨u,v,big,odd,h,_⟩ := rotate (t:=4*b) (d:=1) (by decide) pr
    (by rwa [e]) (by rwa [e]) (prime_pair pr mod)
  rw [e,one_mul] at h
  apply from_one (u:=u) (v:=v) (by omega) big odd
  intro bad
  rw [bad] at h
  rcases le_or_gt u (4*b) with l|l
  · nlinarith
  · have : 4*b+1 ≤ u := by omega
    nlinarith

private theorem prime_minus_one {p k : ℕ} (pr : p.Prime) (e : p+1=4*k^2) : p=3 := by
  have pos := pr.two_le
  have hk : 1 ≤ k := by
    by_contra! bad
    have : k=0 := by omega
    simp [this] at e
  have h : p = (2*k-1)*(2*k+1) := by
    rw [Nat.sub_mul,one_mul]
    have : 2*k+1 ≤ 2*k*(2*k+1) := by nlinarith
    have E : 2*k*(2*k+1) = p+(2*k+1) := by nlinarith
    omega
  have d : 2*k+1 ∣ p := by rw [h]; exact dvd_mul_left _ _
  have eq := (Nat.dvd_prime pr).mp d
  have : 2*k+1=p := by omega
  have : k=1 := by
    by_contra! bad
    have : 2 ≤ k := by omega
    nlinarith
  omega

/-- If changing the sign produces a square alone, the excluded
zero-remainder case has the complementary norm 1 + 16k². -/
private theorem composite_square (a b : ℕ) (ha : 0 < a) (hn : 2 < a^2+2*b^2)
    (np : ¬ (1+8*a^2).Prime) :
    ∃ x y z : ℕ, 0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = a^2+2*b^2 := by
  obtain ⟨p,pr,dv,lt⟩ := proper_prime (by nlinarith) np
  have po : p ≠ 2 := by
    rintro rfl
    omega
  have split : p%8=1 ∨ p%8=3 := by
    have odd := Nat.odd_iff.mp (pr.odd_of_ne_two po)
    by_contra! bad
    have d : p ∣ 1^2+2*(2*a)^2 := by
      rwa [show 1^2+2*(2*a)^2=1+8*a^2 by ring]
    exact pr.not_dvd_one (inert_coordinates pr (by omega) d).1
  have e : 1+2*(2*a)^2=1+8*a^2 := by ring
  obtain ⟨u,v,big,_,h,axis⟩ := rotate (d:=2) (t:=2*a) (by decide) pr
    (by rwa [e]) (by rwa [e]) (split_prime pr split)
  rw [e] at h axis
  obtain ⟨x,z,hz,rep,hx⟩ := from_two h big
  by_cases pos : 0 < x^2+2*b^2
  · exact ⟨x,b,z,hz,pos,by omega⟩
  have bx : b=0 ∧ x=0 := by
    by_contra! bad
    have : 0 < b ∨ 0 < x := by omega
    rcases this with t|t <;> nlinarith
  obtain ⟨bs,xs⟩ := bx
  subst b
  obtain ⟨sq, k,ek⟩ := axis (by omega)
  rcases ek with plus | minus
  · have kp : 0 < k := by
      by_contra! bad
      have := pr.two_le
      rw [show k=0 by omega] at plus
      norm_num at plus
      omega
    have half : 1+8*a^2 = (p-2)^2+16*k^2 := by
      have hp := pr.two_le
      have eg := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel hp)
      nlinarith only [plus,eg,sq,Nat.sub_add_cancel hp]
    have small : 1 < p-2 := by nlinarith [Nat.sub_add_cancel pr.two_le]
    have odd : Odd (p-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp (pr.odd_of_ne_two po); omega)
    obtain ⟨t,ht,et⟩ := triangular small odd
    exact ⟨0,k,t,ht,by positivity,by norm_num; omega⟩
  · have hp := prime_minus_one pr minus
    rw [hp] at sq
    norm_num at hn sq
    omega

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
/-- In this finite range both y and z are positive. This is stronger
than the binary-norm subgoal, and needs no hypothesis on n. -/
theorem initial (n : ℕ) (lo : 2 < n) (hi : n ≤ 1000000) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2+2*y^2+z*(z+1)/2=n := by
  let X := (List.range 1001).foldr (fun i m => m ||| ((1:ℕ) <<< (i^2))) 0
  let Y := (List.range 708).foldr (fun i m => m ||| (X <<< (2*(i+1)^2))) 0
  let Z := (List.range 1415).foldr (fun i m => m ||| (Y <<< ((i+1)*(i+2)/2))) 0
  let mask := ((1:ℕ) <<< 999998)-1
  have cert : (Z >>> 3) &&& mask = mask := by decide +kernel
  have allBits : mask.testBit (n-3) = true := full_bit (by omega)
  have hit := congrArg (fun x : ℕ => x.testBit (n-3)) cert
  rw [Nat.testBit_and,Nat.testBit_shiftRight,allBits,Nat.add_sub_of_le (by omega : 3 ≤ n),
    Bool.and_true] at hit
  obtain ⟨z,_,u,hu,ez⟩ := unpack (List.range 1415) (fun i => (i+1)*(i+2)/2) Y n hit
  obtain ⟨y,_,v,hv,ey⟩ := unpack (List.range 708) (fun i => 2*(i+1)^2) X u hu
  obtain ⟨x,_,w,hw,ex⟩ := unpack (List.range 1001) (fun i => i^2) 1 v hv
  have w0 : w = 0 := by
    rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow] at hw
    simpa [eq_comm] using hw
  exact ⟨x,y+1,z+1,by omega,by omega,by simp only [ez,ey,ex,w0,zero_add]⟩

/-- A primitive pair for which both coordinate norms are prime. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → 1000000 < a^2 + 2*b^2 →
    (1+8*a^2).Prime → (1+16*b^2).Prime →
    ∃ x y z : ℕ, 0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = a^2+2*b^2

/-- Lifting one positive triangular shift across a prime-square dilation.
Only dilations retaining the two simultaneous primes need be considered. -/
def H2 : Prop :=
  ∀ p a b : ℕ, p.Prime → 0 < a → 0 < b → 1000000 < (p*a)^2 + 2*(p*b)^2 →
    (1+8*(p*a)^2).Prime → (1+16*(p*b)^2).Prime →
    (∃ x y z : ℕ, 0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = a^2+2*b^2) →
    ∃ x y z : ℕ, 0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = (p*a)^2+2*(p*b)^2

theorem main : H1 → H2 → OMA.R_oeis_a290342_R2_H1_R1.H2 := by
  intro base lift a b hn
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases le_or_gt (a^2+2*b^2) 1000000 with small | large
    · obtain ⟨x,y,z,hy,hz,h⟩ := initial _ hn small
      exact ⟨x,y,z,hz,by positivity,h⟩
    by_cases ha : a=0
    · subst a
      have bpos : 0 < b := by
        by_contra! bad
        simp [show b=0 by omega] at hn
      by_cases q : (1+16*b^2).Prime
      · obtain ⟨x,z,hz,hx,h⟩ := axis_double bpos q
        exact ⟨x,0,z,hz,by positivity,by simpa using h⟩
      · obtain ⟨y,z,hz,hy,h⟩ := composite_double bpos q
        exact ⟨0,y,z,hz,by positivity,by simpa using h⟩
    have ap := Nat.pos_of_ne_zero ha
    by_cases hp : (1+8*a^2).Prime
    case neg => exact composite_square a b ap hn hp
    by_cases hb : b=0
    · subst b
      obtain ⟨y,z,hz,hy,h⟩ := axis_square ap hp
      exact ⟨0,y,z,hz,by positivity,by simpa using h⟩
    have bp := Nat.pos_of_ne_zero hb
    by_cases hq : (1+16*b^2).Prime
    case neg =>
      obtain ⟨y,z,hz,hy,h⟩ := composite_double bp hq
      exact ⟨a,y,z,hz,by positivity,by omega⟩
    by_cases cop : a.Coprime b
    · exact base a b ap bp cop large hp hq
    obtain ⟨p,prime,hpab⟩ := Nat.exists_prime_and_dvd (show a.gcd b ≠ 1 from cop)
    obtain ⟨u,hu⟩ := hpab.trans (Nat.gcd_dvd_left a b)
    obtain ⟨v,hv⟩ := hpab.trans (Nat.gcd_dvd_right a b)
    have up : 0 < u := by rw [hu] at ap; exact Nat.pos_of_mul_pos_left ap
    have vp : 0 < v := by rw [hv] at bp; exact Nat.pos_of_mul_pos_left bp
    have hu' : u < a := by rw [hu]; exact lt_mul_of_one_lt_left up prime.one_lt
    have smaller := ih u hu' v (by nlinarith)
    rw [hu] at hp
    rw [hv] at hq
    rw [hu,hv] at large ⊢
    exact lift p u v prime up vp large hp hq smaller

end OMA.R_oeis_a290342_R2_H1_R1_H2_R1
