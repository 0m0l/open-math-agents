import OMAReductions.R_mse_3202090_R2
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/- SPDX-License-Identifier: Apache-2.0
   Credit: science-prince; independent formal proof for the odd-exponent branch.
   Scott's 1993 parity theorem (also Bennett 2001, Proposition 2.1) already
   implies the paper-level exclusion. This proof uses direct quadratic-ring
   division and an integral binomial trace valuation instead.
   Reduction R2: science-prince, upstream PR 294676. The even branch is open. -/

namespace LTSOdd
open QuadraticAlgebra

abbrev R (W : ℤ) := QuadraticAlgebra ℤ (-W) 0

def root (W : ℤ) : R W := ⟨0,1⟩
def al (q c : ℤ) : R (q*c) := ⟨q,1⟩
def pi (q c : ℤ) : R (q*c) := ⟨q-c,2⟩

theorem reIntMul (W a : ℤ) (z : R W) :
    ((a : R W)*z).re = a*z.re := by
  simp [re_mul]

theorem N (W : ℤ) (z : R W) :
    z.norm=z.re*z.re+W*z.im*z.im := by simp [norm_def]
theorem N_al (q c : ℤ) (p : ℤ) (h : p=q+c) :
    (al q c).norm=q*p := by simp [N, al, h]; ring
theorem N_pi (q c : ℤ) (p : ℤ) (h : p=q+c) :
    (pi q c).norm=p*p := by simp [N, pi, h]; ring
theorem epi (q c : ℤ) :
    (q : R (q*c))*pi q c=(al q c)^2 := by
  ext <;> simp [al, pi, pow_two] <;> ring

theorem square_ge_one (z : ℤ) (hz : z ≠ 0) : 1 ≤ z*z := by
  by_cases hh : 1 ≤ z
  · have h := Int.mul_le_mul hh hh (by decide) (by omega)
    omega
  · have hn : 1 ≤ -z := by omega
    have h := Int.mul_le_mul hn hn (by decide) (by omega)
    rw [neg_mul_neg] at h
    omega

theorem normOne (W : ℤ) (hW : 1 < W) (z : R W) (h : z.norm=1) :
    z=1 ∨ z= -1 := by
  rw [N] at h
  have hz : z.im=0 := by
    by_cases hz : z.im=0
    · exact hz
    · have h1 := square_ge_one z.im hz
      have h2 : 0 ≤ z.re*z.re := mul_self_nonneg _
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ W by omega)
      rw [mul_one] at h3
      have eqq : W*z.im*z.im = W*(z.im*z.im) := by ring
      omega
  simp only [hz, mul_zero, add_zero] at h
  have hf : (z.re-1)*(z.re+1)=0 := by grind only
  cases mul_eq_zero.mp hf with
  | inl h => left; (ext <;> simp [hz]); omega
  | inr h => right; (ext <;> simp [hz]); omega

theorem normNotP (q c p : ℤ) (hq : 3 ≤ q) (hc : 2 ≤ c) (hp : 0 < p)
    (hp' : p=q+c) (prime : Prime p) (z : R (q*c)) : z.norm ≠ p := by
  intro h
  rw [N] at h
  by_cases hz : z.im=0
  · simp only [hz, mul_zero, add_zero] at h
    have H : p ∣ z.re*z.re := ⟨1, by omega⟩
    have hh : p ∣ z.re := (prime.dvd_mul.mp H).elim id id
    obtain ⟨t,ht⟩ := hh
    have D : p*(p*(t*t))=p*1 := by rw [ht] at h; grind only
    have X : p*(t*t)=1 := mul_left_cancel₀ (by omega : p ≠ 0) D
    have hh : p ∣ (1:ℤ) := ⟨t*t, X.symm⟩
    have u := isUnit_of_dvd_one hh
    exact prime.not_isUnit u
  · have H := square_ge_one z.im hz
    have hqc : p < q*c := by nlinarith [mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ c-2 by omega)]
    have h1 := mul_le_mul_of_nonneg_left H (show 0 ≤ q*c by exact mul_nonneg (by omega) (by omega))
    rw [mul_one] at h1
    have h2 : 0 ≤ z.re*z.re := mul_self_nonneg _
    have eqq : q*c*z.im*z.im = q*c*(z.im*z.im) := by ring
    omega

theorem p2ofProduct (p a b : ℤ) (hp : Prime p) (hb : ¬ p ∣ b)
    (h : p*p ∣ a*b) : p*p ∣ a := by
  have h₁ : p ∣ a*b := dvd_trans (dvd_mul_right p p) h
  have ha := (hp.dvd_mul.mp h₁).resolve_right hb
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨w, hw⟩ := h
  have hh : p*(u*b)=p*(p*w) := by simpa only [mul_assoc] using hw
  have X := mul_left_cancel₀ hp.ne_zero hh
  have hd : p ∣ u*b := ⟨w,X⟩
  obtain ⟨t,ht⟩ := (hp.dvd_mul.mp hd).resolve_right hb
  exact ⟨t, by rw [ht]; ring⟩

theorem evalAl (q c p : ℤ) (hp : p=q+c) (z : R (q*c)) :
    (al q c*z).re+q*(al q c*z).im =
      2*q*(z.re+q*z.im)-p*q*z.im := by
  simp only [al, re_mul, im_mul]
  rw [hp]
  ring

theorem evalPi (q c p : ℤ) (hp : p=q+c) (z : R (q*c)) :
    (pi q c*z).re+q*(pi q c*z).im =
      4*q*(z.re+q*z.im)-p*(z.re+3*q*z.im) := by
  simp only [pi, re_mul, im_mul]
  rw [hp]
  ring

set_option maxHeartbeats 1000000 in
theorem stripPi (q c p : ℤ) (hp : p=q+c) (prime : Prime p)
    (hpodd : ¬p ∣ (2:ℤ)) (z : R (q*c)) (hN : p*p ∣ z.norm)
    (he : ¬p ∣ z.re+q*z.im) : ∃ w : R (q*c), z=pi q c*w := by
  let x := z.re
  let y := z.im
  change ¬p ∣ x+q*y at he
  have hS : ¬p ∣ (q-c)*y+2*x := by
    intro hd
    have H : p ∣ ((q-c)*y+2*x)+p*y := dvd_add hd (dvd_mul_right p y)
    have E : ((q-c)*y+2*x)+p*y = 2*(x+q*y) := by rw [hp]; ring
    rw [E] at H
    exact he ((prime.dvd_mul.mp H).resolve_left hpodd)
  have hP : p*p ∣ ((q-c)*y-2*x)*((q-c)*y+2*x) := by
    have E : ((q-c)*y-2*x)*((q-c)*y+2*x)=p*p*(y*y)-4*z.norm := by
      rw [N, hp]
      change _ = (q+c)*(q+c)*(y*y)-4*(x*x+q*c*y*y)
      ring
    rw [E]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hN 4)
  obtain ⟨v,hv⟩ := p2ofProduct p _ _ prime hS hP
  have hA : p*p ∣ 2*((q-c)*x+2*q*c*y) := by
    refine ⟨y-(q-c)*v,?_⟩
    have E : 2*((q-c)*x+2*q*c*y) =
        p*p*y-(q-c)*((q-c)*y-2*x) := by rw [hp]; ring
    rw [E,hv]; ring
  obtain ⟨u,hu⟩ := p2ofProduct p ((q-c)*x+2*q*c*y) 2 prime hpodd (by simpa only [mul_comm (2:ℤ)] using hA)
  refine ⟨⟨u,v⟩,?_⟩
  have hP0 := mul_ne_zero prime.ne_zero prime.ne_zero
  ext
  · change x = (pi q c*(⟨u,v⟩ : R (q*c))).re
    simp only [pi, re_mul]
    apply mul_left_cancel₀ hP0
    rw [show p*p*x = (q-c)*((q-c)*x+2*q*c*y)-2*q*c*((q-c)*y-2*x) by rw [hp]; ring]
    rw [hu,hv]; ring
  · change y = (pi q c*(⟨u,v⟩ : R (q*c))).im
    simp only [pi, im_mul]
    apply mul_left_cancel₀ hP0
    rw [show p*p*y = 2*((q-c)*x+2*q*c*y)+(q-c)*((q-c)*y-2*x) by rw [hp]; ring]
    rw [hu,hv]; ring

set_option maxHeartbeats 1000000 in
theorem stripAl (q c p : ℤ) (hp : p=q+c) (hnp : p ≠ 0) (hnq : q ≠ 0)
    (z : R (q*c)) (hQ : q ∣ z.re) (hP : p ∣ q*z.im-z.re)
    (hc : ¬p ∣ q)
    (prime : Prime p) : ∃ w : R (q*c), z=al q c*w := by
  let x := z.re
  let y := z.im
  have dx : p ∣ x+c*y := by
    have h0 := dvd_sub (dvd_mul_right p y) hP
    have E : p*y-(q*y-x)=x+c*y := by rw [hp]; ring
    rwa [E] at h0
  obtain ⟨u,hu⟩ := dx
  obtain ⟨r,hr⟩ := hQ
  have eqQ : q*y-x=q*(y-r) := by change x = q*r at hr; rw [hr]; ring
  change p ∣ q*y-x at hP
  have hh : p ∣ y-r := (prime.dvd_mul.mp (by rwa [← eqQ])).resolve_left hc
  obtain ⟨v,hv0⟩ := hh
  have hv : q*y-x=p*q*v := by rw [eqQ,hv0]; ring
  refine ⟨⟨u,v⟩,?_⟩
  have hPQ := mul_ne_zero hnp hnq
  ext
  · change x = (al q c*(⟨u,v⟩ : R (q*c))).re
    simp only [al, re_mul]
    apply mul_left_cancel₀ hPQ
    rw [show p*q*x = q*(q*(x+c*y))-q*c*(q*y-x) by rw [hp]; ring]
    rw [hu,hv]; ring
  · change y = (al q c*(⟨u,v⟩ : R (q*c))).im
    simp only [al, im_mul]
    apply mul_left_cancel₀ hPQ
    rw [show p*q*y = q*(x+c*y)+q*(q*y-x) by rw [hp]; ring]
    rw [hu,hv]; ring



set_option maxHeartbeats 1000000 in
theorem pureStrip (q c p : ℤ) (hq : 3 ≤ q) (hc : 2 ≤ c) (hp : p=q+c)
    (prime : Prime p) (hpodd : ¬p ∣ (2:ℤ)) (n : ℕ) (z : R (q*c))
    (hN : z.norm=p^n) (he : ¬p ∣ z.re+q*z.im) :
    ∃ k : ℕ, n=2*k ∧ (z=pi q c^k ∨ z= -(pi q c^k)) := by
  induction n using Nat.twoStepInduction generalizing z with
  | zero =>
    refine ⟨0, rfl, ?_⟩
    simp only [pow_zero] at hN ⊢
    exact normOne (q*c) (show 1 < q*c by nlinarith) z hN
  | one =>
    rw [pow_one] at hN
    exact (normNotP q c p hq hc (by omega) hp prime z hN).elim
  | more n ih _ =>
    have hd : p*p ∣ z.norm := ⟨p^n, by rw [hN, pow_add, pow_two]; ring⟩
    obtain ⟨w,hw⟩ := stripPi q c p hp prime hpodd z hd he
    have hw_e : ¬p ∣ w.re+q*w.im := by
      intro h
      apply he
      rw [hw, evalPi q c p hp]
      exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
    have H : p*p*w.norm=p*p*p^n := by
      calc
        _ = z.norm := by rw [hw, map_mul, N_pi q c p hp]
        _ = _ := by rw [hN, pow_add, pow_two]; ring
    have hW := mul_left_cancel₀ (mul_ne_zero prime.ne_zero prime.ne_zero) H
    obtain ⟨k,hk,hk'⟩ := ih w hW hw_e
    refine ⟨k+1, by omega, ?_⟩
    rcases hk' with hw'|hw'
    · left
      rw [hw, hw', pow_succ']
    · right
      rw [hw, hw', mul_neg, pow_succ']

set_option maxHeartbeats 1000000 in
theorem collisionTrace (q c p : ℤ) (hq : 3 ≤ q) (hc : 2 ≤ c) (hp : p=q+c)
    (prime : Prime p) (hp2 : ¬p ∣ (2:ℤ)) (hpq : ¬p ∣ q) (j d : ℕ)
    (h : p^(j+1)=q*(q^d)^2+c) :
    ∃ k : ℕ, j=2*k ∧
    (((al q c)^(2*k+1)).re=q^(k+d+1) ∨
       ((al q c)^(2*k+1)).re= -q^(k+d+1)) := by
  let T := q^(d+1)
  have ht : p ∣ (q-T)*(q+T) := by
    have E : (q-T)*(q+T)=-q*p*(p^j-1) := by
      have H : q*(q^d)^2=p*p^j-c := by rw [pow_succ'] at h; omega
      have H₂ : (q-T)*(q+T)=q*q-q*(q*(q^d)^2) := by dsimp [T]; rw [pow_succ]; ring
      rw [H₂,H]
      grind only
    rw [E]
    exact ⟨-q*(p^j-1), by ring⟩
  have ex : ∃ x : ℤ, (x=T ∨ x= -T) ∧ p ∣ q-x := by
    rcases prime.dvd_mul.mp ht with hm|hm
    · exact ⟨T,Or.inl rfl,hm⟩
    · exact ⟨-T,Or.inr rfl,by simpa only [sub_neg_eq_add] using hm⟩
  obtain ⟨x,hx,hxP⟩ := ex
  let z : R (q*c) := ⟨x,1⟩
  have hZ : z.norm=q*p^(j+1) := by
    rw [N]
    change x*x+q*c*1*1=q*p^(j+1)
    have H : x*x=T*T := by rcases hx with h|h <;> simp [h]
    rw [H, h]
    dsimp [T]
    rw [pow_succ]
    ring
  have hZQ : q ∣ z.re := by
    have m : q ∣ T := ⟨q^d, by dsimp [T]; rw [pow_succ']⟩
    change q ∣ x
    rcases hx with hx|hx
    · rwa [hx]
    · rw [hx]
      exact dvd_neg.mpr m
  have hZe : ¬p ∣ z.re+q*z.im := by
    intro ht
    change p ∣ x+q*1 at ht
    rw [mul_one] at ht
    have ht' := dvd_add ht hxP
    rw [show (x+q)+(q-x)=2*q by ring] at ht'
    exact hpq ((prime.dvd_mul.mp ht').resolve_left hp2)
  have hZp : p ∣ q*z.im-z.re := by simpa [z] using hxP
  obtain ⟨w,hw⟩ := stripAl q c p hp prime.ne_zero (by omega) z hZQ hZp hpq prime
  have hW : w.norm=p^j := by
    apply mul_left_cancel₀ (mul_ne_zero (show q ≠ 0 by omega) prime.ne_zero)
    calc
      _ = z.norm := by rw [hw, map_mul, N_al q c p hp]
      _ = _ := by rw [hZ, pow_succ']; ring
  have hWe : ¬ p ∣ w.re+q*w.im := by
    intro h
    apply hZe
    rw [hw,evalAl q c p hp]
    exact dvd_sub (dvd_mul_of_dvd_right h _) ⟨q*w.im, by ring⟩
  obtain ⟨k,hk,hwk⟩ := pureStrip q c p hq hc hp prime hp2 j w hW hWe
  refine ⟨k,hk,?_⟩
  have Pow : (al q c)^(2*k+1) = ((q : R (q*c))^k)*(al q c*(pi q c)^k) := by
    rw [pow_succ', pow_mul, ← epi, mul_pow]
    ac_rfl
  have S : (al q c*(pi q c)^k).re=x ∨ (al q c*(pi q c)^k).re= -x := by
    rcases hwk with H|H
    · left
      have e : z=al q c*(pi q c)^k := by rwa [H] at hw
      exact (congrArg QuadraticAlgebra.re e).symm
    · right
      have e : z= -(al q c*(pi q c)^k) := by simpa only [H,mul_neg] using hw
      have E := congrArg QuadraticAlgebra.re e
      rw [re_neg] at E
      change x = _ at E
      omega
  have E : q^k*T=q^(k+d+1) := by dsimp [T]; rw [←pow_add]; congr 1
  rw [Pow, ←Int.cast_pow, reIntMul]
  rcases S with hS|hS <;> rw [hS] <;> rcases hx with hx|hx <;> rw [hx] <;>
    simp [E, mul_neg]



open scoped BigOperators

def tr (k : ℕ) (A B : ℤ) : ℤ :=
    ∑ i ∈ Finset.range (k+1), (((2*k+1).choose (2*i+1) : ℕ) : ℤ)*A^i*B^(k-i)

theorem reSum (W : ℤ) (n : ℕ) (f : ℕ → R W) :
    (∑ i ∈ Finset.range n, f i).re= ∑ i ∈ Finset.range n, (f i).re := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

theorem sumPairs (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i)=∑ i ∈ Finset.range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem imSquare (W Y : ℤ) :
    (⟨0,Y⟩ : R W)^2 = ((-W*Y^2 : ℤ) : R W) := by
  ext <;> simp [pow_two]
  ring

set_option maxHeartbeats 1000000 in
theorem realTrace (q c X Y : ℤ) (k : ℕ) :
    (((⟨q*X,Y⟩ : R (q*c))^(2*k+1)).re) = q^(k+1)*X*tr k (q*X^2) (-c*Y^2) := by
  let T : R (q*c) := ⟨0,Y⟩
  let S : R (q*c) := ↑(q*X)
  have D₁ : (⟨q*X,Y⟩ : R (q*c)) = S+T := by ext <;> simp [S,T]
  rw [D₁, add_pow, reSum, show 2*k+1+1=2*(k+1) by omega, sumPairs]
  simp only [tr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have e1 : 2*k+1-2*i=2*(k-i)+1 := by omega
  have e2 : 2*k+1-(2*i+1)=2*(k-i) := by omega
  have ht : T^2 = ((-q*c*Y^2 : ℤ) : R (q*c)) := by
    rw [show -q*c*Y^2= -(q*c)*Y^2 by ring]
    exact imSquare (q*c) Y
  rw [e1,e2, pow_succ, pow_mul, pow_mul, ht]
  dsimp [S]
  simp only [←Int.cast_pow, re_intCast, im_intCast]
  dsimp [T]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  have A1 : (q*X)^(2*i+1) = q^(i+1)*X*(q*X^2)^i := by
    rw [show 2*i+1 = (i+1)+i by omega, pow_add]
    simp only [mul_pow, pow_succ]
    ring
  have A2 : (-q*c*Y^2)^(k-i) = q^(k-i)*(-c*Y^2)^(k-i) := by
    rw [show -q*c*Y^2=q*(-c*Y^2) by ring, mul_pow]
  rw [A1, A2]
  rw [show q^(k+1)=q^(i+1)*q^(k-i) by rw [←pow_add]; congr 1; omega]
  ring

theorem cubicAl (q c : ℤ) :
    (al q c)^3 = (q : R (q*c)) * (⟨q*(q-3*c), 3*q-c⟩ : R (q*c)) := by
  ext <;> simp [al, pow_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem trTriple (q c : ℤ) (k : ℕ) (qne : q ≠ 0) (e : ℕ) (he : 2*k+1=3*(2*e+1)) :
    tr k q (-c) = (q-3*c)*tr e (q*(q-3*c)^2) (-c*(3*q-c)^2) := by
  have H : ((al q c)^(2*k+1)).re=q^(k+1)*tr k q (-c) := by
    simpa [al] using realTrace q c 1 1 k
  have E : ((al q c)^(2*k+1)).re =
      q^(k+1)*(q-3*c)*tr e (q*(q-3*c)^2) (-c*(3*q-c)^2) := by
    rw [he,pow_mul,cubicAl,mul_pow,←Int.cast_pow]
    rw [reIntMul]
    rw [realTrace]
    have K : q^(k+1)=q^(2*e+1)*q^(e+1) := by rw [←pow_add]; congr 1; omega
    rw [K]
    ring
  have hh : q^(k+1)*tr k q (-c) = q^(k+1)*((q-3*c)*tr e (q*(q-3*c)^2) (-c*(3*q-c)^2)) := by rw [←H,E]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ qne) hh





set_option maxHeartbeats 1000000 in
theorem traceEqOfCollision (q c p : ℤ) (hq : 3 ≤ q) (hc : 2 ≤ c) (hp : p=q+c)
    (prime : Prime p) (hp2 : ¬p ∣ (2:ℤ)) (hpq : ¬p ∣ q) (j d : ℕ)
    (h : p^(j+1)=q*(q^d)^2+c) :
    ∃ k : ℕ, j=2*k ∧ (tr k q (-c)=q^d ∨ tr k q (-c)= -q^d) := by
  obtain ⟨k,hk,htrace⟩ := collisionTrace q c p hq hc hp prime hp2 hpq j d h
  have Htr : ((al q c)^(2*k+1)).re=q^(k+1)*tr k q (-c) := by
    simpa [al] using realTrace q c 1 1 k
  have E : q^(k+d+1)=q^(k+1)*q^d := by rw [←pow_add]; congr 1; omega
  have HQ0 : q ≠ 0 := by omega
  rw [Htr,E] at htrace
  refine ⟨k,hk,?_⟩
  rcases htrace with h|h
  · exact Or.inl (mul_left_cancel₀ (pow_ne_zero _ HQ0) h)
  · rw [←mul_neg] at h
    exact Or.inr (mul_left_cancel₀ (pow_ne_zero _ HQ0) h)


theorem pvalPow (q : ℕ) [Fact q.Prime] (B : ℤ) (hB : B ≠ 0) (i : ℕ) :
    padicValInt q (B^i)=i*padicValInt q B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero _ hB) hB, ih, Nat.add_mul, one_mul]

theorem pvalNeg (q : ℕ) (x : ℤ) : padicValInt q (-x)=padicValInt q x := by
  simp [padicValInt]

theorem pvalPrimePow (q : ℕ) [Fact q.Prime] (i : ℕ) :
    padicValInt q ((q : ℤ)^i)=i := by
  have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [pvalPow q _ hq, padicValInt_self, mul_one]

theorem trSplit (k : ℕ) (A B : ℤ) :
    tr k A B=(∑ i ∈ Finset.range k,
        ((2*k+1).choose (2*(i+1)+1) : ℤ)*A^(i+1)*B^(k-(i+1)))
        + ((2*k+1 : ℕ) : ℤ)*B^k := by
  rw [tr,Finset.sum_range_succ']
  congr 1
  simp

theorem divTrFirst (q k : ℕ) (A B : ℤ) (hq : q.Prime)
    (hqa : (q : ℤ) ∣ A) (hqb : ¬(q : ℤ) ∣ B) (hd : (q : ℤ) ∣ tr k A B) :
    q ∣ 2*k+1 := by
  rw [trSplit] at hd
  have hS : (q : ℤ) ∣ ∑ i ∈ Finset.range k,
      ((2*k+1).choose (2*(i+1)+1) : ℤ)*A^(i+1)*B^(k-(i+1)) := by
    apply Finset.dvd_sum
    intro i hi
    have h : (q : ℤ) ∣ A^(i+1) := by rw [pow_succ']; exact dvd_mul_of_dvd_left hqa _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have hf : (q : ℤ) ∣ ((2*k+1 : ℕ) : ℤ)*B^k := (dvd_add_right hS).mp hd
  have hqi : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  exact Int.natCast_dvd_natCast.mp ((hqi.dvd_mul.mp hf).resolve_right
    (fun hh => hqb (hqi.dvd_of_dvd_pow hh)))

set_option maxHeartbeats 1000000 in
theorem vTr (q k L : ℕ) [Fact q.Prime] (A B : ℤ) (hA : A ≠ 0)
    (hqa : (q : ℤ)^L ∣ A) (hqb : ¬(q : ℤ) ∣ B)
    (hsmall : ∀i : ℕ, 0 < i → 2*i+1 < q^(L*i)) :
    (tr k A B ≠ 0) ∧ padicValInt q (tr k A B)=padicValNat q (2*k+1) := by
  let e := padicValNat q (2*k+1)
  have hB : B ≠ 0 := by intro h; exact hqb (h ▸ dvd_zero _)
  have hvb : padicValInt q B=0 := padicValInt.eq_zero_of_not_dvd hqb
  have hva : L ≤ padicValInt q A := ((padicValInt_dvd_iff L A).mp hqa).resolve_left hA
  have hn : (((2*k+1 : ℕ) : ℤ)) ≠ 0 := by omega
  have hL : padicValInt q (((2*k+1 : ℕ) : ℤ)*B^k) = e := by
    rw [padicValInt.mul hn (pow_ne_zero _ hB), pvalPow q B hB, hvb]
    rw [padicValInt.of_nat, Nat.mul_zero, Nat.add_zero]
  have hLeadNeu : (((2*k+1 : ℕ) : ℤ)*B^k) ≠ 0 := mul_ne_zero hn (pow_ne_zero _ hB)
  have hLnot : ¬(q : ℤ)^(e+1) ∣ (((2*k+1 : ℕ) : ℤ)*B^k) := by
    intro hh
    have he := ((padicValInt_dvd_iff (e+1) _).mp hh).resolve_left hLeadNeu
    omega
  have hLd : (q : ℤ)^e ∣ (((2*k+1 : ℕ) : ℤ)*B^k) :=
    (padicValInt_dvd_iff e _).mpr (Or.inr (le_of_eq hL.symm))
  let tail := ∑ i ∈ Finset.range k,
        ((2*k+1).choose (2*(i+1)+1) : ℤ)*A^(i+1)*B^(k-(i+1))
  have hTail : (q : ℤ)^(e+1) ∣ tail := by
    apply Finset.dvd_sum
    intro i hi
    let r := i+1
    have hr : 0 < r := by omega
    have hi' := Finset.mem_range.mp hi
    have hri : r ≤ k := by omega
    have hchoose : (2*k+1).choose (2*r+1) ≠ 0 :=
      Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hchoose' : (2*k).choose (2*r) ≠ 0 :=
      Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hbE := congrArg (padicValNat q) (Nat.add_one_mul_choose_eq (2*k) (2*r))
    rw [padicValNat.mul (by omega) hchoose', padicValNat.mul hchoose (by omega)] at hbE
    have hsmall' : padicValNat q (2*r+1) < L*r := by
      by_contra! hbad
      have hpow : q^(L*r) ∣ 2*r+1 := (padicValNat_dvd_iff_le (by omega : 2*r+1 ≠ 0)).mpr hbad
      have hh := Nat.le_of_dvd (by omega : 0 < 2*r+1) hpow
      exact (not_le_of_gt (hsmall r hr)) hh
    have hc' : e+1 ≤ padicValNat q ((2*k+1).choose (2*r+1)) + r*padicValInt q A := by
      have hm := Nat.mul_le_mul_left r hva
      rw [Nat.mul_comm r L] at hm
      change (padicValNat q (2*k+1)) + padicValNat q ((2*k).choose (2*r)) =
        padicValNat q ((2*k+1).choose (2*r+1)) + padicValNat q (2*r+1) at hbE
      omega
    change (q : ℤ)^(e+1) ∣ ((2*k+1).choose (2*r+1) : ℤ)*A^r*B^(k-r)
    apply dvd_mul_of_dvd_left
    apply (padicValInt_dvd_iff (e+1) _).mpr
    right
    rw [padicValInt.mul (Int.natCast_ne_zero.mpr hchoose) (pow_ne_zero _ hA), padicValInt.of_nat,
      pvalPow q A hA]
    exact hc'
  have hEq : tr k A B=tail+((2*k+1 : ℕ) : ℤ)*B^k := trSplit k A B
  have hNot : ¬(q : ℤ)^(e+1) ∣ tr k A B := by
    intro hd
    rw [hEq] at hd
    exact hLnot ((dvd_add_right hTail).mp hd)
  have hnz : tr k A B ≠ 0 := by intro hz; exact hNot (hz ▸ dvd_zero _)
  have hd : (q : ℤ)^e ∣ tr k A B := by
    rw [hEq]
    exact dvd_add (dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hTail) hLd
  have H := ((padicValInt_dvd_iff e _).mp hd).resolve_left hnz
  have J : ¬e+1 ≤ padicValInt q (tr k A B) := fun hh =>
    hNot ((padicValInt_dvd_iff (e+1) _).mpr (Or.inr hh))
  exact ⟨hnz, by omega⟩

theorem fivePower (i : ℕ) (hi : 0 < i) : 2*i+1 < 5^i := by
  cases i with
  | zero => omega
  | succ j =>
    induction j with
    | zero => decide
    | succ j ih =>
      have h := ih (by omega)
      rw [pow_succ]
      omega



set_option maxHeartbeats 1000000 in
theorem tracedBound (q k d : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (hd : 0 < d) (c : ℤ)
    (hc : 2 ≤ c) (hqc : ¬(q : ℤ) ∣ c)
    (h : tr k q (-c)=(q : ℤ)^d ∨ tr k q (-c)= -(q : ℤ)^d) :
    (q : ℤ)^d ≤ c*((2*k+1 : ℕ) : ℤ) := by
  have hqP : q.Prime := Fact.out
  have hqi : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hqP)
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hqb : ¬(q : ℤ) ∣ -c := fun h => hqc (dvd_neg.mp h)
  have hVal : padicValInt q (tr k q (-c))=d := by
    rcases h with h|h <;> rw [h]
    · exact pvalPrimePow q d
    · rw [pvalNeg,pvalPrimePow]
  by_cases h3 : q=3
  · subst q
    have hqpow : (3 : ℤ) ∣ (3 : ℤ)^d := by
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, d=u+1 := ⟨d-1,by omega⟩
      rw [pow_succ']; exact dvd_mul_right _ _
    have hqtr : ((3:ℕ) : ℤ) ∣ tr k ((3:ℕ):ℤ) (-c) := by
      rcases h with h|h
      · rwa [h]
      · rw [h]; exact dvd_neg.mpr hqpow
    obtain ⟨m,hm⟩ := divTrFirst 3 k 3 (-c) hqP (dvd_refl _) hqb hqtr
    let e := m/2
    have he : 2*k+1 = 3*(2*e+1) := by dsimp [e]; omega
    let X : ℤ := 3-3*c
    let Y : ℤ := 9-c
    have hx0 : X ≠ 0 := by dsimp [X]; omega
    have hy : ¬(3 : ℤ) ∣ Y := by
      intro hy
      have hh : (3:ℤ) ∣ (9:ℤ)-Y := dvd_sub (by decide) hy
      have E : (9:ℤ)-Y=c := by dsimp [Y]; omega
      exact hqc (E ▸ hh)
    have hA : (3 : ℤ)*X^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hx0)
    have hQA : (3 : ℤ)^2 ∣ 3*X^2 := ⟨3*(1-c)^2, by dsimp [X]; ring⟩
    have hQB : ¬(3 : ℤ) ∣ -c*Y^2 := by
      intro h
      rcases hqi.dvd_mul.mp h with h|h
      · exact hqb h
      · exact hy (hqi.dvd_of_dvd_pow h)
    have hlarge : ∀ i : ℕ, 0 < i → 2*i+1 < 3^(2*i) := by
      intro i hi
      rw [pow_mul]
      exact lt_of_lt_of_le (fivePower i hi) (Nat.pow_le_pow_left (by decide : 5 ≤ 3^2) i)
    obtain ⟨hnz,hv⟩ := vTr 3 e 2 (3*X^2) (-c*Y^2) hA hQA hQB hlarge
    have HT : tr k 3 (-c) = X*tr e (3*X^2) (-c*Y^2) := by
      simpa only [X,Y,show (3:ℤ)*3=9 by decide] using trTriple 3 c k (by decide) e he
    change padicValInt 3 (tr k 3 (-c)) = d at hVal
    rw [HT, padicValInt.mul hx0 hnz, hv] at hVal
    have HX : padicValInt 3 X=1+padicValInt 3 (c-1) := by
      have v3 : padicValInt 3 (3 : ℤ)=1 := padicValInt.self (p:=3) (by decide)
      rw [show X= -(3*(c-1)) by dsimp [X]; ring,pvalNeg,
        padicValInt.mul (by decide) (by omega),v3]
    have HN : padicValNat 3 (2*k+1)=1+padicValNat 3 (2*e+1) := by
      rw [he,padicValNat.mul (by decide) (by omega),padicValNat_self]
    have Hc : padicValInt 3 ((c-1)*((2*k+1 : ℕ) : ℤ))=d := by
      rw [padicValInt.mul (by omega) (by omega),padicValInt.of_nat,HN]
      omega
    have hpos : 0 < (c-1)*((2*k+1 : ℕ) : ℤ) := mul_pos (by omega) (by omega)
    have hD := (padicValInt_dvd_iff d _).mpr (Or.inr (le_of_eq Hc.symm))
    have hle := Int.le_of_dvd hpos hD
    exact le_trans hle (mul_le_mul_of_nonneg_right (by omega) (by omega))
  · have h4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hqP)
    have q5 : 5 ≤ q := by omega
    have hlarge : ∀ i : ℕ, 0 < i → 2*i+1 < q^(1*i) := by
      intro i hi
      rw [one_mul]
      exact lt_of_lt_of_le (fivePower i hi) (Nat.pow_le_pow_left q5 i)
    obtain ⟨hnz,hv⟩ := vTr q k 1 q (-c) hq0 (by rw [pow_one]) hqb hlarge
    have hdv : q^d ∣ 2*k+1 := (padicValNat_dvd_iff_le (by omega : 2*k+1 ≠ 0)).mpr (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < 2*k+1) hdv
    have hle' : (q : ℤ)^d ≤ ((2*k+1 : ℕ) : ℤ) := by exact_mod_cast hle
    exact le_trans hle' (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) (show 0 ≤ ((2*k+1:ℕ):ℤ) by omega))

theorem fiveGrowth (i : ℕ) (hi : 3 ≤ i) :
    (((i : ℤ)+3)^2+1) < (5 : ℤ)^i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+3 := ⟨i-3, by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+3=(j+3)+1 by omega,
      show (5:ℤ)^((j+3)+1)=(5:ℤ)^(j+3)*5 by rw [pow_succ]]
    simp only [Int.natCast_succ] at *
    have hh := mul_lt_mul_of_pos_right (ih (by omega)) (show (0:ℤ) < 5 by decide)
    nlinarith [mul_nonneg (show 0 ≤ (j:ℤ) by omega) (show 0 ≤ (j:ℤ) by omega)]

set_option maxHeartbeats 1000000 in
theorem growthObstruction (p q c t : ℤ) (n : ℕ) (hp : 5 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hpq : q ≤ p) (hpc : c < p) (ht : 0 ≤ t) (hn : 6 ≤ n) (hbound : t ≤ c*n) :
    p^n > q*t^2+c := by
  let j := n-3
  have hj : 3 ≤ j := by omega
  have hnj : n=3+j := by omega
  have G := fiveGrowth j hj
  have G' : (n : ℤ)^2+1 < p^j := by
    have hG : (5 : ℤ)^j ≤ p^j := pow_le_pow_left₀ (by decide) hp j
    have M : (n : ℤ)=(j : ℤ)+3 := by omega
    rw [M]
    exact lt_of_lt_of_le G hG
  have hp3 : 0 < p^3 := pow_pos (by omega) _
  have H := mul_lt_mul_of_pos_left G' hp3
  have B : q*t^2 ≤ p^3*(n : ℤ)^2 := by
    have cb : 0 ≤ c*n := mul_nonneg hc (by omega)
    have hts : t*t ≤ (c*n)*(c*n) := mul_le_mul hbound hbound ht cb
    have hps : c*c ≤ p*p := mul_le_mul (by omega : c ≤ p) (by omega : c ≤ p) hc (by omega)
    have h3 : q*(c*c) ≤ p*(p*p) := mul_le_mul hpq hps (mul_nonneg hc hc) (by omega)
    have X := mul_le_mul_of_nonneg_left hts hq
    have Y := mul_le_mul_of_nonneg_right h3 (mul_self_nonneg (n : ℤ))
    calc
      q*t^2 = q*(t*t) := by rw [pow_two]
      _ ≤ q*((c*n)*(c*n)) := X
      _ = (q*(c*c))*((n:ℤ)*(n:ℤ)) := by ring
      _ ≤ (p*(p*p))*((n:ℤ)*(n:ℤ)) := Y
      _ = p^3*(n:ℤ)^2 := by ring
  have HH : p^1 ≤ p^3 := pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at HH
  have hpC : c < p^3 := lt_of_lt_of_le hpc HH
  have E : p^n=p^3*p^j := by rw [←pow_add,←hnj]
  calc
    p^n = p^3*p^j := E
    _ > p^3*((n:ℤ)^2+1) := H
    _ = p^3*(n:ℤ)^2+p^3 := by ring
    _ > p^3*(n:ℤ)^2+c := by omega
    _ ≥ q*t^2+c := by omega



set_option maxHeartbeats 1000000 in
theorem noOddPower (p q n d : ℕ) (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hlt : q < p) (hn : 6 ≤ n) (hd : 0 < d) :
    (p : ℤ)^n ≠ (q : ℤ)*((q : ℤ)^d)^2 + ((p:ℤ)-q) := by
  intro eqn
  let P : ℤ := p
  let Q : ℤ := q
  let C := P-Q
  have hP : P=Q+C := by dsimp [C]; ring
  have pgt : 5 ≤ P := by
    obtain ⟨i,hi⟩ := hop
    obtain ⟨j,hj⟩ := hoq
    have hq2 := hq.two_le
    dsimp [P]; omega
  have qge : 3 ≤ q := by obtain ⟨j,hj⟩:=hoq; have hq2:=hq.two_le; omega
  have cge : 2 ≤ C := by
    obtain ⟨i,hi⟩ := hop
    obtain ⟨j,hj⟩ := hoq
    dsimp [C,P,Q]; omega
  have qgeI : 3 ≤ Q := by dsimp [Q]; omega
  have Hp : Prime P := Int.prime_iff_natAbs_prime.mpr (by simpa [P] using hp)
  have Hp2 : ¬P ∣ (2:ℤ) := by
    intro h
    have h' : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) h'
    dsimp [P] at pgt; omega
  have HpQ : ¬P ∣ Q := by
    intro h
    have h' : p ∣ q := Int.natCast_dvd_natCast.mp h
    exact (ne_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h')
  have HqC : ¬Q ∣ C := by
    intro h
    have h' : Q ∣ P := by
      have dh := dvd_add (dvd_refl Q) h
      rwa [←hP] at dh
    have h'' : q ∣ p := Int.natCast_dvd_natCast.mp h'
    exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h'')
  obtain ⟨j,hj⟩ : ∃ j : ℕ,n=j+1 := ⟨n-1,by omega⟩
  have eq' : P^(j+1)=Q*(Q^d)^2+C := by rw [←hj]; exact eqn
  obtain ⟨k,hk,Hfin⟩ := traceEqOfCollision Q C P qgeI cge hP Hp Hp2 HpQ j d eq'
  have hbound : Q^d ≤ C*((2*k+1 : ℕ) : ℤ) := @tracedBound q k d ⟨hq⟩ qge hd C cge HqC Hfin
  have hN : n=2*k+1 := by omega
  have hbound' : Q^d ≤ C*n := by rw [hN]; exact hbound
  have hp0 : 0 ≤ Q := by omega
  have hc0 : 0 ≤ C := by omega
  have hQ : Q ≤ P := by omega
  have hC : C < P := by omega
  have hT : 0 ≤ Q^d := pow_nonneg hp0 _
  have hLt := growthObstruction P Q C (Q^d) n pgt hp0 hc0 hQ hC hT hn hbound'
  exact (ne_of_gt hLt) eqn

theorem onlyPrimePower (q t : ℕ) (hq : q.Prime) (hp : 0 < t)
    (h : ∀ r : ℕ, r.Prime → r ∣ t → r ∣ q) : ∃ d : ℕ, t=q^d := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t=1
    · exact ⟨0, by simpa using ht⟩
    · obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd ht
      have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (h r hr hd)
      subst r
      obtain ⟨w,hw⟩ := hd
      have hwpos : 0 < w := by
        by_contra! hh
        rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hw
        omega
      have hwlt : w < t := by
        rw [hw]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hwpos
      have hwD : w ∣ t := by rw [hw]; exact dvd_mul_left _ _
      have he : ∀ r : ℕ, r.Prime → r ∣ w → r ∣ q :=
        fun r hr hd => h r hr (dvd_trans hd hwD)
      obtain ⟨d,hd⟩:=ih w hwlt hwpos he
      exact ⟨d+1,by rw [hw,hd,pow_succ']⟩

end LTSOdd

open LTSOdd in
theorem OMA.solution : OMA.R_mse_3202090_R2.H1 := by
  intro p q n hp hq hop hoq hlt hn
  dsimp only
  set t := Nat.sqrt (p^n/q)
  intro hpt _ _ he
  by_contra! hu
  have only : ∀ r : ℕ, r.Prime → r ∣ t → r ∣ q := by
    intro r hr hd
    exact hu r hr hd
  obtain ⟨d,hd⟩ := onlyPrimePower q t hq (by omega) only
  have hd' : 0 < d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hd
    have hpp := hp.two_le
    omega
  rw [hd] at he
  have hcast : (p:ℤ)^n=(q:ℤ)*((q:ℤ)^d)^2+((p:ℤ)-q) := by
    have ce := congrArg (fun x : ℕ => (x : ℤ)) he
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub (Nat.le_of_lt hlt)] using ce
  exact noOddPower p q n d hp hq hop hoq hlt hn hd' hcast
